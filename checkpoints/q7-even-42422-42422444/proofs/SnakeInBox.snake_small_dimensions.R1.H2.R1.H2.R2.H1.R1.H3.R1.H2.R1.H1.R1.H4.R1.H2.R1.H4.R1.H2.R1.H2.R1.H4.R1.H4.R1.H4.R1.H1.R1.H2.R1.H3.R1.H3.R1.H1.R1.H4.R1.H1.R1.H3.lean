import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s13843 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 7674701306558673305632) (lf 286725) (lf 286725)) (lf 90068884478223274941366282) (lf 2040025) (lf 136350717239336)) (node (node (lf 2214731789) (lf 1071964470836527172) (lf 2214731789) (lf 2214731789)) (lf 99517749035156) (lf 61029942616135) (lf 1117021362663014454)) (node (lf 87970997764232) (lf 15369674949) (lf 1657386792661942320) (lf 122058542137406)) (node (lf 15235063971) (lf 16040714439) (lf 3391773) (lf 7969732111551181389844))) (node (node (node (lf 9463472261) (lf 765702103586127908) (lf 9463472261) (lf 9463472261)) (lf 26941055082509) (lf 69825498701911) (lf 1117004869048827944)) (node (node (lf 14027071633) (lf 972891875701358672) (lf 14027071633) (lf 14027071633)) (lf 172627486793770) (lf 197919610052710) (lf 1035953272311824460)) (node (lf 18143888236565) (lf 14027382981) (lf 16712130775) (lf 5903624711100845686792)) (node (lf 125905424130181) (lf 132506252353681) (lf 3547567) (lf 5903651740395191353366))) (node (node (node (lf 1630343) (lf 7969930282029413957674) (lf 1630343) (lf 1630343)) (lf 11879702695) (lf 9371954918370892693662) (lf 1117004869317263404)) (node (lf 1220629) (lf 140200551866551) (lf 69826572574827) (lf 1117015867520712794)) (node (lf 2080595991) (lf 120410416455883) (lf 210015244632126) (lf 7969849198544423469064)) (node (lf 127005875298467) (lf 117112082825364) (lf 3342681) (lf 7305766419586253045782))) (node (node (node (lf 81000833945388945089052676) (lf 7969930285327948841008) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 132503030800529) (lf 15772459235) (lf 136355146793066)) (node (lf 10256777044239291965446) (lf 15235326147) (lf 140203773485263) (lf 1144050660901109872)) (node (lf 8191210140627843104918) (lf 114362968211596) (lf 3293449) (lf 7969759128750899150860)) (node (lf 7046766629) (lf 8191327264458147414166) (lf 3309935) (lf 1071939182069088278)))) (node (node (node (node (lf 548883) (lf 8781505950983259668512) (lf 548883) (lf 548883)) (lf 129204361715875) (lf 190221820583962) (lf 16644866183)) (node (node (lf 3288473609) (lf 936857581124190278) (lf 3288473609) (lf 3288473609)) (lf 100617327796375) (lf 1612349146718330918) (lf 125358554169402)) (node (lf 118757994446984) (lf 117111747289221) (lf 132507124760752) (lf 122059079008326)) (node (lf 12013887651) (lf 12396716473473078771728) (lf 3195179) (lf 7969786154746709934100))) (node (node (node (lf 11074117765) (lf 7453277330577507614758) (lf 11074117765) (lf 11074117765)) (lf 95119232770189) (lf 140202833862875) (lf 1117012565630337064)) (node (lf 1812111379) (lf 855786745484361882) (lf 61030076604459) (lf 136354475966560)) (node (lf 1279039888305635348) (lf 14564335813) (lf 17114783927) (lf 7969687068957837836296)) (node (lf 8412526040113757855906) (lf 14295916739) (lf 3227975) (lf 7010483406417541988374))) (node (node (node (lf 1188972292932182022) (lf 7674701315354766327856) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 12819226795) (lf 53332690018337) (lf 1117024660526858284)) (node (lf 14295408787) (lf 1144019321196298414) (lf 69826438324327) (lf 1144039664308437082)) (node (lf 6375596055) (lf 129207314768067) (lf 140204243271870) (lf 6124985642184786214924)) (node (lf 8486322021408760414342) (lf 48934106488855) (lf 3490139) (lf 8781505945485701529622))) (node (node (node (lf 918828892453732493) (lf 8781623053369664536624) (lf 918828892453732493) (lf 918828892453732493)) (lf 1080961229026295952) (lf 15504007363) (lf 8043618185729653817398)) (node (lf 14429708439) (lf 14161633475) (lf 9372026984762366017742) (lf 114358605185036)) (node (lf 6509830173) (lf 7449747535) (lf 3162383) (lf 8781442889593360089100)) (node (lf 7046766601) (lf 1777753) (lf 3252619) (lf 7969759136447480545306)))) (node (node (node (node (lf 1597573) (lf 909815092638990368) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 120410684874907) (lf 1116992773615435804)) (node (node (lf 9731940489) (lf 999907975907491910) (lf 9731940489) (lf 9731940489)) (lf 855784546461073558) (lf 131407143297191) (lf 136354744188986)) (node (lf 120407194837147) (lf 12027664488512300269574) (lf 2023635) (lf 122059750096976)) (node (lf 99517145063587) (lf 16174948559) (lf 3359035) (lf 7674737328758622568468))) (node (node (node (lf 13221798021) (lf 792726999885283370) (lf 13221798021) (lf 13221798021)) (lf 792728653582860428) (lf 122610245099679) (lf 1117021361723490344)) (node (lf 12013707411) (lf 1482925) (lf 131407411765419) (lf 136355147055210)) (node (lf 88521223348365) (lf 972891882010476680) (lf 9372063017957162926262) (lf 6494001586253917896712)) (node (lf 8412526040113757855876) (lf 14430134419) (lf 3195211) (lf 7674611229068567592982))) (node (node (node (lf 11342585993) (lf 8781505959779352690736) (lf 11342585993) (lf 11342585993)) (lf 16040583343) (lf 1585320401457250336) (lf 15302557876)) (node (lf 14295408773) (lf 516129) (lf 132507192090831) (lf 136355147186282)) (node (lf 12819112095) (lf 1053962173263995074) (lf 3187075) (lf 675616916899020812)) (node (lf 2751782949) (lf 122610110881991) (lf 3490145) (lf 7674755344256643710998))) (node (node (node (lf 1433745) (lf 891817186803892286) (lf 1433745) (lf 1433745)) (lf 12148170899) (lf 8634112179769926238370) (lf 136353670414390)) (node (lf 7896026205551422750854) (lf 178125984538690) (lf 9372026984762097385646) (lf 114359544709146)) (node (lf 10805813393) (lf 14027448523) (lf 3326223) (lf 8781587004781436207116)) (node (lf 97318121808009) (lf 14564384981) (lf 3416479) (lf 972862188887408666)))) (node (node (node (node (lf 873787397950718084) (lf 8781623044573571514400) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417261) (lf 120410617757850) (lf 1116987276862521384)) (node (node (lf 10805715081) (lf 8781587038866296668234) (lf 10805715081) (lf 10805715081)) (lf 1107989974220062870) (lf 1071983720075411622) (lf 1144050657277231162)) (node (lf 120409073868947) (lf 15503777987) (lf 1728691) (lf 5682227753418909384712)) (node (lf 125906229436579) (lf 123709085556881) (lf 3350935) (lf 936830093333495828))) (node (node (node (lf 581639) (lf 7969885246033140170794) (lf 581639) (lf 581639)) (lf 7449485359) (lf 9371954918371161194702) (lf 6863008545114027376684)) (node (lf 14161207443) (lf 4228341815) (lf 130857655943338) (lf 1117015867252277334)) (node (lf 2214846491) (lf 118761216049288) (lf 16712122584) (lf 8781397851398063046664)) (node (lf 127004935774371) (lf 117112149942421) (lf 3178833) (lf 7969786155846221561878))) (node (node (node (lf 352267) (lf 8781541988576371720240) (lf 352267) (lf 352267)) (lf 7583703081) (lf 123709957996704) (lf 136354073051226)) (node (lf 1237015) (lf 5033746499) (lf 140203907735759) (lf 1117024664419172454)) (node (lf 14966579355) (lf 1495239061920104516) (lf 3383707) (lf 720652913172807692)) (node (lf 2751782921) (lf 135804653068487) (lf 3309929) (lf 8781587010278994346006))) (node (node (node (lf 1695903) (lf 936853183077679166) (lf 1695903) (lf 1695903)) (lf 12550824083) (lf 125909249589412) (lf 1117012566569861174)) (node (lf 10805764233) (lf 125908377182403) (lf 62129856913457) (lf 104465416306736)) (node (lf 2885984291) (lf 13893198023) (lf 3277079) (lf 6125012668180596998164)) (node (lf 96768366002312) (lf 15101272277) (lf 3441023) (lf 8191147090228696973344))))) (node (node (node (node (node (lf 548869) (lf 7969849211738563002400) (lf 548869) (lf 548869)) (lf 90068884532267569981440010) (lf 1794139) (lf 16644472967)) (node (node (lf 3288473613) (lf 7969903275824812474438) (lf 3288473613) (lf 3288473613)) (lf 1499191) (lf 61029942616103) (lf 1117024661197946934)) (node (lf 972865490509791368) (lf 14295801989) (lf 132507191877809) (lf 12751536190)) (node (lf 11476983971) (lf 16040845519) (lf 3244321) (lf 7969759133148945661972))) (node (node (node (lf 10000343173) (lf 7969786163542802956324) (lf 10000343173) (lf 10000343173)) (lf 1351106279510458404) (lf 69825364451415) (lf 125358554021928)) (node (node (lf 14027202705) (lf 8781623070961850581072) (lf 14027202705) (lf 14027202705)) (lf 172627486793754) (lf 1621357445551800360) (lf 136354744336460)) (node (lf 18143888236557) (lf 13356277897) (lf 16712130743) (lf 7969660047360073564168)) (node (lf 125905692565637) (lf 8855446076609906966672) (lf 3227973) (lf 7010456384819777716246))) (node (node (node (lf 9740061023700435124228) (lf 972870984980430890) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819243183) (lf 9371950412022486253726) (lf 125358554054700)) (node (lf 151734014066692) (lf 140200551833775) (lf 69826572574823) (lf 1035953273251348570)) (node (lf 4228112411) (lf 120410282221763) (lf 210015244501054) (lf 855758702970912776)) (node (lf 127005875364007) (lf 118761551593620) (lf 3359067) (lf 7674701301061115166742))) (node (node (node (lf 774704907479523460) (lf 936845486496284720) (lf 774704907479523460) (lf 774704907479523460)) (lf 797232803100295312) (lf 15369789635) (lf 136355549446256)) (node (lf 84023517546408279781031942) (lf 13624729795) (lf 140203773485231) (lf 122054918258696)) (node (lf 1318945) (lf 5436465227) (lf 3195149) (lf 765688909446594572)) (node (lf 3288670217) (lf 9076798002144061571222) (lf 3375473) (lf 6125039693076896153626)))) (node (node (node (node (lf 548899) (lf 7969885240535582031904) (lf 548899) (lf 548899)) (lf 129205167055019) (lf 190221619118106) (lf 1116985077033926684)) (node (node (lf 3288604689) (lf 8781587036667273412678) (lf 3288604689) (lf 3288604689)) (lf 105015642742935) (lf 131407143526567) (lf 136353670447162)) (node (lf 118757994430600) (lf 125908377182341) (lf 132507124760752) (lf 130855172161606)) (node (lf 15235113123) (lf 14027448525) (lf 3260715) (lf 792714905257377812))) (node (node (node (lf 13221601413) (lf 792724800862027814) (lf 13221601413) (lf 13221601413)) (lf 11879686309) (lf 123710025195679) (lf 1117015864165269544)) (node (lf 1812127763) (lf 1532085) (lf 199018987479114) (lf 126459139752038)) (node (lf 1279039888305635340) (lf 14027366537) (lf 16577781975) (lf 7010483398720960593928)) (node (lf 8412490009117514285188) (lf 14295916691) (lf 3260743) (lf 7969714098252183502870))) (node (node (node (lf 1122437) (lf 7969849220534656024624) (lf 1122437) (lf 1122437)) (lf 16040452267) (lf 53332689952801) (lf 136351657132086)) (node (lf 117110136283283) (lf 1144019321196298398) (lf 110620845065368920025317422) (lf 136354744500320)) (node (lf 6375858207) (lf 981897982156300482) (lf 140204243140798) (lf 7969660049559096819724)) (node (lf 8486322024707362447494) (lf 52232641372183) (lf 3318163) (lf 7674737329858134196246))) (node (node (node (lf 918828892453707908) (lf 999895881279586352) (lf 918828892453707908) (lf 918828892453707908)) (lf 1080961228892078224) (lf 15504007331) (lf 8264979114614571089974)) (node (lf 14429905047) (lf 15235375299) (lf 9372026984762366017710) (lf 122055186694156)) (node (lf 10625756950164884652048) (lf 5302214727) (lf 3244303) (lf 7674701295563557027852)) (node (lf 97318121824421) (lf 189122443157590) (lf 3449251) (lf 765696606027989018)))) (node (node (node (node (lf 1335443) (lf 936836690403262496) (lf 1335443) (lf 1335443)) (lf 1053944579064430763) (lf 122060489244874) (lf 136353670201372)) (node (node (lf 10805715085) (lf 1071965570348154950) (lf 10805715085) (lf 10805715085)) (lf 1107989974220161190) (lf 135805189808295) (lf 1144039662160953402)) (node (lf 120407060603027) (lf 12027736546106338197510) (lf 2023603) (lf 130855843250256)) (node (lf 125905424130211) (lf 15101206733) (lf 3391803) (lf 891794097059708948))) (node (node (node (lf 73735) (lf 8781442906086034505770) (lf 73735) (lf 73735)) (lf 1433647) (lf 140202699612367) (lf 1117024660258422824)) (node (lf 14161191059) (lf 1482909) (lf 129207851638955) (lf 136355549708400)) (node (lf 10805813389) (lf 114362498449544) (lf 16712122584) (lf 7010510420318724866056)) (node (lf 56628540153895) (lf 14698569923) (lf 3244363) (lf 765694407004733462))) (node (node (node (lf 1384585) (lf 7674737344151785357360) (lf 1384585) (lf 1384585)) (lf 1450033) (lf 123710025179297) (lf 16644735156)) (node (lf 14295670933) (lf 4228259873) (lf 132507192090799) (lf 136355549839472)) (node (lf 14966595743) (lf 1053962173398212802) (lf 3318163) (lf 6125012663782550487052)) (node (lf 3288670247) (lf 135804653084887) (lf 3514795) (lf 7969903249436533407766))) (node (node (node (lf 1695889) (lf 7969903271426765963326) (lf 1695889) (lf 1695889)) (lf 12282388643) (lf 125909316706469) (lf 1144030865799495734)) (node (lf 10805764245) (lf 14295802051) (lf 9372022478413690945710) (lf 114359947362336)) (node (lf 15100813457) (lf 14027448519) (lf 3195157) (lf 1071933684510949388)) (node (lf 792726454291169416) (lf 16711885015) (lf 3359103) (lf 7010510433512864399392)))) (node (node (node (node (lf 872488965) (lf 1071944679627227168) (lf 872488965) (lf 872488965)) (lf 26941055131685) (lf 999919527894007962) (lf 136351522816040)) (node (node (lf 11879456905) (lf 8191327257303536304202) (lf 11879456905) (lf 11879456905)) (lf 450601) (lf 1108012517094375590) (lf 1035944476218802252)) (node (lf 837756402579759250) (lf 15503843527) (lf 135255098540210) (lf 5903588682303826657288)) (node (lf 125905692598437) (lf 16175079633) (lf 3375425) (lf 8781587009179482718228))) (node (node (node (lf 1122439) (lf 891806191687614506) (lf 1122439) (lf 1122439)) (lf 4228243499) (lf 8265145767599913156766) (lf 1116992774689177644)) (node (lf 12013756563) (lf 8523341883) (lf 129207784521898) (lf 136354744418390)) (node (lf 2214846487) (lf 58829979623499) (lf 2040024) (lf 7010555456314998652936)) (node (lf 100617059377319) (lf 118761551708356) (lf 3211601) (lf 8191147084731138834454))) (node (node (node (lf 614411) (lf 7674755358550294872112) (lf 614411) (lf 614411)) (lf 91882494582086001678942224) (lf 1013431976446263456) (lf 136354475704416)) (node (lf 10256632915856606773254) (lf 13356277955) (lf 140203907735727) (lf 1144050660230021222)) (node (lf 12819095703) (lf 114912724033677) (lf 3178761) (lf 7969732107153134878732)) (node (lf 7046766631) (lf 122609976533143) (lf 3391851) (lf 972859989864153110))) (node (node (node (lf 1695919) (lf 972881980096708670) (lf 1695919) (lf 1695919)) (lf 6863008549520194945170) (lf 125909249589412) (lf 1117015865104793654)) (node (lf 14563942551) (lf 14295867589) (lf 62129856716849) (lf 114361021104176)) (node (lf 11208532131) (lf 14966972619) (lf 3326231) (lf 693635713455046676)) (node (lf 96768365985928) (lf 16711885013) (lf 3473791) (lf 792721502327144480))))) (node (node (node (node (node (lf 155659) (lf 8191210140623480274976) (lf 155659) (lf 155659)) (lf 129204361732267) (lf 52232909840411) (lf 136351656763446)) (node (node (lf 5435957261) (lf 909835983359918150) (lf 5435957261) (lf 5435957261)) (lf 4228309015) (lf 57731273252903) (lf 1144050657008795702)) (node (lf 118757994446996) (lf 15369543813) (lf 16175186128) (lf 130855037943876)) (node (lf 12013854883) (lf 62128917192781) (lf 3162407) (lf 765693307493105684))) (node (node (node (lf 11074084997) (lf 792723701350400036) (lf 11074084997) (lf 11074084997)) (lf 97318390292645) (lf 105784551419033653416149022) (lf 136353670299688)) (node (node (lf 1204243) (lf 1071971067906293840) (lf 1204243) (lf 1204243)) (lf 172627285327898) (lf 197919140266024) (lf 1117021364139409484)) (node (lf 15944730714125) (lf 14564335815) (lf 17114783975) (lf 7010438362724686807048)) (node (lf 125906229436549) (lf 14430150867) (lf 3162439) (lf 693636812966674454))) (node (node (node (lf 1188959098322862084) (lf 8781623050071129653290) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 16040468655) (lf 1843297) (lf 136353670332460)) (node (lf 10537312403) (lf 140200551833759) (lf 69826572574799) (lf 1053967671760863322)) (node (lf 6375596059) (lf 129207314784459) (lf 140203773386943) (lf 8781505937789120135176)) (node (lf 6715398561535624495238) (lf 1761367) (lf 3391835) (lf 7969849206241004863510))) (node (node (node (lf 918820095555379332) (lf 8781587024572645507120) (lf 918820095555379332) (lf 918820095555379332)) (lf 1080961229026328744) (lf 15369789603) (lf 139654621200510)) (node (lf 12282159251) (lf 14161600707) (lf 140203773452495) (lf 96766418878476)) (node (lf 53328528793629) (lf 5436465223) (lf 3244301) (lf 7969786150348663422988)) (node (lf 7046832169) (lf 9076770979996205891734) (lf 3457393) (lf 7010483408616565243930)))) (node (node (node (node (lf 1204357) (lf 891800694129475616) (lf 1204357) (lf 1204357)) (lf 129205167022243) (lf 122610245066955) (lf 1026915283509805084)) (node (node (lf 5436088337) (lf 972886378143219782) (lf 5436088337) (lf 5436088337)) (lf 135802505322663) (lf 127008828350631) (lf 1144030866067931194)) (node (lf 50031738724379) (lf 8412670172895966150788) (lf 16174940336) (lf 114362765934666)) (node (lf 8338730055520019054755) (lf 123709085573325) (lf 3375405) (lf 7674701299961603538964))) (node (node (node (lf 11074183301) (lf 855775195645329446) (lf 11074183301) (lf 11074183301)) (lf 97318390243469) (lf 140202833862863) (lf 136354744041512)) (node (lf 10134659219) (lf 1532077) (lf 199018987479082) (lf 128658163007594)) (node (lf 88521223397517) (lf 14564237449) (lf 16577781943) (lf 6125057697579801018376)) (node (lf 8412526037914533249156) (lf 14698602707) (lf 3293511) (lf 720658410730946582))) (node (node (node (lf 11342520453) (lf 8191210149419573297200) (lf 11342520453) (lf 11342520453)) (lf 12819226791) (lf 53332287299617) (lf 136351925567546)) (node (lf 14295474325) (lf 1144019321196232862) (lf 132507192090855) (lf 1144050659827368032)) (node (lf 10805829787) (lf 1053955576194228418) (lf 140203706269886) (lf 5903633720499123699724)) (node (lf 8486322024707295297670) (lf 122610110882003) (lf 3342687) (lf 7969885235038023893014))) (node (node (node (lf 81605370723245044590002182) (lf 1071953475720249392) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12282405043) (lf 15772442819) (lf 1116994974383554614)) (node (lf 118209782145171) (lf 8338874188302428700867) (lf 8855513644349823500462) (lf 114359142055956)) (node (lf 10805829789) (lf 6375989319) (lf 3260687) (lf 891789699013197836)) (node (lf 92919941079177) (lf 14564384981) (lf 3187075) (lf 7969786158045244817434)))) (node (node (node (node (lf 1597587) (lf 8781587015776552484896) (lf 1597587) (lf 1597587)) (lf 1053944578930204834) (lf 122060489244826) (lf 136354743943196)) (node (node (lf 11879456909) (lf 7969930299621600002122) (lf 11879456909) (lf 11879456909)) (lf 1107989974220161174) (lf 1108016365720846534) (lf 1117019163908161594)) (node (lf 120407194820755) (lf 12027736550504854511622) (lf 1859795) (lf 130856782774366)) (node (lf 99517413499043) (lf 16174948557) (lf 3473723) (lf 909808495569223700))) (node (node (node (lf 188423) (lf 7674701312056231444522) (lf 188423) (lf 188423)) (lf 3288719403) (lf 140202699612319) (lf 1144050656069271592)) (node (lf 10403111059) (lf 1417373) (lf 130857656139978) (lf 139654621462654)) (node (lf 720662262378037388) (lf 118760544960648) (lf 2040054) (lf 7305658325498614562824)) (node (lf 88859811084653856798556166) (lf 14698569875) (lf 3342667) (lf 7010555464011580047382))) (node (node (node (lf 106507) (lf 7969885249331675054128) (lf 106507) (lf 106507)) (lf 3288703017) (lf 123709958062288) (lf 136353804615766)) (node (lf 117110136283269) (lf 401441) (lf 140203907735783) (lf 139654621593726)) (node (lf 10671579287) (lf 1679437) (lf 3350935) (lf 6125039685380314759180)) (node (lf 26940786663433) (lf 122610110881943) (lf 3424615) (lf 909809595080851478))) (node (node (node (lf 1695879) (lf 909831585313407038) (lf 1695879) (lf 1695879)) (lf 12282388627) (lf 15369781444) (lf 8855401025763917086774)) (node (lf 10134659209) (lf 15369543875) (lf 1974385) (lf 122056528871456)) (node (lf 1008894837821505680) (lf 14966989007) (lf 3211543) (lf 7674521155976508391444)) (node (lf 96768366002340) (lf 1777879) (lf 3383707) (lf 7674638256163890004000)))) (node (node (node (node (lf 1409392645) (lf 747687705076613156) (lf 1409392645) (lf 1409392645)) (lf 26941055131661) (lf 53332690034775) (lf 1116992774420742184)) (node (node (lf 14026940553) (lf 972888577166475338) (lf 14026940553) (lf 14026940553)) (lf 1531963) (lf 1108016365720617126) (lf 136353670594636)) (node (lf 981886983952629915) (lf 15503909063) (lf 17114800375) (lf 7969624018563054534664)) (node (lf 99517145063557) (lf 15101206673) (lf 3408193) (lf 972858890352525332))) (node (node (node (lf 1237127) (lf 7969903260431649685546) (lf 1237127) (lf 1237127)) (lf 7449468967) (lf 9371954918371161194654) (lf 9371765739143089799212)) (node (lf 14161240211) (lf 8523341879) (lf 1957999) (lf 1117024663345430614)) (node (lf 4228128799) (lf 99739700883462732043010058) (lf 2089087) (lf 792708308187611144)) (node (lf 127005875314855) (lf 118761551708308) (lf 3244369) (lf 792716004769005590))) (node (node (node (lf 42334217805837) (lf 909823888732012592) (lf 42334217805837) (lf 42334217805837)) (lf 132503030849705) (lf 123709555343520) (lf 16644866228)) (node (lf 10256777031044682629126) (lf 13624713411) (lf 140203773485287) (lf 1117024664687607914)) (node (lf 14966579351) (lf 114362968260804) (lf 3227913) (lf 738667311682322444)) (node (lf 57727112241161) (lf 135804653068439) (lf 3457387) (lf 8781623039076013375510))) (node (node (node (lf 927837191354318982) (lf 8781623061066245931070) (lf 927837191354318982) (lf 927837191354318982)) (lf 99517816152213) (lf 15369535652) (lf 136354744156214)) (node (lf 14563860617) (lf 15369609413) (lf 62129454063665) (lf 122057602613296)) (node (lf 11476967587) (lf 16040714443) (lf 3277083) (lf 6125039689778361270292)) (node (lf 1400875) (lf 1777877) (lf 3506559) (lf 8781442900588476366880))))) (node (node (node (node (node (lf 548875) (lf 855771897110446112) (lf 548875) (lf 548875)) (lf 129205167038635) (lf 190221820584010) (lf 16644735111)) (node (node (lf 2214731785) (lf 8781560015069509140550) (lf 2214731785) (lf 2214731785)) (lf 105015642841255) (lf 61029808136231) (lf 1117004870256787514)) (node (lf 118757323341960) (lf 125908377247941) (lf 16175186096) (lf 114362497499206)) (node (lf 15235080355) (lf 12396716465226540220432) (lf 3309863) (lf 7674638249566820237332))) (node (node (node (lf 10000375941) (lf 7010555472807673069606) (lf 10000375941) (lf 10000375941)) (lf 11611234469) (lf 123710025195727) (lf 1117010366607048744)) (node (node (lf 1543675923) (lf 999917871512141912) (lf 1543675923) (lf 1543675923)) (lf 105015911276699) (lf 1925227) (lf 125358957035610)) (node (lf 18143888187405) (lf 14027382921) (lf 17114783959) (lf 5903651732698609958920)) (node (lf 6641602578041397330052) (lf 14698586323) (lf 3211591) (lf 6493974572352735019030))) (node (node (node (lf 9740061023700435124228) (lf 1071950177185366058) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11745452199) (lf 53332690018385) (lf 136354744074284)) (node (lf 12147925139) (lf 860289795624386718) (lf 69826572574767) (lf 136354744451162)) (node (lf 4228112407) (lf 129207314800843) (lf 140204243271902) (lf 8781541966586139164680)) (node (lf 8486285992611741450374) (lf 52232775720983) (lf 3473755) (lf 855766399552307222))) (node (node (node (lf 918828891648401540) (lf 972874283515314224) (lf 918828891648401540) (lf 918828891648401540)) (lf 1080961229026328720) (lf 15772475619) (lf 954865387798216758)) (node (lf 12282224791) (lf 15235342531) (lf 140203773452463) (lf 104463000387596)) (node (lf 53328528777233) (lf 6376005711) (lf 3326221) (lf 792710507210866700)) (node (lf 57727649128457) (lf 9076798002144061472918) (lf 3482023) (lf 720660609754202138)))) (node (node (node (node (lf 1335429) (lf 7969903254934091546656) (lf 1335429) (lf 1335429)) (lf 837765199746654370) (lf 122610245001371) (lf 136351522717724)) (node (node (lf 5436219409) (lf 8781623065464292442182) (lf 5436219409) (lf 5436219409)) (lf 135801968320663) (lf 135805726941351) (lf 1117012566838296634)) (node (lf 85231410240267290920763402) (lf 56630687883331) (lf 2023651) (lf 122059347443786)) (node (lf 1351717) (lf 15101206735) (lf 3211569) (lf 855765300040679444))) (node (node (node (lf 13221666949) (lf 7969786166841337839658) (lf 13221666949) (lf 13221666949)) (lf 11611185293) (lf 140202833862815) (lf 1117019162700202024)) (node (lf 10403094675) (lf 1532061) (lf 131407411962059) (lf 16644866260)) (node (lf 10805813403) (lf 118761216065732) (lf 16577650871) (lf 738665112659066888)) (node (lf 8412526040113556504708) (lf 14430134467) (lf 3342663) (lf 7010510428015306260502))) (node (node (node (lf 1187977) (lf 855780693203468336) (lf 1187977) (lf 1187977)) (lf 16040452263) (lf 1585320401457315872) (lf 136353133527116)) (node (lf 12147925125) (lf 516145) (lf 140203907735787) (lf 136354878750822)) (node (lf 10805829783) (lf 1053962173398221003) (lf 1148553160883421374) (lf 6493929530858903093260)) (node (lf 1384489) (lf 119311441748167) (lf 3408225) (lf 891795196571336726))) (node (node (node (lf 1302673) (lf 7969885257028256448574) (lf 1302673) (lf 1302673)) (lf 12148170915) (lf 15772442787) (lf 1117004869988352054)) (node (lf 118209782210711) (lf 1613893) (lf 9372026984762365821102) (lf 114359276273686)) (node (lf 15100813471) (lf 7449731143) (lf 3293455) (lf 909804097522712588)) (node (lf 97318121824393) (lf 136903762043093) (lf 3219847) (lf 891797395594592282)))) (node (node (node (node (lf 1597603) (lf 972865487422292000) (lf 1597603) (lf 1597603)) (lf 1053944579064422562) (lf 122060489179290) (lf 1144039660147687452)) (node (node (lf 14026940557) (lf 936859780147445834) (lf 14026940557) (lf 14026940557)) (lf 1107986125593821334) (lf 1108016365720846502) (lf 1117021362931449914)) (node (lf 120409073901723) (lf 14430036163) (lf 1859763) (lf 5460866824533992112136)) (node (lf 125905692565667) (lf 14027432081) (lf 3506491) (lf 7969930269934786052116))) (node (node (node (lf 319495) (lf 7969849217236121141290) (lf 319495) (lf 319495)) (lf 4228259887) (lf 140202699579551) (lf 136351522848812)) (node (lf 12013723795) (lf 102266662387868) (lf 130857656139946) (lf 1117012568717344854)) (node (lf 1302559) (lf 118761216065672) (lf 16712122584) (lf 747672311913824264)) (node (lf 100616656707747) (lf 8043744303020015894674) (lf 3457357) (lf 7674638250666331865110))) (node (node (node (lf 221195) (lf 891809490222497840) (lf 221195) (lf 221195)) (lf 7583703085) (lf 123709958062240) (lf 125358956773466)) (node (lf 7822230220957683957892) (lf 175926021586976) (lf 132507192058063) (lf 1117021365884239974)) (node (lf 12819095707) (lf 44535388921869) (lf 3482023) (lf 7010483400919983849484)) (node (lf 57727649128487) (lf 122609976631495) (lf 3228009) (lf 936831192845123606))) (node (node (node (lf 1433759) (lf 8191291221909447508030) (lf 1433759) (lf 1433759)) (lf 12550824099) (lf 15369781412) (lf 1117010367546572854)) (node (lf 14563860629) (lf 117111747289283) (lf 62129856913489) (lf 104465013653546)) (node (lf 1335331) (lf 16040730831) (lf 3227927) (lf 675621314945531924)) (node (lf 92919873962120) (lf 15101272277) (lf 3408255) (lf 7969786161343779700768)))) (node (node (node (node (lf 4630683653) (lf 7969759141945038684196) (lf 4630683653) (lf 4630683653)) (lf 24741897609229) (lf 69825498701915) (lf 1116994973444030504)) (node (node (lf 11879587985) (lf 8781623067663315697738) (lf 11879587985) (lf 11879587985)) (lf 34638576050203) (lf 62129454243881) (lf 1117012568046256204)) (node (lf 1286173) (lf 8486466157489704943750) (lf 16712130791) (lf 5682263782215928414216)) (node (lf 125906229469349) (lf 16174948497) (lf 3522881) (lf 1071938082557460500))) (node (node (node (lf 1368199) (lf 909820590197129258) (lf 1368199) (lf 1368199)) (lf 11879702699) (lf 9371954918371161129118) (lf 9371783753541599313964)) (node (lf 7748434236364146507923) (lf 69823216705591) (lf 62129856929895) (lf 1144050659156279382)) (node (lf 6375612447) (lf 99740291233317385788735498) (lf 210015244632158) (lf 7305766411889671651336)) (node (lf 100617059360931) (lf 972894631594852500) (lf 3342673) (lf 8781442895090918227990))) (node (node (node (lf 80999653353768227677749252) (lf 8781560002974881234992) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 132503030833321) (lf 15504023779) (lf 136354878357606)) (node (lf 10256777044238822162438) (lf 14161584323) (lf 131407411994799) (lf 1144050660498456682)) (node (lf 14966841503) (lf 114362968260748) (lf 3260681) (lf 7453232280287582666764)) (node (lf 2751766537) (lf 9076798002144061571270) (lf 3285391) (lf 999881587628425238))) (node (node (node (lf 1140957193) (lf 1071961172301643838) (lf 1140957193) (lf 1140957193)) (lf 12148056213) (lf 1892455) (lf 1117019163639726134)) (node (lf 10805747849) (lf 13758931077) (lf 1657386792662138960) (lf 114361960628286)) (node (lf 12013838499) (lf 14966972615) (lf 3375389) (lf 720657311219318804)) (node (lf 58827831877675) (lf 1843417) (lf 3539327) (lf 7305766425083811184672))))))
set_option maxRecDepth 524288 in
private def p13843 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x26260a5835e930f13542928546930b14bc28d4299866a0a6419c498387f614da4c0c45f08e908162308205096d25fe17a8305003125f61fc894a805700ac035497b80a607ea46bc52511ad25e6029810691530cec454497787fa0ef24bac0530211101e19d84068b8305a440445958b8216524b9c2470306071a4b8c09f0bbf07ac2ef496f848205ec0f581c6831306240c5851a8adf016411a856e92db110403783a28b6316c419f496b81460e8a4b4c08301161c6a4b3c15100f920ae04f873d82a601f22e2c23f044a078e0be820e83a7074c39e81d91055074e0f281d303c61cda204c5c5081101861ab806092cb12440e645658aca017a036c03500d9258e018801892c311a44afc52d0a3525761b784810625256e0aa80b501e1171e2e385c1098212aa135c09500cd0996135807104c9113e22785cb0bf9148e291853492b30eb420a4957815e046a4aac4611251254e17d83c292a30e9c29b494f874e0eea4a6c5110a65252e1d383bc92930fdc1de4947874e0f024a2c19f050124ce1368932928714bc14a494186020f0a49fc053021524f61d283bc927709b41404939868a106249bc3f7077524d6183847a926714bc075829492630d14209492f80a60ce2496c46308e924ae1fa83e287e30fc41f14929860211d2493c46508c60062492c3a70825248e26d807c9243118423b45b78b6e171a108c17d042104ae0b4812a8f6b024c03e414b869e0d4c16e83608293052c0a487b48f7721340a387ba8ab70c4c2ad8042923f049c02f491d88ce12d248dc02100c924660aa80b50235245e14280da88b70ffc22d41af8a36230c00c8463035d245608d811d017a104a0bcc21b02f2080214fc46f053d244e238851a922314a42a342e585ce0b9428d490f89b2151a47ac50f0a6923061bf831e917313842a345f188c211d225cc4cf0971011603f801b008917b60af82c68bd7090c0af88fe8bd3057c2ee45e787da0e9429b44d189a201f22f0c0ad01e1177612888c08bb311340b545d7918606aa2e9c5d3058d175616d831e8ba709442a3429986e60c7a12dc2fd08e908be1ca850c840308d412d820082670b8416f851a821f04cc0148093045e018a054c1250152043a148c2910a260a62001c0390005174606788b8821f08ec087431586ce23d2021c0330085080602c8200862700e4189405f80aa017a188c039062106d601c8314806f00dc0da40e3806a038a06ec03501b9037e01a80de81c300d407040db806a036a19ec05b0679018602a8060867f016c19f45cd8bd617522c0c5f10b0116862f485d68b3f16842cf45cb8ba617422e0c5e70bb916de2f385b68b3316642e645bf8b3217022bec5990b7d14862e585e087e7172c2ec40ab815600d42f643ef8a420fba0e2c03f0389073601f81cc839300fc0e441c7807e071a0e5c03f039503c601e80f0853f11b400c420387e61484299410f80b2050c14f8203021d0c7e020831e840715f4101490d887e1104485c3ad0831162e267854c8afb162c2be45b58b3216d2484c0e5017d241e0bd81aa920b0c741f2490385b223a2480c3ff08b923fe051837500f923f61cd845c8b4b026c03e455b8b4a156a2f7c09700d116c62d385ef0b612376015806480db01b446e80dc91f700a40354397872e01f210bc24b042d15c62b8806c91f300ac03148f7889615a2024c03300910116019804491eb112c1c448f382b60a4a2d1c5e90b4516be2cc85ae8b7305f40d3456980da0e242dc856891e3091428248ef82f6069a476c06f04c515962ae856491d7107420445f5807e17d22efc24104c5164e2f885928b17177c2c545678b7e16642b3456b812a08b42b548d98306091c10b45f5848223622e2c5f70b2317c42e2456f8ade01b22acc5590b21163e21085428263024c098458982b60b322c3c37700f9154e04885528abb17a42ae45858bea164212dc5890b1e096a2b1c5ef0ac515ae01480628aab00ac03345538042018a2a8c5af00da15542b840038b0a161c2a885530ab616b400140478ad601b2001c003008d23a603683130ad616a62f485a891cf02ac2b6458f8bde163a472c151059915b62b6806c8aef17a42bb48dd8aee17a42b5456d8ada15e406d400380060c4a098c13111b9238e0ab82cc8bdb050406d42cb80de0b2a2d2c5ed0b49238612182cc8ae717bc2b948df8bee176e2f885da8363092410941a98352003c0d848dd804e018a46dc03f049a23660bd81c48bcb00fc126817b038d155e2ab85e4859701c416642c9859601dc16448d789aa152229bc2fb07750fbe1f78536830b06140c3851a91ab0fec29948d380a607e2468c0eb052d04a60868128919f057c166807b0881233646180188ab315642cd45c98a3e14d22cbc5c90ba6165a2e1c5f50b85232e04f82629193004c00a84708be7092410745e3848e084227fc53f09fe17cc2fa85e2918f05f4113820e87cf0b8c1f348c58b5615e62ef857880eb01d400c48c382fe060428d48c1870601f245fc0b3076d22f60a9843a8a73147c29c48bb80ee05d22dcc5ed0b7122e6063819500310f9e1bc834a87c30f9c28883e0887b067c23e4439887a01e421c48b786e20d2a45ac1a503320062459c183041d0e3e1c7839d00f922c62fa85f2915f1454288849b092a093c0e248ad87520eac00c48ab85720a82454c41d080d) (ReplayFast.packedGroup 6 0x290e180894e948312442c44a3f835a0ac40d545dd82be17723ddc0810f7515b601a856c800b00d40024a3d804a233251dc31d07ea0cda51cc52509ce152251bc47513d225fa491c0d31291161e050858689b31364491482b848a20aa51ac42908b128ce03b807909dd20b6139882c9463039414b426184c214644a14a2f8a22144c05f40678122019a402c46305f211d216ac80510960b54401459d8b3a0b5a0f5c29103d611dc516c5170a1e0a52515c29301ce0b32514c48f0a35289e0af82cc944b239408046c18a5a126a2a0c6b90a821b02511c46508ed26c629789b0944305ec2f5459784da2582111c1ff044512ae19d84aa869f0d3c5098596943f0be41d483c0943b133425b4823853618ea40fc81f105e1d9410f8822903f207c10d82210ec1207e3ad821d103d18e615e82bb0c71286e1398984940b0dd422041138226281250cc23f042526161d68984942701ec5094a17847e091425b4a1588c21c5c26685c5096d23b603b88ec85970b2c1218262942701cc131421582fa08524fdc51702fe27ea508c2dd0031283e05380dc941b0ba41a54a0b81d617ac4a18699849a071a342c69905721a12088c1110829165e2cb834e938714b4139851a85b70b6c33449af85761a2a1e9c2970172146a1e6c3cd07a6230a416c52f135d1ade25d84d3041d19a61378271003109ce13986688cd70574084466984ea00620eac84f0e8607544164589849e071a29fc2970a7e0a4a2a0c4210d6d14fe1248588876314bc1d882750a35107e2a0853f13860aec335841f0cd105860b6816094131464149484d8d1e22ac33c4805859e0b443fb47f98ff20b3c16a88048ff3213416887f88e630af415d866c83a7074c0f481e503b61cc2058c0b10166146a503c0b70a3527060a9844082e305c44e04a05876a1052501c3b306992806296849691fb0ffc47e4399872624021c6c399071a01f22f1c4690bc527ae4f58018932f0bdc1e0493d87da24f2468c191033a006218cc52d037a11a418c849a8bd714bc46843af875e25822dbc4d5130e141c2f5850486b316dc1ac4409884610242a1444f889e150a4c6c99705ad122625f81b309110e5e1be898d06a50e2e1c5839693ff005c1db49fd85ca0c7a4fdc4750062069a4fcc073088127de292854893eb067c23c49b1875e146a252c42113610fce1f984a493e70bf41ae495f86f60d3243bc45f12bd20060d0847c86830dd41a0835c8897228440b844b114d12b625f84ac889301cc21d427984f221dc226880484f31124223880084ef09dc13c801893470e944d148e7806a239a4f8c3fd078527be19d89e493db0c044c049d58a2a125a4a5c3fd129527461b889d0835f06bc4ea83fb0a75275e1d3898293ab275c4ea865c93d714b4235851a8d73108c20f86b893d311940c9847693af06bc4eb8537874e14da4ebc9d70cb9279e232819708ed237e1d38031005a0f020d7c1af13aa1942255c4c90956237c2a049e58956237c264853e93c7014c19b49d5937e27541a949e1873614222d6c3f30b592776210853e835f27744e682ad035e1942478c8f10a1906be15781ae934f14b414b41af85fa0e541b084750aa6145c4d3804105fa0d8423a847d0a2a143c01481ae84c314bc07583e284bb098412e807c93bf14b429a43df875a0f7a4eec9d70ca1276e1f48538931b0ba44c646a18b921a824ebc9bf13ad12ae26484aa93b3144420a49d7869a27561b889ba93a70dc422a447185d611c24e8c9bf0699165e1b88596939f25fc23a49cd876a046420a49cb86e20d324e4c2e306f20d3230dc61b0536192a4e3c2510a151dc63b8876909fa1dca4e2c3fd0775165e1be85088a6f0ff429b42a58b2e0a921f0c0eb07c1270e15e8540938305b403e49bf85d60b7423a49ab831626aa4dec52d052526ee1be8504937314ac24a49b785fa26024dac39308a9147e22f851e9367066c23e49b1898614fa28fc51f092926be1d8851a8007000c08449ad85761a424d5c17d08ed26a60d1847a934f0e5417e83329323053403e496d820a0cb408040c3829a05d200fc01f0185015602a8990923f0dd44b647bb803a247a0a4c1490f750c56046831491df07b4477443f82b210fa4b4c08912d1259612789649167091c45949a5869e0d341d382dd0781121e03d834c8003121c00049a387da0eea1f0c3f507c126860bd81c8933f146414b48ef804a23ba2fac1eb0be9000e2f0810a80030004001499d805a035a134c52d08be1252021c1f1013609a200dc01b0085177601d80910bb9266e22683889237024448d491182fa06aa393c15912ad178e23580188acb060c2f1404380fe15940214721859a2444163443f86f6103c21f471f807a0a3c14481850a360bac00c44eb82f60732274c4e900f613aa096c12d00c91c6e1db851a8b3314541e04425884a16642bd471983fe22aa002c5ab0b5215e4023800501b91c5e22f8476893b145428783e48933127428784988ab70d1425a451d8a4a147219ec2d90679002e00587210e2e048c38f400b80161c6c09287268017049c09087188003002c000855a9333100429d49978b3e17fa28ec041007e135424e44b38a3a14d201bc4b109661252001c003006d265616e834a932714a42a449918472020c0234917828e029c48b498f875e2636175851a93170df425782eb0699)) (q (ReplayFast.packedGroup 6 0xe06288851905290d6619d8359080d0d9e2b383a100f90d5e01f831286a7143c49442eb92420baa106c20d12fe17c2193c15f0881081e10384ba844309444b340078116001a10fc2211062087c4124221844208744104245848a140c133432589d213c41be84ba863f14b414a431382f605da188c907056206b211cc185038d002616c8a74800f08e4023400586ca04ec1e48005000e0022002c13b07920012182c48d0926146a071c0e3118a084a0e6c275016a0a2c0e642ff891628a20e6c2ad0aca0aa209fc13f03990016002831085cf0364082408981122982171c5790abe0122130c57b0b5e06d2129c3cb036908ee25b83528403051c0bc41fb807e0a2428d8133017222b41db41e985b20c4a0e6c36711ed072e20c8442830f00ec2d2417980b208ec02341778266258a0b8c1470aa103be077831282db15ec2df83ea825305ec51f4109811e13f41c440ef8b5a128a074c0e70529035e05c89c2818307b4483404d89ea010a00dc07d09b2243c1ba850a801f124412783810036003c18f83790099003e101800e809b005c17381cd09760b14279400f8036057c0ad815100de1244127838101820a3416284f301ae03a428a83cf075a12ec1f38395001e194c159810905620c8c0318360801f0e5400782ff1482013419c40e9803603040af828d02b624aa06bc3a507e1030600d8491049e072c0ad815107ea25d2054c2bb0d1101b631c863d057218fa00dc18700da093c248818705c60de41c0843709e612bc054801b0182003c0e680ef04da250a060c24f0922061c1718379070210dc27984af0152006c1558203097a00fc33480d7039613ac159828101820fd40748053021207ec0b18153029a05bc1298959025105563988684825304a43988672825305542ce85810d921a4c094861682ab0b5c2cd88b1083d035e171866906ad02a601f847708ea0c140bb84ea80db12441bc85e707da0e941f3894f08620c8c20a814d02aa042200dc01b007e061c171849106f2093c0e580ef1482003c0b6401b8922061c1bc801b02ba054c1e8843107ce08bc0f781088037061c1c08491049e0de400d83e900da14341178327143a07a427581fa80db0fa4248818706f201b4077826080db07bc0c3838107d212441278379007e2594007801301d20424036817101ad006e0c382e30922093c1bc801b07ce0e5411781ef07ea00fc19c82ff015207340bbc0ef02db09cc4a140a9802601b406b80e902da0422036c0e9020d006e0c383810922093c1bc843709e601bc1d689310222006c12f850d064a07a44b284eb001e0194118401b8922061c1bc83ad02220e04127843709e624c40e784a700de13d4034806d0a1a0c9419381e912ca13ac007801302ee207c06b80e9020605340bc801b0ec21c743b28a870eb5006e00d87e9024a183200dc01b0e5202a43a0401b80fe006c10081250fd907a6077852f07c505e63c187230f021e243a5807f02f101b6248818706f20eb41c0824f086e13cc49882e30a0625bc0f7881d12ca003c03681e8903b0eb4077852f1255061e2488381030e0c7c17384bb030e12441278381063e005c0e685230baa0b9c23a84f30a52152c0ae829504da19720c3c491049e0e0421b84f30976145c0c381cd06af03bc4a1406d802e061c23b830c80bf02141ab836300da017a39bc36513351cb602c8a7c8acf10b4487438780620c320f4c37d06660ce41a683f50ea60c7a0f0c02f01ad01b62b38386801301b400280090621077e0ef881d03d21cb20efc1df03c21cda4fdc16f08ad06a64fd81a8950f02240bc468d8176046a339c67305721a32542ca171507134c2834a8190f20b4440949a38602268a53fc3f7128129f611d856c8e8f06f40fc4485890a1d1a3aac1250ea929ee16c8a7694f302141ab838682d7048c0b54a77807202144744a758b520c4a539c5af0ef129c61fd89528b330c1c2cc893494df00541d98a578832295c20949a9861626a246ec0a701bd0d6e1ad88dc94db051c50743a1874229aa293c5270a090e761ce8a6b82e61172534c46709ba12da1a9c2e9081a0d4a533c0b1003120b620c87278e4e104a035c02700d520ae41680188a4f0e0c41544378a4e10dc2a54a5f8a4a137424b4a1d875a28323efc3f7061905160a081450fbd019e1fc83c28043008403342a1857e0a82504c38314bd1d4e2338a1c824f049c0908752900f144450447fb8ff60b3c4034a6585a221c23f5c05900ae1faa3bec1ed02f60a2c12681c480030dbc0004779827a02342b847498e921de4091877c8fcf049c09287e694c718b4369849f0d9d29860f3804894bf094427748ff88c2285c47f41898312083a52ec1890be51e8e09e87a294b70b641b5831294b302e40784a5782b2046a52ac02508ea06b22ecc08d0bb111e60c1824703890de61bc82e3063d0bae1758419082a11e416e895e93a710a420a4427884e274c2094a5381d6042251dc053147528861368a21141515fe06983fd077d0b860cf89e9087a11dc14082e1005e031c00c42eb8a2a105420c82eb12bd0a8e1bd834a825704ac15c857f0b0a0a8a528c0311421293e0f6817b0389084e1b582d90621062e109820f031612d2526c461096d292e26784b694930d942b64a4789620d32475c10d11d529160cf81f694870ff4521403d807e00f428b850f052d) (q (ReplayFast.packedGroup 6 0x142423f803501320d9405980bf079206d42d480df0f0a1e2c055878e81bf29b443f884f09f614e435e40bf8f3a245c43d40b386ca15ec2bb85af01660f240da40998f32228443c88a5079229b41b78260806f0244196832303da0cac012817b00760a0c04c8799114222241e488dd147e15ec17a82fd0b5e084c44b8a1109d600dc08c8269149a121c0e3409985060cb419181ed02f6009401d809903de25cc0e386990b1201ec51f82f505fa29344bf834d014a02fc4498857107621c41b4808f01b7051c39640bf817e037c06d83c9028e21ea05fc365006a15ec2bb85af01660f24109883f10ba02ac43a40b3806a219c421887b0157023c100409981660cb401d847f038602fc1b280ab0af616bc0b18253036a0f2440b88a70132087a055c4df09160a0c048832d03da00940bd803b015628fc09688dd079207243f8412d83921dea05fc4df0916070c23f828301660244196832303da00940bd803b101a22343c98099147e0bd417e80bf03921fbc1438141015615ec2be85af110a0d8c25d80a7111a00ec09683c702d50a1e1be834b09d60732096c0a7111a00ec25d8885025a05ae4488383050e054c3da816b010a1db2143c5dd0ada1db427a8a7883930bd44bf80bd138502fe17e82f50a5a036405f84eb12fe270c4428295017a0d8c2f487ef028a22441e3812d880a111c096416b82c620ec438888506c61cb20b1c365051902ce196809102c60b9a048c1ed065605ec01280ff0ad20a2413a809101661a645404091851202bc05280150aea0a1c09d856905060cb419181ed02f6009401d80db0aee160c0e4888d0fde11342ec816b023e1db42a98091004e174417e81ac8393029409d808d015e09d40f6802502f60d9405989730fd60722144c03b02f607b401282890ae50a360da81e907922272144c56903da05ec2ba8287065a0c8c19585130a5a0a3418f81c704660b4a143c5690aea0b440f6802502f600ec14487c70d320a341438177016702cc063887703590a2601d80ad05120a3c18945698aea07b41968323065605ec23c85f5038a236c07a8233049e0b4c3f087d70f9e1f1c2d287bd0f660da404684fb007204f402c856885a716ac42b82d310e116ae2d582d310c6001443345ab90f2001443d457583da03fc2ba85f511b61fea2bac32d03da03fc40b8323101a03d43d683c90656204c1b2802502f600ec2ba81ef0d321fea2bac28308fe14b40da85ab0af2037c052857382ee25fc13e81ac89bf137c2aac1ed02f608de012831081c70f24071401f8b5a21fc00f82d11035007e47780c112e203e404c80ff10da1f843cf82ab046e0a140a380a7122e22cc2ba88470ae6016400f888106560bf41918555114a224c3b98085149116b606081ed02f6236c34c84df84d2117c1918474863f25bc07a831e87e3118426f84d287730ee445f43518a96115c1f8845485c701e41a542a785c6037209cc139028204ec0a387e482730a9c09c81430f510a9e3d187a0836322cc0d88292839b00fc00c81c7038a0ed443b411986fa16244ca83b505fd02fe1be8a46806f11e44b9852d04e600dc46c8351039a04641da80be82af055c153868c80ff01fc00045a58fb611343eb444b888e112a011c03b0046299a09ac0c5026912fe45184f910c10d7e02c8235008d09ee25f827a86bb0d7c47c835c89e710a427944d187fe0e6c47e849f08a90d6e29484290a95097e17d84d0842f0ff44a9419b84be066c4908507056a066c4d9850d13ce0d6c10b459d859a090c4e344df89be2472126c381049a166a2a1c54304060ac44d1865c8a870ac410186528a5714ac3fa84f9102914ae27e84f70ff913ae28b8275139d128e4c5841287ab0f5448c895886b30afc2a140d1870a0d62064c0c901a200620b5c13902d50fc605084ea86db14ac1f8425386da094a002c08d00091096046873686870d0c537436b884a235a19ec36b0679091614584a283df09040f740c1804a0302051c0a3048915b62a28a0888cf119c52f435b812e0d6a28ec03b14790f4e13a83d2884b14742db412d884a283a049c093025912c601688cc82d702040b541c98392071c14182330ad9084612584b10421166e288899e8b030e4c4f9456781a624f2066c0cd0acb0ff44a044338866243a2acc3390baa0cda2a0c9990cc1149e49384748a4329642f083bc89e70ffc4da44eb86ee0882265c521099513661d388df0bad132622e832b020512fe25f86d909921b7225fc4c109861b5a13dc6db0dc212fc36f42318a560f9205bc0b704f5085e11882ad042d134e25d84b5049613c224fc5270a19122624f848884730a5414b824d0471076e15d858e83a3076c0e844d1874e0d1441683c085b7149421684e50a8d010602082da897b09342f64225844a00940f885c5055616e20f7c1ef038d12be2e9854a8947056c12682c6892707fc256449181a60ef428c83a907562344140448d84da165c4f540658e4e242a013c02700c910de1da83b31169107e334851a87e30fd448242b9857222ac2ac82d683bf150436641db83b6077a0e8c1df03b20744397400d802600340d543ed899e15221f5ca3713d2249c4bf880087c7134c26843d186120f021e7c26d019e0a021e5c02d004a041a1d2c26d0bd5087e1bd873c8437087c3b3875d04361d8a1b0c39306c10e8627b84fb10d5) (ReplayFast.packedGroup 6 0x25cc0e386990b121424141852300f6298c02f82f505fa0c044bf8273014a001c07f8295006e28bc0308093001213dc27e877110661efc428808501b5002628486b2800f05ec01d801d03da00144d08523065616240f7850914c625fc0528699038e01ec4b9830100be08cc141801f065a0c8c00481390046001c35940358a92110a003c52b097e00d402182d901c6001a021c89909f2216a01ac85309f2222a011c523065614241968323009a1aca004c0af020900160028555007605ec0f6832b065a013c00f852d004a0c8c00482f512fe09cc02181a709160ad4011803480870acc0638035852a04142f4845502a205d2004c17b04d20c42002c17b03da08dc191801f065a05ec0f6803b115e08c40e2824f046601ec03b88db0bea11e423f801d004a11cc17e897f00be1254052852500860184002803509ee002407f8a2f012601643dc884b105e1d940a38285010a1cb202cc2cf10de21cc16c81e501dd00d6030887d0fba2114447889f10d2051c01a805903d2023c2a840058646017c0308473092a149428f830105fa0cac284832d046211fc002808d12360244222809900c6217c428806d0ed1018e27e80630211026627b8683053618ca048c0610a12110435984fd09ee217c0a4877110b2016c53d408d818a28bc359812f0a5501b642c87bf00b60b640a38a76800b0c8c28f83010656142400286b280c30d9403040638b7a1684250406186d20d8c44340098012206440788030fee202c3d5836900b607a4047803902e10026030836900121f4c3e287cd00b607a401c8a7280130da404680350276002442a8883107215bc25484ca801304ec01a808d00c6212c439883700120d7a031c03500c6026c41e4063827600d4046805902f204fc3bc85a90afa07a41c4889b088a1102030c08d10fa1f74422888f113e04f401a805906ca240a026c52b09fa13dc00288688087007c01b80c7009900de01b8a2e800b13f427b87bf000a216200fc01d065a0c8c0f6832b02f6009401d80f90efa007c021806108f217d40e289a1115e01dc03d824f0a1204a4239830100be26e424a82d50a4a018c22086b3083614ac16887f904f2077a031c1cb08b5018651f80e512fd010e29c8523134100de0f6832b003a00dc00f877506461e4419687970792010c012817b007601842fa81c511b622bc3c3824f0f1a08c4284879b09f20a1433a4061947e11cc0e4404383da05ec4d086990b120a0c3c6879b028e12041b7826101c100de0bd803b03da009402181ad12fe02ec2398037003e0cb4191832b009e04140a6804d0506148c0e481ef12e6071c34c858900f6081414a850900be0ad42948175088a01b403088a31082018c44a406180c20f240b688dc80db1ec43ec87d100c712a4330406184f6222a026c1ed065a268429c861a80870ac401bc17b00760074060897f017a23bc01282f50cd211cc00f832d03da0cac02785df006e041429182b3029a030c28682ab023a115421484270392073420783f10b12010c0f280478c66095c30c404384f6219201bc04f0bbe05ec01d80c112fe02f405282fd004223bc01282f508e6007c196832303da0cac23c81c511b62684155807b049e107c02f8525006e21243db886110a6216c0a3828501c500de01b82cf0ed6087441a403780da1bfa003c7cb0f621edc3e187d90072257402c813d06de16a4003401f83da05ec012803b008500761958037003a007c3eb4043816a25fc188401f865603e4409877d05a221e200ec555003e093c527817b03da1624245847f091e010c0268323012200dc04c8365004a00ec17a82fd008e13ac4bf83b1039a07240fd87770faa1ef43d281e9011e169c2b1801d0ea208a4010401d803a0494030404785ea007c1278a4f02f607b42c4848b0086013419180370132009401d84eb12fe035c4bf82f50b12122c23f824f06ca00e43ea87bd0f660ec40e681c900b607a404782350f4a16a40238137028a050c1c184430a8a1f1a00fc043009a00dc0f6832b004a05ec01d8509003e137c4b98a3f0a4629344bf80e50faa1ef43f087b3095213ec36e401f80860134191832d012200dc0f6832b02f6009401d8479038a236c4d088af00e201dc03d85391472186c15582b30562030400f806308e625fc4dc80a701f21ef43d987c70ea2087403640a7877a1424082845d016a243420c86b30742112c0ef409b80b629cc0f4404d83da05ec012804d013611e40e2807b0622017e16e805e81370b740f6817b004a137c4b981c700f628fc02fc2fd149a0d32026c2dd004a00ec0bd8a1103da093c527827302320bf42aa404383da05ec012803b12de17d41208a3f09be0bd417e8287004a07b401b80430bea02440bd8a3f0136177c10c896f09be122c1168241009a00ec05380f90eee1d443ea81c9003a1e94092805e814f1dfc3ac8811039200743f3805e808717d40f68091004a05ec51f82fd05ea026c2ef821912de137c23f822d044a0c8c196803701320d94046804309ea135c3a984d5069a029c2128389062a1f6c453844501d6039c22040a78b7a16ec2d4856303d21e543dd876e8087090402140998f9e03e43be8a65101900de048832d064607b4195817b0076036401b84790bea071446d89a1115e093c118809911121e4c4498857107621c40538369011e051c142872c8133)))) (q (q (ReplayFast.packedGroup 6 0xec28d88c901750b16238882c823b14a4062803b028603944848295058a0472029c05306090b4616889468137133c04d854686171b4435186cf0daa12ac363430980a60c144cc830782321aba182c0d3127a0ff40858107029e1482181c3ff0739000e335800281ff0c2c07f42f78d2207fc32342f385e61a1a03ac2e500ea27f2179c66f0c821c6435240c18d620304345407180e201cc27841f988d207e2095c6a90d660e1434e410d821a04aa15ec67305760af433342ed8d6e12d2114c34904510ba610782c083b322dc1f3832e824f107435f400b8016076409342e7900a0362170c99509a5026604c857081f303e439a84810e710b7e23781aa85ab24440a342c1864a12da0a3c0b3096d03e62418484818307fc32240ab94660e0c22040a181420e8a04ac0950a5209e40a34015812a14a407c8429015602fc1be834d0182005408d40f985820d6a057c529015501a604a82db00d203e4057807c854b25840a8813a84cf0ac413340db81b6251201fc03f050108f6069823c851f034c10b426787fe26dc17e858107260d841bc8553066108f61838267047a0a3c1e04269860e253a07fc2f901fd099e49a82690b3108ee1bd823a82af144c0ab409388d6024a11fc2df077108f61d4899680cb0eb40324001847a0002118c26d141507e617685110935055e28c815713a507d6099802f805e0c32070c51907560ea4070828083e703d40f9404b8a32265c13780cb07a203fa020c0d307fa014c083893f029e0a9404f80a10e8e07e402582e1147608c452c8041060901460c880508373097416a4051837207d40fb818d047e0144133426b8982277206dc51704de09c406d89f4845b08b413542e187fa24ba130c5e704c10b561bb84ee80970c0c1fe804b067100b6181802d0785049e3a481270eaa1f8a169c19904a5049628b826f04e2036c23a4119823209c409242d186060bcc07f42cf89322724209851113a90a9602980d307fa042c083814f02e90a7e069894a804317bc01042898a1e0a22147c3ab01b1055e21481570a950a360bd81c68513145421484a3015503a616280e8850f13841a5428581720a520d6c0d7085a06b2141c517047109e616184db13250986180805307fa098213bc477018e04da0d0c9e903420062064c0c5019109d607a859a8023005c0084273860211f40cc81a5018a15fa134c46308ca032a130c92d0531004600a801104a50976038807b07450326064894884a7036c09b847480b30c041fe8058849f23941484059900a11d428a846500b1092e1a08440846f01cc03c8174812b14a41628094804300ac0108338846b23241d84233802e00440d5423187fa278a114c3a71059089603789f884430b141618200843f0e9c28d420187220e7c03e40d5801a0eda065c0d5019507b60f683bd07760bdc06441ed8752031406483090785072e22081590831020607583f500a607a40e581ed062e020209ec1730279072e02981ed03d2080400c80c712f1032e065801881af0ffc0e680d70395087622e84570856035a0a4c52d037a08640f48148843309d4518421382a2010a106c0ed01c1080602981e903da039400c41fb8842113a0f6c1b7032207da0f4c19d079d079623388b314d105c61fc817083bf07fc0ef409b899e026c1f641df86760434152840a839b10bc4fd40bb82860a0204dc0bb0135072e535807c835b06b42a341c981a624ea0e2c07111750256217854a80d30b0c51c4063812a01a201dc03b00c506d601d8990810300ec04040438076010a01bc03b006d06b601d8350803b00ec00e4059807601620c5c03b0961032601d80c8831300ec26841798076127a0bbc03b04b905c601d849082db00ec106416b807610da0b1c03b043d054601d85e2829b00ec20f4149807612320a3c03b06cd051601d83e2828700ec0bb413f8076294209ec03b0441006e01d801a827700ec4e141378076249a097c03b11fd04b601d8586824b00ec170411980760faa084c03b143503fe01d866881f300ec1c640ef807609ca071c03b0715038601d88d081bf00ec13b40db807625fa06cc03b116901f601d807c81af00ec1c7401980760062062c03b1159030621489d31406105a05fc915082d02f6289851704de0fb42f98a4a817709240c580b514b9026e25c809b1495004e00989fe816b1444506808b117102ce01d829e815f05cc51a40ab8852151a053c03b032223442368042813711b415140998b6a0cfa049c1c1140101fe11e807e807f14641e0403d833e248201dc9990c1200ec302803d1252181a01dc03f00760a6c3008a450c05024625a84bb04960622047c46502f611da046c475147d015e02b88e6811710341bd8a0c810b0434204408386de06d2040c52f07ca127428c801c80db095412c864880c722b41e0401d936220aa003c6770536189a002c00503da009400e800703da05ec012803b134203942938a3e80c301843d380830e99018604580810e9d017e01c836f11d1007600281ed02f6009402f801d1302018202fc00503da05ec01289a10d32017c516847500c30ac4483405f945a295202cc0c9077d013613682948087146c01bc3b507660062011c67d053618b200fc60b0536184200ec025035a117c52a400985d2165a003c9810251001600e832303da0cac012817b0076007c00281ef1342) (q (ReplayFast.packedGroup 6 0x5c136893b056214a414982c303c6019451f806f0302007401e80730a8e08ec034843b06ea0142039c01704da14a414982c30562159400e803d072e13b4039837700a30d741fe83c305de014200ec0171276159400a8a3f030214a4158826d003a0a4c16181e30432085c0a3409182f617942c489928103038c19b406f802a175a035c23301a9006e03482630035009600a823303560e1c012829880d301bc224405180a21b4200bc2ab002d018e09586fa80a7031c067801880a31aec36386cb083a1a8c36986c701a21b2a020c237117900fe4618912805300a411640178566005400b8052803f0a6c33f40178ace0ac400f803f002e235c4c3815f058e01ec020829f0875012e22f80ff043d00fe020803f04e601a2020c0170a4a0b6c1fc80d3039a14841de83c3095e14542648173014e139c03e403f83ca005e1588017002a00fc02980d3009500fe02080170a26018c01f805108661abc138851914ae034c4d2403f807e018c020806880c7010400b80510d5e09bc06582d080a300fc020810c807f010400b8157062e005c0ab804104de145c2898519002a02f4171826514c6028c028803f0d5d014613e806b043500fe00a83bd078200fc00e80310fbd01060928017802e034c00fc01500a5005e140805101021abc0208217002a26840c7829f002e0d3c00f80a300c602d2020c217002a0a7c0348265046600344d0862d03a600944888040810300542b2805280a30a0405d8189002a02042798015010200341ff839307320c0c0e68455021e0d74078842d02c60f2c0a584e300a102061198081085225f41c3809107fe073422a89cb017d02461448091068e08cc1ff81f30532138c01280508103036c1198081070e08cc1ff829903b2009416f80908177005453f80528167133c2308a4d150a078c511820e8137133c1ca850b142623b421d858b04861c8200bc4cf0136143c52584b50492162c1bd82a30876005c03b820e80c7095403180b3044607fc2c685c30b0a0bcc455884d0cf622a433b40b58c5218c4305861f03be1882059c29b0d01018e34a866d0d1e1a1c34b81b30676017441480630ebd028e41186188103252428a80b501ae12d2029c67105361892028c00d05a901060598146803b287c119401585560c24040801d0b920074029801504da010400e81bd0a4a08640f480510146064410940a384da00740de81f7134d014600e81bd0a4a08640f4893b03220c6400c4015856200740208015130e235c21a84bd058e090c4694015802a007429280a3018e033c0a8805104fa02be38b86ae80a3010400e80510085028e00a80a280d31854369864705ee1b2c348867d02d2095c15c4041803a0104029c30904da14b40de89a7137a07a410c80e7059a05441288496808300742928053037a086400a80e902910056159801500820072029c053060d005600e830904da14b40de80ed056607a410c80150176064401b82a4802b02bc03484dd002903b6184801d0a5a09b40de8171043207a415280e986320eda053c52513ee12f424b401d814e0072070c1430669036e14385950239028e06d86ae80cb14a4074403d8a5206b201dc31308f5007608c86af051e0acc155803b06120c2c05380a3003a09b41d6852f00ca263c0f7803d01a600bc19181bb0452250c48c83d501ea25641ed8334814f148c18440a381da0c2c184826d014607d40708191033e067405340e18616028c01d830904da03b40fa80bb036e083410e851503d2038210ec82d08e2146a106c43d08ee0bd428a81ee83eb028c076830b0a22143c41681ef05ba27d418241f387fe0c0c10e41ef905a0d344af807912ae1052051c0ed04fe03b401d830904da0ac401e830b01a607bc0fa80bb116607cc14a820d0a2a12ec1bc80a2841b02b441683cf0e3d07ce0dd81b7079e08320f7c0ed04fe03b401d830b01a60c24158803d0a2220b41a4802f06f2143c0f980a303ee0a42051c1b711660ba425b80a303dd07ce287851103e608a2076c3091276067c18f830a814f00dc1628042803b0c241368985075a24ec0c8819f003a08d42388a56803b0c2449d819d032214bc136801d014e06ec076820d12850c8e184827f01750c2e1848523064600ec08c831506150c1618286ae86470c14184803d0a461aba182c0d3061224ec0c8819d06090c564d686d485d306dc0dd82e8807712cc01d80d3060d035e27184e101ad047636886d30d9e0bdc256403b862a14a4136811d096607a449d81910076251435741ad87fe06b201dc94500750c7e14f86ae85ef0bdc3684287850e19f218bc6a30da21a4430a86c703be191a18ac053023212cc35742878da21a4438c8646823b0c5408e84b3050d047614f893b032207a4136811c862b12cc0298287807a1aba086c6a30d22185433e86cb0d8e191c02e810c812312ec25a84e303c500fe04884b7007e13844ca4147828e0a1c25d42e3841e17cc03b807b09c600d42a742498be60924163801705c50c4e099871a841b00dc11441f781ea07da00ec19d032209b4297801d052e11b41064311828a12da182c0c512ed02ee136829711e602ea0f7c33303de1432051c0a312f508a64718a270829032e11480ca817709b4149893b0556238405d421d80fa05bc10e41f384a2092425b40e1808606dc29f818c817707cc14b403b81c2) (ReplayFast.packedGroup 6 0x17c42828507132a10d4097401d937e0d344af837d0a99006e2f889c880270abc0be820f0b8a2a0c10a400f8036004a006c3d907ae230a005c3f512b50016005806504da00341d78933074a07041018053055600240028280801b002c032800d007e00ec511400d801614bc0328015001a00fc49983a501d6060c0df818505560ac410180090596013c51383e1001e141a006c00b0a5e019400a82b3007e00ec1d2818312760ac41328203003a298c32380750435002e005852d001a117c032826d0e2e260401881990086277c0048877028608fc1e9806d055600160028068802312cc004400d80ca0044069800d0d5d0046032800b002217240044011801a1abc0328015056209b414082ab007a002a006c5c900170194159800d00ca09fc00680650016033c13b400d80ca148c004800b056209b400a82ab050206640d2801100d6099c47d86250d6a184c4d78645001a095437382cb0dc90046032852300120044016826d05020aac0828107038a0014127401180ca002c291800904da0a040cc82ab002a01e4008850f005a011e4b68474805b0194005826d050206640d280e504a50046032800b04da0a040d28199002a0044039400b8a461abc01680650a46002400a82ab0392034c158804707f201444a48067100e002c1cd859c808f191c31686150daa1aec18a86cb04aa163c0b4898c805b01941588523005a1aba00ec93b002a002413680f7003a0a5c11c824d12e60b04023402d80ca0054291800905560724069823300ae0ff414f802d077a0f0c09485110a2a013403d82e1008d01be038806f126d0076287801c80f3071407d81c7049d01ce077801901ca086434c829480e311940cb847a80df14544d480c4809f0934027406d850a146a035c3f90192031417c83ba80cb148c32e805980b2194a028c17b00a101361368a2b0099011e531804680a316240e3824113c1011e023826500a100f601e852d02520194149405189d20142034c1c305162892032c1ab120e269c0ad82cd04a2024a028c27b10d9013613680510099018e39587570fe61ffc03f880880af0ff417d81ed053205ec1dd8275078501462f28296809f0b341c0404b813e06d2020c95107ee0d141d385e705f6249449c8159049500fe00a823080770054510403586a62352017c14100ad00961a381ae803b1454141401b868a156c10384d3070601e405f40178216041c0a780f080270d142ad84d300e20ddc1ae400d8d3a0174322400b82de27ec0ae84c880130acc155800906d6005400b803500120dac1588017001209e413680650a520054009843300360a34149800b00fa088402785588017005c0048013003a005400d800d0a5209b413c828d052e0a4c032811b09b210cc4fe80f701fa03ec00582210665002e00a823300620c34117856b002a18b400586148037005c00e80728027007400480170a5209b400a8013001a08cc017803b00360edc461803f0136009200dc03b001200bc00b852904da005413c806501a6006c2a3890f00fa013c08588cb025a143201dc009003a004c01780170a5209b400a827904660034032801b0a8e133c01f83fd076d00be00b83ff0129004e00b800904f209b40328529002a24ec009829701ee03cc07a88fd0036243c4fe8335002e14a41368009002a019413c801d1276004c14b80f701e603d447e801b121e27f40698133010200ba00ec01700120074294801504f20a340d2821905a50076004801704f2005400e80171276031c06983cf0a5209b401d80b3036204dc0c680428077005c294826d0075007651181c68013005c00e800901d624cc1b6831d0a2a0f842a289b880130ac400e804b002e14a4046800900821aba025c01704da0074046800902d621da023c06d008d010600a80d309b2012c4a340098562023413f808d0012001400e801704da005402082ff00d201ac004801d002e09b40468005008214a426e806909ca070c00a826500ca0144072804d020204b4087813d13121894036806280d300542b2803d0251010629489930a8e0914083810108a60102004c08d003a005c294826d00d2034c067806f117e08fc00482e503f101be136887700dd01a600b826d003a14a410c808f002a02340288233076e099428e806880a3117c0288474811f005400b826d011a0074294829305860864132806505ce023c360831b00fa013c0e9862c811f145423581430781023600b801d1276034c05740758aa604c4529401d802a005c00e80358ace0e94118808f0d5d007600b8015003a024401a40739276034c3574035802e24ec06980350d5d004e49d80d30a52005403982450a921624009818480e709b400a804d0472004c34c4035803a005c13680650a52005403985e503320a340d2804d0b1201ec072854f01b204dc01a83b30a3501ce00b893b079e09da00ec0170a5209b410c8297003a033c07b80f500e602340ca807501c1023600b852904da0a5c07a80d3002a09940344073802a005c294826d052e03d406981d10c4900ee09b803a80d3074c312401d80d200743574069802e09b449d8529043206640d28069026e010a034c01704da14a410c893b003a014449d81a50332005409b808c80a311cc189401d802e0ac449d852904da005400e821f09b211cc4a3401d802e24ec00e803d806227c200ec0150aca))) (q (ReplayFast.packedGroup 6 0x5432e401f803e0fec4a68982803f007c10b80d30cb9007e1398021136e098200ec9990cb2266400a80010c51005e0cd802080030a6c0e789990001003e327860f00ba18da002c60b02d218aa001c00306aa0e1400784c7098a11141e28421000a13d429e80170872247c201801d02ce059400f832708821bfc0ac815d057e1bc401786ee803f0dec1bf870d0e0e016c01c82d9013100761e2853d088a005c21c840300060d5427a891f070a003c26284c30842001437989c106f60dfc386801d0e0d005e0018355070a003c26384c5098611141e28421000a13d438880170dea114405085cf06e60dc42c887090e1e23ac00ec2d90b62296a00bc44502ce059400b837306e21c2438782d900b6017a00bc3a312d6027404b86fd0dc61bac01980450aba0152007c4f5084214f41e2844513ba13fc2fd85fd0aae172c2808451001e1c54388825d06ee13c41d1847f013a1b8c04481e707e61582007c11f123e0894389838308820564378812102461bb401386e8800b13d429e84a70982001448f80ab0e25001638a81b90e21000e00283c50a7a111421c829d08420aec0018700800b001400f829d001e1ab413585ff0ca2167c00a8623015205a412c82d6801f14dc00e4005800a003c00f801d0a7a076c2fb801700821aaa002c00508420aec0b489db089d005e007801f0b2223ac3614005803a007c2108017004617dc1ac80050cf9008e2c888eb0d8d005e29e80410d5d003e00f801d09ea047c14e83c508fe130c25285f70b2223ac011800f0d5e097c363400f853a003c3538a7101a6195a007c11f0a7a11141a28041001e14544988939002e08940618383119e02a42e04023894a17dc261859111d6176c00f847f003a13d408f829d084214f41e2844509d2008c24989e50e2a10e41a188c10e160c3c19e85b30b460bc438282fb0ca20ac432140238d5a1b144eb86d0803f007400f88f504b5007e00e89b705fa13d429e801f0be213a200fc9b7002612942fb859111d617e42e6859309860bf414e8421078a1114002801f054207f4526802500461ac4060848913661892012c53d08721c52011c3fd04d1007e33c8a430ce10076011801d0d42007a011c01f003a00d434d85c9003f1a8c00e801313da1a7200ec4a50bee1644475801d0d3e1a8c521869c803b12942fe85cb0bfe167c14e84210a7a0aec0b4852308a20b5c16484fd0e05006e180806e800f001400340198b8e101a004c9990cb50006002864b0c3a002433e82b10c760aac0aa82c90cda0954000868103fe1be450c86f68003001430e82b10c76095415580090592055423080190df219c4132823d00020bb200cc1991241005e0e584388027197c00980150c5d004e002801e801b0014011400b880610e2001c0050591000600089bf000626ec1a54003800214344df8003003a003421f8411002e002c4c0845f006204ec2fa8013142a1d4c4e6816c80270d341be82ce8017005c00684110006007421f89bf0002002c089811101b2068400c81a914260d342308a170a36061c00280130a6210042ac40198346065c00c400b802e08ac00b800d137e002c01b8029004a006a014c9bf000200940144037822a068447640259232255c01240298be20ccc1a681f11425009615b8473137e0054509834d142e232c023400b8052005c0068003003a10fc4df89cd022e03640d0899d035e00942308a17030e232c023810b000a002a014c0010a0a262c4944021800a186a00bc00108ee262c282400d802e11dc00b8475137e003420a85110a3205ac1da81a106ae201c28885350c35005e4df851508c2257c20a40138406186a006c40f01160bac00088f10a0a262c00e800308ea0b74018800d045600540a6827f01b2098c51783dd044900360008505131611d4207808b05d608ac10882dd02f223c400684750062004c115802911da068409a82b68027037c154400d88ea00c4115837b0006000400e8441030e05dc0d3800d079a0cda001c0010a1a1414478837d131611d423b89950062004c00181791201004e207804b08b1000e1158459082a232c0c98036800300144e885f106520c841b889950002000c1ef837113a2118449085f1132a0b7401880030042004c19485330656005c05681a10c35005e2f889210062118400b402182d6053200bc01701be008200bc51b0172005a010c17f016d004e4e885f10652000c0008371132a0e7c2308929065617c4490810700620b7423080b101b200640c581e102fa10440b0831080070e7c4e884610be224841b8899500021444001817d0332065c188811113b2045c15b40038a220dc44ca813f082a045454282008003000c09783710be22654207892100620b74230808b003a0c84195832912520e6c1cf8201140a05141888247041208141058109027e004c010817500020f745034001814a0f1409c82bd007a000442887450f9225a41534001807a018c00080dd0af615e42d7855f00761cfc3a180f9010500ee043804880031c943e087af00c20002001c3710be2265449084610116007403b815302ba10c419583290006141c26680050a7600ea01ec1d5007a079c0ee8826807b1cec0eb8732807714c4461813f0162040a016c61f057618d2001c5f1124200c42308503096e089c46389ab0556069c0f58002803b00742c584cf06f6) (q (ReplayFast.packedGroup 3 0x1600f8025001a008c00d86550c9e199433180090009001e011801b004a062400b8013000e27bc0104007801a2554011400592aa0082001c025000600a4011400185660002001c0030003008c00d8001002a0aac06980070c6a187c016802f003a006449183e9000a07ec315402f8046006c31380850c15007e00f802280530334006402786022712011c653002a008a00dc9a307de003200cc01d0779005e35c81270d99000e001865c80130cec211801880070ab4329801b0c9a0ad430780170012199433180030a861952012c4b3002219740088058804700043124021800218c400a8540803b0e9c00e400d801a) (ReplayFast.packedGroup 1 0x4cc8003000a004400040058046001400e8027001900160068023003e00140668023003600940068189002e002c3278665001e001c375802b1301)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13843 : (runProg 6 (evenMask 217) (s13843,get4 s13843 0) p13843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h58 h61 h64 h69 h76 h94 h96 h100 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s13843 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z7456,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1046,(R u100 (R u76 Z2288 76) 100),(R Z4182 u60 60)⟩,⟨⟨(R u7 Z336 7),(R Z7817 u116 116),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1338 u92 92) u122 122),Z2619,(R Z5504 u60 60)⟩,⟨(R (R u76 Z593 76) u92 92),(R u100 Z1752 100),(R (R Z2902 u54 54) u64 64),(R u58 Z6589 58)⟩,⟨(R u65 Z847 65),(R u71 Z2022 71),Z3452,Z7091⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7510 u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1088,Z2407,(R Z5146 u60 60)⟩,⟨⟨(R u71 Z369 71),(R Z7844 u116 116),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z2687 u36 36) u50 50) u60 60),(R Z5738 u50 50)⟩,⟨Z653,(R u100 Z1845 100),(R u121 Z3047 121),Z6733⟩,⟨Z906,Z2076,Z3620,Z7173⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7678,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1161 71),Z2452,(R Z5266 u60 60)⟩,⟨Z440,Z1592,Z2827,(R Z5821 u60 60)⟩,⟨(R u7 Z716 7),Z1899,(R (R (R Z3233 u59 59) u61 61) u64 64),Z6852⟩,⟨Z958,(R (R Z2187 u110 110) u122 122),Z3732,Z7258⟩⟩,⟨⟨⟨Z269,Z7723,Z269,Z269⟩,Z1227,(R u121 Z2538 121),(R (R Z5413 u26 26) u60 60)⟩,⟨(R Z518 u12 12),(R u65 Z1695 65),Z2865,(R Z5872 u60 60)⟩,⟨Z754,(R (R Z1976 u110 110) u118 118),Z3357,Z6978⟩,⟨(R u28 Z985 28),Z2237,Z3824,(R Z7292 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z7460,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1062,(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R Z4686 u50 50) u60 60)⟩,⟨⟨(R u7 Z340 7),(R Z7825 u116 116),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1381,(R (R Z2635 u49 49) u59 59),(R (R Z5545 u42 42) u50 50)⟩,⟨(R (R u76 Z597 76) u92 92),Z1756,(R (R Z2927 u116 116) u118 118),(R u58 Z6641 58)⟩,⟨(R u65 Z854 65),(R Z2055 u36 36),Z3519,Z7124⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7582,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1108,Z2430,(R Z5170 u60 60)⟩,⟨(R u1 Z392 1),(R Z1499 u125 125),Z2735,(R (R Z5772 u42 42) u60 60)⟩,⟨(R (R Z675 u30 30) u46 46),(R u100 Z1855 100),(R u121 Z3057 121),Z6775⟩,⟨Z912,(R u121 Z2117 121),Z3645,Z7193⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z7700,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,(R u71 Z1169 71),Z2461,(R Z5310 u60 60)⟩,⟨(R u76 Z470 76),(R Z1601 u96 96),Z2836,(R Z5827 u50 50)⟩,⟨(R u7 Z723 7),Z1914,(R (R Z3259 u125 125) u128 128),Z6888⟩,⟨Z967,Z2198,Z3739,Z7264⟩⟩,⟨⟨⟨(R Z297 u69 69),Z7729,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1233 u96 96),(R u121 Z2547 121),Z5423⟩,⟨(R u76 Z526 76),(R u65 Z1703 65),Z2872,(R u58 Z6081 58)⟩,⟨(R u32 Z774 32),(R u7 Z1987 7),Z3382,Z6991⟩,⟨(R u28 Z990 28),Z2242,Z3854,Z7339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7477 u116 116),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1072 u69 69),Z2339,(R Z4964 u60 60)⟩,⟨⟨(R u71 Z361 71),(R Z7830 u116 116),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1388 u92 92),Z2658,(R (R Z5575 u50 50) u60 60)⟩,⟨Z629,(R Z1787 u36 36),(R u121 Z2956 121),(R u58 Z6677 58)⟩,⟨Z892,(R u100 Z2062 100),Z3589,Z7153⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7641 u116 116),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1125 u118 118),Z2440,(R Z5188 u60 60)⟩,⟨(R u65 Z421 65),(R u126 (R u94 Z1544 94) 126),Z2761,(R (R Z5784 u42 42) u60 60)⟩,⟨Z689,(R u100 Z1866 100),Z3069,Z6807⟩,⟨Z916,(R u121 Z2125 121),Z3663,Z7233⟩⟩,⟨⟨⟨(R u100 Z186 100),Z7704,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u71 Z1175 71),(R (R Z2478 u46 46) u64 64),(R (R (R Z5376 u26 26) u42 42) u50 50)⟩,⟨(R u76 Z481 76),(R u32 (R u28 Z1612 28) 32),Z2854,(R (R Z5858 u50 50) u60 60)⟩,⟨(R u71 Z739 71),(R Z1922 u69 69),Z3318,(R Z6915 u116 116)⟩,⟨(R u28 Z972 28),Z2220,Z3762,Z7278⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7780 u116 116),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1271 121),Z2556,(R (R Z5471 u42 42) u60 60)⟩,⟨Z545,(R (R (R Z1733 u36 36) u42 42) u50 50),Z2876,(R u58 Z6273 58)⟩,⟨(R u76 Z795 76),(R u71 Z2007 71),Z3390,Z7030⟩,⟨Z1008,(R u76 Z2272 76),Z3875,(R Z7393 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z7485,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1076,(R (R Z2346 u110 110) u125 125),(R Z5071 u60 60)⟩,⟨⟨(R u71 Z365 71),Z7836,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1392 u92 92),(R Z2662 u116 116),(R Z5586 u60 60)⟩,⟨Z644,(R u100 Z1794 100),(R u121 Z2963 121),Z6715⟩,⟨Z899,Z2071,Z3613,(R Z7165 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7669,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1139 7),Z2448,Z5208⟩,⟨(R u65 Z428 65),(R u32 Z1554 32),(R (R Z2769 u118 118) u125 125),(R Z5800 u60 60)⟩,⟨(R u7 Z707 7),(R (R u100 Z1870 100) u116 116),(R (R (R Z3121 u92 92) u116 116) u122 122),Z6817⟩,⟨Z947,Z2171,Z3689,Z7244⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z7717,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u32 Z1200 32),(R (R Z2504 u110 110) u128 128),(R (R Z5395 u26 26) u60 60)⟩,⟨Z493,(R u1 Z1672 1),Z2859,(R Z5866 u60 60)⟩,⟨(R u71 Z746 71),(R (R Z1945 u46 46) u54 54),Z3341,(R Z6944 u116 116)⟩,⟨(R u28 Z978 28),Z2232,Z3799,Z7286⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z7789 u116 116),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1280 121),(R (R Z2610 u116 116) u122 122),(R Z5486 u60 60)⟩,⟨(R u76 Z577 76),Z1746,Z2885,(R u58 Z6497 58)⟩,⟨(R u1 Z817 1),(R u71 Z2016 71),Z3427,Z7055⟩,⟨(R (R Z1021 u92 92) u116 116),(R u76 Z2281 76),Z3883,Z7441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z7457,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1049,Z2295,(R (R Z4306 u26 26) u60 60)⟩,⟨⟨(R u7 Z337 7),Z7819,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1341,Z2620,(R Z5506 u60 60)⟩,⟨(R u76 Z594 76),(R u100 Z1753 100),Z2914,(R (R u58 Z6593 58) u116 116)⟩,⟨(R u65 Z849 65),(R u71 Z2023 71),Z3471,Z7114⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7518,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1098 u30 30) u54 54),Z2413,(R (R Z5151 u42 42) u50 50)⟩,⟨⟨(R u71 Z370 71),Z7845,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R Z2689 u36 36) u50 50),(R (R Z5741 u50 50) u60 60)⟩,⟨Z654,(R u100 Z1848 100),(R u121 Z3048 121),Z6744⟩,⟨Z909,Z2080,Z3635,Z7179⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z7683 u116 116),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u71 Z1163 71),Z2453,(R (R Z5271 u42 42) u50 50)⟩,⟨(R (R (R Z464 u12 12) u26 26) u42 42),Z1597,Z2830,(R Z5823 u50 50)⟩,⟨(R u7 Z719 7),Z1902,(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z6854 u116 116)⟩,⟨Z961,(R (R Z2188 u110 110) u122 122),Z3733,Z7260⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z7725 u116 116),(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1229 u96 96),(R u121 Z2541 121),(R (R Z5415 u26 26) u60 60)⟩,⟨Z519,(R u65 Z1698 65),Z2866,(R u58 Z6017 58)⟩,⟨Z758,(R u7 Z1981 7),Z3373,(R Z6980 u116 116)⟩,⟨(R u28 Z987 28),Z2238,Z3826,Z7294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z7470,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1064,(R (R (R Z2320 u41 41) u46 46) u61 61),(R Z4919 u60 60)⟩,⟨⟨(R u7 Z342 7),Z7826,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1384,Z2652,(R (R Z5549 u42 42) u60 60)⟩,⟨(R (R u76 Z598 76) u92 92),Z1758,(R (R Z2928 u118 118) u128 128),(R u58 Z6649 58)⟩,⟨(R u65 Z856 65),(R u100 Z2057 100),Z3522,(R Z7126 u116 116)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7586 u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u94 Z1113 94),Z2431,(R Z5176 u60 60)⟩,⟨(R u1 Z398 1),(R u126 (R u94 Z1533 94) 126),(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R Z5774 u42 42) u50 50)⟩,⟨(R (R Z676 u30 30) u46 46),(R u100 Z1857 100),(R u121 Z3058 121),Z6784⟩,⟨Z913,(R u121 Z2119 121),Z3647,Z7198⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z7701,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u71 Z1171 71),Z2463,(R (R Z5325 u26 26) u60 60)⟩,⟨Z476,(R Z1602 u96 96),Z2848,(R (R Z5841 u50 50) u60 60)⟩,⟨(R u7 Z725 7),(R Z1919 u69 69),(R (R Z3260 u125 125) u128 128),Z6897⟩,⟨Z968,Z2207,Z3756,Z7273⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z7730 u116 116),(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1234 u96 96),(R u121 Z2548 121),Z5424⟩,⟨(R u76 Z529 76),(R u65 Z1704 65),Z2873,(R u58 Z6089 58)⟩,⟨(R Z780 u12 12),(R u7 Z1990 7),Z3385,Z7004⟩,⟨Z997,(R (R (R Z2267 u12 12) u36 36) u60 60),Z3861,(R Z7341 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7481 u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1073 u69 69),(R (R Z2342 u110 110) u125 125),(R (R Z5019 u42 42) u60 60)⟩,⟨⟨(R u71 Z362 71),(R Z7832 u116 116),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1389 u92 92),Z2659,(R Z5576 u50 50)⟩,⟨Z632,(R Z1788 u36 36),(R u121 Z2957 121),(R u58 Z6685 58)⟩,⟨Z894,(R u100 Z2067 100),Z3591,(R Z7156 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7642,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1129,Z2441,(R Z5190 u60 60)⟩,⟨(R u65 Z422 65),(R u126 (R u94 Z1545 94) 126),Z2764,(R (R Z5786 u42 42) u60 60)⟩,⟨(R u94 Z692 94),(R (R u100 Z1867 100) u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),Z6809⟩,⟨Z926,(R u121 Z2126 121),Z3665,(R Z7236 u116 116)⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z7713,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1182,Z2487,(R (R (R Z5380 u26 26) u42 42) u60 60)⟩,⟨(R u76 Z482 76),(R u32 Z1614 32),Z2855,(R (R Z5860 u50 50) u60 60)⟩,⟨(R u71 Z740 71),(R Z1923 u69 69),Z3326,Z6919⟩,⟨(R u28 Z975 28),Z2221,Z3763,Z7279⟩⟩,⟨⟨⟨(R u71 Z322 71),Z7783,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 Z1276 121),Z2596,(R Z5472 u42 42)⟩,⟨(R u76 Z573 76),(R u100 Z1740 100),Z2877,(R u58 Z6329 58)⟩,⟨(R u76 Z802 76),(R u71 Z2010 71),Z3413,(R Z7036 u116 116)⟩,⟨(R Z1017 u92 92),(R u100 Z2276 100),Z3880,Z7414⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7488 u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1077,(R Z2347 u125 125),(R (R Z5086 u26 26) u60 60)⟩,⟨⟨(R u71 Z366 71),Z7837,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u32 (R u28 Z1399 28) 32),(R Z2663 u116 116),(R Z5712 u42 42)⟩,⟨(R Z646 u69 69),(R u100 Z1797 100),(R (R (R u121 Z2964 121) u122 122) u125 125),Z6716⟩,⟨Z903,(R u100 Z2073 100),Z3614,Z7166⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z7671 u116 116),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1143 7),Z2449,(R Z5220 u60 60)⟩,⟨(R u65 Z430 65),(R u32 Z1557 32),(R (R Z2770 u118 118) u125 125),(R (R Z5805 u50 50) u60 60)⟩,⟨(R u7 Z710 7),Z1879,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z6830⟩,⟨Z948,(R (R Z2183 u110 110) u122 122),Z3690,Z7245⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z7718,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1205,(R Z2505 u128 128),(R (R Z5401 u26 26) u60 60)⟩,⟨(R Z514 u12 12),(R u65 Z1689 65),Z2860,(R Z5868 u60 60)⟩,⟨(R u71 Z748 71),Z1963,Z3351,Z6955⟩,⟨(R u28 Z979 28),Z2233,Z3803,(R Z7288 u116 116)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7792 u116 116),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1282,(R (R Z2611 u118 118) u122 122),(R Z5492 u60 60)⟩,⟨(R u76 Z579 76),(R u100 Z1749 100),Z2888,(R u58 Z6513 58)⟩,⟨(R u65 Z840 65),(R u71 Z2018 71),Z3430,(R Z7066 u116 116)⟩,⟨(R (R Z1022 u92 92) u116 116),(R u100 Z2282 100),Z3884,(R Z7442 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z7458,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1053,Z2310,(R Z4362 u60 60)⟩,⟨⟨(R u7 Z338 7),(R Z7821 u116 116),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u28 Z1347 28),Z2623,(R Z5508 u60 60)⟩,⟨(R (R u76 Z595 76) u92 92),(R u100 Z1754 100),(R (R (R Z2925 u116 116) u118 118) u128 128),(R u58 Z6625 58)⟩,⟨(R u65 Z851 65),Z2044,Z3498,(R Z7116 u116 116)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7520 u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1103,Z2423,(R (R Z5155 u42 42) u60 60)⟩,⟨⟨Z387,(R Z7848 u116 116),Z387,Z387⟩,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z2690 u36 36) u50 50) u60 60),(R Z5748 u60 60)⟩,⟨Z657,(R u100 Z1849 100),(R u121 Z3055 121),Z6755⟩,⟨Z910,(R u121 Z2112 121),Z3642,(R Z7186 u116 116)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z7684,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u71 Z1165 71),Z2454,(R (R Z5275 u42 42) u60 60)⟩,⟨(R u76 Z467 76),Z1598,Z2833,(R Z5824 u50 50)⟩,⟨(R u7 Z720 7),Z1905,Z3257,Z6855⟩,⟨Z964,Z2189,Z3735,Z7261⟩⟩,⟨⟨⟨(R Z295 u69 69),Z7726,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1230 u96 96),(R u121 Z2542 121),(R (R Z5417 u26 26) u60 60)⟩,⟨(R u76 Z522 76),(R u65 Z1700 65),Z2868,(R u58 Z6057 58)⟩,⟨Z762,(R u7 Z1984 7),Z3375,Z6988⟩,⟨(R u28 Z988 28),Z2239,Z3829,Z7298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7472 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1067,Z2332,(R Z4931 u50 50)⟩,⟨⟨(R u7 Z343 7),(R Z7828 u116 116),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1385,Z2655,(R Z5550 u42 42)⟩,⟨Z609,Z1763,(R (R (R Z2930 u116 116) u118 118) u128 128),(R u58 Z6653 58)⟩,⟨Z859,Z2058,Z3527,Z7140⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7603 u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1114,Z2435,(R (R Z5181 u50 50) u60 60)⟩,⟨(R u65 Z415 65),(R u126 (R u94 Z1535 94) 126),(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R Z5775 u42 42) u50 50)⟩,⟨Z680,(R u100 Z1859 100),(R u121 Z3059 121),Z6793⟩,⟨Z914,(R u121 Z2121 121),Z3649,(R Z7200 u116 116)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z7702,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u71 Z1172 71),Z2472,(R (R Z5338 u26 26) u60 60)⟩,⟨(R u76 Z479 76),(R Z1603 u96 96),Z2852,(R Z5852 u60 60)⟩,⟨(R u71 Z733 71),(R Z1920 u69 69),(R (R Z3261 u125 125) u128 128),Z6902⟩,⟨Z969,Z2216,Z3757,Z7274⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z7732 u116 116),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u121 Z1265 121),(R u121 Z2550 121),(R Z5429 u60 60)⟩,⟨Z535,Z1706,Z2874,(R u58 Z6149 58)⟩,⟨(R u76 Z785 76),(R u7 Z1995 7),Z3386,(R Z7020 u116 116)⟩,⟨Z999,(R u100 Z2270 100),Z3866,Z7349⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7482,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1074 u69 69),(R (R Z2344 u110 110) u125 125),(R (R Z5045 u50 50) u60 60)⟩,⟨⟨(R u71 Z363 71),Z7833,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1390 u92 92),(R Z2660 u116 116),(R Z5579 u60 60)⟩,⟨Z638,(R Z1790 u36 36),(R u121 Z2961 121),(R u58 Z6705 58)⟩,⟨Z895,(R u100 Z2068 100),Z3594,(R Z7161 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7655,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1132 7),Z2443,(R Z5192 u60 60)⟩,⟨(R u65 Z424 65),(R u126 (R u94 Z1546 94) 126),(R (R Z2766 u118 118) u125 125),(R (R Z5788 u42 42) u60 60)⟩,⟨(R Z700 u110 110),(R (R u100 Z1868 100) u116 116),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z6811⟩,⟨Z940,(R u121 Z2128 121),Z3670,Z7239⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7714,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u32 Z1193 32),(R (R Z2501 u110 110) u128 128),(R (R Z5388 u26 26) u60 60)⟩,⟨Z486,(R u32 (R u28 Z1623 28) 32),Z2856,(R (R Z5862 u50 50) u60 60)⟩,⟨(R u71 Z742 71),Z1924,Z3328,Z6933⟩,⟨Z976,Z2222,Z3787,(R Z7281 u116 116)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z7785 u116 116),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u121 Z1277 121),(R (R (R Z2607 u116 116) u118 118) u122 122),Z5478⟩,⟨(R u76 Z574 76),(R u100 Z1741 100),Z2878,(R u58 Z6337 58)⟩,⟨(R Z808 u96 96),(R u71 Z2012 71),Z3424,Z7048⟩,⟨(R (R Z1018 u92 92) u116 116),(R u100 (R u76 Z2277 76) 100),Z3881,Z7439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z7499 u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1079,Z2402,(R Z5100 u60 60)⟩,⟨⟨(R u71 Z367 71),(R Z7838 u116 116),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1447,(R Z2664 u116 116),(R (R Z5715 u42 42) u60 60)⟩,⟨(R Z649 u69 69),(R u100 Z1799 100),(R u121 Z3045 121),Z6727⟩,⟨Z904,(R u100 Z2074 100),Z3615,(R Z7168 u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7674,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1148 7),Z2450,Z5221⟩,⟨(R u65 Z431 65),(R u32 Z1560 32),Z2825,(R Z5814 u60 60)⟩,⟨(R u7 Z713 7),Z1893,Z3211,(R Z6837 u116 116)⟩,⟨Z952,(R (R Z2185 u110 110) u122 122),Z3691,(R Z7246 u116 116)⟩⟩,⟨⟨⟨Z267,(R Z7721 u116 116),Z267,Z267⟩,Z1215,(R (R Z2506 u110 110) u128 128),(R (R (R Z5406 u26 26) u50 50) u60 60)⟩,⟨(R Z515 u12 12),(R u65 Z1692 65),Z2862,(R Z5869 u60 60)⟩,⟨(R u71 Z749 71),(R (R Z1971 u110 110) u118 118),Z3353,(R Z6957 u116 116)⟩,⟨Z980,Z2234,Z3806,Z7289⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z7793,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1322,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z5497 u50 50) u60 60)⟩,⟨(R u76 Z581 76),(R u100 Z1750 100),Z2897,(R u58 Z6521 58)⟩,⟨(R u65 Z843 65),(R u71 Z2019 71),Z3446,Z7069⟩,⟨Z1023,(R u100 (R u76 Z2283 76) 100),Z3885,Z7443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z7459 u116 116),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1058,(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R Z4582 u42 42) u60 60)⟩,⟨⟨(R u7 Z339 7),Z7822,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1378,Z2632,(R Z5540 u60 60)⟩,⟨(R (R u76 Z596 76) u92 92),Z1755,(R (R (R Z2926 u116 116) u118 118) u128 128),(R u58 Z6633 58)⟩,⟨(R u65 Z853 65),(R Z2053 u36 36),Z3505,Z7123⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7579,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u94 Z1107 94),Z2429,(R Z5163 u60 60)⟩,⟨⟨(R u1 Z389 1),(R Z7849 u116 116),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1485,Z2719,(R (R Z5762 u42 42) u50 50)⟩,⟨Z663,(R u100 Z1851 100),(R u121 Z3056 121),Z6764⟩,⟨Z911,(R u121 Z2115 121),Z3644,Z7191⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z7687 u116 116),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u71 Z1167 71),Z2459,(R (R Z5301 u50 50) u60 60)⟩,⟨(R u76 Z469 76),(R Z1600 u96 96),Z2834,(R (R Z5826 u50 50) u60 60)⟩,⟨(R u7 Z722 7),Z1911,(R (R Z3258 u125 125) u128 128),Z6868⟩,⟨Z966,Z2196,Z3738,(R Z7263 u116 116)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z7728 u116 116),(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1232 u96 96),(R u121 Z2544 121),(R Z5421 u42 42)⟩,⟨(R u76 Z525 76),(R u65 Z1701 65),Z2869,(R u58 Z6065 58)⟩,⟨Z773,(R u7 Z1986 7),Z3380,(R Z6990 u116 116)⟩,⟨Z989,Z2240,Z3830,(R Z7305 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7475,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1070 u69 69),Z2336,(R (R Z4950 u26 26) u60 60)⟩,⟨⟨(R u7 Z344 7),Z7829,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1387,Z2657,(R Z5564 u60 60)⟩,⟨Z620,Z1779,(R u121 Z2955 121),(R u58 Z6661 58)⟩,⟨Z864,(R u100 Z2061 100),Z3546,(R Z7143 u116 116)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7639,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u94 Z1119 94),Z2437,(R Z5185 u60 60)⟩,⟨(R u65 Z418 65),(R u126 (R u94 Z1536 94) 126),Z2757,(R (R (R Z5777 u42 42) u50 50) u60 60)⟩,⟨(R u94 Z681 94),(R (R u100 Z1865 100) u116 116),(R u121 Z3060 121),(R Z6804 u116 116)⟩,⟨Z915,(R u121 Z2123 121),Z3651,Z7218⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z7703 u116 116),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u71 Z1174 71),(R (R Z2477 u46 46) u64 64),(R (R Z5371 u26 26) u60 60)⟩,⟨(R u76 Z480 76),(R u32 (R u28 Z1611 28) 32),Z2853,(R (R Z5855 u50 50) u60 60)⟩,⟨(R u71 Z736 71),(R Z1921 u69 69),(R Z3263 u125 125),Z6906⟩,⟨Z970,Z2217,Z3759,(R Z7276 u116 116)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z7778,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1270 121),(R u121 Z2551 121),(R Z5462 u60 60)⟩,⟨Z538,Z1712,Z2875,(R u58 Z6213 58)⟩,⟨(R u76 Z791 76),(R u7 Z1996 7),Z3388,(R Z7025 u116 116)⟩,⟨Z1002,Z2271,Z3868,(R Z7381 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7484 u116 116),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1075 u69 69),(R (R Z2345 u110 110) u125 125),(R Z5046 u50 50)⟩,⟨⟨(R u71 Z364 71),(R Z7835 u116 116),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1391 u92 92),(R Z2661 u116 116),(R Z5582 u60 60)⟩,⟨Z641,(R u100 Z1793 100),(R u121 Z2962 121),Z6713⟩,⟨Z897,(R u100 Z2069 100),Z3595,Z7163⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7656,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1137 7),Z2446,(R (R Z5206 u26 26) u60 60)⟩,⟨(R u65 Z427 65),(R (R u94 Z1547 94) u96 96),(R (R Z2767 u118 118) u125 125),(R Z5794 u60 60)⟩,⟨Z705,(R (R u100 Z1869 100) u116 116),(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z6816 u116 116)⟩,⟨Z945,Z2131,Z3675,Z7243⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7716 u116 116),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u32 Z1197 32),(R (R Z2503 u110 110) u128 128),(R (R Z5391 u26 26) u50 50)⟩,⟨Z491,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2857,(R Z5864 u60 60)⟩,⟨(R u71 Z745 71),Z1928,Z3335,Z6937⟩,⟨Z977,Z2226,Z3795,(R Z7285 u116 116)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z7788,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1279 121),(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z5479 u60 60)⟩,⟨(R u76 Z576 76),Z1743,Z2884,(R u58 Z6457 58)⟩,⟨Z811,(R u71 Z2013 71),Z3425,(R Z7051 u116 116)⟩,⟨(R (R Z1020 u92 92) u116 116),(R u100 Z2279 100),Z3882,Z7440⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z7508,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1082,Z2404,(R Z5113 u60 60)⟩,⟨⟨(R u71 Z368 71),Z7839,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1461,Z2673,(R Z5730 u60 60)⟩,⟨Z652,Z1817,(R u121 Z3046 121),Z6732⟩,⟨Z905,(R u100 Z2075 100),Z3619,(R Z7172 u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7676 u116 116),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1158 71),Z2451,Z5234⟩,⟨Z436,Z1566,Z2826,(R Z5816 u60 60)⟩,⟨(R u7 Z714 7),Z1897,(R (R (R Z3232 u59 59) u61 61) u64 64),Z6849⟩,⟨Z954,(R Z2186 u122 122),Z3696,Z7247⟩⟩,⟨⟨⟨Z268,Z7722,Z268,Z268⟩,Z1221,(R u121 Z2535 121),(R (R Z5410 u26 26) u60 60)⟩,⟨(R Z517 u12 12),(R u65 Z1694 65),Z2864,(R Z5871 u60 60)⟩,⟨(R u71 Z751 71),(R (R Z1974 u110 110) u118 118),Z3355,Z6965⟩,⟨(R u28 Z984 28),Z2236,Z3823,(R Z7290 u116 116)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z7796 u116 116),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u94 Z1331 94),Z2613,(R Z5501 u60 60)⟩,⟨(R u76 Z583 76),(R u100 Z1751 100),(R (R Z2899 u54 54) u64 64),(R u58 Z6581 58)⟩,⟨(R u65 Z845 65),(R u71 Z2021 71),Z3451,(R Z7080 u116 116)⟩,⟨Z1032,(R u100 (R u76 Z2286 76) 100),Z3886,Z7454⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13843 ok13843)
