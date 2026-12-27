import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s25527 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116978477548699676) (lf 90117) (lf 90117)) (node (lf 125906229436549) (lf 102261695709242) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921925) (lf 7969732107153134878732) (lf 44535388921925) (lf 44535388921925)) (lf 3227927)) (node (node (lf 42334217805837) (lf 117654589980712) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 963886875335639124) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834406084) (lf 7305631311597431685142) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3424597)) (node (node (lf 99516339626117) (lf 7527091336166825705524) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279136297) (lf 134703328591940) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832738461) (lf 891800694129475616) (lf 14832738461) (lf 14832738461)) (lf 98965106622504)) (node (node (lf 18143888236565) (lf 900819987475267638) (lf 18143888236565) (lf 18143888236565)) (node (lf 7822338331541218279556) (lf 7674593206973476683784) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1941713) (lf 7969930297422576746566) (lf 1941713) (lf 1941713)) (lf 900805692213231644))) (node (node (node (lf 1335443) (lf 94565113888808) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 954873078608461896) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130305886822541) (lf 6493929535256949604372) (lf 130305886822541) (lf 130305886822541)) (lf 3408169)) (node (node (lf 81605370723245044590002182) (lf 7896017206044386557996) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 1117009263874359380) (lf 1466419) (lf 1466419)) (node (lf 14430134423) (lf 747680008495218710) (lf 14430134423) (lf 14430134423)) (lf 3440993)) (node (node (lf 84023517546408279781031942) (lf 8043681235024925491252) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550815914) (lf 7969624018563054534664) (lf 12550815914) (lf 12550815914)) (node (lf 6913024067) (lf 828752498369429540) (lf 6913024067) (lf 6913024067)) (lf 837768495797583924)) (node (node (lf 720662262378037388) (lf 963870382258569270) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117661167575174) (lf 891787497708175368) (lf 117661167575174) (lf 117661167575174)) (lf 1859763) (lf 9150359765465805717532))) (node (node (node (lf 10000375941) (lf 100062001020968) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 1026930672914923592) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396644407632502259728) (lf 7969714097152671875092) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3424565)) (node (node (lf 11879456909) (lf 7822320301741961707564) (lf 11879456909) (lf 11879456909)) (node (lf 1387139475112869908) (lf 1026940568519573594) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 66526426865737) (lf 882787997316579350) (lf 66526426865737) (lf 66526426865737)) (lf 3391851)) (node (node (lf 3825393673) (lf 954862083894837300) (lf 3825393673) (lf 3825393673)) (node (lf 4765294659) (lf 6124994647185017716744) (lf 4765294659) (lf 4765294659)) (node (lf 1099004218327990436) (lf 7969822193439333613606) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1116994970222804999)) (node (node (lf 1302679) (lf 1116992771199909942) (lf 1302679) (lf 1302679)) (node (lf 57730333745221) (lf 5534689831825006821388) (lf 57730333745221) (lf 57730333745221)) (lf 13872496543862660726840) (lf 9150404801462079504412))) (node (node (node (lf 2751537157) (lf 109958276907048) (lf 2751537157) (lf 2751537157)) (node (lf 26941055131661) (lf 981896875395989580) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134419) (lf 81370840285204) (lf 14430134419) (lf 14430134419)) (lf 3547567)) (node (node (lf 10403111059) (lf 963864884700430380) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 136347495776358) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354006204616) (lf 7969741122048971030554) (lf 136354006204616) (lf 136354006204616)) (lf 3424633)) (node (node (lf 50031738724379) (lf 1026919678201331764) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042054213) (lf 7674566185375712411656) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273269289) (lf 972870984980430890) (lf 57731273269289) (lf 57731273269289)) (lf 1117010364392734806)) (node (node (lf 12013854883) (lf 8043735281518988918842) (lf 12013854883) (lf 12013854883)) (node (lf 972891882211819716) (lf 6124994649384040972300) (lf 972891882211819716) (lf 972891882211819716)) (lf 3383707) (lf 8043735265026314502172)))) (node (node (node (node (lf 286731) (lf 1116978477548748828) (lf 286731) (lf 286731)) (node (lf 1026919682161262724) (lf 9150611983537613340730) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1495239061920104516) (lf 7453232280287582666764) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3522841)) (node (node (lf 95118293082253) (lf 119853613269032) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 8412697198885266473044) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834291348) (lf 6272631657866327261206) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3359063)) (node (node (lf 810733704834072708) (lf 819754094670823476) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120639541) (lf 5460866824533992112136) (lf 8120639541) (lf 8120639541)) (node (lf 1794207) (lf 6494001601647080685604) (lf 1794207) (lf 1794207)) (lf 109955994943499)) (node (node (lf 1279039888305635348) (lf 7822338321638029361206) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8412670172896167501956) (lf 7969759126551875895304) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 15839396016) (lf 85768349745180))) (node (node (node (lf 1089541) (lf 918833285130780712) (lf 1089541) (lf 1089541)) (node (lf 12215181446) (lf 9150539933640156676168) (lf 12215181446) (lf 12215181446)) (node (lf 8707854109071898132620) (lf 675621314945531924) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3309867)) (node (node (lf 10604380294) (lf 7379517379178834346028) (lf 10604380294) (lf 10604380294)) (node (lf 12282405043) (lf 981902373625217110) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 7969786155846221561878) (lf 53332287348821) (lf 53332287348821)) (lf 3391845)) (node (node (lf 819742003734659206) (lf 900818888634728500) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 102816283967642) (lf 5903624711100845686792) (lf 102816283967642) (lf 102816283967642)) (node (lf 125359560868002) (lf 891802893152731172) (lf 125359560868002) (lf 125359560868002)) (lf 98965106982964)) (node (node (lf 990879889489035404) (lf 9150548930943806783542) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 48933166964805) (lf 7453367386077380771848) (lf 48933166964805) (lf 48933166964805)) (lf 2007269) (lf 8043591149838238384156))) (node (node (node (lf 13221666949) (lf 1116992771199516712) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 1026930673049174088) (lf 1400875) (lf 1400875)) (node (lf 114912656949392) (lf 6493992585651732906004) (lf 114912656949392) (lf 114912656949392)) (lf 3359031)) (node (node (lf 14026940553) (lf 8412616112101741101100) (lf 14026940553) (lf 14026940553)) (node (lf 101716973740197) (lf 9150612001129799385178) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288969) (lf 7674755344256643710998) (lf 6510288969) (lf 6510288969)) (lf 3539307)) (node (node (lf 3825475605) (lf 963869282746941492) (lf 3825475605) (lf 3825475605)) (node (lf 13356277955) (lf 7305586267904576503816) (lf 13356277955) (lf 13356277955)) (node (lf 57731273482279) (lf 7969885243834116915238) (lf 57731273482279) (lf 57731273482279)) (lf 109960223260744)) (node (node (lf 10805813393) (lf 7896107285733515526202) (lf 10805813393) (lf 10805813393)) (node (lf 48933703852041) (lf 6124985642184786214924) (lf 48933703852041) (lf 48933703852041)) (lf 2007277) (lf 7527172387765978988572))) (node (node (node (lf 4899282953) (lf 1026932871938015272) (lf 4899282953) (lf 4899282953)) (node (lf 1351104630041640972) (lf 1026932871938179148) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48933972369477) (lf 882786897804951572) (lf 48933972369477) (lf 48933972369477)) (lf 3162439)) (node (node (lf 14161240211) (lf 8412697176895033917484) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 1103500665089097736) (lf 101717107957911) (lf 101717107957911)) (node (lf 190221619118106) (lf 972862188887408666) (lf 190221619118106) (lf 190221619118106)) (lf 3539321)) (node (node (lf 120407194837147) (lf 1116991671688314932) (lf 120407194837147) (lf 120407194837147)) (node (lf 125907571876035) (lf 6272631650169745866760) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500509225) (lf 972878680487870520) (lf 66527500509225) (lf 66527500509225)) (lf 125353386082400)) (node (node (lf 1351717) (lf 9150539925943575281722) (lf 1351717) (lf 1351717)) (node (lf 972891882211819656) (lf 7453160222693544607756) (lf 972891882211819656) (lf 972891882211819656)) (lf 3293449) (lf 954848890023739420)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837764092583575592) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56627600613411) (lf 7896125307828606435400) (lf 56627600613411) (lf 56627600613411)) (node (lf 121509793849541) (lf 7969759128750899150860) (lf 121509793849541) (lf 121509793849541)) (lf 3473693)) (node (node (lf 112711552966797) (lf 7114326056) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941189365801) (lf 1026937269984690260) (lf 26941189365801) (lf 26941189365801)) (node (lf 12618104419557713788998) (lf 738672809240461334) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3359067)) (node (node (lf 7822230220957683957892) (lf 7822257255745224917044) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622839) (lf 6051162634893771505672) (lf 16711622839) (lf 16711622839)) (node (lf 53332287299617) (lf 7969741127546529169444) (lf 53332287299617) (lf 53332287299617)) (lf 125353386082344)) (node (node (lf 88521223397525) (lf 9150503894947532996662) (lf 88521223397525) (lf 88521223397525)) (node (lf 56630687899719) (lf 7674638242969750470664) (lf 56630687899719) (lf 56630687899719)) (lf 811091) (lf 1116978477548240924))) (node (node (node (lf 1409392645) (lf 98962892029992) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 963880278265872456) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465223) (lf 7969687075554907602964) (lf 5436465223) (lf 5436465223)) (lf 3457325)) (node (node (lf 5435957261) (lf 819749696624312364) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 117654858498134) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769431) (lf 7969822184643240591382) (lf 66526963769431) (lf 66526963769431)) (lf 3539301)) (node (node (lf 7896026205551422750854) (lf 8043699249423435006004) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1432179320012783646) (lf 6789068426640514777096) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1603338648727339044) (lf 6789167522324991524902) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 900819990092513334)) (node (node (lf 2080595991) (lf 1026920777310273590) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874311) (lf 7674737322161552801800) (lf 57729796874311) (lf 57729796874311)) (lf 8121147479) (lf 810733701947621404))) (node (node (node (lf 188423) (lf 1116994970222805032) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 1117002666804559944) (lf 102815948431523) (lf 102815948431523)) (node (lf 5704933443) (lf 7305658332095684329492) (lf 5704933443) (lf 5704933443)) (lf 3391803)) (node (node (lf 7674638256168252833928) (lf 918828888426643500) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1098979476296319140) (lf 125351171489888) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136903762043093) (lf 6051252716781923729434) (lf 136903762043093) (lf 136903762043093)) (lf 3391859)) (node (node (lf 3825475593) (lf 981883681256456244) (lf 3825475593) (lf 3825475593)) (node (lf 13624729795) (lf 5903651732698609958920) (lf 13624729795) (lf 13624729795)) (node (lf 108203214755541699262988326) (lf 936839988938145830) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 1117004866834595916)) (node (node (lf 3422904355) (lf 900822186901176378) (lf 3422904355) (lf 3422904355)) (node (lf 119310502125765) (lf 666609714825691148) (lf 119310502125765) (lf 119310502125765)) (lf 3162371) (lf 900805693824106524))) (node (node (node (lf 900799099506311300) (lf 116554675683368) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390243469) (lf 1026932872072429644) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522401300) (lf 7674755343157132083220) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3490121)) (node (node (lf 46731190509587) (lf 94564845879340) (lf 46731190509587) (lf 46731190509587)) (node (lf 828762948696850582) (lf 1103489670777962516) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14698569883) (lf 6494001599448057430048) (lf 14698569883) (lf 14698569883)) (lf 3383707)) (node (node (lf 120409073901723) (lf 8043618185729653817398) (lf 120409073901723) (lf 120409073901723)) (node (lf 125907840344261) (lf 7674584199774221926408) (lf 125907840344261) (lf 125907840344261)) (node (lf 199018785882154) (lf 972885277557686334) (lf 199018785882154) (lf 199018785882154)) (lf 125353386098788)) (node (node (lf 55528894308389) (lf 963872581684478010) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979639883) (lf 7305604284502109274124) (lf 58829979639883) (lf 58829979639883)) (lf 3293453) (lf 963856089278496796)))) (node (node (node (node (lf 1597573) (lf 963864884028997672) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 918844281992085576) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912724033677) (lf 7969822179145682452492) (lf 114912724033677) (lf 114912724033677)) (lf 3162407)) (node (node (lf 918828892453732493) (lf 136347495743528) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879686289) (lf 1026937270118940756) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748167) (lf 747680005676646422) (lf 119311441748167) (lf 119311441748167)) (lf 3490139)) (node (node (lf 5838659603) (lf 9150422829054728552500) (lf 5838659603) (lf 5838659603)) (node (lf 34638576115755) (lf 7231754255613330292744) (lf 34638576115755) (lf 34638576115755)) (node (lf 1859683) (lf 765702103586127908) (lf 1859683) (lf 1859683)) (lf 954857688062918700)) (node (node (lf 88521223348365) (lf 954863183406465078) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821732469624815622) (lf 7305739390291907379208) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2007267) (lf 7822194192156302082076))) (node (node (node (lf 9463472261) (lf 900819985864507432) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 8412697192288196706376) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750395977) (lf 6789122476433113088020) (lf 53331750395977) (lf 53331750395977)) (lf 3260721)) (node (node (lf 5436088337) (lf 7822257251347178405932) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 9150611998930776129622) (lf 12550824083) (lf 12550824083)) (node (lf 8120901719) (lf 7305793441184017317910) (lf 8120901719) (lf 8120901719)) (lf 3457383)) (node (node (lf 5972877333) (lf 7896161325630509187124) (lf 5972877333) (lf 5972877333)) (node (lf 1507504) (lf 7969660047360073564168) (lf 1507504) (lf 1507504)) (node (lf 125909316706469) (lf 7674638259462424887334) (lf 125909316706469) (lf 125909316706469)) (lf 100064618659894)) (node (node (lf 10805829783) (lf 1026920777444524086) (lf 10805829783) (lf 10805829783)) (node (lf 57729259986953) (lf 909801898499457032) (lf 57729259986953) (lf 57729259986953)) (lf 7986667575) (lf 7822239228152575868956))) (node (node (node (lf 1237127) (lf 981894675969933352) (lf 1237127) (lf 1237127)) (node (lf 102266125508770) (lf 963882476886474828) (lf 102266125508770) (lf 102266125508770)) (node (lf 14295916739) (lf 7969786154746709934100) (lf 14295916739) (lf 14295916739)) (lf 3522875)) (node (node (lf 10134659219) (lf 954857685445673004) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 136347495743584) (lf 1499191) (lf 1499191)) (node (lf 119311374647496) (lf 738675008263716890) (lf 119311374647496) (lf 119311374647496)) (lf 3539315)) (node (node (lf 10330573028833030750228) (lf 1026919677798645812) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 15235375299) (lf 6493974564656153624584) (lf 15235375299) (lf 15235375299)) (node (lf 57731273498697) (lf 7231952432688632627242) (lf 57731273498697) (lf 57731273498697)) (lf 116557293076564)) (node (node (lf 11476967587) (lf 918836585008037946) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013061) (lf 7674512144379207122956) (lf 119311039013061) (lf 119311039013061)) (lf 3252619) (lf 9150485866255372320796))) (node (node (node (lf 221195) (lf 1117009263874179112) (lf 221195) (lf 221195)) (node (lf 792728653582860428) (lf 1117004865827848268) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237829) (lf 6125012669280108625942) (lf 121510599237829) (lf 121510599237829)) (lf 3244369)) (node (node (lf 46732801187861) (lf 94565114363948) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813353) (lf 1103489670912180246) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832853197) (lf 7969822190140798730272) (lf 14832853197) (lf 14832853197)) (lf 954848891969896476)) (node (node (lf 981886983952629915) (lf 7527172402059630149686) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 125908377247941) (lf 6494001586253917896712) (lf 125908377247941) (lf 125908377247941)) (node (lf 1941677) (lf 891820485338775620) (lf 1941677) (lf 1941677)) (lf 774704900767809564)) (node (node (lf 125906229436579) (lf 981886980462428218) (lf 125906229436579) (lf 125906229436579)) (node (lf 14631403723) (lf 6272613637970259607564) (lf 14631403723) (lf 14631403723)) (lf 3260687) (lf 9150566931048665137180))))) (node (node (node (node (node (lf 286725) (lf 1026906483793362972) (lf 286725) (lf 286725)) (node (lf 810742502000967812) (lf 1116994970223116346) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388921869) (lf 738667311682322444) (lf 44535388921869) (lf 44535388921869)) (lf 3293463)) (node (node (lf 80999653353768227677749252) (lf 1117010363385823272) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 963886875604074580) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406036) (lf 7969714098252183502870) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3473749)) (node (node (lf 117108525670533) (lf 7822239241346715402292) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120639543) (lf 1103500669249847366) (lf 8120639543) (lf 8120639543)) (node (lf 995415378645057692) (lf 936836690403262496) (lf 995415378645057692) (lf 995415378645057692)) (lf 100064618266664)) (node (node (lf 18143888236557) (lf 8412616117599299239990) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412634141899923931268) (lf 7969741112153366380552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941681) (lf 936857581124190278) (lf 1941681) (lf 1941681)) (lf 918820090991149084))) (node (node (node (lf 1597587) (lf 1116987273641295912) (lf 1597587) (lf 1597587)) (node (lf 100066766635142) (lf 8412670170690432434248) (lf 100066766635142) (lf 100066766635142)) (node (lf 8707854109071898132676) (lf 6789077440436839301140) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3457321)) (node (node (lf 1187975) (lf 8043591158634331406380) (lf 1187975) (lf 1187975)) (node (lf 3691421747) (lf 981902372954128470) (lf 3691421747) (lf 3691421747)) (node (lf 14430036119) (lf 6494019608349008805910) (lf 14430036119) (lf 14430036119)) (lf 3490145)) (node (node (lf 100615985488019) (lf 900818887963639860) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550815898) (lf 630578721601978376) (lf 12550815898) (lf 12550815898)) (node (lf 6913024035) (lf 90166933307428) (lf 6913024035) (lf 6913024035)) (lf 900818890580885556)) (node (node (lf 990879889489084564) (lf 8412679167994082541622) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117661100425350) (lf 972852292208803848) (lf 117661100425350) (lf 117661100425350)) (lf 1728691) (lf 6715425576528734748700))) (node (node (node (lf 11074117765) (lf 1026920777309929512) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128457) (lf 109958008668232) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027432137) (lf 720657311219318804) (lf 14027432137) (lf 14027432137)) (lf 3473717)) (node (node (lf 14026940557) (lf 7896107278036934131756) (lf 14026940557) (lf 14026940557)) (node (lf 11363446580124630417428) (lf 119853613318234) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 5973385289) (lf 7674737329858134196246) (lf 5973385289) (lf 5973385289)) (lf 3441003)) (node (node (lf 5972877321) (lf 954862084163272756) (lf 5972877321) (lf 5972877321)) (node (lf 5033730115) (lf 6493929528659879837704) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 972868784883220518) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1116994971229945914)) (node (node (lf 1318945) (lf 1116992771199942710) (lf 1318945) (lf 1318945)) (node (lf 48933166948361) (lf 5682263784414951669772) (lf 48933166948361) (lf 48933166948361)) (lf 16712106200) (lf 7379535384781250838556))) (node (node (node (lf 4899020805) (lf 1117002666804314152) (lf 4899020805) (lf 4899020805)) (node (lf 24741897609229) (lf 8412697194487219961932) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 7453367392674450538516) (lf 14698569923) (lf 14698569923)) (lf 3178821)) (node (node (lf 12013723795) (lf 963864885103083564) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 1103464381204840456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1794139) (lf 7453250302382673575962) (lf 1794139) (lf 1794139)) (lf 3449251)) (node (node (lf 85231410240267290920763402) (lf 9150611980239078457396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 7969714090555602108424) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500738633) (lf 7969876242132420296752) (lf 66527500738633) (lf 66527500738633)) (lf 119855827910746)) (node (node (lf 15235080355) (lf 954865382027067450) (lf 15235080355) (lf 15235080355)) (node (lf 7969930299079227113608) (lf 6272568601973985820684) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3178761) (lf 954848889352650780)))) (node (node (node (node (lf 548875) (lf 1116978477548781596) (lf 548875) (lf 548875)) (node (lf 8412526040113556504708) (lf 1116994970223165498) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1495237412451287052) (lf 747674510937079820) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3293467)) (node (node (lf 112710479126669) (lf 1117012562409111592) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 981901273845153876) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 6493992586751244533782) (lf 1761367) (lf 1761367)) (lf 3408215)) (node (node (lf 954848892909928580) (lf 819754095341912116) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639529) (lf 5534653800828964536328) (lf 8120639529) (lf 8120639529)) (node (lf 1761439) (lf 6789149506826970382372) (lf 1761439) (lf 1761439)) (lf 116557292929064)) (node (node (lf 1279039888305635340) (lf 918834385984782390) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1630279) (lf 765686710423339016) (lf 1630279) (lf 1630279)) (lf 974947) (lf 1026906483658653724))) (node (node (node (lf 872488965) (lf 954862082686615592) (lf 872488965) (lf 872488965)) (node (lf 100066766635142) (lf 8043744296414825070664) (lf 100066766635142) (lf 100066766635142)) (node (lf 8707854107422429315212) (lf 6051225691885624573972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3375405)) (node (node (lf 1187857) (lf 7822239236948668891180) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 9150566962934502342742) (lf 12550840499) (lf 12550840499)) (node (lf 48934106603593) (lf 792716004769005590) (lf 48934106603593) (lf 48934106603593)) (lf 3424613)) (node (node (lf 963857191810515078) (lf 9150485879449511854132) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638576148527) (lf 6051198663690790535176) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 7969930278730879074340) (lf 1876069) (lf 1876069)) (lf 98965107032116)) (node (node (lf 1302559) (lf 981884780768084022) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 7674728314962298044424) (lf 57729259987013) (lf 57729259987013)) (lf 2007253) (lf 810733701276532764))) (node (node (node (lf 13221798021) (lf 900822184887795752) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 1026930673317609544) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 7969732111551181389844) (lf 1728595) (lf 1728595)) (lf 3408183)) (node (node (lf 11879587985) (lf 900814490588217388) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 119853881802842) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120967257) (lf 7969930271034297679894) (lf 8120967257) (lf 8120967257)) (lf 3285391)) (node (node (lf 3825377289) (lf 963869283149594676) (lf 3825377289) (lf 3825377289)) (node (lf 13624713411) (lf 7674521149379438624776) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 891803992664358950) (lf 57731273252903) (lf 57731273252903)) (lf 109960223309896)) (node (node (lf 88521290514576) (lf 8043681238323460374586) (lf 88521290514576) (lf 88521290514576)) (node (lf 57729796874249) (lf 6272559594774731063308) (lf 57729796874249) (lf 57729796874249)) (lf 1941725) (lf 7822320292945868685340))) (node (node (node (lf 79791760605864921497911300) (lf 1117004865827602472) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1351106279510409228) (lf 112157031923788) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1531272257522516036) (lf 7674737328758622568468) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3227975)) (node (node (lf 7748434236364146507923) (lf 981879283612598316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 134699302060040) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558295504352788506) (lf 6125057710773940551712) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3187075)) (node (node (lf 120407060603027) (lf 7379535399074901999670) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311491) (lf 6493992579054663139336) (lf 125907840311491) (lf 125907840311491)) (node (lf 13282196222757233557544) (lf 7969885253729721565240) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 9060532320)) (node (node (lf 29140078338083) (lf 8043744288718243676218) (lf 29140078338083) (lf 29140078338083)) (node (lf 972891882211803272) (lf 7674521151578461880332) (lf 972891882211803272) (lf 972891882211803272)) (lf 3326217) (lf 9150539909450900865052)))) (node (node (node (node (lf 1106053) (lf 900814488306286632) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 8043699260418551283784) (lf 30239724216359) (lf 30239724216359)) (node (lf 130305886871749) (lf 765688909446594572) (lf 130305886871749) (lf 130305886871749)) (lf 3490077)) (node (node (lf 774704907479523460) (lf 136347495694376) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055115281) (lf 116555078434900) (lf 26941055115281) (lf 26941055115281)) (node (lf 12618104419557713788950) (lf 6272640665065582018582) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3391835)) (node (node (lf 954862087519248516) (lf 8043618184630142189620) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16711622837) (lf 6124949611188743929864) (lf 16711622837) (lf 16711622837)) (node (lf 6510288929) (lf 747687705076613156) (lf 6510288929) (lf 6510288929)) (lf 9060532264)) (node (node (lf 88521223397517) (lf 7896161326730020814902) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630687883331) (lf 7969786148149640167432) (lf 56630687883331) (lf 56630687883331)) (lf 811059) (lf 6641602571436743295004))) (node (node (node (lf 2483134469) (lf 98963160465448) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 963880278534307912) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 6051252713483388846100) (lf 5302214727) (lf 5302214727)) (lf 3522861)) (node (node (lf 3288473609) (lf 9150404810258172526636) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 1117010363385905238) (lf 12282388643) (lf 12282388643)) (node (lf 6510288983) (lf 828744801788035094) (lf 6510288983) (lf 6510288983)) (lf 3359079)) (node (node (lf 2214780949) (lf 918833286473154612) (lf 2214780949) (lf 2214780949)) (node (lf 1432179319744348190) (lf 666607515802435592) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 13134550210374361710628) (lf 7453250308979743342630) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 954863185621057590)) (node (node (lf 4228112411) (lf 100062404018230) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 7969885227341442498568) (lf 44535120453641) (lf 44535120453641)) (lf 8121147447) (lf 9150395794262824747036))) (node (node (node (lf 319495) (lf 918844280247222312) (lf 319495) (lf 319495)) (node (lf 102266125508770) (lf 1117002666804592712) (lf 102266125508770) (lf 102266125508770)) (node (lf 6107619411) (lf 7969741118750436147220) (lf 6107619411) (lf 6107619411)) (lf 3440955)) (node (node (lf 1543675923) (lf 9150503889449974857772) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319124) (lf 125351439925344) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136903762043081) (lf 6125039693076896153626) (lf 136903762043081) (lf 136903762043081)) (lf 3424627)) (node (node (lf 5972959241) (lf 8412697181293080428596) (lf 5972959241) (lf 5972959241)) (node (lf 14161600707) (lf 7305604282303086018568) (lf 14161600707) (lf 14161600707)) (node (lf 13208400238713586106406) (lf 972868785957175334) (lf 13208400238713586106406) (lf 13208400238713586106406)) (lf 963886877550231636)) (node (node (lf 6644129827) (lf 900822187169611834) (lf 6644129827) (lf 6644129827)) (node (lf 110514274869385) (lf 7231790286609372577804) (lf 110514274869385) (lf 110514274869385)) (lf 3187075) (lf 8412616103305648078876))) (node (node (node (lf 109960357789828) (lf 1026937269984591912) (lf 109960357789828) (lf 109960357789828)) (node (lf 130304007577765) (lf 9150611993433217990732) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510599237843) (lf 7969903248337021779988) (lf 121510599237843) (lf 121510599237843)) (lf 3457357)) (node (node (lf 3557007381) (lf 94565114314796) (lf 3557007381) (lf 3557007381)) (node (lf 101167352037526) (lf 1103500665894404116) (lf 101167352037526) (lf 101167352037526)) (node (lf 14698504347) (lf 7674593220167616217120) (lf 14698504347) (lf 14698504347)) (lf 9060024331)) (node (node (lf 120409073868947) (lf 837769592691966006) (lf 120409073868947) (lf 120409073868947)) (node (lf 125908377215173) (lf 7969732104954111623176) (lf 125908377215173) (lf 125908377215173)) (node (lf 1630361895557480490) (lf 118754235842622) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1117018060974129252)) (node (node (lf 55528894341157) (lf 9150548933142830039098) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 7969687071156861091852) (lf 120410282221763) (lf 120410282221763)) (lf 3162383) (lf 9150548916650155622428)))) (node (node (node (node (lf 1204359) (lf 981879282806915112) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 9150503904843137646664) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301325) (lf 891789699013197836) (lf 121510062301325) (lf 121510062301325)) (lf 3227943)) (node (node (lf 918828892453707908) (lf 136347495776296) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1450157) (lf 9150611997831264501844) (lf 1450157) (lf 1450157)) (node (lf 14564384967) (lf 7453232285785140805654) (lf 14564384967) (lf 14564384967)) (lf 3539291)) (node (node (lf 3691241495) (lf 7527172400960118521908) (lf 3691241495) (lf 3691241495)) (node (lf 34638576050203) (lf 7305541231908302716936) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 6789194542823244169252) (lf 6913040483) (lf 6913040483)) (lf 94567060471852)) (node (node (lf 121506840682645) (lf 954863183674900534) (lf 121506840682645) (lf 121506840682645)) (node (lf 118210990497987) (lf 7674674271766769500168) (lf 118210990497987) (lf 118210990497987)) (lf 2007251) (lf 8043555121041219354652))) (node (node (node (lf 10000343173) (lf 918834384642424872) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 981894676775387208) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750363153) (lf 720657308400746516) (lf 53331750363153) (lf 53331750363153)) (lf 3309873)) (node (node (lf 5436219409) (lf 837764095133827116) (lf 5436219409) (lf 5436219409)) (node (lf 6863008549520194945170) (lf 117654858547286) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287332425) (lf 7453367393773962166294) (lf 53332287332425) (lf 53332287332425)) (lf 3506535)) (node (node (lf 2214780937) (lf 8043735278220454035508) (lf 2214780937) (lf 2214780937)) (node (lf 1507488) (lf 666607518621007880) (lf 1507488) (lf 1507488)) (node (lf 130307497435301) (lf 7969786164642314584102) (lf 130307497435301) (lf 130307497435301)) (lf 1116992772206690358)) (node (node (lf 1319071) (lf 1026920777712959542) (lf 1319071) (lf 1319071)) (node (lf 48933703852101) (lf 7969930263337716285448) (lf 48933703852101) (lf 48933703852101)) (lf 2039929) (lf 819740900531290140))) (node (node (node (lf 1368199) (lf 109957605818408) (lf 1368199) (lf 1368199)) (node (lf 12483649698) (lf 963882477289128012) (lf 12483649698) (lf 12483649698)) (node (lf 14295916691) (lf 792714905257377812) (lf 14295916691) (lf 14295916691)) (lf 3277119)) (node (node (lf 10403094675) (lf 954857685848326188) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 136347495776352) (lf 34638441930791) (lf 34638441930791)) (node (lf 136354006221012) (lf 6789149501329412243482) (lf 136354006221012) (lf 136354006221012)) (lf 3252619)) (node (node (lf 10330573028832359645192) (lf 98962892390452) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 1613893) (lf 6789122469836043321352) (lf 1613893) (lf 1613893)) (node (lf 57731273498665) (lf 7453313361573549899818) (lf 57731273498665) (lf 57731273498665)) (lf 1117009264881107028)) (node (node (lf 12013838499) (lf 918836585679126586) (lf 12013838499) (lf 12013838499)) (node (lf 114912455598217) (lf 7969660049559096819724) (lf 114912455598217) (lf 114912455598217)) (lf 3318163) (lf 918820092333621276))) (node (node (node (lf 352267) (lf 981902372551442472) (lf 352267) (lf 352267)) (node (lf 1062946280693907620) (lf 8043744303011894837332) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510599237781) (lf 6125039690877872898070) (lf 121510599237781) (lf 121510599237781)) (lf 3293521)) (node (node (lf 99516339626131) (lf 1116987273641771052) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655861) (lf 1103500666968145956) (lf 3825655861) (lf 3825655861)) (node (lf 14832853149) (lf 87967910051872) (lf 14832853149) (lf 14832853149)) (lf 85770967449628)) (node (node (lf 981886983818403986) (lf 7822320307239519846454) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 125907840311429) (lf 6789149491433807593480) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676941) (lf 7969930296323065118788) (lf 15906676941) (lf 15906676941)) (lf 810733698323644444)) (node (node (lf 99517413499013) (lf 9150566947541339553850) (lf 99517413499013) (lf 99517413499013)) (node (lf 119860459299010) (lf 7305631306099873546252) (lf 119860459299010) (lf 119860459299010)) (lf 3293455) (lf 1026906483659112476))))) (node (node (node (node (node (lf 548869) (lf 1026906484061798428) (lf 548869) (lf 548869)) (node (lf 1026919682631049378) (lf 1026922976467779642) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 42336231399437) (lf 6272640659568023879692) (lf 42336231399437) (lf 42336231399437)) (lf 3408153)) (node (node (lf 81000834017446539126980612) (lf 119853210615848) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 9150548947436481200212) (lf 3288719399) (lf 3288719399)) (node (lf 9002984002601856041108) (lf 720658410730946582) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3490133)) (node (node (lf 117110136348821) (lf 7896026217641687826484) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825639465) (lf 134703462809670) (lf 3825639465) (lf 3825639465)) (node (lf 1794263) (lf 972865487422292000) (lf 1794263) (lf 1794263)) (lf 100059182333963)) (node (node (lf 15944730714125) (lf 900819988146356278) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670170696942895236) (lf 747672311913824264) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1712305) (lf 972886378143219782) (lf 1712305) (lf 1712305)) (lf 954848888546983964))) (node (node (node (lf 1597603) (lf 819754091852234792) (lf 1597603) (lf 1597603)) (node (lf 11208507526) (lf 954873079011115080) (lf 11208507526) (lf 11208507526)) (node (lf 8117504253868195217548) (lf 7305586274501646270484) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3522857)) (node (node (lf 1302673) (lf 810742497369554988) (lf 1302673) (lf 1302673)) (node (lf 3959857203) (lf 8412697199984778100822) (lf 3959857203) (lf 3959857203)) (node (lf 972895731106496662) (lf 7453250300183650320406) (lf 972895731106496662) (lf 972895731106496662)) (lf 3514795)) (node (node (lf 118209782145171) (lf 8412616116499787612212) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550750362) (lf 5534689829625983565832) (lf 12550750362) (lf 12550750362)) (node (lf 15369789635) (lf 7453367401470543560740) (lf 15369789635) (lf 15369789635)) (lf 954862086109429812)) (node (node (lf 990879889489084556) (lf 963870382661222454) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1646665) (lf 74773770518536) (lf 1646665) (lf 1646665)) (lf 134155586912434) (lf 7379508363183486566428))) (node (node (node (lf 13221601413) (lf 100062403674152) (lf 13221601413) (lf 13221601413)) (node (lf 89464347826477860678582308) (lf 109958277103688) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14027432081) (lf 6125057704176870785044) (lf 14027432081) (lf 14027432081)) (lf 3506485)) (node (node (lf 10805715081) (lf 8043681230626878980140) (lf 10805715081) (lf 10805715081)) (node (lf 1387137825643986964) (lf 1117012562409160794) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8120901717) (lf 7969885235038023893014) (lf 8120901717) (lf 8120901717)) (lf 3457387)) (node (node (lf 5973155863) (lf 9150539922645040398388) (lf 5973155863) (lf 5973155863)) (node (lf 6644342851) (lf 6789077433839769534472) (lf 6644342851) (lf 6644342851)) (node (lf 1099008066820014244) (lf 7305793449980110340134) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 954873081225707592)) (node (node (lf 6509830173) (lf 7527172404258653405242) (lf 6509830173) (lf 6509830173)) (node (lf 57729259970569) (lf 5903624713299868942348) (lf 57729259970569) (lf 57729259970569)) (lf 16712106168) (lf 837755299040804892))) (node (node (node (lf 2751602697) (lf 954875276826345512) (lf 2751602697) (lf 2751602697)) (node (lf 26941055082509) (lf 981896875798642764) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 7674728321559367811092) (lf 14698569875) (lf 14698569875)) (lf 3227973)) (node (node (lf 14161207443) (lf 9150548925446248644652) (lf 14161207443) (lf 14161207443)) (node (lf 93696104703966975552176150) (lf 1103483072902791176) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 190221619183690) (lf 765696606027989018) (lf 190221619183690) (lf 190221619183690)) (lf 3473785)) (node (node (lf 87421711769747) (lf 98963160875060) (lf 87421711769747) (lf 87421711769747)) (node (lf 97926681079912863791333380) (lf 720650714149552136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738601) (lf 7969930285327948841008) (lf 66527500738601) (lf 66527500738601)) (lf 1026940568519524363)) (node (node (lf 12013887651) (lf 954865382429720634) (lf 12013887651) (lf 12013887651)) (node (lf 936859236700815496) (lf 6493929530858903093260) (lf 936859236700815496) (lf 936859236700815496)) (lf 3211529) (lf 8412670146501176623132)))) (node (node (node (node (lf 286739) (lf 810742494416699432) (lf 286739) (lf 286739)) (node (lf 1026919682631049348) (lf 1116994970223198266) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1495239061920055308) (lf 6789167508031340363788) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3375389)) (node (node (lf 112711552868493) (lf 125351037239336) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 981901274113589332) (lf 4228243495) (lf 4228243495)) (node (lf 48934106488855) (lf 7453223278585886048278) (lf 48934106488855) (lf 48934106488855)) (lf 3424599)) (node (node (lf 954862087519248530) (lf 9150404814656219037748) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12416639157) (lf 5682227753418909384712) (lf 12416639157) (lf 12416639157)) (node (lf 14631485598) (lf 7453232293481722200100) (lf 14631485598) (lf 14631485598)) (lf 117656804573224)) (node (node (lf 1279038238836817932) (lf 8412634131997808754742) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 56629748359235) (lf 6789194527430081380360) (lf 56629748359235) (lf 56629748359235)) (lf 974931) (lf 85768752398364))) (node (node (node (lf 2483101701) (lf 981883680853491752) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 963880277863219272) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854109071898083468) (lf 6125012668180596998164) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3391789)) (node (node (lf 1140957193) (lf 7896026213243641315372) (lf 1140957193) (lf 1140957193)) (node (lf 12148170915) (lf 1026938369496318038) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 7231952421693516349462) (lf 66526426882133) (lf 66526426882133)) (lf 3457381)) (node (node (lf 963870385950048390) (lf 7822338320538517733428) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638576148511) (lf 6124985639985762959368) (lf 34638576148511) (lf 34638576148511)) (node (lf 57731139018789) (lf 936838889426518052) (lf 57731139018789) (lf 57731139018789)) (lf 98965107064884)) (node (node (lf 2214846487) (lf 8412697182392592056374) (lf 2214846487) (lf 2214846487)) (node (lf 40136939708425) (lf 7969876220142187741192) (lf 40136939708425) (lf 40136939708425)) (lf 2007221) (lf 8412526031313100505116))) (node (node (node (lf 1105927) (lf 102261024309288) (lf 1105927) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 9150611991234194735176) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839167571) (lf 738671709728833556) (lf 5839167571) (lf 5839167571)) (lf 3522871)) (node (node (lf 14027071633) (lf 9150485875051465343020) (lf 14027071633) (lf 14027071633)) (node (lf 99517816152213) (lf 1117012562409209946) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901705) (lf 936831192845123606) (lf 8120901705) (lf 8120901705)) (lf 3482023)) (node (node (lf 5972860937) (lf 963869283418030132) (lf 5972860937) (lf 5972860937)) (node (lf 14161584323) (lf 7969669054559328321544) (lf 14161584323) (lf 14161584323)) (node (lf 13208400238713586335814) (lf 909818391173873702) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 1117002667811340360)) (node (node (lf 2617548835) (lf 900822186498523194) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745161) (lf 6493920523659648335884) (lf 57730333745161) (lf 57730333745161)) (lf 16376496348) (lf 7896107269240841109532))) (node (node (node (lf 79174032212100) (lf 963886874261880872) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292645) (lf 112157300359244) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522515988) (lf 7969885233938512265236) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3293511)) (node (node (lf 1220629) (lf 9150566939844758159404) (lf 1220629) (lf 1220629)) (node (lf 101167352135846) (lf 1103463281961631756) (lf 101167352135846) (lf 101167352135846)) (node (lf 14832853203) (lf 7969732118148251156512) (lf 14832853203) (lf 14832853203)) (lf 3219847)) (node (node (lf 120409073885339) (lf 7822257256844736544822) (lf 120409073885339) (lf 120409073885339)) (node (lf 125908377182403) (lf 6789140484234552836104) (lf 125908377182403) (lf 125908377182403)) (node (lf 199018786078794) (lf 972878681561825336) (lf 199018786078794) (lf 199018786078794)) (lf 9060565088)) (node (node (lf 29140078370853) (lf 963872581281824826) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 6051225687487578062860) (lf 1663051) (lf 1663051)) (lf 3178765) (lf 8043744272225569259548)))) (node (node (node (node (lf 1204357) (lf 918828887084204072) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 918844281589432392) (lf 56628003282983) (lf 56628003282983)) (node (lf 112713566560397) (lf 7969786150348663422988) (lf 112713566560397) (lf 112713566560397)) (lf 3522845)) (node (node (lf 918820095555379332) (lf 125351171489832) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11215841098488869093392) (lf 116555346870356) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104419557713690646) (lf 6494001593950499291158) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3440987)) (node (node (lf 1237015) (lf 837768493180338228) (lf 1237015) (lf 1237015)) (node (lf 136351858475188) (lf 6272523563778688778248) (lf 136351858475188) (lf 136351858475188)) (node (lf 6510223393) (lf 7453250307880231714852) (lf 6510223393) (lf 6510223393)) (lf 9060565032)) (node (node (lf 121506840682651) (lf 8043735279319965663286) (lf 121506840682651) (lf 121506840682651)) (node (lf 98530627489893313900199942) (lf 792708308187611144) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 679987) (lf 6715389547731715719196))) (node (node (node (lf 4630683653) (lf 1116991671687872552) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128487) (lf 9150548940839411433544) (lf 57727649128487) (lf 57727649128487)) (node (lf 1712209) (lf 6125039689778361270292) (lf 1712209) (lf 1712209)) (lf 3178801)) (node (node (lf 5435957257) (lf 7379535393577343860780) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 1026938369630568534) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882121) (lf 972859988790198294) (lf 66526426882121) (lf 66526426882121)) (lf 3408231)) (node (node (lf 1543675913) (lf 918833287144243252) (lf 1543675913) (lf 1543675913)) (node (lf 11732412989545260630046) (lf 7305577260705321746440) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1603336999258325028) (lf 765703203097755686) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 963870384875814966)) (node (node (lf 4228112407) (lf 100062672453686) (lf 4228112407) (lf 4228112407)) (node (lf 57730333745223) (lf 891787499989942280) (lf 57730333745223) (lf 57730333745223)) (lf 7986798679) (lf 7379517370382741323804))) (node (node (node (lf 581639) (lf 954873077803057192) (lf 581639) (lf 581639)) (node (lf 11544125602) (lf 954875277631717452) (lf 11544125602) (lf 11544125602)) (node (lf 14430150867) (lf 747678908983590932) (lf 14430150867) (lf 14430150867)) (lf 3473723)) (node (node (lf 1812127763) (lf 7896161321232462676012) (lf 1812127763) (lf 1812127763)) (node (lf 1098977826827436180) (lf 1117018059967332448) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762026697) (lf 7305631313796454940698) (lf 136903762026697) (lf 136903762026697)) (lf 3473779)) (node (node (lf 5973155873) (lf 981883681659109428) (lf 5973155873) (lf 5973155873)) (node (lf 15235342531) (lf 6051252706886319079432) (lf 15235342531) (lf 15235342531)) (node (lf 13208400238163494748198) (lf 7969786166841337839658) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 116557293027412)) (node (node (lf 87650737709102135901454371) (lf 9150485882748046737466) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 114912455614601) (lf 7305577262904345001996) (lf 114912455614601) (lf 114912455614601)) (lf 3195139) (lf 900805694226759708))) (node (node (node (lf 109960827576454) (lf 116555078336552) (lf 109960827576454) (lf 109960827576454)) (node (lf 130304007577741) (lf 112157300408396) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307530437) (lf 936830093333495828) (lf 119311307530437) (lf 119311307530437)) (lf 3490125)) (node (node (lf 5704491029) (lf 1116987273641721900) (lf 5704491029) (lf 5704491029)) (node (lf 100617260679318) (lf 134700107366420) (lf 100617260679318) (lf 100617260679318)) (node (lf 990912328639266970) (lf 747685506053357600) (lf 990912328639266970) (lf 990912328639266970)) (lf 100064618266635)) (node (node (lf 837756402579759250) (lf 8412553067204515938358) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 117111478853765) (lf 738665112659066888) (lf 117111478853765) (lf 117111478853765)) (node (lf 1941733) (lf 7674737355146901635140) (lf 1941733) (lf 1941733)) (lf 136348502524006)) (node (node (lf 99517413499043) (lf 981886979791339578) (lf 99517413499043) (lf 99517413499043)) (node (lf 119860459299010) (lf 6051252709085342334988) (lf 119860459299010) (lf 119860459299010)) (lf 3211535) (lf 981870487116922908)))) (node (node (node (node (lf 1335431) (lf 94564442800168) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 7896161336625625464904) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306155323533) (lf 5903633724897170210836) (lf 130306155323533) (lf 130306155323533)) (lf 3309863)) (node (node (lf 647199) (lf 7379508371979579588652) (lf 647199) (lf 647199)) (node (lf 11879686289) (lf 116555346919508) (lf 11879686289) (lf 11879686289)) (node (lf 14564384919) (lf 7674593214670058078230) (lf 14564384919) (lf 14564384919)) (lf 3318163)) (node (node (lf 5838725143) (lf 7822320306140008218676) (lf 5838725143) (lf 5838725143)) (node (lf 1414162721943142426) (lf 7453115184498247565320) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181475939) (lf 7969786163542802956324) (lf 7181475939) (lf 7181475939)) (lf 1116987274648551468)) (node (node (lf 121506840682637) (lf 9150539923744552026166) (lf 121506840682637) (lf 121506840682637)) (node (lf 963880284776317062) (lf 7969822176946659196936) (lf 963880284776317062) (lf 963880284776317062)) (lf 2007219) (lf 774704904257503260))) (node (node (node (lf 11074084997) (lf 954863182198259752) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128485) (lf 981894677043822664) (lf 57727649128485) (lf 57727649128485)) (node (lf 101553310987325458780586000) (lf 7305631310497920057364) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3375413)) (node (node (lf 9731940489) (lf 9150422824656682041388) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 1117010363385954390) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 7674728322658879438870) (lf 66526963769429) (lf 66526963769429)) (lf 3342697)) (node (node (lf 3825475607) (lf 954862083492184116) (lf 3825475607) (lf 3825475607)) (node (lf 1441952) (lf 5903633718300100444168) (lf 1441952) (lf 1441952)) (node (lf 1099008066820260036) (lf 792724800862027814) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 954865384644313146)) (node (node (lf 10671579287) (lf 9150611981338590085174) (lf 10671579287) (lf 10671579287)) (node (lf 57729796874309) (lf 936823496263729160) (lf 57729796874309) (lf 57729796874309)) (lf 8121032793) (lf 8412535038512355262492))) (node (node (node (lf 1630343) (lf 1026930672914726952) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 963882477557563468) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 7969822183543728963604) (lf 14698602707) (lf 14698602707)) (lf 3309887)) (node (node (lf 12013707411) (lf 9150539918246993887276) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930775) (lf 1117018059967348836) (lf 34638441930775) (lf 34638441930775)) (node (lf 1117012018962530504) (lf 7453232287984164061210) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3375481)) (node (node (lf 10330573028833030733832) (lf 98963160825908) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 46734412161093) (lf 7231844327605877866504) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755017) (lf 909820588183765034) (lf 66527500755017) (lf 66527500755017)) (lf 117656804655190)) (node (node (lf 15235063971) (lf 9150503897146556252218) (lf 15235063971) (lf 15235063971)) (node (lf 119310502109321) (lf 666609717644263436) (lf 119310502109321) (lf 119310502109321)) (lf 3514795) (lf 918820093004709916))) (node (node (node (lf 614411) (lf 117654187327528) (lf 614411) (lf 614411)) (node (lf 1062946280693907596) (lf 963886874932985940) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307415701) (lf 6493974572352735019030) (lf 119311307415701) (lf 119311307415701)) (lf 3375445)) (node (node (lf 117108525670547) (lf 1116987273641803820) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524279136309) (lf 1103500667370799146) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832804045) (lf 7305793446681575456800) (lf 14832804045) (lf 14832804045)) (lf 85770967498780)) (node (node (lf 981886983952621714) (lf 7896107283534492270646) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 125908377182341) (lf 747672309095251976) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676909) (lf 936856481612562500) (lf 15906676909) (lf 15906676909)) (lf 819740897712603164)) (node (node (lf 125906229502117) (lf 1026922976333529146) (lf 125906229502117) (lf 125906229502117)) (node (lf 14631395522) (lf 7969714092754625363980) (lf 14631395522) (lf 14631395522)) (lf 3326223) (lf 85768752857116))))) (node (node (node (node (node (lf 155659) (lf 9150611967044938924060) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 1026922976736215098) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 6494001588452941152268) (lf 44535388872717) (lf 44535388872717)) (lf 3490073)) (node (node (lf 95117487743109) (lf 1026940568519524392) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228259887) (lf 981901273442500692) (lf 4228259887) (lf 4228259887)) (node (lf 9003002017000365523092) (lf 6125057705276382412822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3539285)) (node (node (lf 117110136283269) (lf 8043600170231632674868) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279119913) (lf 134704670769240) (lf 66524279119913) (lf 66524279119913)) (node (lf 14698602655) (lf 6272640672762163413028) (lf 14698602655) (lf 14698602655)) (lf 109960223064104)) (node (node (lf 18143888187405) (lf 9150485880549023481910) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670172895966150788) (lf 6494019600652427411464) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906513073) (lf 972891875701358672) (lf 15906513073) (lf 15906513073)) (lf 981870486713860124))) (node (node (node (lf 873787397950718084) (lf 900818886352863272) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100066766635142) (lf 954873079279550536) (lf 100066766635142) (lf 100066766635142)) (node (lf 8707800064226900869260) (lf 7969669061156398088212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3260715)) (node (node (lf 1302663) (lf 9150395803058917769260) (lf 1302663) (lf 1302663)) (node (lf 3959873587) (lf 981902373356781654) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 7305703369191469744150) (lf 1777753) (lf 1777753)) (lf 3375461)) (node (node (lf 118209782210711) (lf 900818888366293044) (lf 118209782210711) (lf 118209782210711)) (node (lf 102816283967642) (lf 5682263782215928414216) (lf 102816283967642) (lf 102816283967642)) (node (lf 15369789603) (lf 882795693897973796) (lf 15369789603) (lf 15369789603)) (lf 963869285364187188)) (node (node (lf 990878240020267148) (lf 963870382929657910) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120453701) (lf 7305793433487435923464) (lf 44535120453701) (lf 44535120453701)) (lf 2040053) (lf 7527082315773431414812))) (node (node (node (lf 11074183301) (lf 100062672109608) (lf 11074183301) (lf 11074183301)) (node (lf 89464347826474012186542088) (lf 1117002666804510792) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14027399313) (lf 6272631656766815633428) (lf 14027399313) (lf 14027399313)) (lf 3522869)) (node (node (lf 11879456905) (lf 900814489917128748) (lf 11879456905) (lf 11879456905)) (node (lf 1387139475112755220) (lf 1026940568653824090) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 66526963769417) (lf 891795196571336726) (lf 66526963769417) (lf 66526963769417)) (lf 3506539)) (node (node (lf 2214764553) (lf 8043744285419708792884) (lf 2214764553) (lf 2214764553)) (node (lf 5033746499) (lf 7231799291609604079624) (lf 5033746499) (lf 5033746499)) (node (lf 57731273482311) (lf 7969876236634862157862) (lf 57731273482311) (lf 57731273482311)) (lf 963880280480464968)) (node (node (lf 10805829789) (lf 7822320309438543102010) (lf 10805829789) (lf 10805829789)) (node (lf 57730333810761) (lf 6051198665889813790732) (lf 57730333810761) (lf 57730333810761)) (lf 136905573990584) (lf 9150422815860589019164))) (node (node (node (lf 4899086345) (lf 112156629106728) (lf 4899086345) (lf 4899086345)) (node (lf 1351106279510458404) (lf 9150566957436944203852) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8043744303020015894674) (lf 7969876226739257507860) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293509)) (node (node (lf 12013756563) (lf 981879283209945132) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 1103490769484300296) (lf 101717107957927) (lf 101717107957927)) (node (lf 190221619183642) (lf 7305793443383040573466) (lf 190221619183642) (lf 190221619183642)) (lf 3506553)) (node (node (lf 102815008792731) (lf 1116991671688282164) (lf 102815008792731) (lf 102815008792731)) (node (lf 117111478853827) (lf 6125057697579801018376) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731139051561) (lf 972874283515314224) (lf 57731139051561) (lf 57731139051561)) (lf 1117012563415990362)) (node (node (lf 15235113123) (lf 954865382698156090) (lf 15235113123) (lf 15235113123)) (node (lf 972888033719779464) (lf 7231799293808627335180) (lf 972888033719779464) (lf 972888033719779464)) (lf 3227913) (lf 954848889755303964)))) (node (node (node (node (lf 548899) (lf 819749693805658152) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 7822338331533634011208) (lf 1368103) (lf 1368103)) (node (lf 130306155323595) (lf 7453250294686092181516) (lf 130306155323595) (lf 130306155323595)) (lf 3440925)) (node (node (lf 95118293049477) (lf 6845890600) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 9150566961834990714964) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 7969732112650693017622) (lf 47834326425623) (lf 47834326425623)) (lf 3490135)) (node (node (lf 954862087049461892) (lf 7379535397975390371892) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136901614297269) (lf 5903588682303826657288) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510288977) (lf 7674593222366639472676) (lf 6510288977) (lf 6510288977)) (lf 9060483112)) (node (node (lf 1279039888305586188) (lf 918834386387435574) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 56630151028807) (lf 7305703361494888349704) (lf 56630151028807) (lf 56630151028807)) (lf 974899) (lf 85769020833820))) (node (node (node (lf 4630585349) (lf 98962489376808) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 8412679177889687191624) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465227) (lf 7305604288900155785236) (lf 5436465227) (lf 5436465227)) (lf 3440941)) (node (node (lf 2214731789) (lf 8043600165833586163756) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 117654590062678) (lf 12148170899) (lf 12148170899)) (node (lf 5973401685) (lf 7674674279463350894614) (lf 5973401685) (lf 5973401685)) (lf 3506533)) (node (node (lf 963870386419851398) (lf 7896125296833490157620) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11732412989545260630046) (lf 6493920521460625080328) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1603338648727339076) (lf 972867686445547556) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 1116991672695062580)) (node (node (lf 4228128799) (lf 9150566945342316298294) (lf 4228128799) (lf 4228128799)) (node (lf 48933703852103) (lf 882780300735184904) (lf 48933703852103) (lf 48933703852103)) (lf 8121147495) (lf 810733701679185948))) (node (node (node (lf 73735) (lf 1026922976333217832) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 109958277152840) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 6494001592850987663380) (lf 6107603027) (lf 6107603027)) (lf 3359035)) (node (node (lf 14027202705) (lf 8043699245025388494892) (lf 14027202705) (lf 14027202705)) (node (lf 101716973625493) (lf 1117012562409242714) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441764553) (lf 972859989864153110) (lf 119311441764553) (lf 119311441764553)) (lf 3359091)) (node (node (lf 5973155861) (lf 9150548929844295155764) (lf 5973155861) (lf 5973155861)) (node (lf 15235326147) (lf 675614717875765256) (lf 15235326147) (lf 15235326147)) (node (lf 13208400238713586335782) (lf 7969930279830390702118) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 112159246516300)) (node (node (lf 2885984291) (lf 8412616119798322495546) (lf 2885984291) (lf 2885984291)) (node (lf 99135754527527676485861384) (lf 6789068428839538032652) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 991329) (lf 8043681221830785957916))) (node (node (node (lf 900799099506311300) (lf 981901273039798312) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119232770189) (lf 1117004865827766348) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531270608053633044) (lf 891794097059708948) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3342663)) (node (node (lf 3556941843) (lf 1026915279752134700) (lf 3556941843) (lf 3556941843)) (node (lf 101167352135830) (lf 1103472078591655956) (lf 101167352135830) (lf 101167352135830)) (node (lf 14832853147) (lf 738678306798600224) (lf 14832853147) (lf 14832853147)) (lf 3416479)) (node (node (lf 102815008776339) (lf 7896044233139708969014) (lf 102815008776339) (lf 102815008776339)) (node (lf 117111747322053) (lf 7305649318299359805448) (lf 117111747322053) (lf 117111747322053)) (node (lf 199018786078762) (lf 891820483057057854) (lf 199018786078762) (lf 199018786078762)) (lf 136348502524000)) (node (node (lf 55528357437477) (lf 8412679170193105797178) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979623499) (lf 6125012663782550487052) (lf 58829979623499) (lf 58829979623499)) (lf 3244301) (lf 8412679153700431380508)))) (node (node (node (node (lf 1335429) (lf 954857684640038952) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 8412634141893413404744) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510062301381) (lf 792710507210866700) (lf 121510062301381) (lf 121510062301381)) (lf 3359011)) (node (node (lf 918828891648401540) (lf 1117018059967332392) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1369121227842846736) (lf 1117009263874277460) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14564384979) (lf 6789149499130388987926) (lf 14564384979) (lf 14564384979)) (lf 3473755)) (node (node (lf 3691175955) (lf 837768493851426868) (lf 3691175955) (lf 3691175955)) (node (lf 1531963) (lf 6493884492663606050824) (lf 1531963) (lf 1531963)) (node (lf 1585320401054597152) (lf 7969759141945038684196) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 136348502523944)) (node (node (lf 121506572230805) (lf 954863183003811894) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217785703672605851654) (lf 7231952413996934955016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1666396739890462770) (lf 7379472334386467536924))) (node (node (node (lf 4630814725) (lf 837769590141796392) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174537) (lf 981894676372734024) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750412361) (lf 6493974571253223391252) (lf 53331750412361) (lf 53331750412361)) (lf 3244337)) (node (node (lf 3288604689) (lf 7527109346167288709164) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 1026938369899003990) (lf 12550824099) (lf 12550824099)) (node (lf 5973401673) (lf 82470351912982) (lf 5973401673) (lf 5973401673)) (lf 3424615)) (node (node (lf 3825393685) (lf 9150503893848021368884) (lf 3825393685) (lf 3825393685)) (node (lf 12416589985) (lf 7674512142180183867400) (lf 12416589985) (lf 12416589985)) (node (lf 1603338648727093284) (lf 6789194543922755797030) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 100064618610742)) (node (node (lf 10805829787) (lf 1116992771199860790) (lf 10805829787) (lf 10805829787)) (node (lf 48933166964745) (lf 7674755336560062316552) (lf 48933166964745) (lf 48933166964745)) (lf 7986798647) (lf 7527091322972686172188))) (node (node (node (lf 1122439) (lf 963880277192015912) (lf 1122439) (lf 1122439)) (node (lf 12483657899) (lf 9150539935839179931724) (lf 12483657899) (lf 12483657899)) (node (lf 14698586323) (lf 6494019607249497178132) (lf 14698586323) (lf 14698586323)) (lf 3506491)) (node (node (lf 5570224147) (lf 8043735273822407524396) (lf 5570224147) (lf 5570224147)) (node (lf 1098979476296204436) (lf 7114375264) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1117012018962530504) (lf 7969714100451206758426) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3506547)) (node (node (lf 5973155849) (lf 9150566944242804670516) (lf 5973155849) (lf 5973155849)) (node (lf 14161633475) (lf 6125039683181291503624) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755045) (lf 792726999885283370) (lf 66527500755045) (lf 66527500755045)) (lf 1026937272333533268)) (node (node (lf 11208532131) (lf 7822338323837052616762) (lf 11208532131) (lf 11208532131)) (node (lf 119310502125705) (lf 7453151215494289850380) (lf 119310502125705) (lf 119310502125705)) (lf 3227907) (lf 900805694495195164))) (node (node (node (lf 106507) (lf 116555346772008) (lf 106507) (lf 106507)) (node (lf 130303739076749) (lf 1117004865827815500) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330785989) (lf 972858890352525332) (lf 121510330785989) (lf 121510330785989)) (lf 3178833)) (node (node (lf 5704687637) (lf 9150611975841031946284) (lf 5704687637) (lf 5704687637)) (node (lf 1515577) (lf 1103483073842315286) (lf 1515577) (lf 1515577)) (node (lf 14832853205) (lf 792721502327144480) (lf 14832853205) (lf 14832853205)) (lf 810733703893778460)) (node (node (lf 981871590655615122) (lf 9150422830154240180278) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 125907571875973) (lf 6272640657369000624136) (lf 125907571875973) (lf 125907571875973)) (node (lf 1941709) (lf 7969885260326791331908) (lf 1941709) (lf 1941709)) (lf 136348502524010)) (node (node (lf 125905692565667) (lf 8412697184591615311930) (lf 125905692565667) (lf 125905692565667)) (node (lf 13691871426) (lf 6125039685380314759180) (lf 13691871426) (lf 13691871426)) (lf 3244303) (lf 8412697168098940895260)))) (node (node (node (node (lf 1597575) (lf 1026915279751708712) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 8043735289215570313288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793800333) (lf 6124994653782087483412) (lf 121509793800333) (lf 121509793800333)) (lf 3326247)) (node (node (lf 647215) (lf 7822230229749414133804) (lf 647215) (lf 647215)) (node (lf 1450129) (lf 1117009263874326612) (lf 1450129) (lf 1450129)) (node (lf 119311441649815) (lf 7969741119849947774998) (lf 119311441649815) (lf 119311441649815)) (lf 3408225)) (node (node (lf 5838921751) (lf 7896107282434980642868) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 7674476113383164837896) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181492323) (lf 792723701350400036) (lf 7181492323) (lf 7181492323)) (lf 819754097288069172)) (node (node (lf 121506572181645) (lf 8043744286519220420662) (lf 121506572181645) (lf 121506572181645)) (node (lf 109964519030918) (lf 828737105206640648) (lf 109964519030918) (lf 109964519030918)) (lf 1859795) (lf 8412490002516081475612))) (node (node (node (lf 13221568645) (lf 981884780365135912) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 9150566955237920948296) (lf 57728185999397) (lf 57728185999397)) (node (lf 12396576851988690042896) (lf 7453205263087864905748) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3391797)) (node (node (lf 10805715085) (lf 7527172396562072010796) (lf 10805715085) (lf 10805715085)) (node (lf 1387139475112869924) (lf 1117010363385987158) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 6510288981) (lf 7969876227838769135638) (lf 6510288981) (lf 6510288981)) (lf 3359083)) (node (node (lf 5972959255) (lf 8412670159695316156468) (lf 5972959255) (lf 5972959255)) (node (lf 12349472928) (lf 6051207670890045292552) (lf 12349472928) (lf 12349472928)) (node (lf 1099008066820260004) (lf 7453313359374526644262) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 102263641866298)) (node (node (lf 1302683) (lf 100062672502838) (lf 1302683) (lf 1302683)) (node (lf 44535120437257) (lf 972852293282758664) (lf 44535120437257) (lf 44535120437257)) (lf 8121032761) (lf 819740900933943324))) (node (node (node (lf 1122313) (lf 109958008471592) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 9150548943038434689100) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134467) (lf 972858889278570516) (lf 14430134467) (lf 14430134467)) (lf 3350935)) (node (node (lf 14161191059) (lf 8043744281021662281772) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 1117018059967381604) (lf 31339772698647) (lf 31339772698647)) (node (lf 136354006221000) (lf 7674593216869081333786) (lf 136354006221000) (lf 136354006221000)) (lf 3408249)) (node (node (lf 1269787) (lf 1116991671688233012) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 7305631303900850290696) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500754985) (lf 891806191687614506) (lf 66527500754985) (lf 66527500754985)) (lf 117656804704342)) (node (node (lf 11476983971) (lf 7896161328929044070458) (lf 11476983971) (lf 11476983971)) (node (lf 119311039013001) (lf 6051207673089068548108) (lf 119311039013001) (lf 119311039013001)) (lf 3547567) (lf 9150503880653881835548))) (node (node (node (lf 1155085) (lf 1026938369496236072) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 8412679184486756958292) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510330671253) (lf 6789122477532624715798) (lf 121510330671253) (lf 121510330671253)) (lf 3391829)) (node (node (lf 117110136283283) (lf 7379517383576880857140) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825655849) (lf 1103490773510832196) (lf 3825655849) (lf 3825655849)) (node (lf 14832803997) (lf 7969885240535582031904) (lf 14832803997) (lf 14832803997)) (lf 1116978478555529244)) (node (node (lf 1286173) (lf 8043681236124437119030) (lf 1286173) (lf 1286173)) (node (lf 8412670172896167502018) (lf 7305658325498614562824) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906480301) (lf 972885278631592004) (lf 15906480301) (lf 15906480301)) (lf 837755296490520604)) (node (node (lf 125905692565637) (lf 102261427273786) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 6125057699778824273932) (lf 1679437) (lf 1679437)) (lf 3162391) (lf 85769021292572))))))
set_option maxRecDepth 524288 in
private def p25527 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15dc2e64e3d80960e0271dc21f001e0e5a0cfc0c3033e106c04a45fd804a0e0a002c5f30bfa178c30580049c730774103400580d600141ca4e378b4e173270cc349074536ee27e85cc9b5700841014da983ba082a378c349073d1bbe2a58341072d1bb622185888dd7025c28081a28dc70dc42bd8dbb0a791a3e34786ce8bbf177c2cb46db819a072a36cc34f069a169213bc2770b991b5e324863c8dab00ec6cf46cd819a1122313c0d91b4d0cbe313865b065d17b603b85ec841b014c10645d980fa17622e9c0550ba5093603d824c8d8b0a3470c46b7808e36aa355c3c91b5101ae027806a843b014c10e408580ee0212127c07b049d0e6602a8398872f01541cb408380ee020a1cac0550729087e029821e8443014c110412180a204822e1c5a70b851a6637186988d4b1b8c35b468d8dc61a32330c6e30d5518b6377862c80231b6c00845f38dd617ca2e8c6eb0ba1196633086588c8f198432346338cc218ca312c6610c49185633086148c13198430446a38d4a1a8a347c6a50d1d1a1635286848ceb1a9433a46718d4a19c2309c6a50c251afe36686c48d731b3435c46738d9a19ca356c6cd0d59175e37885d683ab1bc40ea46bd8de21afa359c6f10d65197e32f86bc8bab1bb42ea45978db2165a367c6d70b2d185e36a85968baf1b3c2cb41d58c2e0752008c5d7002117562ea80108ba317440084e35863606cc145832e8a7f16a429f42d58b5a0b52113c05b044d089602d82248453016c11444838b56120a1cfc05d073d04a602c8128825f0164097413180b204c203ac05700e904b602c812c82570164095453d8b5214f22a2c5a90a8915062d485408a8716a42a144898b561222242c5ab090912062d58480890f16ac243407180ae01c2169c5ad05a50b5e2d682d685a316b416843a180ba0e82719c351073901be01f806e8457016c1154df9837201646fc4e3184d238be32186318d9a18c2716c2070d9715ec2e6469d80b206e409445c389a6170a19ac6cb06690e8e02e83a28cbb1a7432e4e2b8886108a2fcc057007a01c2050c5f9014137ee01c80571bf5368601e8da09c5300f46d84e27807236c2712c0cf015117b62f680849c4719a42f14e218da21ad270fc29d0151387606581ca9c37016c0544e19836601e406a82e11be9176605984330bb1179e2f380a08bef03042c445e78bee179c03545fd8bfa028270bc47d09c1176612183b9009e17622f9c5f301410cc618d8330841b083410f46cb8d960282368c6ef0da2165a6d3c0471b4d106620c84488d9717e432dc6cb0cb517d600880a10bea1752314c69d0c51385602c81c1093a04aa0b1c1b300f2058a332c6db0cc919be0ec827c8c17197c3374163865e058c32e869d0c1537966f28e028bdb17b4050424d86360932111c05b0445384e03d824c8ca31bbc3284e0580ae38122f8c6290d3a17c230cc0c104e21862708ce0f128603d43d84e0f81e603dc3f446238d9a188a706c0c5067901b605280a700d9382e13881a88d271bbc34946e18dc61b822fdc5fb014119fe377867e9c130a941604e05818e01b2701c2a5057d37be19f80bf1bdd176e05e85da8c371b6c30d45e78db6179a6fac05101423814090464f8de2193a30ec5971bea1a9a30cc043012517b62f986eb0bd9176e01c80928ba7186430e85d30bb6178c3368e028cd717dc05045d9814217cc2fb85d30bb2178c3358e039c0601aa703c6db0cd501b601d806c8c031b6c3004e058c021b6c2fb463b8bb618ea701c005072d37be0cc8dee8bff1bac2ff4e0183e22ab26fbcdf70c3137fe37586189bfb076412d46698dd619a22fac6ed0be937ee05e806c9bf303640944df78dd6178a6fac6f10d9d37ce2ed861c8d831bbc360420d8c3a02842ed85fa840b081400b820c9be30f74039463581c205f214ac295014218d437585f29bdf0104049422383ae088a039c05700e537b600c80250405365601f8d948c9b16ac1b784fd0901177e2ef864c9bbb377432745c78b5613442e34deb83c2078c2d24de98b4e13542e1408b811610b26f3c1610311379636f863f8dde18fa6f0c5ad1bc1378e2da83910921378615482d29bbf077401346498de219226eec6f10c79376e227846c98f313e42e646d3889a36f234cc6d30b2d1a4630786818dc61a02303cc7919320c6c64945c58b4e17122eec5dd0c0d17862f0869109c9195e34c86a50cad376633e8dd78de21a426eac5a70b85374e2738dd18b2e1a5437186d29b9f19f4344c6f10d1137361918325056e09526e5cdc10b49372630786418dc619026e3c33d1b8b0a7c0544dc388a6139a6e0c021004614a26dfc1e704a936f62dc84b3023e124a6ddc5991b2136e627e857b06f2108a6dbc5a90a7a172c2404db5889a11aa6d9c01500460e026d8c057018e01b26d7c35107e936b66d68bbb07622eca6d6cda9177a0ed45d84dab821200841044da9878e0ebc5da41dd83b607742d2439d80ba0e726d3c2cf021136960dd850c9b4706e40e54da1818a367e02b806c80df031402b83dd00dd367606c810a9b37169c2e34d998376072a6cbc05707aa0e7a6cac05701920f6c0374d93840207e40134d918a0217322b8c3ef0ae11aa637786a89b1f0fbc27540e981d205da6c6c45908b6009a115c1df0455362e22984e49b1336244be84c71341362625884b51301) (q (ReplayFast.packedGroup 6 0x43c07b8eb08023018c03383110e0616dc18987010de6129c02e8059009a006c00986a30436086435d8ca7198e0a5c1c8838d0c6e1c3400884d101de043c61446bb86221c0c189801b002604d47b082e109a2043c63046a380b60164650854f02761a8c35d47278b8a107418983110e4e028c22485770b0a169c05380a30b9a0cf428081ca8e4f016c02b8013003a2dc41018727177a2e0411a829b17211c9e02d805900d21cc43a582171aa23274121813b1a720cdc6794725882e1732390c23516d510762e284a70b86135468183d9083a3d64386441d8626107238ccb57046a2d62369c239048633c220ecd030b86169c05380a30036004c08785850e321b4c19e850d0396028c00984fb02da173420e81a68e33070c19e46d38b86340c188801b0026043c17b87270e421b4c39287550e32380c32286a38d46145a38cc1e903da07c438c8f5d0ead1c9e2e185a7014e028c77a81cb0a1a13ec2c085cc8da71b4c07b87288da7145c350868d01ee1c7c36987268e431cf407b87209ecf13ec2e64ef580b6015c77a4f6581ee382432286851ded316e62d8b2f0472313a6e7cee91c11343e02d805905620bd2681c5c300ba015c1f283111a1d33ce02d805716c233cc11c8d029a1f0d6c687870d0e161c0c7b085b9089a124c6e7846a9a1f169c5b88d0f0aea16241898f638026007414d82029a1f007c00d8013003a0e1c10485770b9a0b2427c84671cb12dc602d80571ec63d94687823916e13d9602d8057046209045c04f6380b6015c5de8d51045e34b2139c2730b993d86386811f0e05346e119822f1a353d7e7ad8f5f05f60bfc3804f5f8e060c1438f42f180b6016415482f09ebb15f42a24f5b80b601641794f598e1e017402c805706220c4c3818701023e3d4c38584d50e0e3d646618ccd07722d2a7acc70f06221c0c18987011ea61c2c26a85a71eaf028c2248f558aee36ea7a9c44d1ea2373c6de4c798afe31e27a8c0f71d51174e2e9821e9e9f13ec0d44f4780723d1a6f8c03f1be133de67b823319e93d366f582269e970d642d24f49836a04827a3c0bd00e115c62b88f458d7e1a5a7a1c6bd0c793d0609582f4927f0ac419146f98df203cc07b87e48df31eb407a893e8def3d0437b80f70df13d0607a80f30e493cfe02c80a89e7b0a9c0b08dd294e3147428f8a709e4f02047934f3b88aa169279cc3a307cd00ee01d80729e6f0d8423886830d0e1ab432385350b260b0a79ac51d0a5d16362c6858f1dd93cce2e58f31834a068c02080969d3b14fc29e804b1d393a8e28e8ea30ad93cbe15780ff05a93cb628e86a70d7a15b2795c57f012209f2794c36906ee009a793c18f0d2211ba792c04501353c8e28e85311d373a6c3584f2181ea3bda5f5c5a105a12f9e7908beb08022f9a790c403080a32f278fc3470be93c761b18f1b8d9e3c66342846a9e2f1a143674f158aea1732789c5311e231ab43214f0f854603cc1604f0d85460b02785cc3303062f1a69acb77048234d2784c1ef1e0f14742984f0582c23b92781c5a105a93c0628e8eff849615ba77ec3ef09c93bee25f8dda9df313446ea4ee789ee3b9a61dcc35183a0b8461d4c5f98be050c1708c5298bf2ccc0a18c5e9def1134257846c9deb30d45948239188535762dc811f095e03d42498dcf08d9329612583ef194a3572779c1ed049634561f78d14994b32941708d329de3147412583ef0ae53bbe22784bf01ee3bb62368eeb85823ba632386869dcf115c27a4ee584963b8e1f78ce29dc3114c6c74edf84960c742b786bf0ca93b76356852e9db707bc7554ed98b5a173276bc18517f93b560ef82249da7011404b4ed190e621941af88549d9f07940f385a49d9b01ec14185fa9d97075c1124ec981963b1e0dd80a89d8b07641294ec38a3a14d2760c40308022f4a75fc51b0a3e26ea75ecbdb02862f0275dc0cd017e2f6275cc3c9077e32fa2f2c047021d107620e8579012d17562ea85e49d6f012c0134eb5853215fc046827c826306f407081309d67126c1d04eb1984e126c612427584ea3abe06080969d5b0ac419042dd9a820b7464f4eab8a3614c2754c44d095211b2089c6b30d4d043608980150219193622b864c9d4f115c2404ea586a20e7a751c52f1d4319843614e9f8aea16221c4c52703ee14fa1bfc37f00320e2274ec34b07013a6e32382be9d3316842a14e9789ee115c2414e958cfe1aa4297859108d53a4e22b84869d2307f416a4e8f86f2121a746c3731d171154242434d8b3e14fc29e804b069a0e02744c45509053a1e35e862a9d0b0de42a14e838a4e009a740c6950d0211b273fc5270a4a009a73ec10505a939ee14d833c9cf30a9418e4e7783b2095273ac51d0ae537ce22784ea8cdb014c3368e071be619ac004821e9ce702fc0544e71802a080a737c34907a20e72710ce210a9d39b602280949cd70e5c711ce2300d539a60dd8e67819a02a2653ccab0772329a732c5ad0b520822731c02f0166090c1e2806a9cc300e404a40e989e203a272fc1bd025139761028207055a0b4a72dc3df00e9396629485a49caf13f472ac5ab0b99394e27f85cc9ca30d541a985a4833b106c0ce80949c9f1b641c04e4d88aa1202725c6990d2a1392724c61b043937de6fb821c9c8f0aa41684e45838204a22c3c5870b99390e2bb8d909c83133c22a864c9c7f) (ReplayFast.packedGroup 6 0x15c59c873d0dea2cda39ac5c10bae1b72386c05700ee1c3400884c90e6a2cdc59c873d874a028c22484e109be1cf402b805b165a017459a8b3b0a961dc43ba47358992004438680770e6a015c02e8ae7074a2ec431b8af117652c6e1d58baa95d718dc72a47358e1a0e9439a8637014611241d2801115d613842d5869e8ee315742b1877095d7015c58d85cd15d60ed45744b1b89fa2c0a586c59f09490e361c68b849607006c009810f02162c062d68d908e6b01dc02b873509922eea39ac05700ee0e940088e1717560eac5de470d8e1a01dc1d280a300ba1cd458083cd078a2c345818d770e4a3602586c01100ba385c57f8d7509c218dc34f4b01874a132402e8d830c6e2c140088d8515e31a7c270473580ee0e9400880a3075a0ee41db87351afe2c046be84490c6e36ec2704735876e00441d2870d1c2e0ee405180771b0e112420b8637160e1732386c077074a028c386872b875a0ee43958c7518d21c9622486370e491c36008805d00b6314463782390e1a157438b472b803e004c2d585a9070a2bc2248c1ad178110de21b8cd5030a2fea21bc18703022fc203bc43700ee0f2c1e48735074a004402e84df1b0910ee2ca858f092110de03b83bf07921cd421b843b074a004402e805909162c6c586872b1c2e32e409d8cfc961b004405380a300ba016c02c801f0026072c0c8819b164e2c342d585cd0aee0e0c65c8d451ade1b146734b278b523c5258dc07707961cd402e8059163604d46634b1b8e6a01dc1e5805d18dd2c3e02e8059190204d461e4b0d80ba007c00984e1070a35da39ec45509fa3a3a03bc4c900ba1cd402b8bb300b62dfc02c8b49086e10ec1d28011014e028c26f848b0a2a2d7c0e58ba1036a0b8414686c516a6064c0c88b1b166a01dc0698df48e73115c286473587660ec41d783a50022015c5df84e100ae0ec41d783b3177e0e9c5d78479074a1cc457585cc8e63007c00985770aea0e0a38fc3a509c11c362e787748e171c7439781f30ee51c1e3838b291612060c59347078e0e2c3c0c28b508e0f061c0c08b0c8e0715dc1fb46f780ba015c5cc83b1173d1bd602e805716760ec459a45f5801e000c735441d80ba016402b8b4f07622d221c9c05d00ae2d941d88b5e84e701a42b08391176908662ba853c842b146c2974211889a378a08cc4f91db100466ea8011086a169c053805d00b6016402b801b00261c0410c84d309aa0f942e28313021e084410a850d04e60e4c121811919410e4e02d80590726307c64a8147066e31ea1c9c05b027604d477a8337189d09ce02d80570036004c0878059003a2e145968b4102661bdc5ab84fb066e17345bc823d16ce14ec10442158e02375410c84d309aa00442e283130422169c10a8393046a0844118801b0026043c02e8057083a09cc59a854b16660b8439c4273883a029c02b8013003a04cc37b827316d61434101820909f61d1a139c0a700ae004c00e833716aa143410184fb04e5107600d8013021e029c02c8057003a2c945a18b3f0dee143419b820309f6382a1c9c05900ae04645a742158036004c0878059047208cc08c8cab18520cdc0a38c8484231c3c381870d083a1c2a08cc01b0026043c02e80570422046463781351769084602d8057023b315409a8b84823310c47b0801b0026043c02b804d0e7a1c7c08f811d02321bd4399873901ee08541088393167602d403085f48e030c442e242199baa004402c80570036004c38387230b8a1aec1d983b1169e1cc43808f6109a2043c10c870a8e63015c35d83b100b60ecc5c2801b00261c7c398821707221cd4268810f04321cca398c05900ae2d3c02d8b850e720b845d246bb80ba016c02b86bb16fe2ed43988231046a2dbc7b18b8e8e63015c02e80591692006c00987011ec21344087870b01ee2cd235dc05d00b601641e580691a961aec66347078e0e1c8e18985c48e0f3754398805900ae1c8c02d870718d632845a08243048232547b18c868e8f15f42e6472380b6016402b801b0026047c3a384d10b8a1d1438383130e46043c07b8c6b18aa2cb4121813b189e0cdc61d4c6b8e0e085c3a54c6181ee11c2395c05d00b20ecc662813b19fd0bc618782f08e3f1c7c10b872a987308b41178b92983b3a6c7554b91854607c428d8eab0b6e18725b8cb710eba13243a34b71896612dc3a4475f80ba016422a84a48eaf1cdc3b582170e1d00460088dd48e7b1d7c39a82170e191c9e59e814516b51c5609e8b248e2304cc5a246fd8dfa054409d814718451bf637e8c390282307237ec135029631fa379cd910df91a8e0a58135195d1a7e23d85cc8c6f028c2bb8448883b3d4c380438d845a2e52077c63f0581019e1708cfa8023171402e8059083a0c4418987270e0e004403380ef09a23d84661821b87723332077c70100ba006c009870b021e03dc63583b918e9019e02e805b00ae2ec45de8b810a961c4a008c5c5083a0c4c39387010e0e0c4402b801b00261c4c00880ef09a21c2c0878067043303dc59d40ef80ba016402b870d1ec20e445a440678e02017402d80570036004c385810f01ee2cd42a58b2c80231c9c051841d0b8a112425385850e261c5428f87070e1e0c4c188801107720f142ac871100ce04ec09a8f610a2e134434f870b0cfe11c2033c701094e017402c801b002632e41bc84d90e16))) (q (ReplayFast.packedGroup 6 0x1d660f982688ea70ac4176473d81ee3bda398c4cf09011cae2ad8eda8e3f156c0f782471d561aa431046f58042005410446f38166174a355c2ab064517d61a083988ba717d42e946a386c63b0a31bc6a31dae335a0a7c14f164917be1d986ba884310846d645ed88422ef43558bbe8a5b249451180f90fa5108658f8af0883b0d8c1b0885288332a7c1b18a76882302f473043b583b2081a1d5c34907390e4e0ef8254806f00dc1de852d06c90e3e1c783930f2607c43cf439383da07bc3d6438f8ef21e2c0f9877a843706540e5412181b20ba4094411b808a024a069cb390282309a058c4af096612e454b408580320e7203bc0770eaa12c43a94077897a12b43ae403180b2034c0188077010a0edc1dc8cce810b016402b8b4d076a2d3a03bc05900ae00c406983a500ee02145718b3d0e56046a042c3a5075a086c1dc805901621cac642407780b200c406983a500ee0eb41d983b9043602140908ccd0c6e1732090c0590242105c660412180b23332042c3a507720ecc02c80a30892333203bc1c30062034c37a80ed074a028c02c8057003e004c0908b0b030e0e3c224808516960e0403b847903510e3e37a803100b2015c0908b0b030e070c06980ed074a0e3c03b8b4b0c6e0e4c20b8b9e8727015c02c8ae30b990e3e28081a88243015c018805901a6046c02b8059074a04845cf421b80b21cf457c411b883a2d2a058c0590766086a042c059168e0eb41d98cbc80631bd409a80310bda1bd40698133010a0e9405884de810b0e9402b85a7176e10d4395808507562d72058c0ed074a029c051801109c2115424384ff09fa072c2248b60809b113c235403180620e942f680d30dea013439883a50e7a04d405884790b9902c639e801f00260e0438f805b00ae0214058854b17021cac5ab40b18eb203d4379408580ae2ef43958b64809b04cc37a40318dea04cc06983b107660e942f6803107261cf405380a300ae007c00981cb009a0e041c184790b9a15f404b8b22809b1cf402b85010b9a1084591403181a617b437a84190062104408d8479074a1cf400f8013003a0e3c19b85cd0bde0e0c1ff857f1c5a02c41d883b300b6015c0268b85172a02145ba45ef81620ec41d9805b00ae013429d8b8517722e545ba840301090e3e1d9839282370e9408d85ed01a6104423c8b968237007c20983f6810b0734142822d010a0e3c2f7811b1c9110461d2873d07661c7c00f807f15ca004c1c084110b992b961d2801f00260e0421a80a701462b9428081cb07252b9600f801307021c7c21447258406150a37bc3ad1af91a8e0c3818117e517b637a81350dea04e402b80d30bda2cca301c5a305e917b606983a50bda015c574860288331bd402b80d3074a016420c8b4515ee0eb41d98cad0c061a8a20cc6f5026a2cd402b86f5026a2b941d284190c07028c39244198dee2e6a090c0a30831034e1d281210e7a1bd406986030e5604d402e805919860f2c66341218c06034c02e83a502421aec395c0a7014618dc0e58d9108911aee39583bf078a360a090c3a500ba1cf409046038dea180c0768b0f01a5180e37a814701a50cce27c842880ef01dc37d412195fe0f1458240d380ae017402c8b490dea2e6435d80d302662d7a069c05d00ae01645a480d300ae017402c8b49174206d402d8b7f066e2e3c14282e10242180c32e833297e313fc74446bb80ae017435d8b9896e314f4573c59f090d1aee245805700ba0e945b88bb309be2b9c5d8831306221aea573c48b00ba015c5b88bb309b22b9c7ab4b3580ba015c59a4b6180ba015c5ae8b61074e2d7a5dbcb1b175e0e9c5de4b35966a2e625a3c05900ae2d1c1d38b4a96370ec458d4b9f968e0eac5a7408584ca0212395c72b1ae92e5e39e85cc96a71a1c32382c696a30ed41e08ba68bdb017402b8b1f0bd91dc63b88d77079a35e23b8c3c30ee12cde1d683b9076e35fa58fc3b707720ecc6c345ed9b5a2efc02e80571b5a0ebc5de43a9976a0ea45d7438f850a073413285ed010a0e3c2f7861b043d2bae5998bb28e7b007c00985ab0b520e1239ccbb7080a2c7a395c3cb1af11c7e00f8013070a15ec1c0470d8b5215ec6c846f58e1a1bd438f87390e7a00443b783a500ae2d44270847b0e562ebc1d38aeb17792cd65cf83ab172d1ce638f870d0e721dac1c88b3496672eb41d58bbe8e731c34008876f0eaa130439c871f00b6015c5c18bbf0a961daa39cc70d00221dbc3aa84c10e3e1bd41d2801f00261ce41c283810af62c0a39cc3b9075a35fa38fc70d00221dbc02e805716661ce43aa84c10e3e2ecc6bb8771878a361238fc0110e3d1ce63b886f50e7211ec2d58b330e1a017402b8ba7166e1da41af8e3f0e9d2cde23d85ab1e291ce602e80570e722cdc5d9473996660e9405380a300ba2cdc6bb83bf1b02112427e848108aa1ce25a8c3a51c2d2cce38680110ede0e94599875509821384008876f00ba1cac6c24b338e1a1bd4008876f1666017423e83790ed2158c6c28b378e1a004459b876e96670e9400f8013070211f45998b37896a2cd63af875c96670e940518449003e004c1c0847d00ba015c5d98af195e20f241e58d8495e336041e68d828ee31c3439e46f58dea1c3402e8c6f00221dbc395c55d0ed51bd61d280a30dea0ecc395473d80d21c3a37ac01100ae1bd41da8b3a8deb) (q (ReplayFast.packedGroup 6 0xda420585bd12d1102e1b485cf0e521cca1b4c36908161d9c399440b8b9e1d8c399436986d216f42054bb78d2a1a04331c0f71df516f63868f730aea2c9c77b835b176e3734536832102be059c02c805d0ea21d6c2d1850d094a0fbc2538b9888171ddc39943698e1a102c2e78f571f0a198c2de8f9307de2c9c1fc8ef706ee0da47be8dcd1a9a1d5c53646638b9e3e143868663089e3e4c1f784e50d2a1a04026835b1def15d45938ef70a7a15142938a6d0026080a7c9c74f0e653e163b68733964e29b46e646638b9e3dcc3aa8a9514aa2c9c7ab899715261d14151851f1f2e114c7cd8a7c8ba3174433183648dcf15d42a2440b8e1a3dcc2058b0b197a1ccc2e789370dce24aa399c933124625444ae835d089e0fbc7ce46e792ae25a42278f9488173d5c38687330816173c3738a3f135e2b3c3b38a6709760d741518b27159a16dc28f8f1b089a3e6c5554a6d82ce3e62373c5cf089e1b9c5368f890546113c2e78f8507de3e4c52885b70a3e3e5a7c2c2a314a623f41ae846b0d0e191c7c28f9f85f60afa7c2c1ed113529b622789c3130e3e1c7ca46e78b9e29e450d899109760a8c53b85b70a3e175c33e8ddc88171ccc3868f571ee6102c5378a471f022b1456d835d0dce3e2402646e794de0fbc7c2440b881628dc4d588e709820a8c2d982fd158615742e086df0c7e0afc0f6888488173dcc2278a6d1f3e0a8c2d982fd098a113c37383ef08160d747cb851f1485102e0268b990d061a1c0af86730c8e2bfc20582c1057e01fc07681e9034e172c29f46e7948a0d740268ad70d0a157437385c09f3f113c7bf89b513020fbc1ae8f9d88d63e162f0867c94db29b450a898b09820a8c2d982fd14d6157428f87348e671c347ab8f730e662c9c7c285cf133a2a3c5508a5705462a7c2db851f1f2e114c5428f9b9b9a142c7ccc1951b8d3e5e1f78e4a9f0b3d5c7b98a97132e288415185b305fa2a4c2ae8f850dbe13342e04f858c7e3e1415f4f9386ba10e47c94f9586ba10e41f78f9388d6102433986829f23113c2734f8f8346069c05f80969eaf24fc0b38f569f1b113c6c74f8b802e00941c04f579d5a16a47ab82b11b7e143425085a4933326642ae855f10a92666512856910e91d162d985af13311cce3a2873305fa1d6a7c4c4bf0986291a7c3c9b70976261a7c2c87103da23627c1c55f124d3e06562844f152d2c2e585892b12be12ec4a24b0b9f022c2c263891c9f03248c260893c9eff265c2608980976f2edc12a4f7d80b60e4c15bc2b706412c3e7be8b0f099602c45424f7d9f023dfc7be4f8194fa2a5c25a8a209eff12b42608a2c9efb291c2558ab29ef704ac1794f798b9e1cba7bbc4b1123d3dd67af850c9ee713fc5934f71899212cc48f4f6f899612e44a44f6d856e0c8a7b5c4b311c93da62598aaa963712e42668a2c856f0adc15c802683232c6c0c88dcc9ec70ff42154f6182da37327afc1bf1b993d662d885b313413d5e1588e8305e93d561908dbf0b493d2e1bc834b07ed3d062d482b70a4e169279dc1c906793c661588f409e2b07b415f4ef795fe14f277ac1dd04053bae31f868a9db71a543468dbc9daf1a3434a462d8c5a1b7a758c5cf12b93a6e2bc85cc97732ee41fb4ce783e6339a74ac02300320422747c06902b93a0e1c983209cf316ac7aa4e6b83e6206a730c2b115e139563208661058a395429a4e5f89ee115c2408e97069601241c14d399a723b0a72ac35b01da121a724c4f708ae012c023848686b315d41ac4e2d9522236439588709c17169c15885a496bf2d7c12a4df588a623526f9cf351e321aba6f1c44d1555022e280808a9bbb03dc2364b5f8a4e2d7a6ecc2f9057d36ee1b18e949b5b02040c74d81804209526bcceeb08e1330666086ae9aef0ac4756831107260bb26bac4a71ba935be1518d5d8b6e175a6a8c55b042e344a1bdc5450a7e0dec741474580621d126a2c2a3057d34e678882c69a3713646ea4d039dd61cf267fc5bf0a611826343860902b933f608f86870c12056267bc1ed111933ce17b85c499e3010c04d435786ae3d2a673c1f11039335e25e8aac86b3009400c83588e4b0204134435986b20d2c3924cd580860252666cccd04f9331635786b10c8e1a1466282c4999b030c2c44cc58b2a11ba660c68508e132f64a28caf8b9e24f2656c1f11d5532ae1b18db4994f113c2268aa4993b12b45584c75976e096a635c5690aba2252634c6c30cc23cd232bc6570639314628f8b609877008c00c810e97f700641044bf38d0a1aba5dcc359069614f25dbc1e703b214fa5d0c1bd01c205da5cfc6df173718fc33f82c10b2a11b22f6c4610b49108621085ec9733113c6f98dd908d52e5e0f8889a972b190434a4b8f803a096a5c0ce791bba380a5bfc3910a992d8634c86c30ae52d7e0ec854296bb07fc2a14b4b88860dc41f24b47836e02a232cc65906392cde25d84bd14a52cd66fe828096672d4c2384b1f83be096a58dc31506752c3e25d84bd095228d2585c4bb097a24aa582c0c500e91b4e3698cf695ff168419145ef886a17ba10dc1b7043508de11b8d1a95f30bdc7af4af787722c6a3b8cb370ee12bc62d58f3a95d311346ae46ed8aee1bb2126c28b04992b960708e5e833b02fc0ce4ae385560c82074c1bf01d1067e020819e8f5b0fe41fb84570696121a3cfc51f0ae5) (ReplayFast.packedGroup 6 0x24f40268950a0bb096c13f4b7b84022dea77fc51f1dfd416e41683ef1051416612582669ed73dac47a4b5b808e080a388c6fd16b61c445985057849640c482acf430add414e32386e90b8141460df81a09aab0db422c8486982b30046aa8c1504c63472600cc0104be09946084c019802098468b4e9d87ee149474e435986b20ff2827c35907ed413601f8072a09702942245049837a04aa260c999097a1304823ca430abe216a7d3c5750a7d076e2d081db1f4d052e49f86ab0629034e069814b026e2d32822c24b170139c60108e70a0072aac8018abea0870d2c0135033a066273426089e2a06712f4819503d87f614941a58542984f40f46208b390276309a820c871042e2a4a81fc29b050140f681c8b4d028e320a81cc133026a2d8a817c3810a4a14fa7bfd02f114d342e7bf84c71a153e5e2d490390b5217b47cb503b9a0a2efc09d8cce82cb05940d181b901d540e615485a4a06f092c134416b89f611940b58ff387ee13d26f1cff31bc62a3a685c97b130212f44c34b7b9b2640a407d82d296db0d24814423796f62db411b8d0a9637132c58d503583da0912819c4c7138d40c60f68e02a05f2464125896897d72fac29f502d8a7e1684292852705aa40ae07d8026a0530ab415780269f370db47cd500d856640a25c6d00d1f112dee5bd8b8ca0530ad4013502788921622812c4c509962882811cd611ae60c6c6744f9b820a40827c4cf891f362a5a810cf2f05aa0ab40134b7b847608b45bd501f82ca068280ec461056a169280dc4ff1b1a009c07e84829f4320c42ae88269f0f3e1c4ce4d37897e3e825c6cd37046e2e3206fc44d13d5037606e80df0b49406615a82eca02f0a941518972a02b1c3c2af876aa02710e41ae84bb1af540462d48f6694f7131453d500f8026007c02b805d070e0f9a53dc4b914f5403626284cd1181402e26284b911a9391672284a4a01305b427a500783e607c441150058a3a15b2801c3ef14bd1d36018874ca0031b7c2e04fff889a21ea7fec58306793cde07b8f369fb33f640264fc79f8e09aa0b3c167064537d62278df49fe7113c2298a849ec313fc241419789722ab20c8c191032e3d843b48ff29feb3d146c74fe98b2a3c527b0c5cf03223fa40cb8bb78ee63fca0c8cf6103221db47f941919ffa2edc27f8f611fea0a842d18fe91ffe37340b381910612121c1ad8fdd03e61c6c7f34fdd9fba0afa7ffcf611fea0aac3948ff29ffb3fa47b0876f1fe53d862e78f611fd21ddc7f94ffb8b9e25a20c8c2b1055606427fbcdc5067d3d862e7851d1fd22edc7b08dcd02be059c7fb8ffb09d315b47a284e89ff70fbc73c87511fcd3fde3b38fe69feb0c8c19081671ff609527f8c315067138ae2bb836f1c553e7e18188409f23012c1c18f8d804a081a7c0c59509cd3dd62678e889ba70d8c66086a2976f065c7ba8bb71fea2b4c5488f8112b237340af816d1582374c7fb89b09ba7113c2d982a315a2147c6e94f81832e2b4c2d682ab1b9a057c0b68ae315823e64262844f03b20b54076846d0cfa375c7c68e4314d12ede7ba8fe9032e2b5454d8f8112c637340af816d15922edc7c84f81832e3fa456a82ab1b9a057c0b68ae315923e640ec82d501da3bec7fc867c9eeb3dd42828ff51f023e7c6e6815f02ce3ff47fb8fff11e6229447388b10a3a113c2d98ff09fff3ffc3b68fe69fff14747f387290ec61cdc3b581f3089e16cc15185570c3a3aaa7f8c2a31ba53e7e7fa87551fe53e067ba85051fea3fa456d88f5158a3e046e68ff102be257c7fb84e703e626dc34a82a30c823e7a7fac5cf1fea3dd47ff844f1fd23ff46e6815f02ce139c34a86810cc61cbc7f34fff9fd214143b38ff29ffb37340b38f991ff700747f34ff99bae3e427fac5cf1fe93fde6e681671a1e3f9a634cc691f913fd67f4875b1fe737340b38fe69fe30aac2d68dcd02be2b8c7aa824908963f247a284e69fdf155c2b2888e9fa31aa433f8f071fa211b27f6cee908dd3df67be863c9fd716e415186ce9fd337340b380111fcf37147f2cf3b01513f8e226851d1e353f8615182fb08153dd66e6816d1ee93f7e5f986a29fbb3c447614fdb86c60d8450a4fd997e63b0a6c5c4531b1517862f086a69dd70b0477584929faf3c5c2374e5588963952735c1f11cd53f5615185b90d31362e6e88d8a9fa714047e54fd181da07a416a4fcf83d20b42654c13519513f361ad85349f9715dc71b4fc98a3a15ba7e3c6330d613f160f98f229f870bfc47f4fc1818a06a27dfc63f0c093ef610b854e9daf047c2dc84531b863b5c2494fbb9e8a15b27dcc05d01513ede01284669f6b11bc5f98f349f670a8c17d8eee9f631564755467183e635121e7c6af0ce20f3a7d5c1ef1f5523e628d88f89db7114c76d8dc29f5f162471483e49f5b39441d14fab86c601345f985369f530d8c6f94eed86b60862536c2a3089e3bb21b4c2a301ee0d746bc4197832e0da45938dcd002229b27d3c53d0096080a7d2c5b51f47113478d4197855637347cc8ae303b20b540cb8b269f4313242598a1c9f3b130c2578a2c9f3713245144f9984aa2b8a7cbc45f1b253e56072812c9f273b5c6c54f8588be16927becdd709cd3d5e080820105a9376615181ed1bb13bde7c78d03808a069a399c4531b79102e07b8d0286d33d841b4840b0b7b25442e789568817)))) (q (q (ReplayFast.packedGroup 6 0xe3459d823318a9039e0738174871b197c11a8b2c82930e340a48c2f0e4105261c6823d048208c45bc41378dfa1c440a48b29026e2cf2684c3b3074e2eba668c0c700e9313e22684ad08d918de22780f508d9060e31b818298930c341774c4187de3eec272465f8472090c62745eb84c60984624456b805615ac620865f0bd51036040840c8d770ee435d4c2b9e1630aa5facbf519a206146194c2f8472090c1208d0897ef10cc78f4b87a0622dae717905896d306145fb4437886e30ba58acb1516d22c4412f8b1696d309841318b6a8e431c845b34b15962a2da41328b8686f715ec1bd508d8a4a15ec2e186ed0746423285fc02500460aea7e6c44b0b223f3484350bd8af614f27eac45307de3f54361856c95cf13f41bc8ae71d092d762be837d16b942ee13f80c1012942e629381f71d091d1e2d48746a16f03142fc50b58b9e2422859c4f31b4933de417895903de2292673cce719ee23ba700ce0110f942c62c982be9fcb387c7f250af8c3a14ba856ca2101f21f42855c08d050142a607c87d8a14f132c54950a5888e1622851c0f712cd13a61f784e8a1430a9484fc24b06393ef62db8fbc863f0c7c0748f548a9f0a8c2db821705f23c542a786b30c7941c6838833a811302241404e538b56394a84ec1f105f20a8c791509b893638ca2fec0170bf94266020809aa12f03140e54d63877e358a84ac4fd06f212022f6c5ed004d424e0df83229a7b085c15382e2871b34f41c68b749a7b34f4119822f1a3d34f6689823b1a7942462d5908f89ee1732846c371169638a42a24b258b9609f205ec4ff164900e601c80bc8bc3113c28e83630a5e0fbc2f0508b8092120277ec4531df942262bd8544a10f13fc243473188aa1cc25f7c18703022fba840cabd095e2a7a620c0ad00d530f61af852e985f30bc5ea4c2d985a2f22618c01900e1060e5ed8c3103063102617cc3d030630ba616cc2d030630d283fc897106a07cc411504983da07bc4b14b9d807a3bd20aac233181504f68248155027e04f45ce4155a0922d140aa8b4ca093054c0a8813b196137ae6f58224a0873b3c1294c29827630a280ac3131b353e1e0348b3a965f005480a4715838204ba0a4c1490e2915562aa8f87165d1c560e186fd0e2a1c4280ac02307054026012802305761b6272dc0c91cb53de63dd8789042e1ff277fc0e1209119b6097812d014a0054038439786a20e8a106c2a9061a011c169400b8cda0e5c005800f04193996028805305c915462ab85509c2715e413d4de181b204b2077c0f701dd35a607c8f0c887f10bc21f4d4d91a6173c4684cb389f638da304c60908e1325e0828e969843237425f88f4971f132c26288d8964b3634240432f861a378218cc30d1c8d074618c81d1065e384a37dc51d0d5a1afc37d853095f3012c82146f3850a1bca2f3c1b702e90e5602785e6806f100401b434788660d1c1ca4555828e04ec610448f8aaa123c1724553842e154a385caf900261c2c00885cf0ec11dbe1708d688e170044385476d8ec638223b5cf0d0ec73ba4754475d816601aa385c70b0e52047c16c805b00b2015c18a8717168a325c11c8cb28e170044053850d00261d8c3ae801100263de40098d0f0ed6004c02d805905ea16741508f650b9e1d343ad84f718be17341ad83730eee15e43b9870b1fb91d8e00880131ef2004400987630eba343c3b5c5cf0e851d8e053850d0022136c27b84df054a1ca438b87770ec60d6c1b987730ed307c47ee47638b56017402b85cd0b020f923aec5cf0e75123e24785d68eaf37240c4475582da0c8a3a7c1611b851d2610b87168e7f1dcc39bc37304311ca62e780128e1f04d42eac13316c90fd615285d685e3044c2a840318baa01aa009c70f07ea1dbc38083f50ede0bc401887491bd20fd43b782f100621d242e1875d0e6e047c02d805900ae006c00987550b8a0c4c394810f01ee30a460f823916490bc683f83f50ede0bc484043f5a0120fd238dc6a90d823aac37dcfc903d2092413d43f580621d243b585af202a017402b83f50d6a1b7c2e084a707d21bec38d876b0b5e4054009801d0eda095428f854f0eae3d6c687830d0e7e1ca4101824b03da346237dc76b0b5e405402d8059002615e414d876d0a3e153c3ab8d0f067a2e3c17a827b04fa16740ce827687eb00c43a4876b0146004c00e86c107ea15e414d86ed0e9e1db428f856f0ada09241f7827b04fa1d8c732827709f602521fac6c10d5200c43a490150ed6028c02e805b00ae007c009871b0e561da42d4857516961d3c04b8eff0eae302c04086fb0b9a13ec3b183f51a9a0fbc3b64eff9a1e1db477f873ea10b047c65050838b420bd2840c3050e5141fe17f8736a0130bdc1808f5b0e6d01de24580770eb612a43b74ea789f64022715c4fd1c553a162bd8e84871315f41c44c5f89ee3a9a213c13518bd109621385cb084941f601e8ddea0f701246d9810a85330cf414c8dcca0f303e4704507780920e0283ac2af05a541ce6f38dc91c111a4622780f508da1a446f350719d920ce2837c0d318ba2e7409a8cb0a0db011402481a095d71dc4575506b824a0e7c25245eda01a17b205ec0bd012d41a6292836d0a7940be81785449f0f051c0998b429a17342c7c34f9b86fa3e6a833c1b702f94196024810ea0c7149c7d350619a5e2efc1178d52a0bf) (q (ReplayFast.packedGroup 6 0x89205bcbdd016e05cc5e641cd97ba02dc5e68ecb179205ce1428235039a19ec31d8172839b2f7405b8bcd036203245ec80b3039a0e7c1d18cf909462f020e6c34906a22f4c5eb83bd087d06c602b81ad806e02a20b9c0b3052d02ee14284310762152c05d86791c0e186c71d415180360c6a09fc441178a006c2888c7e80e700f403940b5806e386c00d803701962f147178151179e0bac11f406f894e006c01b8157179e3af4175812880a700b4055815300d62f1411d80cb1799006e01180b517aa06c45e1801b08662f5c028c4f307f9006e0298bc1003600dc05483a700de01445e2406f816a2f541a08bc900de006c7648bcd027e110458484990de504fe1a08bc9003601445e284411d922c241198bcc80a305cc1ea8341179202d45ea8053178201441448015035a04ec3358b09027e381c0e6417383622f0c011802100f601f45e5817317ad07365ed81cd00e505ce12d817307f906c6146805317820d045e48f33179a2f440598021066a0f440d88bcb062e096a1edcebb06850cd605a8bd500a62f0400d803707b506c60298bc100f206c4144805106690f460298bc100f206c4144805107a10f6e21883a7015102d601183a300a62f0424d8bdb016a0f6c58440b5888202d2198c33117a50f7e11981e1000608721edc05307af126c75e428d80a62f0400d803705190f4e58483319cc62f72029c05317a1028601b823504722f346758b0880a703845e182890366038c029865b00420f4c1988bca80a70f540708bc303660d045e4805300f20a2405083d7086210bc5ea8bd709460e5a1ebc28906822f241ea801b006e02a431c8bd91c4a03245e68b0904660a5a1eac01b006e02ac05443d38646096a1e8c5fb0cba38d21d3cbd91d7603241a1cec717890a26144834180420892144c01b004200dc5e4828505122f345e58e1f04a90c6e01b812a851b33ac76080a883c308cc3ae40b999d60f9205bcceb006f0e9c5848037074a3ed204fc3cb17b900de01b83a7161100de04f8bd9006e10bc5eb80b717aa02e45ed83d7213502e60e08bc1037602d609f8bc4806f027c5ec8037016a02e418d4037816e2f5404f8bd9051a2c242208bc507a20f4c1eb8bdd17a62f6c2888341016e2f5404f8bd903c22f2402981ab006e0e5c1ea85f30cee10f41ff85071b5d00de04f8bd903c22f2402981ab17ae2de41a1843d0cf219dc33285f3006e0a241428bc717962f340ec826d04a90f4605b8bd5014a30c41cf428d816e2f540f08bc903560f541e8839f1d4a0d245eb8bd300fa00bc146839487ab07847c48bc887a33c7c05b8bd503c22f240d583d117ba2f4c11c802f072a0d0603e8bd70a160e5a146c23917b902de7dd809f17b210c40f08bc900a606ac05b8bdb03762f1405c81bf17a22f0c14680790cd6381c09d8b091f6a07361d283dd17ba1bbc5e940b7813e2f6421881e11792123409f8bc5088206dc5848bc317a202d4362409f83c22f241d38b0917ba027c5e68c65013e2f341d38b09016e2f740f08bc9014a38a45e88bc71b3e0a340e680191b2e087a05bc61f0c1640945ee83a7161207845e483a507be0f541ed8bdb17aa2f4c2a585f5091a3eea04fcbdd074e2c242208bc503c22f240d58235050a02dc81283a507be0f541ed8bdb17aa2f4c2a583410016027c30f860b03820e642468bc09b2f152c6cb8bd4a04b0e9c7da8b089f7707045e04fb5814a01d27c4c28d17a10886767825a813f027c0f08bc90a9608840e08bc11e670b845e843a7838206ec11f8bc48653172c2c440b3816e02cc18dcbc508822c220f0c1c1044a029400b8d9f17822c240f08b09047f04ec5e041e183ae077c5e581e1047e2f140db814117860ca45e88bcf06360cdc5e58bc7179a09e412f8810847f0e9c5e080a51e662c246cf8017007a089c5e382eb047e2f3a799c3a7178206e45e28151179e3ccc1758222874f0e9c584813b03762f121d3c0a5074d3cce5e3824117b93c7e5ed8ebd02a606e45e24f0b845601ec5e5423f847e2f720d7c1af17a13b1e09d8b089d832c2475bc0cb1d0304ec5e24e2f827604a45e04cf9818a2f141eb813f17b533ae02b80c70151322e218842f17aa0e5c5eb4c838db23ada63fce1517b531c60e0812a8933152c5ee41e395da00940f181e10932077c0f480c50192031c5e6827903be2f2c12f8bdb17b22f142888bdd047a207224cc3d709320e72220c0c500ae3b1a1d7c0b500d50a1e1438bd0874f367c00b8224817702ec220406f87660ebc1d38b0917b601bc5e94c65846238a45e34c5b8aee3cca610cf89099a40925f2c04702152d8e26284cb1521126624c85a48e4f1c9c5b18cf90282320a393c7270286055c63f45518a3615425c7cb8f04c6097c5f24b8f97be0984645489f971e30823c9c89f0f3203dc3c9489f81e603d444f4c2f88a63102603cec118c92de65bc8c71080a2f625bcc40708022f5a5abcadb097e2a8220cc41915b904460cc811096ab0d8c59ec44d1f692cb62e7888c9653012c1c341118082044221fc401087d2c5e55e856511011ebe0dc81b701d51c663f380f70f5d05560aa8719162e08d458947198472090c6034155982e055459146d38da61c645b2472183b60812388c0c30836112237ec6fd19d608e45aa4067990a019c67a46fd848208c45ab465f889e3a04272438d98b6) (ReplayFast.packedGroup 6 0x47c704863d0c8a19242ee82e51baa129c409815b047208bc6484403916a100c6ea442f842e107608f82e488071c0445487230322129c44e8797021a134446388c3038a0f7e08f8158821f012423e8db3021d0f6e15282c487af0fbc7fa856c869f173c463412188aa3a24240804907060d3c1a484a50382048457843d585523e5a1e9c621048d0f4615386d0876f07cc354863f216214c21d7c4a919550e9e10282090af219ba1ccc49d1dfd0e562c185cc86a3127438a43478b420ad41598f2904310d0e74a85291b82005c08443418a3616d42cb43358a1602a2198c37121110c6e2ab8c1c85db01745b642e9837e05d2173cbab08062ea2142cbe719750986130828510d10a5e0248c3b07090a5603f8b8f19120994651428d802e00840854289804200947c5837b07090a1e492891b06c62472142ced104c20d7442e4283859e1792130c41d1da1097e38c80f501e6250211fc0bf0131087e07c8b32843b10b427c83fd0849083e0d2804103450836711834680fb01f45fb41e38af242420f0ce7f03fa014a0efc0db02ed073605f8095808202520acc0f305f605647df8f0c836b085c60241b19ca20e72037c5cb00de3a6416a413d83e204f416341af8af2316a0d6c021002a081a0b9cfc70a61055e73f854082a713f47e540bb8b9e02ec2e0415186c61da2070c93f1d5a038476a82f4829f15e414d8588828b3c0c2a0414386c614ba09fc20d063104f6788853281a707c479140d18afe0a02065c2a906320c3476582ec817716bc56140b781ea03dc3d540b381661f84079893a816703d407b87a8816302c405984c5099629f205ac4c5214d001e0038c171806097c60940b381622acc05884bf1509002e837800b0166308c0a68b448167050c09c8b308143168c177409f85360ce204ec13d0e4d01ee15281f32142092c3ac8185058901e622a909480df0db41be847f204101ae15780fb1d21018e1b984850b3e0862029c57d0a8500de26f8482805f1bac0d0402d820e3924001401b83f6041c16a400f8186024a006c5a105d9002e069814502ae053a004c0c10086025c6c88618800f001c6ab82631a3d001e13282611a31001627c842c8003003c5e0800b16123a04000800501960a1c5e64001800202740038bd5001e002c58483d71915001e0078bc1000a002c21883da80070aac16a4001801e2f04002800b161202d4000800b1612000c11d8233005e2f1c0eb8bc880070014055800b1612013c0078bc117a206d4001866b0c3618042f985e30002001c5e9800917920b841ef8053013a018c00680bb1e922f542458e18801300040058b09001200b41118bc6801300040078bc117a206d40058b09009e001405580030be6178c00d80371c5e2f1475d822300d62f1a001c00117a2003c5e080050146006c03d807d00122f2c5eb8003178e076457c8bd3005e001c2f18dff00a6088c5e4405385c20872017c00b161208cc1138bc8800f00140058b09003600dc0508ebb016d000e000800f17822f440058b090476000c5e482e10e09000e7858001801e2f045e8800500162c240018bc900a602cc5e9806f003601ec5e581df00fa2f5c00280a315f22f1c03c8bc3000e000416c800f1782002c21a802f179a034403585e30bfe3d2424590b280d7002c584823b000a02ac04f806a8167003c5e0800500162c2405980b59d6e2f32059c0050156002c58480b30bd218ec5ee8243052d02ce00583d280a7003c5e081b5000a02ac0058b09009e17cc2f1809d005e014c1988bcc813b003c5e083a7000901be75d8e8080a7003c5e081b500162c2400280ab0146006c576802f179a05045e782e700a62f1c016823b013e0e52029c1d7190500be002800b1612003c75b8bc080070b640078bc117a206d400280ab00162c2475e813b178a3aec0658bcd0466014c0178bd31cde2f541d98003000200246fb81e0805f00bc05083bf072a178c0048dff0439014e0058b09000a003c5e0813b178a083c5e880ab003600dc24586c505ea2f0c15881c902e9003e002800f01962f140a8800b1612054c04e400f82a2003c2518bd4801f2f340378bc9050a002c584823302a2122c02985e30cd237fc0598499043e003c1cc40b382a2002c58483b7013b12745ed405380162c245e6806f179208cc0a880050156028c00d8aed094212745ed83b700a601ac5e3802f013a07746418bd280df002c584801b00de31fa050c02f077e0eba002c00517aa01740d6409d80162c2400d803702ae04a41748bce800b028404e80048143002c58480b5016604fc5e48285046612640508bdc800b001402c81ac800b2f040028bd9016a04fc5e4828500162c24147803717ba152c1dc85d917ae0d0c733801f0e961bb41fb4005816a04fc5e4828500162c2411980b3076610c424c85d28007013c3358395000a186c001811f043904fe02d81ac816b2f3405a8bdc81770ecc1d740b79c5e2f1205ac00b161202dc05a8bc8816f02dc01b854b1f722f5205bc00b161206b402d8bc904721c4a050c3b90ba5002e05b8bd517ba11045e281731792152c0d880ab018e03240508bcd17b202ec1428431076204fc248800a82e711045e28ed5044a3b2c0d78bcb002e2f1c6cf807b016e2f5402a8bdd0156031c0648bcd17b20a0c12f823d08620a5205bc1b1039a2f1c05b8bc903c6))) (q (q (ReplayFast.packedGroup 6 0x1d24649405d80261d8415082a90da21cec3458dbc80af0fa43ad874d01461dcc03b835b0432017402b8b4b0ea21ddc26d85190a0a1d9c2278c408147004c03b875b07d2129c3ba83630ea215dc38b84350ec22c0c282876701461cbc07b8fb30cee050a051c013014e028c02d8b01065e1bfc0e5873b01ea071410b8c34886b0fa424584da8813156c5c841438e86343c39d407787d21dd43a684a700ba015c36386830d5a01dc3a88b4b0e2e1dcc2ad821480ef129c36386830d5a1d6c0a187730aea01da0a1c51b0286156c38b4077894e1b1c34186bf0ce6016c02c85a90cea10d41ec8409043201dc2d082f50e7519d600e814f0e3a1ddc12a851f0ce91b1e3ad8bcf009a1d8428287668ceb15b42b783ef04961d9c3a185cd09de0c921f4c7750e9a017402b870b0eb61d7c5a583e707d21d441ad84350cea19143638be30d0619cc20480770e763d6c687830d0e862f1439740778eb616dc3bb851f07de15bc3b382490a0a1d8403b844d1e360a8415383210e852f8e02e805700260f9c1ad875b00b22f3c3b084a5097e171a33ac75b0cea1a142048bcf0ec214143b383ef0eed2f3e03b8db48ebf1c2c3a6805d00ae0fa4221900e8e172f3c2c0874d0ebe1c2c5eec0a709ee1432385ced90e152f3e5e7874c895f12bc6da4bdb820a421a5b2c4f71d251bf66548c58830f1bf46778b65045e33d20aac6d3030e05523afc4cf0ebd177e2ef82e497b3168c2434bd7812e06825eac57d1ca52f4e04880d097a334ec11c8d66979f017402b83e8979b133c3854bcb820a421c5e4c5a305a52f1e2bc8ed88a470d8c28345218a42148a11dc23b17052f1607b8e08978701246814bc18d4e1ac432786330c8e01ea37bc6f717822b742b38a50978315842ad8a4c8def218c44b855911310ec61d88bbd0dee360a5d4c5af0b6621125c7c5cf110917be0258e5c876317bc1d88bb496e30a9c152890896db15ec1bc84fd16e12d161148b31842e2e12586c2170ac22e12584c4ff09112be607a8c4e95db0584479821707de337236bc6d705c925a637884a492cb2b4c12589fc92c3339c67b418198562fd40c3818117d925763199058928706840c8817c8bdb363424344659f0a17b2231c5a508ca118c013428597ce0a144a18be8929b136c1f04943880e332249ac5030b9924a625684bd10f9245e20f8e6c922337942e0490b98e20bd2460c8c10f22155c3c648c18ab6159440448b5918622a444e83df0f2d21a640e85cf104517ae2f58000906706847a781bc8fc3122c58d84b3148d1ec60f9831a8cf715f433d83891e511ea61b18cc1028510a658d8a3509922aca08dc4290236108a3b4c0f9089a0d8c7eb475d9d2a1eb21ebc45302c20f5a3a5d0950b3e3a12396c55b1e4511062ad84408e0b071418287048e4f058483c8ff90c791c667748dda8e27071425f869080f3134403c470f837e05e2382c0f31c123efc379c4c91d1d1bbe28f8fbc8cf719ec29e46eb824a03aa362c39f161919ee73f81ff0a89183e07980f5122118360c4860f0c1a19046eb8f81058119e68398a8e8cef373c6ed417598861c3c64240e781ce372c0ba466f854a034a2ccc59d0b460882174c2e909e9038615a80e087630ec468445518b5e15420d8c599036119ae2bf81188cd30a6c7094635899e3a320e6c579207d06660cc81cc837b06f431a466580ae41f2213c57920b9017e02f84268cb7132c7b4463b827240e231cc4bf1f3918862b18c6a86a70d241a984868c3f02fc736461b808e377a303c109021a012462f420b808e009c08485e504160db405e4415808a0d2c20a8382836316840d845078a36155c25685068b8f112c2cf8eed08d5048626881210b8d17462bc8e528aa715842a944f18b4613c419145238a36148c2e845fb8b6e34f22f9c2251d96149c29f43cf879e25844b285fb0f6225742f9894d0c0e182475889690e023664419890b04521c540e28217023e31ea304c29f0bc5181e4b285f3129a257449483a107223fec4b28701106608a4251890a8be71cb41e789610aea17ec3d8895d066a029414f8eb112d21c042c488330452071473380c90da5178e2ba90a4879f25741e785e30be625321e7c95d1ff620cc4b2855b0a3617ec3d8895d0e5a0714303894d0b8624a403483cf126a39e44a1836101ea1824305c2f720e1181e396907112ca122c188890b042e047c30387150452327a303c3111216047c4b282170ab60d44300c22919410f3e21c83ce8bf717ec4a6872d066a17fe14f8f3a8be717cc49485c3099625a22fdc48b0e5a17ec73d833d0676064414f891704ae20cc2ff83111216047c38a8965045202a410b81bf0c0d17fe7fd895c8bf7071c3968fe6874f15e414d83a7207d17d627f8730879f30f41af83ce8be713244ae45078a0e36d22f4c3eb1c320fa22f1c4b312b9154e2dc83910aa5176615086d08ba715fc72945338afe1732297c51b1f7914462c2833c8a0f3b7434144a38ac2085c6a5449986c6113407a8f268923115c7248e38891b03e423844418a623c441ed443f86e2086221ecec90b1110ce69b8f9d144212dc53e429788fa0a5a14ac295171e2f8a218d0bf1ca1100e391889d08061c0445480ed0862230c46382fb1c1219143428dd509a2230477d8505118910c638088a90b72122c2018723113a0a8c0768de105f6) (ReplayFast.packedGroup 6 0xc4403d8a23123a21544bd8a25050e289a03dc07b087a274c38583110e46169c50f82051b9a06fc18f860b01d20cf428281c30d9e18e426c8c151169287e73d86c7029d10f603d89d3143e142c19a860b0a0a0cf4066843d029e17240748dcc943f01ec50f8b7b03762c0c19d4b7b80f6287c4e98b03168f0ce458cce1d06752c0e18a8afd85623ab40708ed51215287e4e982ab21262b8c155860b067a072c066814f1cee095450ec28d05a9284e0bb81df035a000a4e9c9c7053606424e3c33d1e760ae60e380a881d303a40bb82b91ea9030606080988bdb15e437f8588802300442f649c580222d1a231c01108c5119600884648c37004430d467b802219ea21ec0110879082e008820a82af00440ab434780220d1a0f0c01103c10a26008828880df0044037495d8022371a19ac0110669249e0088c828fc300447f24777802239fa05ec01101790ade00882b68eeb00447334773802240b23b6c01116f50f5600883d48ed3004480d4767802240a23b0c0111f351d7e00890208eb70044806475180223f9a3a1c0111fed1cfe0088f6c86f700441bd472980223ca238cc0111d911bfe0088e1e8d9f004473946c7802239a2305c0111b8917c60088d928153004405440278022009a283c0111b1910d635a8fbc850f156c84e41518ab63ea203dc07b02a2141468d407b8e5205442828151050e141c27c85771db210d436385f1146a291c52987d9125603e43b68ea905ee1a0c33e86870c62193c323807b013e23322f8c5cf145a2914491844d0b62147415290ad0d9e1a14627450782a214140a8828709f215dc2e687191db210d458784d70d8e17c42e78a531256141c46645f1948a231c4918507849607cc57e8ec515f50a1e39481510a0a1bfc21a8b0f0d8e182c0658287054a17c42e78fdb145a141c52146ff802205442848fe68c171bfc51a8a530c16261c226851d0d0a0a9c2dc86ce8dff173c7ed8a2d148a26047ac844d0a3a0a9c78d460b943628d41d78a468be3286c51a8a510fb216d428d8768888336ec800443582a210d4220852d89f23f2a220c435109605444e389cf138a1c8c48781f10882156c4e84441939a0d8c29b86af0d0a0ebc28289c8858b15fc71b41518022054416285a71fa61c043058441143e288c42a87cb12f628940b0855b042e14b422584531e9a287419a80a505fe05e466d83130be2289a220c60b02a20b14380872308821bfa305c60b138d11067e9873f0f9e248442c8a3b03e203e428d84408e7f3f4c3a18751089e1cfc296892705f21c9a3a8c8271f66216a3a1cfd313021c4c3da473f8f4a10243ea46ff9fa628e4492885d0fa60c14393460b858a273c4e5884b089e2744391890f08121c044b5452d8a3616dc79e43db9e221caa162c72902a20b140088b0f0aee0cd4222829f0b110b1637f860b0e8610d439f83db0e8610d4305873f0a5a1cbc2e788c7058a248a39fc751019619d43978161089e0fa415385cf118e291428e824b0e7e194c18e43e98b9e26021edca4d119a24ac1f481f307b514b6492852d0cee0c1c42e460b82a215dc28085cd0e8610d4580860b149a233449581f309c2081457d460b8aee2c0433a85cf0022231c49181f3054a290c305831a858b07cc07c8ddb0d061a1c3568647058a0b1c2c98cfe8e871ca40a8875b0e3210d43a186fe8eb700445878335088a053a3a1c7430ea31f643898a468e871b1c3a1872f0b9e248c07c86770e930bdc3854743889e032c39785cf1302291415385b30a3a3c5c31b472f8b9e1f4238cc29b17a637f479543db8e320f6a385c01120e113963a88f0684ff15fc048827e82a31cbc0a88a13141e1394380897889cb17141898a151f66246a0a8c72f07f2054450f89c71446289c38083ef10aa169c4bd84e508960bfc7a68a250ab6085c69f83130be3427448e44e587de1d3451241518e5e139438087430be228f44bf82a710b2171417b831302a224822f8c3630e1617c438089848be3113c3a48a4e89cb28e4525844f07de139434a86810b8a375418985f08e9b147c3a6475192ba1ac23a6c2a70b6e392a3a4c51b054e16dc6ba8f1a8e87272c38589d28e5f1cbc50d85cf14291cfe15385b30d311cbe39786fe8e77173c51b472f8d8e1ca4227872f14a61474620472f8aca17842e78a448e5328a42e78a208acb15942ab885e8e3b157c42e471787de3a8a385c3ef06c63754253804d0d061afc802470380423eda37fca370b9e28fa363ca4d0ceb173c52045f1924a129c6ee443593aa10a62e789cc850f24ac48e8927050e2494283891e87d342a4514432b8fc210a2126c0c50291073e83381a8810700cc13181cf010617c412642e78022040481542e385ce2c62109c1fd0501050e152831a82172f6416a40a7820a39f42d190868147041473e85a3090501de7fe85cc80bb326409d8b7c80b715dc76c4059854e084c19582e280af042c16a401d969a0b845d1401381ea307a008c01119e6004c2e7801105ee3d6c39d82ff0e2d004600887290039007e08f82a31dd5007600f801d0e9a1dd41f48057179a133c3b0805b17ba016476c8bc70896165422987030e3a09543bb876715c613d43a1815f1dbd016e28c851b0e7d01663a683e900ae1dd426787610b6a2f3402d8059003a2f745e3871d04aa1ddc571874304960174624873b023e)) (q (ReplayFast.packedGroup 6 0x18ae0e481a28c2316ac22b85a48c1b173c4264597888e02a22abc86d096221c2244cdfb07c90a1e083828682e709ec0b9827c88e7422c24144058c36121a0c9c457032510065128e08850f03fc013424d9dfe0bd20c9c5ab1c9236a20c1c0d90305062e3ad8464824315dc08c4091812214040d240678aee2c02016c02d0e02019a03dc75d07ed019e03d802d0b56048403387230452062c27b850903c612442828077072a02a4126819283173be40a9c50d1b4a06fc73d8dcc80cf01ec016815300f604840c582870a0a064c03382050a12182c27b84570b563d34073814909ea00ec3d64287805a01ec77c807b005a054c01685c5005a375417b812100ce062c20083f903260a1c10283510c56184433886430d5a1cac527851d147628c47ea8a1888070a9c0d3440192d622a43da88ff12fe25f44bc8985054a069e12584ea8327216c200878083171c8c0164067805a01ec2d585790536064c0338455044219a413e81dd02e7010c1044067805a01ec2d58e9b00ce19a411084731ba9019e03d802d0242064c0f1828700ce054c0b983f903d2088c37a812d031610040d382a708060be415f86450c260f7c0e280f31bce28aa201c91f12423dc451341a791fe25fc0798161034e071430644019072209c1ef885683270a6c1898338824301ec2e8819100f616ac27f802d1fa604842e88489040a101422b85090326182c097803b0806410c20085571e9a05222abc84b1072209c42b886103e6155a200c07b0b5600b42e884ff080a115c8218fd3091208140c984030242142409789cf10ba260c5258a2f0802155e08f824b1911101603d85d1005a3f4c244820509fe04842ab8dd507f2174427f84a706a218ac30881f3080a18e46ec82a305f2190c32286470d5a18c435f85dd0e56293c84e8597139228ac7788a108b2f14742dc859708a63f344e580ed20b2047c121815a8c7325ac4bf897d12f226147788f451df910160f9884b1072216442b886110a60a942024611904e23fc48f8921079e246c0f786108c5722a4462889d1186204c46588bf03e2184608f83ef191910162dc84048aaf232442e89831472292c4928a2f142e37645ca8efc89130c4c0828bcb1b3611d40c944298562424a204c2b10af21744190832321223b5417ecba105e90a1e4c187d3148224941ef8a2e84d30fbc64d418b88521f3a0b9ca15148628dc4c08a2d148a0fbc229874c80cf25ac4e489cb121e27444258453081100b603d85ab005a29340b982fd0322373452980671256034c4c388630dee4272033c17305fa01ec6e6802d119a39e450d81910fb202045238a5101962b8c57289870456218c37b81c5042e019c11f8c0a82e700b424487d9143e23344ea8a4d00f639e450d818b12560a1c52982a501021474125826902e618ac18e86bd02be05842b98a3f07da3b9a298c4531e79062e0168a1f119a12243ec8a1b0102291c4ea8a4d00f618e40e28a3f02c2062c30886bf1de2294a202c24b0a3a3bc41f786c31caa2d820b9c51d0ca6195433086310d7e14d43ac84050ae5034e18f8eac805b034c03d8e7905fa19d401688b50e5e173c4638a151486248c040851b0aae07cc0b98531051e1ac419c863305ee09a418d824905420c82016c67500f6034c73c82fd116a2b8c3d8872f0b9e231c51b8a1510b63fbc016808103de026c1da8c028f6301ec17e80d3116a1aac15584e32126284a214c7c90faa1ed43eb87cd0f020fa61f7811f042e326a17ec07b1cf639e4366814e81a719d40698a1f0196122439785cf139a231c5218923148a146c2ab81f3178214c2069c0d30cea10a417e80d307d205fc03d8e790e7618e622b84f70a0a137c74b8e5f01fe0ba2214c07b03c61cea1f4c0d30cea01ec58e863905fb0fa417e84288c73078c2e887ce81a719d421480d3143e18e406581610b9e231c5218923148a146c1528ede8c731cbc244c07b069f16ac27f8395138d0bf62e782a712460bf44638a430f62248a069c34f085219d41f482a70606173c52189230aae034a1a7ca49069e0fa403d8e790cea10a458e863902c2122427185ab16f60cd422a83f9014a08840bc85cf142a3b945224b7d8496338a31cc161054e16cc2298638949301ec2bc8e5708520fa458e867514922dec14d85790b560cd422a822119992dee2e78a2c9493058415385b308a6292428e85cf0d32285434a8d8e963b01ec244872e8c73292428e824b0c71292652784b90606146c2ab87348e3b092c5b0465982c2114c32c46578e3a2922275c3ef08a6058432b84ea916b17440c846599fea3bc231cc6590b2d12262d584ff020a2f1c2e681910aee122431c84df08aa121c59788b51ded0f7e0e284b307bd289e0b08ed6944b05847be4a238d4e1af47e447d18fb2132c3e8497b849639d239cc25b04f917be0dc812e882b06a402282748573072415c440183da07bc492401f8b720bec00f42e385c61ce420084071639069e1828fc2832713fc2d585cd210e064c0d4804504ea0cf20c9d08709fe04840e48193138a069a15dd009057639620c9c1c7082a064c27a850c839f073c0d3448989fe3a5c241848908b611641c185ef008a073a0a0cbbf0282333a45ac50b02f918e664b850509bd034e52280d310b517be5e18382850f0a1c495443d859217ba143c1f3119901ee21e87230e16) (ReplayFast.packedGroup 6 0x28e62678e8a94270dcc3734029888e00a405444ad895a26823a1c51f10051cfe37185a321251b8e0b884f482df008c00a873f02de02a2310d0510a1913ae4b284ea840706143e78203142a1882307c0a5038e06fc0d745bf866a02940e4874284071f3c0c286210b5615d439b8373040618242d086e7099e3eb46cc85111f5d10de21b854b185a2fbc5b48cd2830b1f3c31080090b7606140ed83150dc6152630485750e523d5c3b9809703f2284c0548023038e28e20edc3390676071c30541858f9e18842ba85a9149e06146e685cd09de140a0c2c6210f9e18245278099066a16fc52981db0f9e18845278009045206120edc575149e182476c81cb8396142428141858abe16ec26d80b10012043418a8a1118ba30646a087931c22183c0c2854903b60a9c76f4a538b7618843e78609066a136c0588a4f0132173c3fe89ff15ae23c4535824b0102095c6084a4f8aea110c1988371087e1bb430c85250439285e0ec8984930716bc4c14a158aea13fc39b8373142e167c50a87768e53168415682af040f1ca410c42038aea1cdc834837300c6149c3738047050e080a0e5c1cb12b9015e01280230032081c02b4a4d820a2f2c1698a4b86ea0d9c3b34a4986120c0c4124a45846a4162521c5a3055e3912520c2d105ae04043b342e785ce0b5251cc1f90be20b9c80f4a1d85a20b4c0d68be4938b13143f14999897227b24c2c2ad1439076e3be8825107a076c41d471d854e1c724c1c5b10b6626924bfc5cf15ad25e62e787fc924f0a6c4e3492592fe09ea48dc0f91af1232e2e7895a8f9f1f3c2e79046919302fc13e48a983f2141a429c4ff020a3554051848308b617c235dc3150e1518462bf8e5681d306fc07445ed86da0ab414344058d762bdc5d383bd17610fae1258081181d0dae2e789b0868f11842f841db810203e400040d9862a027a05cc0cd138900a60e38e7a80130024014862101b20dcc1a380b90dcd036600486210b520fac0ed857d071207fc834875b004e141c2d282250a720bd406c8b650809076e1f58009005218842d485bb0aea41a40ed82a903f2080414385070b4a14e426f848483b718842ba80091ce2076c1b584058c4200242ba9069005224940e0850c87d7188400480290aea246c2dd8fa70b42149c11282f50246036426f8e970a190dae27b86110a72101209fc36b217902e62d48fad027e0fac0e08f3f0b2e02e42f1400981961884006800887d716a429c83470b4a04fc0728c70827f3b2c17a400d868e23fc1f54009827e188401485750b5200241a681dd044a00344c28ded0bda027a006c5a1001a242c73885ed92f239ea004c00900960dac3e6875b11fe1306738890a801315d42d48219119614940e08008827f18847d3813f0c421684293822507d718241dcc0a90317070417a413f8c4200a47d38527044a168437382f51216048c5168db28053188409f84550b5215d483483b903ba00a42d4837d0a72062a014c621027e0ee428580a90052165c2f18e2907d500a6310813f0772260c01443b98aea3e9c48d85a10a4e0ee21eac02703af1ddc7c2413f8c42127c31085a9098204fc0148539203a0f542f682b303ae0774388c4a105e900a63108575005214f429288c9073e01cc092849d0be22bac7c18826827f142c3108575005216ec3738fa70a4a4134454902f0c423e9c2938225027e182c0a48fa0805300a4310849f8a16182405443eb84321b9c1f583e50a4a127c49240ab88c241aa014c6210aea00a483480ab06fa1d6c57885270eee0ee6112812505e902ae310802908aa16a4373821903ba168411282f5024a18842d4802908aa1b9c2ba90690c363a2c70a89248053214c37889990a1602a405586210aea0af424585bb098228e47c58e9d1b6617b48178029009200fc27080f718e62ce46368c4b04820ee410645ed8a1618842d4804b0406249c3a385ed0dfe0ac42cc8711164928e62858621145b15d43e9860b0b1122a62ba8fa71152167c270906a90a718842ba85a90a161b9c10c852500123a741cf859f133216ec2608505121e13848358aeb01ee186c42985cf18e628dc1f78a4480131f4c2f6858900120872515c5070901289629284591b6d24a618480f7098a2cca257c04d095e21ea109c57d0425155e49485569437147c1eb4a17802a0df4202891a90a7214c2af8a18880b41a42d4853d0b3e101250ac0fd210d11c623880f50fd9060e77f818294271ca43bb853c9423173c3c449d58cca1ca41f2400d8a4e089400649d193be12c44f149cf9696010c1cb8424930b15d410c8e3d0a7d260e26584cd208d260616790770a891f3e2e787ce92ff335413e4979866e25ae3668e9e924b232410c804b0eb623fc17a491b8a8a14fc1be8776913b168444e490f80e641342a248ff8aea17ca465c5750a7a23262d08527117f089417a48a98a8a0dac1bd489d83b614fa42ec7d30b11216629286c48fa7111405447cf8ad2157444747cd829e105c59347b18a3e310206ecdc101b91eb625c8cd714fd1da66e0901c8ebb0d9c3b44759804a0064103474d9daa3b2c13d4657956a2b447548a988c43188432b855f165902860508dea8caf173c56846218b9e3fba0b4c1c709f605a479845658c42159431086568e5f115c27b867585d2036c27a46718b9e258232ace6b105918e649f81711e31))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac0ca8c26850f172c83185430b42149417341838392409a04ec05709fe10cc611405780ae0b5c189809d09be304204ec2d70626137c1c2828700960b5c1678057013a120c22c8e79164e0e0a04ec2d7050e0b3c02b838506260c342e584fd047610ac1b681fd0be20e7479286190842162419b809d184e080c0c187d88c33015c1c2847705ae0a1c164830d059e3a5c27e842b06da17c40fe81f9209604bc0758f9902f110ae7c883cb829e0d263668e7a85b7052400388151036207c38b8820850f015c16b83850626137c30c842b0796120c5938ed9050e0d242c082da8797015c16b83850626137c73c830d1e5e04b423f806f005a0f2c1d58420879708ec26f904b0db6309a1c2c2d7070a0b3c189805709be12142cf821907950e1602b82d7070a0c4c26f83ca8dfb11640258e7907050e162c383848c3339e400b80250bfa1d7c23f8b268bdb301442445878aea149c2a143858aea150c2d08525070913761ce8aea828b0514083815689032d3c1708b848857168c22c8385850e0b5216bcc1305ad0cae30c8dee85af015c2d6832b05a20b5c1568107070a39e4215847d069217b423f802d0842161c366833e88570cac16880570b42168c1319015090208ec2e585431845101e47688b3117a239451387a08657015c73c809f0656012c2038f908657015c2e284df0655105e0258382865707ec1e5810703f228941c2423b84760caa203c1f906da0e121e5d015005a08ec60e43858ece303a131c72309bd08ee58d8c1683f72f2424241f589fa10aa0cfcbad1642101c5dd4141990e324c1318be0813b2fbc5df405780ae021603a829f1c19015e02b8985033e027402b8085028215d474f81f50a89050602b8319130a1c8c113808502922c3c26e802d028200b40fd837f0aee105c76c41fb8e4613745878c1c810b015c18c8985013a07ec1138337010a15d45f541fb84b619a204ec057130a02740cfc2ab000604dc0a781cd033e2f1a0a0c5890aee0dfc1308184813b015c39184dd013a0c644c282271cf6050419e808580ae1c8c14f808482830bdc02b872309ba2c3c18c85750a8a3e9c59383ab0b42149416a90771bc2105c2108a29040640ea042c98504b22c3c26e802d0282161421083ab084238cc0c28261084a021404941859afe35ec1e58bac828341842b3818514122b7c47b824b00d22e2204ecb4b013904de12a8320822b045461c8b730466347208acd3b0476344202bc073022a04dc26c814105920cdc0fd8e9f00ae0e7416dc421005907ee0a082c9059e045409b81fb05b6080410c86db0b3e1ebc3bb42db822a04dc26c9015161e308c0fdc04b070a07d659386db082e412a0a0c1f5169604dc26c9015161e3b2c17982db074210844c38203028107d62c28338826f045414d814f03ea07ec04f8313026e2f1a0f0c1e104661bf20f0cc53026a327a09bc19d0db62c940db825b02960ce208ac33d0b0a0a6c09b8313161e137417b8c2d065e309c08a812d03c2008c0c2839d084228a2618cd631ac904de6168b4b026d30b61678b4b09b20272615c51d07ad308e60e802c85bb0b745c14c1f982a21a23b7c5cf10390b7e42d85cf10c50b766a383bf1a9d0b6e16e82db0ede32c216dc2df05b632d216ec2dd1a8505065a581411ad90e167c68384983b0e845754bef98ee04d40f04b4b96960aa45f74c1984c62c4a202cf2d1e0d0ec620283b087531dc41d44c17899212dc5594c13807601cc16b457b8af6395a608c03b00e6413416a85a30909303e14382d2980b047c4414bf79572047c4de4a4790d60fbc4454a29886628d43ec8a29148e261c0e28f2101ea33f25fac11f136d2fc612588dc97df0b4416980471b392fb64df811f15752fa64cd8877042e2a723d4c51b0f512f9e3bb875b15e12b9e573837909fa15ec6aa8f630086004485c809301860ff46dc4ba388ae2e8c1a584f492db380c4b64be59c0625c25f1c5cf12e52f762a1859f090916462c8846e97b33aac56b4bd7a15602a22ecc5c10dbe14742ec8fd0973305845cc4bd38afa4042044c6ff011202a25e7c30108812f366278aac978b3554085837d0ebd2f0e28e86a90da23c1c1508fce978314748574bb186f22d925d3ca4f0a052e8e22b8ff2972b06444f1401b83fa0dcc00d4b9183e235125b4c2bf0b1e170254cc0751e8e00ec7e04a07854e10ba4edc51f07a11dce503844113b50e6e521839b0ecd05962be853f0b4205923b0c575164e3d5c280902e8def03d407b87a483c3333c0978de10cda06e454c41659eae1dca098c12f0262378405281b917ad01ae035867a81c7173c4ac4053825a04bc071816480373cbc0f080530b42006a2b2c5650ded0dee027837a82d71d84258413f85f63c3a051c4ff014501f6011816a809f149409f4031809e00c202ac05500f92906846843e892316ac2484289802e0a220e8c28b03a11db63b68a409697378483a812c963b04145f849d1898a2742580c3f70e5d0e1e024838695ef11347d44ae3826a333a54ccc771a0a051c5df46ab8b5a2b8c18f86aa94a7047c54149939bb62a920cbc4cb032d05a6052816891530a9c84f44b1820a029c8438201115109c61388eae895b12c42568996896312f425889928f9f0a8c48d44898406053c10187cf088e02a4216c1bb1cf50dbe72084fd06de38ac21683970911) (q (ReplayFast.packedGroup 6 0xbdc0f48223003a03ec10085e7035a1d6409684db016219642218507002619d4252835b04a61b1a33ac0b10ce91b1e2bb821c894b01347ec867d1412375c252467593d226745428a270fd519660f4855488e32b842ad889a840300740f482f71306179c3ac84db016208042bb84430912170436f86a90cfe11c41ad821d04a737ec1294471891211c402685370be3173c5484471891217c46da8470840307a410046198912201422087dc8be32a347838a888bcf00745d38b26834f22bc10b88ea82f7163c0d385b50b6e26a2009ca8f111626bc5668aab0ff2085c08f801281f70b4c16a822303d20bdc73c80fb035a1d640bd83fb0aaa080c21584830cb612cc4418abd13521fcc4f99003042e17560b08cdc8907120c47a42038406065c2e781db8b4a3c1c35386bd03b612e447089ed1de22a8a2d2c4b91561155610084070856120c26e85070a761a9c783872b162e282c40489c1144e2b3229dc6490a7626bc56689fb15560a9c2db842e8a771af4344853b1de226443998a5e8a7725dc39989f28a0f283455f89c31016289c56744839566280c5628adb1002196453742019306080c2e086df0b9e1aa434980371e0e2f6201bca69155a2b4c56089fd006e1fea07dc1f90402141c24180fa89bb222c44188490f22289c428403782c23b82008c1f9040200442838373006d13265fa8ab28963202455e874f159912964038ac90e9e2ae224dc7eb0fe63aa440044838e2a1c3c07541a7834e282a22cca0b10122af456689c114ee100c47d4433957a2a7c53b83af15b10b6e16d8ade885729cc56f8a09100e26f456488f708062ae20d3c809157a2b3453b81a711f5108e58083570e5d108663882ee882b11846e543f792ee26f445989af1de2270a1f1c24b07de31421e6c5351d86146c57043c78a36113478e43c1953612fc56a43bf8bfa1b6429443bb825a02c41dd43bd95aa2b2455c8edb13790eee26d8c268753155461b8b59026a31f21c2c5eb188d0d366278992801f003c2114347935a0ca63a789a285c7115c27b81050ce90a1628d84c5089e1cd2130c26105c604d414242ed827632da173c295026a2c52170c4a71c9a08ea16ec10714550b6e504824b11ed0b5e5508bf113d10a1e85d827a84a70e8c1f141db8972132c52c401d810a00720d1c22104f1059672884a482ab2b5c4488217136904c63788420820320fc3be8841107a1c4c41b40fb8be241a42e58d54803b094c00e409d8b9e262a02dc86b0b9e219a00ec33900b6019c00e405b803a027409880fb0626138402d40fb82d614ec729405b80b6007404e8287026203ec19b830d163a36cc0aa800305aa290c176804520da3d3c0df817c81f716b407d8105020104c600e809d026207f40b2413180b60c34189801d050e0cdc04e813109623084270819103b6172c0d18ae5184d076e0ed85a10592150a0edc2d51eae09c441988590a7902761438337003a16b40ed809d06fe1734082841483b7016c00e81db06261384143829f005a112405141d798ee2b8c5df410182020b2c0eb9076826303ec0984287803a016c79d833484c7173c47941db88aa2f6a0bac17503b50556164853902a9007600e825380b6067e14f8334828b291c44d401d867a00742bb814482eb067c0ba41db969e175459d419f828e30a20aac5ad0b4a3e141a340a384a6028c1e683c1078e2eaa037caeb0ee22d441d4405f82aa0e3200ec06f059e0c4c186805f067a1b3474f86cd184213840a7801c80bf0cf43668e9f00de0cf436682cf00b6053c7c881db1d1500761bf8223035a1d6411f869d07ee007401682dd00be08cc618415794221e4200ecb83033e2ce400e87b701ea262202fc15705ba098c02f813504c220ea131c19f003a20ea130cb79180e318a129c0a304a60f0c1dd8bbc84a72ebc1e48d7c80df01bc2bb8183867a0516363858880df0c4c186814505aa000c2d182af055a060c270806f067a179c366822704c20d6c30f8479039a094c5d181cd0aca0b6a130c329090d01be0378bc48307051416a82ad055e000c189830d03063084130833d044e04540dd86cf0426094c60f426198420dfc113833d022a1a741308bad18ce04d465f4183861a016c0a282d51486168c3788484828b0c4c02d833d0d9a060c2708e171e5e05140edc02d09360ec20c1c33d0d9a06641868df90626060c610898520f6089c08a81db0426095460a8817103a2054809881283b704541308d71197e351c17088410b9e21220c1c33d0d9a0c346fc82cb00b616b422a8f2f020e060c0c2c7770b49060e02d8455061a08a40a48969062600b405184cd0992224a02dc05b00ae01d40e480c70679055e6658eb9169904c608082cf02ad028e0c280a3077a0efc5df40a397760f146c3405b84c6405402d409d89fe14041bf405b813a015c0988b2700b6041405186fd0905016e593809d00b60dfa098c05703b6015c27f809d0a0236cc065812d161e04c41678c270a02172c19b81828263015c27f809d0a020dfc7d385a10ec1027604e805709be0c4c5e584d8813b027402b901502622f2c5878b27184504c602b809d202a2c9c09882cf16122c3c5e3875909ba00b2098c057013a405459380a7161e308a04ec05709fe136402b850109fe172c04e828703fa080480a8219069a2c3c2d0852501961db44c085f10262) (ReplayFast.packedGroup 6 0x282c10b897681f7007427c811905d2104c1cb840f129900e600981b50016260c73c85ad0b463d3415084db0162042c01c80fb070e0c2c24489831a8217040d386df1bea1b445e188f881f7260c18580fa80730a5401c410b8162136c157812d0912260c17b82c90b821b7c36e86a90c9200e41a580fb8912170436f867f0d520b8a01cc489130602c42e086df0cfe173c43888850c6e1e22005c1b500260b4407d82ad04b216b42d18f4d055e0a8409684db0162042c1f682070cea07bc35786850866156c16980ed00720b243ac86650015081e46e88d3116623ec47288fd06c616dc2ad817b889a2f0201cc1ef0992323c6258039047e18ea085c89310d6208c44188790f22225c0e2849881f7004c07d81b5021503ee16881b500260a8407d817a83f7081c476417b816205ea07dc2d1036a10ac24180fb00260ab412c801d0b5a168c7a682af0542292c09682cb02f6129c7b584b303f6400c16690990ae505ee21580fb0a0e155428e817b05fe26444d489af07de362a165c01d1496168c17b82cb090a129c2aa42d1802606d4168810b01620a5424489830806170436f86dd0d5219fc324876d05c70b8c2e78a9101ea1fea085c01d092213dc525810b05961c2a168c1b505a212e43af42d1836a0b4418581b505a2004c150898306560ed424485c10dba19243b343b593060e1e14a853a8657173c5348aad0ff623bc56089fd09d62b4a168c983052a1cd2103c8dd11a623ec47e82038ab617820fcc34d03f2113c2eb86370e8620120fcc0f50fed072e43988870c6e1e2a0dac0130e520072036cbb115cd004e036801d002639e45278a1c813b22644248851110621e43c8889b1116147c2268f3c802701b400982d10656011c0f4822301da072c0fc8759076a0e1c04e8203089206d4103855b2101081e1038f070d5e1ac430986850c66126c16b83f70a263aa40c788e50102297a1fbcab316aa29ba101c203036a0b4c238855b153e374c53b42d385a63c1c35786b10d0a18cc24d82d71ba611b42268a5e85af237416b872514ad06d616d8a73100e2b744de88f7010206d2169caa115c21ea453c420390d6225c43c8dd3113502764c18489013a11243d684ad2016274418082a70b9e080c28e8f0704961a9c6988d590bae11a4820409d9306173c16983f7060202744da89971ba626c21fbc5cf0912170436f86a90cfe0b8c29d8f0711e50b4e433889110e2374c4464203993a2a520fccb2705a6140a0e5c06d00260b441958047003a03fc76281f90eb22c041fd8203077a03ec24183f71ed612cc4d48a5f13e62afc17f824b03950fde03682d1003a004c02380ff03f21d64580820301f60ef432c84070a0e0bfc22c899105bb0fdc750872a840701b4168801d0026011c07f81f90eb22c040f4820300da0b440098047003a03fc0fc87591602196414ac5cf051b0c2c7cf4207957e2b6c2548aa083f307e410341cb981a356c1f786fc80db004c0e5801d045201b409082dd051a129c0588c5f06ce2c02146d099059e37840768423051a136c12c829507da132446e88d311f6239447e83630ab62cf2264c1ef0bda345c12584c8884716b4211457383de132428e85ed049615cc68386c30d9219843198a451e0d17b650589770c3227ca264c80b157e270c53c8081023e2f7a1f6cadd157226f416d83e7842e047c64942958bda226c4358893104621443c882950102092c0e2833717f10b760368121059e378417b80ed1306122416e84db0162170436f86dd0d5219fc324840305c60d2e3b0876685c7195c2e78bcd1c590b7603681210912260c17b84f705c62c041f6802506960b7425385c10dbe1b74360864907ce13243b6c53b0ecf173c36ac8f111c222c450388ba8a7712242e086df0d5207bc3958f0712fd13262e78ad111de25943cf8ad287cf12242e086df0d8221a459685cf112225ec426422d888e0e8c36a83e680db00741678de105ee03b40368e790886136c058822d080e13741de81ef191e34ac26485151b4a33b21dec3bd159228240b08806845b02c426d89830912170436f86a90cfe08b429d87610b9e239c6ed88d88ec307bc3958c8f1e0e2fb229dc657069a173c716422d930612242e086df0cfe173c4388c4f10f901b611482cf05ee01b426d80b1045a1552036c2f700da10ac07d855509063dac2598abd157e1cac29d86a68aab101c21580fb03de1552036c2cf04520bdc4c1806d0e6a08b425cc203032e07bc26584b911c108b617b89830e6a122411647358e6a1d7e26584b910f901b64c18229059e0bdc2d684a708f61cd41ca814900da143201bc5cf006d1cd624485c10dbe1b044348b2d0b9e2244433884d1de22212116cd531a5e41841168e051acd1cbe6778c9102762dd233ac1ef0cea0f3238bc8cf0882235a37ec7f90102299a363cea11de119d639584188397004c167801d0cea2c9c3048331039519d600982cf1426007230cc11f042e050207dc0fb104511262ab8893110612a443c44038b9e0f86446886710e23fbc22042d5819e1122103c777040d03ee445889b0f22220c4248851080621aa01ec88b10f21e445cc88508027004c16a812101f6007426d82d30eb22ca479c803d1b3e0e8c22383e08bcf173c3fd44a58c321fa2169c01d04a71824100c509015103ee00e8b6506e61242009c2d305aa))) (q (q (ReplayFast.packedGroup 6 0x29820a8ca7d20821072090c36b054e173c080caad085e2b4202bc05713f903ee035800b020a13fc72985790c1e037c0e7817d1f1e3bdc053c043014d037e0d68f2e80d70074005806b016b002c2a4801c80230074082816b09fe214c2678010806b277450589e913f628241018a0c8017002c282801d00160cd414f86ed00160cd400e80350c1208a41fc8503178e048405a809d01be040428d81fb0cea07bc35386b10d7a18cc0a880fb0fbe3bc440540fb85ae03ec22782a71ab9054656786fd206d02d60058335003a182401a8489016a03fc2e7828d0fc61f6c3fe87fb0b5e110205ac5cf001608a400e83350c120fe401a81850a062f1c09082cb07161c3c146824f03fa0c042d982a702a2129c05a889f0652146c395844b0c390546244853b0e2e234447985e111b1048609085cf02a21f120c2ca1704b500d6005850500161c3c22a85ad1e9a007419a80351c82133c22383f9044206d4194838b030a04840fc879110121f0440587a1100e147c17841f983f20a5416489c1132226f416e88b2859307e4195834511a623f447d82c911d90d161a2851d04960bc453b8acd02c23b8a178c5b7042e156c178872a868b2b84567821702c233842878cde865729cc56e8ac915be0b6c10b83ef1a650a564db8ad914de2b1456d88f5042e0fbc1258d3283f30514445889b03f2208a090c9dd141621444bb87c713f628345048121117906161fc81850596173c3c4879d052a1fea165c70f0b9e07f412782cb06010ca62d68a43082a3912180c98b135626d478288b085970a5447888d115da239a164c21707de175214ac48903de0a5412582ad94463c1a14ac15515ae1544089872a849f29a456088ef15a60fbc0b0896519c507f6433888511223c1440e41f982c22df20dac335053e2f1c59280bf0679061616483f90b9e05464ff884d13b227d44fe897311762804090c08107de085c0f78c0919e23432046ceb5011a2cd2083c303061620da07dc0fb136d04064038ad515921c4c54d40ff8996271207dc713135d037e5668a9f10121c4c56c409d91322124428889b10f2222c0a2882300b316dc28f844f0e3900d600e85ad08aa133c31a810701fe0e6c0c2401389962662005c00b002600745e38579053607f401a80b1013a016415686ed025a037c4ce89a91382270c4c88363089a156c6f940df854e037c28e80fb0ab62af454f84191f4503ee37d83450d0610ca06fcaa1157e2b84238844d01bd02760968897013a2124428866b054e0b4a06fc2170a36388202cc0fb141100d60058bc7053607f42bc801d074a004c4c18489020202c402c81cb0dbe1b9434980df024200d40da86fb135a0ca43de403581be0ffc4c1848903961b7432486e50d721b7c349867f04ba0a9c01a86fb03f20b2a01ac301054e12244c18151006a14bc4bc8f211575037e4c1848903961b9406f81b50df60daa0e5c2950b8106d62e789b481bf12244c182a70602170436f86e50dba19fc35c864901be1bec0da85f10dde2be455a40df9306122418085c10dba192437286b90dbe19fc252815106963c8455b40598912260c5e3829b03fa15e40e58059049e048415780df06161762127c32b17c5072e2e78a00820312244c1800b178e07f414d85790026112410983470c1a074c12781210072072c1538100849f093c59642138b9e22420fec29b0af200740fe86090426245c2a2434b8a5e110453a43478a3a147c44a41cb8bae185c33e86fb03950cae24483010b821b9435c82e30df61bbc50242e389121dcc4f3415197d2294c1724039889e3ffa01bca0b13e628345048a0313d2277422684a902a1004e0058013006e2f1c2bc8e7909ee0a6c1de803901f60cac17189a913821f044e18991135e3afc1eb432b88e2156c28e8809157a29dc1eb8acc85c703ec171832b068a1bec34b84b086572afc259850685c72b6c1a28ad881f7282c4bb8a0d0ab60d1201cc0fb10a100de005801313061844114857903c60a6c1fc812f05c600e401b832b0b9e26ac4da89a10f7630ac4c5432b854e173c180848906561b942e085a50a3a185c1a28ac308a62aba1a2c51d0e3610d2195c6b90df614bc56b4037930600dc4dd89ad131a1ef44dc8a1b134500de0cb84890602170436f8693006d00e63af80390b9e2214448878910ce30ac43e42e38c1a2f8c2e789f5140227fc4f683e913b104be09781b91cf50b4e44c888310f211241e3886a85a3173c4cb42cd8b9e2102127c5cf10ce21f4291888e83a7173c43840f1909a2f3c4ec40598b9e278a01ac7ad1306170459686df0dba19fc349864905960d342f3867f194e11ac01a869301e20d1c15380591cca0a9c33f865108d60f441a283650cce18a41668161063a074c12742cd958e1d9429042cb95121f943a78a7e8593173c3e240df889e037a157c5cf13f90ab60968a9b112e201c56e8ab9137a085c1538f2105fe2fdc33e864905c906d6401842f0fdd069e10b908481f704b442480fb11150466347873281f7226444187910a3614c202bc9f70e6627ba01cc8870f16213c43f8a271085004e00d80568017004c2d182af036a00740058e7901f600e408c412d825a26a42da89c0825b16dc2dc8abc82330ab412c85ad0b463d3415784db01620ef428384dd080e07bc08c82cd087a1d643328f388233344468b824b0217) (ReplayFast.packedGroup 6 0x154657415182a20734208801100aa418c06585cf10e20a6c11381298b7604a20a8c151002201543a284890b821b7c31f816b1bb2074a0b5c5cf11b10546244801100aa1d142e086e50d72032c41581511281042e3048e6d0dcd0156085801100aa16ec6858609066a12b2085c10b00aa418c11380cb091216ec0b5829b039a10440c281290ef9061607c818482d7042c02a848902d60d6c37341858b1a2e7c2e0416b82d61b7c2e0858f0b5e246c3df416b8c7e19fc246846b0efa3fa43ca410b819642d402ac01120c6089c02a810b0196048c06583cf119612242d985c1030a1b92085c0cb091216ec25e8b0b0f5624cc417895b0c121b9c10b8e6d039a302c04088a480ab16cc8318227091213142e086df0c7e19fc6b4810b1422122402a829b039a3d1c0a44055839616cc2e086df0c7e35a402a410b8c121b9c1ad8e6d009a0734100810a824303e47f68d6882171e6c6ec87868023284c06581210021031e0638280802300442be80cb0b76073414d816b094e042c0d6c315067d05ae0088669045607347a3829b0b9e032c2dd816b025221020b5c5bb019600440e68f470cd208ac14d81290b9e05ac24485c10dbe18fc2dd80cb002207347a381ad027e1e220d6c66904560a6c4178129862a08da085c61f03322f72008c0cb024204a414780cb091200440d685cf053e042c0e781b5118e12d419a88e0839f0cd46c441b583da376432186230c6240d413582171ef20204535410b866a042a0d6c01102520a7c2e7885b066a12d443e4011802206b42e788b0835b00440d684890b66170436f863f0b9e04fc3ce4011836a06b4094828f091207b40e585cf13161eec040816b002209aa0e5c5b320a637620dac2cd09122ea42e086df02520a7c2ba81ad0546173c447833510fa224428f86d108a6424444241ad835a04a42e780cb0912242449185b30b821b9414f86b9066a256c2a98948835b032c09141858d721bba08ac1151b9905f61e183c9081905ee2e788a482d716bc2d989b282a31bbc1e74129819616ec7f841238b9e20ba090c30b149104762be828082333a5458041158a0a03a2085c10b098e3dda085c949096a248a083c1bf0151041612d828682030bf419140df9daa0c82065c5bb0007032c00140d787620f9401640b595722b2456f8efd14e5029e3bb8462813b13e471f40679c9e3a7c70285e880c3048c17a4057982a0454434400b814a1432001c00b00060aac0b387508007000c28280570016000c155850b03be0c8a02bc05700160aac74880030b5a0c8c285841502ed000e00582ab00061d540b3850c80b312045d2400380160184355866b00b20aac190866b000609b4032cda50679018600582ab0642015c030826d067a06ec36d814e80c3015c00580031cf606640e6405985560c8c84981de80af1aac00540558b9e1e72008c62d0b81002e0058067002100d60ee8e58802300d4005801109f62f1a01bc4fb164d00d60058011003a05a401a80b500ae01f4282812900b202c401b805501be01844de855b1381018609682a700c22b7420c8abd1fc62a7a030c2ff0ab6085c28f80a680ab01544c8899d137a270c57b89a880ab04b4153805515c22b7420c8abd02f62a7a02ac2ff054e04b410b809d0a3e029c103851f042e0bfc153824b0cea1c7c0f782f10d4e019403084e503aa192435e85d7052217ec1728e7501ae0cb402a40a795362ae45fb844d0bbd027653c8adf157e0f1c550405989f6041464b8b651dee0d6c52583dd02be39f40f482231d8a0fb41e686a70c9e016406f855b1416270445488fa80b30d6c02c810b013a22cc4e1824b18d10276153821711f6427c5704059823a328202bc0b5006a002c00884fb003a212442888231132225c15385b70a0a226c169824b020a2d941ad8ef71496057c73e831d03d2194c33083cc806b004405a850500ae02c402c809d0616260c24481cb0dba192436f86a90b9e00d204ec9830912072c36f86a9020e0b8c1578f091e6a22dc1b188b880b302c44c181ac80af002c0088505130605a403e8129091202d400e8105192e29345b284a705ee0d6c52581cb1cfa1b7c36e81e904461aa43248537165a04844ba89ef034e281201ac9830daa00d43958184806b04044d840118016019c00840298b720462008c00b00220074014814e8023015c0058011016a00d441188d311ba23b447e889f11ee113c7d4855b11f500d605a800b0022015c04e8035014e037c0b5805914ee156c539405987de05444de8add00b22a6a0b5cac90ab62b3206fc47115bd029e05380df14ee26445338a5714e629c439585b7054e113c30e40df814e092c06f83ef02a226f456e8a9b054e147c2db844f16c10546363867481bf2b244d78acd151e2b1425f8dbb0d6a14ba053ca7915422b7c5678b571f55004608284ff0022037c0e780a7014a05f431540a7812e3b4c05340578016019c02b40fb808609c2044c5790111015e005805701e317fc19a406b898a278a02bc06b036a03ec058830b1306122402b85cf02d626c202bc9830912072c36e86890c92173c02b80f1054e054202bc05702030a9c08041b580d603ec16685b3001606d42df82f70b9e21c426283e0836b0b342d98557035b173c14683e0830b2a4c2208a6a81e316cc07889e282d7265c220898a82a305442208a6b050a)) (q (ReplayFast.packedGroup 6 0x13b4110828885df287c1708a2f0aea02e605c829f1ebe02a205cc589067a02e46e642e38496415470442e18a5600b216ec1ed170d0b5e0ff81f7004d0b4e3e088b31b5a2642168c01d06290b3656689af042e222a165c3a307c90b2612590591d0e3f2211ac70303b9078626c806e829b15e41624139871a0b240f08139029a2d0c11a8b4083c307845c1823517250b260eb8139029a2d3a162cdfb018e01d2099c3a902ea0e343698243046a04cc5a042af8f1e1dfc3c387790f0632943be400f8082003a155c2b51b950a56003829186f24222138c27110d50a361c4802703fe0dea082c75b020a009a145c57d03fe0df42a2424f8afa149c0fb854283f307e4127428991922492142c4f90589076e15a81da841716a450984550c6a133c73881dd041509ee2d4844306e20cc421f804f1ce2167c3bb8665139d07e618481f8849f093c4494271860a24da136c5b10b5e2aba0d8c1b1075614f2135c53d0a7e012c232406780ce0cea132cdc9031d098e40580f91541096607c887884a3237407c87a0849f0c144af424d879e07c412641ef8caa39ac0f788a2849b0f3c0f988208143169c05082f2842700042f5826518ad019e0338212848f3a541a9423780420acc210422b82c2255a05ec4cf017a040e0818375210d084e80c8f7a840f1aa47d842038d9e09f20fececf050d003e27e800f03e907ee720802c83f30c2c41741db88c21baa05ec75d0179059e0b387e083ab1314265893c804b00945fd406b899601aa0e9c2050111073e2bf829b0df5072e12589610559008e0118176835b3aac35386b31f79015602a905c82f70d8c23741638e9202220a1c55b0a5d048e27b8ba281bf0be45c840ab804602aa030c2b500c102ce0bf80b281ab389c70281a08113122406f80d51cf6071c04440d58912037c09189d305b205fc2dd82570ea2142c30781bf0382394c05884db199e408c6748d731ac203541458162824716ec00180d90912037c0bd8143035a12240e5812282f7001c24480df0322095c2dd800302f6050e2dd800302d2050c05441cb832207540c881f10b9e405c0e78f23136a076c0e541ad8b76000c18a85be82f70fe42e7896111de29a45608ad312ca34520a1c60b039206b2091c5bb000612240e981228253141408040df81be038e0e681291cf5037e07181b90b76000c06f814302461dbc0f985cf109a0a940fd41438b76000c0bd81f10b9e050c0fd85930b2a0a944ec8a0103f231044fa41fb9f8a0c6c56b41f98a0a27b42d880130a75050e45d814311e105ee1e7817b03de0ab42e7824b1229037e158893f0852038406f81770a0a18e20eac1810ede3f1410941d382f6173c484895b0e561a9c359852e839f22c484e88f283030a8c152883681c7001c0dc81cf0b76000c59680e30b9e23bc4b08a690ff627f40c09030839f16ec0018ead127e0c7c2d5810d0df22bd20c0c965030106e62dd81b580061aea0c0c0811c6105f628f8c2e82d7132c2d24135a17e0d5a08cc00b0151041609282ee81fb0ac41268322819704d464040558082041201dc44d07e900de2818b26800f00dc0038fa70c12418c2d08225077100de00385bb006e129c01d8c21163613fc1708e8901fa054201dc0070aea015408c803a80ab19a402a81cc8077001c01b84a7019616a42dd8c211636034c282815506723a2c19e82f701da3a5401d81c3073e01bc3e885cf146e2734839892282ab11541b6906b02a30df41b68be6806f00dc003857502330a7c7d385f30b420ee2033c1b905e5015e08c8b64806f015c7b9803680af001c0338056825306ec3674057800e00dc2dd85750b52034c12b9091067a08fc6d28d9908aa03146f58057025212748418540821711547448473021504a623c8b2681a7034c49f410b9d2a41ac0844037938e00da053c1bb015100de003803700cf15f413d828100ab01540854037806e001c57e8066806f001c01b80a70afa09ec085c38904b5029e003803700cf15d4065810d0b76138424485450512359c63b8f2504b230043c94037806e15f414080559d5a09442be80e1056216a41128101014e01142a24037927e3ab4158839305ea2e8422e8f4104a9004630f833e800f001c0658011061242d2008c303000f001c49380110b52001c2ba8f67207a418c065819104b2173c48489b5131621044d588b11de625ca008c007124e001c7b98011054600dc003819100aa16cc2e78b8f10e22244433881d109a223c22783e2806f00dc0034055800e3dcc00389270b52001c2dd80cb0aea3d9c0c880110912019c02a810b03da0c54690410b8b762e3424f900a80ab16cc2e081cb0dbe173c46c88f111ce015445d4067a0c6089c008848904c607b42e781551a25015622789da8023001c7b980cb0b7600445858609066a3dba008c4890196001c2ba85a91ece1b9c2d985c10dbe19fc1ad85cf20bd001e00380cb14920c2c003c01100aa0b4402a801103a6001c0e684110536418c11380cb0251001e02a801102d6418c113848903a6001c3f38799042e07b46894007802201540a8800702fa283c2638a54800f05440b584a7002212242d48fa70c121b9c08585a106ee0cd46df80a92016001c0df81bb03da1614033818082fb004402a815102d612242dd8b8d1bb207b432185cf0c4619cc510904102fa091a0b5c0cb0022) (ReplayFast.packedGroup 6 0x1354001894f09c6063c4d482fb14be400c2b684e90d86057c320813f1e1a1fcc07684ff0ba2040c7c7418f80061d24088830703c900a626a802908a6000c11b89368053063c22984d5005222d43ef82378f620442014c18f09c6133c26a802904ce1f1a014c2a5031e114c26a82e10ba2063411b80290f810b86152818f09c6135418987490fbe0b843d08efd04961a5434b86410d7e0afc73a81e91426201a189c4e305a7133c133418f838a0f7c079817f057a114c26a85ab0626063c13889910802034c4ee418f82fe3bf434d8615031e379c169808101a622f2189c4e307f2138c26784d50b563a6c23d830713220fbc6d28c3e860f2bf40c6423789aa147c08840e58562039417a839915fd039670582b10e22180c072890a80cf019c11b82248227050c089821485db17e42a2414795762a9c1f78a5a8197051c065413182620e32170c80b0ff20fbc3ef42c584622c4a137cc03181608bc5914101856204020f2d00314be2aac441894f157e23943d8851f0b2a15b47a18f1482370444441839110c5014627c857703ca046c1f980510b9a167419341e5823613cc137825503ca0c8a08dc57709f217342bb84f90b361b8c18e859b09f21b8c3e9859b1d4e09bc27c85770bee046a137c57709f20b1439f829b17ae0b142bb84f90b9a1cfc170826f06390b862ce8320858b15dc27c84f30b9a167419140539bc23e54029422781ea03cc4814203840a354209cce9f1c5215d410c8faf06aa0b2a094c129022b21c408a88d9132e2a4c82082271522156c101893d03e20a6c09c82291a25080e3918202844f080c11387231279089e08a88d90afa265c43890411526080c54a82e114fa170c510856100d20e241138b8500e60b12170ca930a3e21c44cb82f9054616dc8208203023e0b94325863f0da204fc22987e319662a1a0cdcba505da33ea09cc33d02522a4c4388997044641046d08139144215840348b84827321c44cb904104463684101813909a629f42f7811f194232541218b408273080c43882230e160c4c6d0811511b20b8454885c30e8e17bc09c819b02190b86101887104461c2c1898da10a561bd434e8283027109a600180d8840706d4094c20313c60ac4756811511b2249c76a812915f9080e08a88d9062e063614d85791cf606ec0c68202822b2a544388115152e000c49e830704d22a4c160c51f20ad09a6438811504ba278c5ca8dcd04d2265c214816781c2059c57e426985b206d208ac269003a24f454a87011baa265c6ec84d90c7a0cd432780a5022a22a43a887e30a0a058454341158b4e09744f18b95022909a654982e1152215d45208bb914aa2a542e18a7d0582236433d8389044a0cc40308509132e1c545439041023e09a2198c5970dfe3a7a170c5c314fa1c0443889970e2a08a42ad904121090b0643885c314fa171417b8a930b6a0c4c188893d132e047c170418183020b02197c72300050cb6411889b10a20bcc8228834865719c417943299bd60522075c1bf01d6009a18ec7d306650c6e5b58e02861b14243a8430b866a1362182c315168d0c0e3c280f3105509966268b3b045e3152108c4ab0421079e28085a90a650766079813f038a0992088c1110369073629a81898d0a1642088c1110006259a088cad90e9207340888a0b1c1219143428189153e198c7a881d9159906261a78188839b03b419790a3153e07340f3818904cf394c307850c83cf03c40c441cd8a0a03b419790a3153e2d941ad8e970222282c4b382a50e92137c44c837315ba07c47ee8ae0831320240e68a77031223ec04081e70c8a184c133818f038a2b62133c809000603cc4b341e7831223ec0888a0b0006259c15287491e2a22620c4c1111416000c4b381cd14ee20243a480f31c121914309818902c22b340f18a9f1eca07662828abc839b073447d88090006259c570811114161d2456c81d91132294482b85190a3a10fc56e41cd9012000c4b381cd0afe04445058749053619a473d827d03d2070c03f8e0301e609920ecc11114161c1444c41cd8aee044458f825704b6166473d829b03b20bd414080bf1b45063658f859904b6095c17a81c103b239ec36781cc831306240c681c3010239ec47d4195832239ec0ca8e9a82cf14140bb41378562059a088cead04920ac449f874911323b543a9830d15fa259c18281111cf60cf447d828f026e099c0f3862f1cc219041818a9e82230c344b3893f02be1d240e181110322202410dc0f30eae0b1a088cead1daa1d4c19b893f01c222641868967060a15e42048a9f214604442f28da10719044614080bf0222086c57785cc860b07a40f681f111f62b7473d81cd0e8e02fc10d4303a1460b1a098c1310f4a03d448e41318dee03cc3e540a38262028a075c59f0b4203aa180c47d20c90bfe16c82e7823e0e941d08cc70bde37843368d0118de051c5da421385ce084c1c2402fa0da00ba128c251114d0bf60e480a885e741fc1799049200e229a179c897209223da178c08902890bbe2d483d485c30a8c10b86d71bb10a16142801d123d0a16142897d0e020bc2142c2e1145e15d414288c305de272416c8749146208a463a88571466085c28f824b05ba243c2a7824316ed0a1614282f196f628d2142c2ef05090a2607981c520e50a161708a2f05361d1c2be85a9067a06ec2868bd3050a)))) (q (q (ReplayFast.packedGroup 6 0x216c06082df0e120c440158839027e07641ef885f038a03cc430863d0c8a00cc14281590a3e35bc2ee868509a2045c0ae8855015a3184228803106b607ac7ae881281831e040f4801d104e030442d802b85ee036441c8d450c8a177432186bf0d7200b416f885f0b6e14ac2dd8dd5094e218428f80f3038a07641ef856d02ba15ac01580ad041a153206cc31105bd03062e282de816f0a6c02783cb0bc619ec0a78389013e15f418a8e3700c3005414d8e7b02de067439c404f829e027c14d857d0b521114027828d0f9a0c5471b82190836167c13e816f0441015e03c807301b201cc0fc895f00f200244ad85af00c2256402b8e79079e07542e081cf0dc9018603c80b70cf600841128060816f01e4039882f12be002449184cd00d215e40a7890f177e13842bd834880e702dc03c80c100e60532060c0b7124620bc03480b7124620bc4ad85610e022d1448440b780f21c042e18909025e25240a7811f088e256c484882f00f20a6c10b8229194232542ad823d048625646438b4103fe367a030c67b00c20cc203cc95b022a2564417857501de257c03c80e5032203044918561030a3be4094810d121e02dc7c341859246229449987ab010225240d883911836176c04c80c31e4a0ec2060c8a512661eac04080ef12be37a4094810d016e000404c80c10bc50396077895f1baa129c41783cf0a3e22942d3802904ae092c2b786c30d7e1a0435280e5129216d40c289231bd204a42268db50b8e185c1ad8deb05422dc426086e6830b16d42b08b7e81cb20bc2ba85c31246243c2b08069171501e6077895f1baa129c4178575079e147c452804f0a5a29041cf89230ac203940148257049615bc6af86c307221a044a4807920be243c1d68b8a81cb37545208923009e0e7c29685a7030a10a428684971bd603920c2c82f121208a42518391129205f62858a2c822b05f401481150a5624244178961040a08a46a8417d879e2294125852b105e25842ad82ac822b03bc6bb895e81df16ec077811512b206e40be842900ae3734070805102ed0456077895b0b761c2c0c28115062906162d480d3062903be4ad80ef032204540dc40ef92b206e40c880ee82fb256407781b8822b00a40c688a50b5e00243a483cf0496147c2b786c30dc217040ea8f6f099a082c49140ef80520024295818d114a072c1e740579266257c00483cf12b603bc1ad836302520d3c0b181e9055a101412483ef1d5a015c4a840ef8a36257c00482150d4e1af41e7856f04923ab4014818d0496229205ec4550179022e17c82dc80d715c477e4029909a01ac1978915005227fc08a85c300d60cbc48a80ef022901ae014832f00d627f4304818d066a27fc13d8201140227b44ec817d13e901ae0c6852b00521c0450180090e920cbc48a88bb040a09cc04484430aee0dbc03540298e92081c5018029206627344ff855d0b5e170436e86890252022c10889ec8117081c5018029206627344ff855d03ce04a400e8915030a1f1428580a91252099c2ba8029025227341ad835d13b21f4c045420793fe273417281e7109a099c2ba8029139a01a4111890f040e2dd20f3c1e9003a245415e82d304ce15d401481e720c615148178045084d0af617082bd139a27fc172c56110990af601481290f8a03e413389cd057a0b94426890f1f0d0b96133857d05a722ec0f6884c857b00a415e810c8053099c0148a0305a607a414a42d3803a24540148a03139a21342b482d30e9227fc2d785c10dbe18fc13382c701e63dcc3e242e1803a2452014c70100510b4e1698a03139a12dc77c89ec85a713344e6426784ce280c4e684cd003a27f40dc8563122a09cc0c688ba84e71d241db86df0b8216bc4ff426793fa1c041334269831a081208aca030abe25cc13488bb1bb2190c35c86ef140103be4b982f9042e16dc80b89ed023e0b9432580ef022a00a64b989ff04e627f477c89ed023e213410b855b05a6135480a8029025e1802169c9ed13fe25cc4e6839105cd09ce4ff89730aea37a477c89cd036227b41c8884d0452128a133c1b91406099c391891484cf25cc42681b91406405c17c8273139a159c13342738b8637a44f6840b0251099e4268973213a2802111c9ff109a27b42ba89cd121e0e841394207825207a42e18dd50b8a273425380730e92088c187891501ee2ccc1ae820713b1088e2e189cd109a01a4039897313fe088c5864207909a01a44ff8561040e0c3c4b982231661081e094891501ee2cec08680470506079c6d540e783e2081a014c91511760f6c06f4003899e13542d5802901ce2b14555800312ae0b4c3fc83df135e1d2418380d3159e222c08888ed058227ea073c30d01ce111c6cc850912b9039e0f184d5000616ac073850901a60c12073c0e703cb16240c7c5090c15039e26a80030aee15d402b85830246115c2d5833d036e039a014ce790051040e7c987328053138c26784d50052040c0c781e513862afc3a4845302a60444183889b141a16d447e9031054a18f432385d70682146439b8ade831f13540c781e580060f3a0c7c2fb09c6133c26a8abf0e660f7c345880b0c7e1a4c50a85d11a8a02d40f988fc820700a426a8ada8053133c26a802914de2acc61784d50a32147439b8ad48053133c26a80290006253c271818f13520a8c8018111025a147c725844b099e) (q (ReplayFast.packedGroup 6 0x3460688162819f064406940678622019a066c2170ac2039c0f883d2818f03dc5cd40bd97a208cc1218d52815b0f3c0f88ade812b096441a408f81f2021e3b182c680f3173c03c40398222173c557401b90ea2114418878d0072048200ac17902ee005400d40718ab632b2037c57503d23e9c29385451baa089412a814107ba243a02ac5a9127e06542ba829b1cf606dc36d8588809713bc49f404981ee04a2022c14d1b42075a020c5cf006b06e4295825d065e1d2402b800903e60edc36f80330026081404484c5099a07ec094403380121d242e08b690b163c4a013c7eb0cf22512011c4a7021608ea010c15d00ad004677c801100420b44385401b856e008c192401784562462008c29b1bd20cbc00b837506e6390401085d1062a00441d340179472005c2fa801b0d6e0a6c51c8017059e0ce200dc4cf1baa0a6c010801b1fe1005e14d87310b9617d47208a3908aa133c62f85ab0502066404a80a503be0a6400b4021804216ac022808f004e00cc22a81dd00960cbc1044033947217d4578832f0685009e00e8021011e011422a85ab004a00d2010c021099e3904047804508aa16ac57880271eea01bc7b085cb010d009e2d58021008a11540478af106320d0c05e8ecf0cd1008630880450042023c22a85ab0af200cc8438b65005a2bc43b48087004e0064825828702ee24fc1104033811e01142d583bf15e1009e010808f008a11542d58af1077e421c24380270b9639440434027808a2bc4010808f08aa16ac84384870762172c0388019010d00862bc8021008a2bc401385ab0d3e1b12013c045004216ac34f80328043023c02284550b56049402080490db20e0c0138ecf04fe007401040419ca611542d580410c22005e00b80548083394c0938125015a391c084804116320a02056c2eb020224fc1cc8c5e811f023c2be80ad024a05442a240ad808a2bc424f8859015a11e43a340ad9eba023e0228af10a7214945ea808f16ca0b5c070870f03b5023e047849f008a2bc4313885908f61d1a047c04515e2149c292828b020900860108108810f14a401a8017802e07f2022ce7b05660ac405680870096011412d871904f1021e05680c7010e023c6cc40c7856202b422a85ab018e011c38c81a2818f02b42d08b5d08aa121c38c85cb018d02b638580ad066e15e4063c2b305620aa422a85ab044205ca056c57d056a0acc834802680e33d1c063807080df0d9c51c4021824a0ad401088be807b14140be849f00de15d419a80cd019e030c08e8131000e03241ad85a90e923e9c2cf8dbf065202b475687011e760bc40e7803c815b3be40a880ad1046049423e821282630cbc0258ded1ce205441c0411d8b5204743a381f7164a14e413582b104b503360cf8e9e80df142c30580ab00de3a7a055c2251d96161a037c49f01563ab424f81d5066a033406180cf019215d419785a903ce141417a84a1093a04940de82190a8a01bc292861b00560684745813083cf168410c40ab866a030c06785751daa2d7c08e824f03fe096c158893f05de0bd41cc80aa83ab127c378839f0a4a08620e7cc21093e02c20e6c1c70679072e6c28d4904722eca0d4c961038a0e3a0d3c7a7125a2ba4480419d84de0674588823917fd067612082c4832f06ec84b41898b4e3eb20c2c3df103905be1ef8fe1025105b611387b901ee1e8a0b5c1c50de505960f883630586190c32286ad0399048e261836882331bd414141039ea203dc5a940db848e0e72031d05b079d004e0098165094e2c6c0cb810306e61cdc0318525045a04e2009c16b0372036c244832f1ede1d2408c8013054a3c8c0f8875e823324fc0df811881b705942dd823b094e317c1b98197094e317c74b816f0246036c1ad80ed02d6122479a87490d62191c19786071ede05b4704801282df129c2dd81650c9a08ea0b2c5bb01610576704802882b30d8c08941558ab6069a0a6c1a91bf605d20a0cd35046208bc5c5413d8462152c11c8b6e825f050409d8b7718322d9a096c0691109045e2e78028822b146c06f81f10ab63c4a087c1f1058e04f40c48644809f0074380804f0795040e3a5800681d30c0c07a80f70ef503962268db50a3e1a147f540cb8e46032c6f4870101ca21144188f5310e90396065860914821c040728825105208041e7882d07de040a072c0cb0c121c0424580e501d233cc7b2820102a620da074c0cb1ea603963048a411bd21c0441e886510ee080428f8fd510dd032e24585750e0206c400e802b0b8a1c5426c8e5301d2045c1c881150e0200742e285751ca6045c072868d0d4203a401584a7019620ec3be8439038a145a065c02b0e02007424585c50aea394c08b839101d2243c38a81b107be047c17f8783169210e41e28cc319721b3408780cb1849045e3c6884507be20c2072c701003a17142ba8e5301d2129c07241158ef6209441481c5023e10e464086cd198503a61488b6d009e39c46d340e58aea1c042d380e51076211c28f8c2f211e20fa072c02b072216d408f849481b3260c09640c181d21c3a056c37302a900ce22f816480632d8c1e0402b803a209c01882850066212c3a480ad00563dcc01640ad9eca2152019c85b006620e40188285003a209c015802d1ea621545ea819080671c0416f4031866a17fc015c2df1baa0b7c2e284a7005a007441387490f02) (ReplayFast.packedGroup 6 0x10c006800f0aea0cbc1d281b11a362c3c26b83a50e920c546b68d6b0912046c24485610221010e01b832f0aea227400785a90db20cd40528609053e162405d80c31b6641dc28280cb126900de01f800f0aea0cbc2d485451bda00dc074810b0152010c1d2839f076211142828934808715d419785450a7a02a407480371ce21ddc02185a90b3e011c01f88ff024a182c3048589017600ac366874900be1f543eb87c30f4a0b043cb40e9806e15d42a2832f0a7a39c43bb80430b52167c023850b0152032e7b381c9128500de2ba8545065e14f47388777008637b401b821d088a02a410e81bb0a2100de19785750a8a37b41d1803f001e042401b406d9b4a188201bc0cb0aea1514197853d1ce21ddc02185a90b3e011c074806d006e41444a140378196003c01b40e981960cbc2ba889d0a8a39dc190853d209e39c43bb80430b52167c0238ded007e23fc006800f0596111c2cb8107037607040d0858501d60684295805f0e0e0eec0ba80e90b7615ac00040eb82660aba065c32f0aea15146f6853d074639c43bb80430b52167c023851903d200fc47f800d001e03ac7b381090196111c10040cb85aa1b34142802b00be1ed43ea80cb0f4903ae0c78e9e81971d2410b80798b6a0a8c6a286430c7a1ae4324848e807f15d403c803f1b2a36c474f40ab80ae2b6c47a831b0051026e1978e71020901e619785a90a8a14f42cf8b9c801b15d419788ff113a062c006857501520a7c2c480bb0d9a0cf201ec129019621b2007c00f06f215d4729837d007a01e40928ef91e96095c2828335053e1624064809b0b5200d41948007028a21ac428889b10460fac3c840798aea424403c4099842620344078779030a206203cc00f0aea00f41b6837d0b5214340e080351f4e149c075847f0b9901b638c86cd0b1100f623b8b26801f15d42d4908f0aea0cbc2d4800f08aa00f42a281dd16b5011e0238034807b0cbc1ac800f066a02940368609053e25ac0078e8b09a200f419a8609053e0b4419f406d8fa636e2007c5751ca60cbc1ac807900da003c0fa407980f21614032407980f204e45094079815615d4729800b013214340e0832f06b2369403c870f0b520e8407e86e71ce237b429e83b10b3e186c13081750f9210dc50c40fd8aea0bb203cc12502a500d61978ef4806701e4488811680473a0c07e40098b9e00243a48023002609b42e040238a161d4401e8131031a04c408b85cf065e015c1528505006a00242dd874903a6339c15f86450d0a03fc27e8e410046244401985af15a103fe19780570252113c07b872701fe11b2098c2b1064610a44e98166824f1dd40a7404190a2213c0208810824b373428281910a1600560bb8d81002903361b181f10e9205942c985950a6a2fcc0bd40a1819a01841d2832f0a56375410281ef024a02840dd8eb3067a0e942c28d291a5a33441d98b74814302a414f85c501760334050850c819b033414d842d017504962b38559111104261d281e0819b01841d283ca81833ec4060835f14c903067618fb1159502ee2bb885c814301841978ef901420d840f7852b040a375417b84a7074a0dfc1fc8d271a4a159c79b806281433754030886f0e9201a405d8311093a028205dc86f065e24ec0308995019a2a2a045c7491e6d018605d8061005a0cbc07c85770af204242e18de90116254c5528a891fc21c044d6408b8b8637a42e282f701160cbc0f780c081170cbc0a9808a818337a42e1832f0182251c49d8057024224c2060cde90b8a0bdc2e1870102a60302084cac9065e255c2bc88ed03e615dc5338acf02122a3c1b186a301ee3312084c32f12ae15e447681f3159e172c0848f750e6203b41ad87491a7104262868109022104867ef83ae8217029419a40f98176018401680f9159204440858589088e02a4084c32f12ae222c3a481f100e21a9c35886b30c8e050c7018109135d04760dd833c82170a3c3058111065e255c445874903e2156c03886b10c4a191c1228e03059a042621489fa820301c444540f9865e17142e18dd51bd20bdc380815306a208a404580c112a6251c483882d02aa2552060c0f902122a245458995018221ba07cc99f154a21ec55380c1854607c4396408b879e2aa45468f6513f1018606080610c1203e405481c706760bdc7b981cd065e0cd447f828f01ce095c08087010e2a022c489894712aa241c45183cf105a092c1f3408b821604244cf88df13d621ec0458aa8821721bc46b8a8d05ba2782084cfe11eca25c2080c957155627ec7b28a8e81f30cbc304833504f602646d280f91bd22b1447687f914ce196c0408003038a2ff207cc32f04f600da073c609066a054a060c5a9065e28fc4908749147600ac0278a3d118a0b044e581910182373205dc0bb0e75015602a818c817703e419784890c12039c3868f73000e07a4030819102020cd400987490175041623385a9046a2752080c5750b520cbc01e8235044a39c4390890a81cf03e42ba8609149e01840b18e77065e07a4244833500263b2c73887210e92242c19080bb81761b7c03c863f01cd01862ba86090e8e053c1c480610cf503e607c81b9020a0a6c0c681010af21d32082c5cf006903e63a485bb037200243a889d3069e142c07c84db14f602245838e4281f30cbc1344035958200d447340e79a8a2f92070c6f502ed))) (q (q (ReplayFast.packedGroup 6 0x1fd44d580f30e9204fc08f86450bba04b40ad403f874a018201ac043154900ce01985c9030500ce00385a70b5216b4019829b05e500ce14d85a70b5a067c2d485ab040a02c426d8afa805b010c01640058e9200cc2958005005a00d46ea84a706c20cbc1e7803f0ace1c043c787cf108d00fe6ea84a706c20cbc1e7803f0f1e383c087403f865e0f3c10f81e901c6093201ac52b005a0d84197800715b6202c59b83cf0e92226c056821e800b0cbc1e78007000a098c56d83a500662d5c01a889b065e1d241e7852b015a0b1c32286851bb614140304035865e001c3a483cf04c62afc5cb8086800b00cc19783cf1baa33cc25384d31c221c0401a8a6d014200143ff876b0fe10016151891b06c60d6c0b78ab103b2297403f85770886001201ac9b5108e269c0f8808680670cbc1e7800715421fa46ea8e110066134c541870102de266a019c1290a5600b41978749000e2a841e7870110ee266c06f8fbf02d5008e28d851f15bd0086011802100220492011c0150376008409285050e16008c2818747004b0cbc01a80e28047008438c8125002a0cbc09b8ff0804306ec01082b1024e008a010c015057206ec1978304802b0cbc6ea80250042134c26a82b9021a169c6ea81bb0a1a13c4380870b05723d346cc80bf032e0d4419b832f0086049c1028dcd063e052400a4021804a3754380870b06a20cdc0dd85a7065e1b34582803f09a2143415c84f109ee366406d807b017e13d4021812701ae00cc010831f052e005201fcd1b029e0492012c0431baa009475986cd005a2c141d88dd50b4e0cbc2fe837f165e134423a8067057500ce2e2870100420cdc1148b050291009619785c51baa134c03381bb0e3208a426a8025006600fc6d08119071a1d4437c403f8e3206ec01f4033804a375426980670e3208a40dd803303d200fe0a480c5015100ce1978dd5094e134c26a85c505ee00fc0128067045206ec02283cf008e0124019892f120a156c0ac4049865e04843a881a6808f0cbc4a08903024e080a022c1bb008a011c024851d0206279482b812711b501264df8f531539011e28d855b1d561a9c35786b10d661a143238fbd0e7a25b2022c0330a36156c03886a70d621acc3238fbd1c0625ba01fc0570252011c07b8ab114b22ab47008dd2804b375426980670e3213541a881bb065e049c05487510d9e095c10280c5021a026200ac2790131002650481f31231001e0048039000d002600f80078372005415c8009007e00543a48007065e0cf43f0850b037e024404486f50bca03ec036400980121b7c31f80150e920cbc012403f80121b7c31f8749002a0cbc01f80258322009201fc4ff0b561d2400380110ba614346d28089037e09dc0d24015802a0cbc3a481b90012063436f863f004b173c4b080571c0600a200ac025000e373400a8f5f004b009428586ff067a001c19a80bf01a20cbc38585bb006b03840a54025800e0a6c0324021865e42dc012839f082e035a009c32f026a0ff2003c32f000e142400981e3031e064c05d8162802700d40b181e909121414010832f0026173c02b802904da1d244884035861a00842848035065e141400985bb013a043426d804915e500d62bb80a91d6a37f401f40218a0a16ec1978b030e15001e01a85bb065e001c01084fb0e1a2f4c0b481cf091201f42f2850509b604ac0224021806a16ec010850509b500861978035021a16ec0268051009e1d2462e83150012012c010404f806a00e402740518b761414058404f865e0122026c035065e1d1c02480350b76073c3a3800703d20cbc2e780ef02520c24163858d0c8e1ba424485c08093173c02480ee800f16a400384f90d9500d614a84571c9213dc3a385a90069008636f863f0b9e0082023c1291eca00a2021c039003d00ee2da803a807f0a74855403d898e12ec5474039806e0cbc05b4033806600e201bc055001900ce4408037050a00cc55a856700d2019c4d282290e2a021402c4033806600de197894b1baa019c4d284d5150203dc3a48881094e169c5368f0d154e190c35f8abb04a62ad4066803714b627c463c8f0111c500de197894b019a296c02881528067013c00fc03706b600fc1978575113a23fc006800f0b52010c02380330b8a37540c48d1b0db20bdc25383d904f618241bb83511d3e025c054818f037e029c14785cd0356017c12b80f90136140c0bf81a101da007c01e84af0cbe1a1c03186470301007e7d38519009a007c4ef89e7185e275a00fc01f1506235416e8938803f114c00f83cf188224b200fc01f11560b8c4cd404d833a061c0578fa70a32113c026865f0cfa1a1c6eb86890c8e139c010807900ba066c397808300dd01e60a38733131e30bc4df405d809a19f4227805d00f204f40974079915a35bc450405d809a19f4344844f1f4a1ccc2da843b0926152c09d812f00ba07445bb40338066003c02184da80bf039c0b88dcc806700ac2ba8749006e010c197827b1c32003406c835b007e227447f800f0bd2017c22480790912001c0f48e77064200ca03cc1111106212443c889b01ca20d202fc749065e017c24481110162072c2a58b830b0a02f202fc0b1062a35b2015c00f065e011c021803f11fe00342ba81b1050a00ac58784d70e92072c02f82d11ad9017e3a48489022224ac46689870a96151c0f68078808f) (ReplayFast.packedGroup 6 0xb41d0837f03c1004650f80b90aee172c010803c801717a4051802c8007000c0088dd5002613446d28de9074200b40058075067a16141d884790071004e00a80031baa004c22184450615004e0018dd5002a17140088013002e15dc17b804d0e1e08a4021832f0b12053c38c829f0056182c19a81c109b2006c20f809300320b2a00dc10d094e10941ad8e6f003600740b686f904be156c089401b821a003400d8175086e0e3c3c787851fb21e2a00ec205030e09940d48b2b0472311200bcdfb1be2396c2124015802a005c0014015800600546ea829f0615005600180151baa004400e80a5037e10b400b85830b0a00ac28180d50006170c197801f005e0f9402382ca803f170c021832f00920c0461d82ca803b000c00885c30a1900460018011031e005e00a833c802313e400e400583e6380c32186bf1e01000e50f8003065e01b4007851f000a017402f802700d616dc153804d004a39e465e8edf0ade005c36185050d3211340324005801e000c73c806d0a3e000c1978005006621a4026815700e61d24171400580061d24002805100aa00ec0268057065e01c4030876b0e4e00c4282800c800b1d2403680050582013a002c06d022a007c000400380da0cbc001806300b601dc0298a1f1a9a0b04007400380860cbc0018a1f0655000e000806d0a36008c32186ad0d7e3aac29a855b0aca0d6c1b180330022000c62f8a1f001a21a4778800480470004007806d004601642ad807e80b3016403fc0330e92380a02cc749213a380c027402380da146c197802300ba156c0d6404588b60112003c05900660a240ab4001800e000203ec007046d0026003800880f3001c0554077800e09c2039c0070129005e003801680e3001c128406f800e0cb2036c007022101ae0038f7e80d3001c6f14067800e27ca032c007129d018e003893680c3001c3d0405f800e246202ec00712190166003889280af001c46e4055800e23d2029c00713b9014600388bc809f001c4bb404b800e27a201fc0070e8100ee00388b2806b001c3e34033800e2142018c00711c9009e00388a6804b001c3d94023800e20d2008c00710f1003e0218005800e0cbc44d80ad0e9200041e7800f000a00445068e030c861ab403881108023001c19783cf001e39e401081111cf6045401f89c2801f001c1a78aa1000e2b6c3a4832f079e274c50682a51dde102c0068505157d0006000832f15be003c50487490222258c47b82c1112d003e0198001806a0a6c000833d004213e40078da4800306344de832f12c6282401a8adf001e2ae4088851f00022a6c01d80e30c7a07a43a48d44800313dc000400f8a0a00060068001004a00ca000c32f12c62b7c50482a5000215dc026880702c20444011800f15720cd414f8edf011a23da007c453001e370a000c111065e258c50482a509c6008c0008ab9016a114c007c5b51ba100060118a0915be29cc3d884e9089e058454d880700222edc50482db00022ae4007860f0e920bf42e5802702be069410781af04ea3cea013c32f12c60bcc5c0400f94e62b7c007806b0019000656a80271ca60002013c60f066a182c79d40019536000440380f5038a00c4197803312c61d245048f650096009a000c001009b140400e400180622a6c19789630e9203dc0008bb7141219dc7b2800d0097141455c400195360cbc4b188f701ee29cc403810d01020714000823f19e20bcc6194025924e0a6c04f8e7b023a008402680248067012c0da40138066004a026c03318f1012e01980ce809300cc06e4047806610c2022c033055500fe01980d2807b00cc03b403980660e5201ac0331d3500ae01985cc804f0034003832f0e92009c33b86910f65000e0038002803b00cc71f400f80663d9a006c749005600fc016800d1baa003c268801d0072010c01a8a89009e048c4a9403581420032007c033001a02840078039007e375426c84ff00a60074016804300963a6c027803512a62a6403488e9040a047c0f68b3e805700ac00680a10086298a01cc701001b001c01c800d15920cbc4ab81f1111500e60068ac900c200e41978957001e17445628a8f007a022a01cc749065e255c0068ac911da07cc015800f032227ec701864300c21ab4060400d8072003c0c8811113f600ac5628a67001e01847b9832f001a00f45478957135e2b3c1ae82a50b6e147c7d180f1155500ae0198e43001f003c003802a801f1c04007402b808a00ac0c6800e808b00ac3fc832f12ae003c49f815f0e9200e473d8ac91116070c0f8821a805700cc00780cf001e27ec0158037159100ae08888ed065e255c3a481f31c06190c3568100801f001c0078047008a26bc564802b0af22b244458acf213a159c07c402b808a23b44d781f30e92222c6a286430d5a01842b38f09159d003e0238007001e011401c8a4f0055003e0228ac5135e0a8c3fc8a67001e2a3c030835d007a1d2448d400f8072003a023c32f0b7a0116022804701420cbc02680a10092012e02188868093375405084d1007e00b42538049065e1d24059816b0c0a18fc0638f0d1329011e05080431581011601f802d1baa129c1978047008a0284025804f808626b2025c32f0142012c026c04312a5012e05083df0093010c3fb4047807e00b41978947133e2a8c3f6813f038a03cc3a486450bba1bcc43d404580e6)) (q (ReplayFast.packedGroup 3 0x67c50f8015051e0014000800f065e004402f802706560b22002c0110e920004007800b001a005c000832f000a00a4028804b006a019c004808e800b001402b872700c1005e00580690022003c006874900fa01341978d4d00a600140314015943e00541978011051e002c0068749069e1c642c28205065601e40098d2d0a2a33ba009c00100da156c460804102c201ba005c01104020294009860b0015004e01b80028017004400580030402029405d804509ee115c197834f00f60ba2005c201014a182c2828013002a08042c084db1c1a002a00ac0110e02000a009c011000600dc28281e50a121f4c2cb80a90192) (ReplayFast.packedGroup 2 0x880030e02002400880030e92010c50f82570002003c19780050016003416c89c7040a0cac009870f000e347c66c8d231e46101468c866f036638d40e883f1007e19741498ecc801300144e3832f143e0044035805f04ae010c005800d0e921c3c012816100263392002c011000600dc00880030e02))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25527 : (runProg 6 (evenMask 217) (s25527,get4 s25527 0) p25527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h64 h69 h76 h84 h94 h95 h96 h112 h116 h120 h123 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u103 := (R u119 (R u111 (R u71 Z2023 71) 111) 119)
  have u47 := (R u111 Z2401 111)
  have u55 := (R u119 Z2825 119)
  have u117 := (R u127 (R u120 (R u119 Z2853 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2856 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2860 119) 120) 127)
  have good : Claims4 f s25527 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5040 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z910,(R (R Z5568 u112 112) u117 117),Z910,Z910⟩,⟨Z1925,Z6955,Z1925,Z1925⟩,Z3425⟩,⟨⟨Z267,(R (R Z5160 u84 84) u115 115),Z267,Z267⟩,⟨(R Z1128 u94 94),(R Z5756 u115 115),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2183,Z7195,Z2183,Z2183⟩,Z3710⟩,⟨⟨Z483,Z5316,Z483,Z483⟩,⟨Z1403,(R Z6622 u116 116),Z1403,Z1403⟩,⟨(R u126 Z2394 126),(R Z7472 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R Z4126 u84 84)⟩,⟨⟨Z653,(R Z5447 u112 112),Z653,Z653⟩,⟨Z1760,Z6813,Z1760,Z1760⟩,⟨(R u120 (R u119 Z2907 119) 120),Z7823,(R u120 (R u119 Z2907 119) 120),(R u120 (R u119 Z2907 119) 120)⟩,(R Z4909 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5069 u84 84) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,(R Z5665 u112 112),Z942,Z942⟩,⟨Z1969,Z7042,Z1969,Z1969⟩,Z3509⟩,⟨⟨(R u7 Z317 7),Z5199,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,(R Z5784 u117 117),Z1235,Z1235⟩,⟨(R u111 Z2228 111),(R Z7225 u116 116),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3760⟩,⟨⟨Z519,Z5355,Z519,Z519⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z6727,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u57 Z2521 57),(R Z7529 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z4258⟩,⟨⟨(R Z699 u94 94),(R Z5474 u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1816 u103 103) u115 115),(R Z6849 u95 95),(R (R Z1816 u103 103) u115 115),(R (R Z1816 u103 103) u115 115)⟩,(R u121 Z2962 121),Z4935⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5095 u84 84) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z986,(R Z5687 u112 112),Z986,Z986⟩,⟨(R Z2055 u56 56),Z7078,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3566⟩,⟨⟨(R u71 Z363 71),Z5248,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5817 u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2256,(R Z7270 u116 116),Z2256,Z2256⟩,Z3803⟩,⟨⟨(R u12 Z554 12),(R Z5377 u115 115),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u1 Z1663 1),Z6751,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2610 u116 116),Z7593,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4413⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5501 u115 115),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1832,Z6884,Z1832,Z1832⟩,(R Z3095 u58 58),Z4964⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z5134 u84 84) u117 117),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1079,(R Z5725 u112 112),Z1079,Z1079⟩,⟨(R u121 Z2125 121),(R (R Z7143 u95 95) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3620⟩,⟨⟨(R u65 Z424 65),(R Z5278 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,(R (R Z5864 u115 115) u117 117),Z1358,Z1358⟩,⟨(R (R Z2294 u76 76) u112 112),Z7328,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3860⟩,⟨⟨Z609,(R Z5404 u117 117),Z609,Z609⟩,⟨Z1726,Z6788,Z1726,Z1726⟩,⟨Z2676,(R Z7683 u116 116),Z2676,Z2676⟩,Z4614⟩,⟨⟨(R u65 Z851 65),Z5543,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1865 u116 116),Z6904,(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z3341,Z5013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5049 u115 115),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z914 u84 84),Z5575,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6965,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3439⟩,⟨⟨Z287,(R (R Z5167 u84 84) u115 115),Z287,Z287⟩,⟨(R u7 Z1141 7),Z5762,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2188,Z7203,Z2188,Z2188⟩,Z3716⟩,⟨⟨(R Z487 u76 76),(R Z5320 u112 112),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u12 Z1410 12),Z6713,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u127 (R u111 Z2443 111) 127),Z7490,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,(R Z4143 u84 84)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5454,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1764,Z6825,Z1764,Z1764⟩,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R Z4914 u84 84) u112 112)⟩⟩,⟨⟨⟨Z35,(R Z5077 u84 84),Z35,Z35⟩,⟨(R (R (R Z968 u84 84) u87 87) u115 115),Z5670,(R (R (R Z968 u84 84) u87 87) u115 115),(R (R (R Z968 u84 84) u87 87) u115 115)⟩,⟨Z1974,(R Z7051 u116 116),Z1974,Z1974⟩,Z3524⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u87 87) u103 103),Z5210,(R (R (R u71 (R Z333 u69 69) 71) u87 87) u103 103),(R (R (R u71 (R Z333 u69 69) 71) u87 87) u103 103)⟩,⟨(R u121 Z1265 121),(R Z5792 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2243,Z7244,Z2243,Z2243⟩,Z3776⟩,⟨⟨(R Z540 u76 76),(R Z5359 u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1499 u95 95) u125 125),Z6733,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R (R Z2556 u115 115) u117 117),(R Z7550 u116 116),(R (R Z2556 u115 115) u117 117),(R (R Z2556 u115 115) u117 117)⟩,(R Z4286 u112 112)⟩,⟨⟨(R Z704 u94 94),Z5479,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1820,Z6857,Z1820,Z1820⟩,(R u126 (R u121 Z2996 121) 126),Z4944⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5100 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R Z5693 u115 115),Z1023,Z1023⟩,⟨(R (R Z2078 u103 103) u112 112),Z7084,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,Z3572⟩,⟨⟨(R u71 Z367 71),Z5252,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1316,Z5826,Z1316,Z1316⟩,⟨(R u12 Z2260 12),Z7278,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3809⟩,⟨⟨(R u12 Z558 12),(R Z5383 u112 112),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u65 Z1689 65),Z6757,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2617,Z7614,Z2617,Z2617⟩,(R Z4486 u112 112)⟩,⟨⟨(R u96 Z798 96),Z5523,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1836,Z6888,Z1836,Z1836⟩,(R u126 Z3204 126),Z4991⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5142 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5732 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2138,(R Z7150 u116 116),Z2138,Z2138⟩,Z3642⟩,⟨⟨(R u65 Z431 65),Z5286,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1370,Z6014,Z1370,Z1370⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z7393 u116 116),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3864⟩,⟨⟨Z629,(R Z5413 u117 117),Z629,Z629⟩,⟨Z1741,Z6794,Z1741,Z1741⟩,⟨Z2686,(R Z7737 u95 95),Z2686,Z2686⟩,(R Z4650 u112 112)⟩,⟨⟨Z864,Z5549,Z864,Z864⟩,⟨(R Z1869 u116 116),Z6911,(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z3357,(R Z5017 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5059 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z921,Z5654,Z921,Z921⟩,⟨Z1955,Z6978,Z1955,Z1955⟩,Z3455⟩,⟨⟨Z293,(R (R (R Z5174 u84 84) u112 112) u117 117),Z293,Z293⟩,⟨Z1183,(R Z5768 u112 112),Z1183,Z1183⟩,⟨(R Z2210 u47 47),(R Z7213 u116 116),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3733⟩,⟨⟨Z491,Z5330,Z491,Z491⟩,⟨(R u96 Z1427 96),Z6717,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2472,Z7497,Z2472,Z2472⟩,(R Z4166 u84 84)⟩,⟨⟨Z679,Z5462,Z679,Z679⟩,⟨Z1773,Z6834,Z1773,Z1773⟩,(R u57 Z2945 57),(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5083 u84 84) u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z974,(R Z5675 u115 115),Z974,Z974⟩,⟨(R u7 Z1984 7),Z7064,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3531⟩,⟨⟨(R u7 Z338 7),(R Z5215 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1274 121),(R (R Z5798 u112 112) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2248,Z7253,Z2248,Z2248⟩,Z3783⟩,⟨⟨Z545,Z5365,Z545,Z545⟩,⟨(R (R Z1577 u32 32) u63 63),Z6738,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7568,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z4322⟩,⟨⟨(R u7 Z716 7),(R Z5488 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1824,Z6864,Z1824,Z1824⟩,(R u57 Z3021 57),(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5113 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,(R Z5700 u115 115),Z1054,Z1054⟩,⟨(R u57 Z2091 57),Z7100,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3591⟩,⟨⟨Z386,(R Z5261 u112 112),Z386,Z386⟩,⟨(R Z1336 u94 94),(R (R Z5838 u112 112) u115 115),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2271,Z7293,Z2271,Z2271⟩,Z3835⟩,⟨⟨(R u12 Z563 12),(R Z5390 u112 112),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u65 Z1698 65),Z6764,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2637,(R Z7625 u116 116),Z2637,Z2637⟩,Z4546⟩,⟨⟨(R u1 Z828 1),(R Z5527 u115 115),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1846,(R Z6892 u95 95),Z1846,Z1846⟩,Z3317,(R Z4995 u112 112)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5150 u84 84) u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1114,(R Z5738 u115 115),Z1114,Z1114⟩,⟨(R (R Z2162 u46 46) u58 58),Z7158,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3658⟩,⟨⟨Z447,(R (R Z5293 u112 112) u115 115),Z447,Z447⟩,⟨(R Z1391 u123 123),Z6138,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u111 Z2334 111),Z7412,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3881⟩,⟨⟨Z641,Z5423,Z641,Z641⟩,⟨Z1750,Z6801,Z1750,Z1750⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z7772 u95 95),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,(R Z4674 u115 115)⟩,⟨⟨Z879,(R Z5554 u115 115),Z879,Z879⟩,⟨Z1885,Z6925,Z1885,Z1885⟩,Z3378,(R Z5025 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5064 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,(R Z5658 u115 115),Z932,Z932⟩,⟨Z1963,Z6997,Z1963,Z1963⟩,Z3498⟩,⟨⟨(R Z297 u69 69),(R (R Z5185 u84 84) u115 115),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1222 96),(R Z5774 u115 115),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2217,(R Z7218 u95 95),Z2217,Z2217⟩,Z3739⟩,⟨⟨(R u12 Z497 12),Z5338,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1458,Z6723,Z1458,Z1458⟩,⟨Z2507,(R Z7510 u116 116),Z2507,Z2507⟩,Z4214⟩,⟨⟨Z689,(R Z5468 u115 115),Z689,Z689⟩,⟨Z1789,Z6841,Z1789,Z1789⟩,(R u121 Z2951 121),Z4927⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5090 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,Z5681,Z980,Z980⟩,⟨Z2041,Z7072,Z2041,Z2041⟩,Z3548⟩,⟨⟨(R u7 Z343 7),Z5225,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),Z5805,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2252 12),Z7265,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3789⟩,⟨⟨(R u12 Z550 12),Z5373,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),Z6744,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128)⟩,⟨Z2596,Z7583,Z2596,Z2596⟩,(R Z4350 u115 115)⟩,⟨⟨(R u71 Z736 71),(R Z5494 u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1828,(R Z6872 u116 116),Z1828,Z1828⟩,(R u57 Z3034 57),Z4956⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5130 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5718 u112 112),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u121 Z2117 121),Z7124,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3596⟩,⟨⟨(R u65 Z415 65),(R Z5270 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,(R (R Z5845 u112 112) u115 115),Z1341,Z1341⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z7318 u116 116),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3841⟩,⟨⟨(R u12 Z569 12),(R Z5397 u112 112),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u65 Z1704 65),Z6782,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2669,Z7644,Z2669,Z2669⟩,(R Z4570 u115 115)⟩,⟨⟨(R u65 Z843 65),(R Z5535 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1855,Z6896,Z1855,Z1855⟩,Z3322,Z5000⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5155 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5748 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2173,Z7175,Z2173,Z2173⟩,Z3691⟩,⟨⟨Z459,(R (R Z5303 u115 115) u117 117),Z459,Z459⟩,⟨Z1396,Z6202,Z1396,Z1396⟩,⟨(R u126 Z2382 126),Z7449,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z4082⟩,⟨⟨(R Z649 u69 69),Z5443,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1755,Z6807,Z1755,Z1755⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7801 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4904 u84 84)⟩,⟨⟨Z899,(R Z5562 u117 117),Z899,Z899⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6934,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,Z3386,Z5034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5042 u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z911 u84 84),(R Z5570 u112 112),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1928,(R Z6957 u116 116),Z1928,Z1928⟩,Z3428⟩,⟨⟨Z268,(R Z5163 u84 84),Z268,Z268⟩,⟨(R u7 Z1132 7),(R Z5757 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2185,Z7198,Z2185,Z2185⟩,Z3712⟩,⟨⟨Z484,Z5317,Z484,Z484⟩,⟨(R u12 Z1404 12),Z6638,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R Z2396 u112 112),(R Z7481 u116 116),(R Z2396 u112 112),(R Z2396 u112 112)⟩,(R Z4130 u84 84)⟩,⟨⟨Z654,Z5448,Z654,Z654⟩,⟨Z1761,Z6814,Z1761,Z1761⟩,⟨(R u120 (R u119 Z2908 119) 120),(R Z7825 u116 116),(R u120 (R u119 Z2908 119) 120),(R u120 (R u119 Z2908 119) 120)⟩,(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5071 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z5666,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1971,Z7043,Z1971,Z1971⟩,Z3512⟩,⟨⟨(R u71 Z319 71),Z5200,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1239 57),(R Z5789 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2233 111),Z7227,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3762⟩,⟨⟨Z531,(R Z5356 u112 112),Z531,Z531⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z6729 u116 116),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R u57 Z2522 57),(R (R Z7537 u95 95) u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z4266⟩,⟨⟨(R Z701 u94 94),Z5475,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1817 u103 103) u115 115),(R Z6852 u95 95),(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,(R u121 Z2963 121),Z4937⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5096 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,(R (R Z5688 u112 112) u115 115),Z989,Z989⟩,⟨(R u120 Z2068 120),(R Z7080 u116 116),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3568⟩,⟨⟨(R u71 Z364 71),Z5249,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1312 u58 58),(R (R Z5818 u112 112) u115 115),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u12 Z2257 12),Z7273,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3805⟩,⟨⟨(R u12 Z555 12),(R Z5378 u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u1 Z1666 1),Z6753,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,(R Z7601 u95 95),Z2611,Z2611⟩,Z4414⟩,⟨⟨Z758,(R Z5504 u117 117),Z758,Z758⟩,⟨Z1833,Z6885,Z1833,Z1833⟩,(R (R (R Z3118 u116 116) u123 123) u128 128),Z4967⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z5136 u84 84),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1082,Z5726,Z1082,Z1082⟩,⟨(R u121 Z2126 121),Z7146,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3632⟩,⟨⟨(R u65 Z427 65),(R Z5280 u115 115),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1363,Z5962,Z1363,Z1363⟩,⟨Z2295,Z7337,Z2295,Z2295⟩,Z3861⟩,⟨⟨Z620,Z5406,Z620,Z620⟩,⟨Z1729,Z6789,Z1729,Z1729⟩,⟨Z2680,Z7708,Z2680,Z2680⟩,(R Z4622 u112 112)⟩,⟨⟨(R u65 Z853 65),(R Z5544 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1866,Z6905,Z1866,Z1866⟩,Z3351,(R Z5014 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5052 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z915,(R Z5579 u115 115),Z915,Z915⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6969 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3447⟩,⟨⟨Z288,(R Z5170 u84 84),Z288,Z288⟩,⟨(R u7 Z1143 7),(R Z5763 u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,Z7204,Z2189,Z2189⟩,Z3718⟩,⟨⟨(R Z488 u76 76),(R Z5323 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u12 Z1414 12),Z6714,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u127 (R u111 Z2446 111) 127),Z7491,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,(R Z4150 u84 84)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5457 u112 112),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1765,(R Z6827 u116 116),Z1765,Z1765⟩,(R u57 Z2939 57),(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5078 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z969 u87 87) u115 115),Z5672,(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,⟨Z1975,Z7054,Z1975,Z1975⟩,Z3527⟩,⟨⟨Z334,Z5212,Z334,Z334⟩,⟨(R u121 Z1268 121),Z5794,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2244,(R Z7246 u116 116),Z2244,Z2244⟩,Z3778⟩,⟨⟨(R Z541 u76 76),Z5361,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1564,Z6734,Z1564,Z1564⟩,⟨Z2560,Z7557,Z2560,Z2560⟩,(R Z4294 u115 115)⟩,⟨⟨Z705,(R Z5481 u112 112),Z705,Z705⟩,⟨Z1821,Z6858,Z1821,Z1821⟩,(R u126 (R u121 Z2997 121) 126),(R Z4945 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5103 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,(R Z5694 u117 117),Z1032,Z1032⟩,⟨Z2083,Z7091,Z2083,Z2083⟩,Z3574⟩,⟨⟨(R u71 Z368 71),(R Z5254 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1317,(R (R Z5828 u115 115) u117 117),Z1317,Z1317⟩,⟨(R u12 Z2261 12),Z7283,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3823⟩,⟨⟨(R u12 Z560 12),(R Z5385 u115 115),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u65 Z1692 65),Z6759,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,(R Z7616 u116 116),Z2623,Z2623⟩,(R Z4494 u115 115)⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z5524,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1837,Z6889,Z1837,Z1837⟩,(R u126 Z3207 126),Z4992⟩⟩,⟨⟨⟨Z164,(R Z5146 u84 84),Z164,Z164⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5733 u112 112) u115 115),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7153,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3645⟩,⟨⟨Z436,(R Z5287 u115 115),Z436,Z436⟩,⟨Z1375,(R Z6022 u116 116),Z1375,Z1375⟩,⟨(R (R Z2320 u46 46) u61 61),Z7398,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3866⟩,⟨⟨Z632,Z5419,Z632,Z632⟩,⟨Z1744,Z6795,Z1744,Z1744⟩,⟨(R Z2692 u56 56),Z7750,(R Z2692 u56 56),(R Z2692 u56 56)⟩,(R (R Z4654 u112 112) u115 115)⟩,⟨⟨Z869,Z5551,Z869,Z869⟩,⟨(R Z1870 u116 116),Z6912,(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z3359,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5061 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,Z5655,Z922,Z922⟩,⟨Z1956,(R Z6980 u116 116),Z1956,Z1956⟩,Z3456⟩,⟨⟨(R Z294 u69 69),(R (R Z5176 u84 84) u112 112),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1194,(R (R Z5769 u112 112) u115 115),Z1194,Z1194⟩,⟨(R Z2212 u47 47),Z7215,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3735⟩,⟨⟨(R Z492 u76 76),Z5332,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u96 Z1433 96),Z6718,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u64 Z2473 64),(R Z7499 u116 116),(R u64 Z2473 64),(R u64 Z2473 64)⟩,(R (R Z4170 u84 84) u115 115)⟩,⟨⟨Z680,Z5464,Z680,Z680⟩,⟨Z1779,Z6835,Z1779,Z1779⟩,(R u57 Z2946 57),Z4921⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5084 u84 84) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z976,(R Z5676 u117 117),Z976,Z976⟩,⟨(R u7 Z1990 7),Z7068,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3534⟩,⟨⟨(R u7 Z340 7),Z5220,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5800 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2249 12),(R Z7255 u116 116),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3784⟩,⟨⟨(R u12 Z547 12),(R Z5366 u112 112),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z6739 u95 95),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R Z2584 u58 58),Z7572,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z4330⟩,⟨⟨(R u7 Z719 7),(R (R Z5489 u112 112) u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,Z6865,Z1825,Z1825⟩,(R u57 Z3022 57),Z4950⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5127 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5703 u117 117),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u57 Z2095 57),Z7103,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3593⟩,⟨⟨(R u1 Z389 1),Z5266,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1337 u94 94),(R (R Z5839 u112 112) u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2276,Z7294,Z2276,Z2276⟩,Z3837⟩,⟨⟨(R u12 Z564 12),Z5391,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1700 65),Z6772,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2638 u55 55),(R Z7628 u116 116),(R Z2638 u55 55),(R Z2638 u55 55)⟩,Z4554⟩,⟨⟨(R u1 Z830 1),(R Z5528 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1848,Z6893,Z1848,Z1848⟩,Z3318,Z4996⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5151 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1115,Z5741,Z1115,Z1115⟩,⟨Z2163,Z7159,Z2163,Z2163⟩,Z3675⟩,⟨⟨(R u12 Z452 12),(R (R Z5294 u112 112) u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1392 u95 95) u123 123),Z6154,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u111 Z2336 111),Z7418,(R u111 Z2336 111),(R u111 Z2336 111)⟩,(R Z3903 u84 84)⟩,⟨⟨Z644,(R Z5424 u112 112),Z644,Z644⟩,⟨Z1752,Z6802,Z1752,Z1752⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7792 u95 95) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4686⟩,⟨⟨Z882,Z5557,Z882,Z882⟩,⟨Z1902,Z6928,Z1902,Z1902⟩,Z3382,Z5027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5065 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z5661,Z935,Z935⟩,⟨Z1965,(R Z7020 u116 116),Z1965,Z1965⟩,Z3501⟩,⟨⟨(R Z298 u69 69),(R (R Z5188 u84 84) u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5777,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u111 Z2220 111),Z7221,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3741⟩,⟨⟨(R u12 Z499 12),Z5352,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1461,Z6724,Z1461,Z1461⟩,⟨(R u57 Z2509 57),Z7512,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4226 u112 112)⟩,⟨⟨Z691,(R Z5469 u117 117),Z691,Z691⟩,⟨Z1793,Z6843,Z1793,Z1793⟩,(R u121 Z2952 121),Z4929⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5091 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z982,(R Z5682 u115 115),Z982,Z982⟩,⟨Z2048,(R Z7073 u95 95),Z2048,Z2048⟩,Z3550⟩,⟨⟨(R u7 Z344 7),(R Z5228 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1282,(R (R Z5807 u115 115) u117 117),Z1282,Z1282⟩,⟨Z2253,Z7266,Z2253,Z2253⟩,Z3791⟩,⟨⟨(R u12 Z551 12),Z5374,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R Z6746 u116 116),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128)⟩,⟨Z2605,Z7584,Z2605,Z2605⟩,Z4362⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5495 u117 117),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1829,Z6874,Z1829,Z1829⟩,Z3071,(R Z4959 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5131 u84 84) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5720 u115 115),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u121 Z2119 121),(R Z7126 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3610⟩,⟨⟨(R u65 Z418 65),(R Z5272 u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1346,(R (R Z5848 u112 112) u117 117),Z1346,Z1346⟩,⟨(R (R Z2291 u76 76) u112 112),Z7322,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3854⟩,⟨⟨(R u12 Z570 12),(R (R Z5398 u112 112) u115 115),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1712,Z6783,Z1712,Z1712⟩,⟨Z2670,Z7646,Z2670,Z2670⟩,Z4582⟩,⟨⟨(R u65 Z845 65),(R Z5538 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1857,Z6897,Z1857,Z1857⟩,Z3326,(R Z5005 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5157 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u94 94),Z5753,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2175,Z7189,Z2175,Z2175⟩,Z3694⟩,⟨⟨Z472,(R Z5305 u115 115),Z472,Z472⟩,⟨(R u12 Z1397 12),Z6386,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u126 Z2384 126),(R (R Z7459 u95 95) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R Z4094 u112 112)⟩,⟨⟨(R Z650 u69 69),Z5444,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1757,Z6808,Z1757,Z1757⟩,⟨(R u126 Z2815 126),Z7808,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4905 u84 84)⟩,⟨⟨Z907,Z5564,Z907,Z907⟩,⟨(R (R Z1922 u69 69) u117 117),Z6939,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z3388,(R Z5036 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5043 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z912 u84 84),(R Z5572 u115 115),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1931,Z6959,Z1931,Z1931⟩,Z3433⟩,⟨⟨Z270,(R (R Z5165 u84 84) u112 112),Z270,Z270⟩,⟨(R u7 Z1135 7),Z5759,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2186,(R Z7200 u116 116),Z2186,Z2186⟩,Z3713⟩,⟨⟨Z485,Z5318,Z485,Z485⟩,⟨(R u12 Z1408 12),(R Z6646 u116 116),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u127 (R u111 Z2439 111) 127),(R Z7484 u116 116),(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,(R Z4131 u84 84)⟩,⟨⟨Z657,(R Z5450 u117 117),Z657,Z657⟩,⟨Z1762,(R Z6816 u116 116),Z1762,Z1762⟩,⟨(R u120 (R u119 Z2914 119) 120),(R Z7828 u116 116),(R u120 (R u119 Z2914 119) 120),(R u120 (R u119 Z2914 119) 120)⟩,(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5073 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z966 u84 84) u87 87) u115 115),(R Z5667 u115 115),(R (R (R Z966 u84 84) u87 87) u115 115),(R (R (R Z966 u84 84) u87 87) u115 115)⟩,⟨Z1972,Z7046,Z1972,Z1972⟩,Z3515⟩,⟨⟨(R u71 Z320 71),(R Z5201 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),Z5790,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2239 u123 123),Z7232,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3763⟩,⟨⟨Z535,Z5357,Z535,Z535⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z6731,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u121 Z2541 121),Z7540,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4274⟩,⟨⟨(R Z702 u94 94),(R Z5476 u115 115),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1818,(R (R Z6854 u95 95) u116 116),Z1818,Z1818⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),Z4940⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5097 u84 84) u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z992,(R (R Z5689 u112 112) u117 117),Z992,Z992⟩,⟨(R u120 Z2072 120),Z7082,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3569⟩,⟨⟨(R u71 Z365 71),Z5250,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5821 u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u12 Z2258 12),Z7274,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3806⟩,⟨⟨(R u12 Z556 12),Z5380,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u1 Z1669 1),Z6754,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2612 u116 116),Z7605,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4474⟩,⟨⟨(R u12 Z771 12),Z5521,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1834,Z6886,Z1834,Z1834⟩,(R (R (R Z3119 u116 116) u123 123) u128 128),(R Z4972 u112 112)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5138 u84 84),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1088,(R Z5727 u115 115),Z1088,Z1088⟩,⟨(R u121 Z2128 121),Z7147,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3635⟩,⟨⟨(R u65 Z428 65),Z5283,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1365,Z5990,Z1365,Z1365⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z7341 u116 116),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3862⟩,⟨⟨Z626,(R (R Z5408 u115 115) u117 117),Z626,Z626⟩,⟨Z1735,(R Z6791 u116 116),Z1735,Z1735⟩,⟨Z2681,Z7723,Z2681,Z2681⟩,Z4627⟩,⟨⟨(R u65 Z854 65),(R Z5546 u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1867 u116 116),Z6906,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3352,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5057 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z916 u84 84),(R Z5582 u117 117),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6972,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3451⟩,⟨⟨Z289,(R (R Z5172 u84 84) u112 112),Z289,Z289⟩,⟨(R u7 Z1146 7),(R Z5764 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2198,Z7209,Z2198,Z2198⟩,Z3719⟩,⟨⟨(R Z489 u76 76),Z5325,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u96 Z1421 96),Z6715,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R u111 (R Z2449 u103 103) 111) u112 112),Z7495,(R (R u111 (R Z2449 u103 103) 111) u112 112),(R (R u111 (R Z2449 u103 103) 111) u112 112)⟩,(R Z4154 u84 84)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5458,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1768,Z6829,Z1768,Z1768⟩,(R u57 Z2940 57),(R (R Z4916 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5080 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,(R Z5673 u112 112),Z971,Z971⟩,⟨Z1976,Z7055,Z1976,Z1976⟩,Z3528⟩,⟨⟨(R u7 Z335 7),Z5213,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),(R Z5796 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,Z7249,Z2245,Z2245⟩,Z3780⟩,⟨⟨(R Z543 u76 76),Z5363,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1565,Z6735,Z1565,Z1565⟩,⟨Z2576,(R Z7559 u116 116),Z2576,Z2576⟩,(R Z4298 u117 117)⟩,⟨⟨(R u7 Z710 7),Z5482,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1822,Z6859,Z1822,Z1822⟩,(R u126 (R u121 Z2998 121) 126),Z4946⟩⟩,⟨⟨⟨Z88,(R (R Z5108 u84 84) u112 112),Z88,Z88⟩,⟨Z1044,Z5696,Z1044,Z1044⟩,⟨(R u57 Z2086 57),(R Z7093 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3579⟩,⟨⟨(R u71 Z369 71),Z5256,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1322,(R Z5830 u115 115),Z1322,Z1322⟩,⟨(R u12 Z2262 12),(R Z7285 u116 116),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3830⟩,⟨⟨(R u12 Z561 12),(R Z5386 u117 117),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1694 65),Z6760,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2634 u55 55),(R Z7621 u116 116),(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z4506⟩,⟨⟨(R u1 Z814 1),(R Z5525 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1838,Z6890,Z1838,Z1838⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z4993⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5148 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1103,(R (R Z5734 u112 112) u117 117),Z1103,Z1103⟩,⟨(R (R Z2159 u46 46) u58 58),Z7154,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3649⟩,⟨⟨Z440,Z5290,Z440,Z440⟩,⟨(R (R Z1389 u95 95) u123 123),Z6030,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u111 Z2322 111),Z7407,(R u111 Z2322 111),(R u111 Z2322 111)⟩,Z3868⟩,⟨⟨Z635,Z5421,Z635,Z635⟩,⟨Z1746,Z6796,Z1746,Z1746⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z7764 u116 116),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,(R (R Z4658 u112 112) u117 117)⟩,⟨⟨Z875,(R Z5552 u112 112),Z875,Z875⟩,⟨Z1871,Z6918,Z1871,Z1871⟩,Z3372,Z5021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5062 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,(R Z5656 u112 112),Z924,Z924⟩,⟨Z1957,Z6988,Z1957,Z1957⟩,Z3458⟩,⟨⟨(R Z295 u69 69),(R (R Z5178 u84 84) u115 115),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1203 u32 32),(R (R Z5770 u112 112) u117 117),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2214 u47 47),Z7216,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3737⟩,⟨⟨Z493,(R Z5333 u112 112),Z493,Z493⟩,⟨(R (R Z1444 u76 76) u84 84),Z6719,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u64 Z2474 64),Z7506,(R u64 Z2474 64),(R u64 Z2474 64)⟩,(R (R Z4174 u84 84) u117 117)⟩,⟨⟨Z682,Z5465,Z682,Z682⟩,⟨Z1787,(R Z6837 u116 116),Z1787,Z1787⟩,(R u57 Z2947 57),Z4922⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5086 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z977,Z5678,Z977,Z977⟩,⟨Z2030,Z7069,Z2030,Z2030⟩,Z3545⟩,⟨⟨(R u7 Z341 7),Z5223,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R Z5802 u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2250,(R Z7261 u95 95),Z2250,Z2250⟩,Z3786⟩,⟨⟨(R u12 Z548 12),(R Z5369 u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1579 u63 63),Z6741,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7576 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4334⟩,⟨⟨(R u7 Z722 7),(R (R Z5490 u112 112) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1826,(R Z6867 u116 116),Z1826,Z1826⟩,(R u57 Z3032 57),Z4954⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5128 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5710 u112 112),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u121 Z2112 121),(R Z7105 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3594⟩,⟨⟨(R u1 Z398 1),Z5268,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1339 u94 94),(R Z5841 u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2282,Z7300,Z2282,Z2282⟩,Z3839⟩,⟨⟨(R u12 Z565 12),(R Z5392 u115 115),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u65 Z1701 65),Z6779,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2639 u55 55),Z7639,(R Z2639 u55 55),(R Z2639 u55 55)⟩,(R Z4562 u112 112)⟩,⟨⟨Z833,Z5530,Z833,Z833⟩,⟨Z1851,Z6894,Z1851,Z1851⟩,Z3319,(R Z4997 u115 115)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5152 u84 84) u115 115),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1118,(R (R Z5743 u115 115) u117 117),Z1118,Z1118⟩,⟨Z2164,(R Z7165 u116 116),Z2164,Z2164⟩,Z3677⟩,⟨⟨(R u12 Z453 12),(R Z5296 u112 112),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z6162 u116 116),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R Z2346 u125 125),(R Z7421 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3915⟩,⟨⟨(R Z646 u69 69),Z5425,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1753,(R Z6804 u116 116),Z1753,Z1753⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7798,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z4702 u115 115)⟩,⟨⟨Z895,(R Z5559 u112 112),Z895,Z895⟩,⟨(R (R Z1919 u69 69) u103 103),Z6932,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z3384,(R Z5029 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5066 u84 84) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,Z5663,Z938,Z938⟩,⟨Z1966,Z7038,Z1966,Z1966⟩,Z3505⟩,⟨⟨(R u7 Z315 7),Z5196,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1224 120),(R (R Z5779 u115 115) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u111 Z2222 111),Z7222,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3756⟩,⟨⟨(R u12 Z500 12),Z5353,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6725,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z7518,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4246⟩,⟨⟨Z693,Z5471,Z693,Z693⟩,⟨(R Z1813 u103 103),Z6844,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u121 Z2953 121),(R Z4930 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5092 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z983,(R Z5683 u117 117),Z983,Z983⟩,⟨Z2052,Z7075,Z2052,Z2052⟩,Z3563⟩,⟨⟨(R u71 Z361 71),Z5233,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,(R Z5809 u115 115),Z1288,Z1288⟩,⟨Z2254,Z7267,Z2254,Z2254⟩,Z3800⟩,⟨⟨(R u12 Z552 12),(R Z5375 u112 112),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),Z6749,(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128)⟩,⟨(R Z2607 u116 116),(R Z7586 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4382⟩,⟨⟨(R u71 Z742 71),Z5497,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1830,(R Z6876 u116 116),Z1830,Z1830⟩,(R u64 Z3088 64),Z4960⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5132 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R Z5721 u117 117),Z1076,Z1076⟩,⟨(R u121 Z2121 121),Z7133,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3611⟩,⟨⟨(R u65 Z421 65),Z5275,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1347,(R Z5855 u115 115),Z1347,Z1347⟩,⟨(R Z2292 u76 76),Z7326,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3858⟩,⟨⟨(R u12 Z572 12),(R (R Z5399 u112 112) u117 117),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1723,Z6785,Z1723,Z1723⟩,⟨Z2674,(R Z7654 u95 95),Z2674,Z2674⟩,(R Z4594 u112 112)⟩,⟨⟨(R u65 Z847 65),Z5540,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1859,(R Z6899 u116 116),Z1859,Z1859⟩,Z3337,(R Z5008 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5158 u84 84) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5754 u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2177,Z7191,Z2177,Z2177⟩,Z3707⟩,⟨⟨Z473,(R Z5308 u117 117),Z473,Z473⟩,⟨Z1398,Z6478,Z1398,Z1398⟩,⟨(R u126 Z2391 126),Z7461,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R Z4102 u115 115)⟩,⟨⟨(R Z651 u69 69),Z5445,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1758,(R Z6809 u95 95),Z1758,Z1758⟩,⟨(R u126 Z2816 126),(R Z7810 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4906 u84 84)⟩,⟨⟨Z908,(R Z5566 u112 112),Z908,Z908⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6942,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,Z3390,(R (R Z5037 u112 112) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5045,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z913 u84 84),(R Z5573 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1937,Z6960,Z1937,Z1937⟩,Z3437⟩,⟨⟨Z285,(R Z5166 u84 84),Z285,Z285⟩,⟨(R u7 Z1137 7),(R Z5761 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2187,Z7202,Z2187,Z2187⟩,Z3715⟩,⟨⟨Z486,Z5319,Z486,Z486⟩,⟨Z1409,(R Z6694 u116 116),Z1409,Z1409⟩,⟨(R u111 Z2440 111),Z7489,(R u111 Z2440 111),(R u111 Z2440 111)⟩,(R Z4142 u84 84)⟩,⟨⟨Z663,Z5452,Z663,Z663⟩,⟨Z1763,Z6818,Z1763,Z1763⟩,⟨(R u120 Z2920 120),(R Z7844 u116 116),(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R Z4913 u84 84)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5076 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z967 u84 84) u115 115),(R Z5668 u117 117),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1973,Z7049,Z1973,Z1973⟩,Z3522⟩,⟨⟨(R u71 Z327 71),Z5206,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),(R Z5791 u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,Z7241,Z2242,Z2242⟩,Z3775⟩,⟨⟨Z538,(R Z5358 u115 115),Z538,Z538⟩,⟨(R (R Z1498 u94 94) u125 125),Z6732,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2542 121),(R Z7544 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4278⟩,⟨⟨(R Z703 u94 94),(R Z5477 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1819,Z6856,Z1819,Z1819⟩,(R u126 (R u121 Z2992 121) 126),Z4941⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5098 u84 84) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z994,(R Z5691 u112 112),Z994,Z994⟩,⟨(R u120 Z2075 120),Z7083,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3570⟩,⟨⟨(R u71 Z366 71),(R Z5251 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5823 u115 115),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2259,(R Z7276 u116 116),Z2259,Z2259⟩,Z3808⟩,⟨⟨(R u12 Z557 12),Z5382,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u1 Z1672 1),Z6756,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2616,Z7608,Z2616,Z2616⟩,Z4478⟩,⟨⟨(R u96 Z787 96),Z5522,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1835,Z6887,Z1835,Z1835⟩,(R (R Z3120 u123 123) u128 128),Z4977⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5141 u84 84) u112 112),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5730,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2131,Z7148,Z2131,Z2131⟩,Z3639⟩,⟨⟨(R u65 Z430 65),(R Z5285 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,Z6002,Z1369,Z1369⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z7370,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3863⟩,⟨⟨Z628,(R Z5410 u115 115),Z628,Z628⟩,⟨Z1740,Z6793,Z1740,Z1740⟩,⟨Z2682,(R Z7728 u116 116),Z2682,Z2682⟩,Z4642⟩,⟨⟨(R u65 Z856 65),(R Z5547 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1868 u116 116),Z6909,(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z3353,(R Z5016 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5058 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,Z5653,Z917,Z917⟩,⟨Z1953,Z6976,Z1953,Z1953⟩,Z3454⟩,⟨⟨Z290,(R (R (R Z5173 u84 84) u112 112) u115 115),Z290,Z290⟩,⟨Z1182,Z5766,Z1182,Z1182⟩,⟨Z2204,Z7211,Z2204,Z2204⟩,Z3722⟩,⟨⟨(R Z490 u76 76),Z5328,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1424,Z6716,Z1424,Z1424⟩,⟨(R u64 Z2471 64),Z7496,(R u64 Z2471 64),(R u64 Z2471 64)⟩,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5459 u115 115),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1771,Z6832,Z1771,Z1771⟩,(R u57 Z2941 57),(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5081 u84 84) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z973,Z5674,Z973,Z973⟩,⟨(R u7 Z1981 7),Z7061,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3530⟩,⟨⟨(R u7 Z336 7),Z5214,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1271 121),(R (R Z5797 u112 112) u115 115),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2246 12),Z7252,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3782⟩,⟨⟨(R Z544 u76 76),Z5364,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1574 u32 32),Z6737,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7562 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z4306⟩,⟨⟨(R u7 Z713 7),Z5486,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1823,(R Z6861 u116 116),Z1823,Z1823⟩,(R u57 Z3020 57),(R Z4947 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5109 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R (R Z5698 u115 115) u117 117),Z1046,Z1046⟩,⟨(R u57 Z2089 57),Z7096,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3589⟩,⟨⟨(R u71 Z370 71),Z5260,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1328,(R Z5833 u117 117),Z1328,Z1328⟩,⟨Z2270,(R Z7288 u116 116),Z2270,Z2270⟩,Z3833⟩,⟨⟨(R u12 Z562 12),Z5388,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u65 Z1695 65),(R Z6762 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2635 u55 55),Z7623,(R Z2635 u55 55),(R Z2635 u55 55)⟩,(R Z4526 u112 112)⟩,⟨⟨(R u1 Z817 1),Z5526,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1844,Z6891,Z1844,Z1844⟩,(R u64 (R u62 Z3276 62) 64),Z4994⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5149 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1108,(R Z5736 u112 112),Z1108,Z1108⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7156 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3651⟩,⟨⟨(R u12 Z443 12),(R Z5292 u112 112),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R (R Z1390 u95 95) u123 123),Z6114,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u111 Z2325 111),(R Z7409 u116 116),(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3875⟩,⟨⟨Z637,Z5422,Z637,Z637⟩,⟨Z1749,Z6799,Z1749,Z1749⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z7769 u95 95),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,(R Z4666 u112 112)⟩,⟨⟨Z877,Z5553,Z877,Z877⟩,⟨Z1879,Z6919,Z1879,Z1879⟩,Z3375,Z5023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5063 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z5657,Z926,Z926⟩,⟨Z1961,(R Z6990 u116 116),Z1961,Z1961⟩,Z3477⟩,⟨⟨(R Z296 u69 69),(R Z5181 u84 84),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5772 u112 112),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u111 Z2216 111),Z7217,(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3738⟩,⟨⟨(R u12 Z496 12),(R Z5336 u117 117),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1447,Z6720,Z1447,Z1447⟩,⟨(R (R Z2476 u46 46) u47 47),Z7508,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,(R Z4182 u84 84)⟩,⟨⟨Z685,(R Z5466 u112 112),Z685,Z685⟩,⟨Z1788,Z6840,Z1788,Z1788⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4925⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5088 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z978,(R Z5680 u112 112),Z978,Z978⟩,⟨Z2035,Z7071,Z2035,Z2035⟩,Z3547⟩,⟨⟨(R u7 Z342 7),Z5224,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R Z5803 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u12 Z2251 12),(R (R Z7263 u95 95) u116 116),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3787⟩,⟨⟨(R u12 Z549 12),Z5371,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u96 Z1649 96),Z6743,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7578,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,(R Z4342 u112 112)⟩,⟨⟨(R u71 Z733 71),(R Z5492 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1827,Z6869,Z1827,Z1827⟩,(R u57 Z3033 57),Z4955⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5129 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5715,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u121 Z2115 121),Z7107,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3595⟩,⟨⟨(R u1 Z402 1),Z5269,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1340 u94 94),(R (R (R Z5843 u112 112) u115 115) u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2289 u112 112),Z7303,(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3840⟩,⟨⟨(R u12 Z566 12),Z5395,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u65 Z1703 65),Z6780,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2668,(R Z7641 u116 116),Z2668,Z2668⟩,Z4566⟩,⟨⟨(R u65 Z840 65),Z5532,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1853,Z6895,Z1853,Z1853⟩,Z3321,(R Z4998 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5153 u84 84) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R Z5745 u115 115),Z1121,Z1121⟩,⟨Z2167,(R Z7168 u116 116),Z2167,Z2167⟩,Z3689⟩,⟨⟨(R u12 Z456 12),Z5301,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1394,Z6194,Z1394,Z1394⟩,⟨(R u126 Z2380 126),(R Z7442 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z4058⟩,⟨⟨(R Z647 u69 69),Z5429,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1754,Z6806,Z1754,Z1754⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7799,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R Z4714 u117 117)⟩,⟨⟨Z897,Z5560,Z897,Z897⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6933,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,Z3385,Z5030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5067 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,Z5664,Z940,Z940⟩,⟨Z1968,Z7040,Z1968,Z1968⟩,Z3506⟩,⟨⟨(R u7 Z316 7),Z5198,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5781 u115 115),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2224,Z7223,Z2224,Z2224⟩,Z3759⟩,⟨⟨(R u12 Z503 12),Z5354,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1490,Z6726,Z1490,Z1490⟩,⟨(R u57 Z2518 57),(R Z7520 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4254⟩,⟨⟨Z696,Z5473,Z696,Z696⟩,⟨(R (R Z1814 u103 103) u115 115),(R Z6846 u116 116),(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,(R u121 Z2961 121),Z4931⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5094 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z985,Z5685,Z985,Z985⟩,⟨(R Z2053 u56 56),Z7076,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3564⟩,⟨⟨(R u71 Z362 71),Z5247,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5812 u117 117),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u12 Z2255 12),Z7268,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3801⟩,⟨⟨(R u12 Z553 12),Z5376,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z6750,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R Z2608 u116 116),Z7591,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z4394 u112 112)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5499 u115 115) u117 117),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1831,(R Z6879 u116 116),Z1831,Z1831⟩,(R u64 Z3089 64),(R Z4961 u115 115)⟩⟩,⟨⟨⟨Z141,(R (R Z5133 u84 84) u115 115),Z141,Z141⟩,⟨Z1077,Z5723,Z1077,Z1077⟩,⟨(R u121 Z2123 121),(R Z7141 u95 95),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3613⟩,⟨⟨(R u65 Z422 65),Z5277,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1349,(R Z5858 u117 117),Z1349,Z1349⟩,⟨(R (R Z2293 u76 76) u112 112),Z7327,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3859⟩,⟨⟨Z599,(R Z5401 u112 112),Z599,Z599⟩,⟨Z1724,Z6786,Z1724,Z1724⟩,⟨Z2675,(R Z7671 u116 116),Z2675,Z2675⟩,(R Z4602 u115 115)⟩,⟨⟨(R u65 Z849 65),Z5542,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1862,Z6903,Z1862,Z1862⟩,Z3339,Z5010⟩⟩,⟨⟨⟨Z247,(R Z5159 u84 84),Z247,Z247⟩,⟨(R Z1127 u94 94),Z5755,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2180,Z7192,Z2180,Z2180⟩,Z3708⟩,⟨⟨Z476,Z5315,Z476,Z476⟩,⟨(R u12 Z1402 12),Z6602,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u126 Z2393 126),Z7470,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z4114⟩,⟨⟨Z652,Z5446,Z652,Z652⟩,⟨Z1759,Z6811,Z1759,Z1759⟩,⟨(R u126 Z2818 126),(R Z7813 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4907 u84 84)⟩,⟨⟨Z909,(R (R Z5567 u112 112) u115 115),Z909,Z909⟩,⟨Z1924,Z6946,Z1924,Z1924⟩,Z3422,(R (R Z5038 u112 112) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25527 ok25527)
