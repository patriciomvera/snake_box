import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s32701 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457383) (lf 7969741119849947774998) (lf 57349)) (node (lf 55528894308389) (lf 8486276978811053899804) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412634141899923931268) (lf 8412724203990356328502) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 1103492970789290026) (lf 16040911015) (lf 16040911015))) (node (node (lf 79174032212100) (lf 117656804573224) (lf 6494001601647080685604) (lf 79174032212100)) (node (lf 97318390292621) (lf 1026926274868150312) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 8486466154184659615816) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 675614716265152520) (lf 2007267) (lf 2007267))) (node (node (lf 5435957257) (lf 136348771008632) (lf 792726997603581994) (lf 5435957257)) (node (lf 11363446580124630417428) (lf 8633977040986658373676) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 135804653084887) (lf 9150566962934502342742) (lf 135804653084887) (lf 135804653084887)) (node (lf 3195149) (lf 8191327221019652587528) (lf 3195149) (lf 3195149))) (node (node (lf 10537361555) (lf 117660629778496) (lf 10537361555) (lf 10537361555)) (node (lf 12819259563) (lf 918833288486420532) (lf 12819259563) (lf 12819259563)) (node (lf 123710025195727) (lf 134699570216972) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522869) (lf 855760899712466956) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597573) (lf 3473779) (lf 747682203089240090) (lf 1597573)) (node (lf 1026919682631049348) (lf 8265042150715703230492) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933166964745) (lf 7896125303430559924288) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545429098570) (lf 1103503966845255736) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000833945388945089052676) (lf 1026919677798285323) (lf 7453277329477995986980) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 1008922871206674472) (lf 7449485359) (lf 7449485359)) (node (lf 12396576851988690042896) (lf 1053952272424058952) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147495) (lf 7453223270889304653832) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 10470015004) (lf 882802288686039088) (lf 12013707411)) (node (lf 30239992635415) (lf 8265105209906579554348) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882121) (lf 1026940570264436826) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211543) (lf 8191020978444014092300) (lf 3211543) (lf 3211543))) (node (node (lf 10537353364) (lf 116561923440716) (lf 10537353364) (lf 10537353364)) (node (lf 106115691372703) (lf 8486484157588052852788) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510338129) (lf 134700107169812) (lf 6510338129) (lf 6510338129)) (node (lf 3342661) (lf 828743699054985236) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 123154362793995) (lf 828746999200677914) (lf 1409392645)) (node (lf 22542605918217) (lf 9150593952646429409308) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 963875881829974080) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726117) (lf 134704670638160) (lf 15906726117) (lf 15906726117))) (node (node (lf 139275) (lf 109959619084299) (lf 8781532974780047196196) (lf 139275)) (node (lf 16040583343) (lf 123153758814248) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 8486511192379956658252) (lf 14430134419) (lf 14430134419)) (node (lf 1693419988264353848) (lf 6789194527430081380360) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 99516339626117) (lf 105564659515436) (lf 999900278654812216) (lf 99516339626117)) (node (lf 135802505322663) (lf 1035922480751755308) (lf 135802505322663) (lf 135802505322663)) (node (lf 9150593986187843240136) (lf 1053967665586847844) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3293473) (lf 828739301008474124) (lf 3293473) (lf 3293473))) (node (node (lf 12819095707) (lf 123159664394326) (lf 12819095707) (lf 12819095707)) (node (lf 12953518256) (lf 1053941277307781172) (lf 12953518256) (lf 12953518256)) (node (lf 15369789635) (lf 134701180551200) (lf 15369789635) (lf 15369789635)) (node (lf 3178833) (lf 7231871355800711905300) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7231862348606289805445) (lf 15435874315) (lf 909820588183601184) (lf 7231862348606289805445)) (node (lf 11611234467) (lf 918833285130780712) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921869) (lf 9150639008433912496192) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943823) (lf 6493920521460625080328) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433739) (lf 1117010364392734806) (lf 7453313359374526644262) (lf 1433739)) (node (lf 864788446912544912) (lf 810742499382820908) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098997070630109332) (lf 9150566961834990714964) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3162371) (lf 855758701360300040) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546408279781031942) (lf 128654940913716) (lf 118753162035270) (lf 84023517546408279781031942)) (node (lf 35737953542185) (lf 9150449850652492824628) (lf 35737953542185) (lf 35737953542185)) (node (lf 120410684874907) (lf 1103489669972656136) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375405) (lf 8781388846397831544844) (lf 3375405) (lf 3375405))) (node (node (lf 2886000675) (lf 15033417824) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 8412634131997808754742) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789605) (lf 1103500666968145956) (lf 15369789605) (lf 15369789605)) (node (lf 3440987) (lf 972858889278636052) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548869) (lf 3457387) (lf 828744799506333718) (lf 548869)) (node (lf 99517413499043) (lf 8412526031313100505116) (lf 99517413499043) (lf 99517413499043)) (node (lf 47834058006599) (lf 1026920779055136822) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892581) (lf 1103489672657010736) (lf 1892581) (lf 1892581))) (node (node (lf 109960827576452) (lf 9060728872) (lf 747687702794911780) (lf 109960827576452)) (node (lf 130304007577765) (lf 954873077803057192) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302214727) (lf 8265123239698251857992) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 6789095448238279049224) (lf 2023635) (lf 2023635))) (node (node (lf 9731940489) (lf 100066027552796) (lf 7453367404769078444074) (lf 9731940489)) (node (lf 101716973740181) (lf 8486421102795223040044) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068439) (lf 9150593984532266614870) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326221) (lf 666609712812425228) (lf 3326221) (lf 3326221))) (node (node (lf 14698111123) (lf 126456722931776) (lf 14698111123) (lf 14698111123)) (node (lf 12752142506) (lf 8412670159695316156468) (lf 12752142506) (lf 12752142506)) (node (lf 122610245099727) (lf 1103503963892465676) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277113) (lf 76971183226892) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1204363) (lf 3408249) (lf 84667093221402) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 8412634117704157593628) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852041) (lf 9150503900445091135552) (lf 48933703852041) (lf 48933703852041)) (node (lf 13355938164155175485482) (lf 1103500668712976446) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112709673787525) (lf 98964502642699) (lf 7231952429390097743908) (lf 112709673787525)) (node (lf 4228243495) (lf 116556688949288) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 8486457149184428113996) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 8781388844198808289288) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 12885426216) (lf 972874282441424944) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 8265123224305089069100) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769417) (lf 8486529217773582450784) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326231) (lf 675616914617319436) (lf 3326231) (lf 3326231))) (node (node (lf 1302559) (lf 128656551526476) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 8412724202890844700724) (lf 1581121) (lf 1581121)) (node (lf 6510223393) (lf 1103472078725873686) (lf 6510223393) (lf 6510223393)) (node (lf 3260743) (lf 972858889278324756) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630683653) (lf 1105960) (lf 84667764621338) (lf 4630683653)) (node (lf 31339370061861) (lf 1035913684658733084) (lf 31339370061861) (lf 31339370061861)) (node (lf 129206509478091) (lf 9150566950839874437184) (lf 129206509478091) (lf 129206509478091)) (node (lf 1941709) (lf 5460866824533992112136) (lf 1941709) (lf 1941709))) (node (node (lf 647179) (lf 1053954470104891403) (lf 8191264186018032074788) (lf 647179)) (node (lf 35737416605737) (lf 136347898544168) (lf 35737416605737) (lf 35737416605737)) (node (lf 48933972369477) (lf 8486529206778466173004) (lf 48933972369477) (lf 48933972369477)) (node (lf 1121531563521802424) (lf 792708306576998408) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 810733704834072708) (lf 128654404042796) (lf 999900278654894136) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 7527091336166825705524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867454570696) (lf 1117021358905032810) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3211559) (lf 972854491231813644) (lf 3211559) (lf 3211559))) (node (node (lf 14966841503) (lf 136353804124246) (lf 14966841503) (lf 14966841503)) (node (lf 5033746499) (lf 8633941017687197483062) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 16442245152) (lf 15504007331) (lf 15504007331)) (node (lf 3342673) (lf 7969741118750436147220) (lf 3342673) (lf 3342673)))) (node (node (node (lf 319495) (lf 1106046) (lf 101159767834656) (lf 319495)) (node (lf 8633859947400709554314) (lf 1008905279020367912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495237412451287052) (lf 8265060189303468556360) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040960177) (lf 7453151213295266594824) (lf 16040960177) (lf 16040960177))) (node (node (lf 1695879) (lf 1026943869403299936) (lf 8781478932684030279718) (lf 1695879)) (node (lf 1482931) (lf 8412535047308448284716) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 8634085149367948017748) (lf 1761367) (lf 1761367)) (node (lf 3252619) (lf 7969876220142187741192) (lf 3252619) (lf 3252619))) (node (node (lf 819742003734659206) (lf 109963377180726) (lf 1071978764487606342) (lf 819742003734659206)) (node (lf 11511056563710617616424) (lf 7896107282434980642868) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 120410617757850) (lf 1103500665089097736) (lf 120410617757850) (lf 120410617757850)) (node (lf 3506477) (lf 7453232280287582666764) (lf 3506477) (lf 3506477))) (node (node (lf 11476967587) (lf 15436071014) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 8043735279319965663286) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 1103478676869480486) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3318163) (lf 6125012669280108625942) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3244399) (lf 7969849206241004863510) (lf 286739)) (node (lf 125906229502117) (lf 7527091322972686172188) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848774) (lf 7527172407557188288576) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16711999689) (lf 1103500667773452336) (lf 16711999689) (lf 16711999689))) (node (node (lf 614411) (lf 918828887084204043) (lf 7231889378995314442276) (lf 614411)) (node (lf 1062946280693907620) (lf 1117002666804314152) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731143) (lf 8486511190180933402696) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 74771488571400) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 116558702215196) (lf 8191264189316566958122) (lf 1204243)) (node (lf 1098979476296319124) (lf 7896161321232462676012) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1108007568621101206) (lf 1035945570495938646) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3260687) (lf 6493920523659648335884) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 116561655005256) (lf 18143888236557) (lf 18143888236557)) (node (lf 104465551409306) (lf 954862085505450036) (lf 104465551409306) (lf 104465551409306)) (node (lf 1008928926708973726) (lf 1103473178103300116) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3309887) (lf 6125012668180596998164) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597587) (lf 3539321) (lf 7453223280784909303834) (lf 1597587)) (node (lf 127005875298467) (lf 9150539909450900865052) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502109321) (lf 8265096213702441074752) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407411962027) (lf 1103512763743715396) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112710479093893) (lf 1116998268757737483) (lf 8191183121224739258404) (lf 112710479093893)) (node (lf 11879702695) (lf 117656200593448) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 8043744298613848326220) (lf 5839151171) (lf 5839151171)) (node (lf 7986667575) (lf 747672309632122888) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 14362001448) (lf 855785088968278072) (lf 1220629)) (node (lf 105015777091751) (lf 8412724198492798189612) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762043093) (lf 8634112177562782056544) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277083) (lf 6789095450437302304780) (lf 3277083) (lf 3277083))) (node (node (lf 6375612447) (lf 119860995244116) (lf 6375612447) (lf 6375612447)) (node (lf 35737953509409) (lf 1008905281033994292) (lf 35737953509409) (lf 35737953509409)) (node (lf 1843416) (lf 134700241305622) (lf 1843416) (lf 1843416)) (node (lf 3162443) (lf 6789140490831622602772) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074084997) (lf 12886007872) (lf 909817289648668704) (lf 11074084997)) (node (lf 10920724719606218145828) (lf 819749693805658152) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 129207314768067) (lf 8634085138372831739968) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906480301) (lf 7231754255613330292744) (lf 15906480301) (lf 15906480301))) (node (node (lf 647215) (lf 1008922871206674443) (lf 6789167522324991524902) (lf 647215)) (node (lf 11215908654132681342992) (lf 7527082324569524437036) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531272257522515988) (lf 9150621000632472748108) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523604031) (lf 828737102924939272) (lf 8523604031) (lf 8523604031))) (node (node (lf 7822230220957683957892) (lf 105565196386356) (lf 882809985938522174) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 9150404814656219037748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275530) (lf 1103466580228128776) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326247) (lf 6789140486433576091660) (lf 3326247) (lf 3326247))) (node (node (lf 10625612834976808796176) (lf 126458467762266) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13624713411) (lf 7822320307239519846454) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1103475378200330276) (lf 1876069) (lf 1876069)) (node (lf 3473749) (lf 828743699994705940) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1368199) (lf 1116978477548142603) (lf 972881979022753824) (lf 1368199)) (node (lf 24741897609229) (lf 98964502642728) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 918844283602698312) (lf 130305886871693) (lf 130305886871693)) (node (lf 974947) (lf 8781316786604770230280) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 123154363039840) (lf 882796791798988838) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 8265006130714777223212) (lf 12282388643) (lf 12282388643)) (node (lf 47834326425623) (lf 8634103163766457532500) (lf 47834326425623) (lf 47834326425623)) (node (lf 3383707) (lf 74772159971336) (lf 3383707) (lf 3383707))) (node (node (lf 7896026205551422750854) (lf 123157516910646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136901614297269) (lf 9150485879449511854132) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825498701915) (lf 1103466580496564236) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244337) (lf 7969759128750899150860) (lf 3244337) (lf 3244337))) (node (node (lf 12013854883) (lf 774704900767809564) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 8043744286519220420662) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 134701315047462) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391845) (lf 6125057705276382412822) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 82468741365782) (lf 1106053)) (node (lf 1026919682631049378) (lf 7527136358968959959068) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933166964805) (lf 8486403099391829803072) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040009) (lf 134702523007032) (lf 2040009) (lf 2040009))) (node (node (lf 1663115) (lf 1116987273641295883) (lf 8191120070829955956772) (lf 1663115)) (node (lf 1433647) (lf 1117004865827602472) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 8634103157169387765832) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 6493992579054663139336) (lf 2007253) (lf 2007253))) (node (node (lf 5570207763) (lf 125354795368476) (lf 7969822198936891752496) (lf 5570207763)) (node (lf 1499191) (lf 8634031084182186917932) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 8412724223781565628506) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195157) (lf 666609715362562060) (lf 3195157) (lf 3195157))) (node (node (lf 1279039888305635340) (lf 125357748158536) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11732696719070564040734) (lf 9150548929844295155764) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1843297) (lf 1103486372243030036) (lf 1843297) (lf 1843297)) (node (lf 3457347) (lf 693635711844433940) (lf 3457347) (lf 3457347)))) (node (node (node (lf 872488965) (lf 3383707) (lf 7231889373497756303386) (lf 872488965)) (node (lf 1035927981531652230) (lf 963856090620674076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663051) (lf 8043744292016778559552) (lf 1663051) (lf 1663051)) (node (lf 1071986469458493610) (lf 134705073340486) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7526974222789667537028) (lf 1026930675263766600) (lf 7453367401470543560740) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 119855223881768) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 963882478899740748) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 6789167505832317108232) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981059645083369476) (lf 15704342568) (lf 7969876246530466807864) (lf 10182981059645083369476)) (node (lf 105015642841255) (lf 1008900882987483180) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709622493385) (lf 1053965466563592288) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178785) (lf 7969687071156861091852) (lf 3178785) (lf 3178785))) (node (node (lf 4228112407) (lf 128657088397396) (lf 4228112407) (lf 4228112407)) (node (lf 106115624272048) (lf 1026919679543509044) (lf 106115624272048) (lf 106115624272048)) (node (lf 7181492323) (lf 134700509429786) (lf 7181492323) (lf 7181492323)) (node (lf 3440973) (lf 8191093040436098662420) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221601413) (lf 15033491552) (lf 909818389160312864) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 1116987273641295912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058123378647646346) (lf 8634103152771341254720) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13503584176538449985582) (lf 5682263782215928414216) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1302673) (lf 1117009264881107028) (lf 7969786164642314584102) (lf 1302673)) (node (lf 106114751766673) (lf 8264952087519248678956) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307530389) (lf 1117004866230616140) (lf 119311307530389) (lf 119311307530389)) (node (lf 1040449) (lf 8191183105831576469512) (lf 1040449) (lf 1040449))) (node (node (lf 10256632915856606773254) (lf 117659824472116) (lf 972885277557784644) (lf 10256632915856606773254)) (node (lf 66524279136309) (lf 8043645206227906461748) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765570287405265141786) (lf 1103475376321282056) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195179) (lf 7453223273088327909388) (lf 3195179) (lf 3195179))) (node (node (lf 10625756967207516209168) (lf 125359358771296) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15235375299) (lf 9150485880549023481910) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 1103489671851704356) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490135) (lf 882786896194338836) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205138888510980100) (lf 105557411561483) (lf 999906875724562464) (lf 9740205138888510980100)) (node (lf 11068262641749675245580) (lf 1026920777309929512) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 129756131049612) (lf 8634031099575349706824) (lf 129756131049612) (lf 129756131049612)) (node (lf 811059) (lf 6493929528659879837704) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 125352782102539) (lf 999890383050162214) (lf 3288473613)) (node (lf 1482805) (lf 864785694911365164) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 9150639019429028773972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260681) (lf 909801896888844296) (lf 3260681) (lf 3260681))) (node (node (lf 10404368998033136959498) (lf 12214845494) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1116998273120780468) (lf 8412634130898297126964) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 69825498701903) (lf 1103475376589717516) (lf 69825498701903) (lf 69825498701903)) (node (lf 3391797) (lf 792710505600253964) (lf 3391797) (lf 3391797))) (node (node (lf 8338730055520019054755) (lf 85770363011100) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289221) (lf 8265123229802647207990) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400238163494748198) (lf 1103503965637296166) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539301) (lf 8191093041535610290198) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 90117) (lf 3359083) (lf 792716002487304214) (lf 90117)) (node (lf 55528894341157) (lf 9150359765465805717532) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 8634085132875273601078) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 134701583564842) (lf 16577781927) (lf 16577781927))) (node (node (lf 900799099506311300) (lf 123154362794024) (lf 6789149506826970382372) (lf 900799099506311300)) (node (lf 95119232770189) (lf 1116998268757737512) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 8634040106774604464200) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 7969669054559328321544) (lf 2007251) (lf 2007251))) (node (node (lf 3288604689) (lf 10469310492) (lf 7453277332776530870314) (lf 3288604689)) (node (lf 1387137825643986964) (lf 900814491930394668) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110881943) (lf 981902374967394390) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244301) (lf 8781623031379431981064) (lf 3244301) (lf 3244301))) (node (node (lf 120407060603027) (lf 119859653066816) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819259547) (lf 7896161325630509187124) (lf 12819259547) (lf 12819259547)) (node (lf 123710025195679) (lf 1103492968776024076) (lf 123710025195679) (lf 123710025195679)) (node (lf 3359031) (lf 7969876222341210996748) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204359) (lf 3506547) (lf 765696601867157530) (lf 1204359)) (node (lf 1368103) (lf 900805695837372444) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 8043699256020504772672) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630363545429098538) (lf 1103489673596534846) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81000834017446539126980612) (lf 1053941277911760948) (lf 792723699739787300) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 1026937269984591912) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502292496) (lf 1117002667207360584) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147479) (lf 738665111048454152) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 11543085096) (lf 882802289357127728) (lf 14161191059)) (node (lf 34638307581975) (lf 8412679162496524402732) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 1035947769519194202) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227927) (lf 8781316788803793485836) (lf 3227927) (lf 3227927))) (node (node (lf 10537353356) (lf 117661435084876) (lf 10537353356) (lf 10537353356)) (node (lf 12819292335) (lf 8634058110177997701172) (lf 12819292335) (lf 12819292335)) (node (lf 53332689952801) (lf 1103500665894404116) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162439) (lf 882786895388737556) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 9060728843) (lf 8191183115727181119514) (lf 2483134469)) (node (lf 31339370061863) (lf 1008892086894460956) (lf 31339370061863) (lf 31339370061863)) (node (lf 99740291233317385788735498) (lf 8265123235300205346880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726093) (lf 134705073340496) (lf 15906726093) (lf 15906726093))) (node (node (lf 385041) (lf 954875280248963148) (lf 90165322760228) (lf 385041)) (node (lf 1450033) (lf 1117018059967332392) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 8634085144969901506636) (lf 14698569923) (lf 14698569923)) (node (lf 16712130777) (lf 7231916385199915925512) (lf 16712130777) (lf 16712130777))) (node (node (lf 117108525670533) (lf 116559775957036) (lf 1071957873766481976) (lf 117108525670533)) (node (lf 135802505322647) (lf 1053936879261270060) (lf 135802505322647) (lf 135802505322647)) (node (lf 1008925627905638600) (lf 1117018060370149476) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3326241) (lf 882782497342226444) (lf 3326241) (lf 3326241))) (node (node (lf 14966579355) (lf 125358687682646) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 1116991672091082804) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 134701583253536) (lf 15369789603) (lf 15369789603)) (node (lf 3211601) (lf 747678906701889556) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1105927) (lf 15704342539) (lf 828759092217905184) (lf 1105927)) (node (lf 15772000427) (lf 954862082686615592) (lf 15772000427) (lf 15772000427)) (node (lf 42336231399437) (lf 1053947874377547840) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 6789068426640514777096) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695883) (lf 117656804900950) (lf 828753596270444582) (lf 1695883)) (node (lf 1466419) (lf 7084369473998944649260) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 981901275455766612) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3187075) (lf 882780298453483528) (lf 3187075) (lf 3187075))) (node (node (lf 100615985488019) (lf 136351522422836) (lf 122052099571782) (lf 100615985488019)) (node (lf 66524816023605) (lf 864790092957876276) (lf 66524816023605) (lf 66524816023605)) (node (lf 122060489244874) (lf 134699301781512) (lf 122060489244874) (lf 122060489244874)) (node (lf 3391789) (lf 6789149493632830849036) (lf 3391789) (lf 3391789))) (node (node (lf 3422871587) (lf 136354743648356) (lf 3422871587) (lf 3422871587)) (node (lf 55531042054213) (lf 9150503894947532996662) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676933) (lf 1103503965503078436) (lf 15906676933) (lf 15906676933)) (node (lf 3473755) (lf 909808493958610964) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155659) (lf 3506539) (lf 828744800177422358) (lf 155659)) (node (lf 125905692565667) (lf 8486313007608072929308) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 1035927978309894198) (lf 56630687899719) (lf 56630687899719)) (node (lf 16711999717) (lf 134701986136112) (lf 16711999717) (lf 16711999717))) (node (node (lf 106507) (lf 8456044555) (lf 7453232293481722200100) (lf 106507)) (node (lf 130304007577741) (lf 963880277192015912) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989323) (lf 9150566955237920948296) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 693629114774667272) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 105563585773596) (lf 8781532978078582079530) (lf 11879456909)) (node (lf 99517816152213) (lf 8633995055385167888428) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568621101266) (lf 1008923972731666518) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3162383) (lf 6051198665889813790732) (lf 3162383) (lf 3162383))) (node (node (lf 8043492070650799079562) (lf 136352327729216) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12752142490) (lf 8486457135990288580660) (lf 12752142490) (lf 12752142490)) (node (lf 122610245099679) (lf 1103512759985618956) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162431) (lf 972854491232206860) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335435) (lf 3449251) (lf 84667764310042) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 9150503880653881835548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101460473106039095364) (lf 918839885556187200) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 131407546245323) (lf 134703328313412) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 95118293082253) (lf 900825483422728203) (lf 828752496087728164) (lf 95118293082253)) (node (lf 7449468967) (lf 981902372551442472) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 8634031101774372962380) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 6494001586253917896712) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 13422362664) (lf 972874282441506864) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 8634058105779951190060) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691792317210438565960) (lf 8634103170363527299168) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162395) (lf 6051225687487578062860) (lf 3162395) (lf 3162395))) (node (node (lf 2214846491) (lf 136353133035596) (lf 2214846491) (lf 2214846491)) (node (lf 35738356228145) (lf 8486511179185817124916) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101313240) (lf 1103473178237517846) (lf 15101313240) (lf 15101313240)) (node (lf 3293511) (lf 999880487445200916) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630814725) (lf 1138728) (lf 765702099425329184) (lf 4630814725)) (node (lf 26940786647049) (lf 9150638988642703196188) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410282221763) (lf 981890280339488832) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941677) (lf 5682227753418909384712) (lf 1941677) (lf 1941677))) (node (node (lf 385031) (lf 1117004866834595916) (lf 972867685371740196) (lf 385031)) (node (lf 26941055115281) (lf 6715425585324827770924) (lf 26941055115281) (lf 26941055115281)) (node (lf 48933972369429) (lf 8634103159368411021388) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007277) (lf 7969786148149640167432) (lf 2007277) (lf 2007277))) (node (node (lf 954848892909928580) (lf 136350985551916) (lf 1071957873766563896) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 7896026217641687826484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117015867454554312) (lf 1103458883646619656) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227943) (lf 6125057699778824273932) (lf 3227943) (lf 3227943))) (node (node (lf 35736342749213) (lf 14362329174) (lf 35736342749213) (lf 35736342749213)) (node (lf 5570617411) (lf 9150449851752004452406) (lf 5570617411) (lf 5570617411)) (node (lf 15772442819) (lf 16442327072) (lf 15772442819) (lf 15772442819)) (node (lf 3375445) (lf 7453250299084138692628) (lf 3375445) (lf 3375445)))) (node (node (node (lf 581639) (lf 1032203) (lf 101160438923296) (lf 581639)) (node (lf 1417261) (lf 1026919677798285352) (lf 1417261) (lf 1417261)) (node (lf 1495239061920055308) (lf 8486421118188385828936) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1958065) (lf 666607517010395144) (lf 1958065) (lf 1958065))) (node (node (lf 1433759) (lf 1026943867054456843) (lf 7453340380972290916390) (lf 1433759)) (node (lf 12148170915) (lf 9150404810258172526636) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 9150593983432754987092) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260675) (lf 8191237149027105013768) (lf 3260675) (lf 3260675))) (node (node (lf 963857191810515078) (lf 116560447045686) (lf 999917870841004112) (lf 963857191810515078)) (node (lf 11511308769138242404404) (lf 8265042163909842763828) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 999919527894007962) (lf 1103503963624030216) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522861) (lf 6789167508031340363788) (lf 3522861) (lf 3522861))) (node (node (lf 12013838499) (lf 136355146301546) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 8486457137089800208438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1103483074916057126) (lf 1892455) (lf 1892455)) (node (lf 3342687) (lf 6789095455934860443670) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 882787995034877974) (lf 548883)) (node (lf 125905692565637) (lf 8264961085922410414108) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 7822320312737077985344) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2040037) (lf 1103503966308384816) (lf 2040037) (lf 2040037))) (node (node (lf 1155211) (lf 1008900880973791243) (lf 7453250307880231714852) (lf 1155211)) (node (lf 1062946280693907596) (lf 109959619084328) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449862223) (lf 9150593976835685220424) (lf 7449862223) (lf 7449862223)) (node (lf 1108019663920054450) (lf 74772159660040) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1543675923) (lf 117658213859356) (lf 7010591507102250238000) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 8043735273822407524396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951382) (lf 9150639020528540401750) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293455) (lf 6789068428839538032652) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 117661166649416) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 8043744285419708792884) (lf 1564735) (lf 1564735)) (node (lf 1008928926708908190) (lf 1103475377126588436) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326271) (lf 6789095454835348815892) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1597603) (lf 3187075) (lf 6789149501329412243482) (lf 1597603)) (node (lf 819750800901554310) (lf 954848891365916700) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490495625) (lf 8486457142587358347328) (lf 13490495625) (lf 13490495625)) (node (lf 131407411765419) (lf 134703730999366) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112711552835717) (lf 1116998270033264704) (lf 855774093852000292) (lf 112711552835717)) (node (lf 12819243183) (lf 1008926169741606952) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 8265105227498765598796) (lf 5839151123) (lf 5839151123)) (node (lf 16712130791) (lf 7453232278088559411208) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801187861) (lf 15033172008) (lf 7969849224932702535736) (lf 46732801187861)) (node (lf 105015777091735) (lf 8486511174787770613804) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509769) (lf 9150621011627589025888) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326235) (lf 7231817308207136849932) (lf 3326235) (lf 3326235))) (node (node (lf 2080595991) (lf 123159530176596) (lf 2080595991) (lf 2080595991)) (node (lf 4362543137) (lf 8486529193584326639668) (lf 4362543137) (lf 4362543137)) (node (lf 1859683) (lf 134700241387542) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 738671707447132180) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221568645) (lf 13422878792) (lf 999889283538255904) (lf 13221568645)) (node (lf 10920724715757726105608) (lf 864785690750451752) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8043708269824413548682) (lf 9150593972437638709312) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 630578719320277000) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 1026937272333533268) (lf 6789194543922755797030) (lf 81605370723245044590002182)) (node (lf 11215908654132681310224) (lf 7822230229749414133804) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1531270608053633044) (lf 1035940072937799756) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 69826438225983) (lf 7453313342881852227592) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954862087519248516) (lf 109963242962996) (lf 104458973921342) (lf 954862087519248516)) (node (lf 1515577) (lf 819754096684089396) (lf 1515577) (lf 1515577)) (node (lf 1558297154224275482) (lf 134699301470216) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3408169) (lf 7010501415318493364236) (lf 3408169) (lf 3408169))) (node (node (lf 10625756950164884652048) (lf 128657491050586) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161584323) (lf 7896107283534492270646) (lf 14161584323) (lf 14161584323)) (node (lf 195719848542276) (lf 1103478676735262756) (lf 195719848542276) (lf 195719848542276)) (node (lf 3490133) (lf 828743700665794580) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122313) (lf 94560953106443) (lf 107756837699616) (lf 1122313)) (node (lf 26941055082509) (lf 864791188308672552) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 7896161336625625464904) (lf 130305886822541) (lf 130305886822541)) (node (lf 974931) (lf 675614713043927048) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 1053967664244621323) (lf 7969876236634862157862) (lf 1187857)) (node (lf 12282388627) (lf 8412580083304722071596) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 1026937271729553492) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 972852292208869384) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 125356540198966) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 900818889976905780) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690001999) (lf 134699569905676) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309873) (lf 6789194529629104635916) (lf 3309873) (lf 3309873))) (node (node (lf 15235080355) (lf 810733698323644444) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182403) (lf 8265105215404137693238) (lf 125908377182403) (lf 125908377182403)) (node (lf 65427854647335) (lf 1103492970520854566) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424613) (lf 6493992586751244533782) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 972859988790263830) (lf 1138821)) (node (lf 1026915284114751620) (lf 9150449837458353291292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 8633977051981774651456) (lf 40136939708425) (lf 40136939708425)) (node (lf 136354878750920) (lf 1103492971728814136) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1155085) (lf 954862086109429812) (lf 6789194542823244169252) (lf 1155085)) (node (lf 3288719403) (lf 112158642372648) (lf 3288719403) (lf 3288719403)) (node (lf 53331750412361) (lf 9150611991234194735176) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007221) (lf 6789140484234552836104) (lf 2007221) (lf 2007221))) (node (node (lf 1812127763) (lf 126454307012636) (lf 8191183127821809025072) (lf 1812127763)) (node (lf 34638441930791) (lf 9150539918246993887276) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426882133) (lf 8486511200076538052698) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227925) (lf 7453151215494289850380) (lf 3227925) (lf 3227925))) (node (node (lf 1279038238836817932) (lf 128656283091016) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575607) (lf 963869284760207412) (lf 12953575607) (lf 12953575607)) (node (lf 53332690018385) (lf 1103489670777962516) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178821) (lf 7969687075554907602964) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 1105931) (lf 765696603746287642) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 9150566931048665137180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 8265105220901695832128) (lf 58829979623499) (lf 58829979623499)) (node (lf 1062978719843958954) (lf 134706147213382) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7527046280383705464964) (lf 1035937874518523976) (lf 882795692287361060) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 1026943867054456872) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 9150566957436944203852) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 7231889363602151653384) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626131) (lf 16643981352) (lf 909828284765225016) (lf 99516339626131)) (node (lf 105015642841239) (lf 8486529189186280128556) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930389) (lf 1117015861346893920) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211553) (lf 8781343810401557757964) (lf 3211553) (lf 3211553))) (node (node (lf 6375596055) (lf 136353669906516) (lf 6375596055) (lf 6375596055)) (node (lf 12953567416) (lf 8634112153373526245428) (lf 12953567416) (lf 12953567416)) (node (lf 7181459523) (lf 1103472078994309146) (lf 7181459523) (lf 7181459523)) (node (lf 3457357) (lf 8781388850795878055956) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074183301) (lf 15033171979) (lf 91264834125856) (lf 11074183301)) (node (lf 10994736874783047434250) (lf 94566456066088) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8634058124478159274122) (lf 9150611986836148224064) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503584176538181550126) (lf 666607513789169672) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433745) (lf 1117009263874179083) (lf 7010591501604692099110) (lf 1433745)) (node (lf 12953460909) (lf 8412526040109193527340) (lf 12953460909) (lf 12953460909)) (node (lf 117112149942421) (lf 9150548947436481200212) (lf 117112149942421) (lf 117112149942421)) (node (lf 991329) (lf 8781478916191355863048) (lf 991329) (lf 991329))) (node (node (lf 10256777031044682629126) (lf 123157382692916) (lf 999906875724660804) (lf 10256777031044682629126)) (node (lf 35737953558569) (lf 8265006135112823734324) (lf 35737953558569) (lf 35737953558569)) (node (lf 122610245066955) (lf 1103478674856214536) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244331) (lf 738667310071709708) (lf 3244331) (lf 3244331))) (node (node (lf 1335331) (lf 126458870415456) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 900819989488533558) (lf 1613893) (lf 1613893)) (node (lf 195719848296484) (lf 134701180829732) (lf 195719848296484) (lf 195719848296484)) (node (lf 3277145) (lf 7969876226739257507860) (lf 3277145) (lf 3277145)))) (node (node (node (lf 79791760605864921497911300) (lf 109960223064104) (lf 5369282592) (lf 79791760605864921497911300)) (node (lf 1351104630041640972) (lf 100064014286888) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1062962225558880396) (lf 9150539933640156676168) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 679987) (lf 6789077433839769534472) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 1117021358502264843) (lf 972868784883367974) (lf 5435957261)) (node (lf 31339638464533) (lf 7527172396562072010796) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511405016791359471638) (lf 1053958869493825620) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293449) (lf 972852292208951304) (lf 3293449) (lf 3293449))) (node (node (lf 87421711769747) (lf 109964048269376) (lf 87421711769747) (lf 87421711769747)) (node (lf 136351858475188) (lf 8486421107193269551156) (lf 136351858475188) (lf 136351858475188)) (node (lf 69825364451415) (lf 1103483073171226636) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424565) (lf 7969786150348663422988) (lf 3424565) (lf 3424565))) (node (node (lf 1351717) (lf 6641602571436743295004) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 8634058111277509328950) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911075) (lf 1103478677137915946) (lf 16040911075) (lf 16040911075)) (node (lf 3359079) (lf 6494001593950499291158) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 7969786155846221561878) (lf 155653)) (node (lf 88253503491431971867082756) (lf 774704906270769180) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 9150593966940080570422) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941351) (lf 1103483075587145776) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 109960357789828) (lf 125351036780555) (lf 7010510435711887654948) (lf 109960357789828)) (node (lf 130303739125925) (lf 105561572507688) (lf 130303739125925) (lf 130303739125925)) (node (lf 6376005711) (lf 9150548940839411433544) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 693629111553441800) (lf 2007219) (lf 2007219))) (node (node (lf 5436088337) (lf 94568469331996) (lf 7969786166841337839658) (lf 5436088337)) (node (lf 1387139475112755220) (lf 8265060173910305767468) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 135804250415255) (lf 8412724221582542372950) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260685) (lf 5534689831825006821388) (lf 3260685) (lf 3260685))) (node (node (lf 14698127515) (lf 123158187999296) (lf 14698127515) (lf 14698127515)) (node (lf 12819194011) (lf 8043735278220454035508) (lf 12819194011) (lf 12819194011)) (node (lf 123710025162959) (lf 134699570298892) (lf 123710025162959) (lf 123710025162959)) (node (lf 3408183) (lf 8191237151226128269324) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335431) (lf 3252619) (lf 828746997589868570) (lf 1335431)) (node (lf 30239724216359) (lf 7896125283639350624284) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120437257) (lf 8265060184905422045248) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545428901930) (lf 134702925660222) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 81000834017453136398098442) (lf 1053941275965161483) (lf 7969786163542802956324) (lf 81000834017453136398098442)) (node (lf 4228243499) (lf 1035944469373550632) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502259728) (lf 7896161338824648720460) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147447) (lf 7969732104954111623176) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 12080021544) (lf 7969876242132420296752) (lf 10403111059)) (node (lf 65424633159703) (lf 8634040091381441675308) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769429) (lf 1053962168028708954) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 6124994649384040972300) (lf 3277079) (lf 3277079))) (node (node (lf 86321998758028) (lf 119860458373196) (lf 86321998758028) (lf 86321998758028)) (node (lf 12819292319) (lf 9150566944242804670516) (lf 12819292319) (lf 12819292319)) (node (lf 6510338081) (lf 1103503964429336596) (lf 6510338081) (lf 6510338081)) (node (lf 3211591) (lf 81368558338068) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 10470088732) (lf 882790194058133530) (lf 4630618117)) (node (lf 26940786663433) (lf 9150611967044938924060) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813212455107) (lf 8412697187890150195264) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906726061) (lf 1103503968992739416) (lf 15906726061) (lf 15906726061))) (node (node (lf 253963) (lf 1026932874287022156) (lf 972867685371658276) (lf 253963)) (node (lf 35737416622125) (lf 125352782102568) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 9150593979034708475980) (lf 14698569875) (lf 14698569875)) (node (lf 16712130745) (lf 792708305905909768) (lf 16712130745) (lf 16712130745))) (node (node (lf 117110136348821) (lf 119858310889516) (lf 909828285167910968) (lf 117110136348821)) (node (lf 135801968320663) (lf 1116987274044571692) (lf 135801968320663) (lf 135801968320663)) (node (lf 1117015867454570708) (lf 1053968765098475622) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195173) (lf 76970511826956) (lf 3195173) (lf 3195173))) (node (node (lf 12819095703) (lf 126458199326806) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 7527136373262611120182) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 134702522892320) (lf 15772475619) (lf 15772475619)) (node (lf 3244369) (lf 7453232284685629177876) (lf 3244369) (lf 3244369)))) (node (node (node (lf 73735) (lf 16644104312) (lf 96761721258016) (lf 73735)) (node (lf 11745452195) (lf 963869282075574312) (lf 11745452195) (lf 11745452195)) (node (lf 44535388872717) (lf 1116998269160849472) (lf 44535388872717) (lf 44535388872717)) (node (lf 1076488969238724782) (lf 7231790284410349322248) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1302663) (lf 1053962166686400523) (lf 7969822193439333613606) (lf 1302663)) (node (lf 3691421747) (lf 7822239236948668891180) (lf 3691421747) (lf 3691421747)) (node (lf 1098995421161226388) (lf 8412724220483030745172) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195139) (lf 7453367386077380771848) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145171) (lf 12080627764) (lf 130849266335814) (lf 118209782145171)) (node (lf 66524279119913) (lf 7527172400960118521908) (lf 66524279119913) (lf 66524279119913)) (node (lf 122060489244826) (lf 1103492968507588616) (lf 122060489244826) (lf 122060489244826)) (node (lf 3440941) (lf 7231871351402665394188) (lf 3440941) (lf 3440941))) (node (node (lf 6644097059) (lf 15301853284) (lf 6644097059) (lf 6644097059)) (node (lf 55531042086981) (lf 918834387998048310) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676901) (lf 1103512761596231716) (lf 15906676901) (lf 15906676901)) (node (lf 3490139) (lf 972858889278717972) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286731) (lf 3539307) (lf 7969822184643240591382) (lf 286731)) (node (lf 125906229436579) (lf 9150395794262824747036) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 1053942376819408950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2040039) (lf 1103492971191943216) (lf 2040039) (lf 2040039))) (node (node (lf 221195) (lf 810742494416699403) (lf 7969741127546529169444) (lf 221195)) (node (lf 130303739076749) (lf 1008916274136809512) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 981894678385999944) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 828737101985218568) (lf 1859795) (lf 1859795))) (node (node (lf 11879456905) (lf 109961632350236) (lf 93463857643562) (lf 11879456905)) (node (lf 101716973625493) (lf 9150503889449974857772) (lf 101716973625493) (lf 101716973625493)) (node (lf 999917878962176150) (lf 9150611998930776129622) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3211535) (lf 6124985642184786214924) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 12885934144) (lf 1286173) (lf 1286173)) (node (lf 12752076954) (lf 8634031088580233429044) (lf 12752076954) (lf 12752076954)) (node (lf 1008928926708973774) (lf 134700106776596) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244351) (lf 6051207677487115059220) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597579) (lf 3473785) (lf 972862187813208090) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 918820094346887196) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12101460469257547055112) (lf 7896161332227578953792) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 130307900334251) (lf 134703328395332) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 112710479126669) (lf 954868683179196480) (lf 828752496758816804) (lf 112710479126669)) (node (lf 7449600047) (lf 1026938369496236072) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 9150539935839179931724) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 6789149491433807593480) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 13690830888) (lf 8781623053369664536624) (lf 14161240211)) (node (lf 101717107957927) (lf 9150566939844758159404) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509781) (lf 9150612004428334268512) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195163) (lf 6125012663782550487052) (lf 3195163) (lf 3195163))) (node (node (lf 2214846487) (lf 13691240524) (lf 2214846487) (lf 2214846487)) (node (lf 35738356228129) (lf 8634085131775761973300) (lf 35738356228129) (lf 35738356228129)) (node (lf 15101313240) (lf 1103483073842315286) (lf 15101313240) (lf 15101313240)) (node (lf 3342663) (lf 6125057704176870785044) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9463472261) (lf 12214919222) (lf 828752495148040224) (lf 9463472261)) (node (lf 31338833158153) (lf 1053928083168247836) (lf 31338833158153) (lf 31338833158153)) (node (lf 129207314784459) (lf 8412724209487914467392) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906676941) (lf 630578716770140168) (lf 15906676941) (lf 15906676941))) (node (node (lf 385055) (lf 1117004865827602443) (lf 999889283538616356) (lf 385055)) (node (lf 91880723694654925561987088) (lf 7084360466799689891884) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48933972254741) (lf 9150611993433217990732) (lf 48933972254741) (lf 48933972254741)) (node (lf 1999084) (lf 7010591485112017682440) (lf 1999084) (lf 1999084))) (node (node (lf 954862087519248530) (lf 11543756844) (lf 8781623057767711047736) (lf 954862087519248530)) (node (lf 9076626847213796245654) (lf 8264961099116549947444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 1103463281693196296) (lf 1794139) (lf 1794139)) (node (lf 3260711) (lf 6272631652368769122316) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293663) (lf 123159932829786) (lf 53330676293663) (lf 53330676293663)) (node (lf 6644359235) (lf 864791192469504054) (lf 6644359235) (lf 6644359235)) (node (lf 15772442787) (lf 134704670638112) (lf 15772442787) (lf 15772442787)) (node (lf 3391829) (lf 7453277320681902964756) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122439) (lf 819740903148535836) (lf 972878680487821344) (lf 1122439)) (node (lf 26941055131685) (lf 1035926877187244072) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 8633995070778330677320) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941681) (lf 7969660047360073564168) (lf 1941681) (lf 1941681))) (node (node (lf 1695903) (lf 1035951068658057312) (lf 7969849215037097885734) (lf 1695903)) (node (lf 12148170899) (lf 819749698637578284) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 1008922873220038740) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 8781532959386884407304) (lf 3318163) (lf 3318163))) (node (node (lf 963870385950048390) (lf 117659958689846) (lf 1071975465952673872) (lf 963870385950048390)) (node (lf 11511308769138242404392) (lf 8412616116499787612212) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1826911) (lf 1103463281961631756) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 765688907164893196) (lf 3178801) (lf 3178801))) (node (node (lf 15235063971) (lf 15704506474) (lf 15235063971) (lf 15235063971)) (node (lf 112713432342723) (lf 9150539923744552026166) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808365639) (lf 1103486373450989606) (lf 61029808365639) (lf 61029808365639)) (node (lf 3514795) (lf 747680004065984534) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3309935) (lf 882787995705966614) (lf 548899)) (node (lf 125906229436549) (lf 819740902544556060) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 7896107289032050409536) (lf 1646665) (lf 1646665)) (node (lf 1876169) (lf 1103486374658949176) (lf 1876169) (lf 1876169))) (node (node (lf 1269899) (lf 1026915279751708683) (lf 765702101975515172) (lf 1269899)) (node (lf 1062944631225090188) (lf 954875276826345512) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972619) (lf 1008916276150272072) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 972852292208558088) (lf 2040053) (lf 2040053))) (node (node (lf 1812111379) (lf 119857237147676) (lf 7231952435987167510576) (lf 1812111379)) (node (lf 1098977826827436180) (lf 8265096202707324796972) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 1053959969005453398) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 7010429357724455305228) (lf 3326223) (lf 3326223))) (node (node (lf 18143888187405) (lf 119860189937736) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956087) (lf 8265105214304626065460) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008928926440472734) (lf 1103478675661520916) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3350935) (lf 7231817312605183361044) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7453232287984164061210) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 8265105201110486532124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270217) (lf 9150539929242110165056) (lf 14564270217) (lf 14564270217)) (node (lf 1071986469458690250) (lf 16442327110) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 112711552966797) (lf 105561572507659) (lf 7453340379872779288612) (lf 112711552966797)) (node (lf 16040468655) (lf 1053962166686400552) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 8412679180088710447180) (lf 14430150867) (lf 14430150867)) (node (lf 16712130775) (lf 747672310303211528) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182836931262867980292) (lf 15301640232) (lf 882806686732550200) (lf 10182836931262867980292)) (node (lf 101717107859607) (lf 8634085127377715462188) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930391) (lf 1035951068054077536) (lf 136904298930391) (lf 136904298930391)) (node (lf 3490077) (lf 693631313126834188) (lf 3490077) (lf 3490077))) (node (node (lf 4228112411) (lf 125358553464916) (lf 4228112411) (lf 4228112411)) (node (lf 4362477601) (lf 8634103146174271488052) (lf 4362477601) (lf 4362477601)) (node (lf 6913040483) (lf 1103500666028621846) (lf 6913040483) (lf 6913040483)) (node (lf 3342667) (lf 7453223277486374420500) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000375941) (lf 13691314252) (lf 828753594659684384) (lf 10000375941)) (node (lf 1400875) (lf 900814488306286632) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 1008911878103760960) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324327) (lf 630578719991365640) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187979) (lf 1053958870097805396) (lf 792724798580326438) (lf 1187979)) (node (lf 11879702701) (lf 7896017206044386557996) (lf 11879702701) (lf 11879702701)) (node (lf 1531272257522401300) (lf 9150639015030982262860) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1040505) (lf 828737103596027912) (lf 1040505) (lf 1040505))) (node (node (lf 1237015) (lf 112162266251316) (lf 107757508804676) (lf 1237015)) (node (lf 35737953558581) (lf 7527136372163099492404) (lf 35737953558581) (lf 35737953558581)) (node (lf 1558297154224209946) (lf 1103472077786349576) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3457321) (lf 7231862344203410636812) (lf 3457321) (lf 3457321))) (node (node (lf 87046201075363972919820304) (lf 136354072559706) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235326147) (lf 8265042165009354391606) (lf 15235326147) (lf 15235326147)) (node (lf 195719848542244) (lf 1103483074781839396) (lf 195719848542244) (lf 195719848542244)) (node (lf 3539285) (lf 7231979442191768993812) (lf 3539285) (lf 3539285)))) (node (node (node (lf 40134926016521) (lf 98959536488459) (lf 107757508788256) (lf 40134926016521)) (node (lf 11068262641749675245580) (lf 918834384642424872) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 129756131049668) (lf 8043735289215570313288) (lf 129756131049668) (lf 129756131049668)) (node (lf 974899) (lf 6051207670890045292552) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 1117018060974129252) (lf 91264834388006) (lf 1140957193)) (node (lf 1466531) (lf 8633941012189639344172) (lf 1466531) (lf 1466531)) (node (lf 65426780905495) (lf 9150621005030519259220) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211529) (lf 999873890375745544) (lf 3211529) (lf 3211529))) (node (node (lf 10404098780955983101962) (lf 126456051843126) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 136902151184565) (lf 7822338320538517733428) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825498701911) (lf 1103472078054785036) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326257) (lf 792710504929165324) (lf 3326257) (lf 3326257))) (node (node (lf 12013887651) (lf 1008892084880736284) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853765) (lf 9150548930943806783542) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400242012121219142) (lf 134701315129382) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457381) (lf 6789140491931134230550) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 972859988790345750) (lf 1204357)) (node (lf 1026919682161262724) (lf 864776898818342940) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852103) (lf 9150485886046581620800) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925227) (lf 134702523088952) (lf 1925227) (lf 1925227))) (node (node (lf 42334217805837) (lf 963869285364187188) (lf 7231916400593078714404) (lf 42334217805837)) (node (lf 3288719399) (lf 963886874261880872) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 1026930674659786824) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 7231862342004387381256) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 128653330300956) (lf 855780690921766960) (lf 10134659219)) (node (lf 34638441930775) (lf 954857687458938924) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348809) (lf 9150593986731289870426) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277077) (lf 666609716033650700) (lf 3277077) (lf 3277077))) (node (node (lf 86322065875085) (lf 136352864600136) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575599) (lf 8265123228703135580212) (lf 12953575599) (lf 12953575599)) (node (lf 6510338137) (lf 134700107087892) (lf 6510338137) (lf 6510338137)) (node (lf 3195205) (lf 738671705165398036) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 9060024331) (lf 765696604417376282) (lf 2483101701)) (node (lf 26940786663461) (lf 8412724189696705167388) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829174300739) (lf 8634040102376557953088) (lf 58829174300739) (lf 58829174300739)) (node (lf 1071985919098699946) (lf 134703731048522) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7527046286980976582794) (lf 1053952271081603083) (lf 7969876235535350530084) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 1035951066443415592) (lf 12819226791) (lf 12819226791)) (node (lf 14698602707) (lf 981896877409255500) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 7453250292487068925960) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670547) (lf 1032232) (lf 101160439038008) (lf 117108525670547)) (node (lf 100617327796375) (lf 9150611975841031946284) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762026697) (lf 1035953267077333092) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244321) (lf 738667307118886924) (lf 3244321) (lf 3244321))) (node (node (lf 6375858207) (lf 14228111444) (lf 6375858207) (lf 6375858207)) (node (lf 12953567408) (lf 1035926878798266420) (lf 12953567408) (lf 12953567408)) (node (lf 15504023779) (lf 1103483074110750746) (lf 15504023779) (lf 15504023779)) (node (lf 3490125) (lf 6494001592850987663380) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221666949) (lf 15301927012) (lf 972868784883023904) (lf 13221666949)) (node (lf 11745468587) (lf 819754091852234792) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 1026926276613275712) (lf 1679437) (lf 1679437)) (node (lf 110621361574202983892762670) (lf 6051198663690790535176) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695889) (lf 1008923973335646294) (lf 7231952430489609371686) (lf 1695889)) (node (lf 11879686289) (lf 8486313016404165951532) (lf 11879686289) (lf 11879686289)) (node (lf 119311307415701) (lf 963886876946251860) (lf 119311307415701) (lf 119311307415701)) (node (lf 991297) (lf 7231979435594699227144) (lf 991297) (lf 991297))) (node (node (lf 10256777044238822162438) (lf 125356405981236) (lf 1071964470836330564) (lf 10256777044238822162438)) (node (lf 66524816023607) (lf 8412580087702768582708) (lf 66524816023607) (lf 66524816023607)) (node (lf 122610245066907) (lf 1103483072902791176) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309867) (lf 7969732107153134878732) (lf 3309867) (lf 3309867))) (node (node (lf 2617548835) (lf 128657893703776) (lf 2617548835) (lf 2617548835)) (node (lf 55530505150531) (lf 7822338321638029361206) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906676963) (lf 1103492970386636836) (lf 15906676963) (lf 15906676963)) (node (lf 3359067) (lf 8191237155624174780436) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205152082650513412) (lf 109955994943499) (lf 118753161953312) (lf 9740205152082650513412)) (node (lf 1351106279510409228) (lf 900825483422728232) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129756131000460) (lf 954873080621727816) (lf 129756131000460) (lf 129756131000460)) (node (lf 1666396739890462770) (lf 7231799291609604079624) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214731785) (lf 128651317035019) (lf 8191327237512327004198) (lf 2214731785)) (node (lf 1387139475112869924) (lf 8265042159511796252716) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122610110882003) (lf 1117009264277127252) (lf 122610110882003) (lf 122610110882003)) (node (lf 3326217) (lf 999873890375827464) (lf 3326217) (lf 3326217))) (node (node (lf 10671595675) (lf 112163071557696) (lf 10671595675) (lf 10671595675)) (node (lf 136352328261814) (lf 8633995059783214399540) (lf 136352328261814) (lf 136352328261814)) (node (lf 105785658228184424395685918) (lf 1103486371706159116) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3473717) (lf 828739302619283468) (lf 3473717) (lf 3473717))) (node (node (lf 29140078370853) (lf 6715389547731715719196) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 9150566945342316298294) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007335) (lf 1103483075184492586) (lf 15504007335) (lf 15504007335)) (node (lf 3408231) (lf 6789149499130388987926) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 7231952421693516349462) (lf 286725)) (node (lf 88255274378863047984037892) (lf 7822230220953321111580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167501956) (lf 1008906380545622070) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108016365720846502) (lf 1103486374122078256) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 109960827576454) (lf 136347495235595) (lf 7231871364596804927524) (lf 109960827576454)) (node (lf 97318390243469) (lf 918844280247222312) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 963880279876485192) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 6272586614173472079880) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 98966515908636) (lf 828755795293700138) (lf 5436219409)) (node (lf 101716973740197) (lf 8412634126500250615852) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976631447) (lf 8486511197877514797142) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293453) (lf 5682263784414951669772) (lf 3293453) (lf 3293453))) (node (node (lf 14698143899) (lf 125357211287616) (lf 14698143899) (lf 14698143899)) (node (lf 12013887643) (lf 8265096207105371308084) (lf 12013887643) (lf 12013887643)) (node (lf 123710025162911) (lf 1103500665357533196) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227961) (lf 8781532961585907662860) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1597575) (lf 3375481) (lf 882790193923620890) (lf 1597575)) (node (lf 56628540153895) (lf 8265060165114212745244) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166948361) (lf 8412634137495366893632) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630361895557480490) (lf 134702925742142) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 86321394720901) (lf 1116991671687872523) (lf 7010591500505180471332) (lf 86321394720901)) (node (lf 7449468971) (lf 1117009263874179112) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632368042000) (lf 8043735291414593568844) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523800679) (lf 8191093033839028895752) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 12214255656) (lf 96762392526896) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 963864886713696300) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526426865737) (lf 1117012562812010586) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293463) (lf 6789077436038792790028) (lf 3293463) (lf 3293463))) (node (node (lf 10537304204) (lf 123158993305676) (lf 10537304204) (lf 10537304204)) (node (lf 864796144030826654) (lf 981883683269722164) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332287299617) (lf 1103512760522489876) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227975) (lf 81369229426708) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483200005) (lf 10470121500) (lf 7969876230037792391194) (lf 2483200005)) (node (lf 31338833174537) (lf 1026906485403975708) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410416455883) (lf 8634058116775067467840) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941733) (lf 1103512765488545886) (lf 1941733) (lf 1941733))) (node (node (lf 385035) (lf 1026932871938015243) (lf 999889283538534436) (lf 385035)) (node (lf 35737416622121) (lf 128651317035048) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 1008918475173527628) (lf 1744981) (lf 1744981)) (node (lf 16711884985) (lf 7453277314084833198088) (lf 16711884985) (lf 16711884985))) (node (node (lf 117110136283269) (lf 125355869110316) (lf 972878680488017976) (lf 117110136283269)) (node (lf 7010591510958326464662) (lf 7084369478396991160372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117012018962530504) (lf 1117019159881777254) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3162407) (lf 76971182915596) (lf 3162407) (lf 3162407))) (node (node (lf 14966579351) (lf 128657222615126) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 8043645207327418089526) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 134703328296992) (lf 15504007363) (lf 15504007363)) (node (lf 3260753) (lf 747678907372978196) (lf 3260753) (lf 3260753)))) (node (node (node (lf 188423) (lf 16644137080) (lf 972874282441244704) (lf 188423)) (node (lf 15771984035) (lf 981883680853491752) (lf 15771984035) (lf 15771984035)) (node (lf 1495239061920104516) (lf 8043699260418551283784) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1958125) (lf 666607516339306504) (lf 1958125) (lf 1958125))) (node (node (lf 1433735) (lf 1117012562409111563) (lf 8191183122324250886182) (lf 1433735)) (node (lf 12282405043) (lf 8264961094718503436332) (lf 12282405043) (lf 12282405043)) (node (lf 1098997070629994644) (lf 8486511196778003169364) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3227907) (lf 882780299124572168) (lf 3227907) (lf 3227907))) (node (node (lf 118209782210711) (lf 105565330604086) (lf 999917870841004102) (lf 118209782210711)) (node (lf 66524816023593) (lf 7822320306140008218676) (lf 66524816023593) (lf 66524816023593)) (node (lf 122060489179290) (lf 134699301863432) (lf 122060489179290) (lf 122060489179290)) (node (lf 3457325) (lf 747674508655378444) (lf 3457325) (lf 3457325))) (node (node (lf 11208532131) (lf 136354877866086) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021381) (lf 7896161326730020814902) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369543845) (lf 1103475378334548006) (lf 15369543845) (lf 15369543845)) (node (lf 3539291) (lf 999880487445594132) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548875) (lf 3162479) (lf 8191183113528157863958) (lf 548875)) (node (lf 99517413499013) (lf 810733703289798684) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217785703672605851654) (lf 1116992771602710582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892553) (lf 134701986218032) (lf 1892553) (lf 1892553))) (node (node (lf 352267) (lf 864785690750451723) (lf 6789167521225479897124) (lf 352267)) (node (lf 792728653582860428) (lf 1026930672914726952) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 8412724213885960978504) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 882780298318970888) (lf 1859763) (lf 1859763))) (node (node (lf 96766755176584) (lf 112160655638556) (lf 909820588586516522) (lf 96766755176584)) (node (lf 1098979476296319140) (lf 918828890439909420) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1108004270019068054) (lf 1026938371241181270) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3244303) (lf 6272559594774731063308) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 112163608428616) (lf 18143888236565) (lf 18143888236565)) (node (lf 11946770586) (lf 9150539922645040398388) (lf 11946770586) (lf 11946770586)) (node (lf 8265145767599913156766) (lf 1103472078591655956) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3277119) (lf 6051225691885624573972) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335443) (lf 3506553) (lf 6272631660065350516762) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 8634031075386093895708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270277) (lf 8043735284817523802176) (lf 14564270277) (lf 14564270277)) (node (lf 130307900137643) (lf 1103503967650562116) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 112711552868493) (lf 1026926274868150283) (lf 7969822192339821985828) (lf 112711552868493)) (node (lf 11879702699) (lf 1117010363385823272) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 954875279644983372) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 7231871349203642138632) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 14227767336) (lf 7231979461982978293816) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 981879285223211052) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441764553) (lf 1026943868799320160) (lf 119311441764553) (lf 119311441764553)) (node (lf 3244315) (lf 6272586616372495335436) (lf 3244315) (lf 3244315))) (node (node (lf 4228128799) (lf 117661971955796) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 9150593965840568942644) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843422) (lf 1103489670912180246) (lf 1843422) (lf 1843422)) (node (lf 3490121) (lf 6493992585651732906004) (lf 3490121) (lf 3490121)))) (node (node (node (lf 10000343173) (lf 12885426183) (lf 90164651393056) (lf 10000343173)) (node (lf 31339370061833) (lf 1116978477951549468) (lf 31339370061833) (lf 31339370061833)) (node (lf 129207314800843) (lf 8486511185782886891584) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676909) (lf 6051162634893771505672) (lf 15906676909) (lf 15906676909))) (node (node (lf 647199) (lf 112159246762060) (lf 8191327236412815376420) (lf 647199)) (node (lf 11215841098488869093392) (lf 7379508371979579588652) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1531272257522516036) (lf 1026932873683042380) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523735135) (lf 7231952413996934955016) (lf 8523735135) (lf 8523735135))) (node (node (lf 954862087049461892) (lf 100067638165556) (lf 882809985267433534) (lf 954862087049461892)) (node (lf 9076653869361651826838) (lf 8412535051706494795828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 1103464381204840456) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 6493992581253686394892) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293661) (lf 125358956118106) (lf 53330676293661) (lf 53330676293661)) (node (lf 97322144410151951708749891) (lf 7527172402059630149686) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 8634112179769926238370) (lf 1103473179177041956) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424597) (lf 7231952420594004721684) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1237127) (lf 954848891969896476) (lf 104458302767136) (lf 1237127)) (node (lf 26941055131661) (lf 1116991671687872552) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 9150503904843137646664) (lf 112713566560397) (lf 112713566560397)) (node (lf 15973843120) (lf 8191020976244990836744) (lf 15973843120) (lf 15973843120))) (node (node (lf 1695919) (lf 1117015861950873696) (lf 882796791127900198) (lf 1695919)) (node (lf 1499315) (lf 8043645201829859950636) (lf 1499315) (lf 1499315)) (node (lf 48934106488855) (lf 8486529211176512684116) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 909801896486158344) (lf 3350935) (lf 3350935))) (node (node (lf 963870386419851398) (lf 119858981978166) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115288719541) (lf 8633977045384704884788) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690034775) (lf 1103464381473275916) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211569) (lf 7453250294686092181516) (lf 3211569) (lf 3211569))) (node (node (lf 11476983971) (lf 16644030584) (lf 11476983971) (lf 11476983971)) (node (lf 125907571876035) (lf 954863185017077814) (lf 125907571876035) (lf 125907571876035)) (node (lf 56631493189671) (lf 1103489671985922086) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375461) (lf 82468069965846) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 909809593067552790) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 7379562406379015110684) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453701) (lf 8412616123096857378880) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711983305) (lf 1103489673193881656) (lf 16711983305) (lf 16711983305))) (node (node (lf 1400971) (lf 1053936877918584843) (lf 7969759141945038684196) (lf 1400971)) (node (lf 1062946280693858444) (lf 1026932871938015272) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714443) (lf 8486529204579442917448) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 6125057697579801018376) (lf 2007269) (lf 2007269))) (node (node (lf 3422724115) (lf 123155772080156) (lf 828759093828583472) (lf 3422724115)) (node (lf 1098979476296204436) (lf 8486457131592242069548) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287348821) (lf 1117010363788755030) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178773) (lf 7231790286609372577804) (lf 3178773) (lf 3178773))) (node (node (lf 1279039888305635348) (lf 123158724870216) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11732417495893667069982) (lf 8412679166894570913844) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1004422578034032798) (lf 1103483073708097556) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3547567) (lf 693635711173345300) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3416479) (lf 6494019610548032061466) (lf 1089541)) (node (lf 1035927981061849222) (lf 9150548916650155622428) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 118760746287240) (lf 954868682575216704) (lf 118760746287240) (lf 118760746287240)) (node (lf 1071986469458690218) (lf 134704670638150) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 6346382602072256233604) (lf 918844284206678088) (lf 882795691616272420) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 1117012562409111592) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 9150548943038434689100) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 7969741112153366380552) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981046450943836164) (lf 15435874344) (lf 882806687403638840) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 9150593961442522431532) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762043081) (lf 9150639026026098540640) (lf 136903762043081) (lf 136903762043081)) (node (lf 3522845) (lf 693631313797922828) (lf 3522845) (lf 3522845))) (node (node (lf 6375596059) (lf 126458065109076) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 9150611980239078457396) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 1103512760656707606) (lf 7181475939) (lf 7181475939)) (node (lf 3375437) (lf 7969732111551181389844) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11074117765) (lf 14362402902) (lf 91264163037216) (lf 11074117765)) (node (lf 10994466657705893576714) (lf 1008900880973791272) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8634058124478226456714) (lf 8486529200181396406336) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13503516619794991923246) (lf 5534689829625983565832) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187975) (lf 1053958868151468043) (lf 7453277330577507614758) (lf 1187975)) (node (lf 12953460911) (lf 8043591158634331406380) (lf 12953460911) (lf 12953460911)) (node (lf 119311307530437) (lf 1053954471447314508) (lf 119311307530437) (lf 119311307530437)) (node (lf 1040481) (lf 7969822176946659196936) (lf 1040481) (lf 1040481))) (node (node (lf 47830836371475) (lf 116560312827956) (lf 972885277557702724) (lf 47830836371475)) (node (lf 31339772813353) (lf 7822284277342989189172) (lf 31339772813353) (lf 31339772813353)) (node (lf 1558295504352788506) (lf 1103473177297993736) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162411) (lf 738667309400621068) (lf 3162411) (lf 3162411))) (node (node (lf 10625756967207516225552) (lf 14630764634) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161633475) (lf 8412616117599299239990) (lf 14161633475) (lf 14161633475)) (node (lf 1603336999258325028) (lf 1103486373316771876) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359063) (lf 882786895523250196) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740061023700435124228) (lf 100059182333963) (lf 972885277557686304) (lf 9740061023700435124228)) (node (lf 1351106279510458404) (lf 963870381587218472) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 112713499443340) (lf 8486457146985404858440) (lf 112713499443340) (lf 112713499443340)) (node (lf 811091) (lf 6124994647185017716744) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 1117018059967332363) (lf 972868784883286054) (lf 2214731789)) (node (lf 1466515) (lf 9150449846254446313516) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151174) (lf 1035944470984310868) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227913) (lf 1071931485487415304) (lf 3227913) (lf 3227913))) (node (node (lf 85232590831888008332066826) (lf 136351656640566) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565532897460) (lf 8265060178308352278580) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332690001951) (lf 1103473177566429196) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375413) (lf 7453277316283856453644) (lf 3375413) (lf 3375413))) (node (node (lf 15235113123) (lf 1026906483658653724) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 963870384271835190) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400242012121219110) (lf 1103500667102363686) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506533) (lf 7010501420816051503126) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 738675003700281370) (lf 1335429)) (node (lf 8412526040113556504708) (lf 7527172387765978988572) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 900825487046672448) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 1103500668310323256) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 1026919680147488820) (lf 792723699068698660) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 981901273039798312) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 1035937873914544200) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523817079) (lf 738665110377365512) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 136349911810076) (lf 7969849220534656024624) (lf 10403094675)) (node (lf 31339772698647) (lf 8043744281021662281772) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769431) (lf 1008926171754922074) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162391) (lf 7969660049559096819724) (lf 3162391) (lf 3162391))) (node (node (lf 86321998758028) (lf 13422805064) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953575583) (lf 8412697181293080428596) (lf 12953575583) (lf 12953575583)) (node (lf 53332690018337) (lf 1103492969312894996) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227973) (lf 747678904554356756) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 117656804573195) (lf 828746998529589274) (lf 4630585349)) (node (lf 31338833174565) (lf 8486511165991677591580) (lf 31338833174565) (lf 31338833174565)) (node (lf 99739700883462732043010058) (lf 9150548936441364922432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941739) (lf 1103512764146368586) (lf 1941739) (lf 1941739))) (node (node (lf 7527046286980775231620) (lf 109960223506504) (lf 8191237164420267802660) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 1053965465221333032) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 8412724216084984234060) (lf 14430134467) (lf 14430134467)) (node (lf 2039929) (lf 765686708812726280) (lf 2039929) (lf 2039929))) (node (node (lf 117110136283283) (lf 98967589650476) (lf 972878680487936056) (lf 117110136283283)) (node (lf 105015642742935) (lf 1026915281496997932) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930377) (lf 9150639028225121796196) (lf 136904298930377) (lf 136904298930377)) (node (lf 3277089) (lf 747674506507845644) (lf 3277089) (lf 3277089))) (node (node (lf 10671579287) (lf 119861129461846) (lf 10671579287) (lf 10671579287)) (node (lf 106115624272048) (lf 9150639001836842729524) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772459235) (lf 134700509741082) (lf 15772459235) (lf 15772459235)) (node (lf 3539277) (lf 6789149498030877360148) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13221798021) (lf 15436144742) (lf 93463186325536) (lf 13221798021)) (node (lf 129204361732267) (lf 864790088797028392) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921925) (lf 8634112159970596012096) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943847) (lf 6124985639985762959368) (lf 16040943847) (lf 16040943847))) (node (node (lf 1302667) (lf 1053959967663112203) (lf 828753595599355942) (lf 1302667)) (node (lf 12953460881) (lf 9150395803058917769260) (lf 12953460881) (lf 12953460881)) (node (lf 1098997070630109380) (lf 8634058127770183745620) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 794689) (lf 855758700689211400) (lf 794689) (lf 794689))) (node (node (lf 10256777044239291965446) (lf 126455917625396) (lf 8191327254005001420868) (lf 10256777044239291965446)) (node (lf 66524279136297) (lf 8633941016587685855284) (lf 66524279136297) (lf 66524279136297)) (node (lf 122610245001371) (lf 1103486371437723656) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326251) (lf 8191093036038052151308) (lf 3326251) (lf 3326251))) (node (node (lf 2885984291) (lf 136354475212896) (lf 2885984291) (lf 2885984291)) (node (lf 46734412161093) (lf 8265060179407863906358) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789637) (lf 134701180911652) (lf 15369789637) (lf 15369789637)) (node (lf 3391835) (lf 81369229738004) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205152083120300038) (lf 116553870016523) (lf 118753162035232) (lf 9740205152083120300038)) (node (lf 97318390292645) (lf 981890277923356712) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 8412679177889687191624) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 675614715594063880) (lf 2023669) (lf 2023669))) (node (node (lf 3288473609) (lf 136347898544139) (lf 6789194546121779052586) (lf 3288473609)) (node (lf 1387139475112869908) (lf 8412616112101741101100) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 119311441748119) (lf 8412697199984778100822) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178765) (lf 1071931485487497224) (lf 3178765) (lf 3178765))) (node (node (lf 120407194837147) (lf 116561118134336) (lf 120407194837147) (lf 120407194837147)) (node (lf 136352328261812) (lf 9150503893848021368884) (lf 136352328261812) (lf 136352328261812)) (node (lf 123710025195735) (lf 1103489670241091596) (lf 123710025195735) (lf 123710025195735)) (node (lf 3506485) (lf 7969822179145682452492) (lf 3506485) (lf 3506485))) (node (node (lf 55528357437477) (lf 8412490002516081475612) (lf 55528357437477) (lf 55528357437477)) (node (lf 7822338331541218279556) (lf 981884782781349942) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 134701583482922) (lf 16577847527) (lf 16577847527)) (node (lf 3424615) (lf 747680006213517334) (lf 3424615) (lf 3424615)))))))
set_option maxRecDepth 524288 in
private def p32701 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ce0389172a4bf497c03b52bd811a04540c781748b97172c01a52bb8c861b3295cc77d0ecf20643b351fb81fe47ea95bc29f02060ebc166474d809a01bc3a65259836a01a41919258a56b1f0425142d1853e0b42959d2130f194ac62c98595255f12f42b447918fd21e42956c31f00211d2e3a588250f191ed63ca87b48e5720cc3955279a4f2311a955c31f048629ca0acc11302b14aa60f382bf254301c495052a783ce086a952c2bb0cc91c46307808281a71c440695201809a01b43a6474780a24672040c025003e0202391c7470145022602980888e3b204c38e470f80ca034c032870f104a1c8c90052a3875e0742950c601046947de3d186f28e17034c8fb870a8ddb019404886ed25094a7e2748596903b20743fe524fa49e075a93ec3c924f9483e90780d2a3c30a8c8f0529d8f4a1ece41a87b2a537025c15780f088af026422b529985ba03c294bc065252d4846069921102b51e9e069870b0e1e20cc41286f30f4e4a5e03c80090819116e04c845aa52b01c415880f0a527109424f5291a462075a50bc3af142d4a3e1918010a5074a0c22d528d88ba1282945c03901451c4e06987130fd2205432d52898dee1d6a942c48100ca0f24942528780ca4a1620f840ea5034a0406947738fd21dcc1695283804e03c2940c70f0dee01ea38ac71501a50e663698398a4ff01940ad527d8c3e110a288c5a30a2149ee37b87c4a4f31b6469252778e16034a93ac26b059d49ce110822a903b20dc40e867ca4e31664252526f80ca090401e8076a4db0b6c1de526b8dee1dc28edd1db00fd487607e8245053a00428f8c3af05a51d3e2d184a48023019439387e90e9e08a4008800723e11c9e03286fb0e4e4872907d20f04591e3e409878ea3e7034c8f981d68ebb1fa43ae52618b464982934c06f038e140c0b5479f904a1e7a933c1e90525499608e91e48f5b1e543d647478e8e034a931c057050607a410b470d8e1a034a930c4850a23034c25285110e15497e91881d0a407079c90151d3823a01bc8e9525d80ca03d404f807924b71bdc38152598236056292bc4af0ade154a92ac56f1a5d475603891d484af023c12b475584a21d5441652538daa27b2928c06501fa06b40e88159249f484c39e524d8c120872925c7c90f2a1c22924c57b13d9491e085828705c148a6049810b050e48a2922c9b902662472921c2b104651d5640c8754a47748ec6a4524181b2039490c51d5856247523efc8370fbd48fe36f8d38a47b1c4c06947cd906e1f3291dc6db1a7148e636e8d488ddf042437751e580de07148f2475790661d5a91bc051233548d60f085f1045d48ce412874aa4631cf437bc8250ded47ee034824523f548be03380d324220582916c3d108f9318663086d518c51c0641a8700a457477416751e98cfa47a43f7522980ae02da3acc8350eb1483e907874aa41306ac0c880d301421d1e38588330dfd1bbe049804d016d1bb63d680d30dde1c52371c7470e9e1b8c37686f30f564822913c70f01a54826904807aa44b0f14069840f0e1e488e41287a6a4431d3c3f487aaa43f12542cb520d80ce4832374c06701fe093c069870b0e1e1b8c37486f30e46487603b800502b1486e04f82cd0e0220d43b75219809e020290bc06702b1485690880d2a41b48340695213904a1c8a908c723241f2094387520d8e2246540ac520b8dda1dca904c009081d2b7632a8adc8e3f20cc38f520780ce00f407e920580ee476e06991db0de5480e15e8071066208ca398c8130e614806119831902b147b68f68746a3ff06cc0ac51fd857a0d328fdc03b00ed47e641987468e5b20d439651f78dc61f0425047a390661e8a8fac73903a547ce8ed87388e9b042404047258e4a204c3a651f182b201dc8f7c71f23db20cc37951eb8e761c6641a871886d71b541b551e99072206a8c8c0992321479e376874e900b20dc40251e5866605a2110c74f01a61bb438942198432007c11051e3886202128f0c1e10451477e16691dd81a61db48edc8330e15476636a8a5aa3af01c415e91d583ce08ca8e9c1c502d102160368084a3a301c415e81e70469473e34c85310d9107ce0f881f30d251de641b8778a3971a6c8e551cd8d5a102c27b51cb85ce0c428e4c0ef0b29471e35b869506e61b228e2c1ed00691e0e41c8782903f12b426847dd903e19f23e7c82b0f9d1bc637887dd0aa1470e3e591c190721f728dfc60d167946f633e87e11056207a3ebc8390fad46ee1c5838d05ea09a28dcd1ad0d251dee415877aa36f0ef48dac2df05ae03c28d9c4af0aa546c633386cca35f19ac1de51ad805e00c42e751ab815a068a8d4c6810d99469e15b8268a34b14648d1c4ab099d468600e803107fd3e0e7c182732249467e1c5838f012e07a415c8268a33b01b40868080a33701b421a8084a3330b3c3a388330ed91e2e419878aa32f1ea48cac8130e49464e174830e81c7038c074803483db07ac0f68692a323125422d518f893203c28c6c4810945462e0368080a31304740a5518780da0434041518580da10cc04145918f46144641987c08a1b1444344850c8b1b1644076858ca30708541068034a3031a0c366517f90521fc641b87f0a2fb1a0c8bdc6510d9945e621d8556a2ef04b40c55175897212ec01a517383de0adc11d51718ade12bc2a8516f8a3a1274215c40b0855) (ReplayFast.packedGroup 6 0x4ed61cd82ef07114ece05a81a6a763089c1ad90daa003439418e9000a75f16d42ea53ad8956145c26853ab8ff61fba9d4c7f10ba9054e25e8564829b054c00e814ca74f0ae41d353a58b0211529d1c4b709bd4e8632586cca73f174c203c7f3100d0ff61fe8021080d4e7602c846f07a20ffa9cdc78105f94e663f187bb08d14e5e25b84e0a72b0ba41c753938f9a1fc42e98677099d4e4625b84e4a71f0ba418a538d8d7a0d2a9c5c4b509c54e263e784cea70f12d4270538585ce0c4a9c1c8030ec14e06131838ea6ff14542d5537d8b7e18d29bdc44d0ac54de60c28564a6ef12b43f087cf09a14dd625b8562a5330b5494c5373828a0c529b8c13303354dbe3b5827aa6db098c31b536b84c60e229b4c7bb0fc54d9e16d866ea6cb07a413453638122023c9b04199839e06629b0c5b70c4d4d7e0a284e0a6bb12b42ab535b80d21eac91191e7244e0034115448d812212343f65359803a085a40ec81d0bed4d5e02c80b8a45b115c916845aa6ab0c3402d821ca6a71c043d24f79820203d407f8f78a6a3103c8fb807aa69f010403380f7269a056438f86fea69b065404f534b853e0ebc1cb53498d361a5c10e53478b8a18d29a2c29f075e4d0e91e8791072d4d0601f841b081e4cfe8fb8078a67b013405c533b8ca211ea2aec55d22ed4b9e04f92e703a54ce6086918580a6461299bc1bf02d14cd61d781af24bd4cce0dc8323242d4cc615181e123f61bcc3ab825aa65f179c2008405085e1382996c0fb008a1194051532b80a210d404145cb8b9a172a994c6990d994c9e04981a4a64b1eb42065259864649643928228a6471f842a851ed83ba49bc8f68228a6430b9c187531f86660e9a98ec4850fd94c6e01c842508ca01e498cd25b01414c5e2148079262b1bf43e484a4a62719b43665311838e05a2987c6430c754c3623284a0a61718fc3665309a3ca4c1e00e918aa3eb1c7c8fa5305890e1c2a144c2890d994c0e1539226a6030e9c97fc2ef071d4bf617092fb8c960a5297cc39f01e14bde0e4918ea5eb169c24f52f3878a1032330c66101e14bc632486cca5df04740b852ed8ea24bae3ca8656a5d300ec03b52e78e021cea972c3d308050f3e1e78798a31f0b048c752e38c7e18ea970d23103a54b7e2f08692a5bb119405052db8d8e0df296cc4ab25254b5e019821ca5ab169c0e952d3860e0872968c7e322e14b3e0198400a5971fb438a86f30f5a4b2a966c1ed04354b2e03d800908194b2634a86cca58f13cc0b052c58fda47d2961c4cd026d4b06274858ea56b1bdc03d52938dd61dda945c2f906320dda943c7ed256949fe1e2840ea4fb1f0424f527785820e9a939c5e708051f663ec867c82eb046c0d586ff0e5605d292ec1ab031e00ec92f5235876a497a904d2090df5488691086cc87a70f541e98692a443015c1468473017547fe03b91ef23fd487623986cc8f071e0c3bb521b851a1b3290cc04f2315483e14e823d23e303e4021827323e10d3e1a7816aa413482c167434f8d7a0d221a3c3470d160d3a903d221081d1c3e038870ea3e3022c90d472381161c8a41cc06924e520de034920e906b03dc90446ed89121bb2371c06b0dc520ce0d6920690570404949474f890a1d3a412c29f23e1208e048927c904301ac91a481b811649720acc1ad02b11c460368710903306b493f4817835a487240ac483250d204e045928a80f7019403d407780ca01da03ec06500f901e6032807880ff019403f4175811a05d2114c0690451028e04580a284b3023c12c4177811a05da0bcc08d02f1103e035840e813f022c04f444181221102206c06b0819104e0358412882301ac208422f80d208ba115c069045508b6034822c82c3019c0b0415b80ce056a0aec06702b9057e033815e887f024421f40a181160282052c08b0149096e047825a88870244221480f80de48623eec82b0fb91ffe41587fe8fe720ac3f94763906e1d8a373c8250dcd1e1e41287868e37209438d47ed906649da370c8330dc11ec6419880e8f2f20cc3d847818f2e1e023b5c7970ed51cde3cb87368fcb1fb43f247d98fda1f623e9c7ed0fa51ef63f687bc8f5f1fb43d747358fda1cd21e7c819079d202640c88089003206440047bb90321eea3fac8190fe91bae41c86ea900720e440147fb90721fea3cac795102d1fae3ca87ea8f931e543e447a18f2a1e823f4c7e910291f6e40987da8f13204c3c4473f90261cfa372c8350dc91e7641a879c8e8b20d43a2467d904619f23ccc8210cf91bae40d867c879f1e641e740178dd6005a373c6e7002d1b9637280168dc31b8400b525f81fa019492f52bf80ca06ac07f82450076063c92f51e180d247828ffc11b00ce47fa95ec1ab2579490e0389242a39f1ad48e751a7812e469a229c09908a502fe04980be8177024c05d43138d360c4a18ac69b062908ce038823288ab026422a44598132116211dc071047508de0388236846b01c411a423980e208e2134c09704d1138634c84e082d301bc0b4416f80de05ba0b8c06f02e1021e03680868173024c05c40b7812602da05ec093017905b6037816c82d701bc0b545e98d2e17a2273c69909cd138e34c84e289bf1a6426f44e58d321392041c06d01050c4634d8310862f1a6c18b430f8d360c3a364c6950d9145de04a9176831702540c551938d36464a8c3c051230d)) (q (ReplayFast.packedGroup 6 0x43d21e6d0c50852430a0f2c1e500da399c7ef84291fc20f2c7e841e583ca108420f8fd31fca0f2e36394ce83cb01b40f283cb292214d4a6f43cb83ca01b4737948f00da5374274806d1a9a105473684fd0a020f2ca0a8e6b2952529436643cb80da01c472f806f1cae1054031884111de39aca548483079a13d4a728e71079617ac3358e6100da01c472f88830c3608f42f38e5c879721041e588ec89eb01b40828e5a879b01bc0368e57035a396a1e5c06d11c601c472f806f1cae353403194e5079639c4171940683cb01b4737948f00da01c472f806f1cae398c07480631cb653847368e6b2952120c20b81050d8e0f3420584f109ea079447188e1011602440468e491cd239642af946891c701b40388e5f05560a74738866b1cc123860d680d3247a1cfc8f388e083cb01b47368e630d8e01c472f81dd03ca078c72e87ef104e179c2eb86c111e923860d6822f06320df41d481d683c707940f186ea879b238c47043cba44e488c2098013079a0f2c917832529c553962f882ab244e488c2098013079a0f2c91783250642538e36086eb104d53862778856a9bf39b4a6ec41d1cd5238e36a88e2a9b71ea49119195244e002c0ad54d98d1a1a1c28754d7804600649fd814ea9ab157c2c954d38482212241ac08d10695346154928ea6ab179c9aa54cf90ca1b5443454cd835a4082a65d13d2993106c89b5273804e00649395029a99240a40c98f44a99306540c78f34a98f1c7c90b54c58d2e507aa5ec651016a11f29f3c0e9004e52f2742c3c9087d39360d993e69c97392c72d8e4903223962725ce4b1c9a064c7424e4b832a063c72554c38406176aa60c6cd297f009c00c86490bc61002a5ec6490c7e1152a5dd4ad1da152e620590b6a96f16d4a3f54b586b621229a8c015000e4d42a59c45d080952c62da85d2a39b12ac8e654af85b60f02a56c41f084a44d2a54d4a92957107c2128fd6a95301b4732ce67082e3992a53c6f30f461032a52c0270032178c20154a389de3fc29a0c3c526814356038806d1d624226844824b21a95286038806d083a10a47585293a5260bf2a4fc2ff293b50642e9549b847a09047655499a7364ebaa4bc2e5040216d49d786af23d1525642c88530a3a215aa44c849291221320b0c22f0e4a0582a49c201217d524642c948f8dae21a2a46c019004a1934328821ea91706140d05489844e217aa43c27f05c1521642f88530816215aa41c2450482426aa40c06d1da20904855547f8d5a1f648e6547d886a021aa3dd18b003e08ca94bc6f90f52107c94b534b835e4d2aa3cc29d10711b8e371822aa8ef1a3434881f8a8eb0bbc1c55473878a1064206547183ba51be155822aa8db127c95ad2b50f891d7e026875ea3c7014c8f1546b81ba036c332546988de519e1e88452a8cb010c15381df04e21b9c3ad8258a8c707cc11954618a9e05e21ccc1bd055a0e62a09c4bf07b21a4a976c0d701aa0f4402e8034a5d70a8c117475f8212020a165c06b0be2024430f81e105964bb411542cb85960964975875e85970b2ca098656a8bf200c3bb48318f0220c43604fb792ba246409989b49f1b3ecc7db84ef1f1951760388235005603c2a2dc5b70b723322a2cc4b528af1af43495455809e0212a29c3e328a316dc2e946738ce619d4a06544f87c2174aa26c1a30342015405d544b8b6a174c23394498f7a1fda12fc5bf04be18da9cfd39f0c41511e176813f062951162b88550a88716dc3f7944190061882a1fc651016a0a4aa1ec059017d50ee86890e10c3e43a2a1cc5b7286f17549cdd39b0ff150d601c8722a10b0c7484254338d324bc2a18c1ff0bb52076113881ca85f14dc9fc542d813202542b3542b8c32150aa14c53527f1509e1f294258cfa508e3e984cea8431f4c33e541f8c8e1b327c9cfa11f260644789541d8a72137aa0dc5d528331fd43be54038126025c16d9402a82f0b9417f54158a5a4e1aa09c7e9247950467ce81911e15503e0ff93fca81b134417f87810fa9502e0499409812a068aa03c5fb0d2550169a48294a807192c14954018fea174a9ffc1ff275d4ff62db85d4a7f71a6c36652af81320254957525b807201e492d8812a7f31ad43644f37832a063c79b4f4983263d229fbc2b703de08d29fad1ef242d2a8e15893ec952b016405d4a8995462a541f08a8889ef19c433b84f6a7e707d40fb8692a7e31a4c0fb838ea7df023c14d923ca7db079c11a53eb80d2077437053e98be210429f3c11b24214f96048848b0fd94f8e15481bd244d457e07c81031c99081612081dd0409428e07f8101214541e68af859b0b4e41e28afd15f0b4641da9f0c10b050202ea236c46d0d994f7e01893bf22ea052a9eec06f0a194f6e25e9378a6bf14b425a935ea7b316dc2ec48c580be4b9245cd3c901e202541c748b7917222dc1f188c491730f941ef88b8a7af118422f8f16a7ab1f3c403533f8db2259a31ed33f08190cae31e864308a50c9e193867506554f4e01c846101414f4620f8410a79f153c21f53cd80b6053a9e5c7310e0a0282961c04925854f2604b82b901e14f1e089811b1e0d48460339210a5134a2412b53c584de4f0e0f08256a783017c01a53bf8b8e1aec34953bd85b219440578292a7770a6c0ef826d04b14ee60df812502e148560d6921502bd4ede35b83710d910a2e145810b0175) (ReplayFast.packedGroup 6 0x35c013801905c2192c9d983ff10ad1fae0388df1262516ee0378db1262512c607e803b035a49440e8925f06461cf4120914f0e3642cc09b84c724e510f671a9312879f0c844224325835a03f437c873f291e074a190c1e503c603f406b807100de00640c68195031e0c8487a90191f1241240d680b704d60c9491482812186443493781dd05464a22192c06f203201c487a912711c647ec122928f0de6454c3ab838527864432190c1e3032a06340f280fd01ae01c403780630032109444083211b623ffc7949013017202dc237826b2626405c80188e3012212048fd82450de61bec3f6920b03960b32190c18d03c60794212819501ae01c400c83211ece43bc05c847300e237c43664321835a078c089818d03ca1094440819501fa00ec03187eb1b024c4c7ba88e323f6091440b928f0de61bd419283211f021c7c1c288191eda023c99885790fda12c421e85bb079d1fae0f287eb01ae006405c80b70ca211bc42b47eb81ae006405c80b70ca210543f5847491c70a7415482a3223a0e148804881831e063406b80191b7e40a4822921d017118be31790d510bf090484f44f7832a13da2bec0d700320a0c05b4579811e078437244f781ee02820f2c06d1de2358c20a86cd0c922154a5f93e71dc6117c77741e38af213dc03681e31da23b3c20b8ed483c713dc2bc8e671cda07940f1856d082a01c4037806d00c62204363854b0a9215f426c8e730a261ae4740885f1dee3b8c7588ef109260aac08285a31082238c47483e1250d217e27b85791cce079444086c7082a078c2b6806f1cda15242a584d90a261ae47408e7300e201b442f84170b463abc77685f111d9217e038806d1d6a3bfc2f8885e9d0303a4073930b0cc939ce0368e719d1e3a4c20b8e909cdf0e147444e6d919e078a734c4171d01399e03694a91cd52206036802300321a6c34c814f1a9920fe7588eaf082e3ad22bcc071107e220421290f50af220fc27b885790ae1b32477d2e100ed21a635c85128af315e4440842509ee532a2bcc1e51102109441f81e3082a1b1c336856d00de018c80c91270b5e06ec2a4883b10b213a4733857910d1237613980a2910320fc27b81e31102233e2b685ae9103455472c85a310b120fe20f841b09ee07941e591368fd70b2c366457d80de01b40d881bb1ce513de20a82cb298113d63ea878106090f3639487eb0af907960f1856d119e23bc1e684f509ee16ac0f244f78ada4f7420a85ab292913d6036856d27ba01bc7788ef31cfe166c27685ab11b90f3627b856d27ba01bc41f84f5079a10a480c912709da22021e6c4f50ada01bc01291612252406c2128485048a0a748ab9355079a16ac83e85a3108220ca41fc56d27ba01c40378421083e43ec80e912b091e018c0dd84f3107e399e07f8245053a1fb490886f3000a01da440c2451101233e46788ef91de399c7f084291fbd399e210841f1fc923be03694df1ccd13de27b88ef0842395e20f914691df44fc470c4292279233e2ee931290af38d4315c4251c5507962b693dd00de01b474a8efb1d06168c27988dc83c718ac0f281e310ad232e0f088389187080c18288b7a832176a42bc4210836107c20a8e41298245620f2c1e503c618ac01284f510ae109c2149155227a4d54a6990c290af10548b08e37084a53048ab4827848247b2317c2c3048a4352315c1e3082a01b43158ef31de2108c771806d1ac65302315c06d082a18ac6b48efb082e5304774462b80da105420e84191dce01b46b394c089ef01b47688ed7083a3b52278c23d28f10b2e01380190d321a5c20141e383c6079420a806d004e006427882cb1dfa105c4778eea859707940f184f1082a13dc20b82cb00e201b4013801911de3aba165c2cb0bba1b32165c48300de01b43158e7d1d1e06b43178ebb0546199c9f3866d1dda3b941658ec28c5f039c012864b0c7e09a2315c4dd2949177601180190d361a640a744f783c601b46b386cd0c9213c40f1806d03ca3b5427b84dd1dce0f1426c86c700de3a0407480d700c6009c00c85dd104e051418680b91d46395404588571df2157c22a8e8b0c3a18ac317811b1dfe519475f485788c62152413c06d004600640a4882710ae157c0ce8ef908c6395242bc0e901ae009c2b4944d0c8a1152413c8cb0daa233a2eec1e300da0794a488ed509ee14b407480e50b2d13de03686c71ace10540118019029e151c36683090a0213f4a5286931dce177432488b711860f8446944f180da078c1e58ed083c752440f2948f03c613c429d94ce89e3106c21283db00e201bc0118019299643d480c814f029641ec186818d01fa06b472b90c283c7079420a80270032078c47794ad226d078e0f29491291e39a428a8e6d0d3214b429d84dd10ae078c36644098dba21420f1c8650d4620ec07e807100de018c27b9155202a43c4205840909e21b0441381e311c20aac333915c89ef1a8c20f86c11052209c3f887d709ee174c323885c9cdb03f420a807100de008c00c814f02961a6c186818d0d9a5294737841f202643bc73690b69cdf03f4038806f202a43c485d8e6d835a395a734c415004e00644778e589cb741ac20f90689cb341cc20f907491df13744774e57a5c249ba47ac6970c9a1b32478c241215923be20183ff0c9a535a471c699283d220e47786d511e113d603890f72942))) (q (q (ReplayFast.packedGroup 6 0x2f4440826905720abc45e818d012242847508fb5211642d41228eb920a1225e0c2856690e721d41da889108ba21cc06e845708aa00cc01083d107ae15943258863017e067427288751122117405f8647043e225a439c89108ba192c54a80bd0176007c010805710e6116422a80ef04d2225a468c1850aca1a441c748979122023c3238897117a426484a85af2096168c47583e511a122f67638895840207f444a4897811a023c0c29038910b2244048808b011e225c32388f3040609ec3b0876923821ef423483db07ca0f8446b88bd1ece216c44284df096a12dc46f48858a7a1b6c47d4873804201549c8845890c7036c06e8269006611521dac86310ea192c32383b510e60864336808f0122424c0458f6f0c8e2244325845d220622140848ebd04963b1a442c08b011e02447b78003018a02f405d818d009a418475e824b246921ce1da88750c96220474380db04d2007c0f4866d03c7191c048808b10e6078c7978f5890e7191c448845d011a024408480bf110a06741c288729d0f21d43258881076a191c743866d0432022c0488f5903c6191c797cf77047a3b1a759c499057603c2743c8810c8e224422e80bd0176007c026805700aa09a415c82af10e5221681a90311d663b1a439c18d0122022c0478e871d6622144398f391d8f221410188729d673acc750824521413ace11e82411d8d3a1e84590eb1f8a435c82c8eb304963ae21dac8750c8e2244325845d0182000c063808d0116023c24a845508ae00cc01083d107b2157c10f8f351e5e40bc81c903b01760a2c084903d206e408c7438417049601ec37d920b076a0b4a79ac08d0116220413480db05720aec05d838b1e763cd4796868b0be2181c43048978c96225a472c8e508d13db61c283bc91cb1dac3df48df8122237c8b888e49ed3080c13d4f678a7216aa7a4c18511dd231e0f382329123191c4488649118d224632488909e8b4d8c10188c9a6de2032448c64b0116023c448863f0406232479cc27b27064d8a452c2ef069122863f985d4911b14bc26f48758c96223432388a10c7e22949b188070fe616dc2ea81ff10e93ca6158823884a7094c9d787f10ea53be6017801d04391e9e3d38003001e18f2777c11d003a00c4776d38708053bae19682369dcb079c11b432b865618da75fc0ff0dc53aee348834c9d7300ec99a4e8f85d20e2a745c26d256d1b8e9a886e28b2712640e485929d0707849754e8180b6054273dc3e527b104e609c8f49205939ce1c7827f233d2a1e1f283e3150d327e64f83e119a533d667a83e519a139be0368109231d39b621485a70949399e084933c93f7013c8c449f784fe27ce2f389f183d2086a477c4b70ac923b62e4803491d325e44b2835913dd238e1e3845f087d22060f791a690bf4224122885e90b303f403b4857892a5352422c84510ae27ec10089fe90af07f40ff8a08908b27c44fb820313e520ee04c806f068a0cf40f9869307b200d23f5c11d065e05a238ec26305211c5e34386810d1a07cc317c2b1046916ee02c80b68afb0434a3e43cb8be251ba190c195064104d6341867f0a2501d609a83cb00e915e625684ce89e3077427844b18a9a163a21ec55f03150c9603786830d3219fc2898540851306b4081921084af085c2f4422584ae1d749f741e3811602447b44139832a063c79c4135a91e16c442c407580ea01b476a81350906078c0378e7b022601c475680e701ca018c746883b035a0414a47813924264ccc0ac8ecd06320894069873f03ae0ea41d3422580da01c47568225109104e6036806f1cf606b40388ead00c61cf491381d305520a8c0c78ecd1cde3ae203ac13900ea212209cc135083e078c0388019004a04e4a658e1d21c649bc8fd90ad222e179c144821a82730c9409c84150596009c00c846d0802178c366413983c604d420f806f2016044c03890e30dea1c64379803b082a018c0138019228a02441e493eb0af242b488392730bce131c20081370272063417c857d291a11e2204c1bb079f13cc0ad4325826a106c20f9136864309cc04f41e58812219209ac13503ca41946e4931283cb078c03781351fde044c038905703ca47ec14e86f30eae1c7c999906f06420c947a29029070a4f1482f432583c6079409a8321031a01c482b91fb0df6482c14e824501fe035c00c9275016d0c860378fef022604c4038905723f61bcc38f933320de1bd43a287190e0200ec09b84c720f601c482b824501fe105406b80270032109472c927307fe100c827845d0ba2077405082071e8a09ac13680b720be0e140d0413583c60794038806f01fa0c8409a8325035a3ffc801948f23f61be439f83b503b10c960f281e300e201bc1e790f52032449c19291fa879f07940f180fd00761054038806f084a523c0e9873d0dee1c6c03b862f087a47ec7ff83cf21dd10f6037912120060f3e9398113098e04da09ac32103ca03f40f1803b0262035c038806f079e10f4a4781351c32437c80494ad035a23bc0d39221290104d6a4781e50642078c07e803b00c616ec08981ad09620edc0e9873d0e36484c09a928b02b112c61e781e5087a10943f581e3082a16ec089832101fa00ec09880e709620ea442284c7026e069c38b871d248e1c7c37c933324de42ca422c41503c60794190843d084a0f3c3f585bb022612c41d4813101ce) (ReplayFast.packedGroup 6 0x2d82859c0310042053a850c80926c14266010821c81d3009c0745095897e00d2845d08b26cd424e0b9935ca117125c22d83d1297903a6074845aa11314d483cc6b50a153fbe2dc86a71fdd41d63e987f6a0c312b42dc86a70c52201c40587dd0fca0b8c830935ca0e720a43bc87cd05fe41be33d84d0a0cb45c48e193aca0c74f54268506182e60e2a27ac4f509a1417e29193772071416640387cf0ffe134c26884190be9415e3638e8ca09f15ec827503d949a33ec5638d45207a303409982271f59414634a869307161adc1d3504f881645a2825c77b0609412688b90630b46446a822c6950d66181c34982ef248540f656382011a8140ee09989208a270f5c01886950d6a144ca0982ef02d140e62569444a06f00d417b903589821a4a818c6b50d921434285869122ee4c7c1c550178b6e405ca29502f895a4d748e184ce94d729ac816c5b72047405c2e9501d8daa287280dc133121529ae5358b9f17722ecc5a784ad0b722076353865510393db6083870a913b097416d8fff08b6009c0108f6d20360a5c16d8261113a087280dc2db1ffe026405780f10d9a0e7c342838a9fff125c33740639ffe018a16cc2d9052d313662686d90dbe34ba626cc5d0dae313280bc4070c4d3ffe0c2917d0ac93fbe0cc8628986330c436c86df19d930c661886d7186d2d5e5c886d916ad30ee20585f48c5316e432a862896b7310436b8c3a91ab23545d886d916b5318e1f191a480c7018c6d34c5198a21b6491f4c5198c631427f3c53f0b55369e8c085649b4b0d54a0b4c638dae318a441c359282d018e2d7806290db36946cc86d31b4d0c9606b80af10d90b2e17281998fba201a031c6cd04c206240318199088e112c04c847d11060c9416580349fc3019c90a4fc58266245a441c69511053dd64c0840b131135f620385d49adf0d645e44d4b86b20d944934ceb89ea135261ac6d51869235636f86d716c5228e08f8150913f148c28b8992913b19bc15d86090cc9226e28f89ae80c706642b084470896095404c826b03120e1c1c282610d9a018c192886d806a11f4165c05f05ba0a5a031c67f08720064037807102a20d44289807100de01b4031869508ba11f41ed82cb082a226c44e889f10da04cc36d88d890db01c4037806d103621b46af8d570646353a44fcda51b4236646c88d4d090a03ec0de82a9286922766be8d4b1ada36046c28d891ade35dc0de8101091e044c27982a92421226e34b86951136227c7ba88a3113a16dc31384ab2712201a0ccc447089611bc05980af03320264366869511060c92469cceb0daa33b2456c6d5148521be36a8bb0864b09740c380f083330a0404d832502e6095404c843903120e14130803511aa21bc0cc8fab11a506662db8627101a1cdc0cc83bd11593eae34b86cc9f0319ec17f4f5792c6373636a8964864b0a040c4815101321b3433782bb0cca183c34a8261006a0c947ab8dcd1c813d5e28a8f570b36169c83c84cd1f553d5e7ab915b0b3e41d27bbc69f0d4a2d4a7bac5250a2e2e626e6cdcd0b4639127b7c6d516c53d5e2668fe70b3e3e9a7a9c10128d93d3e02f932e9e9b03dc9734e6d820239b2190c10306413d2e36594049e77040494b4f39848e4ab279ac3e128953cbe08382d29dd701a49f14ec781fa074a75ec2a924b11bb608086ec9cdf024c737471d8c8a1c7246ec04311b93ae612394829d4306dca304e878d325162102c03d040927de24893e891e703ec96e48eb80824d32471c0fb26351d3e082874e904b040c41248238912208a410c2a71041206e01c881a91bf07c477548d780be27da460c48111c5215e0e18856917b070c21e44f7808213da12fc64504bd22560e492769127049499b4891821a4c220acc06702b1204e07a8812910b0ba41c448758c824df238bc5fd0e2d15760e1855c90e7192c31f864910c621cc06e80bd01762344010845890e7192c31f864910c6115c22a88d1004202fa431c863076a02ea060c63f0181031602b821e81830314060808b0122192c323887510e608647ac48738c8e192c45e471188ae115425b85a587a21392060c8750c960314448845d0116023c32380c101ba218c22a803300421c42060c0c1018a022c04788750c96191c10c85a48e23087c2d2c8bd1e99030643a864b1122117406083b5803e0084064c26901de1152060c8750c96220432380c51122117404580c1019203bc15d845500661c4410f88bd10c23d5c7b085f11e9503264408647112211740458269006607a422a8497117a3d5c7b08f4b0be21c4443040c1876a21d432588810c8e031406080c9018e022c134821f05760abc45e8f5b1eae3d847278f4b1e9e107c2f882450dc50ed643a83b50c962204062889108ba0234045803303d2115424b85a51eb63d5c7b08e4f1ebe3cac7a5841f070a17c47a988610da6183c46045a58c8e22f443a41e38be21b8a062c875076a21cc06285af0212042c06d88850c96224422e80910116023c32385a5014e078c888910f20c2168c4498f4511d5078e06d8885110209a40f481e28b4b03040018091011e50f405f801f00ae09a4888909322123af48879061112a109495a874e818b192c448864708ba02ec02b804d017a06340608003018a024404788d72222424c75e889520c201dc37c873f0b4a074a46bc45d0176015402b804d003e)) (q (ReplayFast.packedGroup 6 0x290635d834c832f3eac0cb91090b5e4b24456c8ad14814a263f7880324bd232605688c8832f065c92992c91a9234de36b85af1a6d41be44088a4a09741bc1814197832e4ccc99e928b20964ddc10185af259216dc09993ad0dae4a2460253ad8b6e4a24607504b8b6e04cc21c93770406412c88086b728364e26182830306a619ec364851509a241d42ea537d8b6e506a825c6cd276a0e6c33f825511024d84452880706a6412a9bbd2c90b5e2cda9b7c60f19294d5636c89eea69b0d84564528ba5924a2a99ec6d50db64cdc9a6933d040629ea9a8c6531afb35f43104a7b8b6e04cca0d8883060a0d9453d534d8b6e1b6c36a86bf267a080c4508439100e4d8412a93b522014cf62d78b38a66f16bc6975333a6664b244b153338daa1b6c2d78bb095bb2b745705331976219545d5532f88d251242ec4da58ef6369298fc3e5013a1efa98dc7f528a14c26403877b06054bae04e83e525cf11a4a249450a5c30b0c329866ea5bb015c05f52b78b6e080c95ac2e5255b0d64a1b52978d9e188250cca2d0db22862947c359273639ea59bcb450dae2cda945c5af1a59305e6268c5b1fce305a944c2e528360c0a943c3571589295e1008a56a4ef0d5c52d5273835a484252cc35714b11efe09984690f721efc3e7873709a64dc425481730ac9447610183e5223949be36a86dd02662be459f8b0f276a16dc1f28aed293a220a12bc0330042095a92fc5b90caa188292cc1ff14dd49465c086d916a949365ae86d9177121be36d886ea03b1b545dc40c981920ed4431901ca47f1b5c6745239963a1b5c58a4325a4720c9436a8cfa864b1b546578b1d064a33ca91cc6d5172148d64228e7aa43b28b436b8a26947b291c36b8a3c915b1b6c4564cc399861b5c66b51ed968647b46065215a3f61b5c5ef91ed160947ee5878be523db080c1728302998b331436b8cd89a5b350c36b8d2c997f32fc36b8ccea34f2b8436b8ad896ef2e0436b8b76a3472ee436b8ba8a2bb0bbc1cd838aa03b0614464c14f03490c96101809d11924d82064c02f0062032212bc3d907a2095a0cbd2c9064a44240cb901d22ba287280ec3252212065c80e915d16b54076884901c8f070ca43c19416a2d35064181501da2ba3dbc366869722d204cc50dca1b0dba40728b4d169205a469c36c8c5b07ca468c1008a82a34f350c1f291a304022b228b4c6dd0daa30ac62e83e522d2468e73d918f8fee1fe43c087d322fb456c181516984022a126b7c3631add457616d8fff05220a4c22a8057006602e406d9367249a19928adc67b09a544a63e984d4a23b39ec66ad44908d1065e19281972592287416d8fff08aa0f5c2b2838524d9234e46986d70db633f20cbd2c9032d293e12e82ef28ea0e948284a4d8dae34da0cbcfab032d1b461ab8a82832f0c94884819716b60b6c7ff8455006200841e881510da234fc5df8cd5223a292a368c6d51a822f0466b911d1499065e12a8325221210e436886cd0d0615940b9838524da3dbc7ea902d032e286e52786d91435065e099819718b64d841f288070f9e0ece9bf84d4832f04cc36c8d4326c20f94403880d0ef61f3c39b84d3032e19ec1d982fea05b30a47eec6d919b13f5636a86dd185640b462e46d1864a44243f182db1ffe1154018802107a205448948baf0da204cc520ca4f0dae2902368c45507a2095421c915b1a5a331469d83e51fba1b447ea838507ae15928adc6d71a8633649b083e5100e3f743e7859d09a92ebe5e186d7175d44a636d86d51762331c5218d2f223b0f940998d9b0d99446e26281890ac9444610093ae9e6b127479a510f87ca468a816c3e52059443617793bea21306146d3462580c60c943129107a5924402881c6850d990c9603192c90d9a1a5c19291018b5e1f8a421c18b260121060b985548c4b0b6c14882931ffe486c22d868500620e3c1c481c103150c9622380990d9a0b6c9de86830d0a0a441498565071202cc0c3839d01e2009410e40638c4a111c2258063013209741308da70b5e06240c3832501e2210c36b8840a117073c4ec504f8d72181a818c09922ea137c27083d1027a00d267fc655209d31862bd85508b4b026401a81490b4931562ba8cfe98a70074010818b01da116a625c80718931fcca284c43823e0522031c0630c4b189436686952116287461ac6cd0d2e1a5405a843921161f8c91694bd0b5611141ed842f0a2a100c02e81a502e640bc44ec89d0db21b54624489d98961b7469346258c4a22749648a1d943a1b6461a4a1d986e1b7467e46298d6a471c285850d097e130422d80ed02d1189612e82550872227486a862925921b342d586970a2a2d6c31286d90dba349c6a18c43149d189650e86d5143631240998624943b28746258c5d188704cc256906326c12d6e63086d9247118a662886290fc71f8c36d86dd0daa31523f1c7e30db21b7c69d47e398ca1b5c6294629887240c431486d90dbe347c6858a43095a04cc3068d350b72189c40387cf09a2146430c8c948c532d6c255910118aa310c2bd85510fc620243068629189d440636b8a1d189604cc8325031a062145488086d90dbe2782880d0d718aa310c7e28625895a18942685031a0621432312c7d10f9620248e0862521d71b3c2a850318d6a40c4364816706ed435e36b898ca1ab4b247b7d0b50dba3dba85acbc30db2) (q (ReplayFast.packedGroup 6 0xf441ec83d70066125c09984391086144c52790450c3225249b09017100e2f6c6d28c1e9293333c6878d3d193a102c1ef8fd6908740b45648d430f6f0f941008a0089eb0ed409980c90d7e1b5436d87b7220216bc59c8d1f095a210c30a8ac1192a07f41b2852709e9210e36d86d5167210e469785b704064d446978b39040628041f18c950266063453d860f276a45749fb8d3518a6228c10c87bf9f5a3eec2f88fb28f6f063406484390c4a115c22c80ef01da125c7ff803107b20f449b3819704aa09fc2f48fd4876b06340648dcd076a18943df90d50872194c24b845b07ae0f643db85b70c42201c40587e50b5e2ebc34a8add12ca1b5c5a68b9d0d5612b42a887dd0af60b8c5ca86b50d251efe3db92c90ba208645e18adf14de07fc3668de30d9e37923dbd2c91f562eda1dac18d019210e422b845901de03b424b8fff006600c41eb83d903160ed41348561a2060e3a1dac18b26ce3dbc9288197208a41443098a4f04aa0b8c92683e514d50c960b982e3071d065e0c581968333497c5d090391755065e421838c819306640cb86490c8e21cc32580c9076a0c9458c8cfb195628bc678809d0daa1b5c67c8ce91fce0ff463c814d248a0f8478b4325832e192c32480c9033224441da8197033210e419285610b6e1edc10187bf013a4cbc1f089bb0c32264248ecc31143a3f9c63e86d918251efe32489a08f6f192c4a145618c8e26d2192c3b50332065c32486470c9610e435f8a1d0daa33cc58e85b704060c949da92b517dd0c9612a8324876b065c325864901920664323887308722b4c5ba8b8d140e2e445c4809d0b6e1b545c786d7170e3f9c1fe8b6707c211a47c287b70d9e51021d9c25526c106660cb86490c9610e40648199123a19244b083b3076a4c7c4d443b58c92191c6658d41013a1b5436b87bf1a7e34ac1ef8fe719310ece32589488333065c3258649019210e42b083b303320ed410183e51cf628043f787f70ff2200c3e9878122fa40ec36a925f123e183448d43b5832e192c32480c90c8e24640cc85610766065c3258647087204cc04e87bf07be0ed436c86d50dae305c4ff8add0c1a191c50281fd14123f9c5474a098c8e18646474a058c8e280c7f38c9714b22f5a501cc0114b234a24ffc64713c50ed60cb85610766066421c809d0f7e0f7c3238c9d076a18646a143b5832e191c36d933683330ecc2b081970c9619240648647033228a451685b70406286436a921d14563f9c56e8a1f14220f8c17286ab27b21fbc37584a90956422451241998ac20ecc0cb864b0c92032432393e70d9610e409989ff033216dc1018a0107c6280c1da86b3271208643be814d10124a5c7dc43b58daa446c662902d18de0ed45f185ab05ca1aac299830325b232da501c6d70db219243258a03140a2b745048fe7179e31ac52cc2e52612497a504c6d719824854a2f925e940b19246088fe71849280e36a864919a2331492f88070b561dec3e785152095066621c8cbf0db21b546138ccd15ba2f8417286ab14061834a2d81991991280e25484ab211232d24ffc1330c92191c3258ccf040627fc66c8a0107c618646384a018266463c9ec49ff8b6e10e436e8c2b0baa1fbc3fc88030f024d848fd88d184aa4ed21d9c561032e192c32480c911a20ecc50286d50c1a280a441d1290fed0ece4ff8a0107ca065c325864901921584468911b27ce1b2c44186d514120ed430681330c962cdc5758a59282e1dfc3e983b294131b5436c864b0c1a2bda441c439032e27fc2b0864b0c920324468911b0c8e4f9c3658ad115f20ed45768a09026649bc441825521421df2568c64b0dba28263068b449403065c3258649019215844688b0f0daa183458649ff832e192c32480c90ac223443238b3f0daa46fa468c6470c9610e446889ff141228045688a0494130f9432584390266282436b8a0b0fde1fdc40187d324be13549bf8b3294170f94a284a0982661924323864b0872282457c8a0b168a2b745768aff0ff21e0493b941695ff39ec57dc20114b52b7617793b507361adc1b988810691282e1f285b724de09548114a0982660f942db864b0dbe2ce42e985ab0fee145489449ff8c92192c5848b0f24be201c36a86d70fe62c345828fe728a62bea468c6490c8e192c5838b3f13fe2cec099925f100e1f3c36a86d7167a2cc47f38aff07be469426a84d31646145425490788ac3065c3258649019210e446885611412283c36a860d1419282621c81970c96191c32480c911a2158450492eb141529b600f9242941710e42b0864917021b543068b7e94132ee436a860d176d1586323864b0ac228245368a0f14162b4692f88070fe648d2536c3e5013a11a43dc87b70fe6200c73d81ff14e2497c5364a098ac219245c08b7b24be201c3f98b7716da3f9ca298b648ac319243238b7917722ecc504925f013a202c3de8adc876b1aec04c915d276a15841da93f3221a00d2468cad1032d032606488d0a67b1adc1b9834896db16e45b6909d87ca174a5b6c64917021b545bf4add88d21b548d183df176e3f9c5b64adb8cda4272568c6490c8e192c21c8adb15a22b841f28add0c1a1b5456f4add8c96191c56d85b715ba4e7a3ffc8070ffe17d26bec5b7040635f2999c2e50d5e1baa61dc5b90caa30ea0cbc1970b5e4b24469528b85ca0bf20ccc19924bd) (ReplayFast.packedGroup 6 0x1a6436686490c8e192c0b98439143616dc0cd86db198e2ce404e8203265e0f849b7419b8b6e1a6436686490c961b6c6638b391a6a0274101932f275e0f6c3fb84e50e6a04c40cd4a6b80ba100252cc09d08d2066c514c3db0262139250fd41b0609247669d925f1a65032602f805b09c9018e03180c90b5e48fc67d42578c8e095a289c6492591032606486492592287a064ca1f00c6032421c845708b203bc24b803300420f5c1ec83d10c1a293411d86130a261864508821f1452296436b891d19de2c5c5f58aa518ee32a4673820306ae0f842d586c72151247692f88070fe616bc48e4a5999e632bc58e8bef18fa33dc55483e10406089c843491d99ca2c549ff8aa08a27032422b8a1f01da116424b860d07a200840198063149e087c2898b57123a296436c8cf3195e2c7467b8cdd07c2080ca5c4a59985e30dc6198cff1859293e34a93a0949b1a5417786b70d2528a65c88b8916ea2e2c5b3925f07c2312a512c64708ae116424b936704ad287e03185af11a528463259366941308046ea4a0185de0e42439d4230fed210e1f28a0089eb12ac68042cb8406080452940638b5e018a0ccc6d512c5018e031864b0192192422b80ef08b200cc0108647043e0f4424b843909ea18340cc8a090596210c6288cc30dae2b741f28b351a6208ec1019087218217c485b48438dae34aa165c6191421066606480630c92116422b849709ea183432580ef006609a40108647043e0f4443984391086066436c86d70596287c56e86190f32080c51283e521821b3c85f4a25998231a432a83e32181287e6278af1184a195410183e521810b2e36b8c4d1a3234a456e84ad0b721a9c92f82cb180106660cc87ef0dae468c8d38b7726620f9473d910b04e23e1a421c64908b2115c24b860d0c9603bc01982690042191c10f83d10872287c4f2884315ba186411d8a03040626b41f290b7217e42ec86090870b4217c469a48438c92192c4218203144a331c1f2911d212209bc56d4a258dbe30ac1f28a28943f18644a444f589ea018c32580c90c92115c0778459006609a43238a25064a1f8c36a86d7276a34b46628b371a3a30142db83e5040612b417286ab143d28be1198606944b115c0778459006609a4010821f07a20c943f18a1b276a289469d8cd9168a0f941018a29a17e168485d4a258b6e1b6c59c8d1f198e301c10184ad07ca0b943528a1fa3d24f6250dcd430db634ba504c6191411018e964806294330f941f18c6c94232ed45d68b7d17763cd45b74a099a8234e466b8d451e6a3282031c5af00c613d2503c35705f9018e9648062940b347c65e8c8d1e6a348a501cb3916062d0479a8b0e83334704401819892932ec45dc8b81177a3cd45b940639f56032403185af129126a665186d71925252636683250fc610e44a486530cde08644d48b371a5a080c6f1881d1bbd26a616b86cd013210e436a86db1a5e347c5608b3904060d949fe8dd50fde0edc8e09093237525264a48b371afa34b24a4c6d50db634bc6be8b38903b16843678d3a864b21bc5d74063864a032403182db113a1f8c2568a1b0b56145461a881d205a16746a186d918b5207636a86dd18ba1674615406381923ffc03184568f6f017c20147678f72119a314d171197118961f293928b3b0f941dad31b0fa2133a031c62500c650fa192c325076a184c2d784f5a4761b5452643b5876a0c9406484f50f6e2b742ce86d70ece207409985af0c52300c10182e5157e0c0c3be87f527fe1834698481d8b5e2eb23b3c6d70b5e34aa2cec4391a4a35045e084ad026647b43bb877f23821f4c2a884d10b3a1d9a3dbc3250f6e1b5469b47b7864a352436d87678b5e34e2314c43916562cd4832905f164a2c0429b862889eb0c949648b5a876b0c940c680c90c4a115c24b9367076a184c5ad43b58192063431284590062115c07780ed092e4d9c0cb802102a2062c1ec83d7064a2d6c7ff869520a2144c527860d0c3209fc171868b28c60ed436c8c4718b2306c61e8c5f095a14642bd94b6876b40f45e04325819210e41da813309ea1edc2d7881d04ae116c7ff86090c260b0c30a8b37064a1b5c6998d1d192616e432a86a724be12b482c43259a4e34ec5648ca3095a07f429184d10fa21f2c3ea876723821e0413b935d06060954192481d81921edc88385af09ea0ed44a486d7026610e44d48add0f32280c2db820314020f8c50284ad0c3218345ea8a8d19220b9440e4a058c323222501cabb03fa183450147998dae2ca45738b31095a0b9435585b70f321f7440487e121d618824d4c6d7166e34b41018a0107c6324c2db860f1a664a242ea494981921edc88385af09ea0ed4099843913522b745028a070b6e080c50083e30c3232544a48c8c940f10e46978d211812419425682e51a1e18a428a92872819281621c8b2f16722cfc57684ad20ca16dc1728b270c52145493b84d10ce650824d4c1330872349c59b8d2d1a76080c2db89498baa12b43f787f723821f4c2a8859d09a1210e57c86df16711ede27a83b5031a032421c862508ae116407780ed092e3ffc019803100420f5c1ec83d126ce062c0a8819704aa09fc2f488430db21edc8288513208a186417183811292405c60a8c1909563fba4a4cc4520c2315a3dbd02d15061edc62d4843831a115c0778459006203b40cb82550316))))) (q (q (q (ReplayFast.packedGroup 6 0x12bc5f846f18de21fba439cc23187229fc1f284ab10e639ea5b1c2e9028a0dd41884b1995ba1a540c28b190d6a4f6c25e85890b164ac45e782f702d22d8a568c2ef15a22292622cc1726452b7e0178ade986f12bc3588203252530d610182e50dd61fbc9fe4c3381324a0a613c3e3284904f656e813c9633061458c8691144a12dc5ca4c25964e080c4504c1785ca1ac43ee4c138cda0f02608c173034104f635a84b50a62138409e819b2622143a602c7af0fed300e298938696c71ad422a850f004214c45b14c018d2a0dd498983c097e346f48b84afb95f62b825f5c20307c24f625f0d0630c452f5e1ed85d8949315c42ba89be86ab29241aa8361124d188e2db862297ab080c13d8bc127f92f3e9f88a24963306149bc856912922c625e0c76b0ff12eee0c2856926f2111c4a48594976b07fc4924bb3840650e25d8c2270bed163e24a858e975f134c83a9450876710ec1f28579205e1f440b9880907660e3a53fcaef03fe29fa5d6d1c10fdd2eae1f28579173b41d42ed4b95803e00bc5b14b6f85d20dd45b74b8d8342068c5c5c055029d2cde4d68b37133d2dde36b8b7717822cdc5b94b6b96d626425b6cb6d132d2e2606e8594970f12fc8c14b7d825205b25bdc49508ad2de621c83db08e91c6638c87a496df467c1874b6d8a3227025b5c51d135d2d9622a802116c7053c0d04aab97e22c7c5558a0785ca07f45034b57969a0364a264b4d871e4e9c1c54b41892a115259dc3df234928860f48a20966f12b421d852307be127426784670f771eec3e84b35895a45e2599c01f00660ffa595c255013609ea294cced0a5231f23a5c74b072d2ca64ef899d0a4626ea592c36112751b46368894f12a20d744b1494981be252258cc4950b292c5e03a885283f300940fc826501e128f64cf86d51339288e04a802b14491b465118a3d0da11a8634f86a50d42302a58ad15d073605f40b58346960f2d8c1b38a70960b0e2c1c6809714b12bf604a80970719264e28f852913252b7e0c08a24957b265c29089c094df03742c74a5985ea0bdc01a4a57812a4c9a524c96706ae24a251ec36306aa25da368c6d1179528d692b896e94470d641b1896694430abc1344a1b826e47ac0e94a0583fa0bf2501c4b50a62137a4a4c0eb039246ea2abc1730aad24769da839b20dd066e25a819a903b09a49da47ff8cea4e6a314c055016d0f662d780e913ba1b5c4f6425788164312074c06301d2095c29d85aa84af03a4031843904ae50cc22b8459092e00cc01083d707b20f44309860d0336293430c821d0ffe18a436b881d1436247468d8d0719222af42bd83e1292524762db925f100e1fcc9d785d304020f8454646298c2618643ff85b7140a252448e86df0c52327c688931b25a118a65108a111406080c450899f0fc23cd4314491d998e34d46858c951582102c1f08201216d1ffe48e8d0f193a2524697851d0ffd288660f8f351855247636b8c8f1a0a34a467f8d188fff34846878d3d193a3024697856f095e16e4172947e8f7b15c462a425781d2183403184b70aca03a452c819b1e92184c30c86990d9a192c0b9843904ae1ef44a486d714351ef625b8a210dae207448e89db24be1ef457e87ff164128862db8a03144228d45168a491e6a288a51ac5b714de26b2510ccc714de290a12bccbf147a279436b8b310f7a095a50dcb6b17561ffc5ca491d946a28fc3ff8a20903b32cc66087ff18d1095e697925f1a51087e1018a56833714c483c40e98b5e0c940cd8a5908ae125c0748a110fc503a60cd8a5908b20f641eb80210066115c24b80ef143603a4031843904ae09a410f90311a5a1f8c6628b37276a080c40e8adf0b6e247436b8d47181e3cd41728ca3145214bc3f091711a2d24762db8c05123a0b945148806903b347436b8d26843f066c52c84590042095c019821f08ae037405d8497143634b466288ad166e02741018f5f1ec220747ad4b01806200840a44aff8d7617243494af18af615c46844a1b943616bc1924adf945e1ae4307854895a322041c44a7b8d1a1a2453d4a25871e0e2c15c82689437066c03191010b5e50cc22c803308ae03bc24b8a1104d24ed40108a2501d22b4481885150daa1b6c50d8b39180e080c172835915b71a9441882fc95a350cc5128457092e284422c803301de09a401880ed031645741c782e30daa1b6c50d8b39180e16dc10192ac957f0d641b28a78954b091476a4a7b8462181a52cd43300c528362bd8d0493ff1a3c1c4419b80c61a6421c84b71e921b3432586470c92066c4ff8bb7141a2dfc56f85b7013a29641ed83e109be2dc429c832494b3496499749ff8336018c4ff8f49123d27fe0cd806313fe1a64366864b129527fe031819b0d321b3432484b70aca27bc4ff8173087229647b38cc50f7a497c36b860f1a65296610185b70d321b3432484391356027499783e1133928a63bd87f3060628a42ec49ff8d3227fc36647bd901a202c39b87bd14b11ffe35485b70caa497c20587fe8337018c7a4819b14f61b545074a7b8336018c34c86cd0c8e10e480e86d50b6e19243258b8115c2027453d8b731ece0c9253dc3e119aa513a0cdc06303361b547a489208337018c34c86cd0c92191c32584390daa066c7b389e5135a29ec4a64aa1a2fe1b0253dc5b714df0274101932f07c2267a0cdc4b70aca) (ReplayFast.packedGroup 6 0x2ae43dc858911b22b2456983b3161a31bc1f18a9914fd2b4e3dc88d9027a288c4ea4ac9827a21cc3dc4a9983fe2a6255cc7b911b226ea511c57f27b5236609e87dd8a6a16c22c4c7b90a2627ac3e585890b6e236409e8b1915be16bc2d8856d0a0214cc9348b8d157205cc4ea84ad0aa61f843e7857907c6328c5ec87dd16e1236646c813d1632288c2d78585129219248da8c610cde0ef405692f695734ed41cd8b368b132d6c2c48af7156b1b645a245898b12287432493fb113a3dbc1018a6314fe0f8c555cca30db2307253fcc4b0af1298e09e88738a6616c240ecf8321791f2e34d92f08f7320743e58a630f7227ac4d583b307ca2cb468084ab099e1f443fa8bd11cf51ee6531881d0f960614512838f0342068c09888630ad212a45ca89eb0f7221ca531c81d0f9626ea50cc185172a28923dcc13d030a1ee432a85b10a8e183c67a83b490e72d1466c8a7f03fe2b223e5c13d10e62b7455c8173030a2d8c10c8c5b07fa2a7c4dc84ad14c628644f685790f9647042a9857b138d298e62d85b70766298c4d184ad0af63162531c69517022f9458a835716ed26e64dc8a63153a32945888b8317ce2dbc6394a63895e2ad42bd84af1556154c3f087f315ca4f6456981ff14c52ad658e8b9117de1ac461a4aab895e2aac2bd85530fc22b945ba83e116cd2aae63e83e1195d2a7e54f8c3715562ad45fd8ba306ae080485486c721792aae5898b1f19622e4c1018e7b28322aaa589cc3709560ed254fcca719be2c4c5c28be9153e31d45b7c20305ca0d5c6274b63980221ca5abc3e116c52ae65128b6f172921ce4398b57030a05cc30c9279137228642bc87cb23822ae468a86d918792ae625792490aa521ce5ab818502e62ae4439861917aa30b41d986d9184130b636c8c2c97ab15ec2578bd5076631625eac6d912fd21ce5ea86d910e52f5636c8c2e95732d5c0c28ab917aa33741d98cb897ab2d5c0b984af17aa2fae1d989ac97ab2c746578c5d18d245e255cccbd1a062cbc67183e50956133c3e887f51cf607fc55c4b57a33e28945ab8b9506e20c3a40ec13d0a262f545f586490b5e25242cb80ef092a126423a8479016304f432492f10cfe46a42d880b1085e100c30d8033103a28ba4a4c17d12912f565ad89ef0c924fec62f8c61013622745a68f6f0db22bdc61f82030af62f540b9855318d31f843f993fc97ab0e3c12a8bd484fb2f0413e4c5f8c9204f40c28c5f004a2892633c6a90d562fd2630c64908f203a424a922c98bf0614884838b071e46ac2c08583279130d62db8c3498bb07fc5544c5b8a7e16c260bc0dd0b2d2fae0c2838b073a0e7c44bca23027a061451291ab004a03c42238581112d1676255859c97bb0f8c6374bd183fe2ada572c5b70fe6305c5728bdd17d62f4262cc5530fc21f3c2bc8c5787c6263a62ac3e1286131461728c4f87c22fca61bc3e5186d30e63639006986f0f8c6334b4d895a12bc66d4abf957e25722c4c185097a2d342c48a25071e1af434d93f2984b026c0d34bf398a20bf25f8c20322d24f62420d1b50781201e33683bc8d9f0dec1dc46278fc2201c313862104aa1b3c420838e8fff1ffc2ea48ed8d721a4c2e3c5c711d92c8636a89e08cfb1a9433e413d827a1b545904be195fe00d25efc185071516262c48b4c96432c844f04bd787e21392464c05f0802162e019821a8b132b7c0c284bd27b60e2c51285690b1616241d1801f004a00cc22a88c911712d360c28b4d27b52eee9a68c64975b1fcc3bd830505fa04c433c8bd709c92c665118185233e28941c7888116312d362c58b4c96c74f6421d87ef2382155259bc88106a12c8636d813c962b4bc454d413d827a2c544ef47dd85ca1aac3ee4b19830a0e3c0fb803307160e7c9ed84bd0b1215a40fc91ab08a92c5609e8ae78dae27ba568c64908f927661748adf13b129fe1f288831cf528a625f93be93b34ed41cd836f11022b4435e8b149143492c24f47e587ca39ec83a85788f730ba48cf838f062a09540988be0844b0a6c1124799820e0a84915467d85ca0d64a7145518a362702233c46713b104f609e94c513b204f4a6284678dae279209ecc4f0aa204f423389dd0aa222842c68c4f15ba2d8c23394c50b6e144c1ec89cd12b619f4254867b095e2c846858cb3040610ec51488070c421b3c61c467d8cfa2f7c5738c0717e610ec101857b187119f62db82e50f3219f43f289c1134e278421d8c608f331aac3588d0a8aa3119c4ee94c5189e30042898b1908ce2b7430c83fd139a256c4d989a708761544101879916711d9e5d693d888cf313c3b3813d189e1d9c5b186d715ba2284289896513ae18644f686d708ce2f945fb8bdb08762fc2233c5b70dae0b9459b89ad05ca16dc36b843b093a0f8453f8467184a1ee25bbc2e5161e30dc65c4b378dae31c462a8c8695f7080c57d48a1989e2d8c58c84b717751d9e36b8c4f1802315c289861916ee275c3b386d7166e27b23b3c6d7247233ec6578c7d040616dc21d849d07c222843b34b778dae2e445bb8ba698af313c60085131631315621d8a7e98a741d473d4551895a0f9421d93d90fde47042a8856d07b20f9421d821921713146a0c93d8988b15ec6224c4f989e1b6462389e0989f311c4c24c4ba0ea4f62623c6d70dbe263261cc21921912fc624e83e122e24da42334a7f8d62)) (q (ReplayFast.packedGroup 6 0x682577c4f31c992bae173945695cb112c23a4ae388a221d256fc36712790d3e1a7834695b73b24891841b224d060e72d8e8c81c713140c180e315a72d042b440e38ac6159422a818301c513d65a684f519c105fe0bf8564951b1b5c5464ac98d76298c3494abd807601e23dcc7b91d363ae4841499393262af255cc34d156f04a43494ab58d7a40d2550c13b00692a7e17582ed0069298e1788a62953351ac337432f865e1a4a53fc505113f13fc349476592921b543b247b9913e1ee2531c2f30069292615f8234944715d46804a19862e0c54173837c93b3511c18a82eb0069227e125823d1d5914a60a283168a47148c44f8528939b02d423c4949931a25245dd8bc292930d8c5834523994633f42918d3a913f149c2928c94913b0eac1d69066905f29244e6857b1381201e44f8b6a8fcb275c3e7c56f13951ee68698eb91d811e9e03587a68ecb258c592898a8d43262c4bb835b12750d761ae8367124d146609081230d2511160558292873b0e7497c43b58c8a1b321d9c97f12f614644c042d7816214542c441f988f248b4222919083ef4d9444240b181621a641d981f70d9a07e416b86a1076a0e6c40346a1827a176629685b0876b0ed46e6813d0b1214e46a586d50bb2335c6068b4319420f841728203116e0bf22ecc5b70bb22f945fb882f17b517662db86a505ca1f3c59786a1164e1ee43f743b5827a1a64366940b096e06147a483b50b0219f40d0944d12920b8c17a82f727ce4bb40988841283a0d4c6e686d5129a0bfc5d9877d19ae32843fa87e485af50cc05842778daa25e20fcc13d016207dc44e94330bb20bbc9da915d07362b741da825502fa0ef41dd82c305ae0d4c13485b1003e14b40fc84d91296080c5d6876504ed176609e80b1113a50cc2d8813d0a7214ec46c85d905c627ac4ce89d9129526e680a8e7d083e404a2ecc3b50bb123664bb862786ae24ea2ecc9eb0b6e26e446c899d1296080c4ec82e517c610ec1f085d90fe6189a4ecc20317e60f844d548d9968a303c65188d919b126e665d8b2d17fa322c46cc20318a122762c4813d01620ecc29d896290c7143c988850a83ef13440fb482f8d462a84a2747e587c2530a3b3c5b7289d1a86587944f160519f60c2856883ef07dc2c4c5b102790ed609e84b7030a289401986a083ef0ecc0588699027a14e4296853b25e207dc7b78589076a06840c28b5b02e620ba1dac13d01621a6497881f7034214e429d83b30a5a06145ad8f6f0b1205cc33e84e507b62fcc33d83b48cfb2d6c7b7858909520ed644e83b5194633641f0876722f107de1d9813d016214b429d869925e219f40fb818516b63dbc2c4817309b214e43f2882f97760ed644e86d907691f962d7856d1ede16245d687e1113a15541da843b1fb907de26c82ef027a1a64978852d071628941d280330d4207dca2646a19e924e942b4467d876604f4058853b216a16245ad86d128720b945e586d9181d16262c482031569188606d80d9074d16762db86208b130b2c5b043b3816204f49af82e9028a0c548cf817d030a50cc1d944d18daa1b744c643b5987e30a46328c1d0af62d5a1d9c1a700ae07e60d380bb03ef305c2d740e9887632da058c0b124a61622058c13d0b121b5405882e30d0a0bdc17482ef25e2236426880e915da2ffc5a987e517c903a62ce84ad0cfa07da058c5890daa03a435f81f913b202c20fcc13d03f2286426883b515da2ffc5a983b304062f9453f864907b60f8c2d7847517b6252435043b5827a16741d984ad0cfa2e0432485af12920ed41ed83e308ea2dcc350c49510e6165a2cecb2f174e19f4101835905ca2fcc25583e31a0621cc64644d197222fbc95b8b1c83f31a6c97889bd03f22fac4eb41f9827a1a6c97886bf030a2c648cf838f0342068c187813110c60d4c2b485b10952151c26887d3105e183c35086c083ef12b42db8b5314462e02058cadf027a502c9da915d073622040be83bd05ae0b7c1348219003e07dc0fc814f034e16bc05d849509321924058847481d3162407482e905de26e407482ef05d21a1417185890b6e2a7c36e92f10b3a298c54c84ad0cfa2b8c5e287e584061f9254ccaef178e308c101928e94c72d645a38b55095a288e35294268b3b1a149788a9881d3162435f8b5b0b121b742c480e90daa2be2074c589153e167450c86bf0daa22747b78a230406192453f83db07c611d460f80e914c6252490f459d8dba1a6c978859d14471afc36a889d076630aa2cec13d14461b54620859d18552a7e2c486bf143926e636e8b5f15ea2f241018d6f05ca2b6a33ec5b70cf91f3e1728bb28d5720a43604589827a1624171868505ee0ba417787cf25e226e446c8a9f13d616dc55b84ad157221cc5648a7f284a080c5a286ab15d52b261f28bdc957312b42db8ab914fe50941018c6716892ae61f289aa956f2cb465d8bfd04060f945f98357156d2a7e5bf8bbf16a22e945e183e50b6e12b43559424937304f458d8cf9195a2e3c5f68cfd040616dc46c8ce1087626e44398c7b07c22fc49978131184926e666d8b4d188923660c28b8c8f9f04f43ee88d9027a18641fe82ef05d20bdc5c6821902e6061454f89b90b5e12b42b685530fc21f3c2bc83e518ad2a6617482f70d2204f40c293790ad216045b248d98d0a4bc23dcc4af0dd516263dc88d913d6) (q (ReplayFast.packedGroup 6 0xa1c0d3890282bb00ec039862706ca0d8c1ac82fb15ce37046f08ddf24ba03f442c8dbb02ba1be45ac85030e7e378c2d181b103ad2cc66848d548c4f1a6c34a896306a61d943138b311a670e6c1dd4d3187821d92696d355131505766aa815d1b5134ae20f8dda9a531a6434d8d25929e348e4b581331211347e224863482bb4ba408991ef02b9347620f8e36975336cc6d88daf02024d02598c6950d36253c493836512ed2b6608080ff1c1d29a65348ba903fe2b6255dc05f25ae100a10fc21f166207f455d446b88d651242ed4d09850e086233cc67905f92b9e28a86951a122b9c2d889de95cf1a545734d099a121a6436a89bc9a371b744c04d118daa267a684c5251642338e28a85b0949747dc6104a4584c64ed22e9d1e90ba528ee1558ce328e11e6e3d1879a946311bc2024a2b82022f1a378c6970d2a1a645258a45147628c43788a2a9a0f2b9c4ef4d0592c6080c4f14c178db2345a417c049182d1f9641787e513c1324e0838c928e970aa4191874b0459340e131826704352ec63578bb09a0302ac14b4cff84020d5c172943899fb0f5c2ad845a99f33a8c21090c299eb007c9674cf180aa02fa677c499092a4d1a5b2c1c316c9286650c837e99db1a6c1bf41d58b460752674c06501fe0a6c0694ce7875e0a7c8f84ca99942092c6544a1b822606b450d4b95809a2e52378c4ad0b6e0f942e9843b0de13396a0a852d19b3017426f4b758b8a2dd25a7ccd9169e064c8124ce384e603e48cc4ce1823e048c2b2488d896a223266fc65f268d33660ca8b4e99ab06540c78f2c99a3079c19f8ccf857a08ca0f1c49103c533360d781050e29332e6658db9032a35c2665c193031e35ca664ccc90326063c7a14cc99e6606548134cc399863c625e4cbc91e19331e78f8f9b03223ea2662cf9503223e8a661cfa503223e5a5e4cf9103223e7a5dbcf171e1a3c6424881dd078a10645e44b4f9e82063c7984ae983fa07fc5db4acb95962d3c0fe8ae8959708040ff8aca994300f46504cc1807a01e265fd0051cf210848014cbd805a100265dc6d513c932de08d815a996b12542af946699671254a334cb183de4a82656c54d03152ac636a8ab099570f542004ca9a4d60b32653d23100ed329614f91f2994717f43494ca1849601da64fc3c90912103a64ec03900f1326604e894a992300746484c97838e05ba64ac48709223e22649c2a123ba2f8a648c0310801323e0d6924f242d3236047829b04da477a645c29b05a532267fa831b1fe128fe792831b1e4d1e863d087089427041496a49f5942627d41138a3e98f707bc15b823298f30474920816898ef036c8c54c35986a08e409480eb02d12d660928b5898eb013c0a74c7384324a9c638c2e706de016c1884c6fa6b6103c636c00f002a20e2635c41d25e9303e1e88b408c8319046074c69889a15a2633c11d02d9319615f823898c307140b74c5f8266505a3ffc6710ffd317607f920900f5316e24084a098b305148e54c57892a114a5b0c69b16c131468ba84de989f13042874c4b86de472a5f6c36f264120262db87f510122fb42ea4c4580be2cb2620c29d1d7d30f608384a0802f0f1c0258016986f01949404c3583e608da617c107059e12843e48774842f2d5410b4b8f807604540c780fd02ee2e3c03c4c2d891e51ca614c48309de51ca611c097056e03c2610c4890792103260ec115035605da2cfc59f03623b1a60dc125117930660dd92c6982f0f1420c84cd07d1303e2df8636981b0c8c8994bff81fe01ea27cc5c517d112ce08984b309f12ff6319845483a303f40e8923100f12fee038806f0d1e1a1c1a64bf1a75617e25f6c62303f609541484beb8d321a4c26c831497d319149b6432180820c825f3c4831e752f8e1508f2e96eb18fc5ba4bdd816a4cea5ecc1c91cdd237607c88dc91d703dc4754bd580664f7a17ac2f507112f460d793449797019ca6d4bc98be2481c1e54b27835a2c9a5e3c425007e01e240cc077000e08aa31ecf3b083e465440c8013000a18f25e2c05123892f0e35186c0977f01748d0814a9777013c0414bb380ba0ffa5d6c95706ca24ba16cc0ab05b111ee049809908f52e9e04a80990ad12e960b2834c97471a24345812e972b042405d489d913a447c1d890709727306432a8c1a91671b644594b8f8e5a1bd25c3c4ad09a52e160d381a3023e4f32578c05d029d288e5788a231a392e0e494835f12cd2d8617393be8aff198c5b0866e82a715fc0a94b7f8afe16b25bbc3f3097213925bac65f0c6d2dbe35c903496d7025404b838e96cf43fc84782731ed52cb604c8b2c96cb07241c54b6396c644147bd827121492d8e5b1826d04e63dc25b1cf5d04de425a5b0c2af056a18da5afc05301092d6e8578f7f04e644625acc1bf02d523ce02288f296af1b543c94b5585d20c42589cb13169b278436d89ee968f19ac31b4b45805e4d6259bc39b06f503a668080e91a252cb61e8803496271b5436b89de8f272c4c4b246598cb21e543c94b2982b6002c3f64b278226056a592c2db052d2c7e83b90f31dd244947ed92bf208d2c6e8ae837a96331b5458ac6db13c12c4e1b2893c9623042c54c4b0d8a461b545944b0787ae114a575c34d069207140b54ab58d2e2bac34b8ab5170d2c0e76b9119048a439257cc0d9182d2bde15e823495eb0b04332417b82f6) (ReplayFast.packedGroup 6 0x1c7c3e48b710e9e38825b8c6950d32151493484e9164e36b25a3c0fd007a1bcc5a38e1f085233025a3c6f301fa1a5434c854b082a01e2031c6810d321a6c9ab80b91c2e00843358e1d0c6e10940318c5b1c3528c634a869b05b61d92409c3e509562eba143c2db14620a1c16d826b1036063434a86990d360dfc3b2814d1e7e06546e24287816600f434b86950d321a6c16d826b082a2d1c6c280f51c6a106c71683fd08ba204c38186f700ee09341434b4781660b6c080841f14622d1c34a803d0d3601dc126837f1c312d1e20f8425082a1a5c34c826b0dea1c04409845d07fa38aa548c05f080928be34a869b145d28c634a869b06fe1d946bd4a2f86fe1d9470b487f8d2a1a6c1bf87651c350a1e1bf8e1c80c72d0403142078d2a1a6c1bf87651ba9054602a8150819f016434b8699146102ce16a82db016603f407a8dc1248e35ca059c64b0166033c103828704b1081e10382599a56377a103c4151e4a21fc71640cf81661a5c34c82d505b609ac0678ddf1c5a491c13f805f1b0a3c9ca59925a819f02cc00b86990d3609ac1038a91019e371c6bf881b031a06547408d9a819f09fc79386970d2a1a6434d82db0c96017c2028479145e1a5c34d805f043a079c0ed80250d3209fc793840508ba005c1358b711d02496c6bc8d771ada0a8c01d80790de61bf43ab87c904b21d3c2508b470c3a36240678d71232215345c74b718d2e1a64793840508ba1a5434d82db04d606340d1881b1af235dc5a387c50dee48cc03f82471af619ac1bc8d8b1b020c644104b478e9e12846c4847f0386240a548c6990d3637046ec8d75103606340ca8d8f00ba0542103c0b30d2e1a641438dd900b2081c518c3d11461081e05982871bb2370400b86990d36377454880790076081a548c4810d2e1a6437e87c91cda12846f0845d085e0ff2059c2db07b600fc5488b71050e377c21280790dee1bf43e280b318b63772059c28700f21bcc3958ddf0502005c34c869b0c961f243a78de3092a326c5a394bd0166054445e8d8f257a36ea5a3c681168e115a64dc54d0abe36ec0d586990d362e3c5c58d8e96e30b6c548803f07b6005c34c869b0c9611f45b88d851aea109413f8f2700f21bf43e4874f1b12326c24c8c5b1b06114c2a6855f1ae2068c0d58b8f1d0235b262dc45f18b5326e3408d8b0c6e121c5a084a108be360a5b8c01704d62dc45d4c425083638d25b8c03f16e2377c99687030dee01e25b8c03f0d321a6c03c881b0dea06340ca87011d024cb46d04a918d2a1a6c517c37f0eca3712481c6970d360b74325929925360f760498da50529081e5788d8e802f1a5434d82db06fe1a6c34a82db0eca005c103811d023e36f479a869b0d2e3be46ea802f0d320b5416d83dd029a068c1409300802f03b4103811d1b5a047c6de81b30d361a5c77c8dd51e6a01940888031003a00bc34c868305aa0f740e48e210aca05346de808d0d2e1a640c681a3050202d46fe840508a6077c70b8e1b002e153c398817687bb36b433f8685069638541198deb0482077475e4207804600a4017867f0d0a1a5434d868305ba0b5416d837f0eca3cfc481812f1b5a081c078817b03820d2c70a82331a520c8c6f5420792063cd416d869b0d2a1d941bf86971df2375470e8101022200c400e802f0d320b54103840307b9240e34d869505b60dfc34b8ef90eca375479f81250c5736f434b86990d3637140d0818f1f6e241c100890287bb11fc34b86950cd6186c1ee862b0de633045e3887f883e38aa315c6950d2e186c23f871f0f6221fc2f586810cfe28bc18c9217019a196c36a8a91083e18aa548c6970d2a1a6c64d8a9104022dc243fc5eb1c624d0471d43dd8bd62ea2103cf35007a11fc0888031003a00bc34b869905aa09ac20a80790de61bd437e871f23f21f24250845d080a19ac3078235040e36dc6d88dab0be22ea2103c2071be237bc204845f1bf212546f942078e8a00f40328699048207741038e3f1c560f941ee887f0dc938fe20483cb1c62391c22f84951c7d3d0634a869b06f21b4470f4f3f8d2a1a6c1bf87651b2d3cf6492892f0266240a79dc101262d3cd600e82dd05b63cc2799c6950d360de43688d5c9e63462c7964d9f9b3a35b46c78da11b3e120c02180fb08c2028c797d24b09413cb634a869b06fe1d946ae4f27806600847a54f258d2e1a641fe805f08f20f442014ec9820233045e38dd89d8f48445e5801308193afe1c781c107113ae681d896495031a3c318838e925324cc49481cf1205297e52f82cb15013a364cf86d912f539f61ab892a9cdf04340444e5b821a021a726c01f0066100a663c9290db224f252bc14514ad04e609c8cc69b7314e42d84daf8126025c97d4da5803600ac10e4d498126025c6a482929afb50447c74d6f9e7a407c0c98f9c9a93024c00d80970056193c10e828e9a8f025c04a92fe9a87064c79f4cc3a052330a6a0c099012e4b8a69fc4b50a5a143a69ec19103a534de26e84029a63488c2074ccd8f5a3332684c097012a4e52653c03503122c125d6c2630e3a0a54598c10b017121668c98b5500b6340a313c6d51a1d0d8e65381d885f71a5c34d8d0882bb0d4c34a869b1a62189c34d8dcd0c4e05741b282fb02621a5c34c869b175a04cc48181a724022cc20aec62706ca04c434b86990d3605745d682190266)))) (q (q (ReplayFast.packedGroup 6 0x9041154ddd9b7a3c726e3cf1d1b7a3c64784810d1c923c7407980dd01b2107c31e84f3198213a479086fd0f9249c42ca4dbd89063c626dbc3b7112936ce27484f3102136b60d88f089b57121c78e4d9f839218cc2b4859696531f143e092131651362e04c8f1b1e3a36262888f189b0701b408680f09aff107c78e4d7b835e0a7c3f64d77875a06bc04782a5268535d63c783969ae3023c15292269a5309341208f13066a3c3268ec3d3278133b60388d6d194201dc785803703ce00fc01a83d31e2d33361d581b91e260cd47824511944e144264dc1a9035a06ac7828f070a0604940b54511820a01ac240809119363c4464a85110f8a489c0d881ad03563c847828f07024a18ac9348f1e9937326c790933927ae3c5c0868105090215f48c58f1f003a31ac3e29223184230a42748f051997071c0b54c9ba6724f5c08284810b46127c3e29223184213ac2be8f1e8a231204082806b0122325464d8f210362144264dd223184213a464d81ad03563c145ac8f069937325403580910902041438687b30fda1f049118c9b020a120478f8c6b27ae32c62198b5e993710d478c8c9b0b32478c0438f1701b2037420b88c1184215349604c9b89021f048f18f1727ae105c24f4c9585320a6c14e82a11e1e3c346588f22944f105c78b8053144d322e14e848300d6041c06e8499092e3c8478d80911e1206c42d187ed0f82322c20b91851e2d322e241849f230a4f5a60dcf110496041c15093f7059e09b478745778aee1292408c1711e0902060408234808f01b494a929b1e1a2edc0238f0e8f63040403d477584da08f416745a194623c340f381070f621f043ca87751022488c3f4849100d6107c25285770bd64fdc9f68f0f057a4fbc78a81b91e0a168411b83351e25168612783ab191515de20f8491102a4a1420885a11e3615dc0da8f2094db29b40414b4f892a33f2465c08f11952d1e78783851e0d2ce611e8a479e163c74518c5f10922041c5048e49246e3c7c784862b083a1f14911840f08220f242d084eb1e3611b47904a27882a0212504c1070556091420f81e29293120c78e49438cae117430e845488db06b40d58f051e0e069c60d41b5890606d440887b124461f042078c3d078a11744a18f16836b06a415081070906195c30e846d081e488c3e28c3d094a11742cc8b4110ae00c478381b503663c54782833f02d111b66b683c3078a2d042368f16928732cc2af89059e0e23ae0d58f088ebb31ec78745a187923c6c1e28f17001e0f0c1508107090601ac38a923d0e161f243ca875d08ba12942d086570bd617c478688eb1e4232cc2ad8f4f1e164eec481d3f71e1d23ae3a78f088b4311741e48f1b078618745a085a11e4122460e2816f0a063c7c20e8f1c90432a0457a41d99e1206ac4498f06808f396c20a93391e2e3c6464a85f1078a481c99c8f17021a023c15580690be2208424883c51e12011c78988911e2a021c20a840f199a3c72023cf0926723c5c1e2810d00d208fc1ad8f0b230e4cac20a8f1d1e3e103c2d381050f52488c39f87c5244e076463581b1035606340238f2118363c1a2ffc5ff280d1c86324944c8de31bc4774841f22b11bc620b841b1df51b4618791cb0a83016c0a54463969e3e4a1bcc6db16710b7606c918a850f3ae44de415994c64e32031c943120a04cc49f4047808e3f8c2318f1c808f119422f8f1a802f1a5434d82db06fe005c5188dc4802f018c00b86990d360b6c02383191e6631d416d869b0d2a011c18c86d106f2365c13581591af6018c79980170c9638741438d291b590a1e47587090f921c1439f87032426065402080f70d361a5436883790d3206b45938f4d142613a42cc8f410a8210c420a8e191c2e0a06241930c82b30b6c023831900c60a1a023c06305b63cb400b86990d3631d41408d7105b634746768a270d2a1a6c32582dd0da231ec9218dad1baa365c14a8dfd03b6019c0898159008e1d7c047872108621b9470c83c51c2d0b761408d7105b634746768a2700e2018c34b867f0d0a1a5434d868305ba0b54325826b06963cc400f804d00a608d45a38c9b052a069c23e8385086a35d42b681c91206125467785691aee332c37886d5129227e45078a09148d35de6cd84171b3d35d634a86991ae716bc2a54d7180a235c2513cd1d00c6005c16e82db0c963cb44078a269a3b0b6c68e4d718d2e1a6c0f3821c8503018c16d82811e5934ae303861a85030a0400b82dd05b6192c4078d29944e347634a869b06fe1d94517cae71c3d289e34a869b24d233b43b2920123c63cfc5178e210b5e35ec70e81a708fa065423285a3144d33b634a8cec993736046d8934f1b392dc60d684ef02bd18ae24185a7083a1292140c2810d2a1a6c16d837f0c552d1e6c28da1269e36ca315c063002e19fc34286950d321a6c16d826b069a1b447998d7b1b5a4d3c63a8d968503018c33f868505b60a041a68287a4023cca140c69b0d2a0b6c1bf40638d2a1a6c16d837f00c502ce68e8e4080c72d1c2d8869b0d32005c1438b8b05b61a543b28dc51e7e02cc3158b470b320a0416e864b1c3a16bc0e192691b5a06b4031841500ea151c2c2890280c703f466086f90dfa1cfc3e481d3094e063422e8062968f0a1c05980170d2a1a6434d82db1462371407e8b8b1e7e2b9c70f854b082a38746608b470dfa) (ReplayFast.packedGroup 6 0x360c94a929b05663c347878f150be206bc6988d7080c3026424a866b1e463c6478b80811ada392461185eb0be23c3455182b1252a1c5c785806127ee3ca411a802f0066371c67e883b1e09308e241816326812f2e0b180691e1210d48f18f170f12105c790887d24c12ede0408b71876e0e9a3ccc0fd00f101f63a891f90f5a1bcc207800900f91e4e20b92248f133c242888f1b092a026404087891e22043494a866b1e1a17c479147898bd61c3c91b8f0b047a3c34043808501b6391a387cf0919361c3c64a85eb1e12144478d848302c601ac03687930f123c3c3cc8f230be220ce9fb8f0c8f3318cca354793892a0264241816300d6020407887931e1a17c479192f705763c5478783af19191e4e0408c23057e3c3c791808f04da1e623c4c08f04da48aa389cbcb08191c3e91b8f0a8103020478c45758f921d3a1b4c7c9093d071678881a98cd63c8a0b1c1051e11020678e80811e1a01a40d481631e0a07140df81c71e2a3c1c7908f090552023408283691c92107c930436d80f20024207436986d20db21e7c41725e50da678e81631e0a06fc783808d0352020478680691e1204140e28f150552071c790841524c1058e78e848301023c340d48f09020a058c2798f210392070c78a8f07278e0aa41918f3e82c73c747848483020a18f472481631e3e0364a3e41639e123c7408281630e521f24315416381023c345b8816306d10db606c808686d30c8c78a416782063c220b1c1a9038a07040e48f05278e0f3c790415b81fe328206fc3ab053e0e5a040c08101b2056c0e281c71e2a3c8406f8e492316007c7458f230da624f206fc0df02b63c2407e8065038e3c840e28f15010206a403b86f90dee1cfc3c4816318f63c3c6b884851e39058e0ad8f09038e3c840e28f15010206a418c8167066a24c478983ad06da0da40eb82f90aea1e4a06fc15b01d6039406f8d6d007a00fc7858f1703ce08d411986bb067a058c68e415b82b61c4c18c870f1e463c1406c80eb1e323cd42f58235003e34a4041470f9d16036400f918b02b73c247828e49010203f43878f231d16079c0f78f0b1e1e00f403b86f30df61c7c905815b1c7e3c520adc1a903823c949e3815a8e1f392407e8081035236ac4198bb70006001401e920d1e160a843878ebd1e212ede040883301fa06a45db807700164fd25dbc065010206a407e883323fe481478382ad03823c52389c0d901d651ea040c0d901d61c4ca3d871301023c1406c83351e26462c0288f0b04922edc78840819e8202043894f4181d608cc00f80d923161c4a040c0810bd618047918f191e6b03648c28f1706323c2478e8491078a041420b8f35081e3c543d481c1039246549e38c191e41020606c80eb010134a67848435230a3c7c78b8f191e3a2dc48cb8c288e2703ac724871327da08e47858d29049a3c1478983311e811c4e7248065035217ac3008f231e3212447a48f05038a06fc0e38f151e0e3c8478482ad0da6023407e87129e9339247a58f491e4207247a04f4b9c920364075823318f6079c785824b1e224bf4724824d1e26092c78883b71e833d047844f499e3213cc0d4831902be46545f38f1c9d1703ac9504e3f9d1638fa208c4f3082120ce18c8c7b1e1e0a9c04780eb0466079c785801f01b2462c7248dab10653d0672480fd1e2a06a407580651e820c644638c7b04723c2c78786011e323c8c2488d710dee35fc6604f419c9203f478a870f1e16092c788866b1e463c6479ac1a9055a124479a84f31e42070c78393c71e7f02349064f3597963f840478f33801e3c3c20985eb27ed1c3e72480fd1e2a03ac0f393ed1e32180479182ad09221c3c78381c31e421b4c279886b1fc13cc663d808f1e1d1c3e08d808d035203ac3874f27863208ca75ec3a523a9055e0808c36804b07bc787808f03ce3c2c7828ebd057a13cc79081c909d2076c2f580251e4e3c6c0ab8f1c9e4f07bc0f88af90abe0e3a67ec55b065633f2012cf0b1e0a13cc79081db0056009400f80f1092a3c7478d81570dcb462c7244157879201ac01e92850dda1e940ab86e49e4b079c785802b004a3c642798f2125ee371c0874ebd83de3c3c0f38f0b005600941538f231d724bdc79084f31e313ae614d8dc71e2135d60e28170976f3c7499c8f17066a3c4c784833f1e2a0eb470d83191aea2edc20b8f189aeb04341588080976f17ac3008f191e46120c1e282ad081e35d43d443c789020f1c22041df9e12041420a843508663c7c78b8bb70c56012e02583c5020a120c03587c50f92488c6149473081e3c1427484eb0bd63c849fb81c71e1e023c0ef82a70dce1c540888e1b02e1391e00f823485c34ce478b83c506320af44a4810d1e12362c0d6806d0a22105c78d840f0f5246540af9217073613cc9e382e11e42070c24a92989c7f19ac78847958bd61e5478e4e3b875e075a3cac2b71e1e023c1588f11057e3c8c033829901de03ac08384870e2a1c343ca872d0cae196c30f86d31e363c842cb854d0abe3c1c9e3817882c3002c00681609c633c8c718810709d217ac047829901de3c640358e3b0e2a11743d687950826195c1e183c90c3a115478d4e3b8532036c0358f6d082e107c78b91851c9138c66d58f2294ab092c52a4e21a47a1e4418c934a9c3706b40d78dfd9e0a0cfc78a4ab7824e2ada6f9c1df0546)) (q (ReplayFast.packedGroup 6 0x3c540b381291e46031c78680d31e0a06cc04681731e32019c0618111004600a4040923d245e479c27484f309de3c8478f849925ee51ac2218f1d021e3c3c21a87891d050cae0b38ddd075508ee0b381291e46031c78680d31e0a3c641608f15064625241d54129818e3c340698f050366023478c8491065604a40638f0d01a63c141598f150646367c11d41299b3e3c6424880c71e1a034c78281b3011a04a4195c65d1e2104a60698f05018e3c3411d831f1e260c8c78a8129176d08ee78c84910e6104a678c849101a63c140d9808d0186044418c8d9f2419031e017832b018e059c3178f10818f05cc195823b005e031c15e82b11e2a3c4409483aa818f0cac063423b9e32034c0118029005e020423f8491091e3c8c79082bf047603c4179812f098a1dbe2608af8865705cc78c80d3004600a4017808106560af46cf823306320bcc09784c509821cc423f848f01e22be4790473181a63c140d9808d01860444906432b9b3e17ac2fe860106563c64791849101a605cc5d18f050366023403380c3022200c400e8023005200bc6b68715245e1eb427484f309de3c8478f87311e22490c2be8f1d05e62b241a58e4922ea1b1c94285471e3610bc03047318bd63c543008f230bfa0cac78c84910757034c782808d00ce2f44784432b9e323c8c24880d31e0a06cc046806701860444018802f01020c641d58f1102ce08cc63d870d0e2a03bc39687ad02f21534195845b1e360f247508413253e3c82392cb711e211b9603d8007045118c60d68f0887971c9474143ab856200bc7934391a45e04a618c823681a7034c0948f2305760494160812707210b8612286e48253034c0948f1105623c340348631024a3c1c04680c305c236ac6cf870c85c3049478380d302523c441578f0f05623c340f0863101de030c08880310eb21cb412d81790c3a187c2a6845b1e3504a678c81251e0e034c1e58f0d057a3c54318808d0e6239240328491005e049c094876f05c23c4c1d58c931e390b860938129005e0cd417082368edf35b41278f13066a08dc3018ca28e63034c06d930687970f2c59c8f188cbb059c2f884f1148d0f2e6d5806902ce18c406981251e0e0234061923d2416479c1e58f15104a3c221e5c2b91e1e07841e58f188c63049448240d39e3223ac78d876f1e463d24014802301023cd407880f3144e3c543188f0d00d20494783808d0252030c08880310be2124478481ab01a648f4448935b10721cc43f48f211ce6005430e84130cba15ec0bc48eb9e321dbc79186311e1a17c4475476f824a04a40938d6d18de1dbc54086928edf3cd40408125024e289c78a8c6f1e823c6c7a48029004603c40798f07018604441a1838f074e0ea48da8f1105a61dbc3968ea11e4214242214f418c660e3a637cf35144e3c5409481271ada17fc57a48eb9e9200a401180811e6a03c40798a271e2a18c478681251e0e030c08884891e823c844758891811a20dc637831911213d06034808d1e813d2678c80290046020479a80f1144e3c543188f0d1e923c8c59c8f111b0639241238f1306660edc3104f498c623c3479a8129024e35b42ff8f491e1e199433586331e223c7478d82451c9214447844f49824a049c12a838e9e6b04940938d9f1e6a0e3a7a0c1b701a61cc47504f35824a3c1c4758f349e7f0ccc0ec4f3588fe18c47868069024a3c1c04680c31ada034c91e87310fd23cd47918f3f1e3217c47a0861d0cad3d060888031005e09a40bc854d22f6116279fc1251e0e0234061847f0c623c3403480d30e623cd479192272446037400e8f1b1e323c742f883c9250a103c724841501053cd60888499092e1cbc7904e738aca116a513c1250726049c1c546318c62289a6cfc1631e390b866b6808102de032e35c8ca28187030c0658f22818f00bc11a40c3818e0a640178233054e3c3c1508f11055a3c5478c80c701a203340618299022200bc18c833f1e0a08d42f58d9f1c920b8478e4d9fa682485c78b919511ae1be478e8f0b083e3302513c02f04651cbe7508f1a8dcf107c5138e488c630bcc092833f0715032e0638299005e4a82063c299004600a401780811e1a0a741518f111e1e031c065929904d1032e78682a31e1e0aa478a8385006200a4011801d14b2031c1558f23005e02046b6863101963c8422184c1206e142409744439b3e13142cb40cb9e1a0a8c78782ab1e4618cc78d861d05523c541c28f0701a204442a78ea10e661ed422183c91e31031e78682ab1e46125c78d8f190792126479080231e3a0a8c787829d1e220aa478a80d10196031c0888031003a00a452c83851e0e153c750872f0e661ed422188c10c3a3c5c7398f0b03ba1b9c01e93391c913c962cd84851e753af6040816a95ff06c49304a7b85e229ec57f4e8b83721bdc03381631ae23c3c379800b0fda0aa4723cf0d0c024fda481c1b900ce058c6948e3f0de61bdc3d1871f242e004c78c8483102a35c42f589029c7f058c698c079083e3c62694c1b90012001401e92171e161ca455187ad0bd633f640a8f189943121c156922699373c540d78f0897ff09145ff4c23849a3c2a025cf19082a308c2f585f11e1a10d45518f1f1e16012c3a74c239e320f142418415081e488c3e2874e80c33c5c78c83c5090601ac04c841502c6020424a866b1e463c24030806d021a) (q (ReplayFast.packedGroup 6 0x3c641508f0902c60cac7868a310be23c2ca3892330ee22f8c412877507520ec478a8f0f1e260e04363831506fd0cae21a832b0ee2488c197c483010e478c04280db1e2e007c20b83c5046a17ac207432b9e122f8c41283a907623c54789833125b50b8678c80dd1e1a0cac78582e11e46282472481df010d0cae14e806b02c611fc06e8023010228c4791849709323c6c790809107921b9c6d6923d0fda489c8f386f3244610346d984eb06323c7c372932b1c910b8614e84971e36126479086e70122058c23f8c8b1c9200f46d68c3684773c8c24c8f2103b601ac0b1847f03ce07bc7858f0f04da36b4112422f82c60af415b82bf1e2a3c3c79181b9011e32820afc0fd063201940af8f131bba35da116c24d1e161804551415f82be3c440f18f1c82bf0a9412a808f1c3603f418c807100ca008c161815f04963c2c71081e7045e0b8403c822d1e2e017c11d42e180e2008c01b803f1e2e08ee5968f1b09123c62117c6f30f164d2a116c41b1e31057e7878f1102be3c5411680951401057e14d808f1c360c640b38023067e0cc41a083391e0a3c4c37483b102be212c676415f88fe0c6404086f30df21c7c39f815f03ae13a42cc85730b2a3c82116ce1b0632059c01182ef26961e343c886f70e4e33b41a28f0484433ca45518f0b007a3c2478e806501e6386c0f18f13049a01dc37b93f71b7a3c3c6b88dc71bf9078e18c833506623c144818f1482f300f43cc8f08825f09140b386f700fd04b618c816881df124478f82a102ce10840778f0f011e04a47868b3903c504a678f842124063b9478a83351e0a13bc0dc8ec681df0a840b380ef27ee2ce478640ef8842078c41940d382d605a427f8505065d032e0d78e3a818f0ac478c82350bd618047918dab1b3e4d02061c1b127c9008e78c89491e12031c79181791b3e008c0698f050186044493940c79b3e008c78c80d31e0a00740638f111e3a3c2431e919d1c91031e78c80cb1e1a17c46cf802301a63c140618b390c6204a2011cd9f01a63c1431880cb1e1a3c641108f1500460acc15c82c11e223c3c791808f03c217c459c9478804713a401180d31e0a032c78680ef063e3c4c18c82211e2a3c642778f1f025e3c8403380c30102489c37b822d018e1c9427882450259031e0658f0d018e3c1c06188cb047508b618c85f1044e102c791807f1b6e392478e870f1e2103be0698f0509d2030c08880ee8443034c78284e901963c340618111064603be0778f2302f24832096c4431e1503be07780cb1e1a3c640698f0500ce030c2f88023244e20dc9119233167208bc788801503ba103c7858f1d083e1d1c7244023825e3c840638f07004600a404080911e3612542af8af901e103be0978f21018e3c1c04080ef025a024478d81618abe165a096c12d1e22036c0658f0d01a63c1403380c3003a489c91981611e460aec78782e123c1058678c80c30be22ce4116412d81963c3478c80d31e0a019c06182b5055e3c8c78785f1011e088474140cb8656034c7828161057a3c540dc80c71e0e04b40958d6d01961e52195c12f1e42058415b8f0f057e3c8c04780c305623c440b380d31e0a019c15e8f1503721c543da832b01de04440178081253e0e42195c0c71e0e3c642a6855f10463c6a0b0c0c71e0e04b4018801d004600a40178d6d046608d42fe8ac8825f00bc0978f0d02c20af4793816101a63c140dd8f1909e6031c78380c30222367c917808f04770e1478741619e2a3c6408880d31e0a058460c87290f5a484c0978f0d037613cc03380c31b3e48bc6b88f3282c304bc786831901a63c140dd856d018e3c1c096802f046e08cc4348794825f034c782812f064608ec78a412f9e3204bc79185f101a63c140dd84f3018604446cf8161245d08ee11d8f111e3204bc79185f10656034c782808106320c7c5b88f1286573c640698f0502220abc1598f0f1e2a0c8c1e58c18825f04bc0bcc0c71e0e00c404780911e1e05e478d412f9b3e04ba11dc0d31e0a06ec78c84f3018604440b38f092422023c78780c71e0e3c640698f0502220e1478a832318324acc9a54179892e18cc0c4845a825f034c78280c303763c642798111242104a69ad8c6d0825031e78c80d31e0a019c061808d0366031c78681291e220cac0b385eb025e3c84279848f0e2a1eb42088413082a00541e288391e2e09145af8e48825f3c644a4802902523c4411d80230102059c1d580f101a63c140d9808d02e6019c061811100620074386872d14b205e4097854d0edd110e91b8e48825304a479180c71e1a034c78281b3011a3c6406181110052020415a8d9f0756360c7248f1d1e72120c7898aef241a3c8418c83231b6e3c521d5c1291e46034c78281b3011a3c6403380c308fe125c24c87151e363c8478e87ad07550cae0948f2301a63c140d9808d1e32019c0618f1102ce18bc38a87ad0656125c24c8f1b1e423c741d5c3c909e61b9c206432b82e600c400e802300520eac0698f051ada02040b98ba302523c8c788823b0656031c78683231e2a110c7908029004603c40b381b301860234033862f0e1a1cb4088946b0c661cba221c029004603c4018801d005e51ac4108a59206e110c1c7462f9e2208ec0948f2302e63c64018801d004600a4040847f091203c478d946b0c660eae52c838e86573c644a48f110656) (ReplayFast.packedGroup 6 0x465478b86f9178d005600a80ef1e19005678c80df0f46005478e81df09d2003c724841f13ee06a2077c0df0f4601ec00a8f1d03be13a40078e49044217ac78c8ddd27a1037e03d801503be003c7248d6d01be3c3411086b901de3c7c27f81f3248601ec78e8f0903be03bc78f85031e42168c06f8f0d0e7203cc19f83351c363c5478983ad03ad03be0ef807b001e392400a80df1e1a088435c86f31e3a03cc06b80d5004635b42148179178e3c2c78b91d503ce0cf468e40df8f821bcc03d80151e3a077c27480f3001e392406f8241048e3c2c78980ef1e3e10a45e38f1711ae3c3c1518f1909061e9c79f8c9a81df3c2478e81df001e39242818f191e42107c3a740df80f63c74079800f1c92020678c841f00fd005678c81df09d203bc37987a302523c4406f8f0d053a003c724824523f2008c0408f1d0906103400a812d045104a60078d7f1c9103be0078e491e22037c786824503be13a403d80f301de3c842818f1f084201fa077c29d001e3924122848f1b5a01ec079800f1c92019478e841f01dd037e78881df00f603cc06a800f1c92008c04081690d7a0cd419e8f13049e037c3798cec81df4b2c001816281bf3c443c58081004605a419a8f13067e3c5418c80df1c363c2203dc07b1e31034e01f84250f6101ee78e817100f63c3414e800f1c9209140b3808114120b8420f84831e46034c7878097057603c40378f050c6220f407740d380f63c340078e4902e2091414e848302ce107c37185eb14123c8c17081e101a63c5457a812f0c3a1d6c12d40ef80ca476a069c07b1e1a07840478483001e392420f8171053a09140b38065004602040699227259648cc27482b50451034e241800f1c92107c0b8807b1e1a0a741228023010206e478280d304521d448fc86f317fe00240b584e92649034e0dc81d880f705c40b3800f1c9201940118d6d00e208ec0708299057e0adc15e8f231e1e3c540478f1d090e3c6420f807b1e16079c2d080d30bd6180c0af865b0cae093c369861f1e263c8478d832d036a1e4c78b40d3801e39240b8816704760a6415f8f23056e3c3c15e8f151e3a3c6420f807b1e160b0c0698487011e0cdc7728f17007e03bc1278f1302521b1c30d86470cdd03be0078e49083e121c0b3822e81a708ec15f8f2302e23c7415b8f0f011e0af478a829901c2059c0078e49082a01ec78580d31e3210542438167001e39240af85eb1dca03bc117c163186e1bec666920b17c503be77281e700e2003c7248023006e00fc01a8f1707de10bc10e80ef2395057e167832a81a7003c724817102ce08ec15b8f0f082a01ec78581e701c201c40118d6d049e3c4c78c80d3065e180c19640d39e2e003c7248171049e3c4c0b3823b056e3c3c15e8f15082a01ec7858f1d078a10dc0698ee502be3c22069c00f1c92019401180811ada17ac2fe881501a6488c1178f0480f700f4125807b0df6482c025433783ce017c2f38ee50c360874173837106210cbe038800f1c92008c6b6824b049e3c2c78981e71dca0cdc196c05f0bce4b4c68e423b9e3a05c40078e49010235b478c8483047617ac30086030bfa3c8c15082cf0656092c1278f0b1e26168490188c7066a196c32b8f15065a3c1430e86d30d2606e479086ed1e3612542ad8c328657059c0078e4902c600dc004803f007a205478b8f0b0f56179c0f3920b24ea086a167c483001e392420f81670de61bf43d187c90aed08ee78c81710586003c724808127da3c2c01e824b02c61bec9058c1b046a08eca2e404b8536012a0b8c1711e21076618c81d91e090ad618c832310210abe157948682e335b49894163883e1ec2030c1f30469012e13682ce808f0a84913400f9e3205c4791804b1e22325478e81631e12011c78281ad00ce120c0078f1f086a2d7c91b8f171e16105c030922724460cbc1c88f0d047a2f2a030c08f10fa3c3c11e8e46801f120c0d6841d09de01840078ec682e3012c7888c951e3a058c78480471e0a06b403384871e3205c478f862b09de2ca20b8cf191e3a0d147868b390655018620e841080973c246c5810d00c23c8c025808680c33c747848081056a0ec2025d3391e2e3c747848f190096144479080611e35011e78e8f09008e06c47908f190a2211b478d404783be3c2404081711e224ce40868d8b08260ad41d58f231e42140c24a8f1f00c2011c8c38f0a88273c241d8cd891e350eae0b88f111e12362c04082b51e4605c478893391e2e0434784804b010d0ad624b82b51b05077e0118ebc82e33c640b88cb11e2d05c6241806b192a058c0118081082e0f140b88435246e05ac78584e9081a077c9118f13244e092443e4171878a105c7848483192a058c78f85a703be3c4c1d8817103ae3c343a082430ee5077e7848023010205ac0b491e509d20c6478a840d0f521e3c9a54171992a3c2478f85111e360f1420b848300d6058c1d883ab08223c140b88f0b0492077c791860118ca4fdc70d8c8d1e1d10460d684ef0e2505c6011806d013201440f3803507ae3c240408d6d19a220ec78a8ee5118e31ec0b881af0c0238c478743ab9e120ec41a982c30756092478583cb80a202121d5c3c114f90e46241841724fd0d1621a8f090a223c6c241857d010e478c042832f1e22036c06e8f17003e00843d592230542105c11a87e90f8a30f42f589428657)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x434536472581ea3272390c4eb18591c7e0c78c1c8e37192c59247178c7e337a38ac4b519c91c4e0168bd480db01b45e2470f85e62ae2071c01d01c51bc617c8afa8aff18fc2bf41378abe04da374c05b23891b9e07b8d3c8dcb05240a6805d27451b8e0d98cb68cf301641e8846f080119a62af91908cc30aec31993648cbb1a2475d412982521bc4210841d08323b9a094c1290cba109c2118ef08cbb45542148ee2825304a48ab465ba97644f232bc2bd047118f6602916e8c6314c427c91ce8c5f192c16d84131649154e256881f0aa604c4608461f8b6a2ec2302c3e5221e50043e845f78b6a17d2094c12922c1135609984d48bbb0ff4201805908f117362dc86550bed16864038b6d13650d0626e83408b1f017469b45778a1e0474431457384720af41c4455186960d3415e80608a4b100436283d28a2f0dd4187868b0d91144624a86348a0b16d484e44f9896a4e1c26f805d080200c41ea850b0a1e071c0b487eb1d0d12461738ab488ff093c75a446d8906128222dc04507d21e84050444384061fc43bc86790ba901de03b868d18d1104e10c821d0c96499a208c5cb25c50fe684190a706463fd21d6c35b12a10eae24c81c903460eb40d383f9075646c404a91b50d321a6c08f8c75021d0fe60d385dd23610eb60e481a30932225417781850302069c2cb85930d7a0eb400c806f00e234fc1a6814f06e2533a1d6c1a3030a12640d3838503020eb457a930b0c7e4ca434d868115e218ec859847d08a50eb61d58895093207240d181850b2e1af40d3818105de02541d686cb08220fe434944118b8e013c334810e87f307240d181850932165c2c984fd0b610fbe241863c876306b40e943ad83460eac0d381810d9a1a6c34c8c750cd6043a1d5d40925ed0d162818c96866f1804632432b86560cdc54b434180ba42cc201433f813609bc5b3433d92d20d6c4bd4339803e00bc0a5433795120cac1ef8a8e865f050409d85c6865b0174972432b950e2a22170c91b136e04cc4af42cf826633aa15fc24b26690ade50991eb25850ad624593ce854f058c24194a685470f945d742958246425213ed2a515ea0e2212dc2e716c22f82128c64b265108ee08f818a8467015405c422f8402287a116ca231a75059e1008167060908a62e680768443011407b8191279605da10bc64b0e4107ce017801d043507be13e85d483c71914131829483c34b8412841df973e299c56b93ff1741076632f84f8838b198c33041b5a7521d4a0d4c3f909c905e66388bec82e30b9c187938d041e059401a4167a832175a0afc651052d04be09789df1376145c4e441378386163a097c12f0aa226ca097c525113504b6075823482531bc42128ef281df1a5435b91c7267a0d2c1dc8717113e2d6206fc63f10ea32ac31a40d780e204a2068c27525720bf2066c64f0bd1031e38d8136810307242ca407b8c8a098c31d4077889a4c3a023c20f028e0c52012c6511399008e24281bd0fd900560818046801f041498e400d80b22cb2005c00d0632009478680151e0a002c03d800f23aa3c2c75c875c801f003c040400d801e01ec08780251e1a002c00a8f0500f6035c06a800f1c92008c6b6822100ee3c540068f0f1d720a9c7858f2323aa079c302833901bd003603b8f15004a3c3400680151e0a003c724807b01e607bc1c28f0723fe00dc01e8f0b240609fc10b407780f63c740128f0d001a0054782800f1c92002c06880cd01e60ab46948f2300ee1bcc74594c6804b0094005400d801600347868025853a0aac0e2400d801603440078e49001a3c5414f82ad1e223c7479180ef03c608b4789400d801603440078e49004a0cc40068c231e25002e007800b0103043c03d400b801636ac0d4400d80f6036c0f382350d76035c06a800f1c92008c6b6833106723c4c68e824f1e2e031c788400b80f6035c06a800f1c92008c6b6800b001a3c34040802506620ce41a08f13049e09347888f0b03ce037e09480c71e2d009600a8f0500f603cc06d800f1c9208cc11c8f1d1e123c64012863c801b0034040c00b01be0054782807b1e1206b478e80f3001e392403287ed0de60202006c00b002a3c1403d80f3001e39240328f1d1e1206b406f87ed244e1bcc911800d00120014906822719f9037e047808d168d003603d80f3001e34c4724400b802a3c1403d80f3001e39240328f15037200347888f1d01be3c34191882700163c2a06fc00d1e22037c78a80ef801e39248ea8f0b007a01ec00a8f051e3a06e4079806518f63c3c6b886f71c7d003606f800f1c9200341258245025e3c2c0f38f0c801b01ec079800f1c9200547828f1503720034a688f0c801b037c0078e49001a00f478581e700f6036c119400d802a3c1478a81b9001e3924032807b01e6481406f8f15002a3c1403d80db011e000c0068f0f01de3c2c0f4812f025a1bcc8fc815f118e3c320afc323045104be03d80db001e392412282331e1904b603d80f3001e01dc72440ef81be00547828f15001e392412580ef1e1a0c8c43b40ef9e62037e78a80df1e1a3c74007807b01de043a094c1e71a3903be0078e49002a3c1418c890281bf0c6400a8f051e2a06e403d80f3001e392403294d1104e09147858f111e3a002e00587ed241a1bcc0028d30801701ec78e80151e0a03cc0078e49011e002c787921711ae) (ReplayFast.packedGroup 6 0x4b2a077c37301dd18c635a8630845f0d94117425b8d36096a368c2e70da10d8e07e8362854f107c15342bf807a0afa19fc2c3067d040e0818d7a801f06c40074a8795fa2a1a5d6c6451759306607f8ca89823120c63541d5836207523a5c1b90e950a1614286cc97af1a441848bd6980f017420249a187c60f844d04c058a4e26f25ffc6d50a351ec629087b097af2f5c0d4c2eb165a06a45334bfd8a2a16c409741a587b606925fdc9e512e60e544c34807853a31723dec7bd100d159e0c38bfb0ace1a445b24bfb830e15a25e4cbc919aa350c8104be99a96249225fc031097e218a5f0c69105da218a18bc30f062e05045334bdd917e299c1884ab586be25e22a0c30f062207cc2a047bb85d62ad2234c7bb08d10fce1fd83f300692f56328932897a315dca0a4bcb829a002a549c6d9190d2a365468a9283ef03ac1cf81f6978f1b5436d8c06978b1b6c5604bb7823a332a2ded3f70b792ebe28c814a9747015c02d81a697431e047c043a587e60e925cfc6d5127916f611a82b105210e962de83fb07492e3e35f87649713160c2d74b4196820f624dac9b513852dc601980210435201e4038d1896db03645c44a098d3212dc34943a58d32282454443a387460e94078471380421c4a5b0c52112612cb60a38b2c960b0a445828292968f22fc0d34b3999b2138228dc9cb0a3626f228fc9cb0a3e2782596c13f006926d628d89b4965304741a6470f8e1e2baa592c4bf11d92c5e08f814a95573444555478b8a5a1e2a583c52d0b551c463888b40960b015c10e4afb86c2254a577c4af292d2b9636d899695c30b94a4c407184a201c256bc05f141101c634c80708c471fbc40186228dcb33843724ac9860e2a5a25dc4e510a212ec25c820f041200d2145c1a700b20a2a55cc37b07812ade02c840093ff27fc4864ab586720c52550c18b047607cc9c744c58ca62ec200cc0190989208e00c88228987006426146e980321ba20acc01902b1104600c841082e300640b8429580320a522e3c0190b8d23b600c88ec865f0064197425b8032096a54fc019236d071600c81c4801b00640064a9780323472547c01918892a2600c8ac8950f00646534a7d803240da536c01918a129a600c8b2c89230064248439d80320e72533c019153d276600c89d894c7006453148418032210252cc01914b1291e00c8b048b4b00642d2471380321c4a518c019279122e600c88b8944f006494c4a1f80324bda506c019236903c600c80f0806b006401a4a09803245d2500d3a1261602c24ffc13312a527de1f2898e939b45ec95d82d6936f1a5498546ab8d364c2a312c33318c1155e31286aa834b02d45ee81a50872155a4a4c12723c9250e00c8c6903124dec226863f070a104431c92f7120b02a423c490384c627fc03d48eb8b961a4a46bc2f705d20522465c1cf132d172e00c85ca917f00640a08aa090cb04740b5485d956e05aa3f4c41b21e10fe61fc87e919123fda1f4c3c507d1193632693fa90a3214418a4855828a21449b94853828a4dcc34884e0909b433c780824121f9212682690b10b4642b203ac23d1aad01c6985813c80df3ef473082411f5d0066a6786190031009e20d907a8033524442988bf00de0064432835f1091006618c835300e2009c00c869528524bc4309840110ba21541f0860d290a5224877406f909a22fc1a9807500e201bc1cd8346917f533c30c8b169177051427241e584823fea03ac07506a62c5c30c81e490f7046c43d48898906103243dc54d02ed214634884e48cbb193c99442ffa2b60bfa0afc0b502bd039e0d881d281cb05142728691062101d60f2807100de01d432e8bfb149901d642880e701ca18641d3884d0c1a01d41ca888880eb21eca5a807490f701c445d93b110f5222645f888906b601d2463c2431d31227e35986c89137192c9fd489584963ada448c4b722ed21f61c3869290ef426c36390a4843f087c534487590ea35f20c9c877032606447d348778016063c7a348759ade06540c78f2a81f303e47be81071ee503e607c80fb222d21a604e800a907b09b47a841e783ce0f2a41cc465008a105c1e283910f360faa2adc55b092a2c1a061c5a30185079e0f380510c1e20e234fc6a30d3d028e2408461093e492c051483b8a72139a262d17509c9130e26284c300690f5e1eb8b60907331dc11a449780f6125c5f44837906e06ac0d98fec906f53347f44833892e2ff2413c3cf26a64cb2411c0971d65030e2408105018649f2410c41f188120462da82010bad201e5068d2e8fd70f649ba47e9863e42123e8c6f114e21ed60ff820115c11ec636a89ca87db0fb457247ad811e0a6c91347ab93262672164c72f253a30820f7c2c903fe07ba3d3c4790b7611d2388cb010e211e862da944e8f2b006c65e4793a15e446411e90e48f1303ec3c44791846a4fdc158828e8f1f0b54337415981c2298c35e91fd02b11e2623087888f1712d426f478989021c8a3bac9bb123e04cc4b147738d1e15423b7c6d713091d7636c89e08eb71d6c4c342a585520a94868475b926a0d844ae4753824e35d234fc6a50d3e2fda3a8ca231a4d1b9e0d586e68b9b1a9c2e6474183562e3a315c1050c551cc60478ce8890f121c61e40e3805e038a16bc5d105ad02c62e880b08e5f122474243c788be0f1a1e7c483079d1ca632893fa8e4f)) (q (ReplayFast.packedGroup 6 0x3424166854b07f603341ba836f05710b3600c80cd062a0bb41de868b0d22479428740cd86ea03342a58147288e006425a83091a120baa066c3bd24ca0dd41b7801907520f5458687bb177e324c44a82cd00aa02fc13583f30656536406643f39dd243cc89290bd053a3062166c375161a2efc932801907520b34a6c86470bd10b3644a861b065617ac77490f3224a207416643d5828e511c00c84b5061234241ba82eb8d3623b4072d4c50c3500660728c2d003108163af81a683530ff43ca8cf5028a214c56b84e081cb039410282eb0c26039400c820505d606a428983fc83530dd452b85290352293c46442eb8032151ca1994c50d360bac9d088c885d753140a281a700b210041ea8c4b19ea324c9b9868b188a4ca2102c0e500325314635814510a60fcc27040e581ca300400c8547298a295c0a2885509ca12ec344868d17464fec9538c4481cb07dc00c80e50b624fec33685170252322430693b71dca2a320fbc12905d500664d48bb118ee34244d48205061a00640fb43f38972017c10ad4330801006610685e7042a00620fbc89b135208140fb9433119107de4d48c77040a0c341838d090d364c2c27284bb233e07dc4484205840a31dc175c375147908164d48c7706ea1364102889b14ce53141ed9433287a1ec44a589e3123e26ac0ff809d1c9e10a4235420589b226a463b836f06ea081426e865b05730c54345868f05d64fec6498c44840b13644d482b91136081215cd433298a33d2102c4d91352511c68483f3135231dc6848ca328661364a1e836f288e05b41ba83a90d360be430d85eb26162ce49fd84e1006a19b4333830907a632343018895107e0774653874924661d143b88be31ef208145b1826905320ae41698cbf0e96447a26ccc7706ea136428a85b10f55136644d869b0b8e26a463b938f02520dd4978930b05d6214430d84d90b9217ac9fd8beb0bfe19b434e86030fd232a43f4801f017e0d4c36088290fe217c41a9876690a3191c2e185e88b8f34244d48ca30b8e145426f45c78d364e8463b837513523424596861b1946511c1b7869b10a2051c18485c725e228ec994861b0cda1a4c30187e9195324ec5b0cb6110be091420f8ada94774c2c99480bf06a6186c34f86c110521fc42e385eb0cda199c34986030fd232a42f8c5f116c228ec12085da96c331bc11e8b6099530d4c34f87678d8220a43f88766965b191c2f4868f0b822cb2653d47104560a7489645f18fd217c442f8a3b048a107c89145f18fd231942f8823d15b63b0c41c8ec4979321d41208bc88ecf1b545628ac70ece2a6a651c69109722cb6596831494771fa420d84251f12217c56d90c31476459264dcedf082e3b821a3cb59068d23864708c9a8c8331ec19b8640988b199c69549b9992e3ab24c9c9b9188a264a61dc66d26512a8e8e88aa30771145e28b8c88932739a473f47ab93261eaa5b0cec515b6105c7614a6796c224ea4efca671875264e4c989de9943328475a842721e1328621484231d5d32561e58c94993b43dc879841721f5326e89f8e571dad325e86f841f21c52a362d08a8c935326a46358c95a8aa4e3a649d243199e0ef244ac89529363a9412290a4912b436444a908c98d753146354c8d9d4a432c20f90c498d731dc1ba8a3d18d61f2c1fe4c6b86ea31aa645cb9f127531ae2a381289757017420149a9879626a24cac9991322263c5d58994935331dc1ba854718d6017c4d44c6b98ee0dd42a382110b1626a62d889a88423084451e8c6b025126a62a38129135132260948a3c98ef0f04606c66d27f526a657289a88b17179c2c54b1f81ee47ca581cb031d6a10747584b03884210a487a4a8d951a093e5818247849e090c1238eca849f3adc12790d89033206475b431f963e0c7c606900c863f0c7c18d9010963f4004876483f9d6e43dc20f90fa8fd31fa441f458b8b16100a487c0310042052a1efc139163e243448883df121d2066879841b21ed0b3607f829d059a1dc437b92331031288613f8a2098e3093c1268247210117c674f8ea91c9e3a5c7518e9d0be220e2637ce9f1d46105c74e46d18a321b42636d44327f931ae39483fc8fd31fa4212841f21dd1fa63f490f498cb394472a84171ca5317676184171d89314607e81d6988b109420d901897c73bec7658be31e052ec6a2a83cb16be214232dc5e327f50fc632d8bb129923b520d4c4dd07e206a24efc9df0a3a2722470c8e11daa107476848e188422382620c3150d22138a61dcb2d0621220e1f1888328a51aa63548c3a984f16dc6134bb1a95a105c7674b79861e0c4402d918895a70f8c5ce8c62951342b476a824121c5201682b8e948b3b1fc4402945116f2167240fc4b715a60f442b44677a77e171c54445798cee134a0d2c81f0af204c40d24b778b7219545d843dd8c96025c1ee49d99b5e289c68080f087f72ddc42883fb13b130f61c78ebf047506a60d4831095a712dc56988ee89931324a284c3384024a2a5f0c54b17c130b63af9455034d30ae8c883d89847406c4bf4c1d803e0212566cf2918ca19ba403c245100d0096a5e8a6900490b2e1658a5f03fe2b3260dc6d518552f4635c84b50a5a2f4250dc105143505ee0b6817b02dd304648c908b130d06a634881a895fb041460841d5820a07521f7c0fd07dd038e01880e28ea70cec3a9437380d6) (ReplayFast.packedGroup 6 0x2a4436a827703f618fc30789e90b6a4ebc0da87ef0ff61d2c554822703c2187a3a5c3e513423b9496e894d127a27a4490809d044e3d922a9c2e904c64e042a98ebf0062062a262cb5510b20ba461e41d983b2277c0ec88470f7613140ec89a103f61d2c17286d52872335a3ddc9a10f76197c50882188f77076442384c503b226840fd874b05ca526436a8cd28e971b545f244c583b21b545c041d989a21b543dd86d5098a26840ec852784a208620ecc9a103f608643a58bef15520b9467f949919f6076467b44c58daa2684262821904a23ddc5c88bbd0aae183c29344c5934207ec2da93af0fde1fec10c82db0c9619bc5a984c514e1149e5b9852717211e5636a879489a70f9426949df8dba306a4d4c1ff04f526864d084d08ba70b942e94847908e0d941ac8a74934326a40388bed16ad147e4d0851e908f211c53048b98d9a2e242d786850b0222e24ecc353295d26a60388353232620722e7c5b50b9d23a61ab8c32904309144104711892a1c42468c10515fd20862418820844306ac11046e58dca4e5a3dac6d5050e368a38ec6d5050d19d6293867285b30dec4204071963219d4038825111d21c7436a82d90f6a2a6c4fc8aa9158e04cc50582a317421fe23dac7b5145a32bc66b81330b6e08ba3dac20105f21d2c67d85b7050e08ba3a5c2f907ca176c3fc87810f691c7603882db0e391bc61de8b3707811a7e6b48e11049637822a9c07b092e114a16ccb1900e20b646e6807103c6154a33ac2d900e119c634c83b48aa71c6c16d864b00320b643078a990aa50b66a05864b24da16bc16c8a1f1421154e119938e80e31b544d686d511d2531434f8bed0aa619c4038874b11d21a7c36a867106f21b6c5e28a43013a19d43fc876b11a23da233ac6db0de24ebc62a8d350c1e2b92338c6d511d21d2c37894c50d3e2fb42a9894d088620a433887f90f020bf433a88ca8ce3176c2ea83db0ce21e2c36089a79b721482465cce30d811d2e36a869f17da25922a9c9ad162a2594378894d088620a43a587f90f020bf433a86c10aa61eaa3a5c5db0e960f9455447b5850e0c123a5d43111960f94307874a8d3f2c645cf869f0c061ed2474c6d5106353144f2469fa98a1b543da89e5129a07fc00c86ab10e61a7c28d86c110521fc49fe943119ae0f9467d47b5a98a1b5435f88310f6a0dec1e08dd5262520c65dc8c09167e338c41848cb87ca0f8463e43258d7e1b6c5e383251a6a22ee3788ae090ab36e430d455390e6146a0efc7df0f9a1fc436a874b0aa6077c6908443165d15460b28550814703ec0514521939614844cf47738d1a1dca1a3c2ef07364ed4440834690a710bc2d84673826619cc83986c090a3043414b48318d4a20c4503484786be2d2240ecbe906be0d944a74819a15e3b5c12591188f771afc47447b1803213423d5cc05133d1e5656f898c8ecf2ad449e47518b2e13423a5ccf719e62aa49ff8b1c898724d41b3898684b7130c12d45fd8bfa2eba18ac2e706291d1690087448e93183c2a347458e8e0a4a35cc0d914dd10ee4ea843b13550d761ae8b828cb7217c758823d1d89078e0f1938e8c47188c9fe464d85d20e3c75f8aa08c8f192c4ec46039b7200622fdd3af0be34eac30f45cf8d5e089c5f893fe808f011c187820913bd171e7948239057a0ef22cbc61500310fce56d83f318b9161e6648cc50015161667a83d30b9d078e5d6805503c5058e01e81628adf2c4405b42ed85da211a1a3c347071514b62968d40882300d422884108a5b1a345d340279ce239642128026874f0e2475f83a68a5312642cb451f932227dc4cc4517921e2eaa280c501083a10a477b45019dfe10848b244fd919625ea26cc51d12e10bae44991d307150ae692a8d2085171b5c4f4422d944608b43a8856f1a2d07de36a851e8033325400c41a9862e08241078bdc8033303400c41818bce186a0a2c41b218503366508818803300641e040a78572269a00cc7cb298a029c066869b00320ff436681450515006600c8d09014e060426c85ae83030064066851706ea0baa053d4c5019a029c1fe8019035214b41ba8b12814f03340fb83750032145c2a583bd0d3616bc27e85010b0a4c2c9d080cd1a120dd400c869b05d20e745e7810f0302029c476861a8a2f12d445d44d98b0e161450644bb9792392a066cc0d0d364bc406641c18382326c20d842522a507068a88edd083e453a066c0cd038217949fd446b884e392a0e0c0cd00320c1c68483750d36186c0e08209041e192c33785fb08d5070600c81c1097616142d744bb819a4b7408783bd1a120e721efca1f0cdd0706a6281c08423089c48d41c1819a0c341ba836f00320ea430d86b9077a12ec2a58b0d04220ff48eb81f325ba0f7c0e0818b097a218a25dc01906ea186c35c80cd060e342434d84bb192233d454b44bb803212d4066830d09c90bb66618e4b0836332400582ed03223e52235cb6f164a00d21fdd4ab1fb2106c7ef43f3884a107c89043d59cca39aa176cfa308363e92066d4c501990b3672e823d1cbd033634d92f106ea0dbc06687bb192628f41fe87e916c2322a066c0cd00320dbc1ba8bd10c350336066864d06de006416683150d160dd40668d0917ae2f82166c2ed00ba0b340a5832b8062100a176c375059a0bae2a58c88859b50cc06642b98db626aa066c375019a))) (q (q (ReplayFast.packedGroup 6 0x3848e5869b0e26011a0b8c09505ce17441a981710a810a8e33a89aa852b1a6c2fe417181c2025417385d106a6472c990824d028e4a9a03dc0e10d760254173869b0ba20d4c2e2870f046205c48e58777117e0f5c03d417181c20d4c04a869b05ce1aec2e285d102e21b448e541718b8a0d4c50484c481c302541a980e102e2316499091cb028204c414a889b0d7a0254008869b0a3627ac4dd85d1259a4bc425482a3135505c61a9809501c20b9c2e882df02e2150216fc02d0bb2038600880950d36146c1a980e105be31648e58131052a4bc44f589ab143a204c32642df805a025444d8011012a0b9c2e8835310aa150214ac6ab0129093635d85f0847f183c55141798d7a1322070c353012a52bc5f681790ba217ea04ac0110a36219c008876506a652bc01680110eca0d4c1a3863f07820e8436682df141a1a040e285110b5d00b6008851b1a0d00460088d090022035400d918b012600b401480950d6e17441a9829501c21b2429f853b0806053c0778339033e0bb2070c2950ba200446d280d50036462c0498029012a0d840a780e1264e0d2443a824d1c950386008801b06c20a542e88da501aa462c070802d00560d4c8e38515085650bc20194030c1a08d411f92af0132174400d802d0806024c23b851e8857471ca158361852a17440088da501aa006c8c580e10056183411a8c3b04910a5642580118d6e17441a9829528521b2429d80110c1a04b2008ca4f00220a541a986b70d9214ec21583610a7e0ce428a94290d2a1eec2168a010691135636c8950885b0f8ca1887f70fa607fc26a8ad312b110ae1a9884680230d4c35b829528521b2429d860d0a7e145418c892f125624dc1f185b529621fbc3fb87d70ff61ebc49884ab08161ab421591cd085a13ec2fc85f7020206ec008433995f625ea096c2e70672472c09682092641211e1e087958cda4b221b0c95706c225fa008c2ab00211d761008ad2852b0d4c14a87950eba1adc8e5932104120b9c42e42958c1a211c1a987950eba472c990820910de26cc107813105ce1adc34a812d052a05c409d86c911d614544cb888313b921be1a9875d108e1e548e59321041221bc10782e70d6e1a5445282950c1a1b240b88515027623ac61881310dae267c44189ec914b0d4c35b85430d9121be17386b700322176a1786110259211e3ae83530f2a0b9c8e5804700660b9c35b91cf0c1a04b240dc0af021d1e563ae89d90f290ce6173877706720c4c0f987ff95d647449f6834b01d605aa3bbc2e72642472c0a0813b254e2baa3aec7770ffe1d744c247ff8dbe1ddc86b4795988e1e523ddc94106c224fa3cac933130a0d844ad434992160d844834339867204b60968af716522baa096c34b069204b443247798dbe087a3bbc9b715b918f64998931126e24ac31e892c8e971924337423f83fe08fc10087e9159d0926124874a8a3f17441fe851f0c8626523b3c92d07ca24ba3a5cc71118e3a5a124c249047e093475541f983f2248c100893e868f247435e834687f70bcc5d243d587f60f52378c85d235a05aa077c2ef073603bc8ae428b8516276a375c53b238d0e861d083ba8d9f1a34348870e8d4b1fc49d7467598a6134a31ec3e10c7a1e82326cc17187d190e85b90bb083e31ba28dc7950a3617445ab817917da17ee4f893b483f3080c5da40ad8c9202b40fc45f194820474575457f85de19da165c5d10595148e10c89a08a370d4ca57879482e31af4173830f0412472c4878b7902e247441a640258276009223dc01b005a100c23d44c98736229213dc4d104ef077c00c86bf0d36027458c860310e62ff450041df903a077c34c809d139a09ea0d9c1b31fd606ec82141b3836606dc80741df813a09ec13b81de892f10bca5e439d9ad2206c6c34277816a068c16d926d070a50fa0efc1df013a09dc09e42d9823a2e3213bc27b013a1afc32191a91a8209dc1cf839d01ba0b621cec39f1a82190c1ce81c51a3d09de98586850d9e0e2c16f817d0c8646a46a081c51a3e2a7a0efc09d04f617442d885af0a2a132424b827703be20a213bc6d50d821a9413b8aec899302d493683ab1421125e04e827b0b6214547bb86c1105217440efc0b10b62145432491a90b5e4aec2bf868516ca15b4a0586bf06f61bc41dd884105be22e467781de86f300cc84c432599ea3244006427b8d7e09ec16d8ab884f717440f0c21900e1027636a876709a207843e5809c83c30274a19827b1b9a078436a8bef19fe2aa213dcdcd03c21b54192827b14290c9636a897905ca1a942db8c5f0ce61df43bb87f509921baa13dccff13f107860f09253013a06d6a01930b0d0a1a040da41e183c250cc04e427784061ffa0f0c1e104ee1b545e383790d4a110c41486c10d7e0c94307852284ef21bc0f0c1e10daa25944de86751a22183c4f488bb12f1078636a8a0f03c220a448486a5119507863bc844300c6505c4fe41d9889a01ec481868d128506d6131936b092e4ef41ce409d8ba22c6404e86d51359027626886d50ece027430181d8813b1b5413b81d9134207ec04e80191422183c32981b5155217ec67b41b587ca176c4f485f1127902764d081d916e22a4436a82770d4a00640fd81b5129a078467d8a3327fa02743fc87f50ed620b413d86c104aa145428d8b7f0c990786307874a836b076400c89a116e2) (ReplayFast.packedGroup 6 0x30e87083c920aa042c86981091d5a01ac87190e70b5a194c061827d21b9030e242803f052a117c7a987c50f86030c125879f0f660a6c1f58623078d09f6870809120aa042c869806b21c616b413e851b21a109f602c810b0212438c13e8163050627ca0b1cead0492058c84140d381a609f637e87c904f9034e87184850b5a03cc06984a484fb16b487184850bd1034e82a81091d5a438c2d680f30f8a488c2fb810b21a6042475690e301ba0a8414d90e921a218cc0698455078620542f5827c81a7042c869829b21a20a8487481091d5a438c057846f0cc2437412480d28bf7438c24285ad01e64c542fd45fd832240ca2fdc5ad0e4917de03287c50f821bdc007800300f117c62d690e30bd303cc25245d5883a437a2e2cfbf0b8710f487045c1832a47d459345ad882a438c4dc90df082e2d7c86e457f8c660e045a785ff28d515e61e8883308aa1004868861d0bce4eec841432180a6150422e846121c20f4419083ff09ba3efa2a0c8dd246e420a190c5410642179c841443d831a0644819811f087915464328ffc8a8310042c7845d09ee3efa292c9b3039e2442290c7c11cd90db62418101093e1f1491186f706d9077e00881df157d10460c484108a3f1f4c2bc451b85362342288c36f17da28841df44fb802225da27ac0fd2589096e174825a89931bdc39244c593fe2642261c5e707f90c0e1828303002212a6172897683cb079444a449386ca2d2a248c35706be2e621accaaf06b2299223bc55f18ad11b626e8af0889f023c9814449960620fa216d14b1db6107c8a1442b97b20eaa1ccca1f01260eaa156c54d0b1905f609e80eda76a0bbc077863f08ee18cc076839902fa16bc36a8b4c82fb03b49da839b0c7e11dc31982ef073205f4522842d298a0864077814108560ab4994814d0eea3eea215cdd70d990ab630e8319055a10aa1cccb6b16ca283433742ad855a124c1cc86d30cb110ae6f186cc81db05f49da84770c66291421694c5043218fc8ae839b01de004406e80ed092a1124227823b00e210ac236417d88ee291421694c504320bbc5b5915d073603bc008817d153e125422480710b5e341a23bc63f235218fc31a839b235d11b610c932925e201c400d442da76a00641b7861510b110ae34b82190d321dd46c7886d0fa22b0c5748b3c87f739f4008896887af098409e43ad875a2da400c8a9318290eb664383ad07ae184c63f43d787f6321c64085b50856320c32a8a8b0402175431187ef04aa1fec5bb8bd3276a0f5a215cc87136e0eb21fdcc870daa183464243d78db230521d6c6d519090e9e3bc82ca8743323467c8429083a3a7a1c8c94f06fb0eb449243618a421e2c3d5435d86ee1adc1bf434980220d521a3c97906731b5c4b8431d947e0c741918f62865f1a4c0f6812b151d09363e4824c865704741e986e8861300441ae86a0860f069c0d1811f18e90b2e1658a5f16ba07f4579416982da14dc043808501b200740b4424984921ee2179d0ad1d36107c85542ed9a8e15fa16fc69926150b767698ed90a9e3a220b7c16f0f7a343a15ed4c503d2025c4f8802100ae2d1c10c42b98d0a0e3a151c0572436086a14ac48108be20aa142c3910f4a1c0499681ff1071093620b846c841700fc03c8a2b01fa416a0b7c7bd057105b60b6816f003a0b720f2c1e50416093411e865b09de39da126ce9f09de39d2105c85f04960914a5141e5841613bc7f981e51cf1083663d83a7057a22120a3cd0900320df43638147060e00641be820d0d36144c1428147079604a41264285992233d43628a96828f0a1400c837d028e51545af86c71881051e00c837d0d8e0064142824d06fa08349c7869b0612051c09485130a490a16106828500320df428983fd185a09343638128850b0a149c7421184222422142c01906fa1b1c126820d0a2e5154094420f8c96083a12dc3a705662212126c0191d1908fe00e832a841f48044288086841b0064309837c8417196c84f41a98d362b220acc2f323710506682894a812b1a2436740258c661992008c0251a1202543048010812b00941a9801102b24c848e5805b041a0254248401182b20094008835303520504a148c4c83532fb400c823f02f105660ac8609002206a40ac860d028106a60128c4b00322fb40ac82e706a608fc1264159804a06a4a62815883530d4c699419380321f8a0b8cac50daa2b0a0acc01106a604b40a0c4c313c504b617386b7025a472c09f87ff264104ee2c38cc3082e064c81581931e6e3e62070c5870272106466140958d2e1a342e08094817b1c743ba40958d7a298c2a88034805b05940168159046901ee32785c3041617a2016c6bd07f500965ab94c5004a00443ad4025802203bc4f1401b929626ac0a68775017a21a448f4011812a1744012802b00360d4c28d80112642086c480940311650096016809505ce1a6c2e8835301c2009403d813b145206a209dd1cb065e050409d932105ce1a6c5b892a714821aec3748a7f0a0e16b203dc025005a02541a9807b0bb24c8410791cb05ce2c5c34d8285071d01ee012802d012a0b9c2e883530bb21502012c0e10d760254008851b0ba20d4c03d817118b24c848e5813b02821ddc0fd82090262096c27a89eb004a0a8c4dd417181c205c416f8353012a0b9c35d91cb2642083c14a824c85bf02540b8835305ce)) (q (ReplayFast.packedGroup 6 0x434c00180050b5a438c051875307063ff481981750641028e869905521b60efc50b406d800a06340c8819520663efc17484dd1145001e0068ead02123d8c08690d3000a000c82a81110b5a438c07980d90b4e01b40c880cb2066438401e848101460e1c0008007044a4342036c00d1d5a04247b180050006415408890e314261d0c3e4816300da0f4486f90e108c22bf20b1d0e320aa0014001811114261cec38085a7001a3ab40848f63021a434c0798f4d0142088423083d121c104460d781ad21b603563a98ffc80db04247b180050d161a4406a8deb008601048418fbf024201b2065c1950221003682a823b1ffa06b40398065000a438c07990df09060fac085805921a6032c37b87ad21a207d40b18091011a4384819812b0019058e002807320aa437c1f5810b21a6019411d8ffd035a438c24180f300b2032c37b87ad21a20c2c1c090da819701cc00285ad21c603cc03c8163007607ac2f380ca861701cc82a90df07d6042c86990e3090608ec7fe81ad00ca000c1d781030e7231442cc8b6c8477000c00281271995088600280d504e6420c02f8a58839b1534110403d800a1a3c34586911bd609bc0e64003a1c613a400190dd007a3ab451586f30f460f3c86f42219182438201ed0df000643740848f63008a438c23284e9079e1e943d987010441000e871803d0005073643e90d08007438c00190e523c63ab406190548007000c28a80050d161a4428780050d161a4419d812710c5000e0019054819708741858fbe8007436c0658ead021a0efc00180dfa3c64392001c0cb1d5a043486983af053e06bc0018f6321c6169c045884f163d032e0d780031ec6022c00285ad21c603cc0328039018643942d387990de61be43f6873f054a1b9c1c39032800716b487180f30212042c75690d320aa0ebc0d780c321ca020400184548187073486f40818b4e4a443cc4005a1c6001401ec48321bd001600290e501be3ab482a90e30b4e3cec04084e9087a437482a80df1d5a030c87180d51bd600ec01e8fbf2106437c1f78ffd0a12141c1954081a1c6437c241823b1ec6001487280df1d5a415408590d3018616b406587990006115404090da88ab019408185208197438c11d8f63000a439482a85a70216434c06180f30df21cfc04080cb21b5020606e85b1010110f611d8f6301a6030a1e3c48121c108ee11d9054859337ac366423b81be3ab401c800521ca030c2d690e30b4e1e6437a86f90dfa1c0439f87c90dce40cc11d90dd059211742308454859316b487180f301b213dc050849f1f7e12042e1423b81be3ab400290e5007216b43cc86fd0f921bd438090e30b4e030c06c846511e60a5427b85c4822310f47df40dfa1be04247b19055000a439406190e301aa37ac06f90dd00a608ec22e846121c20f442ad8c0f196611dc2a69033032206ac16481770222046c4758ffd0a12332a164c7330f9218aa11dd0e3090641540848f63000a439406185ad01b22bf43e287c324461ecc38084f71f7e0884004840d09d213bc2a8422182123d8c82a84f71f7e03cc06c80a1078e06340c8854d029708ec81940dfa0aa04247b185ad21c603cc232804515fa1f143e192230f3e1c0461483e9105e02847fe84c71f7e06344fd40058186437c06f8f63099215e486e90e308ca043486985ad000a43a424387c30e021502002c06b21c6120c232814b21b616b407980050b262be42cc84e9093e16441e7414ba0aa0434869808b02061bfc2a04005a1c611941e2848300d616b42a6814b2066157c87082c909d200120a5c04521c6119482a810d21a616b40798191106a088422d829f0222045426390db1f7e10ac027814a8af3478c2644005a0aa438c24185ad01e603645b68af90b32153424f87c30e5a1ecc38083c70e5e13dc00290e11f7e157c21e8bb7206620dc0bb44c981be437c061905507d73d8c75690e3090616b4079827d0e7a1f1414090dd07d6127c373845d08c212368198455996a43821f5c5a921c50f1e07980d909ee028439785c481bf437c06185ad21c603cc084810b1d5a034c86e805901be058c03c803b1f7e10bc26e84c3015e162a06fd0e30186437c06990dd090616b407986f30dfa1f2425084a508ba037a0e6c4e90a060fbc7fe40df8b321e8c3ab805920aa042c86985ad01e6037406c80d5085e0f1c874884101be4384a62867881bf0a843d1806b0872327c24680df0bd607345c98c1e878f16b406e857921c22db42748c20856b0e4c1d78103077e22aa069c1091d5a437c2d680f3007e01e437986fd0dee1f2487187a3079e13a482a810b21a6120c03585ad01e637ac62d84a521c2166409b9033011a06ac08180150f5a436c874857f21a1030e06190e321ce168c82a40c3a1ce437c0618f6320aa034c045806b21c612142d680f301ba06c415a800f244e1c343e0827d0eb2127c756845d08c2119408690e121ba434c02984330af10ad606990e3090a17ec756810d21a60a7c14d90db21a217c43e187b30e020f1c87083c908c20ad41c29032878f438c07980db0c660f1c46e908326ca09ac1c285fd01490f1e22e846510660f4486e40d3a1d2034c869810d1d5a41542d690e30e9e1f1413ec5ad0991034e045806b21c616b415088d120a9030e86f806b21ce16b4871810b21a6415406990e10122030c87482a111a1) (q (ReplayFast.packedGroup 6 0x120424f87c50f861bdc3d9879919820024841844124520a0ca1d90d3143e115486d40a19d5a438c82a80a321ce013c86e8083082a063401c80a51ec500e608280390e4a1bd437c87010e7e02849e986e708ba1232052c18d1d5a02ec87290e3033a40cc0d58a130e7e437c5f384e90149028e05d90e521c60004051818d01963ff44078ead20aa035427590de81ab167c39f8be721bd032e05d90e509da0554871859b0ada032a051d0e3017643942cd856d009e437402e80a323123ff427680cb8a1a2702061c0a3162e17f448b407f836204143e287c70bee1bdc39f872500fe33046288f63058e420c91490d2809f41541ed80bb010600040278ffd101e10da027c0c31d5a013c00740c3a1c602ec87285a7020a020c20a8a2b0df21bf439f87c90762063408484a6802b000400a829f21d2287c86d40bba1c6000406580bb20aa030c06a41098002117423282331ec5035686e8a2b0dfa1f240828083082a000406a8f63046616a422e84a681ab28ac37e87c9020a105414090de818702ec86e8a2b0df21cfc82a8105014600040c688e31ec6067481981ab03a6168c87380c301aa151205dc42f0105027e21790dc8107415404190dd013e02ec871409f813e042400c84fd1219042604f80a30299027e0008bbb1d5a027c04190dd031a438c08488e31ec50426000819d01ab085c964409f813e028c2a5409fa1ca028c58693f921ca028c2d04083813e028c04185a121c9027e04180a30a85020e04181631d5a438c04190df083e415406190e70b46265a041c4e921be43940418ead013e117487190550906108457e87c524461bdc20680090f31027e86f8421014600045d983d121c2027c6108f630f524d5c0ce873f20aa063481981ab1426438a041c05d0002020a069c5df0a31028e87180a321ca034c06a899721c6028c05390e481ab0004211842921ba3ab402e808281a7034c05190e521c6437c82a85a7014a2702069c4150146439487184c7000213a486f888d230a3ab45f387db0a56029e2d39054814b13ac27790e7176e3ff2051d0e3098e000426e90dd0146029422e80a70197486475640a78176032a051d0e301a611740518531014d034e87184dd21ba02ec263800117763ab4065c03f14561bd43ce83e921bd02ee20b90de814f137486e800108ca3d8c02a875f01763ab4a5784251555029605284dd21ba438c000852f0a7a268c4e484651ec6015405d94af1a35029687184e9014614f405384dd21ba00042328f6300aa08cc82a818d033a40cc052918b1d5902960d5810514561be439f85a903a5028e86f84dd21ba438c20b8001131e15242328f6300aa293c05d409f8842292c392406d829a052409184de80870474236403d81f63cbc050400f8002462a003c46508b500168728003886a021c000c0011ec60424756810b21a6000c873905521c616b4003800521a1001e032808f0a3500160008f6302123ab4032810b21a6000c87390550362438c2d18485000a1a3c345869101e637ac43e83812066436c04683af1949000600190e720aa438c2d184850b5a03cc045803d093e1f0c3e087c70e021cfc00381d5014200040218039001e420c756874721a60b14052400780da3efc82a800701b206340c8814a807b438c232803d21b901b6871800321ce41542d184850b5a03cc0208195001a437401e88a1014100f600390e301ba1174230946721c1001e00180050d221594871800321ce1214002838321b60e1c0de90d1000e3d8c084810b1d5a434c82a87310b460ebc39f8c50800f00141c190db070e434400190e7037a438c24280f3000e434c0868ead00ca09f46b84007800a001c0c6838721a2023c1c190db054a000c87381bd058609bc01e8ead00da415201ed0e30006439c24280050d1e1a2c34885ad01e637ac03980650072055c3c4872304924384232832f21b9001e0039054801b119445088f2800f000c87381b121c6168c07981d30006439c87185ad0aea1d0a001c0050b5a438c079800320aa044400390dd007a3ab4105803f0de61bd437c872b0e021cfc0069033013e23cc0e881d31ec6166408586b921a615341d7817721b6046c06a409f813e3d8c00380d321b9003600390dd0b5a00f4756820b0de61e5c006800521c60364095818b117a073204fc00721ba16b401e8ead04161bcc3cb800d20aa001487180d90322032c81990e10256062c2a688c0807b003482a800502123d8c01e806d832a3efc02788d6807b001c86e90e302123d8c002800320aa044447986ff0e5600f43a9838315f23ff443d9032807b438c0848f63000e437447987050e7e043486980050006415408880f32546436a006c00d007a04240d1403d801a40cc0c6800721ba00140019055022216b487180f31d5a082c01f88e30de61be40e88f630e561cfc08581d321a616641d786b921b615343a9817702363ff2006c18d000e4374871800d1d5a238c0698f62801b063400390dd20aa16b487180f3021a04248698f6308ca23cc01e87070e12482c3e4848721d210ac86d83af05a1001e002800320aa04442d690e301e60034756810d0212014c8698f630116001c872843121be01ac241806d0146058c7df819f008200f404f86ff056a1fb486d82a1075643a20b1c43128a9028e82a800d1d5a014c0848f63000e43940368431021a) (ReplayFast.packedGroup 6 0x5600190e10792001c87185a3020a122c22f800f093e3ab43e2800524462222002c00709d60012003c00321c2001c24090e2801b06340509356800f001c87280091f7e438c2d3800d1d5a00ec79d400d800e4394871800321c200247df90df001a437422f80a700290036219800c802b117c417400d80720102003c007001a00e402089b880272094081876c801b00247df90e700aa3ab401d80fd00f21bf43e486f30e561bdc00990df21c600e47b18059001a3ff40d6801503860132006d0e7002600e47b180590126438c003800d075a437c00190e109120f240048fbf00aa3ab401d80fd00f21bcc3d1840f0d5a1bf43e486f700d6145404880011bd6071c00a81ab022206bc81990db024a4ee450f834321d20f4c2f6803503b61b8408b81190fb212ca00ac09300064384244806b012200043f68299002a03c4869849921d2113c868803d094101560098007014901263af8eac8027000c870800d21ba012400987c321c6041462d4049a1ba001c00190e121be12240048fbf0b32438c082845f001e127c75687c30e0213dc020c75f1ec5004e00190e121c61ecc15688c0801b437c00190e1001200347df4007885e001a006c4e90a06308402a8ffc800f437400190e121be438c082845f086a3ab4515824d0df9000e0048fbf20aa000c0038f62800702dc82a801321ba438c082800d092a000a006d0e320aa004c86e800d00123efc020804909d2140c86f8ffd0906105c9798055a32e2c9a024d0df008200246f580491d5a399c5ca81a1076a157c5bd4049a1c6004c86e804120aa00247df8a2b0de61cac0248599026e013695e90328093438c00990dd14561be439f848300d6010482a8105013200247df800100aa03c414c804902c240ca024c08d0356063c27a4041a0aa438c082801321ba000e87381b10b46000c0e9818d1cce3ab4212807f0e9d000e00990dd0e7a1bdc5158ead0006003201ec45d27c1004e0048fbf002600f47b14013801a10bc02c800108de2a541e883ff0cba19e2006c0411ec6004c026808921ce43940048fbf0002437c275800d0172117423790e321ba0f3c3cd882e801b022487390e521be13ac00980091f7e0124819811500823d8c0c6808321ba028c87185d50019004e044801321cd022604480411ec602de23882c8811300247df808921ba1254024903300823d8c87280b7004201342298ead0a9a109c3a09054816f022486e80411ec6000405c818d20aa00247df90e5009240cc08a81ab056e438a044c0411ec600046f58a95076a303a024c0411ec6026400480010112439c24a81c301e201240c688bd005e0074018812b16aa02e405b866926d611c412e8a1f0566097c5824049a1c643940208f630112439c24a855f28d243740048fbf099a012405d8ffd20aa169c50d40bb8112439c0e1849501320004092931105de0e8c1a740a78f3e1f1457e4089a1c643942cd808920aa06c408281d30e861f242ea874e811301047b190e3002643942cd8485031a399c22e846f21ba108c044849f0f8a488c39090de8113438c0829054808300247df803d800e415201cc0091f7e001e0ca8006802743940048fbf1d5a00ec79290e2800f438c07d80091f7e010401c90e5007a437421184cd11e6001c3818013018d00f601c90e521c600247df804121be1074241803d08c243841e89055090600247df8041083a00f423090e108ba03ec2d3862b0f8e1cfc0e986e7036240cc23b90e6809f120c0274039a1be438c0048fbf0082120c01c90dd009f119420b803c807300e40008431011100e687180fb00123efc0208ead11c643744dc8725009e1bcc37e845d08c21cac3e490e10072437c24184a50b32029c8738137196640cc2a6871f20a9029e3a790548147028c00493870012029c02c846f07a2185420240a388de10bca628324807310bc8718039014a3ab201cc0fb0146437c24180091f7e01041e884e900f21bcc37e87a30f92103400980bb1ffa140c873905500123efc0ca85a3007102ee5f3919509061b8c204903321ce4a3423b40a7a70e4e72052c0010111028e86f841d01be26e204fc11309e60f3420440838e421c64961405580123efc0e381c31ffa4154819818f0761003e515927b0529003621983ac801300342d88008801b000400492191d5a166486f805521c626e42418101001e437426e800d08ba0db424f85eb0f8a1bdc3928cc11ec6420c23985e72592186a006c00f21ba040400680090b3200049ab8bb31ec60f4439290e10dfa11841b44055a1be438c00092191d5a120c04f800f801a00242cc8109145649ec415400d801216640c6800d1ec601540ce9055206606ac04190dd21c604140e9873d0dee28ac0078eac8107002405180831d59028e0068f6320aa067481981ab001216640c690e3020a074c39e86f7000237ac64b8cc12442420a050c45d08de0f1c24f400d801206342cc800d21ba0284756905521c626e401cc0f50e4a00e437c90e70e7e039a050c009001a4374041c1630b61003600680f720a900360c680090b3200040418bbb21c6437c20a84830019020e0c68ead11c6438a027c72501ea4c62004d0e301764394053804f21ba020c21990e320aa028c873804f21ba017405d90e50106105475680a10012030c7b14009820a000404986290466117423790e10122))))) (q (q (q (ReplayFast.packedGroup 6 0x452036c06d09cd046e100830502ce147c3bf41198232266c31f92c91479046608c8999022a28f47468019007a03bc67f89688233184c51e40d380ba2c040a480d314d504566458123022a145409586c906a6046ca62893502321d9c497892d022e00f42da85050fde1fdc3fc87d30f020bfc2659333124e471c663412b8236531449a81190ece24bc08b803d0d3a1acc35a86b7126e24c449385b50956174a08ccc8b0c32531449a860d126e046c496892b0f421fbc3fd811912624b2431f89390d5224f208cd4c5023618c208acc8b022a24c449e86d70fba24ca08acc8b298a24d408d892d022a24bc30285b5024504562748c8b0236045ca628935023224dc08a82510c32001410c82571255048e306893682372e7c289893a823318346454117822e006466341178c32322a08ac53b0a7a18f202ac0551681041634381048223004419e410983be2e3a082c6810ee5013e02f858a808b011402740fb8796083a07bcd09192206a207ac75f16be11f2079c2010bb6506418040f19fa61b1c7f240e787c2080445b88e881bf0dc435b82e70d360cb4462831281ab080435240418a7a010429c8d0680831b6c0204055806a30aa020c539164100f602a803d12ae25944aa8f57298a2574073895f01be2564020804d98c641d43d0403d92ca01344aa80f1007901364b281990c32254c34c94c51b9a258c306895f009a249201ec95312ca117401e895b298a25740738dcd12be258c35385b50f4218c43f7895901aa1fec20586eb0bf2253c1138924809b4c2c02640f18c320662073cdcd0c1a258a06fc04912ba37344b1861912a61e843f787fb0d2a14d449286d912a2471c4a78b772616258206ac4d512c9032e0768276818f187c9d594b0818731841de40bb803234b205cc97f0db226f205bc43b13d502be294866e815326ac64c891e814f0e7c1de4099961619545844035813219249fd8035298a086201ad4c5006901f65658a5d14a2080c53c40778fa22b1459f81fd177100d601a807700fa19249fd83d9089619a42b0400583f20012052c845043e073c165407d8c9211e401a809900ee02943d3810b0cde029c300860d0c1e17ac07986ef27f61b340548845028201f47078e031ace37d4136824523b101f60578e0b1c1a37ec6f48d5b0912090420f807d1be502be0578de71be2355c136841f14a902be11e81dd053a08ac919877105a6012c6e18d591bfe38040e586ec8153377c6aa8dd31bb620846e740778c9211342968077045218e42088187120a0712053c64908f22c443d340a5830a158201ad4330c924fec01a844d013202943668685144a09946d38b65112e111c289844b014e054c3428a25003e19240548ad10ade1d242d840a990a6100a053c68516ca025c3f18b1b108102962af86cd0d360f6201ac6490d9a192423c86830cfa1a6434d85690312054404c86ef070a1a5404b86490f4e11d406d80f3021602a4052871704ce00d41f6861a814b1a6c1de869904d200cc2018415085e214c1d38dd71b1e37046aa8dd31bbe378401d81af075e020204cc649014e02642b386cd002e029414b8291015e208c33740a58132192436694c50e52029c052828308f1029600b868507ba19241498389015e0f7a04cc0a70c92157c22380990d9a1a1400b8b6507160e3c51880af01490266053844b088e157c04c8649005e007417b8a8716ca0e3c5188a27015e0a5ca6287291df1029ea1680a70c9246042b140a783b21ca41ec40a58c920a4c14b8ad104c22a3a051cc6702f5028614983850345024e36b897881131dd45e540838022207446c896280ff2e54183405b8ebe0c1a02ac9650daa144c4b1404d92ba25842dc89650caa1054353804d0c9201542ce87fd0bea1b544b1866f1cb6140421686c71e06107c8b64055882a17aca35808712c225744b286550c9216743fe85cd0daa088c4b1866b0d2a25749d0821903f2092436383a0809b00444a7837d009a00f44ad404d8022013440e8962809b00441a9860d285225644ec804d0c262572026c93f129e257c49285cf08160102024c6d712b5010630c8952807b1b5c4b240398c263eda007c4ad034900360068353110a464c5aa8e8f1a1207a402d811f006a003c1578a2104fe036468182bd031619ac571400f801a00e488f800f21b20aa418d82f9113a419c5e681af00820e5a01cc35316aa0be4006800f113a00f401c824f048631e482e831f26962f34020c78d0f0e0daa01ec353001e003444e8b5505d243b495582eb202100e61a98b55001a3a3c0078a8514e60c7c0df92ef0daa4fe4541400d86a618840069193002a2d5402d800f2316091c6634015855e096a007c353002a003c0064015802a31ec0f88388802b0d4c184889f046d003e8eb9192801b0d541c84009842a1eda003ca6503fe2b52002c94712ba07f449a400180024152001c49915e9000600080070362438c01c81050b463d8c00790dd000a11749ab818d03a6000c39e4005802a000e00680391ec6437c001875f1371000e00190e107921bdc91190e3020a00247df8889000a2af47564015800e438c2d18105000643843e2918c801f003401c8f63000e438c2d1800321c2003c024400da1be105401c8f63000e438c2d181050362000c87080010792005486e842f21ca13ac44487a924461cfc3e2800d1425) (ReplayFast.packedGroup 6 0x396c900807301e23e2c865912b20fe065490740398c26015c289803900dd015e3068695261601b402b807b09be139c0a1940b14da471c2e394770b620f5a03dc07b0bc64ca203dc619238e02042898cf500f50206658806d00ae471c00584e90146045461d81e480db01b42f2932880db01341ba852680af01341ba805701020144658806c8103015c02683750a2601bc02f85e706f21864200406f8c32063a02bc04d06ea038437285b1022a002c27491c70752015c3f284e718ce01bc0408613014d02067fc90cf217e414c75380fd035a00fc21380812199029e01e820108cd01be30c945480af01341ba806f076e015c1fa80a70292048408f838a814f32c48e3804d0a2601bc061811500ae0fd4598800b06ea0384372860d0c2e16c401e80a7097605cc27487e507b604dc3f08139024e1df43fa91b3139e20444e841398b62002c8e38a3512e104de01e877b0fe6049c4b9881112e9049e01e8a0711d20b6c4a340a79232245448d8aef1211015e30691c7009a144c03780c319620dd407086e50b62045400584e9238e029c3f2811900ae14744ed840b044e43e2061cf292486182c3088cf480df030c306806e8187030c658811503ca002a061c00b09d2471c06140e1801613a42d880e1096e1632070c04d06ea035428984df01c226dc40f40e1801613a42d8858c81ab157459c8c4309c103367c68d2505c23edc1138252814f045400584e90fca213204bd201060d01ee306823680af136408c40398c320ff2005c1150c1a18640c8804d06ea471c09b800b026201bc01c83cb00ae01ec2f3805f0c5e086202bc039026201341ba8057012e179c1bc8eec812f01341ba8039079601bc09891c700f74e2c17084c51a4a089c066403980f60b6c0988c03007201bc026809706ea471c17084c51a4a055435a804d24020dd41a98695044e0ef41c991e5007a0c9c26081270f0a1a4c06a8fb70bbe033201cc04d06ea1ad407082e1238e00f469186af05ca089c1a983bd07260ca43c280d5007101ee026813106ea471c9c3807a812f1ad40268375238e1c6c053804d012e04c472d806f238e224c25d871b06ea184c422813b1dde4c440cd8138827704c49c581398742131204bc71b0d6a01341ba91c7012e029e070807b80c600f403d877d140e348a04bc04d038e1a548e386b5014e224c04b802f003a00c40938a2514fa2a04316866e814f01348e380a711260e3c4a4838c814f1ad4026837506a60384031803d014e0b8c09c8a04814f1ad434a80a7071e536434984bd22ed04e63be807b8fea01ea070c4b50a1d01ee17093ff007101be02691c70351002e02691c7035204dc35a8191009a0dd48e38695001604ec070806f00f6218c2878127037d01ee35a86950d2212d40d291c7009a0dd435a813b036101be03d91c7009a1ad41ba813b01c201bc08582db0b76063a03dc795238e01341ba86b502760384037807b0a1a142c34881ca80f701341ba86b5238e04ec25f81cd0bce01ec5a288630aba04e203dc6b50bc2179c02691c7097e0dd434a8d4900f6084c53e41cd809a0dd40ab91c704324e1c149926d0f6e0e1409c41578bca055a09cc119027208420e5c6950d6a471c0268375037e13040e3d1e5077906fe43192df1df106c61ea8118834b179c46240e196be1d7c043808501b2007443184bd22ee046407082108273161c2358138801704dc0c881a5001506ae2148118834b01345af86b506ea471c09d8e5f1f923f0c0ccc4210231002e00580cd023104ee0b1814c8017396c3af945507963ef4005819904e63eb209bd1c7009a0d4c4b689c50d5e0dd401e8227027604dc0d883ad03560334a2a81a483630e4c8b988df071106ae026835306ea00f40c891c712da04eca0b877d10021fd44e286af044e04dc1ed8811138606ac32089cb16ee271a0d5c04d16be0eb41ba81ab0362397c2108fc283630e4c580805d0292047c52341ab8d2a3f240a686c507ee034a09dc9c5238e01344b682270322244c1ba803d075a04c409989af0276471c02683ad089206a68b988df0ae504ee5af875f010e138c06c8891027506967e38fc908463f020cecb5f28aa139a0c7c129023103ce0d4867b01e5001e0c78007172d063e100818e83333f1c0058fc3104e3f020c8c6952616293c2c4404d8c32006401e804d0d921a249fc8619032216c426f85a08323066408a81a5113e471c2d88191068d066608a8613238e25cc0cc81a48247089c1ab8000809b184c026861913324fe48e381a5295e270c17c8219081625cc49a800506ae42aa026d4af238e06942da81230c32067417c85d1043201f41ed85d7009a1fe43c083a107f60c12091c12305ca06942da83db009a527a0d4c3e5173a134a026c04d034b227c2d8828a833b4ce41e04199913e471c0cc404d8d921a2c0988311007a013444f91c7022a066611383570002195c79483b88323089c1ab820100023b94857404d809a471c2d88338809b1b240988689113e4fe48e38bf7181618643098bdb181213845f7804d0a262f920c7c1fd1645061e0fb86d5134e2ffa037c06f059a092c1228fac82f72164510417782ee090c552417788fe00020bac8f11da9058e25a857682c314944bf40f19df6515407841578c9608620a9cf7922bd052e008849317e904de17287828257503c08a412386ae)) (q (ReplayFast.packedGroup 6 0x173c1d98251128100563108014812702341af861300350236a62808d09f60d9c00889670022023427d827712e5023630c80a1011a00640884091a32605ec442408f86ca0242046c0a901261664046808f00790236054809b0022023436a8b508153105404d801900224cfa050cb57012200f2049c093013700444bc40938dae024a046c3650119024e00889708123023404783570022024a047c34906ae00444b8803906ae00441a994290a7614fc4b6896b12d2184c3ae8972811b0d5c27d408b8dae275a044c4ff16f901ee5b3833f04e2426a010c02109220d62010c011029629da00dcd07011a022c05080ab00f6026c05b808f129602a40108775029a006c04480db01ba02fc0858457003e3f347da826904da3f2a010d4c501160234055807b0136008404780a9016e26ac05089eb13c605042db932f1eb233c4048408f84a2023a010c459006600c401084b90b49023e06089bb00f6022c05589ab123e02344f5803d011e210a04dc08b007a53144f1808f298a278c045803d00f6247c05589ab26aa262c04689eb10ce210c4dd84b70fd61c442c085830ad2283406a804102320f041de83e106a60e6c2548bf280f7531405589ab13c602c403d83e11b72267203dc09b030a026c05884b701560284046808b0346207ca0e81190ebe01ec1288140813702344f589e3015626ac05b80bb0346026c97340bb811a02c44f189eb02e602ec62487e08177023405580b713aa26ac4f591790aaa12bc2b68b07139102c6058813113c602ac4d5808d13d626ec1f280bb0136068c0b980c313aa2e1c8e18b34818702ec04d8185034502ee05880ab011642cc60389e3135626ec1f2813126aa06340508599011a00f405d80e3171631d40a78f431ca23d5401b820106c502ee4d5808d13aa02dc2348b868163278c05881a102e6069c04d80ab135602344f5948b13aa02dc05d8251137502ee1f29399166902c604689e319c602c2055c0a126aa262c04680ab0176531416b89e281770b6c0af40ab8142022c01e80ab11ea278c061917b17aa053405d40c3811a27ac47a89e30156022c01e894b02820c0c3be87f502550306a6289e28177023c6c740ab811650cc3ba40a1811602840558131017619449d993290ee902ee05580a1011602ec1288774817702ec3f791c1135602ac09880a1011a27ac0d381a129160a340b989d526522cd44dd40bba98a278c0fd808d27fa27aa055c08d13d653144f181fb011600f49be830281435314045821881230f6c1f0883b133902369aa898b01da022c041809126aa262c04694c50c7e06d41bd82191baa1b32048d4c513c6022c01e808f840224ea046d355131603b431f808b007a25dc04689e7159a04541bd8122811b25dc4d594c513c6022c01e860f022a039c08c408b8f9653144f1808b13de1b64046898a8117022c4dd89ab298a278c1f289ef022e192c05d86d913160b6c337860f0ca6279c06180c712ed023600c8117129626ac0ff86ab13d6341c04589bb1cf61fdc3e9887313922ff4887408b93de341c36c86031315011e02386dd0122022c02386d51152222ca62808f0402023406588fc8123022c0488597011d024604580470daa011c13b8bed03f6023435588fc811f011c36a88f8811b4ff420393628117011c36a88b4808f023c046804710f2024444794c50c1a22bc430808b17824ffa048ca4f011f011c45886d911fd023636c886a808f011c04680390a7e006406092c8811b0344047808d11f64d8c40580ab2652236a047c0d1110e023447d9363101a1dac045864b1131022e045808f1351023631f808d11321b34045808f0d361b2c34c8697114e236c47b80ab0ed23da2046c0a110e2022c04786710c8a236c0da8263011a1b3434d82b91af2229c0c481510266364a046c8cd10e20234048808b11ce4d743f3873726e2229c2a981e30b6616fc0fd88f707ca4cba055c0a110e20234045873526e24fec45340a1819a0324023864b05b6028405585af073219ba066c047019a23ec44c888701c2229c34d860311b603c43f794c511ee07fc73d87cb119903c64019363283e23da070c0d10116023c7a240cd910e2264a6288f7019207fc046808f0d564c2c10c8dd1070a36ea064c0470122022c04783bd05860324453869b0c06221c46d926d1132033447d94c5257623dc46681ff07ca239413c40cd910e0334068d4c511ed0336045808f03fe4d8c9c18278819349b402383bb06a60ef4161808d0122022c0478899110e07f413a80d10ec219ec17191c117be239c4678558808f216c36b886a805300a4018804703e5030e07693b507361442053c2e90419027635f87e304ee027413586bf02fa22b204ec6db0daa063404e801104d6174435f8ac10fc6029c69c940f0fea20b406480c3030e2f0c68540c98db61b5456080a71a7216dc35f826b0ba2256c10c822f134204cca1988d281872fb41b78c7302f1029e35f80cb0fc5028e470811881031af434c85851d0d01ee3218c6f084a0512026c04d029101be064821c80db10dc08c405787e20462026c1650d7a313c217816500621af4a62858f189d01166cb86cc8073183430c91c7001613a4026803902da480403980570b6204541ba835307522d7c04294550796168408c801f046e3274036871b0c26001406690c5217a3d740c6804480db) (q (ReplayFast.packedGroup 6 0x1b6c04f808c801f1a6434d86d5173632e413d808119ba19cc51c80170d961a0c414882d0f9a1f7c4048d1526f6003c4eb407f8d2a01fa05ec6950d36008457380170d2e1a647218d6b1c2638e46fc829d083e120c1228821185e2ab45578a9d0be6155a041c0170d9619bc34d8697000e086413592a915ce1a5434c80bd1c8635ac7098e391bf20a7420f8483048a208461780c70bde020c3028aa6818f1a5c34c869b02121a8c36088290fe21b545548505158902f603381bb09e6025e00b8e351c16358c6f88079090a0a741228028800f005c365866f0d2e1a5434d8007022a01d430093f7052203546f184f31bb5020e34b869502e1001e00b86cb0cde1a54003860100ea01fa003c695000e01fe5588aae800f005c34a86970c36019c57386cb00ea4fdc148807f085e001c6aa8ddf1bc6374c6e88ddb1bb22b640dd84850f5a488c1e740078d2e1a6c003407f802e1a7a03cc01715b2041c6ad407580f201d46aa82451b9d01d6125807480f3005c6ad8dd3048237a2038c6970d2a1a6c06a4045852e035201dc0171c1638946e48ce71b0100d62a38d68802f00ec00b8e5b0d2e1a6c10c80d1008a00ec08c80350d2a1a6471a84210a8e3902022c03b023200d434a8699083e10a42a38e3680771a6434d8045012e011403c818d008e105401a82c30cfe1a1434a869b017a0dfc1bd83a9076e01c46e08d551bae06bc04181d1044600ec1a8807f1b1d01c6022803500f21a5434d80bd06fe063402384150d2e1a5434c869b003600f408a800500e208040fe8497016a26d41ce40bd808e1a5c34a869b003600f408a8dd5040232ea03cc6990d360bec5c24045808a1a6434d814d0d2a02f401a86950d323534086947d17fa368a022c6990d36053402384150d2a1b2c00d80c70b32214c06b8d8d008a366c07e803f00f20dfc37c83a9076e1cfc0eb81af1b31035e34c869b0e39031e34c869500361a6c0a680350a8a04bc3da407f8d321a6c5ac82d8806b00d4023c69b0d2e1a54084801a806b011c01a86810cd6413a023c04704460b0c34a807f0107006c08a8755010101fe04186970d360b6c00240478d2a1a6c1bd86970d36005c10c869501ad00d6023810d006a005c27486970cfe1a5434c869b0d064ce4335861b043210d4287880f01c228bc3a68a1915a2031c03f89e702821dd43df40e18d2e1a6c10c86950212057406fc1411b1d011e0238083802e1a5c34d8219000a081a023c6950036005c01a86950d36020c34b8219018e117406f8d551b9e377c6ea80650cd6186c08083b71bca10546e08dd70556011a06fc0170d2e1a6c05d4047835e011a06bcdd501ab02ec0a040c99c3a107c70c403581920ac411c823527ee00bc01a80cc81a300146aa40358a660ac400b86810d96034433586370d2e1a1434d93b5027a3afc01a819681a31a5400d40cd8d2e1a5430d40c9856219fc341823901920cd428740c9802228ba03dcb6700f620f47b940c782120782061c00d0229030636c8982817f262436f89da804b0aec7ff8024806b00d429140bb8daa01da05bc5b11631020626882ef16d645749da839b01da1b5405d81870d7a2c54a6280b710e60d441b087ab024a1a6425a8715286623b404040bb80221b54360869d16320bbc8ae93b5073603b405b835101762d6205bc0b727ed02ee699836f298a0e6c008816524da01dc10c81e125e2378493485ae816f22043008a10808f011c9824013808e004a058c047020502ae02383728047011c01140a9808e30da050c04709e1026e02382888127011c775405f808e1c2a02ec0470fd9013602392268053011c91540278e2a0132004c11900520024186869b25e2268401483710035002634d86cd015200a402f809b00ba1664004869b06321794333866d14f60f541f982a302a6024c19a9203132607040898027075e323a049c05f0012017404d80a90bca1a6c01483710cce29ec151866d07e6054c32581f30126028418c86070fd21a34272854709d216bc1ea859924d2009c4c981ad102e170463240a980520dc407240a18d121af4272854680bf00a41b8805e813700a41b880190135024e01483710032024c04dc3cb28aa2862049c0090251017e00c8a1880bb00a41b881928053002400883f107964c82004c0090c12017a004c05f0d7600a4173869b0012024c9c2805d023a0cb426d8d090ced024e02f800906e20b9c35d869b07a64fec00c864914d62862004c6bb05ce1a6c1e9800880bf5314049400980be0022049c61b06e2037c8e7812c805300a41b880930142026c05482e726e61aec34d8609065902a605486090a2d02a602e869b027e136c17640a1862a026e014837101361aec0c0409b80520dc40c0805f05ce1a6c2f392e50bce026c02f869b254e086c2e491b10c0d026e01485e704122f5407b402985ce026c5208d09061e08c435d82e70d36035c0d282e7074a00a204dc2e701360d2c35b8181061d026e684809b0127024c30d409b820a0b9c34d86b7069a0f4c57b91d1062e007c18993b709ba2eba049c751003502361f2820101e60036050800d00321864046835f00350036046835f00360284046835b0126261c1a9860d131a186408c809b001a1b2429a876e813726247ba85cf11362502006c08d06b618344c486190142004408c8093130e1ad43618f75001a) (ReplayFast.packedGroup 6 0x20625b801680470bbc011403198f608dc32b82f4805b00bc00e803100590176a62805d197501de9c8801680bb013436a808309a201740658b4280bb020c2688277010220a43f880770f622fb40fd93af00ba183c6a2407789a209dc0418011010220a422187630fe2174403b81e112c24ebc2ed8bbd07b62b445958b748107134413b808110521fc42e893fd03f62fb405d407f8ac6005a03cc8ef002d01b6094806c80eb012c535400380060692038c00301a5019e001809480cb000c0ac406180061bc202fc00300c10176001930a80b7000c61a405980061462026c0032741012e00183d28093000c0f6402380061a4a010c0030d99005e010804b002e00644eb8049009a012c00b80590232022c5fc94c51a32039c55940178006016400b80390a2a012c00c804d023214d429d896f007a26c408a89bf05ca1ac459d84ab0faa1e045038945076a274c613802280b326942898016809b005c07780208097186400b404780062732022c009028d00fe00192f080770f8c08c403584020452013c02714050096001917a8047184c4e74017802e006a010c0c113ad005e36a89d68007000c34b86cb0d36005c0288219269207a43a240178042000c21a8ae70046000c00b86970d2a1b2c34d8de10282480414b40218046000c00b86970d2a1a64365869b07961d7c02d82970eea008406f40238046000c36583cb01ea2682011c0b7086a000a007c9b31f8a256a003c4230231000e007802510e6005c365866f000e008c0e48035001e183c34184990006164c958845118d220cc15c4025806a001c00b86cb0d0619bc0128569004607242944023804a005c34d8695077a1d94011887f1e5a0dfc0328e1d1c0a38540008dc5090209140094025802e1b2c337800f006a183c01282b8806b00ec00380350abe070c00b86cb015d00ee0038035001e21cc42b40358076008c01a403b8076001c0e1869b24c6001c00b86cb0cde043c411403b8d0a003c340860f000e1b2c31d803b00060e2201dc0170d9619ba011c00f082a005c34b86990d9619bc30792a914922b349fb8291003e00cc00880711aaa377c6e98ddb214637446ea806509060a6c19a83311b52375c0dc87ad00be1bdc22e84051d91003e0078119004610842148e348047003c08c8d67083a358a007c00f1ac604640118d61082e359a011c00f1ad2001c34b8699047e008c9348d4e8047033434b8699001e1a6c0118abb002e1a5c34a86cb0d3601146aa40238bd61a5c34c80171ab61b2c34d8059019e19bc6b384031aca180403c848106f2355c6aa80a1035a354a007c11900462ea408c86970d320ff400740238232008c5d4800f0231008e0118e370d321a542a580170d9619bc70586990d2e11ec08c80071b9200fc71983d1019e2eac3db810f1b02367412c8a1f032a092c01d403f800e37242cc8e35002e1b2c3378e0b01fe1a5c34c823f08f611740328439090246342ee87c50f861f041e192130f6602c421f84411c4a153430e8a1f039202bc056818b09d2140c6df86e31b61008e34b86990d9611ec08c8017083e1d2c01185dd1c7a00cc1e18489008e00fc6ef40478d2e1a6c1bc403f9b96005c7078ad908ba0194003824b02b6004c37986fb1c4e1e5c9058a1f05821104025881b0c3a09a470140239b96005c70780070d2e1a641e880cf17561edc6c2810f1b42377c50f8195057e389a010c6990d360532003c023000e011c6ae4007804600840038d4f1ac601ac6b38d6b090a01e427486950d3600fc6b083cf24460dec1998335009a357a01fcae7004635a434a8699085e35ca011c02115ce005c365866f0d2e19fc34a86990d06019456c8135008e017401f8415083e109400783fd047e117428580c91c72382c2a591e5090a16647128023094500fe08c804709d2005c33f86830a1610bc0338e191c2e38141e2803f054e092c1228dd525520002033c0170d2a1a6c1bd8333066a019c7158e091c5e388c6f78483053e06f412280aa80cf005c01f80671c72382c7128df1090a06f414f82450151019e01f8065002e120c1e783c524460a9c033804d1c2609146fc4067802e37b41228e06809b005c0de8093009a0a7c6f4405d808e005c56c84e90d2a1a6c7208e431c3a38d4247805d023210bc1bd8e2d06660cd49798e271bea488c049405d8d2a1a6420a8d728043005c0108ad900ca001c57386970d2a1a6c341804700ba384470f85ab1c8239146da862506f60cd42428b591c5237dc2b281bd053e08b40b78245013a00a202ec6950d3216bc2a240238f820a7c011403580ea0452010c017004210540038ae70d2a1a646ad8d671ad6353c6b48079090a358c03580470a8a2d646ae85991aa2189425281b71abe1f0414f805c80432b9c34a8699006a046434a86990a8e02ca007ce2b1c5a107c6b0400782aa04d40338ae7002e1b2c33786530d2e1a5434d800703f6369410c8ef9255209ac0418021017a06ec04b807f001e023432f861b082a027c34a86971a1a1a6c5cc869919b607ec00b8e81146e04cc1678d4d1b2a36441f38806813f005c365866f0cbe1a5434185af045a05fc2b181c5004a1112046c6950d2e343400b86850d961a0c6898c6d0c4610e412a82b91d7e158c149818b016a03a2007c6950d36008434b86270ca6003c36a8699091e06ec34d8cdd1736)))) (q (q (ReplayFast.packedGroup 6 0x30c004800701e2003c449834501120334a628019004e010c068805b0002006c00a80130cf2118c2d7821101c900560078027033e005c33c80968027025c04f400d8db2008a004c0cd0026002400680150dae022a00ac01300121b7c006c015014204544b880c3001a276a00ac11512e2006401e89e90062048a006c227072a00dc0004009822a0064004800d298a001c007920123c6030c8cd801f046e032ca3e80db01b203740718647004201f485580b521510036a62920100a21d1c20940098026001c00c800d0016010406180cd00121d7ca2a8e5b010e478c1e5808500ee03e406d80d901ba00740078cad0962531411c84630366038c00089f5002a01a4059904910920aa411e800504d600a2004c007001a030c020800909ba015a004d4c50032002402682188013002408a80c904910026003800d0026045400c803d298a0334061800b0a2a195c79482391dca002414c80bd01de00ae1008094801b5314061800c80430004113800707f20054191831d01ce0a14804400d819603340098019005600341708d250042089c0008033006f195c7948ee5001100360158019029a3e840748039001a00f2015c019029a3cf40728fa08027030c00380250032004c0158287007a1b6407640338ebe00648b981e70e4e01ec14780628057006400380250026053406b803b0032001c0128013029a035c0534021850e34941ca80ed0079005689780b52261004e00380d7185a004c0108007004a035c2f1803f07f9004e00380d70029001e06180cb0b62004c007802b0162001c89a402b9962028a009c013018a00da009c019298a032c01b80c700ba446402a8337001e44fc241803300d602d489c918500a600ac071821d20da44cc04d801280bb032c00780331cde44e405a913e80ab00dc063805d00aa045202ed14d0196531400c875f001e19bc325864902ae2d6c857821f00ba18fc0484055849e3b9404e4033806602e489f4033816202b476b402b983a00cc133801f005600bc2e580c9298a4b8c0368679021d00ce057800b0006037401980d90b62013402a8595015601fa057d4c51c9a01b2055d4c50432011400280ce803702ac0d580ad0035020604080af1dea02c478040af835602b48b3408d9d2602bc83f40398072058200dc08d0035024e01c8092815702ac00d4095812a006a078c169003503be01c8bfa81db00e461140e980723042073cc390035039601c892881c700e431040e1949a006a06fd4290035035e29f801a81ab14dc00d40d38d8a006a068c6c30035031e35b801a818b1acc00d40c1807225f205fc039130d029601c890a814300e44c2408b80722632041c0391311016601c8376809f1b1c00d40378d92006a012c53b0035003e061801b0c32003a011c0390edd003e0079147227a06640528ed516be44da007c083001e0134027400f8036003ca14859900b23f4c02b875f246e15f40608036801f008c01c80591fa60064041800f011600f2011c02323c6006c011808301420454027802507fa130c599860b02ea1e44000404f8036006402790ad0c260012050c0230036020c02c8019014242b405f802507fa2ccc30585e3022a16f454440bf8036184c00c80048143130c2f393b31c9a0312011c059040a008a041c01b0072033489e853b0106028405f40838072002c04189c080b3006402c945500ad0166236834100361b0c2ef8058806f030c3af8085010e3df4835801d006e03640ca8f4d02d606b480540718072006c30b801906ba0fdc03840b983563b4203bcb5f28aa01da054c0390171029e0538fd280772d7c7e78fd3016a3f42006c00d0076046a053ce63015a3f4204cc005018d024604c8b0e8073006c964801b00721b1c6094045808a1f3c4f040458af6034200cc01b0c32000a004c00d1d9a429c12591128007325400d800905d21b1c1878b550d86000c00ac0c300ad0026022801b05d20c3ca6280090a2601344644009a98a005400c8009014e030c0008c95022a093c04882451d9e001c0bb40919d8202a488a401585d20c3c00c8009002a0242001c4dd000503462b889c0819f431c86780b121990336306801a8197186400d4081a2c645ac0cc8efc80ff020403f40bd81d64722057c19920f502ae4028e9301623a4204bc0bd05ba02b48a0903f0a9e44ea013c0271d9e02b489a4027816a02ac768400b803614c400586b502c6300a005d4c50015008e89b8ed5015e44f2005c00b001214bc9db801a8017176400d85310016313425a80270b661af401140278036280c1ed85310016032c09882510022009c04788c3012e294a013c01b0a62002c46a801b0a621af4a1480270c3213e2013c01b0196011c01340cb9806006a05ec0bd228903263368020818f42ac74d80ad215903067be911704e642b205ed1490a9e410205dc08109c102de36c89e8816b105c08c40b389360462058c41d023102be20d8118815b107c08c40ab884a0462054c4270231029620c81188143102c08c40178aca005a04fc56b002d002e274800a811f023c0b3409d801a206204dc00d0f25025e36c8a5a812b21dc8558fb11fea4134858848f022613cc04d4093823208640618b5f05e602940c1408da0d21b1c83e408b8dbe308a041c6df130101be10c80c3023232c400282f280930124037405d893a046200dc05d0035) (ReplayFast.packedGroup 4 0x136c000803d01ca03a407085b3011d002e00380bb001600742d8801a803b001c0ce4015802a023200dc2ad008a020200bc0250b610056061801a800301c4000401381a60002008c0c30609003e06182fc801301640004007809e0002002c001009e01b2000c04d0032531400482190002037c00380d7019a007c0088098800303340008009000e004c06a8011000a0f2c02b400580020024a628007002603540088019002a001485590a9016a003a00ac009000e035400880fb00ad00060098009005a5314000800701aa002c008801923c611b41fe8abb1cc63a6c00a800527663eda000c007002603540058009002200640398115001e02b4a62805707fa2aec72686492156090400285bd0001004e0658012802b00d401e40138012007c0038543018e00440098017005e0bc4575805709ae017a009c0070a86002400f80130ba2031c008801901d602f402b834109ae012400e8b5900c2005431f86630f1e024a00ec019000e1744004801100ae0d0414c851500de0b5401e802b0229005e00480c7046a005c177834c802f002411a801700ce001c2a1801f00261744063801d05be019200ecb5900120044665807900ae29a404b40178012031c00e8016803f00240638087010a036c00f801d046a005e1778aea8027531423340098196)) (q (ReplayFast.packedGroup 2 0x3c33d87f70fa603041f284cf19c60032003c03d000a04cc36c80a4800b00f408a9111007a045410087f90f020042000c0a9019600740009329000e001400c800905de004c2f1864900e9001e994801900120bbc003801309ce069c02585e308e62ada000c00b02620064004801d000e005c002801507b6) (q (ReplayFast.packedGroup 1 0x600088310db2531405f80018002001c01e8005022a04c481d8009009a2532004c08b0b6a30940f74007807a045400380470db2080488887f90f02) (ReplayFast.packedGroup 0 0x196000c0668005000202da002c0cd0106)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32701 : (runProg 6 (evenMask 217) (s32701,get4 s32701 0) p32701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h93 h94 h99 h104 h110 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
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
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32701 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3789,Z7223,(R u1 Z3 1)⟩,⟨Z879,Z4932,Z879,Z879⟩,⟨Z1761,Z5488,Z1761,Z1761⟩,⟨(R u116 Z2646 116),Z6470,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4154 u84 84),Z7490,(R (R Z188 u76 76) u84 84)⟩,⟨Z1105,(R Z5121 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1981 7),Z5675,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),(R Z6759 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4732 u127 127),(R Z7636 u99 99),(R u7 Z341 7)⟩,⟨(R Z1312 u58 58),Z5254,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2221,Z5794,Z2221,Z2221⟩,⟨Z3373,Z6878,Z3373,Z3373⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4829 u12 12) u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1484 93),(R Z5372 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2429,(R Z6074 u99 99),Z2429,Z2429⟩,⟨Z3570,(R Z7002 u99 99),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3839,(R Z7294 u80 80),(R u65 Z23 65)⟩,⟨(R Z916 u84 84),Z4995,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1827,Z5599,Z1827,Z1827⟩,⟨(R (R Z2740 u54 54) u61 61),Z6558,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z269,Z4291,Z7516,Z269⟩,⟨(R u7 Z1139 7),(R Z5150 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u56 56),(R Z5704 u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3020 57),Z6800,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4750 u12 12) u76 76) u127 127),(R Z7705 u99 99),(R u65 Z421 65)⟩,⟨Z1355,Z5278,Z1355,Z1355⟩,⟨Z2250,(R Z5827 u127 127),Z2250,Z2250⟩,⟨Z3424,Z6898,Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z4849 u12 12) u76 76),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1585,Z5392,Z1585,Z1585⟩,⟨(R u64 Z2462 64),(R Z6150 u104 104),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3641,(R Z7072 u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3947,(R Z7357 u104 104),(R u1 Z40 1)⟩,⟨Z973,Z5040,Z973,Z973⟩,⟨Z1894,(R Z5624 u127 127),Z1894,Z1894⟩,⟨(R u126 Z2803 126),(R Z6674 u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4511 u127 127),Z7545,(R u7 Z302 7)⟩,⟨(R u71 Z1175 71),(R (R Z5177 u84 84) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),Z5733,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3095 u52 52) u58 58),Z6829,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z483,(R (R Z4771 u12 12) u76 76),(R Z7751 u99 99),Z483⟩,⟨Z1385,(R Z5306 u127 127),Z1385,Z1385⟩,⟨Z2289,(R Z5859 u127 127),Z2289,Z2289⟩,⟨Z3473,(R Z6936 u80 80),Z3473,Z3473⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4869 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5414 u127 127),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2541 121),(R Z6294 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3689,Z7099,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4031 u12 12) u76 76),(R Z7428 u80 80),Z87⟩,⟨(R u93 Z1054 93),(R Z5077 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1928,Z5648,Z1928,Z1928⟩,⟨(R u120 Z2854 120),Z6737,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4614,Z7591,(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),(R Z5207 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2185 u110 110),Z5766,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3317,(R Z6851 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z519,(R (R Z4795 u12 12) u76 76),(R (R Z7823 u99 99) u104 104),Z519⟩,⟨Z1405,Z5350,Z1405,Z1405⟩,⟨Z2339,Z5998,Z2339,Z2339⟩,⟨Z3527,Z6958,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1724,Z5458,Z1724,Z1724⟩,⟨(R u116 Z2590 116),Z6386,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3737,(R Z7154 u99 99),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3806,(R Z7250 u99 99),(R u1 Z7 1)⟩,⟨Z895,Z4946,Z895,Z895⟩,⟨Z1770,(R Z5498 u127 127),Z1770,Z1770⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6502,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4186 u84 84) u127 127),(R Z7494 u99 99),(R (R Z193 u76 76) u84 84)⟩,⟨Z1115,(R Z5128 u84 84),Z1115,Z1115⟩,⟨(R u7 Z1990 7),Z5680,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),Z6769,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4736 u12 12) u76 76),Z7661,(R u71 Z361 71)⟩,⟨Z1317,Z5263,Z1317,Z1317⟩,⟨Z2234,Z5800,Z2234,Z2234⟩,⟨Z3380,(R Z6886 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4833 u12 12) u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5376,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2438,Z6090,Z2438,Z2438⟩,⟨Z3585,(R (R Z7017 u99 99) u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R (R Z7300 u80 80) u99 99),(R u65 Z28 65)⟩,⟨Z938,Z5006,Z938,Z938⟩,⟨Z1836,Z5606,Z1836,Z1836⟩,⟨(R Z2745 u61 61),Z6586,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z286,(R Z4311 u127 127),Z7523,Z286⟩,⟨(R u7 Z1146 7),(R (R Z5156 u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z5712,Z2083,Z2083⟩,⟨(R u57 Z3030 57),Z6805,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z7714 u99 99),(R u65 Z428 65)⟩,⟨Z1363,Z5285,Z1363,Z1363⟩,⟨Z2259,Z5838,Z2259,Z2259⟩,⟨Z3430,(R Z6910 u99 99),Z3430,Z3430⟩⟩,⟨⟨Z705,(R (R Z4855 u12 12) u76 76),Z705,Z705⟩,⟨Z1606,Z5397,Z1606,Z1606⟩,⟨(R u64 Z2474 64),Z6178,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3647,(R Z7078 u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R Z7378 u99 99) u104 104),(R u1 Z44 1)⟩,⟨Z981,(R Z5050 u127 127),Z981,Z981⟩,⟨Z1900,Z5630,Z1900,Z1900⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6713,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4539,Z7554,(R u7 Z310 7)⟩,⟨Z1193,(R (R Z5192 u84 84) u127 127),Z1193,Z1193⟩,⟨Z2138,Z5738,Z2138,Z2138⟩,⟨(R Z3120 u128 128),(R Z6834 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4780 u12 12) u76 76),(R Z7760 u104 104),(R Z487 u76 76)⟩,⟨Z1389,Z5316,Z1389,Z1389⟩,⟨(R Z2293 u76 76),(R Z5871 u127 127),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3500,(R Z6942 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4874 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),Z5439,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R (R Z6322 u80 80) u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3696,Z7103,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4046 u12 12) u76 76) u127 127),(R (R Z7446 u80 80) u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1072,(R Z5081 u84 84),Z1072,Z1072⟩,⟨(R (R Z1949 u46 46) u54 54),Z5656,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u120 Z2908 120),Z6742,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4650,Z7596,(R u71 Z329 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5216,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2189,Z5770,Z2189,Z2189⟩,⟨Z3322,Z6859,Z3322,Z3322⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4801 u12 12) u76 76),(R Z7831 u99 99),(R Z540 u76 76)⟩,⟨(R Z1415 u12 12),Z5354,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6014,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3533,Z6965,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,Z5465,Z1734,Z1734⟩,⟨Z2611,Z6406,Z2611,Z2611⟩,⟨Z3756,Z7175,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3821,Z7261,(R u1 Z15 1)⟩,⟨Z908,Z4955,Z908,Z908⟩,⟨Z1790,Z5587,Z1790,Z1790⟩,⟨(R u116 Z2700 116),Z6518,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4211,Z7504,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5136 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1996 7),Z5688,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),(R (R Z6786 u80 80) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,(R (R Z4741 u12 12) u76 76),Z7675,Z387⟩,⟨(R Z1337 u94 94),Z5268,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2240 u99 99),(R Z5810 u127 127),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3386,Z6890,Z3386,Z3386⟩⟩,⟨⟨Z654,(R (R Z4839 u12 12) u76 76),Z654,Z654⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5381 u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2450 u127 127),Z6118,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3611,Z7055,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,Z7314,(R u65 Z32 65)⟩,⟨Z958,Z5019,Z958,Z958⟩,⟨Z1859,Z5610,Z1859,Z1859⟩,⟨Z2758,Z6626,Z2758,Z2758⟩⟩,⟨⟨Z291,Z4463,Z7528,Z291⟩,⟨(R u71 Z1161 71),(R (R Z5164 u84 84) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),Z5717,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3034 57),(R Z6811 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z440,(R (R (R Z4759 u12 12) u76 76) u84 84),(R Z7734 u99 99),Z440⟩,⟨Z1372,Z5292,Z1372,Z1372⟩,⟨Z2271,Z5843,Z2271,Z2271⟩,⟨Z3446,Z6922,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4860 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1623,(R Z5402 u127 127),Z1623,Z1623⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R Z6206 u99 99),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3661,Z7085,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3998 u12 12) u76 76),(R Z7405 u80 80),(R u65 Z64 65)⟩,⟨(R Z992 u52 52),(R Z5058 u84 84),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1914,Z5634,Z1914,Z1914⟩,⟨(R u126 Z2818 126),Z6723,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4563,Z7568,(R u7 Z316 7)⟩,⟨(R Z1206 u56 56),Z5197,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5745,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 Z3221 64),(R Z6841 u99 99),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z491,(R (R Z4786 u12 12) u76 76),(R Z7771 u104 104),Z491⟩,⟨Z1393,Z5325,Z1393,Z1393⟩,⟨(R (R Z2316 u46 46) u61 61),Z5966,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3506,Z6949,Z3506,Z3506⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4878 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1692 65),Z5444,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6354,Z2560,Z2560⟩,⟨Z3712,(R Z7130 u99 99),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4115,(R Z7457 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R (R Z5087 u84 84) u127 127),Z1082,Z1082⟩,⟨Z1960,(R Z5662 u127 127),Z1960,Z1960⟩,⟨(R u57 Z2939 57),Z6747,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4670 u127 127),(R Z7607 u104 104),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),Z5240,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2204,Z5775,Z2204,Z2204⟩,⟨Z3341,(R (R Z6864 u99 99) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z545,(R (R Z4806 u12 12) u76 76),Z545,Z545⟩,⟨Z1424,Z5361,Z1424,Z1424⟩,⟨Z2404,Z6038,Z2404,Z2404⟩,⟨Z3547,Z6978,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z851 65),(R Z4904 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,Z5473,Z1743,Z1743⟩,⟨Z2632,(R Z6422 u99 99),Z2632,Z2632⟩,⟨Z3776,Z7202,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R (R Z7273 u99 99) u104 104),(R u65 Z19 65)⟩,⟨(R Z912 u84 84),Z4980,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1820,Z5593,Z1820,Z1820⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6542 u99 99),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4247,Z7509,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R Z5146 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z5694,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6795,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4745 u12 12) u76 76),Z7693,(R u1 Z396 1)⟩,⟨Z1341,Z5273,Z1341,Z1341⟩,⟨Z2244,Z5817,Z2244,Z2244⟩,⟨Z3413,(R Z6894 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4843 u12 12) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1579 u29 29),Z5388,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2454,Z6134,Z2454,Z2454⟩,⟨Z3627,(R Z7063 u104 104),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,Z7335,(R u1 Z36 1)⟩,⟨(R Z968 u84 84),(R Z5028 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1871,Z5617,Z1871,Z1871⟩,⟨(R Z2769 u125 125),(R Z6642 u99 99),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z295,Z4490,Z7540,Z295⟩,⟨(R u71 Z1169 71),(R (R Z5171 u84 84) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),(R Z5724 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),Z6819,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4764 u12 12) u76 76) u84 84),Z7744,(R Z464 u12 12)⟩,⟨Z1378,(R Z5297 u127 127),Z1378,Z1378⟩,⟨Z2279,(R Z5849 u127 127),Z2279,Z2279⟩,⟨Z3469,Z6928,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4864 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5407 u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 Z2518 57),(R Z6234 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3674,Z7092,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4022 u12 12) u76 76),(R Z7417 u80 80),(R u65 Z68 65)⟩,⟨Z1046,(R Z5071 u84 84),Z1046,Z1046⟩,⟨Z1922,Z5639,Z1922,Z1922⟩,⟨(R Z2849 u56 56),Z6732,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),Z4582,Z7584,(R u71 Z320 71)⟩,⟨Z1222,Z5201,Z1222,Z1222⟩,⟨Z2166,(R Z5752 u127 127),Z2166,Z2166⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6845,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4790 u12 12) u76 76),(R Z7808 u104 104),(R Z514 u12 12)⟩,⟨Z1398,Z5344,Z1398,Z1398⟩,⟨(R Z2321 u61 61),Z5982,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3519,Z6953,Z3519,Z3519⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4883 u12 12) u76 76),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1704 65),Z5452,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6370,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3722,(R Z7147 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4139 u84 84),(R Z7465 u80 80),(R Z163 u12 12)⟩,⟨(R Z1099 u54 54),(R Z5096 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5668,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z2946 57),Z6753,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4691 u127 127),(R Z7615 u99 99),(R u7 Z337 7)⟩,⟨Z1288,(R Z5246 u127 127),Z1288,Z1288⟩,⟨Z2212,Z5784,Z2212,Z2212⟩,⟨Z3355,(R Z6869 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R Z4812 u12 12) u76 76) u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1442 u84 84),Z5367,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2409,Z6054,Z2409,Z2409⟩,⟨Z3564,(R Z6987 u104 104),Z3564,Z3564⟩⟩,⟨⟨Z859,(R (R Z4920 u84 84) u127 127),Z859,Z859⟩,⟨Z1756,Z5481,Z1756,Z1756⟩,⟨(R Z2637 u52 52),Z6438,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3783,Z7212,Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,(R Z7241 u99 99),(R u1 Z4 1)⟩,⟨Z882,Z4935,Z882,Z882⟩,⟨Z1762,Z5490,Z1762,Z1762⟩,⟨(R u116 Z2648 116),(R Z6474 u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4162 u84 84),Z7491,(R Z190 u84 84)⟩,⟨Z1108,(R Z5125 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1984 7),Z5676,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2952 121),Z6760,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4733 u12 12) u76 76) u84 84),Z7637,(R u7 Z342 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5257 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2222,(R Z5795 u127 127),Z2222,Z2222⟩,⟨Z3375,Z6880,Z3375,Z3375⟩⟩,⟨⟨Z632,(R (R Z4830 u12 12) u76 76),Z632,Z632⟩,⟨(R u93 Z1485 93),Z5373,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2431,Z6078,Z2431,Z2431⟩,⟨Z3572,Z7012,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3840,(R Z7295 u80 80),(R u65 Z25 65)⟩,⟨Z917,(R Z5001 u127 127),Z917,Z917⟩,⟨Z1829,Z5600,Z1829,Z1829⟩,⟨(R (R Z2741 u54 54) u61 61),Z6570,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z270,Z4298,(R Z7517 u104 104),Z270⟩,⟨(R u7 Z1141 7),(R Z5151 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2054 u56 56),(R Z5707 u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3021 57),(R Z6801 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4751 u12 12) u76 76) u84 84),(R Z7707 u104 104),(R u65 Z422 65)⟩,⟨Z1358,Z5279,Z1358,Z1358⟩,⟨Z2253,(R Z5831 u127 127),Z2253,Z2253⟩,⟨Z3425,Z6900,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z4850 u12 12) u76 76),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u93 Z1590 93),Z5393,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2463,Z6154,Z2463,Z2463⟩,⟨Z3642,(R Z7074 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3971 u127 127),Z7359,(R u1 Z41 1)⟩,⟨Z975,(R Z5041 u127 127),Z975,Z975⟩,⟨Z1897,Z5625,Z1897,Z1897⟩,⟨(R u126 Z2806 126),(R Z6678 u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4514,(R (R Z7547 u99 99) u104 104),(R u7 Z305 7)⟩,⟨Z1182,(R Z5181 u84 84),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z5734,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 Z3105 116),Z6831,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z484,(R (R Z4774 u12 12) u76 76),(R Z7753 u99 99),Z484⟩,⟨Z1386,(R Z5309 u127 127),Z1386,Z1386⟩,⟨(R Z2290 u76 76),(R Z5862 u127 127),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3475,(R Z6938 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4870 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,(R Z5417 u127 127),Z1659,Z1659⟩,⟨(R u121 Z2542 121),(R Z6302 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3690,(R Z7100 u99 99),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4035 u12 12) u76 76),(R Z7434 u80 80),Z88⟩,⟨(R u93 Z1058 93),(R Z5078 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1931,(R Z5649 u127 127),Z1931,Z1931⟩,⟨(R u120 Z2855 120),Z6738,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4618 u127 127),(R Z7592 u104 104),(R u71 Z326 71)⟩,⟨Z1235,Z5209,Z1235,Z1235⟩,⟨Z2186,(R Z5767 u127 127),Z2186,Z2186⟩,⟨Z3318,(R Z6856 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z531,(R (R Z4797 u12 12) u76 76),(R (R Z7824 u99 99) u104 104),Z531⟩,⟨Z1407,(R Z5351 u127 127),Z1407,Z1407⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6002 u99 99),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3528,Z6961,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4892 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1726,Z5462,Z1726,Z1726⟩,⟨(R u116 Z2598 116),Z6390,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3738,(R Z7158 u104 104),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3808,(R Z7252 u104 104),(R u1 Z12 1)⟩,⟨Z897,Z4947,Z897,Z897⟩,⟨Z1773,(R Z5502 u127 127),Z1773,Z1773⟩,⟨(R u116 Z2694 116),(R Z6506 u99 99),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4187 u84 84) u127 127),Z7495,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,(R Z5129 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1992 7),Z5685,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R Z6774 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4738 u12 12) u76 76),Z7666,(R u71 Z363 71)⟩,⟨Z1322,Z5264,Z1322,Z1322⟩,⟨(R Z2236 u99 99),(R Z5801 u127 127),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3382,Z6887,Z3382,Z3382⟩⟩,⟨⟨Z647,(R (R Z4836 u12 12) u76 76),Z647,Z647⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5377,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2440,Z6098,Z2440,Z2440⟩,⟨Z3606,(R Z7027 u104 104),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R (R Z7302 u80 80) u104 104),(R u65 Z29 65)⟩,⟨Z940,Z5010,Z940,Z940⟩,⟨(R Z1839 u52 52),(R Z5607 u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2748,(R Z6602 u99 99),Z2748,Z2748⟩⟩,⟨⟨Z287,Z4423,(R Z7524 u99 99),Z287⟩,⟨(R u7 Z1148 7),(R Z5157 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),Z5713,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3031 57),Z6807,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4756 u12 12) u76 76) u84 84),(R Z7723 u104 104),(R u65 Z430 65)⟩,⟨Z1366,Z5288,Z1366,Z1366⟩,⟨(R Z2264 u12 12),Z5839,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3441,Z6918,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4857 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1611,Z5398,Z1611,Z1611⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6182,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3649,(R Z7079 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7399 u80 80),(R u1 Z45 1)⟩,⟨Z982,Z5052,Z982,Z982⟩,⟨Z1902,(R Z5631 u127 127),Z1902,Z1902⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6715,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z312 7),Z4546,(R Z7557 u104 104),(R u7 Z312 7)⟩,⟨Z1194,Z5193,Z1194,Z1194⟩,⟨Z2140,Z5739,Z2140,Z2140⟩,⟨(R u126 Z3204 126),Z6835,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4782 u12 12) u76 76),(R Z7762 u104 104),(R Z488 u76 76)⟩,⟨Z1390,Z5318,Z1390,Z1390⟩,⟨(R Z2294 u76 76),Z5954,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3501,Z6946,Z3501,Z3501⟩⟩,⟨⟨Z761,(R (R (R Z4875 u12 12) u76 76) u127 127),Z761,Z761⟩,⟨(R u1 Z1674 1),Z5441,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2550 121),(R (R Z6330 u80 80) u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3707,Z7112,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4047 u12 12) u76 76) u127 127),(R (R Z7448 u80 80) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R Z5082 u84 84),Z1076,Z1076⟩,⟨(R (R Z1950 u46 46) u54 54),Z5658,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6743 u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4651,Z7599,(R u71 Z330 71)⟩,⟨(R u121 Z1270 121),Z5220,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,Z5772,Z2194,Z2194⟩,⟨Z3323,Z6860,Z3323,Z3323⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4803 u12 12) u76 76),(R Z7843 u104 104),(R Z541 u76 76)⟩,⟨(R Z1417 u12 12),Z5356,(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R Z2347 u125 125),Z6018,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3534,Z6972,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4899 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,Z5468,Z1735,Z1735⟩,⟨Z2613,Z6410,Z2613,Z2613⟩,⟨Z3757,Z7178,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R Z7265 u99 99),(R u1 Z16 1)⟩,⟨Z909,Z4959,Z909,Z909⟩,⟨Z1791,Z5588,Z1791,Z1791⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6522,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4227,Z7506,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5137 u84 84) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1997 7),Z5691,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6788 u80 80) u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4742 u12 12) u76 76),Z7688,(R u1 Z389 1)⟩,⟨Z1338,Z5269,Z1338,Z1338⟩,⟨(R Z2241 u99 99),Z5812,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3388,Z6891,Z3388,Z3388⟩⟩,⟨⟨Z657,(R (R Z4840 u12 12) u76 76),Z657,Z657⟩,⟨Z1553,Z5382,Z1553,Z1553⟩,⟨(R Z2451 u127 127),Z6122,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3612,Z7058,Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,Z7322,(R u65 Z33 65)⟩,⟨(R Z964 u84 84),(R Z5020 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 Z1860 116),Z5612,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2761,(R Z6630 u99 99),Z2761,Z2761⟩⟩,⟨⟨Z292,Z4464,(R Z7532 u99 99),Z292⟩,⟨(R u71 Z1163 71),(R Z5165 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),Z5718,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3046 121),Z6812,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z459,(R (R (R Z4761 u12 12) u76 76) u84 84),Z7737,Z459⟩,⟨Z1373,Z5293,Z1373,Z1373⟩,⟨Z2273,Z5845,Z2273,Z2273⟩,⟨Z3449,Z6924,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4861 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u64 Z1625 64),Z5403,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2507,(R Z6214 u104 104),Z2507,Z2507⟩,⟨Z3663,(R Z7088 u99 99),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4002 u12 12) u76 76),(R Z7408 u80 80),(R u65 Z65 65)⟩,⟨(R Z994 u52 52),(R Z5060 u84 84),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1919,Z5636,Z1919,Z1919⟩,⟨Z2825,(R Z6724 u99 99),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),Z4566,Z7578,(R u7 Z317 7)⟩,⟨(R Z1207 u56 56),Z5198,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5746 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3231,Z6842,Z3231,Z3231⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4787 u12 12) u76 76),(R (R Z7777 u99 99) u104 104),(R Z492 u76 76)⟩,⟨Z1394,(R Z5326 u127 127),Z1394,Z1394⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5970 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3509,Z6950,Z3509,Z3509⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4879 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1694 65),Z5445,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6358,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3713,(R Z7132 u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z141,(R Z4123 u84 84),(R (R Z7461 u80 80) u99 99),Z141⟩,⟨Z1088,(R Z5089 u84 84),Z1088,Z1088⟩,⟨Z1969,Z5663,Z1969,Z1969⟩,⟨(R u57 Z2940 57),(R Z6749 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,Z4679,Z7608,Z334⟩,⟨(R u121 Z1277 121),Z5241,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,(R Z5778 u127 127),Z2207,Z2207⟩,⟨Z3351,(R Z6865 u99 99),Z3351,Z3351⟩⟩,⟨⟨Z599,(R (R Z4807 u12 12) u76 76),Z599,Z599⟩,⟨Z1427,(R Z5362 u127 127),Z1427,Z1427⟩,⟨Z2406,(R Z6042 u80 80),Z2406,Z2406⟩,⟨Z3550,Z6982,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z853 65),(R Z4905 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1746,Z5474,Z1746,Z1746⟩,⟨Z2633,Z6426,Z2633,Z2633⟩,⟨Z3778,Z7204,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R Z7274 u99 99),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),Z4989,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1822,Z5594,Z1822,Z1822⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6546,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z247,Z4274,Z7512,Z247⟩,⟨(R u7 Z1132 7),(R (R Z5147 u84 84) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2035,Z5696,Z2035,Z2035⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6796,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4746 u12 12) u76 76),Z7694,(R u1 Z398 1)⟩,⟨Z1346,Z5275,Z1346,Z1346⟩,⟨Z2245,Z5818,Z2245,Z2245⟩,⟨Z3415,Z6895,Z3415,Z3415⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4845 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u93 Z1580 93),(R Z5389 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2459,Z6138,Z2459,Z2459⟩,⟨Z3632,Z7064,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3895 u12 12) u76 76),(R Z7336 u99 99),(R u1 Z37 1)⟩,⟨Z969,Z5034,Z969,Z969⟩,⟨Z1879,Z5618,Z1879,Z1879⟩,⟨(R Z2770 u125 125),(R Z6650 u99 99),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z296,Z4494,(R Z7541 u104 104),Z296⟩,⟨(R u71 Z1171 71),(R Z5172 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z5730,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z6821,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z472,(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z7748 u99 99),Z472⟩,⟨Z1379,Z5298,Z1379,Z1379⟩,⟨Z2280,(R Z5852 u127 127),Z2280,Z2280⟩,⟨Z3470,Z6931,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4866 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5408,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2524 57),Z6238,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3675,Z7094,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4023 u12 12) u76 76),(R (R Z7418 u80 80) u104 104),(R u65 Z69 65)⟩,⟨(R Z1049 u29 29),(R (R Z5072 u84 84) u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1923,Z5641,Z1923,Z1923⟩,⟨(R Z2850 u56 56),(R Z6733 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4583,Z7588,(R u71 Z321 71)⟩,⟨(R u120 Z1223 120),Z5202,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2171,Z5759,Z2171,Z2171⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6847,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4792 u12 12) u76 76),(R Z7809 u104 104),(R Z515 u12 12)⟩,⟨Z1399,Z5345,Z1399,Z1399⟩,⟨Z2332,Z5986,Z2332,Z2332⟩,⟨Z3521,(R Z6954 u104 104),Z3521,Z3521⟩⟩,⟨⟨Z811,(R (R Z4884 u12 12) u76 76),Z811,Z811⟩,⟨Z1712,(R Z5453 u127 127),Z1712,Z1712⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6374 u99 99),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3729,Z7148,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z164,(R Z4142 u84 84),(R (R (R Z7469 u80 80) u99 99) u104 104),Z164⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5101 u84 84) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1975 u110 110),Z5670,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2947 57),Z6754,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4715,(R Z7623 u104 104),(R u7 Z338 7)⟩,⟨Z1302,Z5247,Z1302,Z1302⟩,⟨Z2213,(R Z5785 u127 127),Z2213,Z2213⟩,⟨Z3357,(R Z6874 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z626,(R (R Z4826 u12 12) u76 76),Z626,Z626⟩,⟨(R (R Z1444 u76 76) u84 84),Z5368,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2413,Z6062,Z2413,Z2413⟩,⟨Z3566,Z6988,Z3566,Z3566⟩⟩,⟨⟨Z864,Z4921,Z864,Z864⟩,⟨Z1758,Z5484,Z1758,Z1758⟩,⟨(R u116 Z2640 116),Z6450,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3784,Z7216,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,Z7244,(R u1 Z5 1)⟩,⟨Z885,(R Z4936 u127 127),Z885,Z885⟩,⟨Z1763,Z5492,Z1763,Z1763⟩,⟨Z2657,Z6494,Z2657,Z2657⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4167 u84 84),Z7492,(R (R Z191 u76 76) u84 84)⟩,⟨Z1109,(R (R Z5126 u84 84) u127 127),Z1109,Z1109⟩,⟨(R u7 Z1986 7),Z5678,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),(R Z6764 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4734 u12 12) u76 76),Z7639,(R u7 Z343 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5261,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2225,Z5796,Z2225,Z2225⟩,⟨Z3376,Z6884,Z3376,Z3376⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4831 u12 12) u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1487 93),Z5374,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2432,(R Z6082 u104 104),Z2432,Z2432⟩,⟨Z3574,Z7013,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R Z7297 u80 80),(R u65 Z26 65)⟩,⟨Z922,Z5003,Z922,Z922⟩,⟨Z1831,Z5601,Z1831,Z1831⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6574 u99 99),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z271,Z4299,Z7518,Z271⟩,⟨(R u7 Z1143 7),(R Z5152 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2055 u56 56),Z5708,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3022 57),Z6802,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4752 u12 12) u76 76) u84 84),Z7708,(R u65 Z424 65)⟩,⟨Z1361,Z5281,Z1361,Z1361⟩,⟨Z2254,(R Z5834 u127 127),Z2254,Z2254⟩,⟨Z3427,Z6904,Z3427,Z3427⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4851 u12 12) u76 76),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u93 Z1591 93),Z5395,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u64 Z2464 64),Z6158,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3644,(R (R Z7075 u80 80) u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3974 u12 12) u76 76),(R Z7370 u99 99),(R u1 Z42 1)⟩,⟨Z976,Z5045,Z976,Z976⟩,⟨Z1898,Z5626,Z1898,Z1898⟩,⟨(R u126 Z2807 126),Z6690,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4530,(R Z7548 u99 99),(R u7 Z308 7)⟩,⟨Z1184,(R (R Z5182 u84 84) u127 127),Z1184,Z1184⟩,⟨(R u121 Z2128 121),Z5736,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z3106 116),(R Z6832 u99 99),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z485,(R (R Z4776 u12 12) u76 76),(R Z7754 u104 104),Z485⟩,⟨Z1387,(R Z5312 u127 127),Z1387,Z1387⟩,⟨(R Z2291 u76 76),(R Z5865 u127 127),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3489,(R (R Z6939 u80 80) u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4871 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),Z5432,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),(R Z6310 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3691,Z7101,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4042 u12 12) u76 76),(R (R Z7437 u80 80) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1060 93),(R Z5079 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1937,(R Z5652 u127 127),Z1937,Z1937⟩,⟨(R Z2877 u127 127),Z6740,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4635,Z7593,(R u71 Z327 71)⟩,⟨(R u57 Z1239 57),Z5212,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2187 u110 110),Z5768,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3319,Z6857,Z3319,Z3319⟩⟩,⟨⟨Z535,(R (R (R Z4798 u12 12) u76 76) u127 127),(R (R Z7826 u99 99) u104 104),Z535⟩,⟨Z1409,Z5352,Z1409,Z1409⟩,⟨(R (R Z2344 u110 110) u125 125),Z6006,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3530,Z6963,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1729,(R Z5463 u127 127),Z1729,Z1729⟩,⟨(R u116 Z2599 116),Z6398,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3739,(R Z7163 u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3809,Z7253,(R u1 Z13 1)⟩,⟨Z899,Z4950,Z899,Z899⟩,⟨Z1787,(R Z5505 u127 127),Z1787,Z1787⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6510,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4191,Z7497,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R Z5131 u84 84),Z1121,Z1121⟩,⟨(R u7 Z1993 7),(R Z5686 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R Z6783 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4739 u12 12) u76 76),(R (R Z7668 u99 99) u104 104),(R u71 Z366 71)⟩,⟨Z1328,Z5266,Z1328,Z1328⟩,⟨(R Z2237 u99 99),Z5805,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3384,Z6888,Z3384,Z3384⟩⟩,⟨⟨Z652,(R (R (R Z4837 u12 12) u76 76) u127 127),Z652,Z652⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5378,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2448 u127 127),(R Z6110 u80 80),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3609,Z7039,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R Z7303 u80 80),(R u65 Z30 65)⟩,⟨Z942,(R Z5011 u127 127),Z942,Z942⟩,⟨(R Z1842 u52 52),Z5608,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2752,(R Z6610 u104 104),Z2752,Z2752⟩⟩,⟨⟨Z288,Z4430,(R Z7526 u104 104),Z288⟩,⟨(R u7 Z1149 7),(R Z5159 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z5715,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),Z6808,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4757 u12 12) u76 76) u84 84),Z7729,(R u65 Z431 65)⟩,⟨Z1369,Z5290,Z1369,Z1369⟩,⟨Z2269,Z5841,Z2269,Z2269⟩,⟨Z3443,Z6919,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1612,Z5399,Z1612,Z1612⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6194,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3651,Z7082,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3990 u12 12) u76 76),(R Z7401 u80 80),(R u65 Z62 65)⟩,⟨Z984,(R Z5053 u127 127),Z984,Z984⟩,⟨Z1905,Z5632,Z1905,Z1905⟩,⟨(R u126 Z2815 126),(R Z6716 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4547,(R Z7558 u104 104),(R u7 Z314 7)⟩,⟨Z1203,Z5195,Z1203,Z1203⟩,⟨Z2151,Z5741,Z2151,Z2151⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z6839,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4783 u12 12) u76 76) u127 127),Z7765,(R Z489 u76 76)⟩,⟨Z1391,Z5320,Z1391,Z1391⟩,⟨Z2295,Z5958,Z2295,Z2295⟩,⟨Z3503,Z6947,Z3503,Z3503⟩⟩,⟨⟨Z768,(R (R Z4876 u12 12) u76 76),Z768,Z768⟩,⟨(R u1 Z1675 1),(R Z5442 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2551 121),(R Z6334 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3708,Z7122,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4062,(R Z7449 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R Z5083 u84 84),Z1077,Z1077⟩,⟨Z1956,Z5659,Z1956,Z1956⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6744,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4654,Z7601,(R u71 Z331 71)⟩,⟨(R u121 Z1271 121),(R Z5221 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,(R Z5773 u127 127),Z2196,Z2196⟩,⟨Z3326,Z6862,Z3326,Z3326⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4804 u12 12) u76 76),(R Z7845 u104 104),(R Z543 u76 76)⟩,⟨(R Z1419 u12 12),Z5357,(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨Z2401,Z6030,Z2401,Z2401⟩,⟨Z3545,(R Z6975 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4900 u12 12) u76 76) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1739,Z5471,Z1739,Z1739⟩,⟨Z2625,Z6414,Z2625,Z2625⟩,⟨Z3763,(R Z7189 u80 80),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R Z7267 u104 104),(R u1 Z17 1)⟩,⟨Z910,(R Z4965 u127 127),Z910,Z910⟩,⟨Z1818,Z5589,Z1818,Z1818⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6534,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4231,(R Z7507 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5138 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2018 71),(R Z5692 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6789 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4743 u12 12) u76 76),Z7689,(R u1 Z392 1)⟩,⟨(R Z1339 u94 94),Z5270,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2242,(R Z5813 u127 127),Z2242,Z2242⟩,⟨Z3390,Z6892,Z3390,Z3390⟩⟩,⟨⟨Z663,(R (R Z4841 u12 12) u76 76),Z663,Z663⟩,⟨Z1560,Z5383,Z1560,Z1560⟩,⟨(R Z2452 u127 127),Z6126,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3613,Z7060,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,Z7326,(R u65 Z34 65)⟩,⟨(R Z966 u84 84),Z5022,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1864 116),Z5615,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2766 u125 125),(R (R Z6634 u99 99) u104 104),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z293,(R Z4467 u127 127),Z7533,Z293⟩,⟨(R u71 Z1165 71),(R Z5168 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),Z5719,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3047 121),(R Z6813 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z7741 u99 99),(R Z461 u12 12)⟩,⟨Z1375,Z5294,Z1375,Z1375⟩,⟨Z2274,(R Z5846 u127 127),Z2274,Z2274⟩,⟨Z3456,(R Z6925 u99 99),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4862 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u64 Z1626 64),Z5404,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u57 Z2509 57),Z6218,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3670,Z7089,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4006 u12 12) u76 76),(R Z7413 u80 80),(R u65 Z66 65)⟩,⟨Z1023,(R Z5061 u84 84),Z1023,Z1023⟩,⟨Z1920,(R Z5637 u127 127),Z1920,Z1920⟩,⟨Z2836,(R Z6726 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z318 71),Z4574,(R Z7581 u99 99),(R u71 Z318 71)⟩,⟨(R u120 Z1212 120),Z5199,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5748,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6843 u104 104),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z493,(R (R Z4788 u12 12) u76 76),(R (R Z7798 u99 99) u104 104),Z493⟩,⟨Z1395,Z5341,Z1395,Z1395⟩,⟨(R (R Z2319 u46 46) u61 61),Z5974,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3512,Z6951,Z3512,Z3512⟩⟩,⟨⟨Z782,(R (R Z4881 u12 12) u76 76),Z782,Z782⟩,⟨(R u65 Z1695 65),Z5447,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6362,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3715,Z7137,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z160,(R Z4127 u84 84),(R (R Z7463 u80 80) u104 104),Z160⟩,⟨(R Z1097 u30 30),(R Z5091 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5664,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z2941 57),Z6750,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4686,(R (R Z7613 u99 99) u104 104),(R u7 Z335 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5243,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2209,Z5781,Z2209,Z2209⟩,⟨Z3352,(R Z6866 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4808 u12 12) u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1433,Z5363,Z1433,Z1433⟩,⟨Z2407,Z6046,Z2407,Z2407⟩,⟨Z3551,(R Z6985 u99 99),Z3551,Z3551⟩⟩,⟨⟨(R u65 Z854 65),(R Z4914 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1753,Z5479,Z1753,Z1753⟩,⟨(R Z2634 u52 52),(R Z6430 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3780,Z7205,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R Z7283 u104 104),(R u65 Z21 65)⟩,⟨(R Z914 u84 84),(R Z4990 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1823,Z5596,Z1823,Z1823⟩,⟨Z2719,(R Z6550 u104 104),Z2719,Z2719⟩⟩,⟨⟨Z267,Z4278,Z7514,Z267⟩,⟨(R u7 Z1135 7),(R Z5148 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,(R Z5697 u127 127),Z2041,Z2041⟩,⟨Z3018,Z6798,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4747 u12 12) u76 76),(R Z7698 u99 99),(R u65 Z415 65)⟩,⟨Z1347,(R Z5276 u127 127),Z1347,Z1347⟩,⟨Z2247,Z5821,Z2247,Z2247⟩,⟨Z3417,(R Z6896 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z683,(R (R Z4847 u12 12) u76 76),Z683,Z683⟩,⟨(R u93 Z1581 93),Z5390,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u64 Z2460 64),(R Z6142 u99 99),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3633,(R Z7068 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3903 u84 84),(R Z7338 u104 104),(R u1 Z38 1)⟩,⟨Z971,Z5036,Z971,Z971⟩,⟨Z1883,Z5621,Z1883,Z1883⟩,⟨(R Z2771 u125 125),(R Z6654 u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z297,Z4499,Z7542,Z297⟩,⟨(R u71 Z1172 71),(R Z5173 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2121 121),(R Z5731 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3060 121),Z6823,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z473,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R (R Z7749 u99 99) u104 104),Z473⟩,⟨Z1381,Z5301,Z1381,Z1381⟩,⟨Z2282,(R Z5856 u127 127),Z2282,Z2282⟩,⟨Z3471,(R Z6932 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5411 u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2535 121),Z6254,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3677,Z7096,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4026 u12 12) u76 76),(R Z7419 u80 80),(R u65 Z70 65)⟩,⟨(R u93 Z1051 93),(R Z5073 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1924,(R Z5642 u127 127),Z1924,Z1924⟩,⟨Z2851,Z6734,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z322 71),Z4594,Z7589,(R u71 Z322 71)⟩,⟨(R u120 Z1224 120),Z5203,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2177,(R Z5760 u127 127),Z2177,Z2177⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6848,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4793 u12 12) u76 76),(R Z7811 u104 104),(R Z517 u12 12)⟩,⟨Z1401,Z5346,Z1401,Z1401⟩,⟨Z2334,Z5990,Z2334,Z2334⟩,⟨Z3524,Z6955,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4885 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1718,Z5454,Z1718,Z1718⟩,⟨(R u116 Z2587 116),Z6378,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3733,Z7149,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4143 u84 84),(R (R Z7470 u80 80) u99 99),(R Z165 u12 12)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5115 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5671 u127 127),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6756,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4719 u127 127),Z7627,(R u7 Z339 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5251,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2216,(R Z5788 u127 127),Z2216,Z2216⟩,⟨Z3359,(R Z6875 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4827 u12 12) u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5369,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2426,Z6066,Z2426,Z2426⟩,⟨Z3568,(R Z6996 u104 104),Z3568,Z3568⟩⟩,⟨⟨Z875,Z4922,Z875,Z875⟩,⟨Z1759,Z5486,Z1759,Z1759⟩,⟨(R u116 Z2643 116),Z6454,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3786,Z7217,Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,Z7249,(R u1 Z6 1)⟩,⟨Z887,Z4942,Z887,Z887⟩,⟨Z1764,(R Z5493 u127 127),Z1764,Z1764⟩,⟨(R Z2665 u99 99),Z6498,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4183 u84 84),Z7493,(R (R Z192 u76 76) u84 84)⟩,⟨Z1114,(R Z5127 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1987 7),(R Z5679 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),Z6767,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4735 u12 12) u76 76),(R Z7647 u104 104),(R u7 Z344 7)⟩,⟨Z1316,Z5262,Z1316,Z1316⟩,⟨Z2228,Z5797,Z2228,Z2228⟩,⟨Z3378,Z6885,Z3378,Z3378⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4832 u12 12) u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1490 93),Z5375,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2434,Z6086,Z2434,Z2434⟩,⟨Z3583,Z7015,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R Z7299 u80 80),(R u65 Z27 65)⟩,⟨Z926,Z5005,Z926,Z926⟩,⟨Z1833,Z5602,Z1833,Z1833⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6582 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z284,Z4307,Z7522,Z284⟩,⟨(R u7 Z1145 7),(R Z5155 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2056 u56 56),Z5709,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3029 57),Z6803,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4753 u12 12) u76 76) u84 84),(R (R Z7713 u99 99) u104 104),(R u65 Z427 65)⟩,⟨Z1362,(R Z5284 u127 127),Z1362,Z1362⟩,⟨Z2256,(R Z5837 u127 127),Z2256,Z2256⟩,⟨Z3428,Z6907,Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z4852 u12 12) u76 76),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R Z1604 u127 127),(R Z5396 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2472,Z6166,Z2472,Z2472⟩,⟨Z3645,(R (R Z7077 u80 80) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3976 u12 12) u76 76),Z7373,(R u1 Z43 1)⟩,⟨Z978,(R Z5046 u127 127),Z978,Z978⟩,⟨Z1899,Z5628,Z1899,Z1899⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6706,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4531,(R Z7549 u99 99),(R u7 Z309 7)⟩,⟨Z1187,(R (R Z5189 u84 84) u127 127),Z1187,Z1187⟩,⟨Z2136,(R Z5737 u127 127),Z2136,Z2136⟩,⟨(R u116 Z3117 116),Z6833,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z486,(R (R Z4778 u12 12) u76 76),(R Z7759 u104 104),Z486⟩,⟨Z1388,Z5314,Z1388,Z1388⟩,⟨(R Z2292 u76 76),(R Z5868 u127 127),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3498,(R (R Z6941 u80 80) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4872 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),Z5435,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),(R Z6318 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3692,(R Z7102 u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4044 u12 12) u76 76),(R Z7440 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1067 93),(R Z5080 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5655,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6741 u99 99),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4643,Z7594,(R u71 Z328 71)⟩,⟨(R u121 Z1265 121),Z5215,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2188 u110 110),Z5769,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3321,(R Z6858 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z538,(R (R Z4800 u12 12) u76 76),(R Z7827 u99 99),Z538⟩,⟨Z1412,Z5353,Z1412,Z1412⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6010 u104 104),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3531,(R Z6964 u99 99),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4896 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1732,Z5464,Z1732,Z1732⟩,⟨(R u116 Z2602 116),Z6402,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3741,(R Z7164 u104 104),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3818,Z7254,(R u1 Z14 1)⟩,⟨Z907,(R Z4951 u127 127),Z907,Z907⟩,⟨Z1788,(R Z5508 u127 127),Z1788,Z1788⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6514 u104 104),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4203,Z7502,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5132 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1995 7),Z5687,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),(R Z6785 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4740 u12 12) u76 76),(R Z7673 u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1336 u94 94),(R Z5267 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2239 u99 99),(R Z5806 u127 127),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3385,Z6889,Z3385,Z3385⟩⟩,⟨⟨Z653,(R (R Z4838 u12 12) u76 76),Z653,Z653⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5380,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2449,Z6114,Z2449,Z2449⟩,⟨Z3610,Z7054,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,Z7308,(R u65 Z31 65)⟩,⟨Z943,Z5017,Z943,Z943⟩,⟨(R u116 Z1858 116),Z5609,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2755,Z6618,Z2755,Z2755⟩⟩,⟨⟨Z289,Z4447,Z7527,Z289⟩,⟨(R u71 Z1158 71),(R Z5163 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),(R Z5716 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),Z6810,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,(R (R (R Z4758 u12 12) u76 76) u84 84),Z7733,Z436⟩,⟨Z1370,(R Z5291 u127 127),Z1370,Z1370⟩,⟨Z2270,(R Z5842 u127 127),Z2270,Z2270⟩,⟨Z3445,Z6920,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4859 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,Z5401,Z1614,Z1614⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),Z6202,(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3658,Z7084,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3997 u12 12) u76 76),(R (R Z7404 u80 80) u99 99),(R u65 Z63 65)⟩,⟨Z987,(R Z5056 u127 127),Z987,Z987⟩,⟨Z1911,Z5633,Z1911,Z1911⟩,⟨(R u126 Z2816 126),Z6717,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4550 u127 127),Z7561,(R u7 Z315 7)⟩,⟨(R Z1205 u56 56),Z5196,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5742 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 Z3219 64),Z6840,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4784 u12 12) u76 76),(R Z7769 u99 99),(R Z490 u76 76)⟩,⟨Z1392,Z5321,Z1392,Z1392⟩,⟨Z2310,Z5962,Z2310,Z2310⟩,⟨Z3505,Z6948,Z3505,Z3505⟩⟩,⟨⟨Z774,(R (R Z4877 u12 12) u76 76),Z774,Z774⟩,⟨Z1680,Z5443,Z1680,Z1680⟩,⟨Z2556,Z6350,Z2556,Z2556⟩,⟨Z3710,Z7129,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4082,(R (R Z7454 u80 80) u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R Z5086 u84 84),Z1079,Z1079⟩,⟨Z1957,Z5661,Z1957,Z1957⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6745,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4666,(R Z7605 u99 99),(R u71 Z332 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5239,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2198,Z5774,Z2198,Z2198⟩,⟨Z3328,(R Z6863 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4805 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1421,Z5359,Z1421,Z1421⟩,⟨Z2402,Z6034,Z2402,Z2402⟩,⟨Z3546,Z6976,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1741,(R Z5472 u127 127),Z1741,Z1741⟩,⟨Z2629,Z6418,Z2629,Z2629⟩,⟨Z3775,(R (R Z7195 u80 80) u99 99),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R Z7272 u99 99),(R u1 Z18 1)⟩,⟨(R Z911 u84 84),Z4979,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1819,Z5592,Z1819,Z1819⟩,⟨(R u116 Z2706 116),Z6538,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4239,Z7508,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5142 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2019 71),Z5693,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6793,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4744 u12 12) u76 76),(R Z7692 u104 104),(R u1 Z395 1)⟩,⟨(R Z1340 u94 94),Z5272,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2243,(R Z5816 u127 127),Z2243,Z2243⟩,⟨Z3412,Z6893,Z3412,Z3412⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4842 u12 12) u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1574 u29 29),Z5384,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2453 u127 127),Z6130,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3620,(R Z7061 u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z7332,Z35⟩,⟨(R Z967 u84 84),Z5027,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5616 u127 127),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R Z2767 u125 125),(R Z6638 u99 99),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z294,Z4470,(R Z7539 u99 99),Z294⟩,⟨(R u71 Z1167 71),(R Z5170 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z5723,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),Z6814,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z7743 u104 104),(R Z462 u12 12)⟩,⟨Z1376,Z5296,Z1376,Z1376⟩,⟨Z2276,Z5848,Z2276,Z2276⟩,⟨Z3458,(R Z6927 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4863 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,Z5406,Z1637,Z1637⟩,⟨(R u57 Z2512 57),Z6230,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3671,Z7091,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4014 u12 12) u76 76),(R (R Z7416 u80 80) u99 99),(R u65 Z67 65)⟩,⟨(R Z1044 u29 29),(R Z5066 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1921,Z5638,Z1921,Z1921⟩,⟨(R Z2848 u56 56),Z6731,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),Z4575,Z7582,(R u71 Z319 71)⟩,⟨(R u120 Z1217 120),Z5200,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2164,(R Z5749 u127 127),Z2164,Z2164⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6844,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z506,(R (R Z4789 u12 12) u76 76),(R Z7799 u99 99),Z506⟩,⟨Z1396,Z5342,Z1396,Z1396⟩,⟨(R (R Z2320 u46 46) u61 61),Z5978,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3517,(R Z6952 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4882 u12 12) u76 76) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1703 65),Z5448,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6366,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3716,(R Z7145 u99 99),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4131 u84 84),(R Z7464 u80 80),(R Z162 u12 12)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5093 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5667,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z2945 57),Z6751,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4687,(R Z7614 u99 99),(R u7 Z336 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5245,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2210,(R Z5782 u127 127),Z2210,Z2210⟩,⟨Z3353,(R Z6868 u99 99),Z3353,Z3353⟩⟩,⟨⟨Z621,(R (R Z4811 u12 12) u76 76),Z621,Z621⟩,⟨(R (R Z1441 u76 76) u84 84),Z5366,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2408,Z6050,Z2408,Z2408⟩,⟨Z3563,Z6986,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z856 65),(R Z4915 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,(R Z5480 u127 127),Z1755,Z1755⟩,⟨(R Z2635 u52 52),Z6434,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3782,Z7206,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R Z7293 u80 80),(R u65 Z22 65)⟩,⟨Z915,Z4991,Z915,Z915⟩,⟨Z1825,(R Z5597 u127 127),Z1825,Z1825⟩,⟨Z2735,Z6554,Z2735,Z2735⟩⟩,⟨⟨Z268,Z4290,(R Z7515 u99 99),Z268⟩,⟨(R u7 Z1137 7),(R Z5149 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,(R Z5701 u127 127),Z2052,Z2052⟩,⟨(R u57 Z3019 57),(R Z6799 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4749 u12 12) u76 76),Z7701,(R u65 Z418 65)⟩,⟨Z1349,Z5277,Z1349,Z1349⟩,⟨Z2248,(R Z5822 u127 127),Z2248,Z2248⟩,⟨Z3422,Z6897,Z3422,Z3422⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z4848 u12 12) u76 76) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u93 Z1582 93),Z5391,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2461,Z6146,Z2461,Z2461⟩,⟨Z3635,(R Z7069 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3939,(R Z7355 u99 99),(R u1 Z39 1)⟩,⟨Z972,Z5037,Z972,Z972⟩,⟨Z1893,Z5623,Z1893,Z1893⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6670,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z298,(R Z4510 u127 127),Z7543,Z298⟩,⟨(R u71 Z1174 71),(R Z5174 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),Z5732,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3071,(R Z6824 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z476,(R (R Z4768 u12 12) u76 76),(R Z7750 u99 99),Z476⟩,⟨Z1384,(R Z5302 u127 127),Z1384,Z1384⟩,⟨Z2285,Z5858,Z2285,Z2285⟩,⟨Z3472,(R Z6933 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4868 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5413,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 Z2538 121),(R Z6266 u99 99),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3679,Z7097,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4030 u12 12) u76 76),(R (R Z7427 u80 80) u99 99),(R u65 Z71 65)⟩,⟨Z1053,(R Z5075 u84 84),Z1053,Z1053⟩,⟨Z1925,Z5643,Z1925,Z1925⟩,⟨(R u120 Z2852 120),Z6735,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4607,(R Z7590 u99 99),(R u71 Z324 71)⟩,⟨(R u120 Z1228 120),Z5206,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2183 u110 110),Z5764,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6849 u99 99),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4794 u12 12) u76 76),Z7812,(R Z518 u12 12)⟩,⟨Z1403,Z5348,Z1403,Z1403⟩,⟨Z2336,Z5994,Z2336,Z2336⟩,⟨Z3525,Z6956,Z3525,Z3525⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4887 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1723,Z5457,Z1723,Z1723⟩,⟨(R u116 Z2589 116),(R Z6382 u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3735,(R (R Z7153 u99 99) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4151 u84 84),(R (R Z7479 u80 80) u104 104),(R Z166 u12 12)⟩,⟨Z1103,(R Z5119 u84 84),Z1103,Z1103⟩,⟨Z1977,Z5674,Z1977,Z1977⟩,⟨(R u121 Z2949 121),(R Z6757 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4731 u127 127),Z7633,(R u7 Z340 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5252,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2219,Z5790,Z2219,Z2219⟩,⟨Z3372,(R Z6877 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z629,(R (R Z4828 u12 12) u76 76),Z629,Z629⟩,⟨(R (R Z1446 u76 76) u84 84),Z5371,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2428,Z6070,Z2428,Z2428⟩,⟨Z3569,Z6997,Z3569,Z3569⟩⟩,⟨⟨Z877,Z4931,Z877,Z877⟩,⟨Z1760,(R Z5487 u127 127),Z1760,Z1760⟩,⟨(R u116 Z2644 116),(R Z6466 u99 99),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3787,(R Z7220 u99 99),Z3787,Z3787⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32701 ok32701)
