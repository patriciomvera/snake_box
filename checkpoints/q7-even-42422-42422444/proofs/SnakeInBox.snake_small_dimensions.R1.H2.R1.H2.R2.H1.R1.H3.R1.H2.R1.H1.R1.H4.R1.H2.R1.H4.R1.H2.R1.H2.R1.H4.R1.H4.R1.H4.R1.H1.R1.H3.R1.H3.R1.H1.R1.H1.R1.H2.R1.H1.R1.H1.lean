import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s39870 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162439) (lf 84672327663636) (lf 155653)) (node (lf 10805813393) (lf 119852807749672) (lf 1044946171204403274) (lf 10805813393)) (node (lf 4362477601) (lf 1008922871206674496) (lf 4362477601) (lf 4362477601)) (node (lf 135805726957799) (lf 16442933274) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 127553416003606) (lf 80999653353768227677749252)) (node (lf 57727649128485) (lf 837764092986343468) (lf 57727649128485) (lf 57727649128485)) (node (lf 127556839309448) (lf 954875279644983372) (lf 127556839309448) (lf 127556839309448)) (node (lf 132507192090831) (lf 2007082) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7748434236364146507923) (lf 117657073287254) (lf 882795691481841700) (lf 7748434236364146507923)) (node (lf 131953275027628) (lf 963869284357554228) (lf 131953275027628) (lf 131953275027628)) (node (lf 1744981) (lf 119855224127578) (lf 1744981) (lf 1744981)) (node (lf 2056411) (lf 1130534363252768862) (lf 2056411) (lf 2056411))) (node (node (lf 120407060603027) (lf 954848891365916700) (lf 15570108458) (lf 120407060603027)) (node (lf 9076653869361651826838) (lf 900822184887844922) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690034775) (lf 134699570364428) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 82472767504396) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204363) (lf 3473749) (lf 101165002326036) (lf 1204363)) (node (lf 29140078370853) (lf 954875276826345512) (lf 29140078370853) (lf 29140078370853)) (node (lf 55530505183301) (lf 119854821228608) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642343) (lf 1130514567882424352) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 647185) (lf 9060679720) (lf 10335109146) (lf 647185)) (node (lf 26941055131685) (lf 900814491527741484) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314784459) (lf 981901275053113428) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507124957360) (lf 138000521166896) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 14295408773) (lf 85766202261532) (lf 7453367401470543560740) (lf 14295408773)) (node (lf 12550824083) (lf 7527109351664846848054) (lf 12550824083) (lf 12550824083)) (node (lf 5973401623) (lf 1080989263351119972) (lf 5973401623) (lf 5973401623)) (node (lf 1040449) (lf 6789095448238279049224) (lf 1040449) (lf 1040449))) (node (node (lf 1279039888305635348) (lf 810742494416699432) (lf 882802289893998640) (lf 1279039888305635348)) (node (lf 12416630964) (lf 900822188511789114) (lf 12416630964) (lf 12416630964)) (node (lf 1008928926708973726) (lf 1130500273425743892) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227943) (lf 6125057699778824273932) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3391845) (lf 87970996813846) (lf 10000343173)) (node (lf 1026919682161262724) (lf 117655797940264) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377215173) (lf 128651317035072) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608659657) (lf 1130514568150859812) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1433759) (lf 981886982677020730) (lf 127553684439066) (lf 1433759)) (node (lf 1433647) (lf 6863008549512073887796) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 1080980467258097748) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023635) (lf 1130511271360757822) (lf 2023635) (lf 2023635))) (node (node (lf 14429708439) (lf 774704906270769180) (lf 7453313359374526644262) (lf 14429708439)) (node (lf 9002857885867424759956) (lf 1026920777310011446) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332425) (lf 1103473177297993736) (lf 53332287332425) (lf 53332287332425)) (node (lf 3350935) (lf 8781397851398063046664) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939724) (lf 918833285130780712) (lf 12348751928) (lf 8117414157133615939724)) (node (lf 12685107357) (lf 981886981804605498) (lf 12685107357) (lf 12685107357)) (node (lf 15504023779) (lf 1130493676490096662) (lf 15504023779) (lf 15504023779)) (node (lf 3211569) (lf 7010555458514021908492) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205152083120300036) (lf 3309935) (lf 8191147084731138834454) (lf 9740205152083120300036)) (node (lf 1035923583015338118) (lf 1080992560946429992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1468229558850879554) (lf 8265123239698251857992) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 137454927306954) (lf 1130511269750145062) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 11879587985) (lf 109960223457352) (lf 855771896036704288) (lf 11879587985)) (node (lf 16040583343) (lf 1053941275965259828) (lf 16040583343) (lf 16040583343)) (node (lf 130856783569098) (lf 1035945570495938646) (lf 130856783569098) (lf 130856783569098)) (node (lf 8523800679) (lf 1130525565817438282) (lf 8523800679) (lf 8523800679))) (node (node (lf 87970997764232) (lf 981870486714056732) (lf 828759092217905194) (lf 87970997764232)) (node (lf 101717107957911) (lf 8855401025763917086774) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675210) (lf 1130485979237498892) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244303) (lf 8560117987306438590472) (lf 3244303) (lf 3244303))) (node (node (lf 14966595743) (lf 981884780365135912) (lf 122058542137406) (lf 14966595743)) (node (lf 105015911309487) (lf 981894675969933376) (lf 105015911309487) (lf 105015911309487)) (node (lf 1603338648727093284) (lf 1130525562327777302) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3359035) (lf 111060070252556) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286731) (lf 3293511) (lf 6789122476433113088020) (lf 286731)) (node (lf 1008894837821505680) (lf 128649974513704) (lf 130856782774366) (lf 1008894837821505680)) (node (lf 5033730115) (lf 116556286296128) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941351) (lf 1130531060154433562) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112709673787525) (lf 85771236081692) (lf 8781650060673777647638) (lf 112709673787525)) (node (lf 57728186064937) (lf 837764096744439852) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663051) (lf 1008918474770874444) (lf 1663051) (lf 1663051)) (node (lf 131407411994831) (lf 138003608223786) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10182836931262867980292) (lf 123154631426144) (lf 7010555471708161441828) (lf 10182836931262867980292)) (node (lf 1466419) (lf 1008905280631341108) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 1026943868799320160) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007261) (lf 5903588682303826657288) (lf 2007261) (lf 2007261))) (node (node (lf 120409073901723) (lf 8265123215508996046876) (lf 7453313364872084783152) (lf 120409073901723)) (node (lf 31339772813353) (lf 1008908577555349562) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825364451359) (lf 1103464382010146836) (lf 69825364451359) (lf 69825364451359)) (node (lf 3375389) (lf 6789095450437302304780) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3277145) (lf 855765298966937620) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 112158642372648) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926090784102505085681668) (lf 1080987063388209216) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273269289) (lf 137999447425056) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 647215) (lf 94567329103916) (lf 7010591495007622332442) (lf 647215)) (node (lf 1351106279510458404) (lf 8634058105779951190060) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8043708269824413548682) (lf 1008922873220038740) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974899) (lf 1103486374658949176) (lf 974899) (lf 974899))) (node (node (lf 7822230220957683957892) (lf 1035913683047612444) (lf 11006574628) (lf 7822230220957683957892)) (node (lf 1387139475112869924) (lf 8264979114614571089974) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 135254830145746) (lf 126452293894246) (lf 135254830145746) (lf 135254830145746)) (node (lf 925793) (lf 87970057289736) (lf 925793) (lf 925793))) (node (node (lf 88521223397525) (lf 954857684640038952) (lf 127555160834096) (lf 88521223397525)) (node (lf 1414164371814629418) (lf 954865383637680186) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1843297) (lf 1103489670777962516) (lf 1843297) (lf 1843297)) (node (lf 3522857) (lf 7231862344203410636812) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11074117765) (lf 3539301) (lf 6789140491931134230550) (lf 11074117765)) (node (lf 30239321546787) (lf 119855223881768) (lf 30239321546787) (lf 30239321546787)) (node (lf 117111747289221) (lf 918844283200045128) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108541542600) (lf 137999715860516) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1187857) (lf 112159514787904) (lf 6789140497428692369440) (lf 1187857)) (node (lf 7449485359) (lf 8412535051706494795828) (lf 7449485359) (lf 7449485359)) (node (lf 990904631520952460) (lf 981902374564741206) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056371) (lf 134702925807678) (lf 2056371) (lf 2056371))) (node (node (lf 7896026205551422750854) (lf 810733703289798684) (lf 8560118003799113007142) (lf 7896026205551422750854)) (node (lf 1499191) (lf 100063611715638) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987498056) (lf 1130500272620437512) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3178761) (lf 1071931485487185928) (lf 3178761) (lf 3178761))) (node (node (lf 2214846491) (lf 1008905279020367912) (lf 999900278654959672) (lf 2214846491)) (node (lf 851282596235411612) (lf 8634112156672061128762) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15772475619) (lf 1130500273559961622) (lf 15772475619) (lf 15772475619)) (node (lf 3375413) (lf 8560081960708442816524) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13490069641) (lf 3424627) (lf 101165136543766) (lf 13490069641)) (node (lf 26940786663461) (lf 8456699944) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 1008916275747618888) (lf 1646665) (lf 1646665)) (node (lf 69826572574827) (lf 134701315194918) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1812111379) (lf 1008922874092453972) (lf 10738139168) (lf 1812111379)) (node (lf 35737416605737) (lf 7822320306140008218676) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704933395) (lf 1080981566769725526) (lf 5704933395) (lf 5704933395)) (node (lf 7986798647) (lf 2056280) (lf 7986798647) (lf 7986798647))) (node (node (lf 101165808386184) (lf 85769960554524) (lf 1044931877552914474) (lf 101165808386184)) (node (lf 101717107859607) (lf 981884782781349942) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 1130493675819008012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178773) (lf 107761266884616) (lf 3178773) (lf 3178773))) (node (node (lf 12819095703) (lf 100063611633704) (lf 1044939574134636606) (lf 12819095703)) (node (lf 105015844192414) (lf 1080973869248479296) (lf 105015844192414) (lf 105015844192414)) (node (lf 128108474179749) (lf 1103469879971020826) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506491) (lf 127552744914956) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548899) (lf 3244363) (lf 720657310145576980) (lf 548899)) (node (lf 2886000675) (lf 918844280247222312) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 1026938369496236096) (lf 15235326147) (lf 15235326147)) (node (lf 1108013067185963174) (lf 1130494776672829472) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 112711552966797) (lf 100064886702120) (lf 7010483408616565243930) (lf 112711552966797)) (node (lf 89464347826474012186542088) (lf 954857684640202796) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 58829979607107) (lf 1080976068808933452) (lf 58829979607107) (lf 58829979607107)) (node (lf 1080995317645164718) (lf 138004682096682) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12147925139) (lf 126453166309478) (lf 7453313358275015016484) (lf 12147925139)) (node (lf 12282405043) (lf 1026919679543509044) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 1080987063925211232) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8523735135) (lf 76974940848136) (lf 8523735135) (lf 8523735135))) (node (node (lf 8043618172539944263818) (lf 1008892086894460956) (lf 8781478938181588418608) (lf 8043618172539944263818)) (node (lf 66524279136297) (lf 1080966172667019322) (lf 66524279136297) (lf 66524279136297)) (node (lf 123710025195735) (lf 1103469879568367636) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178785) (lf 693631314334793740) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 130851816718356) (lf 1409359877)) (node (lf 125906229436579) (lf 1035944469373550632) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111478853827) (lf 1080989262411497536) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500738633) (lf 1103473179177041956) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433745) (lf 98965375664180) (lf 104463939911706) (lf 1433745)) (node (lf 97318390243469) (lf 1008900882584829996) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058124478159274122) (lf 8634112170965712289876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1666396739890462770) (lf 16443179064) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1252047977422446610) (lf 6641602571436743295004) (lf 828753594659717158) (lf 1252047977422446610)) (node (lf 101716973740197) (lf 837769594302578742) (lf 101716973740197) (lf 101716973740197)) (node (lf 135254830145686) (lf 131949852033136) (lf 135254830145686) (lf 135254830145686)) (node (lf 3187075) (lf 738665111585325064) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230805) (lf 1026915279751708712) (lf 1071953475720118320) (lf 121506572230805)) (node (lf 105015911276699) (lf 8855401027962940342330) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709958095008) (lf 134700107235348) (lf 123709958095008) (lf 123709958095008)) (node (lf 3260715) (lf 7010510422517748121612) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221798021) (lf 3457383) (lf 7453232285785140805654) (lf 13221798021)) (node (lf 10847144907794660253730) (lf 1035953265466703912) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 7822338331541218279556) (lf 8634031099575349706824) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030076604459) (lf 134701314818086) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731785) (lf 125353654517824) (lf 6789194540624220913696) (lf 2214731785)) (node (lf 4228243495) (lf 900818886352961588) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 8855446079352376918102) (lf 6375989323) (lf 6375989323)) (node (lf 9224480056518695862450) (lf 1130534361105285182) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805764233) (lf 819740902544556060) (lf 107763280150566) (lf 10805764233)) (node (lf 34638307680295) (lf 900819989085880374) (lf 34638307680295) (lf 34638307680295)) (node (lf 1558297154224275482) (lf 1130511267736879112) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293449) (lf 96766150443016) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 1080962874132037672) (lf 8781695115361749106744) (lf 4228112411)) (node (lf 69823350956087) (lf 1053944575440011322) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772442787) (lf 1103489670912180246) (lf 15772442787) (lf 15772442787)) (node (lf 3506485) (lf 828739303156154380) (lf 3506485) (lf 3506485)))) (node (node (node (lf 221195) (lf 3408249) (lf 104463671476246) (lf 221195)) (node (lf 31339370061863) (lf 8633886968994110799916) (lf 31339370061863) (lf 31339370061863)) (node (lf 7047159881) (lf 1026930674257133640) (lf 7047159881) (lf 7047159881)) (node (lf 69826438324327) (lf 1130534359494672422) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10403094675) (lf 116557561659476) (lf 999887084515426336) (lf 10403094675)) (node (lf 62126769446953) (lf 918833288083767348) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916739) (lf 1026940569861783642) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 16846225512) (lf 16577650871) (lf 16577650871))) (node (node (lf 50031738724379) (lf 900805695434719260) (lf 101160975794218) (lf 50031738724379)) (node (lf 105015642742935) (lf 1026920779055136822) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853149) (lf 1103478675124649996) (lf 14832853149) (lf 14832853149)) (node (lf 3326229) (lf 127552476479496) (lf 3326229) (lf 3326229))) (node (node (lf 1318945) (lf 981886979388424232) (lf 122058944790596) (lf 1318945)) (node (lf 35738356228145) (lf 963882476215304256) (lf 35738356228145) (lf 35738356228145)) (node (lf 1099005867796758692) (lf 1130494776270176282) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3309887) (lf 6051207677487115059220) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 96766955749396) (lf 1335429)) (node (lf 12013854883) (lf 1035937872303685672) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 117656200593472) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 1130504672277626912) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7527046286980976582794) (lf 117656804573224) (lf 8191075029336124031002) (lf 7527046286980976582794)) (node (lf 90068884478223274941366282) (lf 1026915279751872556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416455883) (lf 8634040113371674230868) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192074417) (lf 1130514568956166192) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10537312389) (lf 9329164408) (lf 8560118002699601379364) (lf 10537312389)) (node (lf 12550856883) (lf 1080962874669400116) (lf 12550856883) (lf 12550856883)) (node (lf 1098999269653250196) (lf 1035953266674679908) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 14093884494345342271550) (lf 6051207670890045292552) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 18143888236565) (lf 1053928082765594652) (lf 8191210149419573297200) (lf 18143888236565)) (node (lf 66524816023593) (lf 8265042167208377647162) (lf 66524816023593) (lf 66524816023593)) (node (lf 123710025162911) (lf 1103473178103300116) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293473) (lf 7010483400919983849484) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4630618117) (lf 3277151) (lf 7010456384819777716246) (lf 4630618117)) (node (lf 125906229436549) (lf 1008923970718318632) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182403) (lf 126451891093568) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642281) (lf 1103478676735262756) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1695883) (lf 100064887291958) (lf 111061009776666) (lf 1695883)) (node (lf 96768634421388) (lf 1035922480349102124) (lf 96768634421388) (lf 96768634421388)) (node (lf 1495237412451287052) (lf 8855491114249139077204) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007251) (lf 1130525564609478712) (lf 2007251) (lf 2007251))) (node (node (lf 10671546515) (lf 7822194192156302082076) (lf 792724799788285990) (lf 10671546515)) (node (lf 103916265447573) (lf 954863182198341686) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426882133) (lf 1130488177992351752) (lf 66526426882133) (lf 66526426882133)) (node (lf 3252619) (lf 7453232278088559411208) (lf 3252619) (lf 3252619))) (node (node (lf 121506840682637) (lf 94566456066088) (lf 104465953177656) (lf 121506840682637)) (node (lf 1126003273486450842) (lf 8486484160886587736122) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1859683) (lf 1130488178931875862) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 855760899175432204) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122313) (lf 3441003) (lf 1071939182068580374) (lf 1122313)) (node (lf 100617059360931) (lf 1053968763756265512) (lf 100617059360931) (lf 100617059360931)) (node (lf 8412670172896167501956) (lf 8265105225299742343240) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1630361895557480490) (lf 1103483074916057126) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10805715085) (lf 9329115200) (lf 7010591498306157215776) (lf 10805715085)) (node (lf 12819243183) (lf 981883680853590068) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 8855464093750886432854) (lf 7449862223) (lf 7449862223)) (node (lf 8523817079) (lf 16443326538) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416458901) (lf 837755301054070812) (lf 909818390100131878) (lf 12416458901)) (node (lf 93696104730989123407855638) (lf 8265096208204882935862) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 1130525561388253192) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260685) (lf 7010591485112017682440) (lf 3260685) (lf 3260685))) (node (node (lf 6375858207) (lf 100059853537320) (lf 8781532989073698357310) (lf 6375858207)) (node (lf 96111964126363120197550110) (lf 102263038083130) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1603338648727339076) (lf 16845553686) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3424567) (lf 104463000387596) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1269899) (lf 3539321) (lf 882787996242837526) (lf 1269899)) (node (lf 57728185999399) (lf 819749694476828716) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166948361) (lf 1053952272021405768) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438291535) (lf 138001057775658) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013723795) (lf 1008923973604081750) (lf 7010510435711887654948) (lf 12013723795)) (node (lf 91882494649641645491159056) (lf 954862085102796852) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14430134419) (lf 1053962167626055770) (lf 14430134419) (lf 14430134419)) (node (lf 8120901689) (lf 134705744511064) (lf 8120901689) (lf 8120901689))) (node (node (lf 85232590831888008332066826) (lf 7896161312436369653788) (lf 1071961172301299754) (lf 85232590831888008332066826)) (node (lf 7010591510958326464662) (lf 1053942376416755766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832804045) (lf 1130511268005314572) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 7010429357724455305228) (lf 3277079) (lf 3277079))) (node (node (lf 10625756967207516225552) (lf 109955995140136) (lf 13556711498) (lf 10625756967207516225552)) (node (lf 4362592305) (lf 112158239719488) (lf 4362592305) (lf 4362592305)) (node (lf 7449927719) (lf 1130507970409906202) (lf 7449927719) (lf 7449927719)) (node (lf 3547567) (lf 6125012668180596998164) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 693635712381304852) (lf 286725)) (node (lf 15100813469) (lf 123151745286184) (lf 14898937944) (lf 15100813469)) (node (lf 11806208975238511067168) (lf 1026937269984591936) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 131407277777063) (lf 16845586458) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 130851950936086) (lf 81000833945388945089052676)) (node (lf 31338833158153) (lf 7527109346167288709164) (lf 31338833158153) (lf 31338833158153)) (node (lf 127556839309448) (lf 8265105227498765598796) (lf 127556839309448) (lf 127556839309448)) (node (lf 132507192090799) (lf 2056234) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1220629) (lf 119856096542810) (lf 90165859401764) (lf 1220629)) (node (lf 1080961229026328720) (lf 963869284760207412) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48933972254741) (lf 8486529217773582450784) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 1130534363923857512) (lf 2056379) (lf 2056379))) (node (node (lf 120409073885339) (lf 8265105201110486532124) (lf 15972810794) (lf 120409073885339)) (node (lf 9076653868811560468630) (lf 954865381221597242) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701915) (lf 1130525561656688652) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 6051225687487578062860) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335435) (lf 3490133) (lf 828743701202665492) (lf 1335435)) (node (lf 55528357437477) (lf 1026932871938015272) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042054213) (lf 119855223881792) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243881) (lf 16442982432) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 253963) (lf 9329115176) (lf 84668301262874) (lf 253963)) (node (lf 26941055131661) (lf 918828890037256236) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206509461699) (lf 8412724220483030745172) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175136944) (lf 1130525564072607792) (lf 16175136944) (lf 16175136944))) (node (node (lf 14295670933) (lf 900805692213231644) (lf 107763145932836) (lf 14295670933)) (node (lf 6863008549520194945170) (lf 7822257256844736544822) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6376054807) (lf 125352782266468) (lf 6376054807) (lf 6376054807)) (node (lf 991345) (lf 7010456377123196321800) (lf 991345) (lf 991345))) (node (node (lf 1279039888305635340) (lf 819749693805658152) (lf 111062486171696) (lf 1279039888305635340)) (node (lf 1531963) (lf 8043699252721969889338) (lf 1531963) (lf 1531963)) (node (lf 1008928926708908190) (lf 1103483073708097556) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260711) (lf 6493992581253686394892) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3424613) (lf 8191075027137100775446) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 1035947767908483112) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 131949449314368) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789404873) (lf 16443015204) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1695903) (lf 1053944576715079738) (lf 130852219371546) (lf 1695903)) (node (lf 3288719403) (lf 819754092523339828) (lf 3288719403) (lf 3288719403)) (node (lf 120960038027460) (lf 116556689244244) (lf 120960038027460) (lf 120960038027460)) (node (lf 2023603) (lf 1130514569895690302) (lf 2023603) (lf 2023603))) (node (node (lf 14429905047) (lf 810733699129049116) (lf 101166210285606) (lf 14429905047)) (node (lf 9002839869819446395028) (lf 1035927976698970166) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769429) (lf 1130494775062216712) (lf 66526963769429) (lf 66526963769429)) (node (lf 3514795) (lf 792708304429465608) (lf 3514795) (lf 3514795))) (node (node (lf 8117414155484147122316) (lf 954862082686615592) (lf 122058139484216) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 1008908579568877626) (lf 12685058221) (lf 12685058221)) (node (lf 15772459235) (lf 1103473178237517846) (lf 15772459235) (lf 15772459235)) (node (lf 3244337) (lf 7231916387398939181068) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1188989886728839172) (lf 3482023) (lf 8781442895090918227990) (lf 1188989886728839172)) (node (lf 1035927981061849222) (lf 128650914381864) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1468229559387750466) (lf 981894677983346760) (lf 1468229559387750466) (lf 1468229559387750466)) (node (lf 137454725906634) (lf 1130514568285077542) (lf 137454725906634) (lf 137454725906634))) (node (node (lf 792721505079361672) (lf 109960491892808) (lf 8191210140623480274976) (lf 792721505079361672)) (node (lf 1071961176731410598) (lf 1080962874132135988) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1728595) (lf 8855491115348650704982) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 1130531063375659082) (lf 8523800663) (lf 8523800663))) (node (node (lf 101165808402580) (lf 1026906483658850332) (lf 855780690384781354) (lf 101165808402580)) (node (lf 105015777091751) (lf 963870383869182006) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956933029675162) (lf 1130488178260787212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260687) (lf 8781478916191355863048) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 1008906378532012072) (lf 127556100358206) (lf 10671579287)) (node (lf 105015911309471) (lf 1008916274136809536) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108474425541) (lf 1103509462121775126) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391803) (lf 8560199054298754662412) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 7010483405318030360596) (lf 548875)) (node (lf 1335331) (lf 131948912050216) (lf 130857453863016) (lf 1335331)) (node (lf 614467) (lf 116556688949312) (lf 614467) (lf 614467)) (node (lf 1108016365787996386) (lf 1130534358689366042) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 95118293082253) (lf 85771236130844) (lf 6051252716781923729434) (lf 95118293082253)) (node (lf 57727649128457) (lf 837764097147093036) (lf 57727649128457) (lf 57727649128457)) (node (lf 58829040083011) (lf 1026932873280389196) (lf 58829040083011) (lf 58829040083011)) (node (lf 1080995317913796814) (lf 134705744511018) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10182981059645083369476) (lf 123154631475296) (lf 792723700276658212) (lf 10182981059645083369476)) (node (lf 3691421747) (lf 1008905281033994292) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522401300) (lf 8855473106447699329120) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007229) (lf 6051162634893771505672) (lf 2007229) (lf 2007229))) (node (node (lf 120409073868947) (lf 981870488727535644) (lf 101166881374256) (lf 120409073868947)) (node (lf 66524279136309) (lf 1026922976333267002) (lf 66524279136309) (lf 66524279136309)) (node (lf 105784551419033653416149022) (lf 1130485979774369812) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391773) (lf 7010456379322219577356) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597603) (lf 3342681) (lf 111060607123476) (lf 1597603)) (node (lf 88255274414891845003001860) (lf 963886874261880872) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 123153356161088) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642341) (lf 1130525562998865952) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9961593105864873607178) (lf 819754097556504628) (lf 101165404979226) (lf 9961593105864873607178)) (node (lf 1351104630041640972) (lf 981879284820557868) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8634004080183119200394) (lf 8486529211176512684116) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 811091) (lf 1130507972423172152) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 1080949679992406044) (lf 122056797306916) (lf 1237015)) (node (lf 1387139475112869908) (lf 8412553067204515938358) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122060220809366) (lf 1080992561483350122) (lf 122060220809366) (lf 122060220809366)) (node (lf 925761) (lf 720650713075810312) (lf 925761) (lf 925761))) (node (node (lf 88521223397517) (lf 963864884028997672) (lf 130853695766576) (lf 88521223397517)) (node (lf 1414164371814629402) (lf 954865384040333370) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690018337) (lf 1130514567077117972) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 738667310608580620) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3359079) (lf 7010501420816051503126) (lf 13221601413)) (node (lf 30239724216359) (lf 1026943867054456872) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840311429) (lf 7896161336625625464904) (lf 125907840311429) (lf 125907840311429)) (node (lf 131957033582792) (lf 1130525563267301412) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1140957193) (lf 116557561364544) (lf 747685504979615776) (lf 1140957193)) (node (lf 3154468903) (lf 819754096281436212) (lf 3154468903) (lf 3154468903)) (node (lf 120960037978252) (lf 981902374967394390) (lf 120960037978252) (lf 120960037978252)) (node (lf 1859795) (lf 138001460691006) (lf 1859795) (lf 1859795))) (node (node (lf 10805764245) (lf 6863008536317934354460) (lf 8781478932684030279718) (lf 10805764245)) (node (lf 34638441930791) (lf 100064014368822) (lf 34638441930791) (lf 34638441930791)) (node (lf 1794139) (lf 1103483072902791176) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 6789194527430081380360) (lf 3211529) (lf 3211529))) (node (node (lf 2214846487) (lf 1026919677798285352) (lf 1044936275599753272) (lf 2214846487)) (node (lf 1564735) (lf 8855473085556978401338) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 1103483073842315286) (lf 15504007363) (lf 15504007363)) (node (lf 3391797) (lf 7010591487311040937996) (lf 3391797) (lf 3391797)))) (node (node (node (lf 900799099506311300) (lf 3506547) (lf 828744800714293270) (lf 900799099506311300)) (node (lf 31338833174565) (lf 6715425585324827770924) (lf 31338833174565) (lf 31338833174565)) (node (lf 5973286981) (lf 1008916276150272072) (lf 5973286981) (lf 5973286981)) (node (lf 62129856929871) (lf 137999850078246) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1812127763) (lf 1026937272333533268) (lf 122056528871456) (lf 1812127763)) (node (lf 62125695672361) (lf 8265042163909842763828) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107619411) (lf 117656200872022) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 16443490398) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 85770363207708) (lf 855785088431357994) (lf 1269787)) (node (lf 135802102669479) (lf 1008906380142968886) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305051) (lf 1130494775330652172) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 111059801817096) (lf 3195157) (lf 3195157))) (node (node (lf 14966579351) (lf 100064014286888) (lf 1071961172301512766) (lf 14966579351)) (node (lf 105015844126878) (lf 109959216431168) (lf 105015844126878) (lf 105015844126878)) (node (lf 1099005867797004484) (lf 1130491477735243802) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3211583) (lf 130851279847436) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 9518817198302440800260) (lf 3391821) (lf 738671708655091732) (lf 9518817198302440800260)) (node (lf 11208532131) (lf 954873077803057192) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 1035945568885194816) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365787996326) (lf 137999447048224) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 6346382602072256233604) (lf 9328656424) (lf 7231844337501482516506) (lf 6346382602072256233604)) (node (lf 89464347826477860678565896) (lf 963864884029161516) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99740291179273090748661770) (lf 112158642733132) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1076488969238724782) (lf 1130504673351368752) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14295408787) (lf 128652189565034) (lf 101166076067876) (lf 14295408787)) (node (lf 12550840499) (lf 1035926878395613236) (lf 12550840499) (lf 12550840499)) (node (lf 1098999269653364884) (lf 1080987064327864416) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8523735103) (lf 5682263782215928414216) (lf 8523735103) (lf 8523735103))) (node (node (lf 8043618171440365453450) (lf 1026906485001322524) (lf 7231979457584931782704) (lf 8043618171440365453450)) (node (lf 35737953542185) (lf 102262634971194) (lf 35737953542185) (lf 35737953542185)) (node (lf 123710025195727) (lf 1130491477332590612) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211553) (lf 6051252709085342334988) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 1044916484390453268) (lf 2483101701)) (node (lf 99517413499013) (lf 1080980466318344232) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907571876035) (lf 125352379449408) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500738601) (lf 1130494776941264932) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1695889) (lf 100059853537291) (lf 855768597501820954) (lf 1695889)) (node (lf 103915728511117) (lf 1026915281094344748) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 8855473099850629562452) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 16845832248) (lf 2023669) (lf 2023669))) (node (node (lf 1252047979033059346) (lf 6715389547731715719196) (lf 1071947978161602598) (lf 1252047979033059346)) (node (lf 101716973740181) (lf 837769594705231926) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553951382) (lf 1130480481410842632) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195139) (lf 747672307753074696) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230797) (lf 1035922479140667432) (lf 8781695110963702595632) (lf 121506572230797)) (node (lf 1126004373065261234) (lf 963872582892437562) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123709958095008) (lf 1130525562193559572) (lf 123709958095008) (lf 123709958095008)) (node (lf 3309867) (lf 7231871351402665394188) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122439) (lf 3539303) (lf 747680007421476886) (lf 1122439)) (node (lf 10847144912192706764834) (lf 1080989262411497512) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8412634141899923931268) (lf 954873080219074632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1630363545429098570) (lf 137999849701414) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 3288473609) (lf 128652189450304) (lf 96767761055776) (lf 3288473609)) (node (lf 7449468967) (lf 918833285130879028) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 1008923972329013334) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 16443277380) (lf 2007269) (lf 2007269))) (node (node (lf 12416458903) (lf 837755296893321244) (lf 882796792335859750) (lf 12416458903)) (node (lf 34638307581975) (lf 900819989488533558) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558295504352788506) (lf 1130514566271811592) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178765) (lf 792708307113869320) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 98964099989544) (lf 107764890763326) (lf 6375596059)) (node (lf 34638576148511) (lf 1053944575842664506) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876069) (lf 1130511268676403222) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 8560117989505461846028) (lf 3522869) (lf 3522869)))) (node (node (node (lf 352267) (lf 3449251) (lf 855766398478565398) (lf 352267)) (node (lf 26940786663433) (lf 810742498980167724) (lf 26940786663433) (lf 26940786663433)) (node (lf 5973286921) (lf 1026930674659786824) (lf 5973286921) (lf 5973286921)) (node (lf 61030076833871) (lf 134701985955882) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12013707411) (lf 116557561708628) (lf 1044923081460219936) (lf 12013707411)) (node (lf 91880723694654925561987088) (lf 918833288486420532) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916691) (lf 8634112174264247173210) (lf 14295916691) (lf 14295916691)) (node (lf 135805122822326) (lf 16846274670) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 50031738740763) (lf 900805695837372444) (lf 882809985133166634) (lf 50031738740763)) (node (lf 135802505322663) (lf 8634112154473037873206) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305045) (lf 1130500272888872972) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 6051198665889813790732) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293661) (lf 1080966172666970152) (lf 127556503011396) (lf 53330676293661)) (node (lf 35738356228129) (lf 1026932871938015296) (lf 35738356228129) (lf 35738356228129)) (node (lf 1892455) (lf 137999044395034) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 6493929535256949604372) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 8560081965106489327636) (lf 1597573)) (node (lf 15235080355) (lf 1080973869248479272) (lf 15235080355) (lf 15235080355)) (node (lf 42336097181763) (lf 1035947767908483136) (lf 42336097181763) (lf 42336097181763)) (node (lf 66527500755045) (lf 1103486373048336416) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046286980775231620) (lf 117657073008680) (lf 6789140494130157486106) (lf 7527046286980775231620)) (node (lf 90068884532267570048622602) (lf 1035922479140831276) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129206509478091) (lf 8855401042256591503444) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175186152) (lf 16443113520) (lf 16175186152) (lf 16175186152))) (node (node (lf 12147990677) (lf 774704900767809564) (lf 8781478931584518651940) (lf 12147990677)) (node (lf 12282388643) (lf 98964503199796) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 1035953267077333092) (lf 1761367) (lf 1761367)) (node (lf 1040505) (lf 6124994647185017716744) (lf 1040505) (lf 1040505))) (node (node (lf 18143888236557) (lf 1053928083168247836) (lf 8560145030894435418160) (lf 18143888236557)) (node (lf 11511308769138242404404) (lf 8412616119798322495546) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 122610245099727) (lf 1130494775867523092) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195173) (lf 7231844329804901122060) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 84672461881366) (lf 2483200005)) (node (lf 810742502000967812) (lf 1026938369496236072) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747322053) (lf 126452293746752) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129453998121) (lf 1103483074781839396) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1302663) (lf 102258876825611) (lf 909811793030365210) (lf 1302663)) (node (lf 103365905588364) (lf 1053936879261270060) (lf 103365905588364) (lf 103365905588364)) (node (lf 182524098150412) (lf 1053958869091172436) (lf 182524098150412) (lf 182524098150412)) (node (lf 2007219) (lf 1103509464403476536) (lf 2007219) (lf 2007219))) (node (node (lf 12282159251) (lf 8043555121041219354652) (lf 8560081975002093977638) (lf 12282159251)) (node (lf 101716973625493) (lf 963870381587300406) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348809) (lf 1130491476527284232) (lf 53332287348809) (lf 53332287348809)) (node (lf 3285391) (lf 91268592222216) (lf 3285391) (lf 3285391))) (node (node (lf 6936696433977169445004) (lf 819754091852234792) (lf 855785090176237624) (lf 6936696433977169445004)) (node (lf 1126004372998078618) (lf 8634058113476532584506) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6913040483) (lf 1103469879702585366) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 882782497342308364) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40134926016521) (lf 3457387) (lf 6789194535126662774806) (lf 40134926016521)) (node (lf 127005875298467) (lf 1080990361923141672) (lf 127005875298467) (lf 127005875298467)) (node (lf 6912860233) (lf 8634040106774604464200) (lf 6912860233) (lf 6912860233)) (node (lf 131407411962059) (lf 1130504672680280102) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879456909) (lf 9060728896) (lf 101165807632416) (lf 11879456909)) (node (lf 16040468655) (lf 1008905279020466228) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 1026938370838528086) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 16845979722) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416360585) (lf 900805692213428252) (lf 11140792358) (lf 12416360585)) (node (lf 93696104703966975552176150) (lf 954863184614424630) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610245066955) (lf 1130531058946473992) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293453) (lf 7453313342881852227592) (lf 3293453) (lf 3293453))) (node (node (lf 10805829787) (lf 918834384642424872) (lf 111063425695806) (lf 10805829787)) (node (lf 96114251527134608856825886) (lf 918844280247222336) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1603338648727339044) (lf 134700241453078) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3522871) (lf 855760900920426508) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1663115) (lf 3187075) (lf 111060741341206) (lf 1663115)) (node (lf 57727112241161) (lf 8412535047308448284716) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 1080973869785677896) (lf 128106595131529) (lf 128106595131529)) (node (lf 110621361578709332567638062) (lf 138001460477994) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161207443) (lf 1026938371845161046) (lf 747687704002871332) (lf 14161207443)) (node (lf 132503030849709) (lf 954862085505450036) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 1053962168028708954) (lf 14698569923) (lf 14698569923)) (node (lf 66527500640313) (lf 138004279394392) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85232590957989897477251082) (lf 8265096193911231774748) (lf 107758045659178) (lf 85232590957989897477251082)) (node (lf 9076653869361651925158) (lf 1053942376819408950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803997) (lf 1130514566540247052) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 81373255860236) (lf 3293463) (lf 3293463))) (node (node (lf 10805829789) (lf 112155286831144) (lf 122059347443786) (lf 10805829789)) (node (lf 4362592289) (lf 112158642372672) (lf 4362592289) (lf 4362592289)) (node (lf 108203214782563847118798886) (lf 1103489671180615706) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178821) (lf 6789095454835348815892) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 6051252713483388846100) (lf 548869)) (node (lf 123705863938193) (lf 125351036977192) (lf 15570108504) (lf 123705863938193)) (node (lf 1597507) (lf 1035944469373550656) (lf 1597507) (lf 1597507)) (node (lf 135805324288167) (lf 134700509888538) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 81000834017446539126980612) (lf 819740903416971292) (lf 999881586957287446) (lf 81000834017446539126980612)) (node (lf 57727112224777) (lf 8043618180232095678508) (lf 57727112224777) (lf 57727112224777)) (node (lf 15570903176) (lf 963882478497087564) (lf 15570903176) (lf 15570903176)) (node (lf 132507192058063) (lf 16442392618) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46731190509573) (lf 119856096591962) (lf 1071946878649974820) (lf 46731190509573)) (node (lf 131953275027600) (lf 981883682867068980) (lf 131953275027600) (lf 131953275027600)) (node (lf 1531272257522516036) (lf 8855464099248444571744) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056413) (lf 5460866824533992112136) (lf 2056413) (lf 2056413))) (node (node (lf 102815008776339) (lf 963856090218020892) (lf 130849266401322) (lf 102815008776339)) (node (lf 1515577) (lf 963872580610555962) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 1130531059214909452) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277083) (lf 6125012663782550487052) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597579) (lf 3539285) (lf 7453340371076686266388) (lf 1597579)) (node (lf 55528894308389) (lf 1035940071326973992) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042086981) (lf 1026943867054456896) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755017) (lf 16845635616) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 385055) (lf 819749693805658123) (lf 96767358402586) (lf 385055)) (node (lf 24741897609229) (lf 954857687056285740) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314800843) (lf 8855446078252865290324) (lf 129207314800843) (lf 129207314800843)) (node (lf 974947) (lf 1130531061630828592) (lf 974947) (lf 974947))) (node (node (lf 117110136348821) (lf 963856087935942684) (lf 8191237164420267802660) (lf 117110136348821)) (node (lf 1482805) (lf 7896044233139708969014) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 1053968764695822438) (lf 122609976631447) (lf 122609976631447)) (node (lf 991329) (lf 693629115311538184) (lf 991329) (lf 991329))) (node (node (lf 1279038238836817932) (lf 837764092583575592) (lf 11811881008) (lf 1279038238836817932)) (node (lf 34638576050203) (lf 918836586618650682) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926440472734) (lf 1103486372243030036) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309863) (lf 6789140486433576091660) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3457381) (lf 6125057705276382412822) (lf 13221568645)) (node (lf 1026919682631049348) (lf 1053962166686400552) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125907571875973) (lf 131949851967552) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789388489) (lf 16845668388) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1695919) (lf 102263910498362) (lf 999883785980543002) (lf 1695919)) (node (lf 3288719399) (lf 8043600170231632674868) (lf 3288719399) (lf 3288719399)) (node (lf 112713499443340) (lf 8634058128869695373398) (lf 112713499443340) (lf 112713499443340)) (node (lf 2056419) (lf 16443228222) (lf 2056419) (lf 2056419))) (node (node (lf 118209782145171) (lf 8412526031313100505116) (lf 828753596807315494) (lf 118209782145171)) (node (lf 9002857884217955877012) (lf 1053942375476887606) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426865737) (lf 137997836435464) (lf 66526426865737) (lf 66526426865737)) (node (lf 3547567) (lf 828737101985300488) (lf 3547567) (lf 3547567))) (node (node (lf 8117414157133615890572) (lf 963869282075574312) (lf 127555697705016) (lf 8117414157133615890572)) (node (lf 12685058205) (lf 1026922977675739194) (lf 12685058205) (lf 12685058205)) (node (lf 15369789635) (lf 1130494776001740822) (lf 15369789635) (lf 15369789635)) (node (lf 3260721) (lf 96766418878476) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1188989886728896521) (lf 3359091) (lf 7010591492808599076886) (lf 1188989886728896521)) (node (lf 1035927981531652230) (lf 131949449314344) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1468229559387799624) (lf 981894678385999944) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 1957999) (lf 16443031590) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 112159515148364) (lf 107762877497376) (lf 1204243)) (node (lf 1450033) (lf 98964100087860) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1053959968602800214) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 1130534361910591562) (lf 8523800631) (lf 8523800631))) (node (node (lf 101165137297544) (lf 1035913683047809052) (lf 11811553322) (lf 101165137297544)) (node (lf 105015777091735) (lf 963870384271835190) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956933029609626) (lf 1130491476795719692) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293455) (lf 104462731952136) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 1026920777309929512) (lf 130854635290686) (lf 12819095707)) (node (lf 860289795624386718) (lf 1026930672914726976) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 128108474425509) (lf 1130531059885998102) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440955) (lf 9395961868) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 7231844334202947633172) (lf 286739)) (node (lf 2617548835) (lf 8053588008) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 981902372551442496) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 1103472079396962336) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552868493) (lf 94560953106443) (lf 6125039693076896153626) (lf 112711552868493)) (node (lf 57728185999369) (lf 900814488306450476) (lf 57728185999369) (lf 57728185999369)) (node (lf 58829979623499) (lf 1035940072535146572) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080995317913796782) (lf 138004279394346) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10182981059645553156100) (lf 125353654681700) (lf 7010591500505180471332) (lf 10182981059645553156100)) (node (lf 3959857203) (lf 8855464075059188760628) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 1035951068054077536) (lf 117112149942421) (lf 117112149942421)) (node (lf 1810621) (lf 630578717441228808) (lf 1810621) (lf 1810621))) (node (node (lf 6862900449933387776138) (lf 8412724189696705167388) (lf 828759094365454384) (lf 6862900449933387776138)) (node (lf 35737953558569) (lf 1035930175722225722) (lf 35737953558569) (lf 35737953558569)) (node (lf 105785658228184424395685918) (lf 1103466581033435156) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3440925) (lf 7231817308207136849932) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 9932832788) (lf 7158066364012550996100)) (node (lf 99517413499043) (lf 1008922871206674472) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681115941660810297348) (lf 123153758814272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454227529) (lf 1130531060557086752) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1187979) (lf 98965375156276) (lf 828746999737548826) (lf 1187979)) (node (lf 1351106279510409228) (lf 981879285223211052) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8634058124478226456714) (lf 8855464092651374805076) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 811059) (lf 1103489673193881656) (lf 811059) (lf 811059))) (node (node (lf 47832446984211) (lf 85769960357916) (lf 130852890460196) (lf 47832446984211)) (node (lf 1387137825643986964) (lf 8486340043499488362550) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108007568553951382) (lf 1080992561886003306) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 794689) (lf 6789140484234552836104) (lf 794689) (lf 794689))) (node (node (lf 86322065875085) (lf 981879282806915112) (lf 999895880608448560) (lf 86322065875085)) (node (lf 1414162721943142426) (lf 8043744288718243676218) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025212065) (lf 16442884116) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195179) (lf 8560027917512914272268) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3408231) (lf 7453223278585886048278) (lf 11074183301)) (node (lf 56628540153895) (lf 1035951066443415592) (lf 56628540153895) (lf 56628540153895)) (node (lf 125908377182341) (lf 8265096218100487585864) (lf 125908377182341) (lf 125908377182341)) (node (lf 131957033566408) (lf 1130531060825522212) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 2214731789) (lf 119856096297024) (lf 828750296124833824) (lf 2214731789)) (node (lf 4228243499) (lf 819754096684089396) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 8412724221582542372950) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 1130525565012131902) (lf 1859763) (lf 1859763))) (node (node (lf 10134659209) (lf 819740898383806492) (lf 7453340380972290916390) (lf 10134659209)) (node (lf 34638441930775) (lf 7822320307239519846454) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232909840411) (lf 1130504670667014152) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 7010555456314998652936) (lf 3227913) (lf 3227913))) (node (node (lf 4228128799) (lf 1035926877187244072) (lf 8560289150480558047288) (lf 4228128799)) (node (lf 35738356244535) (lf 1035930176930496570) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 1130504671606538262) (lf 15504007331) (lf 15504007331)) (node (lf 3424565) (lf 7453313345080875483148) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1138699) (lf 3252619) (lf 8191183113528157863958) (lf 1138699)) (node (lf 22542605918217) (lf 810742495222071340) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047028805) (lf 8486529204579442917448) (lf 7047028805) (lf 7047028805)) (node (lf 69826572574823) (lf 1130525563401519142) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5570224147) (lf 1026937272601968724) (lf 127554087092256) (lf 5570224147)) (node (lf 62126769446957) (lf 8412616116499787612212) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430150867) (lf 8855446081551400173658) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 16846143582) (lf 16577781975) (lf 16577781975))) (node (node (lf 32437539397651) (lf 8265042150715703230492) (lf 909828284765110314) (lf 32437539397651)) (node (lf 105015642841255) (lf 1008906380545622070) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832853205) (lf 134699569987596) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 9127526408) (lf 3227925) (lf 3227925))) (node (node (lf 14966841503) (lf 102258876825640) (lf 8781650082664010203198) (lf 14966841503)) (node (lf 105015575691422) (lf 109959619084352) (lf 105015575691422) (lf 105015575691422)) (node (lf 1099005867797004452) (lf 1130493676758532122) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3244351) (lf 999876089399148556) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1138821) (lf 3440973) (lf 9932455956) (lf 1138821)) (node (lf 12013838499) (lf 1008916274136809512) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 1080981565829988416) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 1130500274231050272) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7526974222789667537028) (lf 116557292929064) (lf 87971265249306) (lf 7526974222789667537028)) (node (lf 58827831877675) (lf 981879282807078956) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 8265105231896812109908) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 1130507971886301232) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626131) (lf 131950456012912) (lf 828752497295687716) (lf 99516339626131)) (node (lf 12148170915) (lf 1053941276905127988) (lf 12148170915) (lf 12148170915)) (node (lf 1098995421161226388) (lf 123153759010912) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523604031) (lf 5903624711100845686792) (lf 8523604031) (lf 8523604031))) (node (node (lf 8043618172539877081226) (lf 8634112140179386712092) (lf 104465416306736) (lf 8043618172539877081226)) (node (lf 66524816023605) (lf 102263037624378) (lf 66524816023605) (lf 66524816023605)) (node (lf 123710025195679) (lf 1103472078591655956) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244321) (lf 6125039685380314759180) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 5903651740395191353366) (lf 4630585349)) (node (lf 125906229502117) (lf 116556286296104) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289283) (lf 125352782102592) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139051561) (lf 134701180600356) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1302667) (lf 100064886784054) (lf 8781505947684724785178) (lf 1302667)) (node (lf 103915460010125) (lf 1026915281496997932) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 1035944470581657684) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056437) (lf 134702523154488) (lf 2056437) (lf 2056437))) (node (node (lf 1252047979033116695) (lf 6862963500321660567580) (lf 6789194543922755797030) (lf 1252047979033116695)) (node (lf 99517816152213) (lf 900819985864589366) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 1130484879457419272) (lf 53332287348821) (lf 53332287348821)) (node (lf 3219847) (lf 6494001586253917896712) (lf 3219847) (lf 3219847))) (node (node (lf 88521223348365) (lf 1053936877918584872) (lf 7231979461982978293816) (lf 88521223348365)) (node (lf 9224227824150620029082) (lf 963872583295090746) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101313184) (lf 1103509461987557396) (lf 15101313184) (lf 15101313184)) (node (lf 3326251) (lf 7453232280287582666764) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1237127) (lf 3359083) (lf 792716001010860054) (lf 1237127)) (node (lf 10847144912193109426215) (lf 125352379449384) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 8412670170696942895236) (lf 954873080621727816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1630363545429098538) (lf 1103478676869480486) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288604689) (lf 131948912050187) (lf 792721501253402656) (lf 3288604689)) (node (lf 7449600047) (lf 954862082686713908) (lf 7449600047) (lf 7449600047)) (node (lf 778319) (lf 1008923972731666518) (lf 778319) (lf 778319)) (node (lf 2007253) (lf 16845930564) (lf 2007253) (lf 2007253))) (node (node (lf 12416376969) (lf 8043618171436002656284) (lf 8560172046994641551398) (lf 12416376969)) (node (lf 65425170161703) (lf 918834387595395126) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610379350219) (lf 16442785800) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195149) (lf 8560081958509419560968) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 98964502642728) (lf 882809986475393086) (lf 4228112407)) (node (lf 69823216705591) (lf 1080966173204283450) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139264581) (lf 1130514567211335702) (lf 57731139264581) (lf 57731139264581)) (node (lf 3359031) (lf 7231979437793722482700) (lf 3359031) (lf 3359031)))) (node (node (node (lf 614411) (lf 3473785) (lf 8191210135125922136086) (lf 614411)) (node (lf 57727649128487) (lf 810742499382820908) (lf 57727649128487) (lf 57727649128487)) (node (lf 7047028745) (lf 1035937873511891016) (lf 7047028745) (lf 7047028745)) (node (lf 69826438324303) (lf 138000520839210) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161191059) (lf 981902375571374166) (lf 1071944679627096096) (lf 14161191059)) (node (lf 91882494582086001678942224) (lf 7896161325630509187124) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698602707) (lf 1035947769116541018) (lf 14698602707) (lf 14698602707)) (node (lf 8121032793) (lf 134705073340504) (lf 8121032793) (lf 8121032793))) (node (node (lf 50031738707987) (lf 918820093944234012) (lf 12751192106) (lf 50031738707987)) (node (lf 135802505322647) (lf 1035927977907241014) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305037) (lf 1103483073171226636) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 6124985642184786214924) (lf 3211543) (lf 3211543))) (node (node (lf 10625612834976808796176) (lf 102262634922024) (lf 130855037943876) (lf 10625612834976808796176)) (node (lf 4362592313) (lf 1035940071326974016) (lf 4362592313) (lf 4362592313)) (node (lf 7449944167) (lf 1130500273828397082) (lf 7449944167) (lf 7449944167)) (node (lf 3408193) (lf 82473304375316) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 7010591491709087449108) (lf 1204359)) (node (lf 1017911383462019235) (lf 109959216431144) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 55531042021443) (lf 1053962166686400576) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273498697) (lf 1130507970812559392) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 139275) (lf 123154362794024) (lf 747682206444732442) (lf 139275)) (node (lf 90068884532267569981440010) (lf 94566053576748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410282221763) (lf 963886876543598676) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507124957360) (lf 16845766704) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 14295474325) (lf 810733698323644444) (lf 7231979450987862016036) (lf 14295474325)) (node (lf 12282388627) (lf 837769590544482358) (lf 12282388627) (lf 12282388627)) (node (lf 6376071255) (lf 1053967665184194660) (lf 6376071255) (lf 6376071255)) (node (lf 1040497) (lf 6493929528659879837704) (lf 1040497) (lf 1040497))) (node (node (lf 15944730714125) (lf 1080949680529866780) (lf 8781505959779352690736) (lf 15944730714125)) (node (lf 11511308765289750364200) (lf 8486403096093294919738) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1008928926708973774) (lf 134700106858516) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162407) (lf 87970325725196) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 6789122477532624715798) (lf 4630683653)) (node (lf 1026919682631049378) (lf 1035945568885194792) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907840344261) (lf 1080992560946430016) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500509225) (lf 1130507971080994852) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1433735) (lf 102263910039610) (lf 10335485978) (lf 1433735)) (node (lf 103365704188044) (lf 1080958476622889004) (lf 103365704188044) (lf 103365704188044)) (node (lf 112713566560397) (lf 1053958869493825620) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056439) (lf 1103512762938409016) (lf 2056439) (lf 2056439))) (node (node (lf 14429642899) (lf 8412490002516081475612) (lf 8781442903887011250214) (lf 14429642899)) (node (lf 103915996881045) (lf 981884780365217846) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769431) (lf 1103472077786349576) (lf 66526963769431) (lf 66526963769431)) (node (lf 3318163) (lf 747672310840082440) (lf 3318163) (lf 3318163))) (node (node (lf 8117288054694580748428) (lf 98960341893160) (lf 107764488110136) (lf 8117288054694580748428)) (node (lf 12685107381) (lf 8855419042361449857082) (lf 12685107381) (lf 12685107381)) (node (lf 7181475939) (lf 1130491477466808342) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 909804095509184524) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1188972292932182020) (lf 3539307) (lf 7010555464011580047382) (lf 1188972292932182020)) (node (lf 127005875364007) (lf 126451891093544) (lf 127005875364007) (lf 127005875364007)) (node (lf 6912925769) (lf 963880279473832008) (lf 6912925769) (lf 6912925769)) (node (lf 1126030764498763978) (lf 1103486373450989606) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 10805715081) (lf 8456241163) (lf 828750298272432160) (lf 10805715081)) (node (lf 12819226791) (lf 1026919677798383668) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 8855473100950141190230) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 134703731114058) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458889) (lf 918820090991345692) (lf 1044926379995103270) (lf 12416458889)) (node (lf 93696104730988573316399126) (lf 954863185017077814) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610245066907) (lf 1130534357481406472) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 101164197019656) (lf 3162383) (lf 3162383))) (node (node (lf 10805829783) (lf 954863182198259752) (lf 909831584239665214) (lf 10805829783)) (node (lf 96114251527134608588390430) (lf 954873077803057216) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 13134550210374361710628) (lf 137998776336406) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3211577) (lf 882782498684698636) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1155085) (lf 3219847) (lf 10067050518) (lf 1155085)) (node (lf 31339370061861) (lf 819749698234925100) (lf 31339370061861) (lf 31339370061861)) (node (lf 15570903236) (lf 109959619477576) (lf 15570903236) (lf 15570903236)) (node (lf 110621361578709332299202606) (lf 138001863180330) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12013756563) (lf 1026938372113596502) (lf 828752495148089380) (lf 12013756563)) (node (lf 132503030833297) (lf 8265105214304626065460) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 1080983765390327898) (lf 14698569875) (lf 14698569875)) (node (lf 13872496543862660726840) (lf 1103509466953613406) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 85232590957989897410068490) (lf 8412670146501176623132) (lf 13556596778) (lf 85232590957989897410068490)) (node (lf 9076653869361651925142) (lf 1080963974181027894) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832738461) (lf 16442818572) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 666609716570521612) (lf 3326231) (lf 3326231))) (node (node (lf 123705863954589) (lf 116553870213160) (lf 127556905664586) (lf 123705863954589)) (node (lf 35737953509409) (lf 963886874261880896) (lf 35737953509409) (lf 35737953509409)) (node (lf 131407277777123) (lf 1130511268944838682) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293509) (lf 7010456383720266088468) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155659) (lf 3260743) (lf 6125039689778361270292) (lf 155659)) (node (lf 15100813457) (lf 126450682822696) (lf 15972810840) (lf 15100813457)) (node (lf 565315) (lf 1053958868151468096) (lf 565315) (lf 565315)) (node (lf 131407143526567) (lf 1130525562596212762) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95117487743109) (lf 85771235622940) (lf 1044917583902081046) (lf 95117487743109)) (node (lf 31339370061833) (lf 8633913990591875072044) (lf 31339370061833) (lf 31339370061833)) (node (lf 127556839309448) (lf 981896877006602316) (lf 127556839309448) (lf 127556839309448)) (node (lf 132507192058031) (lf 16845045802) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801187861) (lf 1026943869671735392) (lf 6789194542823244169252) (lf 46732801187861)) (node (lf 131953275011216) (lf 8412724202890844700724) (lf 131953275011216) (lf 131953275011216)) (node (lf 1531272257522515988) (lf 1026943868396666976) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056381) (lf 5682227753418909384712) (lf 2056381) (lf 2056381))) (node (node (lf 120407194820755) (lf 963856090620674076) (lf 7010591507102250238000) (lf 120407194820755)) (node (lf 35737953558581) (lf 981886979388473402) (lf 35737953558581) (lf 35737953558581)) (node (lf 69825364451415) (lf 1130534357749841932) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293467) (lf 693631311247785996) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335443) (lf 3178841) (lf 104463537258516) (lf 1335443)) (node (lf 55528894341157) (lf 112158239719464) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412128261) (lf 1053965465221333056) (lf 46734412128261) (lf 46734412128261)) (node (lf 66527500754985) (lf 134700912541728) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647199) (lf 94567328645164) (lf 8560081968405024210970) (lf 647199)) (node (lf 26941055082509) (lf 954857687458938924) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314768067) (lf 1008922872817385556) (lf 129207314768067) (lf 129207314768067)) (node (lf 974931) (lf 1130534360165761072) (lf 974931) (lf 974931))) (node (node (lf 117110136283269) (lf 1026906483658653724) (lf 111061680865316) (lf 117110136283269)) (node (lf 31339638464533) (lf 8043618185729653817398) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068439) (lf 1080990362460094566) (lf 135804653068439) (lf 135804653068439)) (node (lf 991297) (lf 6789122469836043321352) (lf 991297) (lf 991297))) (node (node (lf 1279039888305586188) (lf 94562295316520) (lf 122057602613296) (lf 1279039888305586188)) (node (lf 32439015923739) (lf 918836587021303866) (lf 32439015923739) (lf 32439015923739)) (node (lf 1004422578034032798) (lf 1130507970007253012) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3408169) (lf 7010501415318493364236) (lf 3408169) (lf 3408169)))) (node (node (node (lf 10000375941) (lf 3506533) (lf 6493992586751244533782) (lf 10000375941)) (node (lf 1368103) (lf 119854821228584) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 8456699968) (lf 125908377247941) (lf 125908377247941)) (node (lf 131957033582820) (lf 134701180977188) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7600842271574581133446) (lf 102263910547514) (lf 1044919782925336602) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 8264961099116549947444) (lf 4228259887) (lf 4228259887)) (node (lf 120960038027404) (lf 8855419057754612645974) (lf 120960038027404) (lf 120960038027404)) (node (lf 2056403) (lf 16845881406) (lf 2056403) (lf 2056403))) (node (node (lf 118209782210711) (lf 810733702887145500) (lf 8191183122324250886182) (lf 118209782210711)) (node (lf 9002857885867424645268) (lf 1080963973643763766) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526963769417) (lf 1103478674856214536) (lf 66526963769417) (lf 66526963769417)) (node (lf 3383707) (lf 74772696612872) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 981883680853491752) (lf 130854232637496) (lf 1302559)) (node (lf 12684992669) (lf 1026922978078392378) (lf 12684992669) (lf 12684992669)) (node (lf 15369789603) (lf 137998775959574) (lf 15369789603) (lf 15369789603)) (node (lf 3309873) (lf 792710506137124876) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13490004101) (lf 3391859) (lf 7453313350578433622038) (lf 13490004101)) (node (lf 8486322024707295297670) (lf 131949851967528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1468229559387799618) (lf 8412724213885960978504) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 62129856929895) (lf 16845684774) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1543675923) (lf 963886877818667092) (lf 111061412429856) (lf 1543675923)) (node (lf 35737416622121) (lf 98964502741044) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107603027) (lf 1080981566367072342) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 2007128) (lf 7986798679) (lf 7986798679))) (node (node (lf 101165808402568) (lf 1053928081825726492) (lf 96762929217578) (lf 101165808402568)) (node (lf 135802505339063) (lf 981884782378696758) (lf 135802505339063) (lf 135802505339063)) (node (lf 9224362949183415074970) (lf 1103472078054785036) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326223) (lf 855758701897170952) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 1035927976698888232) (lf 999903577189843006) (lf 14966579355)) (node (lf 105015844192430) (lf 1035937872303685696) (lf 105015844192430) (lf 105015844192430)) (node (lf 125909316706469) (lf 1130534358420930582) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473723) (lf 122055186694156) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548883) (lf 3195211) (lf 87970862596116) (lf 548883)) (node (lf 2885984291) (lf 8456241192) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 1008923970718318656) (lf 14161584323) (lf 14161584323)) (node (lf 1071984270166999206) (lf 1130493677161185312) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 112711552835717) (lf 98965375057960) (lf 6789122479731647971354) (lf 112711552835717)) (node (lf 89464347826477860678582308) (lf 918828887084367916) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 58829979639883) (lf 1053954471044661324) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317913600174) (lf 134706147213354) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10537312403) (lf 126452897874022) (lf 7231952429390097743908) (lf 10537312403)) (node (lf 3959873587) (lf 1026919679140855860) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 8855491120846208843872) (lf 121510330671253) (lf 121510330671253)) (node (lf 137455329837244) (lf 6789032397843495747592) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 8043492070650799079562) (lf 1008892086491807772) (lf 8560118009296671146032) (lf 8043492070650799079562)) (node (lf 66524816023607) (lf 1053944574500143162) (lf 66524816023607) (lf 66524816023607)) (node (lf 105785658223678075989245982) (lf 1130488178797658132) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3490077) (lf 84671790792716) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3391835) (lf 127553281785876) (lf 872488965)) (node (lf 125905692565667) (lf 1026937269984591912) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713432342723) (lf 1035953265466703936) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129454227497) (lf 1130534359092019232) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1302673) (lf 98965375615028) (lf 7453340374375221149722) (lf 1302673)) (node (lf 103915728511141) (lf 8412724198492798189612) (lf 103915728511141) (lf 103915728511141)) (node (lf 8634058123378647646346) (lf 1026937271326900308) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 679987) (lf 1130514569493037112) (lf 679987) (lf 679987))) (node (node (lf 1252030385236402194) (lf 85770363011100) (lf 792724797103882278) (lf 1252030385236402194)) (node (lf 1387139475112755220) (lf 8633913996089433210934) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 135254360342678) (lf 128651317149802) (lf 135254360342678) (lf 135254360342678)) (node (lf 3162371) (lf 90169080578056) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186389) (lf 1008900880973791272) (lf 1044931877553242160) (lf 103914386186389)) (node (lf 103916399648923) (lf 8265105217603160948794) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101313244) (lf 16845537300) (lf 15101313244) (lf 15101313244)) (node (lf 3244331) (lf 747674506776330252) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3424615) (lf 6494001593950499291158) (lf 13221666949)) (node (lf 10846928735012546469922) (lf 123153356161064) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 8412670172896167502018) (lf 8412670170690432434248) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925227) (lf 1130534359360454692) (lf 1925227) (lf 1925227))) (node (node (lf 3288473613) (lf 123154631229504) (lf 10737762336) (lf 3288473613)) (node (lf 7449468971) (lf 837768491032854580) (lf 7449468971) (lf 7449468971)) (node (lf 647243) (lf 8634085150467459645526) (lf 647243) (lf 647243)) (node (lf 1728691) (lf 1130531062570352702) (lf 1728691) (lf 1728691))) (node (node (lf 12416376981) (lf 819740902141902876) (lf 855775194571587622) (lf 12416376981)) (node (lf 31339772698647) (lf 8265042165009354391606) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558297154224275530) (lf 1130507969201946632) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260681) (lf 7453277314084833198088) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 1053941275965161512) (lf 8781650079365475319864) (lf 2080595991)) (node (lf 69823350956091) (lf 1035930177333149754) (lf 69823350956091) (lf 69823350956091)) (node (lf 15772442819) (lf 1130507970141470742) (lf 15772442819) (lf 15772442819)) (node (lf 3473717) (lf 101164465455116) (lf 3473717) (lf 3473717)))) (node (node (node (lf 106507) (lf 3375481) (lf 7453340372176197894166) (lf 106507)) (node (lf 57727112241189) (lf 8264952087519248678956) (lf 57727112241189) (lf 57727112241189)) (node (lf 4899512329) (lf 8855464086054305038408) (lf 4899512329) (lf 4899512329)) (node (lf 69826572574799) (lf 1130531060959739942) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10134659219) (lf 116557293224020) (lf 130852622024736) (lf 10134659219)) (node (lf 35737416572945) (lf 900818889574252596) (lf 35737416572945) (lf 35737416572945)) (node (lf 14698586323) (lf 1008926171352268890) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 16443572328) (lf 16577781943) (lf 16577781943))) (node (node (lf 50029725442067) (lf 8412616103305648078876) (lf 12348489770) (lf 50029725442067)) (node (lf 100617327796375) (lf 1026920778652483638) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853197) (lf 137998104870924) (lf 14832853197) (lf 14832853197)) (node (lf 3277077) (lf 122054918258696) (lf 3277077) (lf 3277077))) (node (node (lf 8191210140627843104918) (lf 954865381221548072) (lf 13154058308) (lf 8191210140627843104918)) (node (lf 860289795624386718) (lf 954875276826345536) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1099004218327990436) (lf 1103473178505953306) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277119) (lf 1044912086343942156) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 7010555462912068419604) (lf 1204357)) (node (lf 15235063971) (lf 1026930672914726952) (lf 15235063971) (lf 15235063971)) (node (lf 1017928978064244931) (lf 117655797940288) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1908841) (lf 1103483074513403936) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 116557561364520) (lf 720660608680460314) (lf 7527046280383705464964)) (node (lf 90067113590792198824411146) (lf 1008900880973955116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113813212455107) (lf 8412679184486756958292) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856913457) (lf 1130511270421233712) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136283283) (lf 9060728952) (lf 8191183121224739258404) (lf 117110136283283)) (node (lf 12148170899) (lf 1053941277307781172) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 8855473108646722584676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438225983) (lf 6789068426640514777096) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1286173) (lf 1035913684256079900) (lf 855780692129726512) (lf 1286173)) (node (lf 66524279119913) (lf 7896107285733515526202) (lf 66524279119913) (lf 66524279119913)) (node (lf 123710025162959) (lf 1130493676355878932) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277089) (lf 6789122472035066576908) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409392645) (lf 3244383) (lf 6493947550754970746902) (lf 1409392645)) (node (lf 125905692565637) (lf 116556688949288) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311491) (lf 1053968763756265536) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642313) (lf 137999715483684) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1433739) (lf 100064887242806) (lf 107762474844186) (lf 1433739)) (node (lf 103365905588388) (lf 8855473077860397006892) (lf 103365905588388) (lf 103365905588388)) (node (lf 182524098199564) (lf 1035944470984310868) (lf 182524098199564) (lf 182524098199564)) (node (lf 2007267) (lf 1103503966845255736) (lf 2007267) (lf 2007267))) (node (node (lf 10256777044239291965458) (lf 774704902110019612) (lf 7453277330577507614758) (lf 10256777044239291965458)) (node (lf 103916265447589) (lf 918834384642506806) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106603593) (lf 1130485978969063432) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227907) (lf 6789149491433807593480) (lf 3227907) (lf 3227907))) (node (node (lf 103914654638221) (lf 94566053412904) (lf 7453340390867895566392) (lf 103914654638221)) (node (lf 1126004373065261210) (lf 8265123232001670463546) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 15101296800) (lf 1130534358286712852) (lf 15101296800) (lf 15101296800)) (node (lf 3375405) (lf 747674509863337996) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1368199) (lf 3391851) (lf 10066673686) (lf 1368199)) (node (lf 10847144912193109418018) (lf 125352782102568) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412670172895966150788) (lf 8043744296414825070664) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630363545428901930) (lf 1130500274633703462) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 9731940489) (lf 9060679744) (lf 8191147090228696973344) (lf 9731940489)) (node (lf 11879702695) (lf 963869282075672628) (lf 11879702695) (lf 11879702695)) (node (lf 909391) (lf 8486529212276024311894) (lf 909391) (lf 909391)) (node (lf 2007221) (lf 1130525565414785092) (lf 2007221) (lf 2007221))) (node (node (lf 10805747849) (lf 837755300651417628) (lf 111061815083046) (lf 10805747849)) (node (lf 93696104730989123407855654) (lf 918834387998048310) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610379350171) (lf 16845438984) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244301) (lf 8781442887394336833544) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 837769590141796392) (lf 8560172060188781084734) (lf 6375596055)) (node (lf 69823216705567) (lf 1080966173606936634) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731139018789) (lf 16442900502) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408183) (lf 7453340366678639755276) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1155211) (lf 3506553) (lf 107762206408726) (lf 1155211)) (node (lf 31338833174537) (lf 6863008545114027376684) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745221) (lf 1035937873914544200) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438324271) (lf 134702522892330) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10403111059) (lf 1008923970718318603) (lf 6789149506826970382372) (lf 10403111059)) (node (lf 91882494649641645491191824) (lf 8265096207105371308084) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430134467) (lf 1035947769519194202) (lf 14430134467) (lf 14430134467)) (node (lf 8121032761) (lf 138003608223832) (lf 8121032761) (lf 8121032761))) (node (node (lf 85231410240267290920763402) (lf 918820094346887196) (lf 104459510726698) (lf 85231410240267290920763402)) (node (lf 135801968320663) (lf 1035927978309894198) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101304989) (lf 1130507969470382092) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 6789068428839538032652) (lf 3227927) (lf 3227927))) (node (node (lf 10625756950164884652048) (lf 102263037575208) (lf 999906875724726340) (lf 10625756950164884652048)) (node (lf 35738356162593) (lf 1080976068271767616) (lf 35738356162593) (lf 35738356162593)) (node (lf 7047274535) (lf 1130504671874973722) (lf 7047274535) (lf 7047274535)) (node (lf 3522881) (lf 6051225691885624573972) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 7453313349478921994260) (lf 1597575)) (node (lf 1351717) (lf 109959619084328) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 1080983764853276736) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273498665) (lf 1130511269347491872) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 253969) (lf 125353654517800) (lf 855768595756826650) (lf 253969)) (node (lf 1417261) (lf 94566456229932) (lf 1417261) (lf 1417261)) (node (lf 129206375243971) (lf 963886876946251860) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175186096) (lf 134701986283568) (lf 16175186096) (lf 16175186096))) (node (node (lf 12147925125) (lf 819740897712603164) (lf 855774095059959844) (lf 12147925125)) (node (lf 12550824099) (lf 7379535399074901999670) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 1080989262948466788) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040481) (lf 5903651732698609958920) (lf 1040481) (lf 1040481))) (node (node (lf 18143888187405) (lf 85770363666460) (lf 107763951239216) (lf 18143888187405)) (node (lf 12416639157) (lf 900822188109135930) (lf 12416639157) (lf 12416639157)) (node (lf 8265145767599913156766) (lf 137998641741844) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211559) (lf 720652912099065868) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3375461) (lf 7010483406417541988374) (lf 9463472261)) (node (lf 1026915284114751620) (lf 1080981565829988392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 128650914381888) (lf 112713432342661) (lf 112713432342661)) (node (lf 132506789404901) (lf 1130511269615927332) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1695879) (lf 981886982408585274) (lf 122056126218266) (lf 1695879)) (node (lf 846773498580074636) (lf 94566456688684) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849485) (lf 1080980466855444564) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023651) (lf 1130534360702631992) (lf 2023651) (lf 2023651))) (node (node (lf 12282224791) (lf 774704905868115996) (lf 7010591501604692099110) (lf 12282224791)) (node (lf 9002857885867424759972) (lf 1008906378532094006) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882121) (lf 1130493675550572552) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326211) (lf 8560036922513145774088) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615939732) (lf 900818886352863272) (lf 111063023042616) (lf 8117414157133615939732)) (node (lf 12685107373) (lf 981886981401952314) (lf 12685107373) (lf 12685107373)) (node (lf 7181492323) (lf 1103472078725873686) (lf 7181492323) (lf 7181492323)) (node (lf 3178801) (lf 76971719868428) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1188989885118226436) (lf 3285391) (lf 96767089967126) (lf 1188989885118226436)) (node (lf 819750800901554310) (lf 126452293746728) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1468220762757857346) (lf 963880279876485192) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 137454927306978) (lf 1130507971215212582) (lf 137454927306978) (lf 137454927306978))) (node (node (lf 11879456905) (lf 9329164352) (lf 104464342564896) (lf 11879456905)) (node (lf 16040452263) (lf 1035926877187342388) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 1035945570093285462) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 138002265997386) (lf 8121147447) (lf 8121147447))) (node (node (lf 828750302433935496) (lf 963856087936139292) (lf 1071947978161979430) (lf 828750302433935496)) (node (lf 101717107957927) (lf 8265105215404137693238) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245001371) (lf 1130484879725854732) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 828737104132898824) (lf 3211535) (lf 3211535))) (node (node (lf 12819112095) (lf 963870381587218472) (lf 12751405118) (lf 12819112095)) (node (lf 96114251522628260181950494) (lf 963880277192015936) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1603336999258325028) (lf 1103503964563554326) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227961) (lf 8560172032700990390284) (lf 3227961) (lf 3227961)))) (node (node (node (lf 42334217805837) (lf 3416479) (lf 122055857782806) (lf 42334217805837)) (node (lf 26940786647049) (lf 819749698637578284) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490487432) (lf 954875279242330188) (lf 13490487432) (lf 13490487432)) (node (lf 132507192090855) (lf 138002265882666) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14161240211) (lf 117656804851798) (lf 855774093314965540) (lf 14161240211)) (node (lf 97318457409680) (lf 8486466143189543338036) (lf 97318457409680) (lf 97318457409680)) (node (lf 8043744303020015894674) (lf 1080983765792981082) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056427) (lf 1130531064717836382) (lf 2056427) (lf 2056427))) (node (node (lf 87421711769747) (lf 954848890963263516) (lf 720938) (lf 87421711769747)) (node (lf 9076626847213796245654) (lf 100064014827574) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 16845471756) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 6493929530858903093260) (lf 3162395) (lf 3162395))) (node (node (lf 15100813471) (lf 117653516058664) (lf 130855440597066) (lf 15100813471)) (node (lf 4362543137) (lf 981901273039798336) (lf 4362543137) (lf 4362543137)) (node (lf 128108608643239) (lf 1130514567479771162) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342661) (lf 7231817312605183361044) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p39870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26ca97ac29901564bd43d647ab90f61eaa94bd297157d4dde9c893771add4e76108930ea73708449ccc5f904ad4e5e43687a0a72b04bc6e3539384d209cc69f5391854e0a8c71b538f8e0e1c1400b803f0086010496b92fd1aca07047078d931bd60674153826912354e363ca938b90da1d32981c27326054e0e06a93831c214e269998e66a70f065c0fa538581564cd409b538381a605746a153818e02146c29185a71cd94dfe194927f07551f8644187e0a6fb1034265537b81860fba3e0c0d501a634ea3aacc3f0e36310239ac15d1a891cc60f2929301e2367c971819705921c0c37f930507ce35bc1a4803701021d4c3aa87310e6a1e743e0825505ea199c3368abaa6f3072c0e78deaa6ef0a846b453758bf2398a9b9c87d0ea94ad695a82f4a6e317e46f8536f8bb64b1e35892c7107d4db63888cfaa6d7012404953698ece4d7a3cfc07304224d4414c879f26cf21f43d653659cc6354c9a880d324b94d8e0e4819b0156020c9b0c75d10f61d4a9afc077007e024a973c7030dfe2f3c3348bc88ecf1c1c382815125cd1d0640580ab0e821d9a39cc73926bb1d84055400581561d743b087310e721d24402800500c14d6e05584610ec24d664368804a6af3a3474386fb1cf14d563d2883b10114d4e26d85a6a6a30844128534f8e061b2435e934d86fe0f9a9a5c40b0a46119a9a4c5f908c14d1e381930ca68b4c1470a53438ca2102c2a68494a57301e495c53418a4604d24f9ca61052a27ca99fc05d000204ba3e3c7c701554cc6075933092771c1c38281c10e0235bc71b8df31c2639fc74482a70336153449d53339de61c0c98581c703da07a40f281df07ce0d24999533da66a02aa998d33101554cee4368776a67338ac1fe8eb8a66f1bfc5048a0f0cd2282a99ac77710da1d82999d32d1d3a380c6ec80eb025e1ddc39c87611c4a0b2406a80ab09b23bb2998c73b0ec51f1e3b282f70e7b1cf43e34005800a1182997c2c9256d4cb603880731be54cae0698d56a65337cc0e78dc6a64f01dc0da92aea64b21ec3b953238066034402e932181564ac69588748a63f0354712531d81d6136498dc0ab0ec21ce43bb8523026d4c6616e805706c6097a98bc85f0f0938fe71f846f1a7d26ce37f89b5137219c44d953158be6119a989c70306c60f9a988c7a30e771cec3bc812ea61f0b1438180ab0ec21ce41f387a10692093a986c34907cd4b3e967879ca6171c0c9725309839e04ba983c2dd06fd4c160d592e2a60700c402e530190f61e7297fc87d0f014bf638382baa5f703141f552f990f6200297bc78125eb21f43af52f383be4bc638192ef85b20faa976c07305860ff406a92eb83ea02ac974d2b10f214b9e0a681bea5cb0b741f552e38e061c04970c07903214b7e38192dd83be0faa96dc70307d54b6602480770e0e1c1406b823b0126009c0ad81bf25af079494952d5849e1de442f87a2a5a704bc02e92d18ee64b3e43d8748a59b0e7c1f452cb83ea04243c992c990fa1daa1cdc71b07354b1e4418864a48f01ec92352c5841e0c9c01d8228a5871cf43d2485790fe215a960c7a501561cf43b252b98e061c0495c423d847a006412252bf8e060d941f352bd80f24ae295dc211049d4ae607b8194a56f0bcc95ac0ab25671efc958c87b0eb94abe0238092a55b26dc955c71b13714aa694f8e4ea54f1c0436386bd137226b42c3852d13554a9638192a3815e02c41f752a180ae0b7494fc21304bd4a7602b82dd0426098294dc0af01620faa94cc71b252f1c9c54f5295803600ac11d52938e061c04948c07903290fa638183e787d203041f3528f8e061bfc170869301860faa3edc6d5087615e428847458e8a1f6a93fd27f0fc14a3610c821b0da11d0e3a18876a517050c1bf528982e206823e5c87f0f954a1e36b831106814a160f683eb018a1692941d24b00591f5644187d4a5031b54276857b023a144a440c88124ff220c3e4527d8daa0c4c0918340a4f7139c283486990d21ac293cc78d103f21cc40f482d905a220c3c447478e8e20b42a75277906a20f43f45275903649ce441882ca4e3038417f526f840e16da936c5510d6220c44398868876f1c0c1db526b8f1a1f3643987cca4d315bc25084c2a4cf14dc932c4e50a09498e00b802908a1498610a9258a4bf3db42388f70a4bb0bd492dc79d10f61efa1dcc703077e0ee292cc7030771495e05780b30b4549560989253900e494642f8778a49f0ef4189833ea49b02e405f802ca497085410b86d0a49301ec37f8d59248f136c25852458d361a8c16d924389be031a920c0f509fd48fe2ba84c6a47b15d4265523b953a0efc5c95239a442324a91bc0c1041148d637f870317a548ce02980df00d548c6029922f88f601aa916c0e1060948ae088822d005914c629886c10a5548a638285b68b43354c2a68d588b3b1684061859ca44f08e4118802c8a4b14940b152258afa1c3a420c87f1081488e36386b9244315d4387521f8d9e1b040f181e506f948762468552a43703fc0c74ca58d961b04308860b05be097a64dcc9b194a14e46684c9b8a7a150c64d521989e213cc0165217846a274290ac30f079a0ea2909d2130a7a14fc5f1521397be151c6075211a4220e3c1cc89e30a7a277a908d21107222cec29e8b3ea42327fc29e8a02a41f305c615853b17d54836126838d051d) (ReplayFast.packedGroup 6 0x794977539f83b64a4c00e8027155201e436486bd25e60e0c16b8261018e4e44182539380e60a5a9c8c6850d35064603c87070e0a1c0438182d705fe02bc06d8191252603c40e2538f85ae0bfa3f1c87f0fc54dfe06881cb03ea04bc9bcd33b0f294dae42f87b0a6571c14380932a999f1c1435e86ff0d8e333a9b2c80508c11d6e3d9883b0eb537b66f6933981b60ac417f532b8b6e1672994c9670e4e2662987c077261d4c9e3838705037e1bfc4898999022a4c3e06d82b126d54b6e9798df4962f2c5438d8b168e6f0f3c39b52d995521bfc06181e70d1e4b366f087171bcd4ae616b825ea5631af43638528a55f02ac958805ea54f005c01f81c503251d0e3a18822a4bb0b5c94f523584fe37b277bc2030b6d39be3838705018202bc0ed923505fd2ade7378ef70dfe2ada667c5ab0a3e15fc29685b1199d48d615881c4905f21fc4174ef79cde1bfc6204e6f8e4e1bfc6ffc7211a5d37966fc8aa91b9d363e97992fc903b21fc40e4d85861a0caa6b1c30d0755356e2588ec2968b1bfc3818b451ab648d25bdc6ff0e062e3c5a2c6ff168a0f341ea8c40968b1bfc5bd83cf1689356e1e88b2e9a5b1c8c6964d51861a0ca269fc0f103292aee0ed9304956f1c6c61f4aad8e4e34ba554c1e3257129c603c87010e0629c254ac0790e021c0c01780311aee369c538c0f1035a064a4d6c30f07aa0eaa3b5c0d9264d0b9e3b5887d0e95028e17282e71de64ccc0519390935737cc3288dfe81470b941739333014609c473340a381463aca173c70305c20b9c1f545a18b4234e2177c6ff09be1a8c34742e785c2028c38086bd0dfe1c0c36380c3038e07940f481ed03be1a4c996934f0c060f9c299834914e24ce417389b9135a161c4d542e789aa0b9c1778a951b9a37dc29180eb27092a5614483fd1c5929c63808a9f134e2a54549858713533ae41448efe911b137c2d1428181ae4d7a122c0f125ad028e17280a327120b8496f87070e0a1bfc96d80c303ca07a40f68693111a06fc08e81190b6209144d489b7254e26bc2a18ef6848b056c172938905c21bfc96d80c30d260a04122827f1ab6180c6a1424585c21bfc96d80c30d1e1a4c9668a711c6639bc31f824494e30b8437f92db01861a4c05d83630c06097c1098e4c85030a041458d431a7e084c452488d9276030c05780b5111a056c4d08a711552066c7088d3b1c56180c953828b1c592aa66f88d391c0e180c953828b1c1129c66b58d331b06180c953828b1b09268605780b5255d223638287010dfe045439dc0930132006c02584b10985045608a873b1abe06646b1473b833e066c6c741159b2637ac0ce8d6481470e1438387050d6a1b1c05182e125be1cec08a815b0a264b3496d80af03ca06fc9af893b111a033c06a8d64911b0f2c3808703111a09a45548aab151229c4539488d911a26a40bf89a1020e367a554c7010e0609a438d8a8b155a29d4538c1710e6d24ee4a0871b127d045608a801725ae4cb4051873b05c24b7c381893a822b028c39d82e125be1c0c08a92d7265a24ee1f587c1127609cc6ab493b83da07a40bf92a71d1105fe17082c50dfe084498784cd0d261a3c2f9869524ba4d4208ac0a305c24b7c3e0873b058a091c38086c90dfe1b1c0138021005229c405780c303d207b4349868f096217cc34a811503ca024c9968101114a4e4c0bf893a914b0cec11d417f8e021bfc4d689b5256a123c9b24115804200a438086ff018612c401382c5048e1b24363817f265a040408a823b272626b44da92b5091e2292538c0a312730b8496d48a5a6ca39fa39dc0a305c21c0c0e383ea81470b940518ef3048e1b1435e92970cd219c430a869f156d1cc671081cb1ba9028e051873b038e1c0437f8703155226d4543826902e61cc40ae81551b711cc638186ff150e0e141e587070d6a1b249498027002e03c4398834514e21cde186937e8e631c0c11d839f07cd028e39d80a3038e0b1438086ff0e061cc455489b5150e2aec1398275272605cc2c48d451ab634e410892930532009c00b802901ca03c43d7823f249234d443685e91aa61cdc6a88409007a004a398c73b038e3bcc3818731136624e46dc807925f622926dcd3791b7207246de49399de61cec39881c7048e1b1435e92b91bca072449c8d3a9bcb091c36286bd127234e24d9c1c71c2607240e58df32572371a398c73b0146027c77992bf25be02dc06288a5265235141398730914b091c36286bd0ca2229449cc273136522960e387010dfe34dc6a981cf096234e401492928e773bcc16292bf252e4d1c9cf82730e7605740ac8d371a8a34d4039821101ce04bc3bc885f265619e239dd39f04e6355c9cf8269263e4d1c94b8ef3257e0b140ad88a51c6e37046cb80730422039c39d8678914b4d1c49c807300de22946b7839f25b124e674180430d6a1c14363815b0a264e3c9cf8275263e4d1c94b8ef3257e0b1438387010e0608441f3839f25b2091411d81c50046009c0c9867910be1de49d08de51bba362c2f48dd30a0635840cf8938a74304bc07580e71b1d19e63b187a3015619e412b538fa73e09a498f8273268e0b9495f87070e0a1c043818dbd1c2634ec9c78e0f00e6056c6c980e707ce04bc1cf877325b208ec43d8d65038a008c0138753006e064c040819d1bd54e7e779824727231b1435e89b38c2a)) (q (ReplayFast.packedGroup 6 0x1bfc142825f1dfe00ac12484b11e021944770537d80124df455dce530012135424581e51cbe2aec55b81c70186030437f8073059a02ac3b0886d100a4f5c7318651278e39c29ebc00909aa122c06180b50e021bfc2588405081a148c22f846f1cc14df626a848b03b607949be8801100a201c43d886d10be1d243b0877927f200cc9f08e1d1cf64f5c06882cf00ba3b4414282491d9d4f869fc803326fa20144368761100221ec3a481db038e4fec70980d100ba0a149f08e8d00ea092405593fd85aa3a429fdd37d100a21b43b081db038e01cc16693e901554fe69be880510da1d841a481db03ca071c94f93e31c7a383c03982cd01a202aa9fbce7b069a39e29fac3f705f14fce761834d1d5d4fb606180b500b21c0437f8e410962101420685231c7e117a9f1d29f1c6d4df69be93e0a62b030c06080bb016a1c0437f8ec3096200ac2028523262a099a9f0c3490916076c0f381e51552071c06180c1017602d438086bd0dfe1c0c363825f004e00ac0c984b1032e38847618e7f01a201cc16680ab0eba21ec3c881f50a660f441e6852317694a7e06080bb253d4df61a4937d09154aa61a480c101764aa29e3d2d90d254df606080bb04ca4b662f9934a9cdf11bc23048b38be60982245caa91bb1092606180c10dfe180c3494009956e076c0f381e51552071c06180c1016a1c0436486bd0dfe1c0c1238383049200246de8dcf1bc2034416884d511664f8c73780ab1ac21d743af8761005e21ec43e886d0ea61ccc3d08dc70422122c12b81930be6065c34980811bce0a5438b8b3291672aa40f280091b9e0b440ed8dbd01a2092436486bd048e0e0c55b8dc904e60fdc45992d88013076c02c800926fa4e6606887c11c294df600482491552079436486bd048e0e0c55b81db03ce071c06180c126fa09cc74a8ea31c2a39d49e9885f0ef21e5c9f693f127b94df612481c727320b44969533fa576384a969d33f10761e94127800d00064b4a004c24903ce071c9be939905a24f1c004933f10761e9495d8e88a67f1d443bd933ea78f4df49cc82d10492076c0e380d1019635945388d931c26039c98892ba80134df49cc82d10492071c9f0885f0ec61e8c1278009278d4f869be939904922aa40f286c90d7a091c1c193e127da27ac35e824703b6030c06086c50dfe1c5c71793ef8d261a3c9f3c6990c214f869be82491552079436486bd048e0e0c38089e0a733092455481e50d921af4123838303b6079c0e380b50e021c0c54a8e1d1d9a034402e87490e9a1d3c43d886d10be1dcc3ca93ed025e04d45b480e50b0a4f9a9becab703ca09b413d937d27c20304057830503b609b413d93e904922aa40f286c90d7a091c1c18ab703ce071c0618e8300e608449e9885f27e24fcc9f793992672392a9f9c1db03ce38b49f68f010d323bfa716ce2d0d3238ba9f8c7010e062da41e78b26a7df076c9f48ab70186079c741821100e602d438287010dfe19449cc88bb1dc14e661688249038e1364055876110da1e849cc53ed8f2e1de40e380b50e021c0c097813501ca16049f3c193032e07da9f0c1db04f64fa49f093e71d054fae38b83dca7d3034471253e785a2092455b81db03ce071c06180c10dfe4f4c42f87790f2e1fbc1ee93dd1c5638b438b93bb1c5d4f760e380b50e021c0c9ee53e184922adc0ed81e703ca071c06180c1016a1c043818e1d01a239ec9e9885f0ef21e5c9eec12f03ea03949ee4249956e0794124835327c209cc136827b1d2a4df671e88dd1d9d4ba605592e903f1237673d80c3015e030405a87050e021bfc18293390d323b443288ec3117712b49be84b084932adc0ed81e515521c0c6de8dcf01a20b4412493d504e60fdc96c88bb07aa237296ccaa903b636f40f28dcf07ee079c6f084d5038e030438180ab256e1d7443d87bf1b8e0be414a869525b22e52124caa91cde358401781e71bc213540f28dcf05a2076c6de80d1038e03049f180ab0ebe21f4399875d10f61d243a98ab7015e02d4380870300ba09242458193032e02049f2c29f05fd122e55481db1b7a030c05a87010dfe00a407280f10962004c6c58dd50916067c0414e6f9552079c6f084d503ca373c16881db1b7a03440e393e301561d7443d874914e2362c018805d04da3704737930ea7c701cc6e353e183b607941a98a951c3a034402e874910f61d743b993d727bf0b2c73d53dd832e064a9ebc1e503ce3b340e393d71b4e039c9edc52302614f6626880aaa7af07940ed8e1d01a2079c76681c714e235dc03793c6a7ab3a541a98dc89cdf2aa47378dc0a7a70b2c10880730dfe1d8c3d180ab04ae17cc339869309aa3c029e8c0eb039e01cc1d28353279f05dc9d493cda6761e0a5a2cb45171d4f2e41d87b2a7931a6434653c789aa02aa9e2c2db0d254f069e08e0aa78712c472053c1874a3a429dfc4b11d31202e3f9880aa77b1a6418253bb8d321a3a9dcc71b12e54d869b080aaa5ef0e9405592f702ed4ede16d869a85cf0b9c0844abb81a2032c7088abb1ad54ed63808703274204bc03c80e503254ece0e392e31b714ec673a83a51d294e369c681f4a633084c98c53af8e3634829d6c2130475365e06593ac9abf00bc0188d971abe4c3c6d053ad8102017c9d5d38b0ead4ea6075812ea74f0e9414b539f81c24e7a9d1c70327454e9602b925ca747) (q (ReplayFast.packedGroup 6 0x4b7c6f5531d83c207b470e52f580e21e8c339812d038e02bc0608703164a4d04139826d04f6237496f83e71c2a384c716c349060a4fa4165931d1c5923760e380af0182382474a8e3d1d9e0bfc18293390d32237414f8e7b1aee3b4416580cb09b24bd29a0c7a325b23b1a99fc0c3016a1c0437f84b1080a148c26a846690cf21fc43386b09dff38240e393df1dfe093a96cc673025a030438192df07ce0d2496c82cb1c254b660e3933f1dff1e9441d877b27512c9676692df1c551e8e339812d0256002436486bd07960e0c5928e330f463bb23d8c3cf13ad1e8e038835305a2071c05780c103c24ea43bc885f0f461ec499f82731c2a384c17f8211074a38fe14f82969c67381c0f08dea964b0d4c9f8812b0d7a1c0c363857f1c660f3c2c38533164938ce291857f02561af4363853316c9366e3818b330b0607fc5944673825a04ac00480c10d921af438186c71be2384496f81e10706397c73686730a66148c72983a5164a0f445da4b3d8e021c0c9f883cd07a22f02339c6731ca51d363808703167a308c1ea8b868ce704b470881e11cda030409592df1cbe00246f887010d7a1c0c36383a5172a2e1c2c38533170904b6096874d0ce6399a6b5c29f134119ce9a381ed01a200240e380c3018235ac55b8df327a6217c3cb867303e92f0e136803300b91d363a68bc3025a35ac0048e029ad703ac9bf8673832e19ca5e1c74d001204b40e38df11cbe4ea43bb886d0fda394c16688a5874a0f623a6c1f1025600240f786c90d7a0e0c09680d1038e2f0c6f88e5f00e203ac1a68e3f1ad622940cb81991b36268414f8e53059a0e9477f930f1c6600cc1078e6b052e1ebc3d6886d10fa1d343bb879300be04c429d81f89dff366c72d8707056e0cec1d04e4da7161f0a452c0091be203440e388a49c7f00246f880d1038e066c452c783074a394a3c1c0eb00e21e0c0bb412d8e0604b41a483e717862292704c2111cf52f0e1a98ec68f071c043c1878110da21f43bb8793117704c40fb851b0b521672452c703025a0d241f380d103e200240e387070e0a37c472f807101d60f341e888a5032e06fc0bb811d0f061e045d58e6b10da21f43bb8793026214d40fb48a583e21c14381895903e616dc5e1412d825a399c339c0d10012071c06180af018202d438287010dfe22946f686731bea2adc6f982cb25a609ec1828e090d32382c45d89aa8ce7071c6f680d100e24ea43bc885f0ec61e8c3398efe9bdb034413982c525a519ce0e393a90ef2217c3d1877310f61d243a988a501a2030c06086ff1c7e19cc9698ded00b9266e2f986928ce7034405780c104f60bfc182829f133619cc1698e910d323a324cdc071000635bc0cd80808ce71d8c03881c701561e8c06180c10e021bfc38182570be61a4c74886730cf233ec5e98171133538fe0e393a90ef2217c3d887a30ec601c406880c3015e030437f8211059602ac12b85f305fe1a4c14f8299052e4f4c33983a503da3b42452c0d1038e02bc06088a500e24ea43b9877910f6217c3a487630f461ec471f827304da09ec77f82ff060a4ce414f8e371c9a08441658699053202ac12b86731c9d3bfe0e380c301821bfc73a8211059602ac12b84d70be639063498ea6825b07c400487070e0a070473388a500e21c1c38281f1001207040e388a527521dcc43d87490ef2217c3d18e3f04da09cc3bb886d0f0603ac0cb812d02f205dc2a68e411d4607b49d84e4181824ce47258e3703da4f4471e4e3f81a2071c06180c10dfe4b4c02e82cb1bdb0b4c00182530be61a4c74848a581a200240e388a525a60b2c6f948a580120304139826d1bd904b60cb80d10012071c380812d10be1de43cb93a9026a07dc28d85a90b3a148c703412d8e0e1c140f880090382065c068812b038e03043a788a500ba09cc1368ded025a03ac9e74ded9bda37d2452c7a30e0e1c140f880090382030c05a87010dfe00d445284ad097a3b52452c033000603047208e3f04e6229271fc0d1038e030c06086ff25a6094c1698abb8be61a4c779412d8e0e1c1400481c1037e030402c805d00be09cc136812d1c82229699c8e98825b011c06180c1016a1c0437f84ad096212f471f809100564ce4452934f276100260f38009025a2aec736412d9dfe2a5426a812c952b01cc741412d9d064f1c096848b03ca071c96c8001152a04bc166933ca5b34f1c77f812d091607940e380c3018202ec05a87010dfe1c0c9a08193004e00a407284b1025e1de442f8763100e02ac166826125b23b0a9a0c1db00b24df49cc81e526fa4f740cb8eff025a122c55b81db038e02ac3ae87610ec64f5c43d886d10be4d043c887770fde0a8c14a81351c2a3a540fb858507bd4f7616682c31d294df60cb81e5038e4df49e393d701560b3476353d7825a122c0ed81c70eba1d8443d886d0f221ddc09780e727ae4f749f0c72d03ed4f5e6b28a711b254f1e0ed93e8a6fb065c0ed9341053e06429a0c0cb1dfe04b424581c701021d5c436877726813bfe0f38eec825b122c00481db03ce07940e380c3018202ec05a87010dfe0d249be8e6d1d9a38ac0688e8900e60b3494f8e4b0066083c77f932300ba1d2443d88010e5e133c77084b100561014206826700263b5c2f9812d08de118a77fd37d03ce0d240048e6d253e392c7448ab70186030405d80b50e02) (ReplayFast.packedGroup 6 0x30437f8c3d09ae27cc75344918ca21c4c5e94011859a0e94007801102fa124414e4c3d80124cb43358e75059a071c055876110da201406180b50e021bfc61e8ea508ea33ec230840508164efa67dc0c301821bfc2f985f51c8130f63b1885f0fde1d844368777001219ac6fa812d1cea0e940e380c3018202ec05a870704923a9c61e8e1519f63a8c0f58dc901d604bc3c18349032e06640cd8da11ae64a7c15b89a099f739d416683a50e021bfc381871717820f7c2a683491d3212c4015825e987b1af438186c703ba07846e485331d46307e2918717176919ae09680c301821bfc33589f39c121a3a4cdc28b08ea0012335c66b001204b499687010dfe4ccc3d189f3263a38746fc8ed11cf63b340ee8dcf01d6266c3e349f393e604b499987a30cd6002499681c70dfe1c0c67d84d7015630f43b08deb1c2621b41d28b95171e20143288c1e987b0784335812d26661e8c4f98cfb00124cb40e380ab0eba1d8c43d885f0f7e1fbc6ad87171c663a241d283d906924a7c61e8e4a9ab70024096932d26661e8c0e380ab0ec6217c3f789f307ba0d241ed875d10f61d243358cfb1ab64f8c737c03304fe01726adc009025a4cb40e383a5156e0a5494f9235265d33ee004812d265a071c7178e912782078478084d501561d743b1887b10be1efc3f783d9255230f613f82a105e527ce004812d0cd64ccc3d183f913e5307e26b80c3016a1c0437f87170ce22dec0f08e2109621014206846108de387a5bdc0c3016a1c0437f8ee1096210142068e6e93e74cb438086ff263a38746fc8ed11cf63b340ee8dcf01d61f1c328854d11bb1c8467d47c7838e1354055876110da201498a8349263519be73d8009265a030c05a87010dfe00cc1078013053210143288d5a8cd704b406180c1016a1c1c38086ff25661a3c99987a30f8e27cc33583f707fa0bc47688e7b1d5619bc015821309620adc7618651136919be09680091bf24cb40e380c10176097c1a483691b9e135c998466ba56604b406186ff01821a3c99987c713e61e8c3378ef3001204b499681c70186030405d80b50e021bfc33592b704fe237412f93e316f600ac109865127852376004932d038e19ac055876310be1fbc1a483dd0cd22ada337c009025a4cb40e38df91da219ac05592b70ec209fc14388dc8cd71bfc335866f188127ce06186ff01821a3c17682eb13e64cdc76849f385d60bb438189ed05d60bb406186ff01821a3c004933727811f1e09680c30dfe0304959868f2666002438087030f8e27cc6228c1f172230f414a8e911be639ec38b817502e20f5474481eb26fe371a4f9c6ff0e060fdc17489f31cf51f1e09680c30dfe0304959868f26661e8c00481c7256a4cb437f87030f8e31145c88c3d0cea4f0476852b587ee3b4426b83fd07ee00246fc812d265a071c95a80ab04fe1d8446ece3d11ba21b494f8dcf0eee0d249d452b3a5661a7a9a7c4d71de54cfe76681eb1b9d4ace704812c9daf1d740554ecf87ee0e945404e0984921a8a46ece3d1d560da494f47a3a7ba0b1c73d467981564ad43ae887b0f7e4fd473d82a11c7904b67338ed70f46077446e812d0cf238ac0688e0925ea3a8c1fb8e2d04223a2233cd33f0186030437f8ed70d2617cc3d181dd0012071c70486791bd6034426a8b25a65a37cc1088b248cf31e8c0ee8e2501a201c4704812d267e030c37f80c11dae1a3c34a81c709aa19e405583f725660be2704c2730cf33b5c97a8e9c825b4cfc06180c10dfe3b5c34985f30f4607740f488dd025a071c6f28e1d1c123b3403880d109aa2c94139827b1d2a19e4767533f8f4607a499f82d127bd4cfe3d181e91cbe0b347294ed78f4607a476b8eff9dfe0b4c16a8e5e9dff39c41688ed09daf3bcc77f87a303d22374004933f1cda3b347038e89074a135c74482110012381c03881c7018602d438086ff01561d7c3b0887d10da1eb4402829d0ca23b842588405081a17e4737ce6f1dad4cfe26c8eff0012071c06180b50e021bfc99f8ab7265a26ac05584b10ec24dc4202840d10da37f44028e6ea67f4cfc74153478e0239ec73f87170a9a33da99fc6c50d7a185499f53418bf239ba99fc7a303d21c0c7638717074a4b665e792c18bf2399a6cdc7010dfe1c0c6cd8e1c9dff1e8c0ee93e89b3738841d286510a9a2eea592d2c104a1266e2a6865126d923760f587a3825a376233cc0c301821bfc9dd46738eca135c05543e9874a371a096c6c90d7a04ac09686730f460fa41e583830cf11fb60e387a50f4220ec436877b0fda04dc1ee85870e9919e60048e0306a60b440e380c301821bfc381807111ba4fa47098211074a2ccc1ec87ed0fde21b442f87a10cf2095c4cd8e2e91bb0d4c0f08eed11ba1d345a581710b0625340fe8b3e91bb1c043818d9b164d0fa6339812d0012030498e8b2507d237e40388eff04e609b413d88dc9dff00241f48df9025a19cc704812b01824c7459287a31dfe4b6476892f527aa034c71652f581861bfc060868f0d261b1435e93e6a5b300246fc8e090e021bfc16985f904a21e9441d8809267e3b0c2a68c1d24b7194473d4e2d858a030c06086ff0d261a3c2f9869504a2496c17c43e9818204b498e8b250ce6002496f8deb25b200246f58071038e02bc060827304f638547098e2d07d11e8e096800901821e8c98e92f51bf2)))) (q (q (ReplayFast.packedGroup 6 0x71c0ba81ef015622ec6c3c1ed134339ec1678ed09177071c06180b50e021bfc77982cf1b8e3a24291854d026239fc3bc84b110be1014206880708be11bc73e41ef87f6071c380875d0ec221ec43687910eee07bc2bf81ed263a22ec99f41ef8ec221b43bb87c70012071c38181ef11664c349d448b38f8e019409680c3018202ec05a87010dfe37842a68dd5096222cc2068dd28f8f0fec032800500124cb40e3812b03d24cfc73d8ed1059e02ac3af887d101e1cec9a18ec28e770024096932d00ca071c1fd80051da239ec16780ab0186030405d80b50e021bfc25888b3081a3b020b6c3fb000a0024096932d0e021af437f86c702e205b433b81f103ba077c0f089f31b9e14cc73d8ed10a460b3c66286510f8d19de2c781ed000a163c77981e90e021af437f86c70a6619ac337c2cf1b8e3a242918cc50cee332a335c58f03d219ac0969313032e0fec0328009265a071c055875d0ec221ec43687490eee19bc0cd873b0262148c75c8d83261e392c14193228e7737346b0930f1b8200cc141805c8cdf071c4f993db1b79163e0cb83fb00ca00143358009265a071c73d8ed11c3a0b3c0cc819b0156369c6bb875f261e268443e8e3d053e1ccc3d6866e87f70194002866b001204b499681c701760f2c5bd80ab0ebe1d8c43e885f0f021eb441c8d6907f607740f0858f0e7635e40bb8df9001a03a407582971b160a7c6cd876b1b820a946b04d79874a3a0a2c7d32d0e021c0c2c78bc102fa03ac966458fa7820e946e38e890e2e148c2c7473b832e0024096932d00ca071c0028b7b015635a41fd81e103ba1d8c42f87ef0ec221b4402875f10fa1eb43c0866b017605c46fc8d791c12387c6c3873b053e0a5c727820f1b811cee06180af016a1c1438086ff0e75361e36386bd0a661c0c6d98d87183e358270fcb7b261e49746d98d8706921c5c1ef4e098d8e1af4299870300fa06746d98db7183e362a6bcc0bb018202bc0e3812d00124cb43358065000a2dec0558d6907f607740f08df91c121d8443688050ebe21f43d683cb018602d438287010dfe366c7208e1f1c7e4aa4727829f134235e491a84c69c9f002499682970536083c7278e4b0ca24fb2720c02f1c823a962398ee89c8300249968065038e00145bd92ae9bf31b1c35e85330e063a446e38c1f1d11366e36486bd24ba05641be4d6980ca001409680090186030405d80b50e021bfc6fc84b1116610346fe43fb9d060fec004932d00ca071c0028b7b01561d7c43e87ad0f020e946b481769ad7384c0cc8d9e87f70fec004932d00ca071c0028b7b01561d7c43e87ad0f023a0c1d2817d1ad3003414b829f1c81357e019805e87f7065c004932d00ca071c0028b7b01561d7c43e87ad0cd60b940b88ea525660fec00180331abe38dc6b48d6b052d0fee6cd85a91c4a00249968065038e00145bd80ab0eba21ec3c883fb03f1366e004932d000a2dec03281c701561d7c43e87ad02e219ac3b0886d1d4a4acc0b781970eee1c046cd81eb0b3a146c95a92b7026236f295bc1990262362a95ac009265a071c0988e3f9b8e35846e089a1041e38fa959c19b1c26383c10782a5052d366e335800500ca002499681c716f602ac0b88ea502de065c3af887d0f5a1ccc1e580c3017602d438286b50e021bfc36381ef1b3606640cd8daf01de387c95492b30a2210d4258802d098e082c4d08013053e102c14b8e7ea56703bc38386b50d9204a40a7833ea553030c05780b50e021bfc25680951af615346c14e1f825a00145bd80650cd6002499681c7015e030405d804f008e35bc7048d789b3704b40028b7b079601943358009265a071c06180af018202ec05a87010dfe38bc7098e2b1c12366c70f9235881a12c2752c197025a0f2c00480af018202ec36486c50d7a084c987826104be0454305804d060a18fc120833b027e0df2720c66b1c6702bc06082fe9c1302ac3b0886d100a1d7c43e87ad08de101c23085f304c2082c9f282969b6737846d98d8301d606740bb4df9801226ae55b89ab1c151256328849497370f340fa4b7b859a4ff2459c76110da2014202802b08de22cc2304065a69e0016335812d0012071c06180b500b21c1435a87010d8a1bfc3818249000a13542678eed1d06380c7788edb03c207b40f58475095a12c47128ec71bb210341d284810bd63b5426587831736065c2eb930f1c89001609682491de2019406186ff01821a4c2f98009016a1c0423a800516f637e423284610a46101420584b11baa07747104df9a65a071c402886d0ec202ac6adc2cd1d052dee5bd81e11dd92dee0028e24850b03ac098400596f611d4032866b01861bfc06086930be6002499681c71dda3a0c70181eb074a0b346ec8005050a1e0c722819703364c3c6bf4b7b83e2030c0e3812d00124cb406086ff0d2617cc0328475079619ac05d857f03de3a0c1668005050a0a347228eb306d24972032c0091c0604b412480651de127ce98e8ecd03be38aa032c06503da3b1a032c4750186030437f86930be604b44f98ecd26263ae414680650e9221ec400846108162dea4f9c47501861bfc06086930be6071c76381e91bb203ac6ad466b825a00240e380c301821bfc3358df513e63a540f481ed266637247518693049203ac2f98ea508ea13546adc52319f704c461ed25308c927ce096866b0186) (q (ReplayFast.packedGroup 6 0x2f5e16482d31cad2e761a9873b8ca22cba1fcc3f9019635fc03b80d31d3a3a0c1d280c9000a016438086c50d7a1bfc3818bd71b0e1d946b48ef30c2a12b473384bd0bf21cec23f8b9c9b0f015c16b80c697af002426d8bd69ad31d9445dcedb1de6194445d4bd7801227cc76d816f1d0522ee36286bd0dfe1c0c1ed8e6687f322ec3808009000a0fe426d85a31d061bfc26b8ef30f3a0b7c6628bd68f3b01ec38086ff09b612c420684050eca0b340388e671d3a3b541088273006a11bc030874910f61cbc3ce8013257603a4075834b1b5e37640a78eb291771c04004800507f2136c2d3851b00f61bfc258840d080a3a0c16681d100e202ac3b0886d100a22ea662c07b0e021bfc258840d003e12b416b80c701b648f245dc73b08bd0fe645d83f88f7f0fdc5c743f99d060fe40b78eda8cfb02cc06282fe87f3002437f867d07f21efc77284df183f0b7c5ebc68f0d26180c35147bf97ae0b7c77943f98cfa3a0c166807103a202ac3b0886d0f421d7443d87bf00121bfc60f8ee51cc63a6426f827326a217cc1fc868a983f3a0c166807103a202ac3b0886d100a1d7c43e87ad0f0200240028701002227cc2d3851b1d4a117a33ec67d05ae3b6c5ebce83059a01c40e880ab0ec221b4402875f10fa1eb43c0800900222aea33ec0090d8a1af437f8bd71dca137c33e4bd79d060b3403881d101561d8443688050ebe21f43d687810012004455d82db1de52aee00287010dfe27cc2d3851b1576119a4f9c4df1de5268606c85b6927309cc1a992d29177133c76d47ef858e0b4472b47658d8a1af437f867d85b64fba004c0091dd90fee7368f010d8a1af437f870307b718540f7c5f91791016e00292f080133a0c00483fb03de016c1ed83dfa6663b1a1edc0091d060fec0f7805b000a0b5c38183eb1d8d016e0e98071074a016c16b88bb00b60b5c16684d501563bcc3b1871710be1fbc1ed405b87be034c77987171d3a19f4065807b00ae35fc37f870100b21c0c2f9826113ee00ac02d84af174212f423f467d81921b1435e8703179e182c4fb805b1742190c18243df859a1354055876310be1fbc1ef8ef30e2e0f6e1ed87030d3e3a745eb82f113ed0f7e26a80ab0eca20ec430876310be1fbc02b8ef30e2e0f7c1a4893900ae1c1c33e8695060a036c92e82bd060124e62f9826483df3a0c00489a1127207bc0698ec705b23a720f7c00907f63a0c4d089391de601ec38086ff018a12c42068405058213540e9807101561d84436880513e60b640f785f9271127ce0048ef31cbe4d0476049a1934227cc5ccc0d101a63b1c74e8b97a5e638924f9c00909aa01c40e98e8313423bcc16780ab0ec221b43d082cf000a1c0c7338ec7042217e41f7834904ad26860048e8312730e9449c8ef29337103406d84ca92731c5c38186bd0d8a185496c48bb81a63a72459c02f01091f1e1c1815306f51ce677286c50d7a1c0c39c478384e64e7239cc61526ea2f3a33cd38b0f5d19de06984cf133500260048eec83df135439c81ee8b1f034c0658d7283df20143d0846108de398474b821104e60942004c1ef05be0b6c16080c5016e15340e980710e021bfc76d84b1081a399c74e8ed504e6034c26a803508de002405543f98d2a0fe417c41ef83de001438287010dfe19e434786930b1e01ec25684b1003e103406384cb01b2036c2d986a30c8619dc39dc46f1da919de3818ba10b062e622c7c58f0a9a19da33cc54d09ba3b6a33bc0050e060fac761458f8796001438287010dfe3a0c16683fb00f6137425684b10d1e1a4c015801f0036103434a80c7099603242c7466f9af60aec335c2a31d9d163e06c808d01b61a8c301863f047e074c03884d51c8a399c7128e9d04da19e21fdc54d1db507be1fd8d7903de1bfc2c7807b0e021374256870509621034265801b003e00ac6bc80050d1e1a4c063808d01b61a8c31f823f1d0639147638e9d0542028a2c7cd790a9a00143818ec309230b841f543fb87f63b34240c00512710fee1d28e88849300141f541ef85c23b1a004c76127160182002c009000a380a0bac51b026104b678085231bcd001600286c702ea078435e81dd0a66077c7418dd91d8e0e947798eed0e06307a002c6c702ea078435e81dd0a66077c6ec8e83000a1c043818ec71dda0e942918bac800b3a0c0ba81df1d8e0e940ba81dd000a030c37f8dd9025a092436381e10d7a14cc06580b500b21c043818eed1afe3bc42a6852308ea3b6c5cb84ad097a12020bad3e9000905be1d286ff0e0612420b6cde10a9a3752032cb7b13410016004932d038e0014032816d1c1637cc6b482cf015505b61fd80050e021bfc381817502da05bc5dd81ef03da39ec768873b0ca23b0a0f7c17502de1f1c032800500124cb40e3866f015636cc6cd867682df05d40b687c707f6071c0b781ef03da4c743c18dce83df1f1c032800500124cb40e38ef303de02ac16788bb01d6371a0f7c16f02ea07bc07588b282df05d43e38065000a05bc2c781ed117619aa0bac7c707f6001438086bd0dfe1b1c0f881df03c227cc73d8ed10e76373c29985231d8619442a68cc482db05b43e383fb00ca0014004932d038e05d46d980ab1b0e19be38086bd0dfe1b1c299866f1de536ce3e38009265a071c3af887d0f0205e46cdc0eb1bb105d60b687c707f601940028009265a) (ReplayFast.packedGroup 6 0xd4455b8cf31552163c5cb8cf316f64d3c0968edb0e021c0c03c8005032a03945548b7b156e01d440480ab0ec221b43bb89f302ea169a400c3f703e904b667987010e0601e4002819501ca2aa49a78ab7100201d4055876110da1ddc40489390ca204b40984939a7b63a22404cabb1bcd200673f8dd51dc201cc29183de8f473a6473a86511d4d19de4d389a5079e26e21aac35506a205cc1aa8cc515521e741a8858f0fde19dc74c8e63127237523cec009000a1c0435e86c70856029a2c7c00501a2034c9a2858e8cef102c26780750fde1c043818079000a06540728aa901561d743af876110f621f443687490e661ddc3d084e90cee37149c081308cef1c043818079000a065407880e51552084400980311b42362c1398353257513a6380870300f200140ca80f11cea367c9818e52885714bc2d3435586a21c0c06280b90e0200146628195004e12b400484df014e02fc1aa82610be6180c21544ada7ba1e8c73a442b9de23a0c76d8e9d00e619da1aac70301721c040028351198a065407880e51552002426f80a7117e13343f78bb900e602ac3ae887b0e9222fc7338daf26063a721a8cec70f3a001438287010dfe307c1a882d7118233cc03d84ad0962266c6c343518f3a3bfc60f8009000a1c0437f8bbb0b4e146c6cd807b095a12c42598029080a10349498dfd1c1637c49b8803508de135c23388011006202443d887d10761fec39987a5085610a40048ab70b7a4cb46f9821126a24e6c009827b04da0d541a884e926dd366e60f8701000a2eec2d3879d0d7a1b1c6798aa90a5d230638387050e021c0c4604cf3801226aa60fc79d001227cc0538c1f16f602fc6628aa90e021c0c05c8005032a009c07289f3099a4ae41a488bf1dda3764741852300e64e12662c0091c05307e5dd89f3956e27cc26d8edb178319447414bbb8d7a1e74362861500121b1c7798e031cce3bb42fc8aa90e2e3764299852319c12ee62668e7f1ca6371c03a835301564cd49ca4b9783aa379c6ea8abb8ca2371a522c353025d27c66cd8e908f3b3b1c45f82db0012001438387050e021c0c3ce8e03118301e49718195003a03c4240c481018d22fe004800501a2032c7128d7f260a380a3cec00909be029c26680b91d060b3403980050e021c0c055876110da1ddc7018e3d155206546ec80e527b5120606d80e10389092697c8748814f07540ec8de11552381a004c0a701a63a7400480a701a22e5a0bfce5f1de61c0436286bd0dfe18542fc8cf28013001400480a701a605fc38086c50d7a1bfc3818e9d1d8e3bcc74183a5101e2eec5e08eed0ca219c476d8bb909b62aec30a417f814e032c06980c90012001438087031d3a3b1c6bf8e8305b60e9403b88bf018e137c71e80090e0a4ac42d78bac814f230412484810f3a3a0c37f84cd014e002403887010e063a740b98e6704e605fc4f8829514891e763ce88c0977b0fdc5c3479d9d063b1c1248481099a05cc26784d51db61e74776474d967a1d32460d34f090309240048db3118212047799333198a1c0436286bd0dfe292452286710c2a290a240c48111833b1c74188c1049200241d287030e022f0437f8bbb0d3e2ef477948c19b7201c46d98249183e1e8c055875f10fa1eb43c08e831d8e092400480710e021c0c1d288c102fa05ec00680e9032e0a5c14f82a3054236bc6bf8e4502e6013405980929b7307447634c1f9d0636cc00487010e06399c60f8ec69b67092474e4d79874a0d4c5934c1f84e6307a662c27327112136433884c977b19a45de4c1f874a27c2124c005183e092426684cf09aa2aee3808eed1db633142d14249983e0b5c002824903a238246dc480f8e021c0c1d287171781092660f82d7101e1c0c124480f983e0b5c0048071000a1c046d98df900ca02ac3af876110fa21b440788051d8e35e477685a3198a3a0c76d840b092a2aea6bcc071183e0b5c6d98df900121c043818d789bf31bfc34786930d323a0c2f98ec71bf23bc4166847526b536ce0388db31c7a0194055875f10fa203c00480711d063bb426d89f3092a3b6a71ec4df1dd936ce76380090e021c0c6b48e82892b102c24a4bad8e021c0c5e08bb70b0a2eb260fc0050e064bbc60f4cf785964aea60fcec7183e13343b2934e983f307c67b81d100e21d9477f80ab0ec221b44028db31de533de00487010d8a1af438184df13e6399c30a85f9177233dc1e78c1a983f399c60f876500121c0436286bd0e06185471e85f9177233dc1d287171d11307e00487010e06307c7768d799de61c5c6bc8bc09c7b002438087031e023a446b4c3a50e2a2f0260fc0c503a201c426e8edb1cce102c16880ab0ec221b44028c1f1d4a118260fc6ff0be617dc34686991de12f5e43e880e979701ec2564b9985fa031a1fcc2d11ca500261fc8b9900110f7e0559335026100266b483f91c7a00241ef81738dfe307a004ce3d1ad200240388e3f1de6135c6d98bd7100a21b43b080ab02e61af436286151cce1a7c2fc8bca9c7f00141fc870309223b1a71ec701001200146b485a307f238249144db982d61c0c0e48db91c3a387e1b883ee9c134bcc7634db39b6637e6202840b1db6374e38086ff1b8301ec2584db389ae1c0400285a70a364b042334d9b8bf2394a530ca5b14c219c45334d6987f23b1c38180c504912f2e38192e71795))) (q (ReplayFast.packedGroup 6 0x398c73f83e903ba07841c18dd507f23b821f4ce7f04223a640028d530dfe030c060868f0d2602bc05d8e2107ee03543378e2d101e09d477142558dfe05ec06180c10d1e1a4c05780bb025a1b2435e83e903ba07841c184b104aa1e9439c425583c207742f980af01761fbc0028d451cea394c7448dc7101e153407583531d1a2cf43f6827504a912c609684b10f061ce21f4c6ff02f6030c060868f0d2602bc05d812d0d921af43f581eb07060fa474183a50f4a00143818d431a9234ec69b83f706a62c72407c03f07b50fa636486bd02f602ec05780c30dfe0304349868f0fd607ac1f447eb825a0a5c2c787a5807e1a8c1edc64300d505ee09680050d921af4381817b1aa63a6473f83a507b605741bd8eaf00121e861f88b1c87b739fc1d28e990e0a1c0471083f707b61e763808703170e2e543828ee10b0616c45c4466f9cfe3a6438387030cdd12c6744854d09621cd600287348cd70adc04b458f8e0e1c1438182bb0382163c1d2879d0f421534715866b1b051e863808703170e2a141fb82a31ac91e7638087031c2a35cc751819b0a9a25522c7c7011cea35bc7098e8903360fdc2a68960852f001438087031a8a352469d85a1074a2ef20bdce67025a0d543f781d100e21c040bd858f09be168c3ce8e83074a08443d2829f0f420a5c0ae87ad10fa1fac75983f1069622923d2c0dd04064d7a3d0c211074a1fbc0e880710d921af4381829f052e05743d787ad06f63a4c436887d06961e843f588a525760e64598479d8e021c1c38286ff0e060aec2638e83074a3a746bf82a3150e2a142468a828b1f163c77647838e0e1c0438182bb1d060e943c18e9d1dda0a8c2a68a848f07360c2c7c54d02ba12c636486bd06f61d320bdc12d06aa1fbc382870109620f6c06b81d100e23a0c1d282110e761d7c43e87810f5a0a5c14f935f0b1e065c0bd817701d605b239dce9d1c4a3bb406a93d88b1f035c9b444b18e0e04b43828701098e07041ed84b087d30e0c1f444b18e0e0aec38287010e0616cc74183a51dda15344aa8ba3176e2e1c542807f03e635921edc4df0b1d04b61ed812d25ea26aa1fdc54d101e3bca1fcc35301d60b443808703074a08445938b3304ae161c1fc87a487d31c142638e83074a05fc6ec81ef86a6399a0bfc7010dfe1c0c5978b27091a2c82096c3db01861d940968ec31de6496c0f78dcf0d921af41c18e5f01861d9477985f9000a353c36286150e0e1c1437f870302fe2f245b9854d02e20d3c76689951d5607840ad81be83df030c3b28ef302564cfc2a6925b02fd04b676d83db01861d9435e86c50c2a1b2409683831de60fec0f7816f1ca507be1a983e903dd0fee37f87030f060e9439d412d87b6030c3b281eb07f604b4744442ba6c202121fcc83b0ef604da1edc79d07f226ac36486bd07b60e0c00286c50dfe1b1c30a842b1a9e3b0c72f8ef31b9e17e4328817f16e615341a78ecd1d560574297932a88571af41fc86c50c2a1e744d586c907b60e0c38183a50856398c6ea8ee526ea0d4c596442b8f3a0fe44d586c90d7a0f6c1c184b111761c0435e86c7085522fe4a583d112a522ee1d288bb0e021c0c4cd88bf164d266e35e86c50c2a1bfc38181ef1ce224e63288b4483df1bfc38183531bce20240f748bf816602fc35e86c50c2a1c1437f8703165e2cb4328848d1ce22c842fb84c709863c0c01f922e9177001437f87031a8634dc5ce8d5c89630e9436486bd07061d342a684b11e011e761fc86c90d7a0f6c1c18e7b1ca6371c1a987839d221b1435e861513e21c4c5bb47679b8a0d2c6e647398d921af41c180050e021c0c6a18d371a9e16846bc43db87f20f6c4d5458f8b6e168a1fdc3a50dfe1c0c779865117a61c5c1fd43db9d060fe41ed8ec31dca0e94389873887b71af41fc86c51d060f6c30a86ff0e0613a472f8ef30bf219440bf8bc902e21d9c4ca44e9874a22ea258c65107f50f6e00286c50d7a1bfc3818d431a9e354c6ae83a50ca20f6a1fcce030eca3a0c7638edb1c7a153438087031ad10d560028d56825b3a4436286bd0c2a27c49a3405b80b60b341658e5e80b70fe473d40099cc60d2c75740058e06001409692e5025a001438086ff0e06002403d8cc5032a00a497d84b080131c04381835500f200140ca8017004e2aa402d812d156e24e477987a30b1e4c1497e80a326ee08ec19280090ca20a8c6bd40098e021c0c03c8005032a03949718197025a091402d8009013e367c274803105cd1dbe42f876e8b1f002455b89b30ca21cc21aac12d000a1c0c2488cf2801304b445f87830b1e01ec00287010dfe1c0c0048195005212c4062879c8013163c02d80091be237d413982c506aa3bcc26b85f91649163e096858f0f070014985458f825a1e0c4cd93a30b1d266e06980d1025a002496d8dea8f0704b400287030f060b041f547838f064d3c49cc703000a124409647838f0601cc03a8e7e8f072adc02d812d198a1e7417087a31de602ac3ae887b0e9213a432887831cc51e76381800507d604b202dc05b02590d4626f8172825b3b1c1a88009025a12b449c80a709b61e745548e0292731bfc380807b000a1c0c49c8cc5032a163c01480e50962133426d899b152a02aa4cdc76110da1ddc6ec93db1dd924e65548cc486ab002400284dd1ba600a49498e0282eb134c779412d86aa) (q (ReplayFast.packedGroup 6 0x29e1aa80110cd6002402b80df0e0a16dc03a82d703220a7c0ad86c700d611a41a48aa902d61c0435e8351099e11f4297859d014e356c09681ef267237641fd8e8310761ecc14c820f1c96383c6678e4883df1c0438285b70d7a2aa4363852f0b3a133c1a8807505ae1ad428981910d8a1bfc09693390bda07bc06186930be6376439a809108ae10149b2886d106e3894380859d099e3bb477485230b56162c2468c828e6b4ed43bc885f100e12c637f86930be6133c9a58eec83df01e4380870325c60654048817f8052115a096caa90e0e1c140e287831bb24cf49da40098022002455486c90d7a0e0c76381db260a2adc554812d02da2adc38284c71db605f60f7874c82db05fc3b3412d82ba1d3400287051a86354c69b8353091a131c0be400980123b1a02dc16d0e9900260088aa90d921af41c1835500b63bfc09680090d8a1b2410e87350d3612c239ac05301be19ac0358aa900f21b14363847b02c6105c078802c8cd7010433544b181be2aa438383e9060d00261aa80df00a62adc554870500861cd434d83db2462130c2588e211dca3abc004937507e62d0a39ac0790e021c0c1828739018234fa335c0790e0e1c143808703254d12c63a68809091a12c40be412d86aa056c38386b50d9204b41aa87050b6e056c06f8aa900f21c1c38086bd0d8e010c39c869b246214bc261859d09c219ac17f809701821cd2335c2fb056219ac46047398e0e1c14182830701820ac439ac1c525c51a3e322869a8cd7079c0e38ab7155201e438387050e021c0c3c181c5032603943358e631c423b946ea8dab1dc235ec1a98717033e2542335c075101205d4055876110da1ddc09784b186a6394c3288e7087f71dec097816f81ce36ba0b6c48d02de05fc0be405b85b6004455486c90d7a0e0c1aa80df0e0e016c0b682ff07d30af4177ca7102c507be246817c82ff0d341a98e5a82fb05fc59b416d86aa1c1c35a86c902b604b61a283a080b7004455486c90d7a0e0c1aa80df05b6016c7418073156e1c140b6830505fe4ce434c829f098e04b47318e211d5e3b8c00483f304f22762096c7830e9a123c246816f03aa04b4000842b1afd05be6e28dbd1b9a0fcc1a58b3682db0d5416d8ab7155201e438387050e021c0c0ad874d267207140c980e51db6123c3c187070e0a07149d98dd9025b02ac3b0886d0eee07bc09740119c063b1c0be83a502de004409686c90d7a1c0c1aa815d02a20df40b683e905de12c43358dd485df1c0c75f8de707e20d3458e416d85be015c36486bd0e060df43a682650c060bbc0b683fb1d3219ae75793f30f410fee381854d0d1e3a8c4d489d682fb00440028d4502de39d438386b50d921af439a8e7907e205446e3837d02ae4fdc1a08b4913b20e5c561416f83a20044096932d00ae1b2435e817d00ca0fec0b7866b053e05440ae837d2572082c9d387af10da1ddc39c84b11baa4fcc9d4473983a23afc6f3834d275119ae070938e82df00146a9816f1ab90fee008812d000a1c1c35a87010d921af43818d4507f638dc0a88dc702ba055c07593f7275239e419f837d1b3e1dcc01d832710f62b04562876902e204221fdc15d07f505f6008812d000a1b2435e870306a205f47718d531cfe0e940a88dd502ba3b7c75793f306fa1bec598417d825a0d4400880e105ae074499680570d921af40be82cd06aa19ac03b815102ba055c1be92b904ca082c17f83050e9a0a7c9c893a7018e1ebc0f0886d02da1a3c3bb93a08d1f15340b6834d1d7119ae38284c702ba0d4407082d700ae1c1c36486bd07f60af4181866b0032005495c826106fa4e44337c1dd018d19ae36286b506a20fec2f680e100ae1c1436486bd0d8e0544035837d02ae4ae4289847d0b1f00ac22b43fb80ae1b2435e925d02a20df21a8c2d70dfe180c9e4417d825a00440028d4505ae015c36486bd0d8e05446e3815d27ee3a1c297837d0a4209945b1860326ad0046763817d025a015c00286ff0e0600446a98e991c4239fc33783f7074a00fc06b8b95171e1e741a88ee50cd219c45c88b8d07b61a7212ac13b020105ee109823e802304b40be817b00224d3c741825503a21c1438086bd0d8e16dc2ce852f02aa05340a183e9096238bc75f8db703324bb212ace8307f60e947518e2b07ee095214dc1410a5d004609682df02fa1c1c0bd81d1095a4cb402b87050dfe05cc05c80b309be163c741803f0e761d7c3b0887d10da1e043d6880500220a6c34686a300d6098423d8213098619aa14dc0570be60a5c234806a852f133c230417b800a352414b835102f505f67638edb02fa3a0c0b78ef282fb3b1c76d812d05ae1a3c26f932d06aa037c17f8e8302fa3894166829f099e037c16b86ff0d2617cc02b80cd0e721e8c01f840b041e01ac9d384690f6a202c230417d874a0b3414f84cf03a202ac3af887d0f021eb414d93a7001a000c107817d091a10ac3d1ce45056235fa3c1ce250e7303346bf468f9d8e3b6c38285b30d7a1b1c7768e83074a15342948bac825b380c0968ec689d3014c021806a82ff05fc1e78b5689631bfc38183a512710fe60ae835487d31bfc38187a327622d1212ac7010dfe1c0c5c38b8f0a9a1944780412d825a13a4741417b800a1bfc3818d5d1a8a34ec32883a50f7d04b60e8812d0d921af437f817b0182030c34985f304aa) (ReplayFast.packedGroup 6 0x146228ac6d50a29144636a85108a2f1b5428b46618dfe198232ec6ff0cb901ae029806a86831b5c1a043478dae0d1a19fc6d7067d0eee38183ba87671c0c1d9474d80f2486a0c7c079031d063603c818c832701e40c945698e0215a2008c48900211cee36b924e8e73010c9194735800a3572398c0051ab11c560028d528cd700146a6458b800a3522258c0051a85123e0028d3689170014699442b800a34e21fdc0051a9d0fe615a870e87d34e3402e417d853e05f21a8c5cf00590bbe43187ba853b034c98141bd856a48820ddc1bd0e1a06ea133c3c3056d05b603981d1074a05b40bb41efa6f207d20cac7af10da1ddc0c8c1d106a64ea20bec325047505d60f085a682db05b414e416f8b46169427a856682db4dac3c2412d90761fc208ac27104ee3d3a02dc05b20a20d348a0405b86a60d2c833401180124e8c004870307ce1c0c00482d90d7a1b24008837f03d20faa008c05b0e06002416c83eb015e02ec05a92bf25e61c1c38286c90d8a1b1c0088115007e4ce4035815b043a06fc080802d012a10bc26141158e06002416c83eb015e0bfc97987070e0a1bfc0e082bd02b64c9c08a872712cd004602d80090e060b641f581ed000a1c0437f85a10021029e43d877e80b71c0c00482d907d64bcc1aa81ed0186016c32887651de5016e38387050e0237cc7098e890a9a056c2d88e87037e35ac2d589888023237460e4009800a1c1c35a86c90d7a1c0c0088aa90012029c1be8ab700b6354c7618e991d5e37549f9805307e22c740968e7f052a05bc15d82b714e200fc06b82130682098c03589d904820a243208ee2825b1b2435e80111552029c1be800900b6375474c8ec31d5e0fc40968e6280b700440b586c90d7a2aa4053837d156e002403c80050e021c0c03a805b03b64c149718195032e06a4013801d02da37946a78e951aee369c06e80cf006e05d473d865105463bcc04082df099e1d5c063826710da137c2f9880526963b320bac16d1cbe029c0b68eab00123a54138801102d637941a7870100b6076c98286c90d7a2aa41be8ab70322278424689da82df1c0c53c8a77079e29fa0b6c01115520024053805b03b64c1497181a90d921af41be8ab70e9a123c246816d095a05bc380870300f2065400e80270322097c0be82df069a4fdc3288ebe82df1c1c15d80750e0637346e48d8b1ac2371c1f88037019e0a8c54f8a8107ae10aa0b6c0110d921af455480a706fa2adc02d81db260a1c140b684c702f9016e0088009014e05bc256805a82df05ac03c87010e06379470e8eab1d2a072c0ba8e7b0326065c26792ec825b0d3c13889d880b7004400480a703de1b2435e8aa906fa2adc3a6848f00b605f40ba92930182079c096834d02de38620bacaa902e907be00880a715520bbc0c8c705098d05d60788162814f0fe405340ab800a0a8c6a240a79d8e00240088aa9000a1c1435e86c7014e354c74c8e211baa056c06a83f71dbe02ac0f38ee10b6214b428f85ab181d02ae76f8aa91baa36ac0738e210e624b8c0cb81f50f2a21b43bb81310a36147c9958ee0814f002405384ad002202ac0ad812d03aa05d406081e7099e05bc6c98e291c56039c28f835082df1af455486c70a5a1c142d881d5032203541fb807500f21c04381816f0326065c97541918e063a84751851f0b56303c5d783cf19a905be02b802701ca097c1a4816f025d05d600880090e0e12b4055812d03aa01e438287010e064b8c0ca81c501ca035c0ba819103de0d460b7813083df38a428d851f265638aa0bac057099a031c16f8174832300449718197001212b409681d500ea064406a83f725d506460048e9c82df1de442f876303dd04b62458010815701d455480051a921f0469b8d3b03aa0fdc0968d3501ce05bc0f38d5909a202ac3ae876110f621b43c8877703f204bc09883490b021d320b7c005155234dc03a870125c6065c0fa87950f2e21b442f87770ec604c4055851b099a13442d38d58825b00146a28d490e0e29c40788d3305764a4c15181e7153e1c546ac40a79d8e3b6c008800915521b2435e83830e9a2adc24780a702b61fbc03a812d03aa07bc3b0886d0eee0d440f383e9032e05bc0c843e983aa01e4380870303264ed40728353026239ac28f8e6c86a301e4380870325c606540cb80e5032107be03a80ab263e3a720c8c1d50eba1d8443d886d0f221ddc09783531cae38449c18800825b2aa46de8dc9039a03541fb80ab0eba21ec3c881f903ea37742d581971bc2079c97140a78e9a2adc24780750fde2aa403c80050e021c0c6a18d490f8234dc69d835303aa0fdc055875d0ec221ec43687910eee019469a80f1270e064a032c0e7025d002600482d700ae004403c80050e021c0c03281db01c206540138017257209849cf830507b6355a032cec70012015c0088aa90e0e1b2435e806506fa064492e83e880cb0044004805700ca4ae4013929303ce1af455486c7156e0d54296815b038e030c38187050b66029c7108dd51dbe3b842d5851f16be2ebc1ea8cd4814f04b455482d71bb23bb46d784b10a46039c92a40659db601d400482d706aa037c008866b00ae0c1434a8191053e056c1a48aa90e0a1c0435e86c70b6e029c03281750d360f6c130852f1bb2082c2ce81d507f620ec3d98861025a0a647488e890e2e19ea096cbc11de5))))) (q (q (q (ReplayFast.packedGroup 6 0x67c7c54e218332066c7bc4e1d833a3e7a463c721118d38568548fcb033a4072709c077071e38547098e199f96066c86c4e1580f242a4709c3cd07a2231a708d023215a06747e84e0f85ae382a510ca2f144210845094e0b84260982704c20d0e5d381e2fc84649bfb03ac1ef4df981c237d60ef80c69be703846f8c1e1018d37b60ef8d9a9bd737ac7aa8277227537ae1448271050e3cfa6f3c727187537563918dd49bcb1a846f0cddd1bc21c743908c429bc334c43958c469bbb1c8c38d8dd58e4e31125cbc57709da2e5a6e7c5bd0bbd373603c92588eb70a8c040875b2725124e328849287630ec41f34dc985b20fb26e3c1cf02ee4f340984dc5854608449c94dbd80a200b26dcc5cb1b6f1bbc3684db389ae17d42304dab83c603dc0a44da783964cf409a4da186220f141a0430781b6025a180c30701620c02586c57d012207124e8c9d1161a274c3178b0e961b18e431589ca93a32c644e886331619367e04a82ba9b370b641f74d978ae616da6c9d145069a414a6c5c5bb0bb5360e42085da9aff16ec9b74d7b8aee16c26bcc11b068135de2b9870e9ae715cc2884d6f89ea158a6b5c0f1031935a636585ea9acb13bc3ed4d6189de14426aec5d91ab71fb442c4459865a1ab42ef444f889e006c22c4d59881a11426abc7bb0651354e36685ee9a9f16442d74d4d90661e7425c4d498ada13bc2894d45862649626a1c81d1082176435585049a7f08d41a24d3b8c8a17aa69cc6f106f934de27685149a6b110428c4d3381c216bc0f0924499e71b2c2f685eb00a2103c2284ccf89da144a662c3110685320e3cb87b6983f111c2f74c1d8de2050c1be4bd38b8619725e4c56f094215825e1c6f1028614b25e0c5c700592ef6418881f0a0d2eee2e385c500592ee6277856097330bec5cc4bb7877e1c3a5d7c20503fa031a5d6c12506892e8e08e851295771f843c44aa9861a0eb202dcabb00b62aa48a64b9d8b7a19625cbc1250a252e462738552971f01dc06c80c6970f005c11d4b7b8e1a130a5b9c56f0acd213642685fa90bf07d442f808096bf012c04a4b4597963704206923c967b148c4069253026d2cde01b80cd1666019499287529667067c04043d9858e0fdc1ec4b2f8dae1b4c1204b278b921972592c0cf096a00e40424b218aee0712124c03508de1184124805e958b42bc812819d1fad2b0601f80949577016c8374aa986a60d3c8db4a958b3613d42b04a8783c603dc0c64a858aba1d32541c34d025d29c607e83130319291606f89f3808a48c21f4c3f7039a0fa24f8c1d51489278627a856b0b2215824ebc23d047e0c541a048358596084441a43518ba20d424d9c26d19ed26ae2bd870e935301cc16692f6934b0f1419f499b8aea130a4cac35325aa06424c4c35301ce4c4467b4967882211424b0c153209925563f888310a9d254e16c92709297139c2a7493987e60fa2127c20d17864b3c12748dd86220cfa460c2d905fd21fe1f583ed078221fa45dc2db05fd19be02a866e916716ec2ef48a5874a07440bb488387da21fe18c925890fb0abc33186cd042e170c1a0824090f70b6499c487383da2152436c5c90cc521ae27687da90d3101c22f48658d02031a431c0ef02912186028845090bf4dcc3c9485b8822115242ac2e1248510762e18662845710741154851810204243b68756909f02c405783ec909700ac2294845a49608fa3bfc2e10d2105e609893cd02f119ee3bf867a90870d249c247af8af21c3a1c0c3810f5d20f611d82170cc520ee02480d9056a06de0db809290730b841f64837a64a1d8a411c08110461d5a41ac0810eb60a62415c2f50e560bca0dcc1b703721c3a208c411081e1b42414c05d25a21d8a0b6c19d02d9208e9c5805c87034e5c67b416d81d205b21bcc3790d860e0240cd35508c1205e06693629027047c915416d859a05b2407c073274d125603a8494901b13449a5480980de365a402c61724bd2006909920e80cb072c03247ff80a6203a1edc05307b51fe60e58dec8fef01bc459479f85961e7a2d0c0050b411fce380924882ef01c40bb408580de021214cc073053105e60388178810301bc040449380ea124a041c06f01051fc643988688fdf21cc42747d990e61f623f6c87310851fae43f88128f1721fc3c547df90da1f7a3b6c86d0ed91f4e43d8ed68e5f21ec39747bf90f620323dec7f90fed1eee3fc87d28f6b1fe43de47a98ff21ea23d9c83d10691eb641e88228f4b20f440c478f907a1e3a3d1c86310b51e8643188508f3b218c40b479b90c6211239fc8830e7d1e5e44188548f0b220c42547838fe620aa3c0c7f30ffd1dfe41d88608ef3217c41c477790be20a23b9c85f0f2d1cce43e87328ecf21f43cd46b190d61ac239fc8650d61004e39f80128e671ccc009472f8e5e004a1f4c0d107d11d961d281d1059a0f623b1c0eb26111d8602b92b88ebf0ef493e475d80a248c2254c07b0951026e03b809a812f01dc04b45ed8da617b21a1c6d706850d1636b834484bf015c12f44ab80f612aa257c07b095d197e37f865e84c7015c131426180ae0982132c05704c90ed638183b48a271b5428945638e02158a331c6ff0cc5159638085648acf1c042b345618e0215820a4c0550291025603b8094812701dc049409980ee02622f5c6d30bd517c636985f08bdf1b4c2f745198daa) (ReplayFast.packedGroup 6 0x139c282513b8abe063a898c1cb01aa0f7a85dc23b0bdd217e066885ea15f13fc3684f91833e06647c850a98d821b3c1c150a383ae4f6a84fc10302c91d0e3a186fca0df15bc263505385660bfa399c07304221cca828c6f107054136365851691eb015c37686108b4315fc05f80bb00aa014c00f801d0d8e1af4380848f1ba64a4c29985230b4223d23fcc3530ff1409614a9214a0470f040c7424b81a2092a80ec8250f760cba805c6c30a651d0e3a18504849703ac125500988e611d49024ffd844e3fee1978ff19c921782127c26d049d3f060298fc10b153f5e0e581f89f8302fc02b8053003e374c008c0110e293dae7b584b51e21092e0cd824a800f201c9ac925126ba001c0984f9f8b8217b27ccc6cb0d7e14ba79fc6d71e7d205e326864b0b8217ba309c2c900e2205a307c6130d7e183a78fc46f23793c560058466849701bc01780830eae1d4c9c5933b0fa60174125812e9e27128432e4f098122132a6fec1cf1bf93c1e1128d509e0b3c1c78a8f0503363c4a783cf071e12067478f4f07833e06647834f8f844e17827c5c5bb0bb13de629090448493101c1244f7784d23d42726c26904da3d4a6abcd571b150bd672682f49ee70c2c11285bb1b161ba49634f5589da14ba586c3c716193d3e1de870e9e7f0f149124f2384e609b48834f03846a3c066a9833e9dff170430847b38e161eca1ecc1cd07b13bb636586cf04393b9618c83bf07693b8e2b881c49dc3101c235845e9dbf0b4c1284ed78036007c012802b2432145270fc2dd1c3d3b5605980b10d251e1e25e875b881a12a22aec1cd07e64baa006c55d2521000e946825e80030e94151800302ee0004006875a80071e1c98b93cb0eb2203c00180809da3024c04b8ecf878248923adc2c30eb53b3620a86d084af0b2c12b4ec7835a35aa761c56f09322a520bcc1cf01d606640bc4ec181ae01aa590c3c703822c8407892908cb7137432d841509553afe3d1865290671e8c4194eb98f2e1f222eac7c90f761cfc43c85d50df93abe80985211fe13aae02b82610046031a753c30f02e249b2416c82d03453a9603f8e889d4713b4750c6f10da13a7621188858b7a1762353c6a70d52221274cc39f1b4139ae2e08e6a9d2f1e944234d598bda17ac0288d589d2b170c32f4d5d8b7a35743294e93862e045c1a24e918b7a20fc3cb86529d1b10cc222802c9d13069c93c850882ff005c0bf4e8784460ba41564e7f8096026a436c07b10d939f689891410ca2452a73dc5bd0bb6355e6ab88489cf301dc11a82bc9ceb106428a4e718ca244f2736c34d21f139ae32085ea9ccf088c2f04e639f0212d483b4e618046097a72fc5751c211ac63588e5b8f5a141272bc57d098d394e33f869c9c9f40247fd819b1eed392e2ed8e498f361f3a720c30b065538fe376852e9c5b15cc6674e29a00a066c7b94e21854a0a847e04e19817202d403d80791c6e16942b24e139f4e0a8c8844e1180f601dc2634b2f84462b162de85da92171b341a248cf8e4a1c6c48548cb8b7a0a5432a48c7891a153a3f4c07b00f215b43f448b98b7a0a542468658910b141c41ec32b0f7620923f4c4ef0acd01b603687d88fcf17f436847d991b21c8448c47b3965e0af22c4c7a30fcd109e3cd85d886bb088c6c5406d80da231c1ae88b9079e22d2036c06d1c810f4e70c90a880db109c71f80b5016e0f941e98427118e00840a480ad00f601dc036858913c215b410487b3029e1f6470c838f11551f6603c90b321520e3c71647b380ee01e41acc7b31c5101b636f830f025601ec03b807902e23e2c85783ab0fca1f6440f8359071e20f43f485730aea01b446588c90206139c25a85088fd301dc03c8f8b016a02b410488cf2122067c7fe81231c96232a1e9c0b50042052471b83d30b111f8e814819d1fb51ece710900b033a3e622c4c727119913463f187d687a702d401081491c26333c21388c7016e01dc03c83e500da221445a817111720f3c7fe8f8b033e42440a990a907322242036c3d300da0d761e683d511bd01b60958e3f02e21b7c187807b00ee01b403c8ac507563ff484f8f8b0fca1fa401b819f0fb21ecc393909106ba232c0a882cb09ce1514791855111be032c02f84d10b124c821e9ce3f00f205c472490a3216605440a982cd07a63842714ce292121384603d807700da01e4708900321763e447928391006e032c02e8749099e1f4a173c0cb05ce0172724c07700f239248014e4b80ee01e427385430a0e392684b819f1f21384e05a80b707de384a722c2110e5d384e0a5814f084e384c720c7271169384e7098e3f8e4e221a709ce13115538f685990e103363f6a71bc07b00f238be27a85668fef00bc02f93ab0fed109e45b84269c5b232c2a188ce921301dc03c85770406070245bc72711571c6c46f483d907a22d41ca88aa907b0e3c1c588ac884f02d445b88c7016e109c1e383c507ca20f245bc07700f2054c0a781ba907b01ec03b8015116e236445488af079a0e1c8b58fcb052a0a94489883d2219109e4638427040623643968908884f008405a81492502065c03b807903760704081811b029e05342be857111ca240c45b88f1115e109c1c488a2884f139c03d80771b0a1f443d68509083e1094213890d083a244c2468fcd1eb645b414a88089c57067c0cc8f8e918f231c45e4e299ffa)) (q (ReplayFast.packedGroup 6 0x1c844ae5365a5324b4a953c9490e42250a94cc57107824a9a25bc4b70ea93b362098ecc896f4b049c984b695632afc38f8ab0991318fc9a8860f0d4240249d244b7a6224b042449299273212dc38f939b0ad6322403f93651a0d322638f8c88a7374b04988939909124a649cd935e896f4e6424492c126224a64083939d0e1a156492c83090632324c03f936516e24e7c19587cf0f3a12da9cfc38914ad4e769cc848925824c4494c8c93273701fc9b285af1a1126be11289aea7334b04988848925324e6439092c115394e669608abea5331c9c38d929917f601fc61a9365844e10949b253958a72150c6665393a1764de425550bb8056006c85d5379818a02cc9bc538d8b7e19c4329538980fe12e29c3c2e50d3d4e1635c870ea7071c6c65e53818f760cb29bfc4dd018d4df6691871f1a0d4de617f92b4a177105420690baa6e317bc2f6864508a14d3e0248094a5834abc993875525824d3a4c8c72513214d3e98d9311269e1b4c9b89377820e4dd69b092d38e4e4b4a9b8d37526be4ddc3908c33084a4dc41128a0ca6ef348c2129371044a29a29bac7270e362fec61a842526da4dc67c8936f908e21243dd87ad26d60cb29b6c225141d4dae3578508a6d31b7460c53659f223a5c25c536387122832613c725184d4d864cf872112d14d7e5fc872119254d5e1ca839714114d561cb89faa6a3170431f85ec93830e644e0534f8ad62eda9a5c56b0b5d4d1e683853519b54d162129264a6871bb430553418e060c646dc533f88fa011424252c18ae2060c960533d89ba1a4a99bc57526354c9e2b793269107063c44149838a72260a99ac31907c60eca999c2e10d3d2ede3818bb6a65f18f43128a50a65b161c2a7532b81860fb2993c5af26354c8e99187210e363082991cc230e4e34021d6d27707594c86556931aa55f4c7c39092aea63f302c3938cc2955b15d42d747558eaa1c84556531ba6364c7639287270e3630b298dd3150e424c5e3968d14a62b311c38f8c2aa6234c44989c7271d454c4658d872115c94c363d18b9ca617006c1205309829614c2982c4f700594c0e0a18530a5f707ec06352f78a124bd63d68846a5e3105420685eaa5d713e401652e78d961afc29452e5887a39aa971c1e325bf03dc0c74cb990e21f2c40e832b0d5e141a658ccb90cda32c296dc393070e27aa685c6690ce2342a659c6690ce232ca625c53d0a8e312a96cc02d06422bb627c86d0900b201457652d589ce2e4493a8504a5a71c6c4b552d187260e5453152cf8d661c3a95ac4dd0d3d49fe43181669a1349fc390872d1a1149fe61a871f18494976390872717b12aa6554927f1aa132de3338cb6985330a4390872d195130a6600871f18152ec61e78bb08cb31fc442c86588e531ca4395872d25691ca6394871f0e3a30a2394cc450e5230b2585d25d16161c8456d52cd8846499a960c5630d721c045db52bf870e390295dc43f09954ae622582370bdd34b6696871d0e3634aa696cd2d1a5d4ade0ed80c6984f1c9c61352b59a261c8461452b38a82150c4b8501da03a142a958c72d18164abe38d8c08a5271c6c61a525d8e5a1c7c5734c5d8a82150c29a8c5ca49f0e840b1513b994e1c6c65449918e3626427e0c5430a6a2c02791c1db04113c262a0854315dd3b465728ea38e362b9a590c5771641000616380009c431c0c76849a983a226a270fc03d24b9384e7108e1283ef03440fb4b3d83ae2cf24c4c1d51311265616889949c0f1b341dd4df981c2082242ac07710a9371e13b8f229af71b547514d79840635ea599c4d71c0d24c616c8df8908703ac6e34839806e2cca407c2cd101d1256267849490130b3c9cd47ff805e20223f9c219249d1f060f389308e2b079c89d45a1878a35e2258c57d1e11123e0f48e1e87df07b441c40bf81ae1ffa002c0050fe502ee3808703032600a437f92e1018637040f28008803f1c0c37f80bd003a02ec949932d00aa014c247842b01d6007c38080bf1b821c542678fc100ae12c416285a10e62169c28d81cf00124b7c3e0884307dd49e61899278801b079c006520f8bfe483a73cc3c31cf13a6608d8e989d8300fc7604a8583ce2a12954c0c509554a9e0c185630d9e496293ec21304bd49e61de83b286bb187c1ae526d85ae099292fc8410f4d4976281810aa4b7009c00b8240a0a70b5c06d9052836f03640db524f86be098a924c21304c5490e2e185eca46b1b3c1bf523180864eb2231c40708c5218e4318168a45f137c0f685a284af084412b5097809a04a27c8c4251b9d1f8e3f190b29c3b3e4470e9096a45715cc28952258dce1b743718d28a42b03842da462d8c5a4852804c6ef0b82182a402d00910093dc606f830495db40247b8496f95da313c083896ea43748546388639142d485631d863714a9284621284231421208e0178822801b03fc006485580a6035c42a41ef81d6066c06681ee9583035c5604f0389de158a541c1e71ad525163688411127b173401648238196208a0f7c1cb07e607bc541493189b6157c2d1491d87863c0a48dc91b123a24c4112893c923b088411189449237246c49382271239484e2bb83c70e1d017601880d300b924e60e689388d1b07a41f6468b8d160314346520f8d7e1adc36286cb251a45b616b8260a2d7012c0494edf8bf23b7a8a6c5790a2d45060d58094a27b) (q (ReplayFast.packedGroup 6 0x3c22a59c13f02c152c62bb931aa94b5294604528b8de24a2aa57cbab1aa22bea72bc0911cad52b608d8346a9571b3c1bd4c0198022d6aa54c54316452bae5758beb181215046154aeb95d615142a18be2a94f31f466185411a2946662a2854318d544d66238bed0a8a302a871d1bb231a0fdc86e50d587e20fcc86a50d7a1ae0fc41fe90e2a1af46641f990d69e9744d46e38f4a96732e0c1ea8b38a94b28d41c98af8a8330f441e78b309e6b07ac1bc4deb9bd60a3414482791e694bee07980f50da14b6e37f870e8403080497d427584ea44d413d8f4a98d3506458d4baf93aa4b6c5074b2198d230ac1cb8a0295b72c244e4839915b5022e5d780c701162c820a3c599028e14caa51ca650726310aa50c6db19c109d613a828b1e6d527e2ca85b495972b0c565549d83da21fa9b1c3c70dfe5032565d36315962b941c689d2a9372b9458c82f113a550362bb870e95875034561549988ae11faa4bcbed0a7e306262dd23f168a125c9234c5198a2151429c8c5a98a3314429f8c98a92b2f7429f8bfc9fe33fc4194549382ae11fa97ad2f5243952465a4872116fd523e3908b1aa91b089c11289b6a91716f432947f99e5a412487b9107221a1fe48644a1b8c6218cc3158a1aa9131234642548790e21bf2a42c64308f9497e185925ea90718cc505548189ce1394606546d884a51b2a3fc42526bd324638e8c90a8fb2a743908abea8f731f4a3cc72117d551de98d94758aee3bdaa39c22314d151c6a2c82aca8df02cc2d3546d88463122a35c4230c6a399aa34c4e709d63272419c8332439519e29e8c96a8cb1bb4368893d8b9624f21c5c6df0715335629c8cd4a7e34fc401654038832500aa31c4350a2d5186028845328bf00ac11f544b8d5e1542a18cc210726291a9d3c3ed05c20b743074781a74e20fa2ebc4f71b711756a18883e88531e04214438b86160e2c39f86b10baa21bc19485d70df94cb630d863314990fa613983e8a5eb512c6e749b9844e26e2689d2f51f211d1e3a3883e9a1b12349964d0b9a16343468949b9937229d2663c5830b0a331aa2ec5bd0ca9516e15594598f6a212292fc2271cf50a4e92f8292a8af09342fd545589b6167aa29c8330ca5514601584fea89f142497a8884a89b18746c5544ba4e620faa24c425227a511e97a85e09cb7109472d5445883e47baa21c0490475510616f8002a87f17ac028823aa87b02cc2d2543b89ee489aa1cc4f7082d50de26d8bcaa86b13dc3685433a4e61542a18d273284550be066937310714eee1858221277550b674685eaa85712349c64d0d8cce3432a14c4db0955509e20f9266a84b1e7441050518286414296ac48d25a9508e273921ca84300640158450a83f050c29d4db78da617046db541d886e17ba561cac3071e0e444de4ac393760e645614ac795b60e3c5634f099952151c62a4c0196d615045a84aeba83a3002574cae915de2c242a08af895d32bac784854715d12bae575854515ed50762a38bdc96b32d642a28b4ea81f50349b1d40f070e4d8aa06c395072e0e2c4ec53ff872a0e5c4fe4c69872a0e4c5274c5d89b61692625d3ff281914ee6348c5d189614ea653d415076531a6653941d18d1329e64a8ca70a7e3132a0ec5390a8a3162634cc690a6e334a29dcc9d0a76314aa0dc6d90dbe1b6c5bb541995ce0e644ea541780f20eda8f0d1e10b56437aa0ac31f064200b20e1c07900ee070aa09c201038a035c0b054118b8e0872a07c9e907262d22a06cb6b070e30aaa05c3a102bd5026369870ea80f1b4c381831f0b8e1b42a02c68b238d500e2718510a80313b428853ff87160e5459f4ecf8da63b3a996c4eb26594ff620684aea7f7011c0494f6fa3e211bc7b752d1a5a230fa9fcc15b090935862b68d60935f089c4d753f785ae1a729fac4470a214fce506872d149d4fc637785cd0da14fbe02380db01254fb62c3858319a54fa61cc89c4a66b0c6499a80f124b14f969f284b6a7cf030c0c753e5a6364f8e2b985aea7bf1b341d953dd872a0e5c50753db8832145a9ecc56d09de14446a493d7881a013c22953d58b8218fc2f553d397f601fc54f53d18dda1b429e7d39b1b9d4f36725832ea7970c641f083b2a793137435047ef90b21fbc2fd53c786320eea72dce5b11093a762118e9d1cb7396c42353c58e1a15dc0c79258a78710949d153c189ca33224d3c227044a269a607c7250e4e14e46074c258e4a1c9c61253bf884a4b529ddc38906513b3e3818ece896f12dc98d8d799af24dd29dbcd230e4230ca9dac05108a9350e2128d42a767087c03e82bca643067425c44b7a64212da9d8c0d901254cd618c9259266a063a9d6c395140912de0cb84b7179612bc06280c300524de49d5c3bf11054cf69cc933c9107063c44183b6a7534b4c4cf483d907a142a9d3c4e50e7d4e8e083936f1b9d4e863938bfa937308944dc539f86161ba439f4bc18be217b42258bc0a73b0c2c194539b9c920cba9ccd3b70d454e4e9e286a2a6cb1bbc1bf532789ea2f0a25bd327096d4ca636783baa58318c474e52a78c861a6a94cc4b91d2e177a892c4b91d2e22124bbc2e512bb199434f493b8092026a25bd2af253212dc99492c127264b0494c84b7254e4d9449d848912ba267c39089630b7a089c21293791f2212ac41f802b003610343cb8243224a1c44329495d92ee) (ReplayFast.packedGroup 6 0x401e36094aaa00730ec5c683d516853ffe109837105ba097a7fcc5212abd3e6e06580609f1b1ba4126956e9f1315e428c4f7d884217625d8cc15176233a27bacf75033a06647cd4f759f1a067c8494ac995923dd268fcf7d2006066c8084d179ffe066c8064ac99ff2066c80346219f2e06647c446198c42347c52a8a650c32297253dca5513a6089c4db4a5b8442088c58746219a2e296c529862114a129ae5358ac9044229ea535c225044629aa52dc61b0c56296a68bc6270c6618e468b4d1fab76347c3118d18ab77187c3178d26ab7318d468f4e619cc2031a3e2c7730f8956de132826106d64a32adac4db0eb556ce2a5818ea5d30b1c9745039839a40e2ad8c0bb08550a5e2058296ab5f00bc02f43ab861e0eaaad6c1e7031956ae0f88d96a08b41241a59044ab53010c2f58240ab4f47848ef4d039a0632ac2a18d18a41f483c70785eeab4b1034a1455a389422dcaad0c2df04c9567e2c985aeab3b041c720559b8286059aaccc123068d0bd606982f500c1090e0288242ab2f096c11d5595a98200b40888340ab270ef41a25515873e0c44a8a9580ab23048c28a558f824a3682ac6c6cb0ac6159c20a942882630d5c1ad81d50261562e26d84a8ab131b3c80554cd8dae5332ac3c5790995197695a86810cb956163868512ab070144a7d5581873e53c293bd2770aa12ebe5d7958107120e4c5a5558195ce0e34566557f83b60632009c80b002555f694682629dc31354770557b899e102c22f557981ee1c52781c56d1e0555de1a991baaaeb172432f481989ae083440c40ed81da039c2835573888234eaab8c30d0e7d3cde2fc8f36aadf0c3c1e68356aadb1bbc60086cd070555ae1df83b2aad34f7c32f5567888239aaab2c241047e558e1e18311073e0d02a56c3c5295955862ba85b6974715ec5d1485583da215276fc3bf056d20e606688388b1715ac2c54b87877a2e1a40cc5f910323b7aaafc1cb29ed37f60388dfcaabb010c941555baa264c6aaacc8210f36399aaabc8410bc155560838d84aaa7048c915555187861c3aaa7c04f08a15536944926b1b0937ce16d8df2a7274e4c34d41fd8b5e16dc0fe9244aa9701dc03d84c8aa9301e403d8566aa8f05142975545828a0dfaa62d4bb2989550e09d837eaa831b043618100aa7f035c04b553d8b8a10e42f5553baa3e1c84a9ccceb18fa14dc661551faa3e3022a9bd4fb0acd435686a919707fa4382000c0cf00012b1e6258ac6aa6b17c42f685c508a154ce9798008aa6330ec2df8c40aa5f1b3435f837caa5b0dec09f83eaaa571824368552989ce1422a93c1ed07d5549696e815e98031bbc30845478a8e3002a53c6ef2432529a9f6c5c7045e17b29eec31d252133be9f693dd19dd539ea738c46aa4744fc1368f58aa431bc40a1852ea943171ca7c54358de250d2912d2252941547e5f58537182d5356a8f839929a9547e568839713f1547638d8c68aa372bc41c98a26a6ab4d545695519a8622c12a8bc23b2a2b084c9454ad995b20e5c50054cd862236e289ac72722695256341865e85530a541544eb9a92a14e42a28bde8b1716446b7448b852a533475c86548147162c051848aaa271c0c1e0940caa2304746a4550f88ba33aaa86c7bb10f21bf2a7fc43909e2145a576c6ed15d93f1e2f7804f1f8d3ee670991631f720a9c87f54fb80f653fa881c1ed07693f1ea7d93709f7f3efc8b38fc7054a442a7dfd10305420a9c7df51039f560a8c8814a7787a20f3c53b550b815a02dc17f55098c7a189452f4ea189ea3a82a83d0bb0955541616d865eaa07170ca80c67f0cbd522614a83a8a87f44547e882a72319394e31f8e52a5af4a6c46040ab9daa22ea051c0ab014533263668215287d2e1e189834095530a545544245804e2e1a0e0ccc92912339200fc01f0382071403c92d701e20914027800929ff103401654fd895e1714a7dc40d0bdd53e600c802b26e153de0738130a9eb036ca5f4f098e363c2296bc02b004e1c0494892d701862d666e98008969b104c254454796b2151c5a6543b8da6538c36994c528753d7e7af918d04e64512a37c0af28dd53ce52e8393162553c60a1928b1a7253be16e826098bb31742b354ed835606b40b454eb85c21a4aa74c3830741531ea638abea9cf2f641e68b7ea9cb14c429d54e386223a82a70c49d0985537e1cc838f13d546b687891e707ee46b2a6ed4290acd4f06a3493c119412d3e95a8bca969b2d345a7854316a1536e2fc8a5ca9b31bbca53d4bb0da15066a0c94a6963f0f3c58f54d793f253561ca89bea9a731dc3138a1ea9a32e5414a8c409e9727ac4fb83cd141d1ec6a5c87b113b13cb67a58f2d1b8e43da9ffcb0125a329041c98c16962b4b4458a53e9a7d22b5c56ac39713fd270e9ff8ad50732270aa67d197223e0a848bb54cd84423542a65c37f01f61b42a64d18d222a0a848b854c79a5e0a545ec54c58de22bb2a61c5ed0d9a0cfaa60c315062e00b2a5dc31b297552fe76a869ea97b16642d951498b6e4c6a7a5d1491e9552ee18e802ca9730f441ea89eca96f0b7c130528fa51e00229f4c39527d152d6126913ea94f2e4c1ea8b48a7bb1614664518f8302159a590ce93068a0c540164adb96422b6a8a4c27f04d23cda634cc6927ba29a41c98c469ec33d848c782732291466637884f9063a1b42784d4a72332)))) (q (q (ReplayFast.packedGroup 6 0x37c474c04500d5239e6ac844e914f22dc3ec41c3824a070a443c887114d070e1e2857b0385234e1cf8cc4919b01ec33148c9919214e42a188f89193239c29e88e8917b02e405b86928a0f139429c8506910f221c46988cd119222f4461c29500f601dc03c807f1f7a3e1c24681711185347e70e8d1e9ad311046b48d729f2b15e4223954a9a6b15cc69a4f93802a008c1204f41891a514c2a74f338d861b343054e9780ee0aea714ce291fed39867c9908b033a40126a2c07906320ee2699c19d1f29341603b8fb8999b15ac2b34cad9e6619447a0480d839e03ac2919255101932ae03c8c97877e0eda633c079077a3512627c6bf0bd90c8e0158029064531362bc8447209a307a60ac02909f62dccad68560981f0efc16c925903ca031a5b5c07b08392c1e1df8edf15d30af456ac0db012907ee29e81fa955f1c8c60a4a6f884a2212525c2ad28b2177a51dc9f90c622812519c71b183128be968839515a924a636a86d712522bd250ac0d31d3526be4d7931a93a31acc35d86d71262361ca7449c981ce04ca129c20d04da094a4d7c9af0daa4aba4e2ccaf044a28d24d7c9af03f6080c9bb49af8dae4c42494cfc115f9214e4e48b07044629ba0fdc10303f605a436b8853074123d64d78aaf0442292a478c2251259214e08181fb02c2050c42988f10a861cb460b48f1820607ec0b0814310a61c242db88f0897712ec74b85e091e3303c6694853820607ec0b0816911d6214c36a92b090a71b5436b88f119291d163a2885283f707ec47588f483f7040c384870b0a0624a40fd8eef08f63b4a494cec1038a16dc36a86d715d2041c959898f0a8a24a24dfc6d70da608f43858ec10e720aea4c6c6d30daa1b5c6518a2d044a2bda477c6430401081647588ef040a23b24bec5bb12df4b1c2ec48ed8e1223b4063496d88f23b4a128c2c504a124a6626810712d9248e4918e22924f16dc39449238b563baa48ac4bd08ad228636988a11325243e0ea94f69137009444d49078e1224060ff94bc91ff1c6c89a48fd8e4e3ae247dd2df24b123d636a8c2891df1acc35c81e103ba14b2476c5970b5d23ae38485b691c32dac3968b4891431b4c36a897d0a86263244ec6b30d720154297489b8e121b4c36a801500f6131c22b48978e4233aa100c709090107f66f9869a83f7185c38486d30dae07ec100889711322714520889b1476041c2a1862b124a28e40fe8a3e912f185c36986d7112a2c044808cdb11fe041c317898519ce33ac44b871f19a5225e38481fdabaa07f244ac6170e121b4c2a186390c66333466c88fd11f612063518d330b6d080636a8c97193907ee44a820103f615142a18481112a185c36986d70a82225c08389d11396238430d89cc912f185c36989270c56186c49588e1125115064df8107124512063848ef702061c2438581c30c2e1b4c44e8a151496225c99641fb8402225430b81030da61b5c4e988a31142041c49685410c3207ec24086b30d7202cc922852889032284451939909021a8a2a0c8950dae274c083892d1142228c30b8103112e28742a08a4f0406241a44bc1030e121adc359870b0d7214bc294860b0c2205044754201912e185c44a861f0c6618d4317820102061acc36b86b911da4e6434d86a311c22444589890f020e265c0fd848109be14a2240c7090e161202470c69b0d6e23d4242868500d22382476c6170da61adc35986b9122a1864242852f0a52182c30880690286050426f82df1cc107ee35986b9028207ec476852c91c31adc35986b90a5e182c3088143028223ba100c1030dae238457788e318ea31ec0838971120e4e6434d86850401241e384870b0dae0714760816902c223c60a183a08d3b1a1c34e48ef8d0e398244bc8950e121b4c36b88970a8a15045878d07020e3bdc4c94897912a1b4c36b8897161e041c477899291d7137c16f88eb11e208040e248f181ae1212477c6d30e123bdc9be48ed8e121c2ca09909303ce491244bc8950a8618e438486d30daa1b5c44b8c671dee25ba44bc6b90d6614a42978617112d23ae02a81431cc1225e0f580550e121b4c24281510b6e341448380692489225630b86d30d6e1acc36a86b9112a225c4768caf11d6189c31e86391956313caeb8cac912f185c35b86b30daa1ae430f86330c6a18bc65a88ef11e2314caeb8cbe912b185c36986b70d661b5435c8895145e225c51a862b0c62186c5198a131462575e297860b0a5207ac26f8687018e1a8c06f8484992f1b4c36a8c970c6628aaaeac70924dd515e3749456aba75684936869c93571b541e389aaaba308941c495cf861639eaae6c6152b9a0db436855cd85ba000aae5c4130ab63702ae4d2fb00593cbe2398f2e9097006442555c7808e026aae2c315067d570e11a8f9ea7eb15e49fa54c5a98a00b26f9c4df1be5440e0f39102ab8313d45a64c37849a0c3c1ab4b8d953630dc14a8b8c83a7073c0e481d3208544b626b912cab7f13b4a9055bd8daa1c042b6870eab7715ac2bb818eaadf1c3415d553f807e54faa80cb59081a00223a3c4e70b7a10942ec848d0e8d423e7168573009e1442808c3d5061e0ea2463c4eb118d20ae2e495008c434044310819d211d1f0e15380cf272e1f0c41554ab8af6145a593c67f164d424e3858709037d40460cf86209f0b067c0cc8f84a01b1b5c1a087070da1) (q (ReplayFast.packedGroup 6 0xd240a783691b2236746d28d9901a20b3412741c7836a1b5c03183a106920a6402c8709020605841b481c70b6e29420e3ce271d0a39a406882cb049d06d636b806307421fdc03b829902660bf414f815902a606d40ff8203038e335c77341c78e121aec3858db11b3a36240e38d8d2afe063c1d9959f06c627446cc889d04da148444c41c7841e0d243b187750ef64d9c961880f125106d603186d702a605641d083490fee0a6417e829f036a36c46ce8d89131a083c0e38197035636343b188430ef60e9496189299b4a0d8c4d98d98838f37e479181c703be363409a8da5122b1dd49b3880e836b018c36b815307420d243fb829905fa0a7c5288e851bb6083c0738d07025e1dd49b381b51bf23c8c0ef8e05101e3b220dace850d760bec14f81ab0772381440792dd1d91018e36b86d502661fdc48a81b505320a7c7588283006625b4031874b0ece24a24b6c4731dcd06d60da8db4922b23ac75887f700b204cc36a86d7122a36d40b44939884a1394a2749299d024b146d64915832e1b5c14c828315961fdc01980590d760beca768167077204fc0a187ff1c4e24e41f58ec88fff263451789288fef0a6410f87b38e160af233cc521135d12de0288456853325b472187b30da61b5414f8299200a01442348457096635f406587f685330a64721896d08de245214cc96d1afa0a7c06587f712da35f4259896d1c861ecc099829f053212dc76c84b51da512de38486d50dae1ae425b81970ffd0a6601786b7053e193c415865f1c1e1a647328eef1d020844165827b053219e47cd44b7895650a425780c3096e06342b14db5808e04a2414c04b0da61b54414496d8562390a48ac4691f723b4a477c04f025120a620689148b1f1b4c36a80190b1d2066369870b0dae2e6409cc0771f260af2099c6d30dae496c72188191052056409c8db50daa1b4c47780170052115438488190dae20a40ac85b708d20e841a480ef027203947738d5f131a1d24992813291df04e436b882907420d2440c815901e203bc6da8ee711de37ec6e8876324a21d3c4b68d5e9b6b034471148ef8dae20a41d0834910320564077813901ca1c2477384791abe1d2499285b7131a04ce0998dd69053206407880ef02721b5c369925b0052005c00e8021004e1acc35d86d505fa0bec7588acb021e0d241bf837d04c2378c6ef81df041223bc22a8e4300660a0c6da882908f23b9a6efc81901de377c09c48299bf620a46e84db58dae0a0ca6b8db49bc70bec01386b30d76206407786d71d622b2c1bf826106fa043c09c8029002e007401082fd01a2032c71187090da61b5449881df041223bc2d78d7d08aa136c26180949bbf01640b34db58da61b5c6388a1d044a2bba40cc8191dcd341e1a480a5013e07541278ec906c639a2681c6d707422b2c75a4aff827a14ba40cc1390e1220642db8aff02a636b466bc9af0a42375a57fc0590dae2bfc0b24c959c76368c528c98d135d206636b86d324b620644c68e4282731b5c369925b002e009c17e82fb1aaa01ac23481390d32190c522826114a2147c57fc13b1499294636b86d324b61c240ad815d02aa16dc4e2cee7132b20644c685211b7d263636a86d7132a263429a853d15f126364ca86d7211626324cac6d3132a263429c8d07044a293a4cac6d30daa14d429e89c4903326bc6d6451f8d661ae429786d30d761b5c1bf8acb1c763ab475e8eb51b96396420385210bf2206457f822519ad04e617e8d55003a008435b86b305f61a6c28f8685018e184434d81391dde1a1400e8021004e1acc35d86b90ec20804297899506fa056c0ae904d1dce225649188951463148428e8dde932b1acc35c852f004e1d8400e80210dae21cc1b189311dce248c56d88951b96148c75b48958daa325451c889519a5147e17d82fd1aaa1a6c00e8021004e1acc35d8261132a3aec09d838306fe378c439815b1dfa36d477c851f135d265617d802704c21b5c369925b146226542fb8e30932b0bec013826114620bf46aa8a3d0d661aec528837f02b617dc6e18e691b3226544d74a3d8dae0e8456585f71cb128c636b86d324b628c46aa801d00421acc36a86b90402391c6818a510a5e36fc2908a3c94630074010820105f6009c13082fd1aaa28c4528c6d702760554526cacb1d6128c652886b30daa1ae42978a3d132a370c6ed826f146229342a18a5c932b1a6c00e80210a46148477a8e69248a21cc0f3820d04de3b244ca8e04947b337c3198a3c94a31b4c36a8a511a0609bc7344d4b8dae0e845658d4aa11714e4584504d803a008435d86b9248a07ac0f381009427080410445418a82284a23bc2fd08d211dc7778ed308ea23a46aa50058da61c2c36a82bd0f664ed27fbce0f05793aee36b83a115963aea3d9c02b00361eca23bceef08ee3b9a7dcc7090da61b542278051098e103422a4f8787be001c007c00f08bd3d861dc81e5076537ae0ff85b484eb37ac13a8f609993079c2ab92e097c7332411e4bbd89ce2ef42a74b29879e0f445944bb58b4638640634b9b81fa063258fc3d1163d26f65ae8bab079a302a3b9cbb516ca0f3460c4759937a269c50247538ea62fb43968c6a8ea71c8438f8be282ef03ac3ab87530eb24cec05387730ec62e6c0bb41efa182478c8e2908121da07bc7f444719f0e11c423691ee9f0f47cc235920491f3) (ReplayFast.packedGroup 6 0x1e1a6f7ccef1a29312e6258b089b4708946d1832e9bd3009c00b823e9bc751c42ed4ddf877e0af220ac415095d376e4bb828e9ba308e452648658d0621926c1cd830f4d372e1e194c10689370e21285d89b7f1b2c11c844d0bdd36f6224914c9b7719fc9534db586220e7c08f8342983b0c441cf8c1c9b4b0f1c0df4da39c9217726cec1431afa096c12e89011b3213dc297490186220e7c60e88dd0e760fac38689009b330e7c6c68d889b23172c3054d8d809a010c0b24d89805a0444ab24d7d86220e7c9454d75844a39ea6afc3110b8250ec9a84d3f878634fa6a5c40d1b81341e10385b499ff408c1d94cf780f6015c16f937e99db01ec26d8df0998f33b46638cfe99af079ca2a4c9586324f725f7c6c10d9e0df23f7d38d0b7e1fba51ec05714792f3e27693f4964310e4226850f16412eb6380856f16ef1b5caa84b7188763e2259fc3c517592cb614a9010965714e49a24b2983da1692545c5d1150312843314a798466049c1a24a778d9a1afc1bd49d185c237d2249c0d513a1102620484928d231a2c34884dd0cc529361899592948702c412f4a3d842620da512c53d0a862ff22abc557031d284e2f4864893df4e9415e49e7a51a09824e8c2c926b9271629080069367170c2f7458d8b56163209bc13724a655ea4cac6072a5525b626b934888bf0034ae64007800e117a3bcc0d31cdd163628e8ee10b1a1de440349298a46119248ac1e9029123ae1e192869143015c1b786d1082203ec90c84fe913b102c230489985b64ef244ac0dd13e5215602980df018d20de2088dbc906b02c405986909033136cae547ff8abe2f2a3f3c6010fcd1fde8f7846f1ed91ece2da931a8c431884727479f946e0f3c4f74679a0062f3c1e68b768b1f2dc461a83cd178d151e2a38b4107aa2e2a2a3c3d1079e2caa28fd00307a20f3c596447788ee29e454083d5153d11de53b8a7f079a2a2a1b4d41929cd0d8ea0c8363079e2ca41e894a886c72ce42a18b3f07aa2e22193cc0b185a150c62342cd83260a661df8f6084af00ec71941fb981225a40838ae4826752ec69c40d189d63d0205fcbff17de231c5fe4065a1aa438a031c02b043653e422b403b81a200ec68186d700762b2c1d080631c2e05446e581330cf2368a01dc13300c600ec0ae81551b22389c33c8dba807700ec75a81330076368c0318e17135e05442908dca807704cc03186d7007605444758d91017e389a01dc1330d661aec38586b902c60dfc1be852f00ca0a4c01d8ec1057900ee02981df10320d24099870b05fa07ec34d8a450c863fdc01d82568527391c6df86791b2900ee10187ff1b6200ec6ed42578e122b041048aad09b6130a01dc0e7064e00ec0cb81ab040604243ff8769106e38120fdc1df103202e417e86990d0a094c26e8a13296e395c2c7413380c61c2435986bb0dae1ae40ad8157029a16dc70b8e2715960dfc0328e0d0a5e1ffa031c6d700c60d2456583a11d61019602181b480c707c438485b700c603440328133029a3b9c36b81fb00ce06d464a8acb02860a4a0fdc6d5283e151a099c1f100c6034403281330d661aec36a86d705f6058c020812903f6095c1be8a4c84af07c40b181ad293a095a149c7ff1c85095e0f887090b6e1b5c773892315b63ac2129c69908f907ee0da87b280c7018c6aa815b00ca1b5c1d0836904a636c40f886b30d7214bc0fd425380ca07c4773815b0dae0e841b489af0a3607ee38486d50b6e14ec0338995036b1b4c36b8213048101960f8806300ca350473481b502b605546cc86791b8506d60318d411cd21acc35d86d71cb22b2c1bf814d11d6366405fc1b515b501960688065029a36b40f88065029a23ac0aa80630dae0bec05f8adb0dae07de38f8c68836b1b5436b89af03f614d4a5240bf9d6a07c4384870b05ca0a7c5288e3b267207146ba8e77019a067c41c8037106a22843ab939719ee095c30f8293158901960688065053e06d405f41c78396148409a41b58d661aec36b815b06fe2932068c0631aa902fe6be8dad166e375a032c0650d761adc158821d03e2018c09987090d661b5c35c829f0c221a6c05f83a107063bbc068826f1a7a21542db852f112a391a068c1f11aaa01dc38486b900a600fc760815b10aa00b42db847d085e10344ca85f7144a3b742b08e850f3e123452140bf8d661adc30886bb0dae0dfc5658ebb147a38ec13789e680cb019434c82b100c61acc35d837f1a963b0405f8a4508d2147a032c6990562018c6aa8a4503e21c2436986b70d66185432485b7138a056c23f40638dae0a6403183a10692071c1b181b501a2019434c8e65049e0b2c1698e8e80cb06d406880630dae0e840e3836506c60d243fb8299026611dc6af8749264a4c04032825304da33dc2fb8e8a80cb1b5436b8dc300ca1d8c6cc8def035a36d20dac1b51c45071e74087f700b21b5c03181b505320e840e382cd02c21b540998db5035a0d2414f820f03ee386c6dd88991bd107de36b8063036a0a641d081c7059a3b1414c820f0fee016436b8063036a058436a81331b6a06b41d08349053e07dc6ed8e05113324543b141f79bae07343fb80590dae018c0da81610daa04cc6da81ad032e0e841a482990e1222640fb8795267604d42db898c9133073414c820f0dae018c1d08349053e16a44c681350eea4d9c4078e00859b))) (q (ReplayFast.packedGroup 6 0x13ac0b88fb8a4ef1a6474a526ba6a218fc15786a289031c342404f9f89ba1d6a7bec61d0b763df22eec61f0bb93d569fa86cb183d3c1e1c98f0684ab0c7412a4d8582e2504a6b1d41309a313447c640bd817a4c6a5d0d50d1b092e3e0a181631ac6009c27c80f31c7e53c2570c0bd2639245e58f8ba08f13037427442298ece08a21c3c6411f3d02f61e383c30f1202f43938386875713742544387820638b498887211986041c4cf40bd817a1e2493583cd061e514c1e383c3122e523c1c3832b0f921f8457083aa922f1c9c3c440bd8f1202f4479c7210e4e2dfa445c7210e4e245a05ec3c3078e514c3c4926b27e21c342db81f11bc223cc2d783bf0b322e3c4458597017a081c93b80c6971f1bc4716814b1ea923ce0a18de10de214c429785990b2e23ca482c077057123ce36783bf0e1a16dc458838311e60b5c17e8eaa91e7015c34f82df1c162e3c15c48b187d60b64999488b91162464479890511620e5486a523ba47617aa9f8c7210f114a26014801b025149de5cc86870d3d49ae1df925d0f11358e0a181632b36010409447899ac649ac3c495bf281d358e38383bf0f1249ac93b94190e1a0f1ca298e2d02060a7c19587c90fc24fc494489691ac63082944c32b0fa21e3c38d896b18464a240f885b6a8330c24185830d1af62c726b1cc4702e2358cadf941897cb18cc31e8be4a4ef1e24716870d1f32052c2db526b87863b423c4c70d0f1216ba86ac1712aaa49ac86a523b977608dc2f84ae5a7da50b255dc17109ce2b923c4c57f28a60f1c1e183bf0e1a16dc0f8949d15762ebc3c44abba93a1c342db81f128a60f1c1e1829f0e362aea572d27707552aee91d896915ca30846048b4902e2435455d89aca93b1c342db81f128a60efc2bf83c707860a7ca4e8385297a1c6c3c4c96b172a2b9c611904d0f1152f691d896915ca30840fd878982e21e22a4ec3bf0b3202f438685b7040e165ca4e814328e31bc4a3854a985f61a7aa4ec0c7115722ac46c40bd82861bc402b80bd0a5e0fac3679050a8e314bca31cbef05ba48d2983c0b729764c1a9f8d23b0e362e52570c72115c122fe5a5871b16911f161ea88be85e7073406a82f30f8a07e21ead3f107aa25aaa2cd26311dd4c1e37893070265515638d941887ab0f544a6544b89da35ca3c4c1a10f1a1e243e6927328960caaa29c70d1a9e4c6a5c1c543170550ee86a8cc2a83f50646985413879a0eaa9f8c3cf079a25429f5d0d30d2e43ba9eec6cd1fe13ad675a8f2c9aeb0c346ba53d18d9a0c74a1649c1872a27029e6c5ef136656329e2c13d1f314ef62c88aac8b1f2d7c15c45478a8e163a668c72319a1134e269856696cb1b7c36c8b649bff37fc61f539799de3402090c113024200b22abc1d90aad17ee37085fa9b8b0b146e2492989aa24a260ac49d18293e361c68f8ca6ff15acacf401f8e06007a000c1d1000136463768d90a6fb010c0bd4a79878629e29b3c57928c5028e97e80a2a6af032cad74ee185b24b72700c51d1dc12ee62b68bb8835306a4700508f89da423a44dc07711354af60f192bca69315cc28c532f80a65572996c31d2995092e0e5824a803f1c1c00f49b9864a26e2982c56b27894c062b794e0a5771b5ca714ea18e023a82912c6d92449051e378814698cb18c49974c6181124aea62bcc5718ca161463052dfaade08f2968c0d916bd450606c914099af157c66b5283809a4a0a142c1cf0509155e16a93ea8363079c07881b10aad4b1e2af9246a46b1b0491a52c58d0a32223fbc7f708e611ac7b444b188f612c2959c2dd04c9109e2dd861b0a72109a958c123199d30de3748c36a3e7098470785c70bd9109e2139264a2af0bbc156514d8242110c28a513584b60872893c6ed09da14a2884c5bb28ad35de36a8d76a1f319143514427884e208287bc41927a9438e367831906360634a9b50d5820e068258ac44f08aa012c91f4ae19a0205c44cf49cf962a4d5c4e7839915c134ae86a8d270ce234aa86ac6690cda3492697cd291a62199c69744c98ade127421b84c88f8709a43e1508b873e565408f92868bf716fc33885faa09b302c083896a9d6b3ad413e827121f1408e21e8d3a83fb07f4351501d8af21442295c4ef1c5a1644295814b0b6940461229096a00b17049e85003861a0cb27f8c37d06fe0b744f34fb9891a20cc3294f9b82e20eaa7c4c5bb1b853d86188943a9b1b050c94a8d8d2976545a7a6c30f10cd3bf694388dd023e05ea77aca810d96568a777c2bb04793b761a886629db3468c893826922ad3b4e87b910d06a64122533c71b14cd3b1638e8a689d7b0c347f84ebb8b862a026abc6032b41352e21e85f09447186c6ab4a2189b6352a269c18d0326079c2b0440989a61022508ca111442288a75ad10905063d32510ca211422107c50b4ead809e216a508ca1114413a3e25a91da9d17036404c4e85820e407273bc4cb0ade37042624e6f8c8a490a72cc6450bd9393e1e683d517d90436281810c832b08440ca880e9c47185c2f686188e8b1094a27465581ea4c122c4cc370e8a515a1d4c6550b120ea270dc311299a4fc270bcbbb046a17ba706c0f1031d381687390b903363f82700c0f103b6063a6fdc047012937e61128633279937d611a8b218e1a2c846a9cd530689312e36b94c116b21b42563cac7189537c633182bd09ba) (q (ReplayFast.packedGroup 6 0x38fc84086a123c646a44008521240920061fb87c5955e305a3d7c15721d91eae41b8e8d066a09023b8c213008655923b7c521026d1db6109804300a632ac1df9279194e0ecc12080290b8a0c6457281908ed316dc0f085ae8ebb14349204757a92616da3a7d09711de17ba260c4c116bd1d0633184dd0cbd1cbe64d8d1119ce14d465f45dd8a46469a179c3f705e507460e881cf0396075484841d18bba07240e8903e8bbb40e481a459b833a0f522bec3bf0575125660b88010a6a11ec28c8c08891f33fc1dd44779a16343a02bc057005a098412f84fd1b6d10a626e94b70eb613f44ca441b83160fa627e810087ab1f141ea895887cb16ec11285dc8763160c2c08c5e8517173c2e8812083671b543d741aba7ca2ee20cac34f1cd90646521806a821b014c02095c8819f26e44ea8223044a29d2042c04508ad020e0a8934c80eb31f429b8cea80bf077c104405da40e1a5c8d24055806e033c15180e9033a214200ec055204241a400e805d01060d1a02ec05d2316007402f8055170e0f0c41d81b70502444c66280171eba55fc85580cb0ef21d243d5916f041e0a84407405d803a017c8348055170e40849879113068e0d0c66283c3036e1b3418a804b0bde45bc6f691b908ee151c11189890ec2450a00ec05f00aa2e1c8108fcf003a444c1a38343198a0f0c18b957f2156067402e918b22de0a944998935126e0f346f691b880bb40847e7805f00aa2e1c00e8343062e55fc855819d20d20c94a09401da0423f3c01b805f20d2039c02a8b87064a007414f83c306820c5cabf90ab033a01748c580cf10a1017602f8055170e00741e18341062e55fc8559287053e41a44f7916f22863b840ca91b8803b408402f906901ce2e1c00e918b01c24e3c8b791431dc246e41a989f10ef64b0c17f82db1012471a00ecfcf019e0b94810803700be41a402a8b87064a45bc1518075033a42ac03c957f03b6009c00e8017005203fc07e92e10682152c386805d0eae204404284b302ca03741048d490b5e157c8df8b25237a1d740bf86a3083a179c24a94051d623acca6c847701970f9c8dc405d9f9e4e2c0658f5d26ae0174145823f238a17a478f40cb8eda3f3c01b80e7021614049ac81db01ba08248e085af1c3e157c8de91bf247e114423485212af501d615180cf204200dc83480e710a1017e810906901ce0c9486d81cb00ea017c7e7407580ea0f0c02a828102bd01d6810906921b60154192834700ea3f3c041c083238101d60e580e700bf00dc0cf80cd02124b2c3b6879527c1015602f805502c5017e02f83c506820c5c02a90db068e36845c380cb1d8201d423491b9254221ec48a81e92286462c28d83e5058a035417083b122de471c85580731666135c0e4874081973b8c0dd407580aa436c0e683c506820c5c7598eb1068e017c36786c31b422e1c036932f0d9a032c7608ba3238201d485581bf0aee15f4a9f82b122de462c1d283f717262e0c5c4407588d2014c95e81e31b5606cc28d85290b22157c2cd8bb5237e105c16080752af6133c21793592a7e4d7415880d52315017e0b4805580be0152065cb8720423ac475980b1015e036c06c80d72316436c7ae80310196065c1e28da106821b3c361800322860fa41f291b88197036486d902101ae3d7401880db231603245c38325019641a454390ab01d206640e4810925961dbc1fb874f23720a7424791428197036406b812b02bd027e21793008107039c192804900ee020c02982811d822b041e1822d08d212ccaca8405085e46f401e8e1f0a0610a43b840838256427a02fc3252042065c1e28da1068e0d040a8906901ce470402f8fcf283200dc14f81090ed21db499287570102027c29094f680bf47040a8906901ce03742748469062e08540218197064a014c03b81ab005a42ac202916f00be46f4ac191bf0a4255ec929828480bf01c401e8e1f0ed2029c39780cb0422450a02acf5d0106408401883c506820c5c1a382151b42065c192805500be36ac0d5851b1f9e470423993570e921d2c97c92c9021a46f4ac1957b237d020e8108f5d00620f141a38da1032e2e1c192906901ce020c08490ab0ed21dbc99280a70e9e032c8a18191053a46e46f6918a81974a848dc88a522dd020e81083250062065c07381090ede1d3c3b687570ed20f141a083471b4206ac7e7806f01964d5c0408083053e504ca16918b237a4e9420d916f1c8a450a02fcda1170e01b402a9021215603a40388031078a0d0418b8347042a065c19281090ed2017c06480cb01a63f3c8c5804905624e3c016914322de1014722405fa0420c940188197215603a4084876f0e9e017c23991c0a85b0854028823f0bd211d48e25419878a0d0418b8347170e0c94a0c9453285a40847e782150d9a01e40218053032e08fc7468d3b28260c048c55453a8323f3c1e28341068e08548108325037605448348043032e08fca09918b24e20c043229398a8333f3c1e28347032e40841929453283206ec0a89068a8a73f3c5c39021064a065c1e28347283250b683481511dc73b8c95e54198e72462ca09c0e7019e00dc084876d0eae0204151916e9a5f1b441a080f5106d34ae6958d2ea47715d435184c701b64fc26f1c64524764fb47464cc985d2088c6f14a83801a2a0c6648512a7eb1b0c366860ca7e3131c8b584c29f73) (ReplayFast.packedGroup 6 0x14c06f8e0f274a0b5c9c789370be65594804829f27a210cc21e8e8d10760ee4072813b20f640ec82b8f81099e067444e880325fe4dcc452883920e23b84820403782f2014c0218213114e03f43c1846901ce00dc9d282d70692559480493d1086620ec1be815d03a243a43b790e6806f17cc07e80a708d2010c0be815d006e3f947e78fc50a42028201bc213006e477c85e91a5033a00048bf40378a4200da084c2890df60fc4506403781ce020401b819d21564294050c6fb05122902040c285121e42c201bc0370eea1df49b992c910160424192823b053e0204050846482fb425486f8f9d21a6067400090ce82f3014c0218213114e03f43c180690be611a40f881d102ee05e40dd8e2b037e05f415a867703ea14842fa955f124a3f648ca877505d250ba15ac0e708d2084c9d282d7271e0d24ab2829f0866402459b883b0ede3f820dfc0fd1c5607c4021805305ee40ec6ec8f8120e24e9407480cd0f56415c4d484cf20f505e602180fd00d205dc0f880530426229c3c189372a7e2b0415a8197037e1db40bc85770af640ec82f907120ae1a8c1fb83a50e5e1c8c5c94783887a10bc1208d89005a5304652810082f311a42f9804301fa01a40bb89370cee07c40e8817d03ea14842fa955f21621df40bc880b0a9655ec23291db099a1e1a33bc0a10a4230f47fc45f581ce010c07e806902ee07c40e885f308d20fdc29090a510f6210c21483cd026e468a0bec79526763fe20bbc1f103a2477c83e90bd01ce06640bb8fe5126e46941fb80d503ea1e4c97f88a522fd05de0cc8213019a00dc0be817701020fdc14f938f23490bde109903b20be3e0482081c902fa0fdc1fe9071263241a207ec469014e03f407b8ff5205a148417b8daf008606d410980530bea4e9412f92a1194a405480c82c105be409c71f80730d4240c40ea84d70d2e3e1c5b080d5069a403c0ae90208beb55942f3880e85ef084c92494ef296e0d24813903103aa17d426b8c3d026903f61098053014e229c02188d504823a3407e80ff087a179c17b867701ee11a40da8069131205748a081db13de0d244f8916d04c252dc15d80c51d2a24541e382090b522abc3c191c1240e45fc52191f88f0714844e4877d10161e0cabd85490df646fa557d057210641ec8348a438ca2273a51fcbb119ba33a4671867123c927c60ed843d228240244078cf72a664bf24f7c2130086090405393a504be4a84924876d05be38fc87c8acb238e41a48c591c123721a5c2908bb0931338940b186d106d6493a46ac2f70cee03dc05382130086014c1e182352aca4e9412f9249194a0b7c71f86a11e660d040ae904121d24fac2908cd9147e18cc67346778426014c05388a726fa3a3407f843d2a7e48c402184332982179c07b81b500d24e3c46a87af21160e7c74c81db1e461c1c38690f9077a403400e92e10b5e203c1b9855f083a52dc4c4828905da1bec8ef917f1fca0a8c33b42ed94ca26dc1768a0c931346948d586fb1a552356034938f042619ca17bc0f7042607c417b923100d21ebc9c7867384be0b7c6f242f783e203dc453804300a60bdc33983cb0ee306d4109956502c6179c21e93d11d1a0dac07f86d10dfe1c049fe80088ce70bdc1a481f101ee19cc3b8829f20e2465459b82b11fb119ce17b834903e203dc23482e50ce610a43b8907123be476c07381cb0edd19ce0f8867323ca1dc698c81628ce70b94453821300a60b243b890091d1a53bc07283de85ef03dc053846904264e9412f92a124920b0416f85f30d4255d443d867305ee41c407383de8ce7420c8c1920701ce01cc290913109aa133c90491ff081a4b1a17bc3f7039a035414f869705ee1cf446a867290f7417c8d291ab1ff2148443d495987ee214434b9083240e148440048519862520c62143dfa0e246548f2917523be072c06a84d700e614841ef41efa0ae417c83890831b6601cc0e684d726b2124a07bc8a70426010c029815501ed029e109804300a607bc428908102aa029c860807901ef03dc746817b04820f0c943834104be492449ac2df1e65029e021815121da3ffc8f181cd02aa47141f9902f042606640be8fe901ae24d4053879103ea03548d4893785624e3a49ac19901d222948c0417d833203a40668037259605f442f493389be169a48ac40d087a3a542554429881a010c029821329f601ec0da82df09ba49f40b994bb085210f43b8483b907613746e9485183de11a4109885104be4a8492482df0be640bc90291e324161484487887b89ae30f2428c1ef08d2010c0da821300a60d2481792051de214844e495650efa10cc21e880b2af647f403d94fb27a210a48048e952552098241dc07b09ba12a49e88056901f10cc03c8e8d01fe5362404c52118791ebe1cf81628f57084ca7d831d036a55940b185e7087a0dac21486d11d2a13f49fe41ef8426010c0ab8809101e04ac3d5831d01e23bc40ad8111021e204412094ef087a2b040f747ab9de2014c1099583101e20241a487af08d2010c0da883b0f5601e405b8e0b0be647f42678851100e49440e38763218d2146232889d0a42480241dc8090086056c0298213101e04ac0ab86ef06e6098405b80c11d1a00b40bd8241085e1db408d8ac11ad607ba408c0f5022236dc120480f829a4202404c7af0426014c9d2825f254249240a68ca505be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c320824104be02dc02a8109a432564202ac0530086084c07c825f016e070406280c10c82180caba85ff003e07bc02a810902ba0282084c21304be031405b824102f60f0c0da817d2b2a1b3c3648417179606f491e405583de084c12f80c5018202dc95080430c82090493c93a501f20c942ff8605036a014c380856b0212043c3688c4b1736305456080551efe417481b859b1fe501567c0903b20ae01547fa41ef80a6010c10980f904be02dc0e080c50182190412085ff00d218140da81810e02042410481630662074e368810f89fa043a0e0ce3f09ee4baa0c0c59f20fd0426109825f018a030405b92a1008619041209279274a03e40bd85ff0c0a06d4029818102ba0ad410186cf1c7e169408441bba42212546154109a10a41d4830810920d906062b8870102c6369419881810da2043e27d802c81f3084c0218641048205ec30185ff0c0a007c0da805302a205340aa9565170e05f49d2825f00da1b3c07c94c12aea03040628149287214a408781bb09622f2c2aa855f1b4906ee3648ac1097e0fe20bbc17716de27941cc8b4082ef05dc52a838d186505de1c8838f140904be0978177129a0e444b44177871a0e644a7412f923e24b41c78920821f55bc8a4410986c60fc419340fd808609042e095a881ef104ca6640f58e4e1c8c5fb40a7805203fc625405d9cc641ea02bce6b02f900de09581cb03a6075c84c401f88f6029c45380430426014c07b801f22da4924a7794b70d4218642198e8d297600dc0ae815702120df201bc21300a611ec05388a7003e4924a5b916d0d42186474680e5008610cca5d85e7036a53bc13080c52a024664220843d122a03041a480f700d211a402b81d1006e0fa402e805f0e5e02862d385b480bf43a40bb902c80bb4fac02e805f08161dbc0f7405fa3fe1a5c8d1403783a24f1c07291990c323a541a4846902b60444087901101ea2abc56081bf025e16943ba92ff00be017429081371c0a00da02fc619147e1cbc2ee86fb2381015e0788770803f084c029847b114e0704746843d003e2b0408780f70142097407e80572632058c0ef887e80af084c029847b114e070474680a1008610cca5d843d003e2b0408780f701fa015c0cb86ef02f2039412e883b069217cc234837d02ba074409787750efa4bfc4058297006f42e48ed88a522f9007e109805308f6229c0e08e8d01ca010c050817904ba10cc21e883b2976181c37783490be603dc23481b500be05740ad9319003e040402b81d109f200dc3b6902c80bf0bdc02f821300a611ec05388a703823a340728043014205e412e8433087a20eca5d86070dde0d242f980f700d206d41be88730a6206ec407810d00ae058c2b491a3167a469a17bc05f0086084c029847b114e01a407b80a10dde05e40e084331d1a52ec17b823b05ca0aea3b6d02b099e10a237dc28914ca282c1ca92168d13251c33bc92d072625a22fad4a3163115a692c8ee08a9b546c5fc401f901e1c1400f80ba88532024097405f88f602840e080530426229c03480f70dde010c0bc84331d1a52ec17b823b0c0e06d4383870d055e43e41e3810d00be057449343df8a72150c51c405781ee015c7fa405f80be0df217bc39f1d32422c088837d0e1a017e0b188730b5e017a0e0c053008611ec05388a7014205e430386ef01ee06d4109817b048255941e18335073e3664697842f081a103c71f81bb8e021bfc7598ee91bb23b6c29086fb038105e637782132012182c0bd82410b960f0c84540a18426014c0bc9583014105e623d92a1008605e40bd876d0426097c16f93a501ee06ea050c47b0426097c16f8f3302f20ad4021824101ee014c6528e3f0be6229c17b802d080a028217bc0f708f6044407e810081434e9495082130086090423d817b0eda097c16f86a1018a030407b8069014e229c2348053005a10c421783df02b6046c6fd818d2ade06fc26985a505ee4fac0f780a1234e468c40690a48143256405043dfa74a4a84109847b04be0b7c35082c1018a030407b80a708d203f40df85a50ad20bdc9f581ef07be406434b903087bf21ec073895907bd0bde428872f235a47e485e854d198d0ad6021815d02ae05f20ddc04304820f0c23d8f330182014c6528111020206ec0bf82bb097a030408881bb02fe395c5d692e083772e8c6a492e082f3084c23d8053194a097c16f88a70bce3a3430580f708f6084c021810902b604444f7823a821311ec07e954081ef11ec05388a70426010c02981511ffe05340aa80f702124e9412f9249194a030406282df0d423ccc1dd817d0bce110448a8179268601940df85a50e5e15a49f581bb0df60fcc86b91e11bdd06fe2da8ccd0b4d06ee9f591b907ee462a0bec21302f609041e1834082f3179c2208e95268605e40be8c430e3a311a0bec6390e3631120bcca0d13b2282c4fe8a0913fe283c29c94b90cd247aa084d56502763a32050d1df21be46e437d83fd0512283202bc47b014e040c07e80a100ae042481d905f20e2074482080e903320fdc06a81f520ae1e4c97f88a4821305440ae907d20be41c4084906880af01a423d80fd014e229c02181b50426014c16e8fff26324a84a77837306da1e0c6ec907d20be058c83495652012104402b828913a21bec2148a47144e1a24531848d20f5028623d810301fa229c23482130086) (ReplayFast.packedGroup 6 0x3bcc904920721de47d47f586d10a42072c20380cd096a001c8ff84cd0ab62d32084c05702b6055c00e812b042645b4924826129de52dc1a4947101eb479490390ef2356471c1f98521038e03545178c1726762b5c3ca81230599039602e805702b6055c00e812b003e084c021805301ca03d40f7834902120984a7794b728c651c48f2920721de46ac8e383f30a42071c06a8c1717e24cec3ed8795059b28947eb410988d2084c320860304823bcc90390ef235647d419e81090a42072c06a840723fe133c00341ef80ba015c0ad801d0256010c0da821300a6355c12f92a1249202dc06080c50c0a190432185ff0382090419a80550b4e47b40f791ce83a332540e7c48f252103d602e80691c1e4e9416b864306060ac407a413780f2487c02a8e0c81cb015c109804300ba03943208241066a046c088817b0bfe18140ab801d003e11a40da80530be619941099575026e01e402a82cd031d04de09b81d1039e0d320e8d0bd214242dc701852109ae1b4423288191006074485c434d81d6135c67d85211dd247bc8bf86d1080e206423091f9100607465eb8408826f480c8f890bf006e148423180eb24a90396332821322da1a7c02b815b24920074095805d04260984a389463018a030405b834929de45b40ab801f08d2010c32380e5026e16d42d3855f278e07440c0834d217a42dc84a852109ae101c06a8006869b01c43b1877d2676202c26b8331092643a2198c4d70a4221a424990e4830346948b290d3214a46548c58521074a0fcc5c241378cca3a5469585a50662469c90190eb23860ff40c040e582b604aca978157069211a40298417005a039407881d1037e169414b813723f50cc6695872308ed00e601c885e864f02d463383ea85ef118c8fa42b58de214bc7cc86c70d9e020202bc01f08fa084c02b9249008655943228de080bf12349df405780ae084c00f805f01fa0ad433980570426007c02f80fd2632007409580a085e7305c623858718410bc617482f115790ad61cf93a4850b1b745b240a7880e04b202fc04304261904ab2805e810350d4a62405f80ae084c021864104820cc419285ff0c86181498c815d003a04ac00f81b500a64e9412f929f24f202dc06281c100aa029c02f852101021dd4964828501ce387c8cf90e51002474a142d019204e2004807408181020a1480040a7814e4a4202fc0572632084c12f8043003a04ac0ae80b100bd015e021805700d20f6c6f042978a42148c90142918a4614848f341bd837a0a4460b839113fd0a461c7838d1481091e3918a0a83df0d341fa8b470e462d220dec9df16c60e6459d41bba8aa1dca02bc01f0426010c07e8057062224d412f412d89ae4d6a050c6ef03a5007600e805d803e11f200ec213003a492413080c1018a01742d4812d037a1b0c37885a50376191415a80a120fd06ee109801d04c2031402e80c1249206f4378836b025a52dca77916d0b52169482f81bb20e107660908514837707640dd41bd825a01742d48213003a098406280c1016e53bc9248043036a014c0e982410bca06f40f787f300aa168a0f7c5a9018a0304a3885a483b30fc483441bd8426010c00e924929de04b40e982410c8a08ec02e85a904c203048b68069036a14c40de81d902ba08241be83c70d9206e415d41d98142417cad383f72085074e188839f06f906f610994b7037741f43238e95030234ac60b8c470b0a42220c0c53d0f8904b602e85a9042600749248043029a5594322872881f313ac5ff405d8426007413080c5018202dc9248043036a014c07c95650bca191402e815106ee0dbc0a180550b4e16d4394405d803a4924021821301f25594322826105820d24a77916d0c2e087c123805900ba07c40b187af070a08ec14f905f030241c406a81cd05e607e414887990f4e04b43e583d907ba354438d949a83030fdc838405d803a084ca77916d00ba060482f906907e241c202ec01d042653bc0c0805d20e106060ae904080bb0074924821304c251c407c8163296e010cab28e950ba603141a4801f08d2420c83e907720ae3fd42038503007a10b43fe87fb025a1efc2ab876520fe40ec02e840920f6335c963820302fb00a438a405d896645043ff805c81f3084c00e94b729de45b40ab814d02b6410407c908320be415c83884d701aa01cc0e692e881f303e41f983f720b503e683283fd20b9028683e85ab208100761098043036a007c034860507b619042ff860302f6090407c801d04ba55940ab80a10e51042603d80f7211503d610980430c82090412e817b078601a41ed8f71057502861cf831106fa3a641e180690b6a48a40f686d1150a028499c9575247a206402e80f5192248e2050c3c3014201dcab785b6814348a474c80532116031c07b84cd2ac22b0402e90412106417c83b903b1f0200e4309401d81f2010c32082130482180c2ff8605003e06d4029825f254202dc06080c5038200740ab833502fa0154050818080ab1c040e9401d80a6010c109801f0c82090412f80b7021203e40e080c5018205ec301957525424e942ff8055003a0ad40bed07103b24104841907d20ee136438b858c803b49e402180530d9e5304198841702c605f42588203179641c42b8801d20be41f41f881ba82fb2e6c838908320fa40ec83b90571fea1c5c28183a51755015602980430426)) (q (ReplayFast.packedGroup 6 0xa4621a901c83eb0e046e241d788de45420caced3032a41148254125824a2cfc36794aa83ab09a46a041d185ca073603f82ac839319947a041c78c3e3dca0dac61f1f1506be367922a835b15ac96d419f84da413a0cbc54b095106469b5832a83030a4483a417b8b4e4f8a084c88b021105e62fc911a8213042446d41738a72499209bc27f1e7904d61489072825b0ef491041098e36235a07fc4ef0e9903f607e80ff1a3218d463a40ff8c52187c63840fd943a295430e8a5c81eb1b3436186c90d9e1844a208f3281d7187c90640d581ba23a428c40a98da61c0ca0392d8814b1b5497d850d250502862e382130bd9027647a885280af015c714408b811606740cd900e81173dec0cc8f9c80df19448c4405d80f24ada02bce61033e06647c140538336000200fc7090b5d00763da82a8801b003450d921b18de18f4529400d801a31ecadc8a64801b18b490d862f1439002e38d8940800f084c0218007032201ac0588e0b0dde02cc05780ad0e7206d4029800b0c0e05cc00683111d320154368874d003a007c1de9258803f010c035929b014100760298043042606d4003873900d602cc0058173015a06440588e0b0c0e003418880810dde0154301814d114217acab2400d8086084c003806b0162382c39c824104763b04006801d003e2fa43918bea803f1c9c3958c7a801b015c0298043042606d4003819100d602b40588e0b0016181c39c80b302e6090430180fd00ba1bbc00f823b053e00341a487891d82056c1af88370da2259c07f8b0d1a3e0074037808b125618f44ce408b8c7618dc496406fa10e43cc7f78b372065017621c94a680af084c0038ec10e72010c03580b11c16002c11d82410c06007400687390f12469487491c107fa481437d82890c6e283200ed26b057500360038739008601ac059800b02e602c470586070c06084c0c886ef015a1e240da8053003a08ec12080fd003e0ad4006810f00aa53641af831d2a7a058c47792130a7500360298043042606d4003819100d602b40588e0b0dde002c3038739016605cc3018789003a03f400f82b5048208ec057800d06be0c64a5d831d02c654f484b808b0a75007e1b7814300aa228200ec6ef015a014c188805c801b007c368400b8426010c003819100d602c470580ad0e721e2476081b500a605e42ff801d0152029402b86ef0be60d2406480d5208243947ce90ef1c4a1484203846b00de135c005812d1bfa43ac0ea90952b9a027400640d5815a0ad437785f30692032405980af01d603542d29229013a03d429081c70efa202c08484d71e2a369a084d1f508d60bda07ac5f321063e0483b806f08d6029c0e681c920e2117c81d40d58b6a035428e84d518b223dc2358da720ed03ae1a485a90b56169406ad07f24123f9c29084d700de369a02bc043000e3b0410981910e7201ac0588e0b0dde17fc05480b3015e02b43c481b500a605341b7813b0286015401685a71dae015a052c0a50086001c760821303221ce403580b11c161bbc02980ad02f217fc054801d069203243c481b501aa03ac1cf90e91fca40b411d829f166d03ae021800700d602c47058053015a084c0c88179036a3b043c4873901920d2437785ff003a02a405280d50256001c072c78902c503560ad91a51dd2481c8e090e91fca043497d84d707fa072c03787d30212369c3c890bd0a4607d490181970e2a2a1420b40a9842617a40bd824107860aea052c01d20fa010c003806b01921e247608fff029a0554874902d1fca01bc0cf920709ae47042ae91de813b02b418c805d80aa1b44040801fa43214eca3785b4803b014c021800700d602c470580ad042606440bc8043000e01ac0588e0b0e7255d400e801f059e0b248b3401fa3620b0c8c2401d8086001c03580b11c1617fc10981910dde17cc05980ad0e7206d4029801d003e017482c82c320c50176021800700d602c470585ff0426064437780b3015e02b439c8789036a014c7ff836f028612b402a86d10b4e486402bc5b50a75007e003873905aa0b3c16490551ffe458a00ec0a9014a0d2429081350efa202c2338405081652ec02a8dc123fe0b3c8be40078086084c0298469003a04ac02b815b00ba001c1608e0b24fa181432085ff0c06090408d833501420d242f980a9014a06d4109801f2b9a04dc04e82cf01a90276861809d240d03568bf90a1013b03ac214401f9de60b3c741400b83ae148c00f40078426001ca7785f325420d24005857f003a075c2348297003f04d43be880b1251001e02e805702ae002c2bf85b5000e190c3944007803a04ac005857f0a62015c0ad8157003e11a4109804300a645b49248261296e0d2405b80c1035a4f1c07a818109b2075c2918007026a027406a877d267643a440583308017015c0ad8157003a04ac00f84690086084c02980e5059a45b4924826129de02dc0609471001606b49e3818101aa436c87490cf21be42541f883a50a422e120d6c1d1035e06b408d82bb0475002e0ea83490606135c0058109238245fc8d290bd25da065c0e8400b89ae1484003cf870016001a181d0e921ca135c20389c483ab072c0ea90de83a303c40e88d6b005a358493c9288859b01740f7c6431bc10426038933081cb0394259805d00ae055c00e801f08d2010c0da82130212181432085ff0c06090408d83351582) (q (ReplayFast.packedGroup 6 0x1a8c91d80550cfe1a149878b4493b319f49c949d19fda43140cd90f09397185c24249c9a96e197a4e2c8a70c2e123c2aa85ea93531a043ad498984c252dc9fb4983827e0de24bdc0071dfd259e654853d193d25664c1897a929b131473b867d27912516378954690c317ac43085ec928350a49f2493da69e0aea49bc8a70c2e17c42f6844d0aa903960728164926b1c6ca8494d292631c0c3828dd311621a8c26382b11c6524ae2df8f4092531c9c94944879cfe54fc243412d8e0604b2493c71b1875249634d933d247520b66a4882d1ac1245e2b5870e922b229c30b84670d45243e9d689ca91ef30bc3138a0491b700ac00d823e86c70d8c46d4119823221fe43f871b11b518963128d1a91db3c0c26d883691b7295c3138d1a911b052c1bc487f8e360d8e30d863314bd0d46632836318ca0d4241bc4ef0ada03c626980f10acd182e342860a901b1b2c2b046a1815e50f2307c67f0d35183636a86d10e0a144a241c6d50e0213bc3684119823220dc40688a72b7e120c44681ed0c1e4a9a303c0110145120e41b8119101a56fc45386170c1a23d4342868711da07ac0f08d972ada120c2ce825b0c0e10b438088f68c1b203430686850d41120e03384430905183641b880d0232183406186a183821302306c60d04ba1bbc45386170d42182c23e84850b9221fc21d88550ada105446d460d8dde229c30b860d27ea1b2c1c1914d0276179a47bc6d5114e185c23e933f0862155a307c685121d130668487270e4a18cc50141198c1e0974446880d106e046445388f70d0a23b498d80af114e185c24094750ed211f424284c1000e1a8c15e8e3291ef203447ac6170d35183e446880d106e046445386170c1e23d40f688f7121f1a1c47648f7911a23d40f68617101a20dc3078119114e1a8416c88ec91eb185c40688370c1e223408c88a70d361a1c47681eb2ad923b62d285a7018e081c419488d901a223498d48db8d0a1382446c61727220702439c1c12635210ea338ca2907328ac29e8a2c8383229c30b8d070d3637ac42141198dde229c30b814310724c0c71f8f9909f213d44398c01245e223412d8c1d03c2070403394b30906046447748d78bce0f0c1198345008e0af21f1c3e107c6031a46ac71b11731c9c50748a58e36283a450c48d17e1227638d872710d3283c3198c34906f1c9c4344449824e20da21ac5790892144c2888435024111262bc84f1085a0484224851890ff173443f488b8b4a079c2b3487f8d96172c090851290f715bc83785610112043a3e2c2b70f8a0aea439c6cb0c1521a65f28a3a90cb229c30b885290bf49c42db4853955a07f4ab04453a11e114ca2547658eca145a421c687018d183e342860e901b2034319862b14cd20ee2c893269073050c45386171c7e1b2c9818c010b32165c12e80c700d2121241bc117005920ce2b585b6905b10c40904813a8de341a407c31d2a85203639193ae88c30f0c1889563073e118419f480b877e55a2404c4f70bb9200e3ff947a90031c6c5a98391143d160e62b85830b0e31623ffc71b0e4e2fb23fec1231a911fee2ba8b768fe71fcc59a87f31c9e2e023f9c917079a2c7c5a947db861e0eb614a83ac8fa70aec92587c58092090232cc2950cb11efe1858a2286a30d4463643ad891a13ac0b883ad0aa51ebe1ed92208f5720b42a947a7906622e23ccc83f0f2e51723c9c17124391e4609188d28f0f0a545ce4783878656641a08233045a1b3c9b384d88efb02c491b47759ed63da225acfcf237e12d48de47718af63bda3b7c18f1c1a37a4526476d81b602621f2c5bb00fe3322084ce4907c903ae111835d05d221243d480ea814b0424052405d8212017215ac109056901560848054821f04240874081821202020ecc10903b1070608481c08517042414540a9821202a23b2c1092505048608481208ec704246f14481821212023a6c109260d1cbe0848ae48e2f04249e846fb8212363236ec10921c51ac6084908a83fb04240fe469782123b72339c1091be919560848d9c8c7704246af462f8212372a316c1091c2d18a60848cec8c27042432a45e7821224f22eec10928c916ae0848b208b3f042470d459b821221922c6c109106d161608495828ae304244e84133821204ca2b4c109181d157608488ec8aaf0424a6c455582122eea102c109040913f608492d889f7042465342018212080226cc1092b29135e0848df2899f0424a7d44cd82123d8225fc109298112c608494ba895b0424a0a449582122f02249c1091289123e0848e8c88ef0424498446782122e62232c10910e5118e084924488c30424409445f8212489a063c109018d00b6084802c885b042490c442982123292096c6d70259102e0f881a6881350cc41f43f98582197a1fac09901b61a7a1f9c6d7078a4b6a1f8cd43290d0fa608d8b0c87bb05c46b143d998b603649f883d901250f6e2ba8aad0b6e316c06c81b727e20f6600d9246874f12244cd401d803a2b121c0c35d04460ba400ec01d10910dae18786df0fe10d8e319861b14310d463138a1680bf16f424684e7084a017c9a286b110420e9c986434d891a3572198c489277d0c0e013945085ef041c3a78f7a859f0424ad1818b1792128476e866110e6022483742cda7be198a164c09b1cfe01244d942c398a651b463842c182120d4214bc56f0e1d) (ReplayFast.packedGroup 6 0x205c2f845fb849a17ec4b54aa7887212fa548d24727c92a3e22e8ade94ff4a8493c4a758e0215ac5bb4a6784e6461a4fdc9fb04462a441f88a8e93f727f41f889fa934f269c3ac822314d9297e2468ebf1041294e1878ace94871c6c5fd46278dae189a1efcc1f1f2a0f7c626435187863a4c31685ef0d9a29e214bc701052d03f61a880fc80c7084c0314495929a125207ac64501e920b63f4882c859b0efc1664a3f8b3237aa3aec40f0eb928ee2b78c14929b17144a6497989e24d9a3e1c2c50f85259e6f8865e8cab1bb432a45898dd2162227ec70309f91b7618e86dc92b30e5c6fc47ef8ce21fba2cfc6d70b3d15a603b856891db0b5c8f940638032018a46bc2d72b6d227618895808ce739e4339462d9cf218b227dd41709f521fe38d835e90d325642a1853d12f1214e41b84ab018635ac476483d8822013c22b460ba6a23782286c6d108221434aa741c39cbe214a092c1c3024a182c59f4327816e0c9a3e2c7c518be14e462a47c58a7e151464f4773843e0cec9ed85e081f303e45fe47639822141c6014307824638b2005c00b1bb90ac61588306871714e4272838a8c7b05ac0d144c18a8614e457e436d861620f20c2c16901de059a005c00b06d903d622085f0801718f400581850ec60f0c07a822d0466229c260842d09b210c4ac844c18016229c3b1863d030a0f0c07a9567046608b4216833b2456130207ac6d50146185c07a812306891d8e05183a11586061431e95670ec621a40654763801618f41df8703030a559c6bb84c08def49ec2838cca830b09ec0c2467992ce150c66a41858016061405780b3122906160c2861727220db2214c1890acd061630b8185272507063b183c308510616005889d114e185c05181852b864f549a88ac30742106410f931d0d461a6c24081c108ce079c1f783b70e361bdc8dc87730a7226f227cd3e50ac9061627c800b15c218f445381850ec610a611a89f702220d120c2c63d0016028c57084f910fe1b5c453861701ea10a40c28e3f018e04f434388d7268510a636b80f5085208b41a293f9067d13e60058ae10c7a028c453861709f21d8c00b87c52725147e28f86788f8b4fb451f92e50ec2367a292c6bb01e913e60058ae101460e8443f86170f8a06140a084f9085214c400c81e1025214923e2c8a70c2e119c0638687268617343e240bf817e301a512cac91f0a34cc8464a058b7e123432c4843a72a210a4fbc6cd062a0c5c4f6c48f1a75002e30b800b13b21a8a47bc8f70c3618cc503441b8642106a3c9c4e70f2527166b78a870a61261e6b5834090e70d04305c443086212fa1e6cb5717f60f345d3429ba9a22a7a005c00b04f751d498e425f83da07a429841858dda0a6a005c0a3114e2274005860b0c7a4f542228433097e4d4411889c5258a097c1de9259031606142d3887284bf18f444e92e5114e1c6c051800b26a208c49ea8e7f258a185c351825f273238cc42a872711aa1d541af8b95153e0a54786827b1f5d2606a6f8a0f07222d2a4a8c17125a921a60518547130218cc4348951079a27aa4c0c0a30f6218cc2a3495193ee18cc5e3438f87220e3c4f649498036024a37bca05255d1bd639381d18e362d2a005c63d0c2e2274ab392e527aa4d4420c8445043e08ec1098a3f0146074495586f50722002c38d8a748017002c38d8aa68017002c1858a248deb1c6c53f41d18c2e28ec37b83910e361bd40e8894915e62bec58186a300fe49941729157104107469dd87cf0fa20bbc3d681d1130249944c341d19d0a32040e886a28def028c38d86f70dea2d744a88e85159928fe3768efe94771c6c37b86f5125e27547428a369473104422b4659861e1962516d425097128ae3938bf4944b1bd441e493d927a0ada41ec1071079286e0918a4c9433036415d41a582d60692500c8371a9111d623a8f5c9397041c7bd463d91aa18f43ff460ba6a208c49ea88a70b821b4c30b86ed1396182c50083e72a021b4427c858c94031c0c9a893d500a2170436986ed1401285e3908c5e940b4c4474293749407488498d469d8ad6134a12fd3a50d3a097a500c41109f927c638d872516d927be1df870305320adc15d86bb24264d3a4e5c6d70c2e03d24a6c4370bd5251604684c681f703ec1be493784b60dea0e2c049009a071249ac92113da05c45004839a04610f42e2894c889313e44a240a3814637721efc5c50b8e112208cc3df1071028e1b681190c2e028c377935112f6272a313c3c528190db638d88b90c4e379a1afc72727a64b4a051d31d0232229c30b80a30ae654f41af836d27da21862168765824248aa23bc57306df137c2d7436da63a185c9cc86a3014615cc42f435f802e113449b86172a7a1b4c45385eb0d961b1435f876481470464a3b931d0c2e028c49889350232185c67993d50b82570ca2c88611ab21a8c08c861720121a149a886ef1dfe001c36988a705fa0d7c1b6847708ca36e438285b286bf1bbc77f80091b6e0d7c1b7816492631b4c34d86a30aea24c44f784dd2726490c15792da93df48fc94789df85664882498c69b0da64f549a8868524d610dc910893116b1028e08c9477263a24d436988a70c2e1bbc9ea935100a2277c0148437081e103494a8e7f26823bfc2cf800700124b5c05149dfa7aa4d4402885c10dde1b4c45386170c222184258825b0d36)))) (q (q (ReplayFast.packedGroup 6 0x153c1ecc5752ac24ef41ec8aac8ce717ec0e0800b0a26153a2fdc1c1017e02f42fd86d315964c74ab08e5f277a2ab491081fd18b619141d08ec10cd517ee05f80bd0382002c09c931d2ac22ab40ff859708ce0adc10f871b12524c445d795ce86bf144c98d41c19bba1c9c05f931d0bf60704a3a8673060e1b7c005871b10f24abc991835f17f6139c24689810ec62fb42a2841f0e851d8e32286a3090e3f8c33e8bca8ce715ac2c889c50ad616442d885312612054c5c345fb9bba1c9c05f931d04f621540e086df001619cc2fd871b255e2ebc573932306be4dd45fd830b2b3a139c24687cf0f921e7439f84b921ee54c22fdc0bf263a070413d8855289639fc9fe871b26460d7c5fd8baf091a17ea339c71b175e2bca0e0c7271bc202fc98e800b0ce620e442b9475046a1d8ca7e871b03824d44a508c3b04c64abc5fd932311aa1ffc126848d0a8a456242bcde1001602fc98e867310721c6c36f947710aa2b0c9578ae725a64134991830b2b3a139c3e487d10e7e1eb4a9890f70a1120e642b871b107229d443cc71b255e30d49698bfb264629bc21284e7091a20fc423874524e61e94990942290cf15141f848578e362b9c61a95d111a921562b589e10b224f944e24839840615dc2d892af186a2fec2bf85910e8e4c8a3b1c56b0b221d8c39d89c48ec715ac2c889c50a62053c5264673a63a02fca2593e30a5656d42b986578daa02f46bb8bb70ca70f9c00445fb87423f322a7c725184a2c2c54b8ac724bd14f63928ac6817f1c9c05f43e984060fa2289c2032ac1141e7ad8f630ca23d12260c64520462b842e394431071102e2608af50a7a2bda1a8c11d077e37345868120865715cc536851908f617620b9c2351cf20f0c48e833f0866111425f40bf9bba1c6c4c0871b06a24c7405f832b08163ae413d86df00161bf40b98c1910e2215c40e871b0dbe4abc27292650a0e106408193d50ffe144c2a7812d247a266c98784890d3e199432986570b7e2e322a7c871103a509c22e8bf48a2717bc52685b91e9a2e520b9c23526a2306411a8871103a19cc0b985070832040c58f85ee881719140e086a327320bfc9388d0706d720cca374351865602fc98e827b0dbe1ff42b9812306a22b3c91594ff0a32138c36384f30832111c6bb8763077a117c2ec935106d62a4c6098c0d17e228145c2436b86d614fc205436b92b62f9c5c085130b7e0dac40a440b870a1b7c00586fd10e221d43f587a10a9e144c22e8a9b1456102c60d4513951a2f845ed840b891a4e22195cacb017e4c7413d86df00160cac20583a10a26191435193991c66542c33e927110aa49fa205c00b263a02fc38d8acf074217640818c19159e17ec36f86fd239621c431f87cb1c82219a195c6df07420cac20585139d721bf443888750f9620743d088790a262ff243cd2af24ca10649ea854f2b3a219e5478ad088171c6c20580f981f24aba195c3a10e361b7c5678a530bb2040c989832b0f7621e437e8c19159e17ee29f87fe8bb315cc53680d50b6d153e49085fb12c9144e4af8ad6881719148e540bf817e0e3e38d8980817f02fc494438b8aea55842618aad09b605d205fc27b263a0e2c1c780bf0e361b7c00592af0a2616f442085d9158a370c96084190ffe102c5f8853913f502fe38d86df00164abc05f851390e21bf407cc539183102fe53a80f9078616f4005884110ce2b14184821f017e0d12205d23d050211fa05fc103078620bc40e85bd001629d407c886706120cfc0ac95610b6a15fc05f874515f903e6a4080f8871f0e2c98e86df001615cc09185130a32138c20c840b071e0c3c59d8176871f0e143af838e881724a409186df0ae6146438d84190016221441f879b24e621d437e949702461ff45b885730a26138c9f1857f2646102c450854e8ec7319c443440ba646231c5fd438b9596102c13d838b15ba258c6018ad3020e1f443d687628717102c00593110b7a0c2c73d822513fa0e2c4ff4ad395ba258cace8c0288172b2c2054a6da45605a40b284f303fe05224a1c3bf1619102e98e86df0016102c3ff8a6d15ca14fc37e88710f962ccc0818943163224a2536c5730dbe294c5368103245614642718419167929b652985730daa1b7c5698a6d1606304456e853f176e2e845c54b038b7a1764a01873e94db1b7c424879b0f7621d45364ad38dbe1f244378a6d9c821bf429f8ad6881709ec98e85730dbe002c59a840b245614642718419167a250e1859310881715cc081840b12c62a6458185b7164a1f440f8843b0f1e069c03f8bf28817040c2b98b37164a211c424843b0f1e1eec720894314da2b4c2db807f08152cd62b986df166a48ac28c84e30832294c59ec929167716f44b74a538ae61b545db8a52966b040c59a8929166f221420c8b24966b21243dd8b339c824c42592c5730ead2c8620c862c963f1b3469f467397ba117460243518ce639e411a83511a7e53fc22684be838339e40e0499198522644ace8b0a92bf56744af4b198b7a2104433888509c639d2586c31f24b20a647064b039c822b724a6c437097d12564a6845f09292bf62838bf095f713bca6e8f0295e71c6c988892924be2a7a572cad71526497c6084ae18c8a352a567c6451ad1294e1858a52959b50dc0044ac9886e4c0255ec22527391aa619486a90df92abe25f833e902f) (q (ReplayFast.packedGroup 6 0x4924ae24999a68e32ba375c6eb16c61b9c5ba46eb8dd21bac66f499796d62a9c4d9498b8222255a29acc33141a14d460449578462255a050c2630e62028232cc0bf16f230fc32c89988a6b14d454e41b79d8206dc0b447db875a13423c0c7db136d14d65a48c39182e2e4c18786e90b761e041ae41198232293c52085351469255e2aa89ec92a302fc9f9487990f228723edca4714c624b452089e913ea1f6c513465997ae2f42268c98b12ea26144ab8997129e2664a34848d0dce19621d6cab905d22f1c5ea8951061e2f5c81284d1075925465a88b5516c62d9c5bc841f0a6e25425ebccf907ba34925eacbcd16622efc5d28bd1049a123403f91370eda3ed255cca7d136d2aae322848094fb29f455c8a89127e0f74555498f931e25fc29a8984978f32845ad8cb5146a0f745d44a25a45634d43658a24978b37a44c846598b7e19625e0c69f261e132c02889909777117460b4bb9aa1e31f25c4cb890bdd2ed65c9872b17a926764ce8bd5283e2df47cd8cfc97631b3425f844b0bdd2ebe0d6931a9757327465a845d18a521cea3f92ae85872b1c161451589da333c28a870d10e52e9e36086c30d7e0cfc38685ef01e2508426743ad875a2f32481cbcd132e33d46c28b749187322c68e8bc513262dbc6788ab30fb6336a1d6c99719be33d464683ad157120de4298ecd106d22264898889118a22a447288c312052e8e7ba8d171ef52e862ef8dcf0b7634925cec42525e92e6e54e896916922fe460b8b9318421f6c61f4b998e5630e25c6c6671f71184e2dd8b2481df00b430980ef0a592e2e58380471bbd2e2620890ae970b53d40494b838e361c9ca4b4b818e361c9c9918755091a2fea2a9c4eb0aa52db61938a7696cb166c32f4ae9821e2ba25b0c7f70ffd2d4e03d80ad27e1260ea3785a708ca260a466cb5311992d7601684a70d2d2d66ac2928696af11ec2884b538d9655224bec42512f9154e0b88552875302fc1b48a9d187230fc5a48c4707522e4a5a6d44b255d2d069ec8a00967f35dc98d4b3da4b22c7c7064b399e5211bc8724b378876561a59acb95061e2d2a599c72118712c9621292f71b8506c60d892589647464c281901696430ecc1f68b1f8766079492c422984521d2a58cc70d24dd2a9e2268aa6961b477c23591d29617038c0634b03a2e644741528fd495fb03149954af595ea32cc6584afb8b9e198a57bcc7718fa186c6394af5998232dc65e4af3840e059a576cc390e4234a2575c71b28f12ba62538416959f2ba415b4ac7958e2b3c6574ae592524eda56bc0bf276d2b4e9ba8721153a01fc5fc4ad186d215144dec9bd16720f3c1e88b22835f048c0d74acf883e108c6454ac78842108c63f4a9b91520a544624a978e3a2d1a328d1dd22ee19448f54a95817e0da248bc701122d06be0d783409527133c331474589ce1d1224fc49f0cc50ea618782950ce20ea2547cc5d0ac52a362528a9494e333bc6f793970b0233aa536d15d239609c48d7491d9d820d1c15f8041246522860a5852e8b071c1438086ff001254042c1406f80de247473e828711412996a9e845e88f346947a88479233d294e16b800280af015c78248399072298a4a4c051129128ee8e9846f1ec925ce4b9871b12e128ae232869e90132bb4404802c944b192c2f64a1fa7fa002497e92a5269d28166ab869e80af015c1368a2493ff21548e047319aae3a521d8c3b10e6127ee4158e950c9127867628a64938b1a4432f49918cbe198403d82c0826f04dc7268f3104e6442a09bd139026e43ea4c3c5e90fed2596add85b68a0f287c38d8a1c822b17a44a4406f80de09c4139850680df04548b0806f2321045613b811492c711cc79d495f9ebe256e4ad827104ee3d4a4adcf3d050e44e2168c2d112b655dc835495b869e0d2c83942d19b26453a053c5f9014d0b2e16582d305a245e24a6cc5119ca32ec29b8c7883af075c79d4949a8be11522c1c4cb17950ec62c18c57076231aa490ce911589045608a8f570ca23d0a48ed12f1ce244da450ccad1e71221e0278051068d21e6520845d14b911d623a91c490af3c7c7ae485588e63d7241cca27091a291a3d7c0c526f51e7603b807b098917de8a585f723a11d8e211944725991d0e38d8a288d0f2ab4ab0864303f918be2b987570a3118b662d8aac8bb313bc57d840d0acd155e18c8a3b0961153e6dc85e70aad142e1e195610c5e0564285453d8ed616da05fc0bf0de9142e1e1862f1cf208d448e833f023e2532260ce2d0bb102fe3aa8727017d070603b82bc817f142c05f81c1098214f498e854f0aea1b5cab093bd155a0f6c1f382070e1e165c62d894916b1153e0e0931d025a130229ec35f0381142e05f81c1098214f400580bd0a9e39e411a862f023e04443168437097e0cfc1c2843d02b2558436f8aeb0dfa21c440e850b185118be11a83450c5e1b34a0e450b8206047c0888b210a1518be11a8e79068a18bc36692b88ce749ec89e81030832354a2a7c0bf0382130498e854f1bb917ee53889868a9f02f436b95611cbe04b4556922103fe081c91183e70b2e07f435e950108ce031c34f852f0d0e054423f86488a7b15e495844c19bba070405f800b0bf6153c3698bcf04f6130429e93bd155a316c3d78ac307420a04335453d95d614f436f86fd10e21f2c4c8454f8bf6070405f800b0ce6) (ReplayFast.packedGroup 6 0x117460c43df81da0e7c46e83810bda192c2f788d31b6a044409894950e1a0d5c98d413181da2374383813106221b4ca108e7f0a1a3f1c5498ba70e362e04393887f05363ef204cc0991daa0fd21e6d271297d0e062e385c5073e234c6da81110fe2086c5b6436391620de21adc79f13f90d5e2d795610a7a081c31484c685db2f4c34f867d0eb504c63c880ec822f512c98d40ed822e03b4526873b06260ef438186d3017e170c4d992430e6204440a7811f043a133c3f88bd30822103c3f386f30a6206c438740ed822e02841ef8263017e193c4d98419087a1c6c393872311aa1bd46f092af0ffe260459a86df26a2151437e8c3b10e221d4437824d103a1e843ea835706b6141493280ed0d5604c216ac545227904c628f87f3049a515c09882d508b619ec3bd411796d602fa050c0a1022e1c9c38d80bf125223549ba86f51bc24c6c5fd8a9f05da0c1c60584251cce20fc42387850f4a4e242448661164e19948848c3a822f1c9c38d80a107ce02fc46a86f510fe3784164924326a239bc3988c3b17da09347d8811715a23eda176c3630c6618e44158d2084c7185c921800a822f048c2d592b08143045c13180a105da13fc5698721070221cc61940a1822e098c0508de113ee4d441d6c72115d62eec576431598fe01fc5524263822e0284367899f19262afc03f82631a46134418a8cc3084a0e061f383691f4e39fc88e43158246311c915931684c7045c05083150d9a267c6498abf00fe29a45bf83e706d2311c3958d3126a217bc1318d291cfe09347d84117822e0bb41c0871b050a0d8c4c08929255e1c9c07c83cc85db0284367812305d9045e0508117062e0c5405f89b32486123c30b838f08321c6c14287c50dfa21c440e87ff255e1c9c9338c188753548c8864117932e02fa050c0a1002e026c1d683e706d2188c0508017075a045c0888de1068a00a49a893710b72170c1d484f315564c6a279c36907ce026c228872119262afc6618c7d083e2c0a1d6c0bf0672045c05080170136009c131871b11aa1bd4393887f1876093407c8fb6822f028408b8e9309e65612050c0a1075a571c2ad83e706d2182c311c62309fe2b4c7d34623933e324c55f84d100fe3e9a2adc381014114d64c08f2d11710eb6050834507ce0eb4305838106d2378498d84ff0a6a151e32184808a6b113c161911c89ff13443908a0d109a2a72268cd2328e62afa1e6c3f117f50eb605087fd0702182c17684e31bc220ac4618b9b26ea1d54991935f0e4249740b887a7157d0e0605f833990563782176d22b263506ee0dd853f0fe5028636b86f305da1c041d684d1014220f419c83e715ae02fc1c083690a6a4abc1f28425223a1c841118abe86730eb437982ed09a202846f0833907990f963908a68879b14d436b931b07ca06b219cc38f07ce571c1e6833910fe3f2a19cc6d706722eba1eed133220a09b47a440a18de60bb41d684d10dae0f9c05080bf06d20f74a50811f149d028637982ed075a1b5c050811f1661134638086d7024e120c1608836875b0bb41a287fd075a3784268853526360f9624086170e42267c6918c93157e29a41f28d2889a30bb41a287fd075a0f9c1e6931b0e1a25bc27f43cd8a8e26f4268871b084a0f3227fc70d0b6e55fc38d872726ea03e43f144d18a8e147c0dd842713790eb698d82ed068a1ff41f383ad017e0da41ee8aab23be25348ba94c716661c842df83a887bb0c0434582eb1a5646721d6c7010de61b5c2e186d10b864d2c2ad866285db0eb417686f30dae134408f83dd0dfe0b0427f44d182460bb220ac6450be10eb617686f30dae048c20a80bf0c462e6c3c094a1157253f413184d1075a43e432289d8882b1bfc5aa42eda6360d141768de1082a1f6c1eec0bf15ae4abc9e0878107ba19623edc70d0de61b5c3ed85cf102616dc0ff85af0b36562c33047db8e0e13fa20ac2ed1bc20d141f3870d24561b2c3b485b7040e2d9405f93b717361e041b48a7d04461c84a6390fe85db0d1438386f30dae0bb4555899d17122d54a508415017e098c5cd87810fb629f24cec34515560f9c38687070de61b5c91586cb1b7e25bc2f6899d1aae27ec93680bf17361e041b48a7d1c262896174916289ff1b4427f8ecd0cc50bb61a287070de61b5c5128b550c450bae17582ec96ab170c5c44b318aaa087402a459f821e167a10dc21b0aaa02dc1304a4f8aaa01524f0cba5091a2efa4cec99d0da10086010802509fd267610e842c87032a8c6468c8f144e2fe41c08ba492df3a2c2db490382ba16da178c92d144e01fc4db42eb85e2310c17882ea91c3322c678848d1a3921361118c328fe3044408f802c8f331e6456247e58532063a3b7c313077a496458f876e8faf2fe461f848d18410ac602482b08dd7139c375479380fe123494c46eb884a25ba175c2eb1539199e5bc838d187d175605f88e087bb0f745ba8b31129e2d545b3861f02e2175453743dd8b7a1bac1ee8793061e199c3f88c390fca240a3c9cbcd17662efc30f8e5b0a3a1d1a333c30f0b7e3d343f887d710623e34610879312d10f765d28975191a2fe41ee8c868c4702fc37593c113c2196442685bf0c462d8c598894f16fa2d545c68b668c4716fc5da830f0cce1fc4311899c909b2e646934667849a16fc42687f10cce26763f2899c93c302fc4f049ed84c6))) (q (ReplayFast.packedGroup 6 0x24ec46d871b10fe26043758d77066e0cf47e9832b9c5a0caa375c6f50dbe1c6c4c088d50e4e02fc95784b7084a0fc47ef854517da36ec3759249101920be1268ddb0b9d204603f880d849a3eca14cc3130772176414c8029031d1fbe5c3831316791fae3938ac30e36026c10f8ea3017e1bd46f0830b1056288c61d42439096090a3a1d50b1a09079676f81e5007606b20f2c1e5160e1b3400d85d88137032c04d892881eb02f41e440d181ea0af2050c58701a1026e04d80a114860e643a140a1a63a1c6c04d80a10fd61e4463447eb8e4e1c6c04d83850142028c63488dd0fb64abc60c8a0f078610945959559153d1f6e60e890105ba35f23dfc4250a11026e04d84a58e4e290a0f2cddf160e0ee4ab58edf0ad2005c0f2818f2b761d042c984a510191e8603f8e8681371e8405087270e3623541cf84f31b6a0f0c04d887f153e088c7d247a181421e84051871b0f7e1b54989872726364b4c2b98bb7153e1f6c7fe8f8f0206211c3d2922b1a924e2436593230912198c24687548fb7106421081d10ffd1efe05080a30e364c4c39392af209a109450782251ff51e8639380a10f424c4c051871b172a3104186936d1cf51e8639380a10146229438d8ae7044a1c6c5ca8de1061a3af4511842107131e8461d41d18c5e4c6a050c8d501420e4437a40a18e4e290c39381d111aa18cc38d80a1064a089418583890742446451187cf0f36178421087ff0dd737843218c3a81432354319871b12d6074436f80bf0dfe2b9c46f8de126361efc5f68dbb187616ec3ed80a1166a0f0c53a8d7718461bac60547db8dae0c4c1de873b149a4b6c0ac81b10b691efe05f86330dfe11a421087bf078635dc4338c0a8f7f237c06593d301422a7c5268a1b0446571c2278fa88f4f1c9c05f88f710a236ec4fc47a19b761ffa311c7270dea4c4461d8623153d1e7e0608b648f072b045af847e8d0f089c03f8fac8c4b2bdc31886248b9f187c88445cd9cbe1a1a1c4c3891579116e2e6845a893f173c24f429189e20a423c0c0f310211dee05789ee8e6302b443d472b88f625ea2a6c1230f050dde1bb854c81ab055c06a471786361c5a391c6e10fdd15a606d85688cb3235c1c14623844e1efa2ecc6630e8212a22d5c4250bc1159603c807b0ac9154e2b58d4e826351bc90a40cb8262032a25cc1451fe1032e13d80ca8907281c1cb8ade86ef27049aa40cb8c46032a131c26307320e544474263915a0e5c44940f5808e2b3a065cde104c616ac07a80cb2b7e2e0a131d31b0e361c8c2d5865904c60ddc21492250dfa21c4417848317021c9c99192d31832154c5ca44838872214c6a443778b561c6c2148377274110a62f786cb1ae50dde32c85ab0ae61b4c5db82630e46489437e88710fd610641bb8b8110fe12e21bbc0ed0cb216ac21c8941089a1c0c2b986d3019603d43f484290aaa00b42f683df06ed10a60c585d886ef0c642b984ef09064dfc214821d04b20ddcadb8af31d551c8e2d595bf01951a9e27681d88cb319646f0467b8b86198c4d48e948cb316ac32c870d263a2dac74a867385da16da32cc9b30b8656f43318f9f1d2916ae2d5862381da54722d5c6230b5618e638d872701f1188e6f085ab0196050c31188fe8b5703b413185aa8c473e6472c460ba09a2b9a2d5d311255e06ec96942478e4e2b8c1cb82468ac71afc36686d306f614f409d821a8ab71c342db453d8d961b149ee45358e3619e2206ca011a923584206885289ff3334ad2856288b70c6c89a44478b4a137c34f428582863e62065d477019506ee08386a719721bf2090d4252711032e09080cb037602f405f86ff0da6280a0ddc0bf1366032c2e1843d088e2a0447e80ed1596098c05f89b30242032c14286fd10e220741d084470832170c0dd83e7237626f489e932283770efc4b340cb824202fc4d980ed09fe032c05e81bb08b61114567445b95960e8429a83e709a246e20ddc121019602f429e80be819713fc05f85c30196116c47e40cb817e03b456583a109fe26cc0908535088206ec065453d8dfe2cfa29acb070096377a090d31b017e377409085c316d615d4ab083810a1b1a7c176c1ff040e166a090c0bf0b8626cc9218ddd0c8a1cc40768acb07422dac27f81212942498c17688d51e1215ac1c08b5d008a3cb21c0d50510bd048609080bf1bba2dac2e189b308721432090cd490ada02fc4d9844d0872170c5b580ed0da64b6c1e48121095a0e02176cddd017e26cc17686810eb610720b4c16902ca07740a444ff81da13fa286c663095202cc0618b6482c723a406e816289ff2b2c1d091c081db03b473c8ddd09fe1b344fb85ef154e23fc28684371761143627f831101da39e436685ef154e37744fb80bf0bda1b2436993510d9e1b0cabe83c30a1a0ccc7e3891d17a61a6438d85348a1b4c6c07683c3068e0e1453a871b1bba4d4427f83112836098c37e8871103a03b473c86cd0bde2a9c1e1850d0ce64c8a286c727181513fe07683c3067e13fc1cf80be89ff4c6c4d985c301da0f0c53a896689e70e7c46e44d195a21fca076d47701d90e069218731043903b60768131a6a23772076c0ed02620e7c39d413181da04c41c0845b9cb23782098c71b02610f7e52294bf11d104c61ef80ed073e234c6da8111070217bc2f6864b0262116c1ec931a88b71c9c61d8bed07eb) (q (ReplayFast.packedGroup 6 0xf9480d82750502010c7e4956505822f1410589c522d20b84060919b031a05b48534363842610d46f0421da636080401085d3070a237439d8cc50e1a0f0c10e840906de030433b85b702960d8a33bc25908690dbe386885f0d3e0dbc349421d870a080498d86771b6a331408882c111ba1c3418889910cc6087426784dd005a2ba44c185ae8cef08046da8385198a044416088dd0e1a4c6c4e4899104b219cc3484613997634943098c8e881318642044487a55e24e43194435a96e098416b869e8813191c175830108110f961f28a0c88131a2c204437184ba0dc4a9244099a5646ca100c02104020c6e45188af07262362100d311263651d4204861726360c6c6348021070a3784390886509020804506869b06ee245c30f866528622bb46dd8067139e28bc2de80a088130c6c24380210cee31a498d8721141a089420492af03f621bc6f095610b9a07c4576887b1b1510260108721141a08946f086d50ae6365c31793e3176e1064adf81fd172617845178643061a21243718aed0f7635fc80184e3020648aa18dc02118d221d40108c690e422bac506822510e600846348721141a089457584871bc24c6c33b85d3070a1b542b98bb717260c6c1bb95bf1682108451794310bc2161c0b884eb08110c6e2b99561086a2ab43b481fd063622c432486ef126d121e010867718d24c6c2e9823d291a219c6f0886d0d0e185c432848706ee01fc43f888d8e42283243fc28904f20a347d18fa11e1638cc33e80691b0d1a1e433948d0cee31a43908a0d0d0e4abc0fd887f10df0ddc212886e90ff55842e681f115da0d7443dc84726de1e3c20c81a700fa48f2343c5d3047a365c317843b1d1610641bb85e100fe1a1c424847b0f6a3c2c14382ac90db0084634886d10eb1c845758635141921b66f0802110ce523433b8c690e422bac4368873a55e07ec211886fa6de1782436cc6915d64c6c2e9823d10da0ddc210807f097521b6ab08435155a07f400c80270636204c3244867936e0e4c54e4853820e28d2428caa5020e24fa206cd650819212e4258d96905f0c4441781d2863b0c74aa244a3818e166c95a8660882f128c2188416893702cc24d93f0909b344c3df484b83fa4f8a30ec48d12aa0c34988447795da18cc30e847715d51e6627285371d3918ce44b8c168c3b31f46758d2908ef18743b14427863255aa1c5cb091f822be214dcc93084a330a11fc4770d3d05ee5dc8d28804305ec00a80230042174c11f829b04c601ec03b8e99247e026a14dc8cf02f7174c0bd951d183a35f498d82dd0fb61954705417b8042028c2e9838502f6547474c871b0e4e4c6c6f088d518322a7c096822307b64abc14d87630ffe17341c58c3b0832109a14dc71b0e4e2e5446a8a9f0446378498d86330eaa0a6c00e89770f310f6e2ba8e990f2206bc3fe8de92ac20f6c1768bc0907b4d4c9f848138bce44d2407c6d926d11be62e989a682f7028c0bd951d1d32026c10f871b0e4e4abc5fd8c19084a511c595417b8042174c1c286d5263a15cc37c83110f221d7c09181af0ffa37a491585190e0e1b0451e876906f60fac062817a8df34c7401085d30ee208f404d438994ea204c1c4459f8e02167a0b1c16302c9120e24183950732273237bc80f005906fea5b8e0f0d3d008698e85d3004254743ed9515183a0c9c32a4067828638fc35c8bef246a518c981825f04b6165c15a80c700ce2bca010d51d078613cc10f838511d6048c081931d014629d401081bf10da1bda0dfcddd00424c74a8e8a75078613cc10f838511d6048c08180a308c21bdc07bc6ff01ee2c9a010d31d2a3a29d41e184f3045a0e1447581230df201e403d80b5016e02e41938021037e098444646f9a63a54746ee8a7510260f0c279838511d6028c1c48a75043e048c08186f78df220f438d86f6907b20843cd8837958a1d521c4ca75078613cc11688eb0222047c74c8389058252544e4883706f204fc5b248379162549c6f5482fa53a0dfa248c603176e124237bc6f718160e6451b480d8732271a248c6ef26ca0dec30a813f09211fbe06080c30d251fae17086148deb0fac5f7455d818e15742cb8bc325ce1b3c040462b905603f21afc35f030d188e070805c8c371af496745c98e3626e21c7c02b2615061e1c7818687130ef43f741879bc2061c05f86ff0c560e2438d872711aa1bd498d87fb07ea2a7c1118c3b0ad216ec126883f1b060a3c3c282e512ba173a2b4cc3b141e0d7454f43f58b9219fc2ba83810d3d0e2630d8631017e1c6c393838883670b943514187830e3772047c3bf1dbe377c24f8077011e12b427d8afd0ad1061e98d86230c5602fc37f882b030e06cc05e843b052f1ffc38d8727038f0fd461d41878c5602fc311882b030e4c8c95793110e361c9c37a84e7141e071c61d41879cbe15d4250829724d2131c025808d05661a7c77a8697030e166a311c0bf0e3620ac31147a78b922a0214bc56f09420a5c35c86b70ac22dcc78981e7128a166a21dc43b0c5d1bae33292a6859f128433182cd0d960b3a319c575094241bc4d093f08c57174c315931a85ab108c16a462b894a1bac31586310c661e9a375cde1017e1bfc3f5809b043e1bac1e18a751aee1c9c38d88d50dea4c8c9578981289210942a285e117da20fc4248dbb0f0a1ea44178c3a8dd702fc37f87eb0136) (ReplayFast.packedGroup 6 0x17bc21e84370c961fc498d95610ed20d5c0a588b104b20de2099c039070a03541888341263604cc0b1caab1bc104ce07788d507321ffc38d81c681ef321429b8c4881df0eb40bd40e5878608d446e40d580422b9201cd47703ee039406a8021043a1b4c1c2813301ee02f40a1803901de058ca25836f0bde2e3ca78823703fe081c36494710ab9058e222843d0bd22b3a099c6ef0c8239ac97283870b824fb438b84450e561cbc09d818506fa05949688d8f0f0103de07b8377090631a46f081f7085a039406a8021043a1b4c1c2864515561a8c9f6869b1312245c17e86650712082c2da82ed139e16fc05040f78042087407280d5070a10f410b8645048d03be35f853c81cb51dc0db816301aa008410e838501ca03bc31f824681df050c2e095bf08ee17aa072c1430b821bbc3698bcf257203dc11780e5251203bc27e874d2a4e04ca0dbc02103ee08740b185c105d603543698483048e4d449ea863f18d208bc11b8931036e0ddc9318451086a239c679942726822c9c40d869d139e49cc686820a82c7008410e83850672050c14295bf08921d3c0b183fe867310b4175845d0905091e123871d18d1087610e833880734fb401c85f10bd608dc0a24039888a10cc01c848e83ef07dc56d4217a7da085c2f885eb29de08dc2b14483a7d24ffa23bd45902c510d64e194a48417082ca8c42178bd6171410b442d890653cc61c4247848e17d2045c08b212a022c715900088132e8c2358d1e87ff03942f743db84c2483c058893c872b53bc1d941458da61b2c36285c50289085e2f585f10d7e08dc37b41458de212c425c802c8073051410b874d04c100de84290f11fda27448fb803700710dbe2e3822f0bdd0c7650c893c856b518c37a42178de20c7207dc0fb0da10356a8e80d484172b641ca880c836f15cc430842d0872144206ad47701a90486a13841f024103de9a881430da6205c22580f72516096c15a40d581aa0dbc10b8de081ab0dbc369838501aa1bc40a186fb2b7e14f46f08e590415035698d836f01aa37841ed82eb036e4ffa1edc6d30b6a2aac87c8917075738cc33e85a6836f117457640ff81fe383491540d586de4c6c6f0820703fe4ffc34481b7070a0eac745837700fe035433e92711182361c9cc8379200e19140a582eb1fca48ac29b94a481ab1a240f893ff21f20bac06a94a5083e0f6c2728ea487b7041c580845d16250356351869f040e07fc2b993e301aa08fc3fb8175018e113421c86dd0bd20b7ca0888608757081c0ff857527e242ec1ed867d1182361c1d543db840e15d49f890bb03fe1a7c95a857119ee0eae6e98379281204ec1e485af0e2a4f1a1cbca4114d2289c52380a114c5018e476920f00c609821c9c5c329424dc42f7802915250e262328f3508c50dbe010833886c751bc41e433d87fe3a9219cca55161e0e4c61942eba9aa09d650e8aef07262faa10ec90f07320e5c56e42178dde4f5431f93511dfe0144acb420b889217bc3a78162840301249d841b790ce29ca0b6c213139103de21b844b0961008607b80210fb104c663388c51232237446c832707860f3c3a188a881ef08042e9931b01ee1f6c32a951481ef080474c931b06221b5c0108385026205b447583c308c2040c088811f0246237401585cb043e167c9e08de101ee06dc0dfd2af0eaa21349af41b78aea0dbc98786a309221a7a0b6c1310dde4c6c10083110042174c1c2816d11b637a40db92871dfa1ac49b2837b042e052c09f81bf07d64c142db41bf8dde1faa0dbcde10ba60ce410f8e990e1a0ef419e8547036e24eca3085190ba60b0ca3e92af0c664dd43aa935f1b9e01fc4238fbb0f5a531ca138aea836f151c19e83db0e1a236c9da84cb009206da0b6c20100420e142e9931b02620c4436b88dd0e7633143c88db50e0e1c3408888130a9e179c016859f081e104c33183e50eae266c161816d224244043eb8721298d05b6111947c8263080474c931b062200841c2821d043e04c447583c3045a040c091816d1bc229d49e0820b04ea06fc175861727321a6c3f78b3d07d612140a6837885d7184c243935e841708b41e18e9906221b5c2ba812d06de186c0df930f06f64ccc105416d87123782098c21d043e080474c931b0dae00842e988db02da0cf408f812305d604c405880c1018a4fec1d585750ad609d422b85a706c50eae2e9836f08ae1d5c13a436fa44216bc3808c5a8263174c098869309be16bc2ba827508ae0d8ea4985b48263174c20481310aea217c34f41318ba6115c13a87570d3e15ac09882fe85d7174c6f488db0dfe06b4910869707562f120b6c21d04023a6401085d302da1024175869f261e0d8a175c5d3043a0e14100931b1bd22e1c188834102da008420482eb06de0314060870d1d32087c33282e1200e120430b85af0b4e134c24489210ea90d8e1c285d304024c6c10e8de9170e0c441a0816d00421024175836f018a03043868e9911b6087c34f82e525de401c1b184d3091212ac492923d0c2e10645d0883f0f2e51f45768755003a4e345ec43638e1a169c2d742eb842610d20b6c201070a2e1c10e931b06c605b417580c10d061a7c9778a772a090bae5c3831106820d8c386820b0d7e19cc32f427588ee4aba105c3112a5a20ba0b6c3850042080474c821d170e0d8c32785d31bd2186432382eb0602))))) (q (q (q (ReplayFast.packedGroup 6 0x490c2f885ed083223e42dc92e7100a4f045778c4912e2314c6318c79020e297c284400f84a6003c55685af038e16d42bb92d101ca026c386816321f20afc26e912a82c7094c00785b50b5e15dc55681c725a2081c6f580e5013615ac38686650d3222ec0e0846705da1a142428ff702ba054429883ad02c647348a3826f222d094e2da85af0aee2ab40e392d1040e37ac072809b0ad61c349f1866504a61a6445d84850382119c0ae815105da1a142988ff7075a058c8e5911504de4512129c09b21f21a8c15f817f0c2e23bc26e84fd1f56404c88582f103f60ba4428400f955a16bc2b581c71f3e16d42bb92d101ca026c38684690b5214742a4882725f2003cabd8253057e1a64242815d02a20eb48334253840e22ec87c83ad09ba258488841c78b6a081c2d78577155a039404d870d0b52105423f847d0f060eb40ae8699057e137488b910f222a147429140e58b5e15ac55682531f3e37ac2da82530a4a16bc2bb856b0e1a1c149f18aad003e014498782db0d320b940f89271090a001c0ae815702a221f429883ad238a002c48a8685038e0de491a83cb01ca220c12a816b08661f5c0fd901e8867100c39087f50f1614420e3c3ad00a20fb437981c7048210cc27d92e106d238549b0425384a614962d785770e1a2ab42da90f9063a08f2291c46b1c02201c3bb85488a33157cac54511933e50ec58d44dd89ba29ea27ecaf115f22c14a248b0e89bb137452d948d14e5137652a8a5b15651356837923f24ad12e600d835509631c0c760806b01664a8c2c144af804a149440444ab846a03b2248cdb500d5121e50b8bde8907283c38e8a0a88df3cbc89443ffab6a16ba1dcc0cb28f50e1e4d985ef0b8a25021b0c6450ffd0c8e3228802806f0e1c19183ff179649dc03d8035046e12c4367864528ee0ee42f480372a421674a3785a7269e55bc3b440378d9e3b9414f846f1786087c010803706c21fdc6318c7d15de25c45cf81710e6d0d866108c4717d6305c2c38f6e806f1e24560848306c2056c2da8ed714e253948d68036890700841bc814d1dae16d429d80d488df1ffc3fb87890f65111663e8beb079e2e7a1ffc3870c8a17a405984e916c20ca63fb947a864742ec24140358652121c1d0829f07fe0e1c19485e90c8a51dc34a8acb017e0c8c274934f085a49dc01a88570fe50c8e1ff80bf0dfe0e1c56583290bd21914a3b863f0da602c405780b3095200a49d583231d9a1bcc8dc80bd016202bc05984a900524eac17e87f310ae2b0415d43ff870e0ca42f483ff016612a45e590bb0742111201ad1b5227e3d648c38035058a11bc13982f4888b2b2c3229477088a2b04216848f86d246e2243d29509074de4254444590ae51ea1ffc329070e191427485e90c7e0e84565885716a231f450e8beb18ea0f44a5a4329870e18fc06594fd13661d6c05984dd13e60e845658328877317941dc83ff0052063c0c980af269e10b438a93e4885b0efc74a869905750ffe2ec84ae87734a5412293e70951014e8c691bb22e23f4486e8053215908be11b822f00590eb60108aca872f1afc36686592a5d0e4e0aa8484871321a44c7438786ae4c6a1bbc4ad07750dc62b5855f0c4616ca1abc69b0cb613742f5875b00f61b4c2408916867b0f245f183ba867328344fa83cf14d10ca68898f5d2286471c13694da8637191418d85ef148a1a7a18dc7390d3d0c0e63a8c7d0ce231e2175d26d0c0a294a128c20d0f8609a412842a98df21d6456e822115310a5e8cb914f04e63d9a131c6c90e0e0d1212ec3292621096e7478fd8848f0a541548c8328b908c61dc86cd0cc508763908b488213042478342179d82132a105c227116507de3e29538801f4c9497c852309aa003c85141c78606492a0dbcb8724c209020cfc19f036e071c13485211e35071e2908f18836f09fc1398f78836303040d8419f8a42411c0cf8f1c830314740c041b1815e0c120d4c7b11e9506162b581b10b6a06a492c4145a4da2812093cb2105b249e206ac59d14e2472201cc68b0b3a29c469591ce8043035401c8c6700420c9c0938b6b1cf222dc0784133824634d2078d50b1146236448c88c5115203c41e78a24824f227c46883991219035606a803881e32a6c48940d584c60c6a01cc03901aa03c409386c70e0630746be825d2a4e2f0a093c0f101aa00e418886d7070a175c093863b0b82466426685ed198a190440b804f026600b2093c0d500720c4436b80f10bae0e1460e8d7d08c2096c77e87f1077a06141a140fb8c861842078c0d5007254543ed931a8103020437883110dae13b46bd8127251a0512040c3110dae0d0c1a0823104721c1c0a2808081cb4bbc15d40d580720e140788de101aa03949ea863f01f61c0c9c8950125ae1a8a07dc0f10dde03542e0803906221b5c6f0935127aa01441188055070a36dc2c6875d265a03ec5c38185800e0dc2099c5c1062208c489a40f180723a6401c80d5026603c411c80ef131637820b1ca5d14c616fc1cb40ef852e03ba090c12d263503c601c838501aa237498d816302660e1401c80d501ca061439d80ed11ba1c340818791023e0444a9a85550c9617bc1c98fc726e2106420780f1278204845d5947d26be0cf49ba412197d630245fc8969182e2a743eb8120830b00e41c288dd0e1a035439d813301ca047c0888555092a) (q (ReplayFast.packedGroup 6 0x137455489d2866b450c18ec5f90bed0c560f385190b362f4a185c66d0cd22962178cd1f07a90b8e26f94ea85b7222c2ce42c3878e4b6a13ac6a30e7217b2094c45f025109be205838a843b0cd484b419f934a1cec0c64011821e463c0164005800a00420a0c14111f504065b98eed021d00e601c86d313be48fa01cc6c5007217ac21e81011d820d52080c70706aa23e415d40838012181c9509319004219aa01cc6c50e0e00e42f782b7148a0d5201cc7050bd2132c137819f007208742f486c90d7a1c0c080835502ba020a080c705098619940469477261e552c05d86c90d8e0b8c0638497045e0d540a881570201067ea3b819f04df0d5436286ff1d824b94811868b1de5067e0cf821d800e0d520cfc6ff0e0a4c3c36286bd0d8e199434f8615156e0d547608b572ac22bd46958d0b0a863ba201cc7050bd21c0437f80c3007200a46e084c280731c142f4954b046a08bc0cf85e90072558436283551d82408c394403983be07840ee81ff0d8e1af429987010d921b1437f821d06fa02fc25c92e520460eb401c421d8e0205743fb847f0761067e2f487050995045652e8115187106060c58b5c82ff0084197411580420e345ba40f7830203dc08a947a81ef03dc0cf801f070a03dc0c0800f0b5e15ac2bb870d27c62ab433286a321f2185c3218deb073e05fc10e93b682ff0c4c92c817f031d08761b48aed0b7608745bf8a690b122f6210ec5bb043a1c8450685891725068637486e116fd007e07b800f0b5e15dc38693e3155a16d40d0801f04dd05fe0bf847e84df43e418e833f0682013446d9498803f16bc07b800f0e1a007c443847e803f003c18885af03421a8c6ab86c306261b3c87c80f7030215dc38687050b6a007c1f3836904de211475a83e484df2ab418e41a181ee067e34c848481ef060400785af0e1a16d40ab815d02a24a1c1a08b872b120f9c1b480f70c65045600785af0e1a4f8c55685b508d204540cf878902ae05741a3411588d2060400785af0e1a16d408a81a101ba23a40ae8f008343068412ac31306220f9c11cc36903af477c2398f6483430cfc0ac8344822b003c23493e30b6a1e2411a8239022a20120c0c00f0b5e15dc9f18aad0b6a026c0c084690f12067c40284ab047211a408ac1150fed06062d781a10d46075c2d78577155a026c007816303024f8c6be863883af15dc0c387ff21f224a20d3c313164106860d087fe824f0c4c09341a1a42a1a642da8aad0b5e15dc04d800f0ad64f8c45d84ab046611f40bf84b71f3e009434b8485001602fc0ae80212389060600785af0aee2ab404d856b27c616d40c0921503421ffc34c88bb095608cc23e8f9f02fe12dc0128697090a002c05f815d0042472a0d0c69908d21e2440241818b5e15dc556809b27c616d4351818108d21e244c3819f88d2113c3fb41818b5e15dc556809b0d46185c10f856b27c61ffc87c81810e3628a452b8a37289229220c0c7ff21f216bc2bb8aad01361a8c0b181810b5e15dc556809b001e1c342da80dd008605740ab89d7250e37ac74b859b017d06068ad91a504e63db20b1c60305be382a072c0211001003e0b180e5001e1ffa0b1c5b50b5e003c2bb8aad01ca026c3c493e302c616d455685af0aee039400781a70135058e22785e910090396072821f001e16bc2bb93e3155a16d40b185d305864c440c088e512ea31fc9d182ed191d060698893e3155a003c0b185d30586039410f85af0aee06840c0819f0f7e1aac9b785de833f314c0cf88490f760cbc196802106162d6a0cfcdcf1efa32ec33f8cb483032084412879b0f7611620b1d31127c6039410f800f0b5e15ac2bb8aad02c6067c0c092af020e25d420f89708303067c20c80e5001e4f8c2da818118a6069e3c487f683032ab49f185af0ad6003c0cf81a708324f5407281d718ea060442e8aad1892238c2da82ed18f250ac63e41d7955a4f8c2d7856b001e067c0d380e503022094235927a834f3284643841f18c5067e2d7856b033e30843908d00833f4f8c072800f0b5e15dc55685b5033e06869bb92ae833f087c2b585770e1a07c40c088252a5225fc6298c7f086a55341978ba90fa21e3c0d081a702d601f418a92610f1228d440286990bd218fc1ed842d08f22d3c0eb82730ee9060610f87bb075a0cba0b1c2c3132633c465784e7020e142441287bb065e0cb4010830b16dd039600785af0ad615dc38693e3155a16d40f880e50586058c4c98c8b161e33c465784e7020e3a24752807d057a2aca0b1c5b5155a4f8c2d7800f01ca51ec161856b0cca058c45789d3160a2bc431a834d05da2c5a0b1c5b5155a4f8c2d78577001e0394161844f0ad61c340f88163044a448a0b1ca35125a291c08384e71d1201f415e82f0826b067c09b40f7830204d2072caad27c652849a894b7001e16bc2b585770e1a16d4072869902c603dc9689459112a0afc23781c704a6274c4a38a73026e01fc2398f1084a7094c51a892d05e2272a129c46f026e08844b1885104d240620e3ca2715e2088455140f78b6a2ab49f185af0e1a15dc2b5800f29424d44a5b80e50d32058c4d985ef169e4b9c3fb8ac102ba0eb48e084b501ee2eaa0b1c1f115de09d450e8c4912e2314c63190d5020e139c5cf816313660e1c63c848d1db1058e4b88c4903e210649688ea5057e2a82072c6650d46) (ReplayFast.packedGroup 6 0x4343fc411ba1b24324866903d21a23e5c1a9826903e9040604b80f1020204562b78b52813b02740f982a8820315bc2638097021603c49f880db0d3e1a8c0828603020215847768730820315bc26384c30096025c08580f127e2036c34f86a3020a180c080818b0c020a0438080e1150a04543878e4309ba3a6c7408d551cca0a8413992aa822b1c2c1d78492821715bc25088cd1dea2a2c331866103020624365859b0ac2022426a4105898e53d49f840f18306556c074c70b0165039e22a8643079a16da070c6d71e9d034e26e87270551025e2b783bf0e021c3ca048bad012e00ec35d83bf02720aecab5808d145503361b989e681671aec92c40a786aa450a04bc56f0aca025c2b78701077e4e142b04097859e2eb49f24093823652b41e282030aee07144eb408380425242039c0c30166031405c8463060901c60be851880cb18fc9ea93510b821af4041872b04e900fe4c2845d12e100f65b5832701e1004e03280970126453c814803f025e029c135827902a2037488f91e920e61ce4522889901ce11a48bb91d523d601cc108840712da00f4009403f812e024c1c2807102a20b444f5803f0406034a01fc065012e40a4038815120e6039c1c2809305a2037408a891f007e3f6c3f1957f1e46076c00b83170bf601ac1a183c3134637a403f89db087a48f201fc91f1122019404b90290126453c192838505023b04560803f078605cc2a68341051a277425f839d22ee041420287330fb901c603280972052024c8a78115064a0e147b380cd006205940368a87216601c4074817701c2465c14e87490e964b243b3810b023e0f0c1a38341046645dc25f84050e65047e9d882010096447c8ea820d04563822070c32502ee07740708209023e0c0498793b11d160d0c00b86cd02922d941ec4177a05242cc07480311fb61f8c173411f853e0f0c1a3930f1fb61f8c41140cd84064c6a032c097022a01940d491de80cb025c049838500ca03344ad81cb03d2052c168811b0222047c45a8b49017e061c16081772a0a12ac93841cb8126025c066812f00ca045408d81f112b60e141ea81cb1e7a0a0c87d930f02ce3edc543819b2139072e1c2834b04ee2c747a383a51e4a2a1c0b340cd812e477c0ab90e9012601940e5811b03de03348ad8fe504d64c3c89441ef822a0e1404b8093029a0b4458e8b4b07ae0e1404b809305a22d2c192839b0fbe1e5438f81f88397024c8ad82712349029e8a78271232d019604b8093070a029c4af815700c9029e08a8097012607bc0ab814d01be010403584690236083c8a790e120e609ac13c81cb223e47a49878a45113245dc7ed91d523d60b2c03980cd014d083e1cc836883df024c8ad82771ed907a686582771e5504be8a782771ecd045604b927881a71c7c4f1409781260e1442783e7075a1cec107809712be13a4069811503de29b208ac28904f244e2069c1e9070a213c1f383ad0e76024c107809712be13a45c381110626168402683bd064e04bc4ab8177030e045410c80d305c2069a10cc6650ce20fe4333412f95fa1dfc0978219071a0e645ba866d16f9086610c871d0722310a10ccb470cda2d0a0f4c097130205065bf838d188d025e04b898114d1025e1d6838507ce2e1c08883130b42213c39d820f009a0ef419387031a0608a40a6868d03d2052c43182e1028213d42ee8219049202fc5318a0d14ba19c404b424985821e7a10cc38507ce0eb41898703064e2e1c0888229029a052c0f488630e76013468183bd0b42050427a85dd0d1a0b841078219049246c210cc38504521a3417083e7075a2e1c0a5821921ea0ff42414219870a0f9c1d683130e060c9c5c38111045205340a581e910c61cec0268d03077a16840a084f50bba1a3417083f9043109263908a0b0cda281a114cde1070a0f9c1d683130b420ef45c38b3d16422c7c088875f109e1cec10787030746024c681822909d2059c3be8a75260a48844b794091422113c8bd91a120f2454c7ee834f03e908a61c283ad07ce0c9c5c3873b009a04444ab83130b4205dc0c3888c84330c2c530420f877a049a097c0d305b23dc2069d15f04e246c204bd1b107fa43d2049c27d070a2b2c1d89279035204bc93e821324924e9400380b705be17cc8cb8f6723d6034c04983c3046655d426c80bf14c600a453486510cea161412491d481270e1413e8acb076249e40d4812f274a465c93e80b122ee3b2c95682a31fb601240498f3f012d04be1c2827d15960ec493c81a9281e52b41ed812f04ce3d9c107876105ae006401180270056086455783c320a638cc938819f1c79083e0199177041e465ca6782290ef1099e1c28acb04fa0ec493c81a9050e533c13392ac850f1d8416b80df0032008c01582ff07862aba13ec38515960ec493c827d274a1d8416b83db0032008c0158283155e0f0c17f80df1ed909f61c28acb076249e4143924907b60a0c13e83ca850f0e1456583b124f20a1c1e5827d078e0f6e5658385223e0f6c1b480ed02ed0f1e1c28acb076249e493e800705be0f1c7b343dba95a447c0c3836887970e1456583b124f23d4c8cb800706d252b4076828d830e05da143c38515960ec493c8287051a46bc8cb8d57078f0da4aba80be87630f9c950873a8717190c24243879e6e3d8a1bec5750aee026a1aac31d15d90d364db8a6313ea))) (q (ReplayFast.packedGroup 6 0x3d40d640718b86107403886450d3634ec2a98f9e80e301c404b8235083a1224a8185c302da1bfc5b584cd0c4e24ec1ab85e9289602a43c48a3f0b6a20cc970857f01660da426881a9137a0f5428f871b1c3a456c5de824d16d102ce1f3823512762c344b9878906b2056c1e980e501062e7c6298abb18c502a637f8071012e170c5b584cd083a0f9c1ab85e9015206a451d850681531bfc3138071012e08d449d85c316d61334a81816d083a0f9c1ab85e924ee1974a2586d301520cec19b81ad095200a40c9850d0166134417840b3852e28ec1ac93b9255e2fac55082e9164502a61f3895f09a228ec05480e517d60e345a840a9a286299c7ac40978b862dac04b94950e1a0f0c2db87690702081c25140978b8617bc36981ad0cf501c637f831301c20ef40388089830a2932038c3bd06264964044864500e21bfc070856b0c4e4b8c29840898dfe170c070856b0cf617aa038c6ff062603842b983bd0b3216b492c89650112498c03884a50e361c9c5f68c0b0a8a5112038c6ff0c4e19142e18b6b099a0c4c1de925900e22f4c34c80e10ad618fc0b685e905320b242b98aed26be025c3908abf1986267c5348c7d083e01fc1748fc2812f2a745a48beb181225a4506841f1021022637f80e10ad6189c2e182990ae617ac931818f1c661a8a02cd3a1192501565448abf079e2a72000c0970ade1c04070800100aa08f412286d328123aec02c856527ca13e42b08b7b075e1b042f48a3d1dfe041202cc56f0e02000404b80e100aa08f4a04805916f617a4351930f098d016602c856f0e02000404b80e100aa08f4a0486d31d764a5403d8499258e206404485e50c7e02a418c8ea10d420272054c3ad017e49244a883a115da17541269142811308f45f1833d16524e4c369900480b3025c00080550e0215bc070823d1d764a5402c8089258e4f92044c09700020154380856f01c208f402c94091d7613e42c98595103202245f19393067a36dc9d340898bd218fc26580491709016691d85e9133501562b7870103060f04059870e8003000475d856f00021c04767935101c2025c02a805927ca041202cd3510abe022202ac56f00021b4c02a80bf15c23b3c9a8870101c213e41d683a115da02a402c80c10d961afc064957d22860c7406785e310ae2872060c05926a202fc57683a1075a2b842f68c1f0bde106421b844b019a0304067914304ca4acc05b8376819f09b40bc40c188320302066c0591aae1a648a18dc7018327a450e892d13a628d442a836c815300049a880550ade02fc38080e109f22bb41d083ad15c202a47088ac903fa051406085ef089622541c383ef06ed030606485e3042e0e1a054c56f0e02038427c800100aa02fc5708ecf26a20eb41d08aed0152030406780010ade1c04070805507420eb45709351019a17b41ef85ee819f3c9c7908f0f033600fa066d3510ade1b4c05f8aed0e021b2c35f80c92afa450c18e85e3099502a602a856f00021c0407083ad074203042648e371ade13d47618ae126a24e4c26585e307be112c054852702cd030600093510ade02fc5768ae11d9e025c1408f21018235bc71784bd0bde215c06483031ec503261f78e068183025c0008ecf05023c9c5709351007e066478b94f527f501562b780011d9e4d4404b8105000203042258ac90ade384402a831900420d2438086d315c24d440708097096612649f292c7097a20649c985e307be1b441bb82e306ce0dd41f1869f228603244a98f5d019a44b484d90c91f4a092c82440cd849e0b4c8e340c180022b242b78e110e0250249a880e116f6132c24c93e5258e53d404ec3e3278d01562b780010e024d44070809700aa00047679351012e02262b7810480ab1b4c85d93e5258e20649e383e101990006380856f01c2042c080849d27ca4b1c40c80e90002015418c93c706e60f8406686d1132a17fc34d405581d24f9440c80552ba61a8c52986090d3501561758a04808f29ac4dd89a3044e2792000c09700021c042b780e101a5000e0678a57156a08845884001800215bc380810b020203849f2849d258e206424c809701e204540238319278e000c0fe93930dde55842d2928b06ca14ba001c0010ade000c04b810b01e2045402381010e0203849f2849d258e4f1c1f084cb09320f8c40c8055166e318407395210b4901562b7870101c2042c04b8101093a4f94963881901d2011c9e383190c921f9c34f89532ac24c6a023c56f0e0203841d683a12225000e000856f0e02042c08080e127ca127496380e9012e03c425e8281008e000c044869f01b6388400b80548113025c078828107de0eec1908055829216443fb847f0ea5011e080856f0e02042c07093e5093a4b1c0748499012e03c408a8319278e0f8ca7a808901b6116c37780550d4617f434f4003812e042c0788281020200042b7870101c24f9400180db27de106c0b08281093a4b1c104858b074205a2001c097021603c41408101097a00042b7870101c24f9424e92c71032045434f83ef06ee02240238dbd02c208242c5847f08de121c09a85411d5d00062b7810b02021c0407093e5093a4b1c0748819012e03c408a83a3018216540f681eb03c238cc9e383bb017e1b0c366831f00060eb41d084dd00020a043fc4001a286046c04e891b2136443487e910700023e9204ec621013a) (q (ReplayFast.packedGroup 6 0x30457640b38cca257402b8097013a1a6c31f8aed075a02cc060c5f9228502ce31f803d028a0b5cadf8062813b19944ae80570d3618fc3478035013a0c0c02e863315da1174181405d8d361a3c00785b70e1a017406f84e902b6242c18d405d8b320e7c6e4800f0b6e1c34059814f00ba09541a240b3801e16dc386839f02c20ccc0c28238813b199434d800f0742365c04b947700e1025e332895d00ae1a6c31f8aed0d1e00d4060830281130b5c0314071801e11240a182850e9e0c6c0b0405d8e72261a02dc03d006a50dc381800903da22c202bc68f007a032c34d85e9007a032c39c8b6080ab00d405f803d0196003ca3b85a7289640440a18160808713342d3403d801e558201bc70d07660edc19095ba801f00dc00785e90c8a1e243fb836128f500de00786d3002e16b40fe86a300f654cc38782af2a15005e07b869a802727845e8400f801e03b400b8021070a1cec1b4801307ce080c04181ff26a200dc2d78043007a07f430b864500aa1ff42c883e5071a547a02acaed006a01341ec8362809b0f940108141071a093461f87d70e4500de00780ed002e00841c2873b06d2004c1f38083006a4d4438685750ad615cc2d6833f1e02530c1a389ed29fa03dc36786c3112a19140a5819500b614b41f2828304d632b44a64017801e07fc01b80550e1a16b407b80170d36191407688b1009901560078039006e03b40ff85af1162010c01e81fd0c8a0136a3d8b0d112a075a021c03514ea142c5668b76806f003c076803700720da41cf8cc509e604c40ab8aab13fe111201cc70301c100de38684f306d2005e1898088801f07fc1019351006a005c007869f0b5e4f8c55687050e1a15ac1be94fd15da00dc0e084e108cd00de98894fd075a1a6c322869f26a23a2c93882d7006e0f7c0ae9143096a071c0bc4037a4e20b5c4a98e8b29fa4d44369803702a605641d0930321524f2c9b083e5072e2eac064810708de409c1108054806f0eb401b92e3076e01141f24037875a11dc014c4b526bd003e007801783fe081c101935103e200d42d68039117a137c17181fd09ae031c30b864505be013401b80171d16541c2c194090792010c2c88097262200a40c78e070bde03243a7889504a5010e1e4893300ae05ac54283af282201c4021872128fa547c7df4017a6a222f426b86d305722edc15b92d1012a02f42f7801712660634ac64037a6a2080c0ff85ad0072081c01a88bd09ae07f430b864509be031c16f804d1eaa00dc15c82b71d8202f41f2953b026d00de01a86d3006d01369a8803505c61b4c065871b1eaa013401bc3d9006e24ca026c3ad0da60ae45db82b71d8202f40fb91df026e0d6c4ea81bb125d00e634f869b0c8a0174065804d0cfa136c01c404d806a080c0ff809d0b5a1b4c2d3804d006f00dc48b409d8b2e02ca02ec69f03fe080c01a805d0b2e0274059ce5f08ce0f6204ec69f03fe081c02e85970b2216b41018035286e54cca0480bd01ea254ca858097013a063c014d3c50051027634f876d2a160eb434d86450776027436683a1063627fc064409781fe10a4226843906ed01769a88aed0d36191434f85ad03fe080c01a86d30096245c2c9804d24e2254ca8583c905ae0004a83805702d62a141d7805d282201c66b084390ec901760f880430c6611745754057a6523332026c1ff040e0bec233805d002a009472f87e908a24f32025c0490afe00d436985a70cfa136c5db80391bfe16fc319804b192634045ec84eb0c39012e2df8671264602849af40498dc21b9c675404593fe11141d440439636311c649899f18fa1444661878d020e107c3e6881f257e06440108b7e806b2dac021850d006a010c2e1949524e100d601a85c312621a6432f4043aac200d201bc001079100d62e18b6b00e2197401b80350092010c02280b3292a527c58540458b8600dc038801b0cba2dac2548bd305da170c01b803500a2006c038865d09522f4c0228043009a012487c85b501c651dc5b5831508ca1c6c3ff84791672102451d83f712d5011601b803500a201c402190f9065100fe2b987f7019100d60388b6b0d3e0bb401a807121f2394c2e18037019600644e48aed0bde0114a3b803f089a012c02780970036005c5b580e300ae0c542d9856b0326374406080c880af015c43c409780e200dc11b85c30bde012c15c403780e243e404b806b01ba00d41b58097006e170c07b831a81933124550897100fe314c01482f715dd025e03890f9012e200a060c45d0c65025e04b80b380e22dac28640978b6e01c434f85730ad601c487c87f71f3e2bec2284071a4ee00de1ab841c806b10742e180352a0a00dc2b5858b151a0dc201bc0350b861d04254927725e100d636980372a2601c42e1865d083a00d404b84a9003642ec97880950859025e2e18b6b0b1606245b240358166394c20e809700e21a8c0a280c1109e00d2060c56b0b2216ca059c41d0b861974ae08037040e170c32e8b6b0d3e1a0c2b8805d0c5219bc80583ba8053005c014824526e102a649f894f133e251c496871911024eea04bc6d3006e170c37f8319286a3a842ec40379d2a170c04b86830d02540c054883b0de217bc0b6807116d61bfc369841d2b82051c36880c7253600da054c5c3012e17bca81816d28ee01c436980f507ce06b401a8662812f19eca3b80710da6) (ReplayFast.packedGroup 6 0xd627680132b22358469b914d250221acadf80bd009a378401a813905161a9c035806d08ce0eb41d0824104be026c5c5848e80db004c43580bd25020aec059893c809b00ac053401389da4534940886b2b7e10c4009804d0ada029c03685312b163e64331406d827a4b8c01684cf046201b2053c5d10bb10136060801389da4a044358013229a02f45674013814e10c4276914d017a13ec02688a7086213b48a686d50026492c57f802c80274a04009813d02265504541853080271bb44359281081a4ff4adf80a7114e10c4220841909da4534016822d017e2bb41b483ad07424c448db883911c21f5c0848012814f029c12f928110d656fc4278dc90b1d029e12f8431088213b48a69281009a56fc36a80a70dda38fc893924b027a20b4016924d00da168c05c8e2c814f097cadf80a7015638b46a480c281571104276914d250256fc05583e70173048c4a182408157143c94086d5176e1032053c0a708621104adf84ed0a6214a436180ab02460f9c1a881ab0c8d02ae09e843109da453494095bf017a35241f38dcd015600b2053c25f088213b48a6928110d656fc05e80c9014e352405c853125c606dc9518d9b127902e66a48e2d04be13b48a692812b7e02f42d180b90f5e1454120925b0155029e06495bf02464a74242814d0a620b8c1d680bf014d03269fc825f2b7e38b46a480c3072614c2061cafd0b45013643595bf017a13b437f86bd0d8a1b2438087050c1a50049fe8009254a4a040268dfb0579013637f870127fa0024381804d04be366a060c0bd0daa4b6a05bc5c5287102ce06b847e815708543f2926081531094a2387be814b1934324867f13f502663908c12812f025c04c409d840e365a04cc7271465025e05f8639263a14fc04b87fd02463a641cf879124564d245c3821f09c6106438d87ff02662dc4393875526464dd44948bfb172a05c497a40978a7e02fc0108639263a002c38d87ff08761c9c3aa8de1262207445fd80050ee24f8c20c8929013615fc442821f107e4f3c9398103118e3524991408b89420b6c5e44089844a555a040c129155d00de01b894080e30084146406b89e2105a032c5750935018e2e0821a80bb00840de405b81e60872024c6db0091015e010898080ab0084a0740518d9e44d2026c701143d012e17094a8808b15ac27f40418a260f62006c62b001900fe01f8683295100fe1df8b20807b0c341138d510f9e1f243d187e111961c4ca44403780022a4201ac5c32ae5003e2ba8bb6800b00142b5800f0b6d005601180151d2e08ea012c75526be12349914005800a003c2da4005807e00dc01a863f0fde1a7c01f80370c7e00d43f780250c8a001401e857f00ae2bb43b480410c6500de012803f0c7e1914002857f007a00d4499804300ae2bb43198037008315cc9e0845d008100de0128933006e169c062803f0c7e010c02b8aed007a00d4a1b86d3176e012c1f5800916ed01065768c79189224ac631403f804a229c01f8037007a00d4a1b800f0da602bc06181e703da07ac00492130d464e4c9a893d52b8649ac15883b7008a35dc37780410e560e2a022c3ad017e0e841b483d326c10106274945902c100de01a80250756010431f8036808724cc34f4041804a0eac351403fa8de118a01bc69f0fde24ca012c03d006a50dc453802500a2165c00793930c2e0154055805715da01342db870d007e001401a803d286e229c012805100aa02ac2bf85990b2e4e4ca3b809900ae2bb40208735008600dc2f78f010d9a3e640a78344806f015401a88a7004a003c6cb803d000a16642cb943700a24e4ca3b80990156015c576857f00821cd401f870d00861914931803705b2220c4584037806a003c6cb803d0156165c9c980890c8a166401b83e507ba0114a63805d15d5010ea1b85e90bca010c6e4812706d24d7c12d91d8807f15fc00285990b2e229c0128035007a50dc028939328ee026402a80ab00ae2bb4020800f1b2e19141d693110b6e016c2f485e5007d016e3868035007a2bb4055808900b600dc16c8dc90892220a02dc3e507ba531c3aa872128fa16fc2458b92808351dc322800f01be13a418d806b11820a149e286cd1f32010402d4055807a00d4a1b88a7004a01442cb939328ee02643228599000a15fc007869f297e53ac02a84e911d201ac06585ef050a4f140208aed0d9a3e6402dc5b70342063c982815506d20d0c1ac80a880ab1a7c01e8035286e229c01280510b2e1a4c16f93930c8a015406583e5077204dc237896308e63dda02ac597007a00d4a1b88a7004a014434f94eb272651dc04c86450b32003c2f4944b00b6091484b8323031e2ce40458a3b08f201541fb896880b717942f49437251e53ac0219279017e0da451d947a80a31bb49ea85c126a218fc2cc803d08c61a8c06d80df00ca12140288e2d2a7a0292028c0510b821b4c2288cf328424a5495d84ae804b165c2cc803508ce0094a5f863f0d4500962cb859908ce02f4a3b803d1279001602d80b50172169c02d86650d3e199464486650d1e51dc056801500d602dc01280230afe00d4130800500c602fca8580bd0d3639e46bb807080c7244448c86711225016e332803d006a257402b805b0d36185c31f8aed013a025c059806301820136026808280c718fc0a282d70102018a060c95d0cca015c04e869b0c7e)))) (q (q (ReplayFast.packedGroup 6 0x359c1508d6c80e31c2c35d8dcd0006241438486b92a92397c484809b111101ae421899880771c6c02b400380061c242db87290dae1b4c01d823d01a6390a001c06300e20b6416b86bb0e161b5c0428003074200ec754922d076601ac1b440858d661aec3e340818da61b5436b826f02322634112884319b501c6938803b245901be35d870b1d523adc8818047a63a0da2001c06f0dae0e841d686d3047a38ec15480471b92000c1e88ea880df095c0d8406b8d6e1acc35d82d92a0a0dec05f40638dae0eb202ec419074d014e2a28c2880a329a41118d22809f0264670402d800a3772015c71b0e4e1c946168ddd0146008401580050e4e1c6c45b8c19101e1bf404b80f90a7e1dc437f86d50ae61ffc38785b70c5e10ec176844301361a7c1578bc48057377400287270e3630d401595bf181615140a187ff28ea00b461d85bb009e54543ed402bab7e1c9c05180210e361bf436d8c3b1bba001461a802b0de2001436b80190622190ca4285cd1df64cfc51c404fa6363784a3a8727000a30d4988860b12b2283a016c0051c7e1734a42840f096e026a015d31126da01aa013c4df1651006600c947b0ffe00661cf80210032215c013801906220324003802b005a05349b284710c920014325402d8622156c1a0402b8166009c0038d7d0d423a6418880c90e723b0400c802100562e1c1a0929b0e1a0de48038517150e14ec029402b829a048ca7291c0804f00641888021134a331419f873b0e1a014476080b30192053426580af25361e4408885b701360ad40cf8d390a762a3c06a401986221b5c010839f005a00646da84f30f221c1c42d86ef0c92009a00cc019005a013c0154051804227fa027c13f073e02cc0a680070162558c5c383eb1292401c5ac402d803204ec09f81431d320e7c188802100563b0405988f902a2053405680b111a62e1c1a083eb0bd22a1c386805314ca18842db8388805700841cf89fe804f313c07e91c480330c44010839f004e1bbc00c802b253602cc016833f142611d2016c01900564a6c0598021073e009c37786f11d320f0c96b916b08ea0e7c01086490c96284c07680050f222ac429d943e8057009c37786f11d320e7c010802d078600ac324864b142603b400288d30f222ac429d911522e2532415293ef1fa100ae1cf8379004e1bbc35f8021005623e48e280070d46388a016c39f06f2009c377831100420cfc509800708e9006601386ef073e0c441de8019005a0e541bc402d804e1bbc1cf873b142602ac0108373066a00ac05988f90d4620d2015c39f004211d200cc02b0031009e1cf83110dae074c1bf8327004e1c0c1de873b0822084c358402783a60e7c188837f05ba0c9c36b802125364b74059815f0cd6048c0278ead02221044228806308be00b424a86d100a2020c3254019804e006463383bd073e3a643af8b870102115201fc8d507c9007e6f083ad0dae020c0388391071a00841c288d9263600fc604801f0e060ef41898b870e7629fc0c292db0b5e16dc5bb9259187e055c59088db258e49e409382e100dd00fe0108385024606bc1958480803f01c41c68391075a4c6c01f801f012601745c9830f00420da41f3947512d2311c37280831866139455d93230ad629d42db8a9d03e2088c04285cd10ca35fc576408580e20e441c68c33153a088c02e84e50a0225a4010838517f225bc2128ea500fe3e9c0818fd511b637a40428168812715fc9a582f2803f01c41c8803f263651d41c68b93075a00841b483e712d2311c1c283070aa628fc604932325c205c455d857f003e1c4485a403f875a00fc091931b00420e14260403f810601c41c8838d18662fac31a83ad0dae3024066803f00ba547c27280930e024c540d69221187e396c5fc409380ba020c0388391071a30cc211863526460bcc89e845d0f32206c5768c3f24e62c9c244894a807f0eb4041807107220e346198beb1812033421186350dae00841c28093263629d499184e7019e0c4c5c3803f0206513c61f40cf9812139c6198beb0846311c37283e706d22e4c1878b3b187e1bfc910844f019702948eb4093875a020c0388391071a30cc5f58c09019a2a74a35883f108e1f843c7931b00e20e341c88a9d075a311c0418385012625a40658b9306262e1c096810317f2496403f81a48197032c03840cd8c6a01c41c8838d188e0f141e183bd12d22a745c9822328d61d8c41f8c1726361f84065c9ad02d605c42c593228107001498d40718106032c0388021000a27c2038c08304f601c2065c0830732008454b805681931e240ab83428187030c15282a71ce5030e71a82a31c71030642989d2817310946a69422816f516c7c840b389d21242055caed0e4e249c57640a78d9613bc27885d880d7028c01086fd0d521a947254035817a4a04a258e2d211e00d45e7843900d6044c5b5822f159d01ae2b98035017a56fc5e7944b0a564ff40369408806b512c05e85730daa00d42958aad25b62884035406d8e06194a01ac0350026045c28793d7263601aeadf8656806b38b498d40298fa60ada009c86b017a13b49408013280234dc6b09591006a01ac0148e97014e1a9c1b780d100da4b7a053c0bd016e0e3c15f806d81661e0a014c4ed229a21ac9408ad5002634dc6b0803500d65644adf847f02b602fc1d6802880d750dc23f814d0a61) (q (ReplayFast.packedGroup 6 0x21c405184cb0832022446a4001a626024c1af800108c2397c467400186be028c01588711082024c98983c309e6087c56280011a5a00ccab18103078613cc116839f1d3200ec188802b10e2207404f932300224c3c351864329e2025c93d9382802300cc04f9323085e558c081839f007600ac438881d247a13142099521012e167493d91c31932160489d400181264c4c1af80010f3a127c2304001a62600cc6ee809306be0004415801100462272008c42f08c100069898033085e10fc04983c30dfe3774030803b06be02b404580010ade12845458e1900221e9c03440ad91921182045c35f083200ac438881d264644f49898033012600ec1e186ff00c230a2034c56f0dfe155c08795a317922a040458a87250a1afc06280690705024e13d80ad0b92024c98940ad8126061c01588710f96210405180210bb61ab412e409988320742049c187005621c442080a301261c9c38d8a9f18822cbc50740938066061c015887110821c9c6ee8dbb0e3615a2033c39f00323074049832700cd024e1cf8d7d2a2a227460e873b04b24b72048c8f1128d023620f8802810b15dc02140818a6e200a03dc4a10cc101e6007931a80e3089c197406f9466305a019c0190065000e00193628053000c014406b80060b0a034c00313cd018e001891680c3000c910405780064b6a029c0030e1d013e00181b8808f000c99740458006544a021c003176d00ee21d931a80671c6c01980831ba900ce3938929030e00cca88803b100624a49578545008618c41af83f11485010e36c86df169500ce40189290c624c8c01992af0a8a0b543d688770e36015c5a586df0df900ce494931d0ee2061a018c0831bc100be20c84210c5e200a013c66511e900562118802801f000c007400b8c2e212a003c003077a1c0c00289170c4e1dba001c0151dce002c01380030e121b4c35b86b30d7200bc0ae815b0d3e16dc06186470a5e185404080070525005601386d702aa02c2005cee7005e009c0aa80150d721acc296815d0e1216c400589231462334a00ac027005e1c2c00a86d30dae08f40ad80030576055406b8f9302ba001c35986bb08ca0e0c02240158016000c369870b0dae005472382b709b9005600a89af0a36040c01780270e12240c04081550525005601780150066009a00ac02f004e1c2435986b902aa056c6ca89030a5e0202005c02f004e057401884df00061adc38586d7001601ec00a80b50cc601c2005c0310086040c0058045005621c43e5802f004e01a40aa83850e36137c36a86b30d761c2c36b84650706001c16f80c72206079c849809b0c16558402380ad14a252ba023c0031d923a7c1fb8e26808b009c01781550dae493a005c6d31006011438d8637001618c4312867f1a4101160218803008a009c00186d31d3e3be43248ec1137e17cc3018d811c8e094473440458a7e26ba021c02f004e055401780451b621b5438486b30d721c6c2db852f0cf100ce0ad8db0806300bc02280330062010c0238ee70daa140c6144047808a1b5401386b30d7236c40aa852d0a69010e36a8ee7124630a402180ad1b5101160ad802680871b546148539004e000c35986b908f61a8c2948cd0806700c440186d500a63b9a018c7090b6100be0318eb0804f3784001869f009e00bc0f682e107da1ae4a908026805f00bc01380c90d761b5c82883ad016500be6f0806b0d7600bc38583b5004e000c36986d50dae1ae401889070d3e11fc44d8033047a0e3c25b8eef011a166ca908a948067032404c86bb005e1c2c1da8027019241440d44031804e032435d90510d7600bc38583b5008d009e01887090d72009c0278de100061a7c26f85b705b500c638486b9005e009c2b3804f1bc2000c34f84df02e9009e03d8de100061a7c0278031004e57542324031805e3784001869f00d6032401884890cca1a8c30b86d30e161b5c35c80430066568c23f841910520aec7778099010a26c46ae89b48087013c6f08003019215fc35986bb0dae111c0f583ad07060e840374033abaa013c01885951bc2000c34f806b00f600bc35c859b008a11fa018c04f1bc2000c34f84df0e1216740ba85b6805f00bc0188829019d00c6018804f005e157c0f38de10006010a018c04f005e157c26d80791bc21adc35986b90a5e55e43e08205292a2d12017cd55019e1c2c6f0806b0d6e1acc06480fb009e198c06682e303ce000c04882b7005e024c71c402f809e079c38586bb076600bc03080d0805f00c401780331ace3b1c6ca4061858a000c38582b7019202640358de1142a05ac23486950da61b5c03087510e7a0be41d6872706990346064809900d611a46f086951cba39441638e3100660a8417a40918e161aec1d980030e121b4c36a86d70d720e3c11e925b1dde12dc04884d3039d033e23f806a819b3784001869e816b1c2435a807900f602d40b740c99bc2000c38586a30d3e058c15b80931c85030e00186a31bc102ce1d08ea880d73b9c40184731aa9013e77386b30d7202cc095852d0daa1c242d78de100061a8c29d8119003e190c36b826f0da601ac30b847f0a42106402789af0b76368a059cdd71dd602cc6d6851d135d02ce36b814f01630eb475840ad8a7226ba04cc099015a34f41398e30815b09fc0ea40998006351c71c826d1ca9024e36986d701a5021600180c31ae2) (ReplayFast.packedGroup 6 0x1d546e788470f4a011499180410166009400792af289600d47168d970186055c9c4846f26ea2e5c121400f8066004c6e788470b7a4a643d6883f24e64c6c4a59529001e15fc0ce8d78808300343aa8045264600cc0098dcf107e49cc98d80090ba615d42d795610c5a15fc02a92af129612244cd8b1509ee5484020806d017a018202ac0350ed638b2022c55326350036019931b0aa60032019d31b0012200c20c84231699003600692af263600242e98033014a070a019d31b0ae6512c00485d307fe2bec229400da646004c98d8009100600349888033020e4dd402a804500ba21243dd8d5100c7497404d405da89a013e41580aa80674dbca9480178bbe20943569380801b140498d80090ba6006401f800d105602ac32495d30386113c8aa824d0131004e98d80091006174c10f80130dfe378402580c3017a00d400180610162113c0f280172622006400680ad07ce032a009c21f0096030c0099311002f089401f4013a63602f40319323006a4abc27380091006108c3aa803f0c6a513c081826300c202cc01282bd00fa4492004d31b1bc200cc2e985532646004c02792af09ce0024059805d015620ac321847d0eaa005c99f84570b7a15fc0e48d9080bb378402792af0066154c9918013001202cc212803f00ba007c30f81b510921ea4048857f01ee16d434f82e5051e0934033809991e622fa048c03f084a06d441f92730c3e139c3a385510eaa1bfc3139375033a12ea004c5752ac221942e68aad025a1da4055857f1162362c41f927312961224263800901b2189c3fd93f080bb4abc273809110ca173455680ab0afe362c41f884724e61eb44a5805d2a51024695780b3017e02a46dd861f0155013e18380139bc2154c99180332622031c069804f0026512c04c80c3083202ac10588490f760cbc1968c690d5e1c84048404fa55e139c02740d390ca17340558d8b075a4e6a063c1031c5a4abc08380c1a8ea4dd204cce2d1b2e13b437688a0812316ec105883f10924e7c3dd817f117d01cea3a80a6809f4abc059842526de02fc2ef8dbb0b7602aa019cde10066030c025c223007d00ce98d85532646012c01988470f5a20fc10f80bd0026070495784e7007e0894988804f0c8602ac2dd809101121b8439f8309068a040c5929529016610642ba805700e5024698d821f017a07040278643015600fc1129311003e154c9918013255e139c01988490f7a211c3d6883f0f0a1c84048869f0cca173c3ed806a812302f40e082e501222ab42da80b303e21efc2018103149a0d1c1cf80ac812316642cb8466809f005c351859905fa118a025d31b0c2e174c02540338ba6378401986172636012e00b85990b2e2454061822300a21c8401640339bc200cc04c8f8b110a00aa019d2af1bc2174c019804b01563e2c20c931b0aa64c8c05984e7133648f42ba9561091201f40f880730dfe015c02780bd26ea034c06180070f5601441118721126901ce556899b0aea558440c847f02a214bc02080bd0c35012e4158755110a1064a4240339f1229bc015c0ab005320ac3aa400f89ce2e72000d31b0002003c02283bf0086012c0028063056e00a459e930524b6558c0d34029877e1c0c36786c3062600a2007c001001e1dea000c00103da37aa000c2fd077e018c022804b00560fb46a280c700660efc0319323008a003c0028ae50e0635dc06d807300024c42039c61700e616d2015c1df0122372406a83bf00564c6c0228063262200ce1df93352ac500ae0ef809105f60354979931b064a0efc002800f008601140318d7715ca16b499180170c2e036c000c75501ae00041128033005603043a240db877e018c022800f000a4eac92d81e481af1d549ba92af278602ca048d31b012203560ef88b08123010c2d680f70d3d0006000809080a30004028402580020092060c001018103460008338819f00040bd40cd8002547a064c00110e90316000829a81870004a3e40bf800206fa05ac0010c6502ce000935e80eb000403a40b180022b1a056c00106d1029e00081fa81470004a34409f8002246204dc0011725025e0008bf881270004534408b80022a72044c001188d01ee0008bd880ef000468a406b80022dfa034c00116350136000896880670004513402d80022832015c0011469008e2779322804315d402b40118dfe018472f85751632558455687690b36019c03d817480034c6c01689290126000401080228003000400880330d9613c427785d9009a028c015887110820004034809b043e20da034c09300661b1c4d58010809b00440198001014e02fa019c0930046013400880a3005621c4420803300d2000404d821f0bc210646b9931c80d315ec09287732b1d01360088001009a026c08e806b00d20044000804d013600ac4388841014652ac20c8885162e08943938a0880d70044000804d013615ec0358092809b00ac43888410146004400085d3043e0e3c7c985e1083201a402681d880d3028c01588711082178420c80111ae62b14613404d9ac20132008c0930022008e05f931d0006061a008d2af014600ac43888410022087c2d587270002290a008c00104f6026a000cddd0002024c008807700d2008c98e40698dfe0acc030931c804715d428685b6800300041af802b10e2210405188368003000411288d480234cdc000835f0056))) (q (ReplayFast.packedGroup 6 0x3600293a9252e016403f800301122b9498d804b0ae600bc0048023001a1d542de8dcf2532292c423848908021e3c31e806c801b2b94001931b005e012c03f8089105602ac2dd8a4b05d200fa004cae500064c6c017804b00fe02f43aa804f15ca000c06585bb1496365c9f182e503c208fc048400780fe000c98d802f27124a6440a85bb0b7a1fb405587550bc236ec06440059bc200140618005000e002401f931b15ca012c3aa8003007602a456288490f7a003404482e92b56100a006c75515ca012c001803b01522b1441f87e10faa4c6c390800d003204b401988be801b1c8498d8755000615e45729311001e00f4081809b12f200dc0064009800600ec065931b016a0fd400d4007800e0014001803b0af2032c6f0931b018602d404c80ab07ea0024006c09d27e10026572804b0eaa2b1441f8797000615e424489210f0e1c4c03d8039052200da003c005000600ec0528de1000600ec07e861715ca4c6c34d923b0c1e19942448755291616f442c80c30fda012c2ef4005800a2b94001803b0152024c001803b01922b92002c0051bc20034003801100261c840044013800600ec06580ee80230004001803b0af200641f38b7700321b241fd8a790961001e0008003007615e40658089019e4ea40039311263600445bb40079bc22b940038092801b0004001803b15ca032c05680192622001400680cf1bc2001c068400d800a000c01d8001015a006406583cf00de02640558de100134c44572802d000f00d401440058002018a001cde10012001c001931126364abc3908013000a31a44128ae50f76003492e800128ee030c0348070801b4c6c0028ae51e0e00fa004c00700064abc0448ed1001a026c00480b526361394371800515ca004c40d95710b7616f40154013a636002405a8025018100369578001019601bc272808b00063b44003931b000a2b94a3b8227014e4dbc00b8508800f000c00692af263601cc0038ed0801b51dc95780032622011c003d31b000a2b9400a842515ca00fc05980b101a5000e0038001003e4c6c957801301660034390925d00061d5400e8041008a2dda00ed31b002602cc1e1801d16ee51d498d9375017605c421589031bed0076246931b000a2b942128009016a13942bb937502e24bd49d980b880074c6c0028ae500120f0c00080570062000c02493751b762c9c0b880750661003600f8007255e004c059931b000a2b9400480b507860004044809b001a1d5402b8031000601249ba8dbb164e05c40668330801b1b8c0028ae50b7a00345bb804100be028404086650ce24a9c055400d808a161c0064013a63600145728009016a13941e180010ff600841f4804101761d549ba85bd0022022404d86e30b0e05c47538df7073e22fa008c0bb008249740b895b11bee0574ab04007800e004c061803f0e424c6c95782e90aea00140968ae500a2497400e875507e6004200ec01d004e091a008d3a9000a0144572806500aa02ac075801100d5004e05f802d0116001c1118043013601343aa805300fa4c6c91e923f083212240098dce809b010c95780070dfe0134313931a809b026c045802d044602240268055015601241ae849b263620fc3ea87e10066004445f4055964e12240338171172220c46dd87ed002a02a42f04053811600b411192af0086026c14a82ab0f721edc3f6879706ba373c46580ab0dd60052021c121000f00fca3b808315ca4abc02180970116013400480b52636001c272822300fe1094455809b00aa1d5402980ab009206d442487b50ce6035202ac295016d014e5938dbb091228b404640438e4251dc01f92972752016403f931f01120ba43968077000a2b9402880c50f42292c3dc86ab0b7616f400480b5103e141405587551b760202019c34928aa026c0458033165a00aa00fc01f007d00c60228056804b041c063401b813202aa000c0012636011402140019bc2000493c802502d600c4572801b0eaa3784042805500a601e400480a3255e02cc3df9275243901561df8703167d014e05380478e42035a012cde10002325a00dcde1000232ac0188085077e1c0c0128427059a202cab583b70d021b3c361832100b6006c02981db03c6018402a849f008e502a02ac38f032d014e40586811956166c233805d0af9006e34083bf0e060adc0478ddf05fa014c00d805480b7378400084272ad602141df870300b6023c5c5405b967e016a00dc0950036065a02ed56b06420efc1db82cd015e021cad9805d0959035e034931e8013002405fc0bf263503569c381cc819700c40048ae4811b4abc066808d0a090126a5880ab00c6032c06b80d5007e109427385bb0e1a187c0da8b25107e4dd400480b5020649cc0b880490aa225f42c38309061e0d041cf806a81af4c6c2ba80b281ab4c6c2b992ae8197011498d4085810a4c6a063c4e50a1102fe0028ae480d301a408393a8817b16f4061804b01661e4c9ba40b195ca089498840a98c6a200a052c46d1005026622e88028123152c2d3406d8ace4c8a033c4a1264501860c4932280bb129c99140558ab24c8a022c56b264501063809322806b007c6ba4033803e30da012c00124f1004e6ad8786801f089c9e7807108321f3c91e879b05de01f456282ad0c2e06ca006c4e70b7a1d1c0138f4080133784009931b0012200c2e98033001a) (q (ReplayFast.packedGroup 2 0x269888de1000a2b940018009263602cc390802f013e002e98d8ae5000600fc058800b1d790026003800124b9001e6f080c326ea00140598ae50006001c017931a800f001c0f880031b2e4c6a003c07f001a001457280032636012c00485730046001c244806d02d6068c3c687ed0bbe373c2dc86630ea9) (ReplayFast.packedGroup 1 0x6f0808328ee007c00080070786000c98d8d770d8e554a000c0071bc200040028ae500064c4400488ab012e026c98d802f0015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39870 : (runProg 6 (evenMask 217) (s39870,get4 s39870 0) p39870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h35 h40 h64 h76 h84 h85 h96 h99 h104 h108 h118 h124 h127
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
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
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s39870 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R (R Z7063 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u76 Z795 76),(R (R Z5119 u84 84) u96 96),(R Z7838 u108 108),(R u76 Z795 76)⟩,⟨(R u64 Z1626 64),(R Z5610 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2644,(R (R Z6274 u40 40) u104 104),Z2644,Z2644⟩⟩,⟨⟨Z268,Z3880,(R (R Z7285 u40 40) u104 104),Z268⟩,⟨Z983,(R Z5222 u96 96),Z983,Z983⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z5716 u127 127),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2854,(R (R (R Z6474 u40 40) u85 85) u104 104),Z2854,Z2854⟩⟩,⟨⟨Z436,(R Z4616 u124 124),(R Z7504 u85 85),Z436⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5388 u124 124),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2136,(R (R Z5837 u124 124) u127 127),Z2136,Z2136⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6708,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z632,(R Z5020 u127 127),(R (R (R Z7680 u40 40) u85 85) u104 104),Z632⟩,⟨Z1392,(R Z5509 u96 96),Z1392,Z1392⟩,⟨Z2402,(R Z6086 u108 108),Z2402,Z2402⟩,⟨Z3443,(R (R Z6912 u40 40) u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3712,(R (R Z7132 u40 40) u104 104),(R u65 Z28 65)⟩,⟨Z875,(R Z5138 u84 84),Z875,Z875⟩,⟨Z1724,(R (R Z5630 u96 96) u124 124),Z1724,Z1724⟩,⟨Z2671,Z6328,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4182 u84 84) u124 124),(R (R (R Z7338 u40 40) u85 85) u104 104),(R u7 Z306 7)⟩,⟨Z1077,(R Z5256 u124 124),Z1077,Z1077⟩,⟨Z1905,(R Z5766 u124 124),Z1905,Z1905⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z6520 u108 108),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4908 u84 84) u96 96),Z7540,(R u76 Z481 76)⟩,⟨(R u121 Z1280 121),Z5420,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u35 Z2198 35),(R Z5861 u127 127),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6769,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5057 u84 84),(R Z7708 u108 108),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R Z5531 u127 127),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R Z2450 u127 127),Z6128,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3501,Z6946,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,(R (R Z7197 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R Z914 u84 84),(R (R Z5163 u84 84) u124 124),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1752,(R (R Z5649 u96 96) u127 127),Z1752,Z1752⟩,⟨Z2695,Z6380,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z330 71),Z4392,(R (R Z7390 u40 40) u104 104),(R u71 Z330 71)⟩,⟨Z1129,Z5313,Z1129,Z1129⟩,⟨Z1968,(R Z5787 u127 127),Z1968,Z1968⟩,⟨(R u121 Z2956 121),Z6572,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4936 u127 127),Z7591,(R u76 Z526 76)⟩,⟨Z1337,(R Z5437 u96 96),Z1337,Z1337⟩,⟨Z2253,Z5978,Z2253,Z2253⟩,⟨Z3328,Z6817,Z3328,Z3328⟩⟩,⟨⟨Z702,(R Z5077 u84 84),(R (R (R Z7759 u40 40) u104 104) u108 108),Z702⟩,⟨(R u126 Z1536 126),(R Z5565 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2535 121),Z6180,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3546,Z6983,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3824,Z7245,(R Z164 u3 3)⟩,⟨(R Z966 u84 84),(R Z5187 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u35 (R Z1788 u3 3) 35),Z5680,(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨(R (R Z2769 u85 85) u118 118),Z6420,(R (R Z2769 u85 85) u118 118),(R (R Z2769 u85 85) u118 118)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4506 u124 124),(R Z7457 u108 108),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),(R Z5348 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5810 u127 127),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u57 Z3029 57),Z6664,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z4983 u96 96),(R Z7633 u85 85),(R (R u76 Z594 76) u108 108)⟩,⟨Z1370,Z5478,Z1370,Z1370⟩,⟨Z2342,Z6036,Z2342,Z2342⟩,⟨Z3385,Z6846,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z740 71),(R Z5094 u84 84),(R (R Z7788 u40 40) u104 104),(R u71 Z740 71)⟩,⟨Z1590,(R Z5590 u96 96),Z1590,Z1590⟩,⟨(R (R Z2586 u54 54) u58 58),Z6224,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3589,(R (R Z7022 u40 40) u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,Z7072,(R u1 Z13 1)⟩,⟨(R Z808 u96 96),(R (R Z5123 u84 84) u96 96),(R (R Z7847 u40 40) u104 104),(R Z808 u96 96)⟩,⟨(R u1 Z1666 1),(R (R Z5615 u96 96) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2657,Z6288,Z2657,Z2657⟩⟩,⟨⟨Z286,(R Z4116 u124 124),Z7291,Z286⟩,⟨Z988,(R Z5233 u124 124),Z988,Z988⟩,⟨Z1871,(R Z5736 u124 124),Z1871,Z1871⟩,⟨Z2863,(R Z6484 u85 85),Z2863,Z2863⟩⟩,⟨⟨(R Z461 u12 12),(R Z4668 u124 124),Z7513,(R Z461 u12 12)⟩,⟨Z1235,(R Z5401 u124 124),Z1235,Z1235⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5842 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6716,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z641,Z5029,Z7691,Z641⟩,⟨Z1396,(R Z5514 u96 96),Z1396,Z1396⟩,⟨Z2417,Z6102,Z2417,Z2417⟩,⟨Z3451,Z6922,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,(R Z7141 u108 108),(R u65 Z32 65)⟩,⟨Z885,(R (R Z5147 u84 84) u127 127),Z885,Z885⟩,⟨Z1734,(R Z5635 u96 96),Z1734,Z1734⟩,⟨Z2676,(R Z6336 u108 108),Z2676,Z2676⟩⟩,⟨⟨(R u7 Z316 7),(R Z4248 u124 124),Z7353,(R u7 Z316 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5288,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1919,(R Z5773 u127 127),Z1919,Z1919⟩,⟨(R u57 Z2941 57),Z6534,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z491,(R Z4916 u84 84),(R (R (R Z7557 u40 40) u104 104) u108 108),Z491⟩,⟨(R (R Z1310 u30 30) u58 58),Z5424,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z5868 u124 124) u127 127),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R (R Z6788 u40 40) u104 104),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z679,(R Z5063 u84 84),(R (R Z7725 u40 40) u104 104),Z679⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5549 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2454,Z6138,Z2454,Z2454⟩,⟨Z3515,Z6951,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,Z7205,(R u65 Z67 65)⟩,⟨Z919,(R (R Z5171 u84 84) u127 127),Z919,Z919⟩,⟨Z1756,(R Z5661 u124 124),Z1756,Z1756⟩,⟨(R (R Z2716 u84 84) u124 124),(R Z6388 u108 108),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨Z334,(R Z4428 u96 96),Z7401,Z334⟩,⟨(R u7 Z1139 7),Z5321,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1975 u118 118),(R Z5794 u124 124),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2960 121),(R Z6586 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z545,(R Z4951 u127 127),Z7595,Z545⟩,⟨Z1341,(R (R Z5441 u96 96) u124 124),Z1341,Z1341⟩,⟨(R Z2267 u12 12),Z5988,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3351,(R Z6828 u85 85),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z707 7),(R Z5081 u84 84),(R Z7763 u108 108),(R u7 Z707 7)⟩,⟨(R Z1547 u96 96),Z5577,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u121 Z2544 121),Z6192,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3563,Z6990,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3837,(R (R Z7252 u40 40) u104 104),(R u76 Z185 76)⟩,⟨Z971,(R (R (R Z5192 u84 84) u124 124) u127 127),Z971,Z971⟩,⟨Z1818,(R Z5691 u124 124),Z1818,Z1818⟩,⟨Z2827,(R Z6434 u108 108),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z392 1),Z4564,(R (R (R Z7479 u40 40) u104 104) u108 108),(R u1 Z392 1)⟩,⟨Z1193,Z5353,Z1193,Z1193⟩,⟨(R u57 Z2093 57),(R Z5815 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3033 57),(R (R (R Z6676 u40 40) u104 104) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R Z4989 u96 96) u124 124),(R Z7641 u85 85),(R (R u76 Z598 76) u108 108)⟩,⟨Z1375,(R Z5487 u127 127),Z1375,Z1375⟩,⟨Z2347,Z6048,Z2347,Z2347⟩,⟨Z3412,(R (R Z6858 u40 40) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5100 u84 84) u124 124),(R Z7792 u108 108),(R u71 Z748 71)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5595 u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2602,Z6234,Z2602,Z2602⟩,⟨Z3595,(R (R Z7029 u40 40) u104 104),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,(R Z7078 u108 108),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R Z5127 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z5619 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2663 u99 99),Z6300,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨Z293,(R Z4132 u84 84),Z7298,Z293⟩,⟨Z994,(R Z5237 u96 96),Z994,Z994⟩,⟨Z1888,(R Z5750 u124 124),Z1888,Z1888⟩,⟨(R Z2876 u127 127),(R Z6492 u85 85),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4704 u124 124),Z7525,(R u76 Z469 76)⟩,⟨(R u121 Z1265 121),(R Z5407 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2183 u108 108),(R Z5850 u124 124),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u64 Z3219 64),(R (R Z6726 u40 40) u104 104),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z649,(R Z5041 u127 127),Z7696,Z649⟩,⟨Z1403,(R Z5518 u96 96),Z1403,Z1403⟩,⟨Z2428,Z6110,Z2428,Z2428⟩,⟨Z3469,(R Z6928 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R (R Z7166 u40 40) u104 104),(R u1 Z37 1)⟩,⟨Z899,(R Z5152 u84 84),Z899,Z899⟩,⟨Z1740,(R Z5640 u96 96),Z1740,Z1740⟩,⟨Z2680,Z6350,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z321 71),(R Z4312 u127 127),(R (R Z7365 u40 40) u104 104),(R u71 Z321 71)⟩,⟨Z1114,(R Z5296 u124 124),Z1114,Z1114⟩,⟨Z1923,Z5779,Z1923,Z1923⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6550 u40 40) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z4921,(R Z7568 u85 85),(R (R Z515 u3 3) u12 12)⟩,⟨Z1316,(R Z5429 u124 124),Z1316,Z1316⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z5872 u124 124) u127 127),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3318,(R Z6802 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z685,(R Z5067 u84 84),(R Z7729 u108 108),Z685⟩,⟨Z1485,Z5556,Z1485,Z1485⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6154 u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3522,Z6962,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,Z7221,(R u65 Z71 65)⟩,⟨(R Z940 u3 3),(R Z5178 u84 84),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1760,Z5668,Z1760,Z1760⟩,⟨Z2735,(R Z6402 u85 85),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z339 7),(R Z4448 u96 96),Z7434,(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R Z5340 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),Z5799,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2964 121),Z6600,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4965 u127 127),(R (R Z7607 u40 40) u104 104),(R u76 Z577 76)⟩,⟨Z1352,(R Z5452 u124 124),Z1352,Z1352⟩,⟨(R (R Z2318 u46 46) u61 61),Z6000,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3357,(R (R Z6834 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),(R Z5085 u84 84),Z7768,(R u7 Z719 7)⟩,⟨Z1560,(R Z5582 u124 124),Z1560,Z1560⟩,⟨(R u121 Z2551 121),Z6202,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3569,(R Z6997 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3859,(R (R Z7260 u40 40) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z975,Z5204,Z975,Z975⟩,⟨(R u35 Z1826 35),(R Z5696 u124 124),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨Z2836,Z6448,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z418 65),(R Z4584 u124 124),(R Z7483 u108 108),(R u65 Z418 65)⟩,⟨Z1200,(R Z5371 u124 124),Z1200,Z1200⟩,⟨(R u121 Z2117 121),(R Z5826 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),(R (R Z6684 u40 40) u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z609,(R Z5000 u124 124),(R (R Z7648 u85 85) u108 108),Z609⟩,⟨Z1384,(R Z5498 u127 127),Z1384,Z1384⟩,⟨(R u126 Z2384 126),Z6058,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3420,(R (R Z6876 u40 40) u104 104),Z3420,Z3420⟩⟩,⟨⟨Z758,(R Z5107 u84 84),(R (R Z7809 u40 40) u104 104),Z758⟩,⟨Z1611,(R Z5599 u96 96),Z1611,Z1611⟩,⟨(R Z2612 u118 118),Z6244,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3611,Z7039,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R (R Z7123 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z5133 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,(R (R Z5624 u96 96) u127 127),Z1712,Z1712⟩,⟨Z2667,Z6312,Z2667,Z2667⟩⟩,⟨⟨Z297,(R Z4154 u84 84),Z7304,Z297⟩,⟨Z1046,(R Z5241 u96 96),Z1046,Z1046⟩,⟨Z1899,Z5757,Z1899,Z1899⟩,⟨Z2911,Z6512,Z2911,Z2911⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4732 u124 124) u127 127),Z7529,(R u76 Z477 76)⟩,⟨(R u121 Z1274 121),(R Z5415 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2188 u108 108),(R Z5855 u124 124),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3237 u61 61),Z6750,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z653,(R Z5052 u124 124),Z7702,Z653⟩,⟨Z1412,Z5525,Z1412,Z1412⟩,⟨Z2434,Z6118,Z2434,Z2434⟩,⟨Z3473,Z6937,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3754,Z7179,(R u1 Z42 1)⟩,⟨Z910,(R Z5158 u84 84),Z910,Z910⟩,⟨Z1746,(R (R Z5645 u96 96) u124 124),Z1746,Z1746⟩,⟨Z2684,Z6358,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z326 71),(R Z4368 u127 127),(R (R Z7383 u40 40) u104 104),(R u71 Z326 71)⟩,⟨(R (R Z1125 u85 85) u118 118),(R Z5305 u124 124),(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5783,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z6560,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z520 76),Z4927,(R Z7584 u108 108),(R u76 Z520 76)⟩,⟨Z1326,(R Z5433 u96 96),Z1326,Z1326⟩,⟨Z2245,Z5968,Z2245,Z2245⟩,⟨Z3322,Z6812,Z3322,Z3322⟩⟩,⟨⟨Z693,(R (R Z5072 u84 84) u127 127),(R (R Z7736 u40 40) u104 104),Z693⟩,⟨(R Z1498 u85 85),Z5561,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2507,Z6172,Z2507,Z2507⟩,⟨Z3530,(R Z6973 u85 85),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z141,Z3805,(R Z7237 u85 85),Z141⟩,⟨Z954,(R Z5183 u84 84),Z954,Z954⟩,⟨Z1764,Z5673,Z1764,Z1764⟩,⟨(R (R Z2744 u54 54) u61 61),Z6410,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4464 u96 96) u124 124),Z7444,(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R Z5344 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),Z5804,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3019 57),(R (R Z6654 u40 40) u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4978 u127 127),(R Z7619 u108 108),(R u76 Z584 76)⟩,⟨Z1364,Z5466,Z1364,Z1364⟩,⟨Z2330,Z6020,Z2330,Z2330⟩,⟨Z3376,Z6839,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5089 u84 84) u96 96),Z7775,(R u7 Z725 7)⟩,⟨Z1574,(R (R Z5586 u124 124) u127 127),Z1574,Z1574⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z6216 u40 40) u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3575,(R (R Z7004 u40 40) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3864,(R Z7268 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z979,(R Z5209 u96 96),Z979,Z979⟩,⟨Z1833,(R Z5703 u124 124),Z1833,Z1833⟩,⟨Z2842,(R Z6456 u85 85),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z427 65),Z4596,Z7492,(R u65 Z427 65)⟩,⟨Z1207,(R Z5380 u124 124),Z1207,Z1207⟩,⟨(R u121 Z2125 121),(R Z5833 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z3090 64),(R Z6694 u108 108),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z621,Z5012,(R Z7659 u85 85),Z621⟩,⟨Z1388,(R Z5504 u124 124),Z1388,Z1388⟩,⟨(R u126 Z2391 126),Z6072,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,Z6892,Z3427,Z3427⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5115 u84 84) u96 96),(R (R (R Z7833 u40 40) u104 104) u108 108),(R Z783 u12 12)⟩,⟨(R u64 Z1615 64),(R (R Z5606 u96 96) u124 124),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u35 Z2632 35),Z6260,(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3620,Z7055,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R Z7064 u108 108),(R u1 Z6 1)⟩,⟨(R u76 Z797 76),(R (R Z5120 u84 84) u96 96),(R (R (R Z7843 u40 40) u104 104) u108 108),(R u76 Z797 76)⟩,⟨(R Z1627 u30 30),(R Z5611 u96 96),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2646,(R (R Z6276 u40 40) u104 104),Z2646,Z2646⟩⟩,⟨⟨Z269,Z3881,(R (R Z7286 u40 40) u104 104),Z269⟩,⟨Z984,Z5224,Z984,Z984⟩,⟨(R (R Z1868 u99 99) u108 108),Z5718,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2855,(R (R (R Z6476 u40 40) u85 85) u104 104),Z2855,Z2855⟩⟩,⟨⟨Z440,(R Z4644 u124 124),(R (R Z7508 u85 85) u108 108),Z440⟩,⟨(R Z1231 u84 84),(R Z5389 u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2151,Z5838,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6712,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z635,Z5022,(R (R (R Z7681 u40 40) u85 85) u104 104),Z635⟩,⟨Z1393,(R Z5511 u96 96),Z1393,Z1393⟩,⟨Z2404,Z6092,Z2404,Z2404⟩,⟨Z3445,Z6918,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,(R Z7133 u108 108),(R u65 Z29 65)⟩,⟨Z877,(R Z5142 u84 84),Z877,Z877⟩,⟨Z1726,(R (R Z5631 u96 96) u127 127),Z1726,Z1726⟩,⟨Z2673,(R (R Z6330 u40 40) u104 104),Z2673,Z2673⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4184 u84 84) u124 124),(R (R Z7339 u85 85) u108 108),(R u7 Z308 7)⟩,⟨Z1079,(R Z5266 u124 124),Z1079,Z1079⟩,⟨Z1909,Z5768,Z1909,Z1909⟩,⟨(R (R (R Z2930 u104 104) u118 118) u128 128),Z6524,(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R (R Z2930 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4909 u84 84),(R (R Z7541 u40 40) u104 104),(R u76 Z482 76)⟩,⟨Z1282,Z5421,Z1282,Z1282⟩,⟨(R u35 Z2207 35),(R (R Z5862 u124 124) u127 127),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6770,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5058 u84 84),(R (R Z7718 u40 40) u104 104),(R (R Z676 u30 30) u46 46)⟩,⟨Z1447,Z5534,Z1447,Z1447⟩,⟨(R Z2451 u127 127),Z6130,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3503,Z6948,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,Z7199,(R u65 Z64 65)⟩,⟨Z915,(R Z5167 u84 84),Z915,Z915⟩,⟨Z1753,(R (R Z5650 u96 96) u124 124),Z1753,Z1753⟩,⟨Z2698,(R (R Z6382 u40 40) u104 104),Z2698,Z2698⟩⟩,⟨⟨(R u71 Z331 71),Z4408,(R (R Z7391 u40 40) u104 104),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R Z5314 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5788 u124 124) u127 127),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2957 121),Z6580,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4939 u96 96),(R (R Z7592 u40 40) u104 104),(R u76 Z529 76)⟩,⟨Z1338,(R Z5438 u96 96),Z1338,Z1338⟩,⟨Z2254,Z5980,Z2254,Z2254⟩,⟨Z3337,(R Z6818 u85 85),Z3337,Z3337⟩⟩,⟨⟨Z703,(R Z5078 u84 84),(R (R Z7760 u40 40) u104 104),Z703⟩,⟨(R u126 Z1544 126),(R Z5571 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2538 121),Z6182,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3547,Z6984,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),Z3830,Z7247,(R (R Z165 u3 3) u12 12)⟩,⟨(R Z967 u84 84),(R (R Z5188 u84 84) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u35 (R Z1789 u3 3) 35),(R Z5685 u124 124),(R u35 (R Z1789 u3 3) 35),(R u35 (R Z1789 u3 3) 35)⟩,⟨(R (R Z2770 u85 85) u118 118),Z6428,(R (R Z2770 u85 85) u118 118),(R (R Z2770 u85 85) u118 118)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4508 u124 124),Z7458,(R Z386 u104 104)⟩,⟨(R Z1177 u85 85),(R Z5349 u96 96),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z2083,Z5811,Z2083,Z2083⟩,⟨(R u57 Z3030 57),Z6668,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4985 u96 96),(R Z7634 u85 85),(R (R u76 Z595 76) u108 108)⟩,⟨Z1372,(R Z5479 u124 124),Z1372,Z1372⟩,⟨Z2344,Z6040,Z2344,Z2344⟩,⟨Z3386,Z6847,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),(R Z5095 u84 84),(R (R Z7789 u40 40) u104 104),(R u71 Z742 71)⟩,⟨Z1591,(R Z5591 u96 96),Z1591,Z1591⟩,⟨Z2589,Z6226,Z2589,Z2589⟩,⟨Z3591,Z7025,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,Z7073,(R u1 Z14 1)⟩,⟨Z811,(R (R Z5124 u84 84) u96 96),(R (R Z7848 u40 40) u104 104),Z811⟩,⟨(R u35 (R u1 Z1672 1) 35),(R (R Z5616 u96 96) u127 127),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R Z2660 u99 99),Z6292,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨Z287,(R Z4120 u127 127),Z7293,Z287⟩,⟨Z989,(R Z5234 u127 127),Z989,Z989⟩,⟨Z1877,(R Z5741 u124 124),Z1877,Z1877⟩,⟨(R Z2872 u127 127),(R Z6486 u85 85),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4672 u127 127),(R Z7518 u108 108),(R Z464 u12 12)⟩,⟨(R u57 Z1239 57),(R Z5402 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5844,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3206 126),Z6717,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z644,(R Z5034 u124 124),(R (R Z7692 u40 40) u104 104),Z644⟩,⟨Z1398,(R Z5515 u96 96),Z1398,Z1398⟩,⟨Z2423,Z6104,Z2423,Z2423⟩,⟨Z3452,Z6923,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3732,(R (R Z7158 u40 40) u104 104),(R u65 Z33 65)⟩,⟨Z888,(R Z5148 u84 84),Z888,Z888⟩,⟨Z1735,(R (R Z5636 u96 96) u124 124),Z1735,Z1735⟩,⟨Z2677,Z6340,Z2677,Z2677⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4256,(R (R Z7357 u40 40) u104 104),(R u7 (R Z317 u3 3) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5290 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1920,Z5774,Z1920,Z1920⟩,⟨(R u57 Z2945 57),Z6536,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z493,(R Z4918 u84 84),(R (R Z7558 u40 40) u104 104),Z493⟩,⟨(R (R Z1311 u30 30) u58 58),Z5425,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5869 u124 124),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6789 u108 108),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z680,(R Z5064 u84 84),(R (R Z7726 u40 40) u104 104),Z680⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5550 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2461,Z6148,Z2461,Z2461⟩,⟨Z3517,(R Z6955 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,Z7206,(R u65 Z68 65)⟩,⟨Z922,(R Z5172 u84 84),Z922,Z922⟩,⟨Z1757,Z5663,Z1757,Z1757⟩,⟨(R (R Z2717 u84 84) u124 124),Z6392,(R (R Z2717 u84 84) u124 124),(R (R Z2717 u84 84) u124 124)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4432 u96 96),(R Z7419 u108 108),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),(R Z5325 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5795 u127 127),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2961 121),(R Z6588 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4952,Z7596,(R u76 Z573 76)⟩,⟨Z1346,(R (R Z5442 u96 96) u127 127),Z1346,Z1346⟩,⟨Z2295,Z5990,Z2295,Z2295⟩,⟨Z3352,Z6829,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z710 7),(R Z5082 u84 84),(R Z7764 u108 108),(R u7 Z710 7)⟩,⟨Z1553,Z5578,Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z6194,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3564,Z6992,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3840,(R Z7253 u108 108),(R Z190 u84 84)⟩,⟨Z972,Z5193,Z972,Z972⟩,⟨(R u35 Z1820 35),(R Z5692 u127 127),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨Z2828,(R Z6436 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u1 Z398 1),Z4566,(R (R Z7480 u40 40) u104 104),(R u1 Z398 1)⟩,⟨Z1195,Z5356,Z1195,Z1195⟩,⟨(R u57 Z2095 57),(R (R Z5816 u124 124) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),(R (R Z6678 u40 40) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z599,(R (R Z4990 u96 96) u127 127),(R Z7643 u85 85),Z599⟩,⟨Z1376,(R Z5492 u124 124),Z1376,Z1376⟩,⟨(R u126 Z2377 126),Z6052,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3413,(R (R Z6869 u40 40) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5101 u84 84) u127 127),(R Z7793 u108 108),(R u71 Z749 71)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5596 u96 96) u124 124),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2607 u118 118),Z6236,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3608,(R (R Z7030 u40 40) u104 104),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3672,(R Z7091 u108 108),(R (R u1 Z18 1) u3 3)⟩,⟨(R u65 Z840 65),(R Z5128 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R Z5620 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u99 99),(R Z6304 u85 85),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨Z294,(R (R Z4140 u84 84) u96 96),Z7299,Z294⟩,⟨Z996,(R Z5238 u96 96),Z996,Z996⟩,⟨Z1894,(R (R Z5752 u124 124) u127 127),Z1894,Z1894⟩,⟨(R Z2877 u127 127),Z6496,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4716 u124 124),(R (R Z7526 u40 40) u104 104),(R u76 Z470 76)⟩,⟨(R u121 Z1268 121),(R Z5410 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2185 u108 108),(R Z5851 u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u64 Z3220 64),Z6732,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z650,(R Z5045 u124 124),Z7697,Z650⟩,⟨Z1405,(R (R Z5519 u96 96) u124 124),Z1405,Z1405⟩,⟨Z2429,Z6112,Z2429,Z2429⟩,⟨Z3470,Z6932,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,(R Z7168 u108 108),(R u1 Z38 1)⟩,⟨Z907,(R Z5154 u84 84),Z907,Z907⟩,⟨Z1741,(R (R Z5641 u96 96) u124 124),Z1741,Z1741⟩,⟨Z2681,Z6352,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z322 71),(R Z4319 u96 96),(R Z7366 u108 108),(R u71 Z322 71)⟩,⟨Z1116,(R Z5301 u124 124),Z1116,Z1116⟩,⟨Z1924,Z5780,Z1924,Z1924⟩,⟨(R u121 Z2949 121),(R (R Z6552 u40 40) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z4922,(R Z7577 u85 85),(R (R Z517 u3 3) u12 12)⟩,⟨Z1317,(R Z5430 u127 127),Z1317,Z1317⟩,⟨(R Z2241 u99 99),Z5956,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3319,(R Z6806 u85 85),Z3319,Z3319⟩⟩,⟨⟨Z687,(R Z5068 u84 84),Z7732,Z687⟩,⟨(R Z1495 u85 85),(R Z5557 u124 124),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6160,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3524,Z6963,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3792,(R Z7223 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z941 u3 3),(R Z5180 u84 84),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1761,(R Z5670 u124 124),Z1761,Z1761⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6404 u85 85),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4456 u96 96),(R (R Z7439 u40 40) u104 104),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R Z5341 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),(R Z5800 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6610 u40 40) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4966 u96 96),(R Z7608 u108 108),(R u76 Z578 76)⟩,⟨Z1358,(R Z5453 u127 127),Z1358,Z1358⟩,⟨(R (R Z2320 u46 46) u61 61),Z6008,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3372,(R Z6835 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5086 u84 84) u124 124),(R (R Z7771 u40 40) u104 104),(R u7 Z720 7)⟩,⟨Z1565,(R Z5583 u127 127),Z1565,Z1565⟩,⟨Z2560,Z6204,Z2560,Z2560⟩,⟨Z3570,Z6999,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R Z7261 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z976,(R Z5206 u124 124),Z976,Z976⟩,⟨(R u35 Z1827 35),(R Z5697 u127 127),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨Z2837,(R Z6450 u85 85),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z421 65),(R Z4588 u127 127),(R Z7484 u108 108),(R u65 Z421 65)⟩,⟨Z1203,(R Z5372 u127 127),Z1203,Z1203⟩,⟨(R u121 Z2119 121),Z5828,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3069 u124 124) u127 127),(R (R Z6688 u40 40) u104 104),(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨Z615,(R Z5001 u127 127),(R Z7652 u85 85),Z615⟩,⟨Z1385,Z5499,Z1385,Z1385⟩,⟨(R u126 Z2386 126),Z6060,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,Z6887,Z3422,Z3422⟩⟩,⟨⟨Z774,(R Z5112 u84 84),(R (R Z7810 u40 40) u104 104),Z774⟩,⟨Z1612,(R Z5602 u96 96),Z1612,Z1612⟩,⟨Z2613,(R Z6248 u85 85),Z2613,Z2613⟩,⟨Z3613,Z7042,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,Z7126,(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R Z5135 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1713,(R Z5627 u96 96),Z1713,Z1713⟩,⟨Z2668,Z6314,Z2668,Z2668⟩⟩,⟨⟨Z298,(R Z4156 u84 84),Z7310,Z298⟩,⟨Z1047,(R Z5242 u96 96),Z1047,Z1047⟩,⟨Z1900,Z5758,Z1900,Z1900⟩,⟨(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R Z6514 u40 40) u104 104),(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R (R Z2925 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4904 u84 84),Z7530,(R u76 Z478 76)⟩,⟨(R u121 Z1276 121),(R (R Z5417 u124 124) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R Z5856 u127 127),Z2189,Z2189⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6751,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z654,(R Z5053 u127 127),Z7703,Z654⟩,⟨(R Z1417 u12 12),Z5526,(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨Z2438,Z6120,Z2438,Z2438⟩,⟨Z3489,Z6938,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R (R Z7183 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R Z911 u84 84),(R Z5159 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1749,(R (R Z5646 u96 96) u127 127),Z1749,Z1749⟩,⟨Z2685,Z6362,Z2685,Z2685⟩⟩,⟨⟨(R u71 Z327 71),(R Z4371 u96 96),(R Z7384 u108 108),(R u71 Z327 71)⟩,⟨(R (R Z1126 u85 85) u118 118),(R Z5309 u127 127),(R (R Z1126 u85 85) u118 118),(R (R Z1126 u85 85) u118 118)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5784 u124 124),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z6562,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4929,Z7586,(R u76 Z522 76)⟩,⟨Z1328,(R Z5434 u96 96),Z1328,Z1328⟩,⟨Z2247,Z5972,Z2247,Z2247⟩,⟨Z3324,(R (R Z6813 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z699,(R Z5073 u84 84),(R Z7737 u108 108),Z699⟩,⟨(R Z1499 u85 85),Z5562,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u57 Z2509 57),Z6174,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,(R Z6974 u85 85),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z160,Z3806,Z7238,Z160⟩,⟨Z958,(R Z5184 u84 84),Z958,Z958⟩,⟨(R u35 Z1771 35),Z5676,(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨Z2757,Z6412,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4466 u96 96) u127 127),(R (R Z7448 u40 40) u104 104),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R Z5345 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),(R Z5805 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),(R (R Z6656 u40 40) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4979 u96 96),(R (R (R Z7623 u40 40) u104 104) u108 108),(R u76 Z586 76)⟩,⟨Z1365,(R Z5471 u124 124),Z1365,Z1365⟩,⟨Z2332,Z6024,Z2332,Z2332⟩,⟨Z3378,Z6842,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z733 71),(R Z5091 u84 84),(R (R Z7782 u40 40) u104 104),(R u71 Z733 71)⟩,⟨Z1577,(R Z5587 u96 96),Z1577,Z1577⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6218 u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3579,(R Z7005 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3866,(R (R Z7278 u40 40) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z980,Z5216,Z980,Z980⟩,⟨Z1860,(R Z5705 u124 124),Z1860,Z1860⟩,⟨Z2849,(R Z6460 u85 85),Z2849,Z2849⟩⟩,⟨⟨(R u65 Z428 65),Z4598,(R Z7497 u108 108),(R u65 Z428 65)⟩,⟨Z1212,(R Z5381 u127 127),Z1212,Z1212⟩,⟨(R u121 Z2126 121),(R Z5834 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3091,(R Z6696 u108 108),Z3091,Z3091⟩⟩,⟨⟨Z623,Z5014,(R (R Z7663 u85 85) u108 108),Z623⟩,⟨Z1389,(R Z5505 u127 127),Z1389,Z1389⟩,⟨(R u126 Z2393 126),Z6080,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,(R (R Z6896 u40 40) u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5116 u84 84) u96 96),(R (R Z7834 u40 40) u104 104),(R u76 Z785 76)⟩,⟨(R u64 Z1616 64),(R (R Z5607 u96 96) u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2635,Z6262,Z2635,Z2635⟩,⟨Z3632,Z7058,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,Z7068,(R u1 Z7 1)⟩,⟨Z799,(R (R Z5121 u84 84) u96 96),(R (R (R Z7844 u40 40) u104 104) u108 108),Z799⟩,⟨Z1659,(R Z5612 u96 96),Z1659,Z1659⟩,⟨Z2648,(R Z6278 u108 108),Z2648,Z2648⟩⟩,⟨⟨Z270,Z4064,(R Z7287 u108 108),Z270⟩,⟨Z986,Z5227,Z986,Z986⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R Z5723 u124 124),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨Z2857,(R (R Z6478 u85 85) u108 108),Z2857,Z2857⟩⟩,⟨⟨Z458,(R Z4648 u127 127),(R Z7511 u85 85),Z458⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5395 u124 124),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5840,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),Z6713,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z637,(R Z5027 u124 124),(R (R Z7684 u85 85) u108 108),Z637⟩,⟨Z1394,(R Z5512 u96 96),Z1394,Z1394⟩,⟨Z2407,Z6096,Z2407,Z2407⟩,⟨Z3446,Z6919,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3715,Z7139,(R u65 Z30 65)⟩,⟨Z879,(R Z5143 u84 84),Z879,Z879⟩,⟨Z1729,(R Z5632 u96 96),Z1729,Z1729⟩,⟨Z2674,(R (R Z6332 u40 40) u104 104),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z314 7),Z4195,(R (R Z7348 u40 40) u104 104),(R u7 Z314 7)⟩,⟨Z1082,(R Z5275 u124 124),Z1082,Z1082⟩,⟨Z1911,Z5771,Z1911,Z1911⟩,⟨(R u57 Z2939 57),Z6528,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z485,(R Z4912 u84 84),Z7543,Z485⟩,⟨Z1288,Z5422,Z1288,Z1288⟩,⟨Z2228,(R Z5864 u124 124),Z2228,Z2228⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6775 u108 108),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5059 u84 84),(R (R (R Z7723 u40 40) u104 104) u108 108),(R (R Z677 u30 30) u46 46)⟩,⟨Z1461,(R Z5540 u124 124),Z1461,Z1461⟩,⟨(R Z2452 u127 127),Z6134,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3505,Z6949,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,Z7202,(R u65 Z65 65)⟩,⟨(R Z916 u84 84),(R Z5168 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1754,(R (R Z5651 u96 96) u127 127),Z1754,Z1754⟩,⟨Z2704,(R (R Z6384 u40 40) u104 104),Z2704,Z2704⟩⟩,⟨⟨(R u71 Z332 71),(R Z4416 u124 124),(R Z7392 u108 108),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z5319,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5792,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2958 121),(R (R Z6582 u40 40) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z535,Z4946,(R Z7593 u108 108),Z535⟩,⟨Z1339,(R Z5439 u96 96),Z1339,Z1339⟩,⟨Z2256,(R Z5984 u85 85),Z2256,Z2256⟩,⟨Z3339,(R Z6819 u85 85),Z3339,Z3339⟩⟩,⟨⟨Z704,(R Z5079 u84 84),(R (R Z7761 u40 40) u104 104),Z704⟩,⟨(R u126 Z1545 126),(R Z5575 u124 124),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2541 121),Z6184,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3548,(R (R Z6987 u40 40) u104 104),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),Z3833,Z7248,(R (R Z166 u3 3) u12 12)⟩,⟨(R Z968 u84 84),(R (R Z5190 u84 84) u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u35 (R Z1790 u3 3) 35),(R Z5686 u127 127),(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨Z2825,(R (R Z6430 u40 40) u104 104),Z2825,Z2825⟩⟩,⟨⟨Z387,(R Z4548 u124 124),(R (R Z7463 u40 40) u104 104),Z387⟩,⟨Z1182,(R (R Z5350 u96 96) u124 124),Z1182,Z1182⟩,⟨(R u57 Z2086 57),(R Z5812 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3031 57),Z6672,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4986 u96 96),(R (R (R Z7638 u40 40) u85 85) u104 104),(R (R u76 Z596 76) u108 108)⟩,⟨Z1373,(R Z5480 u127 127),Z1373,Z1373⟩,⟨Z2345,Z6044,Z2345,Z2345⟩,⟨Z3388,(R (R Z6851 u40 40) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),(R Z5096 u84 84),(R (R Z7790 u40 40) u104 104),(R u71 Z745 71)⟩,⟨(R Z1600 u96 96),(R Z5592 u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2590,Z6228,Z2590,Z2590⟩,⟨Z3593,(R (R (R Z7027 u40 40) u104 104) u108 108),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,Z7074,(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5125 u84 84) u96 96) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z5617 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,Z6294,Z2661,Z2661⟩⟩,⟨⟨Z289,(R Z4123 u84 84),Z7294,Z289⟩,⟨Z990,(R Z5235 u96 96),Z990,Z990⟩,⟨Z1879,(R Z5745 u124 124),Z1879,Z1879⟩,⟨(R Z2873 u127 127),(R Z6488 u85 85),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R Z466 u12 12),(R Z4688 u124 124),Z7522,(R Z466 u12 12)⟩,⟨(R u57 Z1242 57),Z5405,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,(R Z5846 u127 127),Z2171,Z2171⟩,⟨(R u126 Z3209 126),(R Z6719 u85 85),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z646,Z5036,(R Z7693 u108 108),Z646⟩,⟨Z1399,(R Z5516 u96 96),Z1399,Z1399⟩,⟨Z2426,Z6106,Z2426,Z2426⟩,⟨Z3454,Z6924,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R (R (R Z7163 u40 40) u104 104) u108 108),(R u65 Z34 65)⟩,⟨Z895,(R Z5150 u84 84),Z895,Z895⟩,⟨Z1736,(R (R Z5637 u96 96) u127 127),Z1736,Z1736⟩,⟨Z2678,Z6344,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z318 71),(R Z4264 u96 96),(R Z7358 u108 108),(R u71 Z318 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5291 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1921,Z5776,Z1921,Z1921⟩,⟨(R u57 Z2946 57),Z6538,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z509,(R (R Z4919 u84 84) u124 124),(R (R Z7560 u40 40) u104 104),Z509⟩,⟨(R (R Z1313 u30 30) u58 58),Z5426,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2238 u108 108),(R Z5870 u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6796,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z683,(R Z5065 u84 84),(R Z7727 u108 108),Z683⟩,⟨(R (R Z1472 u30 30) u61 61),Z5551,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2484,(R (R Z6150 u40 40) u104 104),Z2484,Z2484⟩,⟨Z3519,Z6957,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,Z7209,(R u65 Z69 65)⟩,⟨Z926,(R Z5173 u84 84),Z926,Z926⟩,⟨Z1758,Z5665,Z1758,Z1758⟩,⟨(R (R Z2718 u84 84) u124 124),Z6396,(R (R Z2718 u84 84) u124 124),(R (R Z2718 u84 84) u124 124)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4440 u96 96),(R Z7424 u85 85),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),(R Z5326 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,Z5796,Z1977,Z1977⟩,⟨(R u121 Z2962 121),Z6592,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4953 u96 96),Z7599,(R u76 Z574 76)⟩,⟨Z1347,Z5444,Z1347,Z1347⟩,⟨Z2310,Z5992,Z2310,Z2310⟩,⟨Z3353,Z6830,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z713 7),(R Z5083 u84 84),Z7766,(R u7 Z713 7)⟩,⟨Z1554,(R Z5579 u124 124),Z1554,Z1554⟩,⟨(R u121 Z2548 121),Z6196,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3566,Z6995,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z194,Z3854,Z7254,Z194⟩,⟨Z973,(R Z5195 u96 96),Z973,Z973⟩,⟨(R u35 Z1821 35),Z5693,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2830,Z6440,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z402 1),Z4568,(R (R Z7481 u40 40) u104 104),(R u1 Z402 1)⟩,⟨Z1197,Z5357,Z1197,Z1197⟩,⟨(R u121 Z2112 121),Z5820,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),(R (R Z6680 u40 40) u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z605,Z4995,(R Z7646 u85 85),Z605⟩,⟨Z1378,(R Z5493 u127 127),Z1378,Z1378⟩,⟨(R u126 Z2380 126),(R Z6054 u85 85),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,(R (R (R Z6874 u40 40) u104 104) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5102 u84 84) u96 96),Z7795,(R u71 Z751 71)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5597 u96 96) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2608 u118 118),Z6240,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3609,(R Z7031 u108 108),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3674,(R (R (R Z7113 u40 40) u85 85) u104 104),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R Z5131 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),(R Z5622 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2665 u99 99),Z6308,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z295,(R Z4150 u84 84),(R (R Z7302 u40 40) u104 104),Z295⟩,⟨Z1032,(R Z5239 u96 96),Z1032,Z1032⟩,⟨Z1897,Z5754,Z1897,Z1897⟩,⟨Z2878,Z6500,Z2878,Z2878⟩⟩,⟨⟨Z472,(R Z4722 u124 124),(R Z7527 u108 108),Z472⟩,⟨(R u121 Z1270 121),(R Z5413 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2186 u108 108),(R (R Z5852 u124 124) u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u64 Z3221 64),Z6733,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z651,Z5047,(R (R Z7700 u40 40) u104 104),Z651⟩,⟨Z1407,(R (R Z5520 u96 96) u127 127),Z1407,Z1407⟩,⟨Z2431,Z6114,Z2431,Z2431⟩,⟨Z3471,Z6933,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,Z7173,(R u1 Z39 1)⟩,⟨Z908,(R (R Z5155 u84 84) u124 124),Z908,Z908⟩,⟨Z1743,(R (R Z5642 u96 96) u127 127),Z1743,Z1743⟩,⟨Z2682,(R Z6354 u85 85),Z2682,Z2682⟩⟩,⟨⟨(R u71 Z324 71),(R Z4320 u96 96),Z7369,(R u71 Z324 71)⟩,⟨Z1119,(R Z5302 u127 127),Z1119,Z1119⟩,⟨Z1931,(R Z5781 u124 124),Z1931,Z1931⟩,⟨(R u121 Z2950 121),(R Z6554 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z4923,Z7578,(R (R Z518 u3 3) u12 12)⟩,⟨Z1322,(R Z5431 u96 96),Z1322,Z1322⟩,⟨Z2243,Z5960,Z2243,Z2243⟩,⟨Z3320,Z6807,Z3320,Z3320⟩⟩,⟨⟨Z689,(R Z5069 u84 84),Z7733,Z689⟩,⟨Z1496,(R Z5558 u127 127),Z1496,Z1496⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z6162,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3525,Z6965,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3801,(R Z7227 u85 85),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u3 3),(R (R Z5181 u84 84) u124 124),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1762,(R Z5671 u127 127),Z1762,Z1762⟩,⟨(R (R Z2741 u54 54) u61 61),Z6406,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4459 u96 96),(R Z7440 u108 108),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R Z5342 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u35 (R u7 Z1995 7) 35),(R Z5801 u127 127),(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6612 u40 40) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z580 76),Z4971,Z7610,(R u76 Z580 76)⟩,⟨Z1359,(R Z5462 u124 124),Z1359,Z1359⟩,⟨Z2323,(R (R Z6010 u40 40) u104 104),Z2323,Z2323⟩,⟨Z3373,Z6837,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5087 u84 84) u127 127),(R Z7772 u108 108),(R u7 Z722 7)⟩,⟨Z1566,(R Z5584 u124 124),Z1566,Z1566⟩,⟨Z2563,Z6212,Z2563,Z2563⟩,⟨Z3572,Z7001,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,Z7262,(R u7 (R u1 Z207 1) 7)⟩,⟨Z977,(R Z5207 u127 127),Z977,Z977⟩,⟨(R u35 Z1828 35),(R Z5700 u124 124),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2839,(R Z6452 u85 85),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z422 65),Z4590,(R Z7485 u108 108),(R u65 Z422 65)⟩,⟨Z1205,Z5373,Z1205,Z1205⟩,⟨(R u121 Z2121 121),(R Z5830 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3088 64),(R Z6690 u108 108),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z618,(R Z5010 u124 124),(R (R (R Z7655 u40 40) u85 85) u104 104),Z618⟩,⟨Z1386,(R Z5501 u124 124),Z1386,Z1386⟩,⟨(R u126 Z2388 126),Z6062,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,Z6888,Z3424,Z3424⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5113 u84 84) u124 124),(R (R Z7811 u40 40) u104 104),(R Z779 u12 12)⟩,⟨(R u64 Z1613 64),(R Z5603 u96 96),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u35 Z2619 35),Z6252,(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3615,(R (R Z7048 u40 40) u104 104),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,Z7128,(R u65 Z25 65)⟩,⟨(R Z859 u85 85),(R (R Z5136 u84 84) u124 124),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1720,(R Z5628 u96 96),Z1720,Z1720⟩,⟨Z2669,Z6316,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z302 7),(R Z4162 u84 84),(R Z7328 u108 108),(R u7 Z302 7)⟩,⟨Z1049,(R (R Z5245 u96 96) u124 124),Z1049,Z1049⟩,⟨Z1902,(R Z5759 u124 124),Z1902,Z1902⟩,⟨(R (R Z2926 u118 118) u128 128),(R (R Z6516 u40 40) u104 104),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4905 u84 84),Z7531,(R u76 Z479 76)⟩,⟨(R u121 Z1277 121),(R Z5418 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u35 Z2194 35),(R Z5858 u124 124),(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6753,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z657,(R Z5054 u124 124),Z7704,Z657⟩,⟨(R Z1418 u12 12),Z5527,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2448 u127 127),(R Z6122 u85 85),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3498,(R (R Z6941 u40 40) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,Z7192,(R u1 Z44 1)⟩,⟨(R Z912 u84 84),(R Z5160 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1750,(R Z5647 u96 96),Z1750,Z1750⟩,⟨Z2686,Z6368,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z328 71),(R Z4372 u96 96),(R (R (R Z7388 u40 40) u104 104) u108 108),(R u71 Z328 71)⟩,⟨(R (R Z1127 u85 85) u118 118),(R Z5310 u124 124),(R (R Z1127 u85 85) u118 118),(R (R Z1127 u85 85) u118 118)⟩,⟨Z1957,(R Z5785 u127 127),Z1957,Z1957⟩,⟨(R u121 Z2954 121),Z6566,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z523 76),Z4931,Z7587,(R u76 Z523 76)⟩,⟨Z1331,(R Z5435 u96 96),Z1331,Z1331⟩,⟨Z2248,Z5974,Z2248,Z2248⟩,⟨Z3326,(R Z6814 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z700,(R (R Z5075 u84 84) u96 96),(R (R Z7743 u40 40) u104 104),Z700⟩,⟨(R u126 Z1533 126),Z5563,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u57 Z2512 57),Z6176,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,(R Z6976 u85 85),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z3809,Z7239,(R (R Z162 u3 3) u12 12)⟩,⟨Z961,(R (R Z5185 u84 84) u124 124),Z961,Z961⟩,⟨(R u35 Z1773 35),(R Z5678 u124 124),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R Z2766 u118 118),Z6414,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4467 u96 96) u127 127),(R Z7449 u108 108),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),(R Z5346 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),Z5808,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),(R Z6658 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4980 u96 96),(R Z7628 u108 108),(R u76 Z589 76)⟩,⟨Z1367,(R Z5472 u127 127),Z1367,Z1367⟩,⟨Z2334,Z6028,Z2334,Z2334⟩,⟨Z3382,(R (R Z6843 u40 40) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z736 71),(R Z5092 u84 84),(R Z7783 u108 108),(R u71 Z736 71)⟩,⟨Z1578,(R Z5588 u96 96),Z1578,Z1578⟩,⟨(R Z2584 u58 58),(R Z6220 u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3582,(R Z7012 u108 108),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z247,Z3868,(R (R (R Z7283 u40 40) u104 104) u108 108),Z247⟩,⟨Z981,(R Z5220 u124 124),Z981,Z981⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R Z5707 u124 124) u127 127),(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨Z2850,(R Z6464 u85 85),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z430 65),Z4600,(R Z7502 u85 85),(R u65 Z430 65)⟩,⟨Z1224,Z5383,Z1224,Z1224⟩,⟨(R u121 Z2128 121),(R Z5835 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3095 u58 58),Z6702,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z625,Z5015,(R (R (R Z7673 u40 40) u85 85) u104 104),Z625⟩,⟨Z1390,(R Z5506 u124 124),Z1390,Z1390⟩,⟨(R u126 Z2394 126),(R (R Z6082 u40 40) u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,(R Z6897 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z788,(R (R Z5117 u84 84) u96 96),(R (R Z7835 u40 40) u104 104),Z788⟩,⟨Z1623,(R Z5608 u96 96),Z1623,Z1623⟩,⟨Z2640,Z6264,Z2640,Z2640⟩,⟨Z3639,Z7059,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3647,Z7069,(R u1 Z12 1)⟩,⟨(R u76 Z802 76),(R (R Z5122 u84 84) u96 96),(R (R (R Z7845 u40 40) u104 104) u108 108),(R u76 Z802 76)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5613 u96 96),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨Z2652,Z6284,Z2652,Z2652⟩⟩,⟨⟨Z285,(R Z4072 u96 96),(R Z7288 u108 108),Z285⟩,⟨Z987,Z5231,Z987,Z987⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5730 u124 124),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2858,(R (R Z6480 u85 85) u108 108),Z2858,Z2858⟩⟩,⟨⟨Z459,Z4652,Z7512,Z459⟩,⟨(R (R Z1234 u84 84) u96 96),Z5397,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5841 u124 124),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3199 126),Z6715,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z638,(R Z5028 u127 127),Z7688,Z638⟩,⟨Z1395,(R Z5513 u96 96),Z1395,Z1395⟩,⟨Z2413,Z6100,Z2413,Z2413⟩,⟨Z3447,(R Z6920 u85 85),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,(R (R Z7140 u40 40) u104 104),(R u65 Z31 65)⟩,⟨Z882,(R (R Z5146 u84 84) u124 124),Z882,Z882⟩,⟨Z1730,(R Z5634 u96 96),Z1730,Z1730⟩,⟨Z2675,(R Z6334 u108 108),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z315 7),(R Z4204 u96 96),Z7351,(R u7 Z315 7)⟩,⟨Z1088,(R Z5276 u127 127),Z1088,Z1088⟩,⟨Z1914,(R Z5772 u124 124),Z1914,Z1914⟩,⟨(R u57 Z2940 57),Z6532,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z486,(R Z4915 u84 84),(R (R Z7552 u40 40) u104 104),Z486⟩,⟨Z1302,Z5423,Z1302,Z1302⟩,⟨Z2234,(R Z5866 u124 124),Z2234,Z2234⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6783,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5060 u84 84) u96 96),(R (R Z7724 u40 40) u104 104),(R (R Z678 u30 30) u46 46)⟩,⟨Z1464,(R Z5541 u127 127),Z1464,Z1464⟩,⟨(R Z2453 u127 127),Z6136,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3509,Z6950,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,Z7204,(R u65 Z66 65)⟩,⟨Z917,(R (R Z5170 u84 84) u124 124),Z917,Z917⟩,⟨Z1755,(R (R (R Z5652 u96 96) u124 124) u127 127),Z1755,Z1755⟩,⟨(R (R Z2714 u84 84) u124 124),(R Z6386 u108 108),(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4420 u127 127),(R Z7393 u108 108),(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),Z5320,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5793,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2959 121),(R (R Z6584 u40 40) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z538,(R Z4950 u124 124),Z7594,Z538⟩,⟨Z1340,(R Z5440 u96 96),Z1340,Z1340⟩,⟨Z2259,Z5986,Z2259,Z2259⟩,⟨Z3341,(R (R Z6825 u85 85) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z705,(R Z5080 u84 84),(R (R Z7762 u40 40) u104 104),Z705⟩,⟨(R u126 Z1546 126),(R Z5576 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2542 121),(R Z6188 u85 85),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3550,(R Z6988 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3835,Z7251,(R u76 Z182 76)⟩,⟨Z969,(R (R Z5191 u84 84) u127 127),Z969,Z969⟩,⟨(R u35 (R Z1791 u3 3) 35),Z5687,(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨Z2826,(R (R Z6432 u40 40) u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u1 Z389 1),Z4556,(R (R Z7474 u40 40) u104 104),(R u1 Z389 1)⟩,⟨Z1187,(R (R Z5351 u96 96) u127 127),Z1187,Z1187⟩,⟨(R u57 Z2089 57),(R Z5814 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),(R (R (R Z6674 u40 40) u104 104) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z4987 u96 96),(R (R Z7639 u85 85) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1374,(R Z5486 u124 124),Z1374,Z1374⟩,⟨Z2346,Z6046,Z2346,Z2346⟩,⟨Z3390,(R Z6852 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),(R Z5097 u84 84),(R Z7791 u108 108),(R u71 Z746 71)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5593 u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2596,Z6232,Z2596,Z2596⟩,⟨Z3594,(R (R Z7028 u40 40) u104 104),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R (R Z7077 u40 40) u104 104),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5126 u84 84) u96 96) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),(R Z5618 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2662 u99 99),Z6296,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨Z292,(R Z4128 u84 84),Z7297,Z292⟩,⟨Z992,(R Z5236 u96 96),Z992,Z992⟩,⟨Z1885,(R Z5748 u124 124),Z1885,Z1885⟩,⟨(R Z2875 u127 127),(R Z6490 u85 85),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4702 u124 124),Z7523,(R u76 Z467 76)⟩,⟨(R u57 Z1248 57),(R Z5406 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,Z5847,Z2180,Z2180⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6721,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z647,(R Z5040 u124 124),Z7695,Z647⟩,⟨Z1401,(R Z5517 u96 96),Z1401,Z1401⟩,⟨Z2427,Z6108,Z2427,Z2427⟩,⟨Z3456,(R (R Z6927 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R (R Z7165 u40 40) u104 104),(R u1 Z36 1)⟩,⟨Z897,(R Z5151 u84 84),Z897,Z897⟩,⟨Z1739,(R Z5638 u96 96),Z1739,Z1739⟩,⟨Z2679,Z6348,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z320 71),(R Z4308 u124 124),Z7364,(R u71 Z320 71)⟩,⟨Z1113,Z5292,Z1113,Z1113⟩,⟨Z1922,(R Z5777 u124 124),Z1922,Z1922⟩,⟨(R u57 Z2947 57),Z6548,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4920 u84 84) u127 127),(R Z7567 u85 85),(R (R Z514 u3 3) u12 12)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5427,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z5871 u124 124) u127 127),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3317,(R (R Z6801 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z684,(R Z5066 u84 84),(R Z7728 u108 108),Z684⟩,⟨Z1479,Z5552,Z1479,Z1479⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R Z6152 u40 40) u104 104),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3521,(R Z6959 u85 85),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,Z7216,(R u65 Z70 65)⟩,⟨(R Z938 u3 3),(R (R Z5176 u84 84) u124 124),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1759,Z5666,Z1759,Z1759⟩,⟨Z2719,Z6400,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z337 7),(R Z4444 u96 96),(R (R (R Z7429 u40 40) u85 85) u104 104),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R Z5327 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u35 (R u7 Z1990 7) 35),Z5798,(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R u121 Z2963 121),Z6596,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4964 u124 124),(R Z7601 u108 108),(R u76 Z575 76)⟩,⟨Z1349,Z5447,Z1349,Z1349⟩,⟨(R (R Z2316 u46 46) u61 61),Z5996,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3355,Z6833,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),(R Z5084 u84 84),Z7767,(R u7 Z716 7)⟩,⟨Z1557,(R Z5580 u127 127),Z1557,Z1557⟩,⟨(R u121 Z2550 121),Z6200,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3568,(R (R Z6996 u40 40) u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3858,Z7259,(R u7 (R u1 Z195 1) 7)⟩,⟨Z974,Z5201,Z974,Z974⟩,⟨(R u35 Z1822 35),Z5695,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2833,Z6444,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z415 65),(R Z4582 u124 124),(R (R Z7482 u40 40) u104 104),(R u65 Z415 65)⟩,⟨Z1199,(R Z5361 u124 124),Z1199,Z1199⟩,⟨(R u121 Z2115 121),(R Z5821 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),(R (R Z6682 u40 40) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z606,Z4996,(R (R (R Z7647 u40 40) u85 85) u104 104),Z606⟩,⟨Z1381,(R Z5497 u124 124),Z1381,Z1381⟩,⟨(R u126 Z2382 126),(R Z6056 u85 85),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3417,(R (R Z6875 u40 40) u104 104),Z3417,Z3417⟩⟩,⟨⟨Z754,(R Z5105 u84 84),(R (R (R Z7808 u40 40) u104 104) u108 108),Z754⟩,⟨(R Z1605 u127 127),(R Z5598 u96 96),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2611 u118 118),Z6242,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3610,(R Z7032 u108 108),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,Z7119,(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R Z5132 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1706 u99 99),(R (R Z5623 u96 96) u124 124),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2666,Z6310,Z2666,Z2666⟩⟩,⟨⟨Z296,(R Z4152 u84 84),(R Z7303 u108 108),Z296⟩,⟨Z1044,(R Z5240 u96 96),Z1044,Z1044⟩,⟨Z1898,Z5755,Z1898,Z1898⟩,⟨Z2885,Z6504,Z2885,Z2885⟩⟩,⟨⟨Z476,(R (R Z4730 u124 124) u127 127),Z7528,Z476⟩,⟨(R u121 Z1271 121),(R Z5414 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2187,Z5854,Z2187,Z2187⟩,⟨Z3231,Z6738,Z3231,Z3231⟩⟩,⟨⟨Z652,(R Z5049 u124 124),(R Z7701 u108 108),Z652⟩,⟨Z1409,Z5523,Z1409,Z1409⟩,⟨Z2432,Z6116,Z2432,Z2432⟩,⟨Z3472,Z6936,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3753,Z7177,(R u1 Z40 1)⟩,⟨Z909,(R (R Z5156 u84 84) u127 127),Z909,Z909⟩,⟨Z1744,(R Z5643 u96 96),Z1744,Z1744⟩,⟨Z2683,(R Z6356 u85 85),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z325 71),(R Z4364 u124 124),(R (R Z7372 u40 40) u104 104),(R u71 Z325 71)⟩,⟨(R (R Z1124 u85 85) u118 118),Z5304,(R (R Z1124 u85 85) u118 118),(R (R Z1124 u85 85) u118 118)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5782 u127 127),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z6558,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4924 u96 96),Z7582,(R Z519 u3 3)⟩,⟨Z1325,(R Z5432 u96 96),Z1325,Z1325⟩,⟨Z2244,Z5964,Z2244,Z2244⟩,⟨Z3321,Z6808,Z3321,Z3321⟩⟩,⟨⟨Z692,(R (R Z5071 u84 84) u124 124),Z7735,Z692⟩,⟨(R Z1497 u85 85),Z5559,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z6168,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,⟨Z3527,(R Z6967 u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3803,(R (R (R Z7233 u40 40) u85 85) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z943 u3 3),(R (R Z5182 u84 84) u127 127),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1763,Z5672,Z1763,Z1763⟩,⟨(R (R Z2743 u54 54) u61 61),Z6408,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4462 u96 96) u124 124),Z7441,(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),(R Z5343 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u35 (R u7 Z1996 7) 35),Z5802,(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6620,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4977 u124 124),(R (R Z7618 u40 40) u104 104),(R u76 Z583 76)⟩,⟨Z1363,(R Z5463 u127 127),Z1363,Z1363⟩,⟨Z2325,(R (R Z6012 u40 40) u104 104),Z2325,Z2325⟩,⟨Z3375,Z6838,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),(R Z5088 u84 84),Z7774,(R u7 Z723 7)⟩,⟨Z1569,(R Z5585 u127 127),Z1569,Z1569⟩,⟨Z2576,(R (R Z6214 u40 40) u104 104),Z2576,Z2576⟩,⟨Z3574,Z7003,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3863,(R (R Z7267 u40 40) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z978,Z5208,Z978,Z978⟩,⟨Z1832,(R Z5701 u127 127),Z1832,Z1832⟩,⟨Z2840,(R Z6454 u85 85),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z424 65),Z4595,Z7491,(R u65 Z424 65)⟩,⟨Z1206,Z5375,Z1206,Z1206⟩,⟨(R u121 Z2123 121),(R Z5831 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3089 64),(R Z6692 u108 108),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z620,(R Z5011 u127 127),(R (R Z7656 u85 85) u108 108),Z620⟩,⟨Z1387,(R Z5502 u127 127),Z1387,Z1387⟩,⟨(R u126 Z2390 126),Z6068,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,Z6891,Z3425,Z3425⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5114 u84 84) u127 127),(R Z7812 u108 108),(R Z780 u12 12)⟩,⟨Z1614,(R Z5605 u96 96),Z1614,Z1614⟩,⟨(R u35 Z2623 35),Z6256,(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3619,Z7054,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,Z7131,(R u65 Z27 65)⟩,⟨Z864,(R (R Z5137 u84 84) u127 127),Z864,Z864⟩,⟨Z1723,(R Z5629 u96 96),Z1723,Z1723⟩,⟨Z2670,Z6320,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z304 7),(R Z4168 u84 84),(R Z7334 u85 85),(R u7 Z304 7)⟩,⟨Z1076,(R (R Z5246 u96 96) u127 127),Z1076,Z1076⟩,⟨Z1903,(R Z5760 u127 127),Z1903,Z1903⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z6518 u108 108),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4906 u84 84),(R Z7535 u108 108),(R u76 Z480 76)⟩,⟨(R u121 Z1279 121),Z5419,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,(R Z5860 u124 124),Z2196,Z2196⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6764,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z663,(R (R Z5056 u124 124) u127 127),(R (R Z7707 u40 40) u104 104),Z663⟩,⟨(R u76 Z1423 76),(R Z5530 u124 124),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2449,(R Z6124 u85 85),Z2449,Z2449⟩,⟨Z3500,(R Z6942 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3775,Z7193,(R u65 Z62 65)⟩,⟨(R Z913 u84 84),(R Z5162 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1751,(R (R Z5648 u96 96) u124 124),Z1751,Z1751⟩,⟨Z2693,Z6372,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z329 71),Z4390,(R (R Z7389 u40 40) u104 104),(R u71 Z329 71)⟩,⟨(R Z1128 u118 118),(R (R Z5312 u124 124) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1959,(R Z5786 u124 124),Z1959,Z1959⟩,⟨(R u121 Z2955 121),Z6568,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4935 u124 124),Z7588,(R u76 Z525 76)⟩,⟨Z1336,(R Z5436 u96 96),Z1336,Z1336⟩,⟨Z2250,Z5976,Z2250,Z2250⟩,⟨Z3327,Z6816,Z3327,Z3327⟩⟩,⟨⟨Z701,(R Z5076 u84 84),(R (R Z7754 u40 40) u104 104),Z701⟩,⟨(R u126 Z1535 126),(R Z5564 u124 124),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2518 57),Z6178,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3545,(R (R Z6978 u85 85) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z3823,(R (R Z7243 u40 40) u104 104),(R (R Z163 u3 3) u12 12)⟩,⟨(R Z964 u84 84),(R (R Z5186 u84 84) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u35 (R Z1787 u3 3) 35),(R Z5679 u127 127),(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨(R (R Z2767 u85 85) u118 118),Z6416,(R (R Z2767 u85 85) u118 118),(R (R Z2767 u85 85) u118 118)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4468 u96 96) u127 127),(R (R Z7456 u40 40) u104 104),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R Z5347 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),(R Z5809 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),(R Z6660 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4982 u96 96),(R Z7629 u108 108),(R u76 Z593 76)⟩,⟨Z1369,Z5474,Z1369,Z1369⟩,⟨Z2336,Z6032,Z2336,Z2336⟩,⟨Z3384,(R Z6844 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z739 71),(R Z5093 u84 84),(R (R (R Z7787 u40 40) u104 104) u108 108),(R u71 Z739 71)⟩,⟨Z1579,(R Z5589 u96 96),Z1579,Z1579⟩,⟨(R (R Z2585 u54 54) u58 58),Z6222,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3583,Z7014,Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z267,Z3875,(R (R Z7284 u40 40) u104 104),Z267⟩,⟨Z982,(R Z5221 u127 127),Z982,Z982⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R Z5715 u124 124),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨Z2852,(R Z6472 u85 85),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z431 65),(R Z4614 u124 124),(R Z7503 u85 85),(R u65 Z431 65)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5385,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2131,(R Z5836 u127 127),Z2131,Z2131⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6704,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z626,(R Z5019 u124 124),(R (R (R (R Z7678 u40 40) u85 85) u104 104) u108 108),Z626⟩,⟨Z1391,(R (R Z5508 u124 124) u127 127),Z1391,Z1391⟩,⟨Z2401,(R (R Z6084 u40 40) u104 104),Z2401,Z2401⟩,⟨Z3441,Z6906,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5118 u84 84) u96 96),(R (R Z7836 u40 40) u104 104),(R u76 Z791 76)⟩,⟨(R u64 Z1625 64),(R Z5609 u96 96),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2643,Z6272,Z2643,Z2643⟩,⟨Z3641,Z7060,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39870 ok39870)
