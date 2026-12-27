import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s16113 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150593983432754987092) (lf 155653) (lf 155653)) (lf 97318390243469) (lf 53332690001999) (lf 1105992)) (node (node (lf 81000834017446539126980612) (lf 7453232278088559411208) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1515577) (lf 15772442795) (lf 963869282075574312)) (node (node (lf 14295408773) (lf 10066591766) (lf 14295408773) (lf 14295408773)) (lf 1026932878448541828) (lf 3178765) (lf 8412724198492798189612)) (node (node (lf 8338730055520019054755) (lf 118759604551736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14698569875) (lf 3490133) (lf 1116994970222919738))) (node (node (node (lf 1335435) (lf 9150639020528540401750) (lf 1335435) (lf 1335435)) (lf 1450033) (lf 1843422) (lf 1080989264223535204)) (node (node (lf 1433745) (lf 6789068428839538032652) (lf 1433745) (lf 1433745)) (lf 16711622837) (lf 1080995317913796782) (lf 116553870278696)) (node (node (lf 14563844233) (lf 101165404979226) (lf 14563844233) (lf 14563844233)) (lf 1035945575865442438) (lf 3178785) (lf 1026919677798449204)) (node (lf 1026919682631049348) (lf 52232775721031) (lf 3457383) (lf 963886874261880904))) (node (node (node (lf 10000375941) (lf 131956428636256) (lf 10000375941) (lf 10000375941)) (lf 12550856883) (lf 195719848296484) (lf 9150359765465805717532)) (node (node (lf 2214731785) (lf 91268860657676) (lf 2214731785) (lf 2214731785)) (lf 12819325103) (lf 1728691) (lf 14630469672)) (node (node (lf 8043618171440365453450) (lf 107763145932836) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 8634058124478159274122) (lf 3375413) (lf 8412724202890844700724)) (node (lf 31339370061863) (lf 66526426882133) (lf 3187075) (lf 15435874376))) (node (node (node (lf 9740061023700435124228) (lf 666607513789169672) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 99517749035156) (lf 15503777959) (lf 8855446047466539712540)) (node (node (lf 14161207443) (lf 891794094777696276) (lf 14161207443) (lf 14161207443)) (lf 15235326147) (lf 1693419988264353848) (lf 9150404810258172526636)) (node (node (lf 14966579355) (lf 101166478721066) (lf 14966579355) (lf 14966579355)) (lf 14966972619) (lf 3547567) (lf 9150539923744552026166)) (node (lf 8633859947400709554314) (lf 16711950553) (lf 126452897726504) (lf 9150611993433217990732)))) (node (node (node (node (lf 286739) (lf 125358553464916) (lf 286739) (lf 286739)) (lf 3288719399) (lf 123710025162959) (lf 1008922874092453972)) (node (node (lf 112711552966797) (lf 96766150443016) (lf 112711552966797) (lf 112711552966797)) (lf 66524279119913) (lf 1925349) (lf 1080962874132037672)) (node (node (lf 1237015) (lf 91269531746326) (lf 1237015) (lf 1237015)) (lf 47833655337027) (lf 3211535) (lf 125355869110316)) (node (node (lf 55528894308389) (lf 8781650079365475319864) (lf 55528894308389) (lf 55528894308389)) (lf 48933972254741) (lf 3440987) (lf 9150539925943575281722))) (node (node (node (lf 1597603) (lf 123159932829786) (lf 1597603) (lf 1597603)) (lf 11879686289) (lf 7181492323) (lf 16107233392)) (node (node (lf 1695883) (lf 6789095450437302304780) (lf 1695883) (lf 1695883)) (lf 1414164371814629402) (lf 974947) (lf 1026932871938015272)) (node (node (lf 118759605059732) (lf 11811553312) (lf 118759605059732) (lf 118759605059732)) (lf 1477229061188665412) (lf 3195173) (lf 8412634130898297126964)) (node (lf 56628540153895) (lf 103367511405016791359471638) (lf 3285391) (lf 1117009263874179144))) (node (node (node (lf 13221666949) (lf 131956697071716) (lf 13221666949) (lf 13221666949)) (lf 12550824083) (lf 1876165) (lf 98966515908636)) (node (node (lf 11879456909) (lf 107761535320076) (lf 11879456909) (lf 11879456909)) (lf 860289795624386718) (lf 8121147479) (lf 1117018059967332392)) (node (node (lf 18143888236557) (lf 101166210285606) (lf 18143888236557) (lf 18143888236557)) (lf 1495237412451287052) (lf 3506485) (lf 8855473082258443518004)) (node (lf 26940786647049) (lf 53332287332425) (lf 9060024331) (lf 16107044936))) (node (node (node (lf 106507) (lf 81372987424776) (lf 106507) (lf 106507)) (lf 34638307581975) (lf 16712081639) (lf 126454307012636)) (node (node (lf 46732801187861) (lf 6789140490831622602772) (lf 46732801187861) (lf 46732801187861)) (lf 14161633475) (lf 991345) (lf 11543314476)) (node (node (lf 10625756950164884652048) (lf 7305766433879904206896) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1071978770998051014) (lf 3457353) (lf 9150566945342316298294)) (node (lf 1417261) (lf 1558297154224275482) (lf 1116987274648551468) (lf 131955086458956)))) (node (node (node (node (lf 1138821) (lf 131955623329876) (lf 1138821) (lf 1138821)) (lf 11879702695) (lf 1008928926708973726) (lf 1008923973335646294)) (node (node (lf 7527046286980976582794) (lf 7453367386077380771848) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 12416639157) (lf 1974477) (lf 1008906378532012072)) (node (node (lf 10256777044239291965446) (lf 108861718052886) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 56630687899719) (lf 3227925) (lf 131952938975276)) (node (node (lf 99517413499043) (lf 111063962566726) (lf 99517413499043) (lf 99517413499043)) (lf 1531272257522401300) (lf 3375461) (lf 123157785346106))) (node (node (node (lf 2483101701) (lf 128657491050586) (lf 2483101701) (lf 2483101701)) (lf 1466419) (lf 15772475619) (lf 810733698323644444)) (node (node (lf 1433759) (lf 7969687071156861091852) (lf 1433759) (lf 1433759)) (lf 105015911211163) (lf 811059) (lf 1008922871206674472)) (node (node (lf 1269787) (lf 6494001601647080685604) (lf 1269787) (lf 1269787)) (lf 99739700883462732043010058) (lf 3309863) (lf 8412670159695316156468)) (node (lf 88859811084653856798556166) (lf 118211661586583) (lf 3424627) (lf 14362001480))) (node (node (node (lf 73735) (lf 131957099724906) (lf 73735) (lf 73735)) (lf 1387139475112869908) (lf 13208400242012121219142) (lf 1116978477548503068)) (node (node (lf 1812127763) (lf 693635708623208468) (lf 1812127763) (lf 1812127763)) (lf 12752191664) (lf 7986667575) (lf 15704342568)) (node (node (lf 86321998758028) (lf 8191237165519779430438) (lf 86321998758028) (lf 86321998758028)) (lf 13758980237) (lf 3178809) (lf 136351522422836)) (node (lf 10920688686960707141640) (lf 123709622509781) (lf 98965106622504) (lf 116561923440716))) (node (node (node (lf 1155211) (lf 747672307484590088) (lf 1155211) (lf 1155211)) (lf 105015642841239) (lf 16108011748) (lf 131951865233436)) (node (node (lf 10537312403) (lf 91269397528596) (lf 10537312403) (lf 10537312403)) (lf 55530505183301) (lf 3195139) (lf 8412670155297269645356)) (node (node (lf 11208532131) (lf 104465953177656) (lf 11208532131) (lf 11208532131)) (lf 6107619411) (lf 3440973) (lf 123157516910646)) (node (lf 1351106279510458404) (lf 120410684874907) (lf 12080701492) (lf 9150548947436481200212)))) (node (node (node (node (lf 1204359) (lf 123159664394326) (lf 1204359) (lf 1204359)) (lf 12819226795) (lf 1843297) (lf 14630871130)) (node (node (lf 81605370723245044590002182) (lf 118756383326216) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 16711622839) (lf 1679533) (lf 963872580610506792)) (node (node (lf 14563860629) (lf 882790193923620890) (lf 14563860629) (lf 14563860629)) (lf 127008023044291) (lf 3211543) (lf 100067638165556)) (node (node (lf 1026919682631049378) (lf 122060286967896) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 972894631594852500) (lf 3506533) (lf 131953878499386))) (node (node (node (lf 9463472261) (lf 125359358771296) (lf 9463472261) (lf 9463472261)) (lf 12282405043) (lf 195719848542276) (lf 1116978477548240924)) (node (node (lf 1187857) (lf 9395503116) (lf 1187857) (lf 1187857)) (lf 102816283967642) (lf 2023635) (lf 14227767336)) (node (node (lf 120409073885339) (lf 96768029491236) (lf 120409073885339) (lf 120409073885339)) (lf 129207314768067) (lf 3375405) (lf 9150548929844295155764)) (node (lf 8486322024707295297670) (lf 9076798002144061472918) (lf 3375481) (lf 15033172040))) (node (node (node (lf 1122439) (lf 5682227753418909384712) (lf 1122439) (lf 1122439)) (lf 99517816152213) (lf 15504007335) (lf 116558702215196)) (node (node (lf 12013707411) (lf 84672327663636) (lf 12013707411) (lf 12013707411)) (lf 5033746499) (lf 16577781943) (lf 8264952087519248678956)) (node (node (lf 2214846487) (lf 8191264187117543702566) (lf 2214846487) (lf 2214846487)) (lf 5302214727) (lf 3359035) (lf 8412634131997808754742)) (node (lf 129205167038635) (lf 15101272279) (lf 117656804573224) (lf 119860458373196))) (node (node (node (lf 1155085) (lf 90169080578056) (lf 1155085) (lf 1155085)) (lf 9076653869361651925142) (lf 1925227) (lf 11543085096)) (node (node (lf 10537312389) (lf 101165002326036) (lf 10537312389) (lf 10537312389)) (lf 125908377182403) (lf 3211529) (lf 9150548925446248644652)) (node (node (lf 12013854883) (lf 7969885253729721565240) (lf 12013854883) (lf 12013854883)) (lf 14295916691) (lf 3375445) (lf 9150639002936354357302)) (node (lf 97318390292645) (lf 120410617757850) (lf 12214919222) (lf 8412724220483030745172))))) (node (node (node (node (node (lf 286725) (lf 123159530176596) (lf 286725) (lf 286725)) (lf 11879686309) (lf 123710025195735) (lf 1138760)) (node (node (lf 112710479126669) (lf 91268592222216) (lf 112710479126669) (lf 112710479126669)) (lf 31339772813353) (lf 15772246187) (lf 1008905279020367912)) (node (node (lf 14295670933) (lf 90170020102166) (lf 14295670933) (lf 14295670933)) (lf 1026937276495052932) (lf 3195149) (lf 8855446056262632734764)) (node (node (lf 1351717) (lf 122058139484216) (lf 1351717) (lf 1351717)) (lf 8043744303020015894674) (lf 3539285) (lf 12482838586))) (node (node (node (lf 1597579) (lf 128657222615126) (lf 1597579) (lf 1597579)) (lf 62125695672361) (lf 1843416) (lf 1117018060974129252)) (node (node (lf 1695889) (lf 7305577262904345001996) (lf 1695889) (lf 1695889)) (lf 2039993) (lf 1080995317913600174) (lf 125351037042728)) (node (node (lf 14564139157) (lf 108861986488346) (lf 14564139157) (lf 14564139157)) (lf 40136939708425) (lf 3211553) (lf 1116991671688036404)) (node (lf 1368103) (lf 52232775720983) (lf 3359083) (lf 1008922871206674504))) (node (node (node (lf 11074117765) (lf 136354475212896) (lf 11074117765) (lf 11074117765)) (lf 12282388643) (lf 1876195) (lf 94568469331996)) (node (node (lf 3288473609) (lf 96766418878476) (lf 3288473609) (lf 3288473609)) (lf 12819325087) (lf 135255098540210) (lf 1026943867054456872)) (node (node (lf 8043618172539877081226) (lf 108862657576996) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1679437) (lf 3391797) (lf 123157382692916)) (node (lf 26940786663433) (lf 53332287348809) (lf 3219847) (lf 1080992560946430024))) (node (node (node (lf 9740205138888510980100) (lf 6051198663690790535176) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 101167217803412) (lf 9076870067985174806694) (lf 9150593952646429409308)) (node (node (lf 12013756563) (lf 9932374036) (lf 12013756563) (lf 12013756563)) (lf 13624729795) (lf 16712130777) (lf 100067101294636)) (node (node (lf 12819095703) (lf 8191183124523274141738) (lf 12819095703) (lf 12819095703)) (lf 14966972615) (lf 3162439) (lf 116560447045686)) (node (lf 8633913991695816810634) (lf 1117015867454570708) (lf 136348502523944) (lf 125358016593996)))) (node (node (node (node (lf 548883) (lf 126458065109076) (lf 548883) (lf 548883)) (lf 3154468903) (lf 122610245099727) (lf 1080980468130512980)) (node (node (lf 6346382602072256233604) (lf 101164197019656) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1405189058262908980) (lf 1925325) (lf 1116991671687872552)) (node (node (lf 47832447049751) (lf 96767089967126) (lf 47832447049751) (lf 47832447049751)) (lf 56629748359235) (lf 3244303) (lf 126455380754476)) (node (node (lf 55528894341157) (lf 108864402407486) (lf 55528894341157) (lf 55528894341157)) (lf 1531272257522516036) (lf 3473755) (lf 116560715481146))) (node (node (node (lf 7158066364012550996100) (lf 125358956118106) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 16174686381) (lf 15504023779) (lf 16644104312)) (node (node (lf 1302663) (lf 7231817308207136849932) (lf 1302663) (lf 1302663)) (lf 1414162721943142426) (lf 974931) (lf 1117004865827602472)) (node (node (lf 972878684649324680) (lf 12348489760) (lf 972878684649324680) (lf 972878684649324680)) (lf 12101460469257547055112) (lf 3309861) (lf 9150503893848021368884)) (node (lf 30239724199971) (lf 122610110882003) (lf 3482023) (lf 14227767368))) (node (node (node (lf 13221798021) (lf 136354743648356) (lf 13221798021) (lf 13221798021)) (lf 6863008549520194945170) (lf 1876133) (lf 9150404801462079504412)) (node (node (lf 11879456905) (lf 108861046964236) (lf 11879456905) (lf 11879456905)) (lf 12819308721) (lf 8121147447) (lf 15301640232)) (node (node (lf 15944730714125) (lf 7305793449980110340134) (lf 15944730714125) (lf 15944730714125)) (lf 182524098150412) (lf 3522869) (lf 126455917625396)) (node (lf 31338833158153) (lf 66526963769429) (lf 819740903416971292) (lf 16643981384))) (node (node (node (lf 221195) (lf 82472499068936) (lf 221195) (lf 221195)) (lf 93696104730989123407855654) (lf 16712081637) (lf 9150638988642703196188)) (node (node (lf 10182836931262867980292) (lf 7231862348601457147924) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 15235375299) (lf 991329) (lf 8412634126500250615852)) (node (node (lf 1297089471455674384) (lf 107763951239216) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 1728595) (lf 3490121) (lf 119858981978166)) (node (lf 26941055131685) (lf 1558295504352788506) (lf 11543830572) (lf 136353133035596)))) (node (node (node (node (lf 1204357) (lf 136353669906516) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 1008928926708908190) (lf 1117010364392734806)) (node (node (lf 7527046286980775231620) (lf 107761266884616) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 12416639157) (lf 1974445) (lf 1026920777309929512)) (node (node (lf 14429905047) (lf 118757322850326) (lf 14429905047) (lf 14429905047)) (lf 98531217785703672605851654) (lf 3277077) (lf 136350985551916)) (node (node (lf 125906229436579) (lf 118760544075846) (lf 125906229436579) (lf 125906229436579)) (lf 119311307415701) (lf 3391845) (lf 8855464078357723643962))) (node (node (node (lf 4630585349) (lf 131956025983066) (lf 4630585349) (lf 4630585349)) (lf 3691421747) (lf 15504007363) (lf 963856087935942684)) (node (node (lf 1695903) (lf 828739301008474124) (lf 1695903) (lf 1695903)) (lf 104466155454634) (lf 679987) (lf 1026937269984591912)) (node (node (lf 50031738724379) (lf 7231871364596804927524) (lf 50031738724379) (lf 50031738724379)) (lf 99740291233317385788735498) (lf 3408169) (lf 9150539922645040398388)) (node (lf 127005875298467) (lf 8191327264458147414166) (lf 3506547) (lf 14630469704))) (node (node (node (lf 188423) (lf 136355146301546) (lf 188423) (lf 188423)) (lf 11363446580124630417428) (lf 13208400238163494748198) (lf 10469572636)) (node (node (lf 3422740499) (lf 6789095454835348815892) (lf 3422740499) (lf 3422740499)) (lf 1507504) (lf 16712130791) (lf 16107044904)) (node (node (lf 10537353364) (lf 108862791794726) (lf 10537353364) (lf 10537353364)) (lf 13758931085) (lf 3227961) (lf 9150422830154240180278)) (node (lf 1400875) (lf 136903762043093) (lf 100064618266664) (lf 8412679180088710447180))) (node (node (node (lf 1269899) (lf 9127067656) (lf 1269899) (lf 1269899)) (lf 105015642742935) (lf 16644882660) (lf 136349911810076)) (node (node (lf 12147925139) (lf 7231889370199221420052) (lf 12147925139) (lf 12147925139)) (lf 55531042054213) (lf 3227907) (lf 9150539918246993887276)) (node (node (lf 11476967587) (lf 107764488110136) (lf 11476967587) (lf 11476967587)) (lf 14430150867) (lf 3457357) (lf 8855464076158700388406)) (node (lf 1351106279510458380) (lf 122060489244874) (lf 12080734260) (lf 117661971955796)))) (node (node (node (node (lf 1335431) (lf 8855464093750886432854) (lf 1335431) (lf 1335431)) (lf 16040452267) (lf 53332690018337) (lf 1026943869671735392)) (node (node (lf 1187979) (lf 122054918258696) (lf 1187979) (lf 1187979)) (lf 16711622839) (lf 1080992568731861164) (lf 1116994970222805032)) (node (node (lf 12416376969) (lf 891797393312579610) (lf 12416376969) (lf 12416376969)) (lf 963883583311200390) (lf 3227927) (lf 102266661453876)) (node (lf 1026915284114751620) (lf 117112082825364) (lf 3539301) (lf 136351925076026))) (node (node (node (lf 10000343173) (lf 126458870415456) (lf 10000343173) (lf 10000343173)) (lf 12550840499) (lf 195719848542244) (lf 10469310492)) (node (node (lf 1140957193) (lf 6789140486433576091660) (lf 1140957193) (lf 1140957193)) (lf 1564735) (lf 2023603) (lf 1080981565829988392)) (node (node (lf 6862900449933387776138) (lf 7231952429390097743908) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 8634004080183119200394) (lf 3440941) (lf 117659824472116)) (node (lf 26940786663461) (lf 1777753) (lf 3408249) (lf 1053967664244621384))) (node (node (node (lf 1237127) (lf 630578716770140168) (lf 1237127) (lf 1237127)) (lf 101716973625493) (lf 16040911047) (lf 8265105201110486532124)) (node (node (lf 14161191059) (lf 7969687075554907602964) (lf 14161191059) (lf 14161191059)) (lf 13356277955) (lf 16577650871) (lf 9150395803058917769260)) (node (node (lf 6375596055) (lf 118758396592166) (lf 6375596055) (lf 6375596055)) (lf 6375989323) (lf 3440955) (lf 9150503894947532996662)) (node (lf 102816082649251) (lf 16711885015) (lf 123154362794024) (lf 8412724216084984234060))) (node (node (node (lf 42334217805837) (lf 8191093033839028895752) (lf 42334217805837) (lf 42334217805837)) (lf 9076626847213796245654) (lf 61030076604459) (lf 98960878764072)) (node (node (lf 12147990677) (lf 107762072190996) (lf 12147990677) (lf 12147990677)) (lf 125908377247941) (lf 3227913) (lf 117659287601196)) (node (node (lf 15235080355) (lf 8781541992974418231352) (lf 15235080355) (lf 15235080355)) (lf 14698602707) (lf 3391829) (lf 128655075131446)) (node (lf 97318390292621) (lf 999919527894007962) (lf 12483354682) (lf 8486511196778003169364))))) (node (node (node (node (node (lf 155659) (lf 8855464092651374805076) (lf 155659) (lf 155659)) (lf 11879686285) (lf 123710025195727) (lf 1117004866834595916)) (node (node (lf 95118293049477) (lf 8781397851398063046664) (lf 95118293049477) (lf 95118293049477)) (lf 66524279136309) (lf 1071985919098699946) (lf 1026919677798285352)) (node (node (lf 117110136348821) (lf 8191093041535610290198) (lf 117110136348821) (lf 117110136348821)) (lf 8412670172895966150788) (lf 3244301) (lf 123156845821996)) (node (node (lf 29140078370853) (lf 130854232637496) (lf 29140078370853) (lf 29140078370853)) (lf 1744981) (lf 3359063) (lf 8633995063081749282874))) (node (node (node (lf 1335443) (lf 131955757547606) (lf 1335443) (lf 1335443)) (lf 11879702701) (lf 6913040483) (lf 1117018061242564708)) (node (node (lf 1302667) (lf 81373255860236) (lf 1302667) (lf 1302667)) (lf 1531963) (lf 1974385) (lf 589864)) (node (node (lf 101165137297544) (lf 11006148640) (lf 101165137297544) (lf 101165137297544)) (lf 48933166964745) (lf 3244321) (lf 12080185396)) (node (lf 30239321546787) (lf 48934106488855) (lf 3441003) (lf 1053958868151468104))) (node (node (node (lf 13221601413) (lf 9150639028225121796196) (lf 13221601413) (lf 13221601413)) (lf 12282388627) (lf 15369789637) (lf 8412526031313100505116)) (node (node (lf 3288604689) (lf 101164465455116) (lf 3288604689) (lf 3288604689)) (lf 12819292335) (lf 2023543) (lf 15033172008)) (node (node (lf 1286173) (lf 118758262374436) (lf 1286173) (lf 1286173)) (lf 42336231399437) (lf 3424565) (lf 9150611980239078457396)) (node (lf 31338833174537) (lf 66526963769431) (lf 3416479) (lf 1117021358502264904))) (node (node (node (lf 9740205152082650513412) (lf 6124985639985762959368) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1499191) (lf 16175128805) (lf 123155772080156)) (node (node (lf 14161240211) (lf 6125057704176870785044) (lf 14161240211) (lf 14161240211)) (lf 14161600707) (lf 16711884985) (lf 8412553061706957799468)) (node (node (lf 14966841503) (lf 108863060230186) (lf 14966841503) (lf 14966841503)) (lf 16040714439) (lf 3211591) (lf 8265105215404137693238)) (node (lf 8633913990596238000266) (lf 1794139) (lf 1105960) (lf 9150639015030982262860)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150639019429028773972) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 4228243495) (lf 1008928926708973774) (lf 1117009264881107028)) (node (node (lf 7526974222789667537028) (lf 8781478916191355863048) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1405189058262908968) (lf 1925293) (lf 12080021544)) (node (node (lf 10256632915856606773254) (lf 101165136543766) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 47834058006599) (lf 3178773) (lf 9150638997438796218412)) (node (node (lf 88255274378863047984037892) (lf 118760409858116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1531272257522515988) (lf 3318163) (lf 9150548933142830039098))) (node (node (node (lf 872488965) (lf 126458467762266) (lf 872488965) (lf 872488965)) (lf 16174686353) (lf 15772459235) (lf 16644137080)) (node (node (lf 1433735) (lf 7305604284502109274124) (lf 1433735) (lf 1433735)) (lf 105015911276715) (lf 974899) (lf 13690830888)) (node (node (lf 118759605059720) (lf 13153894432) (lf 118759605059720) (lf 118759605059720)) (lf 1663051) (lf 3162407) (lf 112162266251316)) (node (lf 56628540203047) (lf 135804653084887) (lf 3359091) (lf 1008923970718318664))) (node (node (node (lf 7231862348606289805445) (lf 128658296356966) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1482805) (lf 15369543845) (lf 100066027552796)) (node (node (lf 1543675923) (lf 122055186694156) (lf 1543675923) (lf 1543675923)) (lf 1556664) (lf 7986798679) (lf 15435874344)) (node (node (lf 18143888187405) (lf 7453367402570055188518) (lf 18143888187405) (lf 18143888187405)) (lf 13758980293) (lf 3359031) (lf 128654940913716)) (node (lf 31339370061833) (lf 66526426865737) (lf 1008892087766876188) (lf 8265096220299510841420))) (node (node (node (lf 352267) (lf 693629111553441800) (lf 352267) (lf 352267)) (lf 93696104730989123407855638) (lf 136355549855972) (lf 128653330300956)) (node (node (lf 10182981046450943836164) (lf 90169885884436) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1613893) (lf 925793) (lf 112161729380396)) (node (node (lf 2617548835) (lf 108863462883376) (lf 2617548835) (lf 2617548835)) (lf 5839167571) (lf 3162443) (lf 8412724203990356328502)) (node (lf 26941055131661) (lf 122610245066907) (lf 1008905281906409524) (lf 8634040113371674230868)))) (node (node (node (node (lf 1335429) (lf 119861129461846) (lf 1335429) (lf 1335429)) (lf 16040468655) (lf 1008928926440472734) (lf 14362402902)) (node (node (lf 385055) (lf 108860778528776) (lf 385055) (lf 385055)) (lf 136901614297269) (lf 1876173) (lf 1116992771199516712)) (node (node (lf 7896026205551422750854) (lf 122055857782806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 98531217821735768159698950) (lf 3293461) (lf 8412535051706494795828)) (node (node (lf 99517413499013) (lf 122059079008326) (lf 99517413499013) (lf 99517413499013)) (lf 118761551708356) (lf 3424613) (lf 9150611983537613340730))) (node (node (node (lf 1409392645) (lf 136354072559706) (lf 1409392645) (lf 1409392645)) (lf 3959857203) (lf 15504007331) (lf 1008892084880736284)) (node (node (lf 1695919) (lf 882782497342226444) (lf 1695919) (lf 1695919)) (lf 104466155454618) (lf 1666396739890462770) (lf 1080980466318344232)) (node (node (lf 102815008792731) (lf 91270471270436) (lf 102815008792731) (lf 102815008792731)) (lf 120410416455883) (lf 3162411) (lf 116560312827956)) (node (lf 819750800901554310) (lf 9076798002144061571222) (lf 3539315) (lf 1053965465221333064))) (node (node (node (lf 319495) (lf 136355548954736) (lf 319495) (lf 319495)) (lf 1387137825643986964) (lf 16040911075) (lf 112160655638556)) (node (node (lf 10134659219) (lf 7231817312605183361044) (lf 10134659219) (lf 10134659219)) (lf 1597507) (lf 16712130775) (lf 16643981352)) (node (node (lf 10537353356) (lf 8191246172719034187814) (lf 10537353356) (lf 10537353356)) (lf 112713499443340) (lf 3277113) (lf 12214403126)) (node (lf 58827831877675) (lf 14564384981) (lf 9060286504) (lf 117661435084876))) (node (node (node (lf 1400971) (lf 6125057697579801018376) (lf 1400971) (lf 1400971)) (lf 7010591510958326464662) (lf 16644964582) (lf 837764092583575592)) (node (node (lf 14295408787) (lf 7231916391796985692180) (lf 14295408787) (lf 14295408787)) (lf 55531042086981) (lf 3260675) (lf 116559775957036)) (node (node (lf 12013838499) (lf 8781532985775163473976) (lf 12013838499) (lf 12013838499)) (lf 14698586323) (lf 3490125) (lf 125356540198966)) (node (lf 1351104630041640972) (lf 122060489244826) (lf 954863185889493046) (lf 9150566961834990714964)))) (node (node (node (node (lf 1597575) (lf 125358687682646) (lf 1597575) (lf 1597575)) (lf 12819226791) (lf 15101313240) (lf 1117015861950873696)) (node (node (lf 1187975) (lf 130851011411976) (lf 1187975) (lf 1187975)) (lf 1515701) (lf 62129856929895) (lf 12482723880)) (node (node (lf 14563860617) (lf 10335027226) (lf 14563860617) (lf 14563860617)) (lf 1035941177349128326) (lf 3293463) (lf 918833285130944564)) (node (lf 1026919682161262724) (lf 118761551593620) (lf 3359079) (lf 1117004865827602504))) (node (node (node (lf 11074084997) (lf 128657893703776) (lf 11074084997) (lf 11074084997)) (lf 12148170915) (lf 1603336999258325028) (lf 6641602571436743295004)) (node (node (lf 2214731789) (lf 7231862344203410636812) (lf 2214731789) (lf 2214731789)) (lf 34638576148511) (lf 1859795) (lf 14362001448)) (node (node (lf 8043492070650799079562) (lf 101166076067876) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 8634058124478226456714) (lf 3457325) (lf 9150566944242804670516)) (node (lf 31338833174565) (lf 53332287348821) (lf 3449251) (lf 1117018059967332424))) (node (node (node (lf 1368199) (lf 76974940848136) (lf 1368199) (lf 1368199)) (lf 101167217918116) (lf 16040911015) (lf 9150548916650155622428)) (node (node (lf 10403111059) (lf 828743699054985236) (lf 10403111059) (lf 10403111059)) (lf 13624713411) (lf 2039929) (lf 98967589650476)) (node (node (lf 10671579287) (lf 122056931524646) (lf 10671579287) (lf 10671579287)) (lf 6375989319) (lf 3473723) (lf 112162400469046)) (node (lf 129205167022243) (lf 15101272277) (lf 123154631229480) (lf 123158993305676))) (node (node (node (lf 80999653353768227677749252) (lf 6272640657369000624136) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 9076653869361651826838) (lf 1630363545429098538) (lf 918833285130780712)) (node (node (lf 14295474325) (lf 108861583835156) (lf 14295474325) (lf 14295474325)) (lf 1026937276964839618) (lf 3260681) (lf 9150566939844758159404)) (node (node (lf 12013887651) (lf 111063023042616) (lf 12013887651) (lf 12013887651)) (lf 14430134467) (lf 3424597) (lf 131953610063926)) (node (lf 11879686315) (lf 1826911) (lf 12483387450) (lf 8634085149367948017748))))) (node (node (node (node (node (lf 286731) (lf 9150611997831264501844) (lf 286731) (lf 286731)) (lf 11611185293) (lf 123710025195679) (lf 13691314252)) (node (node (lf 112710479093893) (lf 93467615510536) (lf 112710479093893) (lf 112710479093893)) (lf 66524279136297) (lf 1974507) (lf 1035926877187244072)) (node (node (lf 7822230220957683957892) (lf 7231871356900223533078) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1026937276964839556) (lf 3162383) (lf 9150611975841031946284)) (node (node (lf 55528357437477) (lf 8781623057767711047736) (lf 55528357437477) (lf 55528357437477)) (lf 48933972369477) (lf 3359067) (lf 8265096210403906191418))) (node (node (node (lf 1597587) (lf 136353804124246) (lf 1597587) (lf 1597587)) (lf 16174686383) (lf 7181475939) (lf 15436144742)) (node (node (lf 1433739) (lf 82472767504396) (lf 1433739) (lf 1433739)) (lf 1414164371814629418) (lf 1974449) (lf 954875276826345512)) (node (node (lf 118757323341960) (lf 11140382752) (lf 118757323341960) (lf 118757323341960)) (lf 48933166948361) (lf 3277089) (lf 7822338320538517733428)) (node (lf 30239724216359) (lf 52232641372183) (lf 3457387) (lf 1080980466318344264))) (node (node (node (lf 11074183301) (lf 128658162139236) (lf 11074183301) (lf 11074183301)) (lf 12550824099) (lf 15369789605) (lf 9150395794262824747036)) (node (node (lf 9731940489) (lf 7305793435686459179020) (lf 9731940489) (lf 9731940489)) (lf 12819292319) (lf 8121147495) (lf 1080989262411497512)) (node (node (lf 18143888236565) (lf 96768163708966) (lf 18143888236565) (lf 18143888236565)) (lf 182524098199620) (lf 3473717) (lf 125356405981236)) (node (lf 31339370061861) (lf 66526426882121) (lf 3383707) (lf 15704342600))) (node (node (node (lf 79174032212100) (lf 6493920521460625080328) (lf 79174032212100) (lf 79174032212100)) (lf 31339772698647) (lf 16711999717) (lf 125354795368476)) (node (node (lf 1220629) (lf 6493992585651732906004) (lf 1220629) (lf 1220629)) (lf 15235342531) (lf 136905708208312) (lf 1116987273641525292)) (node (node (lf 1297054836638056464) (lf 101166881374256) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 16040845519) (lf 3408201) (lf 117659958689846)) (node (lf 8633913991695749628042) (lf 1558297154224275530) (lf 1138728) (lf 128656551526476)))) (node (node (node (node (lf 1106053) (lf 128657088397396) (lf 1106053) (lf 1106053)) (lf 11879702699) (lf 8265145767599913156766) (lf 14228185172)) (node (node (lf 7527046280383705464964) (lf 7305793433487435923464) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1405189058262892584) (lf 1974501) (lf 963870381587218472)) (node (node (lf 10256777031044682629126) (lf 107762206408726) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 56630151028807) (lf 3195157) (lf 128654404042796)) (node (node (lf 88255274414891845003001860) (lf 122058944790596) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1531270608053633044) (lf 3514795) (lf 119859250413626))) (node (node (node (lf 1409359877) (lf 9150639022727563657306) (lf 1409359877) (lf 1409359877)) (lf 1080961229026328720) (lf 15369789635) (lf 774704900767809564)) (node (node (lf 1695879) (lf 84671790792716) (lf 1695879) (lf 1695879)) (lf 105015911276699) (lf 811091) (lf 963886874261880872)) (node (node (lf 118759605043336) (lf 13288128544) (lf 118759605043336) (lf 118759605043336)) (lf 58829979623499) (lf 3227943) (lf 8265096207105371308084)) (node (lf 88858040197222780681601030) (lf 119311441649815) (lf 3391859) (lf 1053959967663112264))) (node (node (node (lf 1105927) (lf 136354877866086) (lf 1105927) (lf 1105927)) (lf 1387139475112869924) (lf 1892455) (lf 102265050841116)) (node (node (lf 1812111379) (lf 82473304375316) (lf 1812111379) (lf 1812111379)) (lf 1556656) (lf 7986798647) (lf 1117021358502264872)) (node (node (lf 1279038238836817932) (lf 107763280150566) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 112713566560397) (lf 3424567) (lf 131953475846196)) (node (lf 10920724719606218145828) (lf 66526963769417) (lf 10470088732) (lf 9150539935839179931724))) (node (node (node (lf 614411) (lf 84671522357256) (lf 614411) (lf 614411)) (lf 105015642841255) (lf 136355549855972) (lf 9150666010240467468316)) (node (node (lf 10182981059645083369476) (lf 6494001592850987663380) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 46734412161093) (lf 3162371) (lf 8265096202707324796972)) (node (node (lf 2886000675) (lf 118759067680816) (lf 2886000675) (lf 2886000675)) (lf 6107603027) (lf 3195211) (lf 9150593966940080570422)) (node (lf 26941055082509) (lf 122610245001371) (lf 1026919680415924276) (lf 8855401042256591503444)))) (node (node (node (node (lf 1597573) (lf 8412724221582542372950) (lf 1597573) (lf 1597573)) (lf 11745452199) (lf 1004422578034032798) (lf 14630838362)) (node (node (lf 647215) (lf 111059801817096) (lf 647215) (lf 647215)) (lf 1515703) (lf 1876141) (lf 12214255656)) (node (node (lf 12416376981) (lf 828746997589868570) (lf 12416376981) (lf 12416376981)) (lf 127007486173379) (lf 3162391) (lf 9150404814656219037748)) (node (node (lf 810742502000967812) (lf 122059347443786) (lf 810742502000967812) (lf 810742502000967812)) (lf 118761551708308) (lf 3457381) (lf 9150639005135377612858))) (node (node (node (lf 4630683653) (lf 8855464099248444571744) (lf 4630683653) (lf 4630683653)) (lf 3959873587) (lf 1876069) (lf 1026906483658653724)) (node (node (lf 7600842271574581133446) (lf 891789696731185164) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 104466155389082) (lf 2023651) (lf 1117009263874179112)) (node (node (lf 102814874558611) (lf 8191102056431446442020) (lf 102814874558611) (lf 102814874558611)) (lf 120410282221763) (lf 3244331) (lf 8855401024664405458996)) (node (lf 1035923583015338118) (lf 9076770979996205891734) (lf 3252619) (lf 1080987063388209224))) (node (node (node (lf 581639) (lf 5460866824533992112136) (lf 581639) (lf 581639)) (lf 1387139475112755220) (lf 15504007367) (lf 9150539909450900865052)) (node (node (lf 10403094675) (lf 7305604288900155785236) (lf 10403094675) (lf 10403094675)) (lf 4765294659) (lf 16712130743) (lf 6862999537914772619308)) (node (node (lf 10537304204) (lf 111061815083046) (lf 10537304204) (lf 10537304204)) (lf 1695823) (lf 3309881) (lf 7822338321638029361206)) (node (lf 90067113590792198824411146) (lf 136904298930391) (lf 116557292929064) (lf 9150566957436944203852))) (node (node (node (lf 1663115) (lf 6493992579054663139336) (lf 1663115) (lf 1663115)) (lf 9076653869361651925158) (lf 16644964580) (lf 1008900880973791272)) (node (node (lf 117108525670547) (lf 96766955749396) (lf 117108525670547) (lf 117108525670547)) (lf 117111747289283) (lf 3178761) (lf 8412679162496524402732)) (node (node (lf 11476983971) (lf 108863999754296) (lf 11476983971) (lf 11476983971)) (lf 14295916739) (lf 3539277) (lf 126456051843126)) (node (lf 1351106279510409228) (lf 122060489179290) (lf 1008906381418037302) (lf 119860995244116)))) (node (node (node (node (lf 1204363) (lf 126458199326806) (lf 1204363) (lf 1204363)) (lf 16040583343) (lf 15101313240) (lf 15033491552)) (node (node (lf 1302673) (lf 5682263784414951669772) (lf 1302673) (lf 1302673)) (lf 16711622837) (lf 1080995317913796814) (lf 112155286896680)) (node (node (lf 14564139159) (lf 972862187813208090) (lf 14564139159) (lf 14564139159)) (lf 1035945575395639430) (lf 3522845) (lf 954862082686779444)) (node (lf 8412526040113556504708) (lf 1761367) (lf 3408231) (lf 13690830920))) (node (node (node (lf 13221568645) (lf 9150666047623862812768) (lf 13221568645) (lf 13221568645)) (lf 12148170899) (lf 1603336999258325028) (lf 8412490002516081475612)) (node (node (lf 3288473613) (lf 90169349013516) (lf 3288473613) (lf 3288473613)) (lf 12819325111) (lf 1859763) (lf 1117012562409111592)) (node (node (lf 8043618172539944263818) (lf 7453367401470543560740) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 8634058123378647646346) (lf 3522861) (lf 119858847760436)) (node (lf 22542605918217) (lf 48934106603593) (lf 3539321) (lf 15301640264))) (node (node (node (lf 1630343) (lf 5682263782215928414216) (lf 1630343) (lf 1630343)) (lf 101167217918100) (lf 16577781959) (lf 8412724189696705167388)) (node (node (lf 12013723795) (lf 882786895388737556) (lf 12013723795) (lf 12013723795)) (lf 14161584323) (lf 8121147481) (lf 8412535047308448284716)) (node (node (lf 12819095707) (lf 7305703380186586021930) (lf 12819095707) (lf 12819095707)) (lf 13893198023) (lf 3522875) (lf 8265096208204882935862)) (node (lf 6862972516324592599178) (lf 16711885013) (lf 125353654517800) (lf 8634103159368411021388))) (node (node (node (lf 81000833945388945089052676) (lf 6494001586253917896712) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 9076653868811560468630) (lf 1630361895557480490) (lf 954862082686615592)) (node (node (lf 12147925125) (lf 118757188632596) (lf 12147925125) (lf 12147925125)) (lf 954875284410613892) (lf 3293449) (lf 119858310889516)) (node (node (lf 15235113123) (lf 8191264197013148352568) (lf 15235113123) (lf 15235113123)) (lf 14698569923) (lf 3473749) (lf 136351656640566)) (node (lf 95119232770189) (lf 53332690034775) (lf 125353654517832) (lf 8855446078252865290324))))))
set_option maxRecDepth 524288 in
private def p16113 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x75e29b81d694d705bc0eb4a698866299e26c84c282bb028c05084a281bb057406e811494cb08441174a6389ae0a542734a618192023a52fc2bf04820aca044c08902ad297610982c894b7109421d4a5986da0ef41c64a5781f6097a52ac10314a70a7412f4a5181ae04ea527c2a309cd0c1e2b685a485fb0bf400b8306949b152c1274a4b88061072524c375072d291e11d82b8948b15ec2c98439095e0e2a521c3750735290614e8262947f0dcc1cc4a3d8b4611fa51dc373072d28e60bd8a0a946f136c0898278946b04e41fa4a3387ba10722aec53d0ab9053e074814e9463048c0a94a2f846a0aaa516c17303c1289e213847e87d70dbc1f54a0384320ac450140078a16001c0d849ff937602dc038815484b7096c023819c88a300cc191805708a2018a4f9c15d01ba04ea4cbc3ed13412646065803f0821171e0cc819b047a097a09fc13b027e03941f945c5932e0d744c842e785ce0b9426145c3847209722e0c2c3016d16f606a811485bf0b7c18145b781d6289c03e45b580fa03ac2d9c5110a0916c64ff81688b5708d415345a9805a01422d3c02906010036289800c8b2b07a4047454d89ea1502170c44d06050b7e17082df0985081e021820706a6023a13ec54d0a8109d613a84bb04f9147603489f2877303fc1dc410d82b20432189c1590a39018603485c480a30144030406580a20192031c05100c50206034808080af015c189407d80d201f218ac057062906c602a81b0821f014c087411180a60442198c06f066101fe034807e866701bc199458f8b7a16c22a7c5bd0a9d15b62de859489e716dc27945538b6e154a288c5b70a21141e2e0850689df170427745618b8215b22afc5610abd152e2b0854a8a7f158429f451f8ac2147a2c0c58f0b0115d62c785748ad7163c2b545a38b56169a2d0c5ab0b4115ce2d585728ad316ac2b445978b56165a27ac5c709e916762e385a28b1b171c2ce45578b1a155a295c58d0a5515562d485548a4f16a429344f18b8613c2294c5c30a5112d62da84b48b5b16cc25a44f58b5a12d2006c4f5001913ce279800c89e313c400644ef89de0032508c0c100a228b24dcc05d142126de03a89b6935701d44dc409380e2024a047c071011d06d602e81b4867701dc19d433f80ee0cfa0dcc05d037106de02e81b683cf01d40f341df80ea077a0f0c07503c1078e03a81e283cb01d40f2431d80be0c7208ac05b02290236038808c811701c4045409180e202424d0c073134104f6039813c827701cc09d414180e6050218fc05f063d0c8602f83208637017c18d42e385c626aa516ca1d00c1289e0f48a269457151c29ec5ab0a7927c606189f0945300e40638410944f09340cb410d819a04324d3c03d134d28960b8819a843701d410d406780b200f40334a1386c6118a4fcc4e9106527ce4fc80808a2716a428944518ac613da0d7c451035e167a2b7ca1302d515962b285c30add0cf603b833c813302644f9810e94470f64211434180ee0d02510c05d042202da4f4c9ff02d5000613480008b8b00b4040453789f614da2d7c0c905a514c620c816a8a3b014408745078a0e02620d7c5c50b5e12d2004c051037e00c403040038246108a000c0510002163429881af0012000c4f4400180a213fc28e800093db003404c89ed09e1287e4eb8a0493f327e404c45098a12026250ec9ff02cd286e27d8504943313ac3dc4a1786e20ffc1f449df80ba277a0ebc06d03ad285602880c102b2059c0868a138a3614924d2c059007626924fdc071019208044fd4a11842206d2507ca0110a5045e08b82cc93bf08444ef4a0d84420b3a2bdc5c50af5282e11a8250941308d41544a0789d22142502c235049d280e0af82c8940313ac41e450f8a1e170c27c45358b8214d2297c5b70a5d27fe29284fb8b6e13ea4f8c055038627c22acc5c70ab127f605982c88a07170c28149e5896a27942c849fb8086022a4fcc5070b821402285c50b013127de1b0841680030184000810c93eb014c086451b8b6e146a4f9c51b0b6e142a28bc5c10a2d27c601780608a5b170429649ef852e0b4a2b1c5c10ac527b62e18508827f01cc09f49eb8592084c16949e9821a018428b85c109ed148e0b380eb0a46279e2e1850e93cb171c2d641a180ea08640f14199833200540d049e3813e028416449e180ba08744efc1710369277606582d293b7005c01481969397032c117414380e6050a0bdc9cb0ab105e60bc817b09852766089827a93af16ec2a1c5c50a85275611c825e93a7135c14c84e693a303ec150454d8b8e1532150c23b0542097a4e7c0fd02a527361b983d501fa0e5a4e5c5c70a81272611d810304bd16c62d884b48afb16f42be49c789ca108a4e2c3e10845270e2bc85878b8e161a4e0c4b50b1216f42d845858b8e16124dfc2b5056e091c0f045458b7a15124dec2a30599089e1168227016d26ee0418154937308640ef49b7842e07824dac3bf13670db41c549b18026009c17f445f856a0ae403a81730432078222bc45708be130a4d7c23b04b926b605480af005526ae02f835f063526a625b84bd0769269e02c89a58196019a208c05900cd0ee6079819100550ece1dc84b90765103620880b30819086e10d81e28b2717142c949a3865e0faa4d0c0e50279267e1bb8379005526761ff837107cd266e1e183110651) (ReplayFast.packedGroup 6 0x1644394005800a016444583a1000a048c4a2408180b60164435400b8b620142002c081000a002c4564005800a1112040c323000a0e8402f83ab11f500161d0801d001e001417f8393060206b40688059089a0f54434805d00b6233c47888ed074e106a002c0050742048c06881ad06ba00141d0805b128a233c0ad808106a62292040c4e50686020405688f6810302ec016805d11e2013c007801b03860824040851d11da07a4226819a835b017c47e80050017048c1d04005874200141c988f8800b0164068805d00b6013c430835d111624344a4815b074e0b8449e892b006206fc060805109ee158c28b81110626001400581ad0629106e0df85d88743034429785db0a9a22541fe850f00b20e8420e841b0c21225602f80591129176e1fe850f00be016c44c898f123624444b683a30bb522661fe850f00ba016c192895b122625bc1d385db8386176220dc41b10e514be297805f132a25dc19289808a9b016444c452f854602b2187c18b04ae096e2e5844081a3096c21180d0810308240b681ef0a3a020418785050a5e06c212dc5db0a9a016412d4999912e0d1442e454d8bb61534176805f0755153606885db02460f742a689728757048c1d540d181a2187a134c2691315263e02f805d12a5176e02f88fd128a03444c7832311f60074007801b0bb623b4226819b09320c022edc05d11e206fc2ed498f928a0c8c19280d100ba016c46788f111f623fc47180c102b20f7417088ed13d200224a2c05910d1034602c841901a221a420c8065131e03444a2899580b2222a4a2c0d100b2048c44c486d897a12dc1db425b8246222a056c0ad013a129c23b8497045d0346068886d024613ac4ca8325064621b4068806500ba006c4c68945089a096a4a2c5e3128a06fc4ad499580ca246c4c7c3cf0c55246e02f8992915b017c47e486d80be23f400e800f00360c8c47d886d060222b454c88ec915b017447881bf115921b602e88f100ca113447681bf10d9034647c805b00b204b4068806507c60e4c222c05f075725dc0c7c32312e5034602e805b003a0064007801b073e0f54430832313062524486892b12e60eb41d580c102b20c0c1708437088a24f42618031001206fc0b684f709f2145c29483130222063c068826504d20934490824b055e25c2170c01d001e0b82456c06510db13ac2f1486180be25da42fc05b00b2039c09245b3829a16ca42dc85b1236052c45b485b829a051c4564859873e10522f0c0af003a178242bc85910c2215c0a4885e90b3216442d814b10d921660a6814710b124560c584408b6701fc2d980ec8bc31244243833a845708ac16945d580b60164092454d803a003c2248302835b002427b81ad0a0d118626b8295152d114602d805902590f6e16b84508767017402c8883126a07244a3428d8a9a093a084c5cb08710196146806502110e964688a5a82130e9405780ab00be016c20a810908250e9605780ab09aa1052146c0651332016c48a805f051a0e944ca428d80b6019402f83b30c2904261bd83b680cb0f6c05780ab00ba10544ae8065015602bc20a84e500be01644c1889b132a07142ea406589ca137405780ab00be017402c801d001e0f7c1ed841508c2260c44d895d132a07142f08303131e00cc191828d02120192230c05d00b6118254cc49903352a5e02e805b047209ea2eac5d9062217522f0c4670bc111864ae898304ce24520b8c46102e12a560bc81b48b7f152c2df84e09527016c02c8126952301740db8021016d2a3e1b984db09852a3617984ab884e10e215ec4ab095a0af2545c29313a92a261788438950f062412985470a92165c2c0843b095e0e32542c2f314892a0e0aa81530082023a526c425087228ee1a385758aea166246ec0450125177627685dc91b7109c469c43b11a329342cd48b187be139a450c1870881227e1eb8a7e8c130f8427345fd85ea16b62d685f78b020e2a2fac8dd11a6052445045ed950e15222e6c43b0b97165c2a3455b846609422abc3d11475153e0c384ff884e10ea1f3c32f07cd01c603b807300e10af61c6826d84a208de2a5858280e30dd41fc401f80e2007c0528115046e0f6c3164237814a007c08a80710c5a0a8c53f411f830e296a08dc0a7013608ba08bc29d059901c60528071023e029c16482cc80e301c4052801f022a2a0c30c4071884601c2084c55709fd01c6052801f022a045c51d8a810bfa01c42e585f5026609b2038c0a5003e045451d810900e201cc11b811b053a2a14099826d09d618242f683cd01d2227c42f85f711a200b405d8063057a27a2136c07100e622c446d4237846e0aec1664237899608dc27585cd02660aa42ad854f04da0a1c2ee491f934e0b4a458c91f029a22c208bc0a5014e0b2408b4a878b020e32542c4eb0b992a0e03b807306f60fe22fbc4cb046e0a14128827d04d917d62fa83cb0bed2a06038807302a929fe26a84e6915f05340a388ae94fb13541ed84e694f708440b846a7808a023a350c6b30d4e0bc4350456582fa05fc261417182e206da199c35905b20c542b2833294f301540b684ee94ef010453ac0c903f6023a539c15f056204ea538c365064105ce10781f902e6077a537c4e90f91143e02d850e94db0dec51a4537884e10fa287c05f07650e26193838900c6143c076409989e213e2029c0530131)) (q (ReplayFast.packedGroup 6 0x13c31441d789d21d3a0d8c74f035b13a43a841ab89da1d3a0d3c4cb0e3106961788a4c831b01541ae416d854622c20b4c0cb14c9059e11d82b2821f03ec545410d854629f2085c161132d034624984870922027406880a30122023c0568017067d034624984870922027419e833b015a005c049409d813a034404740ed867a0cec1ba82dd0735034600a801703c202d419d40c382720fda056c13907ea130415c409d8142028c0f080290675026615882ce812f062c0fa4095827200da046c24104ed02060c4843a80ff0094009819c80fb130413d406f8b7a04ba036c047020d01a617a853680c31334264884e80a70ae40fc845e80a30bd4179869e806f0dd41fa400f886a00aa005c2b9059100260bb89b6800f001c004863d031218fa004c185030e1912003c62f0c6e062c3184005893e02d4250400180b60004003800501020c944894005800e001402d8900800b016c00383a30002001402e8051005e00241a1800b1212229c27280ad00fe0e84485400b80120d4c01b4009818200bc02d809d00ba0074007803712120c042728437089a02b4481890b037e05b400484f90a0614a4005818d0b2a229a028c059000e016c435400b829a002a01bc05b01020c8c487401986de0e2a003c1d7000a0e8c0008007006e01b400c404f89d218aa00cc059003a003c00c8301009e0d4c42e404f801e0074180834306060e14066805d00b200d4027831510e1013e007801d06020d0c02c804f00a621ca00cc0cd00ba0164027801d001e01440348035112e220c439835905b205640a680bd00a60d0c17f838507ba0f7c07680190a1a145c27781ab0219014e01a8069019a056405e805300fd014602c887310ba0144030888880a3056402c889706b201bc02e8883019a013c062820900a202541cf83a70a620274007806507c60bec24b808e80db003c01b801d00da0c040578489067501b61a6803680a71414281851b011a043c04b8309035901460ac80c500a500de000800700a2016403e888904120e8c06880c502b20014066804f11260b5c01b806d012a02340b3835d09e205140a6888702da21741c9887880db0164036806b110e21bc14b8a03059d023628c808d0a11006606680530a0e0e7c2868018812b1494290851b0a0e0236186810e80fb075c1d1806189ca02b2028c05d00b2220a00cc1ef01d9001e0008323000a00bc0eb83a3013a0174061809901820064003894f09ca018402880ad040e0eca030c32300ba253c01780cd015e02ac27b84f90a2e15844f3808d062601f44ae839f06120c341a1834f081e255c1f28330800f0304191804f000e0184272810b012a02b44b5410b801205a204ac02f019a13e44f3835300f9001e0ac80c1019a27c40e1820909ee13ec28b852d06260c44186800680c305640608323019a013c2728061015a25ac4f881c3041213dc27d85c90a16145c186831280c302741034019864600bc066805d012a018446488c10032139428984fd015a27c446140618646033402e810b00c2253a085c14d00d2030401780cd009e003c00d810b00a2069428c850313ce16da0d2c159018200bc066810d0626069c0d28309061a27b204ac0cd012a030405780ab00ba230445f800909ee145c046831310b2233204ac4e5018200bc066814d012a06c402884f709f2145c4f3831301da0e7c0f7c38507c506c605683b2812b1394060802f019a013c04a810b13e205a60568938821705340ac80c114390256034809481330c8c01780cd00ba013c4968927021622e403480bb00c2249404ac16d012a0024184809880c302ec017801d001e006c22680190602066c288834303d21414030410b813a042c103892482170174493802f037e05b41a98168812b05b40df80690176002427b85170a5a29e4087830b012a06c2061c3e107b20f7419180c300ba0a5c14e810b015a25ac4a382e1037e24e2085c02f0ba6175c2ec85d1021603a450880ad1251030e1ec83dd08320c8c01780cd00ba013c06181ef00a213dc27e82970a4e174c2e485d902160c24186816b09de141c0d5892683df088402e81c307660b844a741d7800a039c54941ad806a01a4066815900fe02f428285010a3613cc28381ab13e905a604e801d001e0c04047807d086e07a428a852b0319056e4c4897f08f6258a077c05b025502360ad83a7021d01f604e801d001e023417f814503ad0066007801b05c211340ce8385049a03ba005c1ef00f90006000805f125d000602f805b000205a400581591221002e44a8005018200bc02f805d00b6254c488896d019a27c40e1820909ee002c28b8419062606b44c985c90031075e1c280ec82d3000444a800500be017402d897712a6244406682cb04d2285200cc159019a0304017804f09ee13e427e85170a0e279c293831301da05a41cf83850832100403283e28003225400280c10156027402f805d00b600640078145029a051c4a989111196248c0ac808b027607a4152800113f607ec4a18965001205b410581d680030064055813b054a016c02f891100ba254c4b6820d13e2070c00084f7131614d45398a6b12c9083602f801904120834105896914e6257a1d1c85f00090e8650d89f080ff053403f4393813a003c0ff808a86bb01b40b784f080ff02f403f4315817a16ca0d6c3a307860f1c032861c81a3) (ReplayFast.packedGroup 6 0x3ae1b0833a813b04e404e83f6801b0034075434786de0cbc1e482ef07160d1c2d9c5730afd16c614b859487d70fac3f5832f10a5165615f82cc8aef0dbc4d145718856299a2b0c803079e1eaa2a6c22303e1034605280d0803b007429ac3610829076e00d818103b602da298c3c1079a1eb2297c073004203da296c20f0a5703241174529826e03da293c6fd142e1be2289c0b5014608ba24fc4c909961d92056c48f089202b41a0439d857e0a5c046439b830a093a1aec365063503460588165137d02b61ef80d0813b02b424a809c867b0b7419f42eb89961dea0cfc4ad11a1034607e839c803b034451980d1033e283c17580d1003a124419f82e906b90bae068801d033f124423583df05d502560c5849e803b034451984f309260254248833f05ba0ba4068839b012a124419f8017091e00a40cf833d0146023c00e884b0fd61424389807b031622fa23fc4d9086a130a196c0c90115007600e80d1146613ca159c0090565078625e84b9065903de15c82b50432078200ec09501a228cc248833f00520cf405a849303c2297c00b848f003a11fc07b83bb09d614743828771031608cc14284cb09ef16fc127447f8922123c19e8493067e00a405a81e1004e02cc09e827d057208c4275851d0e0a1dc4213818b09ed0e8e14282890d250e6e07e839a865b06cc231409581a20cb404a8493091e12441d185130e8a191c39586db084e01ec23f82f10e4511fe23f85048a27034404a85130a12123c24885268a270e8c249848f0922144a0dcc5450ada09540dc843e8a270cb438987eb1096062c03d84270a0a0bc43e543a381a2025428986490a26123c1968747084e1244249872d0dba01ec39282f107462a22289c0d10a26124424780950a4e103a289c0d10922123c289852787ba0baa289c491091e124c196851d084e13ac3ee870500f6062c282851185e21ee2175c375072a292416e8049060106e617680e7073504262e6825681a3124428880d102120cf419f80b50052005c17482eb05ba11a428981b908d6124c0cf8735092611ac40487d10dea1d8c3d5880b0d720bc40c581a9126514863fc86ef023e1ac2289c24109ae130a288c0d108420e82283c1850d6506960d284aa89df0db41d5c2f3151a06962fb859881a31084248848f065a141c23481a50212141c248833f08d2124c0148017091e067c16e80d1065a14441d582690a26062c277851f85ea2502277c4ef01ce03a40ab865487570eac07380e902ae199a283ca0f09260424248848f0a0d1476425851989d620e20d2c8470fce21340d287c68a2f0a0c127451587920bcc1c545138dd21c2c0d286ec8a231d1c396874b034a1c92283c4f3067a0cfc05a8029002e0b740cf81e114be141c38987eb10960bd40c589408a0f13ac41c88290d8a1dc438287dd084e0bd41b788a10466132c4f244f388361d421f1c2f514890eae196883910560c1c086881c869311ac3a341098212203c24984910a22042432c834902120cb41d5842707c6062c279807b0a0a140e17887aa89e712443e843e389261bd21d5c48f10110d260848734829f074c51341098922124c1968511021219b4248874d0692053c28187e6829f124424787df00f6053c17787ba8693124c3874109865a0d2408483ab09e6124c2488511091e0f8c333426d84da0e421f1c34902120eac196807b029e0bbc24787be8757124c24885110caa0d2408480e90922123c24987e30316109c196843b0b22166c2ce854b144e141c1f1420787561662084c493092214441a484930a26145432180e90922123c249832d02121c4c13486e30a2e166c2a582070ab5145e0348277831219e2134c24114be0afc26b8299001209da084c2f5084e04240e982688a2b124424986ec8a27123c249870886930cb424984910a22144c28a85170c920bd403d83490ae215b403481870d19145e248872c8a2b123c3a3451389261b72288c09d015910e617a8438899f08cc26784f48a1f08cc127450d8b96095a285c5ed0ab50fc61f884c28a13103c339450783a6297a282c3490aea10fa281c2f500f6053a280c043012513ee213818b046613de14288d289e7062c17a8a3b00d113c61b6838c89df1f8c1f1818b0a8e165c29b84a185e61e7a24fc1890ced081e1418678829f03a41a485710aee15f428f838f029e0dac09883f4821303a438486ed14be109c17a86e30212081a23fc1870d15111603d8348883713ac3a1409d813a04e40aa440f89d61992200c54b04a90f8e376875d031608cc12a427d84820afc15a426b84d609f42ad43c58b9609521d9c5990b36152c2c0825509660e3a1d5c58107210e8e2ba83488743200c2758812873f062452d439385ea26ca1c2c4d308c503de03b899f072a0e5c16e80f700550d7616e83df07290d4e0a18154869f20442748812869b20441a1c4ed10050d06198884109d2210a198c4ed09d6215218ac83d061b13b442841ab83561d0a00ec01d06190c4e1be802a861b02bc1a0430b8b021662184c3cb079a1eda128c5bb0a8615ec12884b307190c1e4ce89c314b10bee213808085c31b440c4884685b30f141e787a085630dbc1f589c3071509a61348438854b28f42c5406f80de04b20bdca2f02f62812134c30708fd08360748a5884170bcc4da42098636118a103c2850ab507be5038852809f))) (q (q (ReplayFast.packedGroup 6 0x3de07b8307944600720e9c63f0031053e1ac83da81ef0c1c0ed81d301ee214c41a814f0fd50cc6518842281ef0074183813901ed074e18381db0fe220343e78427061a04c409c87f500d20cbc4d185890b16168c51381d314be1d842cc85d10e650c3600e80f781ee0ae40a98155002a29d400182d2860f076c248830583de209c409836d054b0eac3e5427d853e0b320edc9c50039030e1f08a4e803704e415a82c1058614bc00e813901ee26ec00d80b7066a1014061411f85e61e7204ec2f1114101a61b783710fe10076034809d107213ac00e408d80f2055a00ec069003a02744254069803a283c0ed8069011a0904118801d023e0d0438287710922062c14287dd0a2209a6322824e83b701a4183411f811a08ec00e84f280d301a408f41b983160f1429b40d1844e0b4a034c4eb00d227340348427011a090411884c1003a03440dc86e10df21bf426883710b1e16240ed852683730074046823104760904213806909820344134818b0372162441a8331104e2674248832f0fd509a638b873909a21cf41b8858f0b12285c0edc131139d0236046811f803a283a046c08d139a109c08f808d060a09a40ed870484d3007452f827d03a604c41a08819105212441b887dd065e0a944d141db83b6062c1868427023e0234182849f103220a43b8837104d10c3608f8307803a210a0cfc19f0875003e219800e811b00740468a0e82ff0a5c166408d80d2076c08f801d084e0c340bf83a11052137c382830706de062c134808d0ee105fe1868069023e05fc183430d823e0074186834109220d82146c4cb05190c36213806903b6047c09c817f04fa034424f836b051a1dc2183c53110050c160bf830483b7047c2e88742823f13ac08f408d857e136c046411f80d22734183801d03b6297c13e800902620e7426c88270e26213c50b85890ada047c36a41db860e00740ed8529061a1d440988827142e16244298371084e16643bf430d87ca117c15a82b9081a209c3a888530e261dfc161800907fe0dc4213818b0466134408a8937096a24142a58267049d0c1e00e8307106a05fe297813908be03dc15c800902fd0c1e00e8069106a0c161ba80d083b7076c0828a5283b713ac034c01d013a212c00e8843003a01a4389417f82720ae40bf8029056a0b0c536837b08160fe40ed89bb067501a618380ad003a0c14118824109e6283c198818b0efe12443f580690b36152c12782830da90c1618380ad003a13cc507818b068e20d4182877f04fa04c419f87eb061a0faa19fc01d09220cc2182c01d068e20d419880ad09e60c1c119830502621b54141824f0a8212442c383ea860b00741a388350662283c183809d08be03dc00a802909221fac19f83050c790d1e00e8331060e027409c845f01ee005401484910fd60c1428f430d871601a2183c01d07410b8617a806906160062146c233050a13d42dc84e084d308cc142828c811b0a5c046401d821a1844134809d107209a404e84ed103a211c404884909221f8c170801d10560d1c3df42e1908e08ec14f85c904be04e40738307105509a6308810d04d10ace2de854084d30b84134830d13a20acc40c883d10521d0c4018371084e206438287710fba13440c5823313ca01a21b0c63110790c36170826909220c541a68427061a20a41b789d103560a8c169822110321c143b8862f09a2062c119853b096a07dc2a5807904aa039c0ab430d89220d3418a82e1027217dc4dd836b097212f4260852f056a117c15c80f70586074c00481db066a030c1b1836708c616dc29a85a50afa0a8c27385ed02a50b8630882e084ef062c13b42e1821a09a404e89d1061a124400e86470bb20b8421383610bb608cc1de43618ec608cc2e942e18f8e1f9c407882305c20f0c1b043bd884e174c1de87d5068e1ec21dec36f084e13441de861d0b5a0cbc25045d98bb21cd2323c7d90e7e20543b588310fee0bd411984d1077a0db421385ac8ba71fcc3e8832f0c390c3627681ab061a209440887110efa062c119842709a20db42e946458b9614da31fc30b0a6d187626883710c3918f617a832f127d0ace04e849b021a0072046c24105660232318c8290fba053c4014529804a14a2317c771103218bc3a145d389ea164427f4087810e055a2dbc5b71081007609c80d109820ad4161801d0922174c061462f86e2166611984d10b1d15ae2b585988c3b27044ce461182da12e4308427784ee1b72308c0fd07be0e5a29ac42708f9034609c8a3507f2034429a45f782720fe451a833501a210521a8c35102a9104e01483828563062c287414f865e0bd400c82b10afe04c42d1814f05710e2e2c3859086c30bd400c80dd8616110204ec09d06c102b611d85d0813b02b42eb8413027204c4134809d092a0a8c08682d3059a0374109846b05460c54414838b06de16242be822f0196049409685ed81ce0eec1c6441388d60a8c16982cd042608bc0648154876b0ed41db83630825172611d829f0b9102760568361013a175e235834c813b125404e85d706c1176e3ae83470ea91766396874d068e1c922ebc46b09da1fa4419830d068e1f22183c32f060d027604e8361021a04e406885d3882a028c54145d1853a295a2e4c45f04b916f62c383e88aef161c2bb45178466061428b45b7893a20ea1c5c7dd0aee20a21b0c48f0681) (ReplayFast.packedGroup 6 0x12e607e815684ef093413b447f848611fa03ec4b900f918be18589b28ad715ac4cd462b8932007230ec4d1062210940d48452836714f40fb41818366060230cc4d3149d13560748390887710ec2e58616893b213c42a849d10a50a4e14984d501fe275230bc23504a9184622484708c130a7c2fec25d0976139a21cc425087117ee15f8241146d16760c585930a86167421d45f7853629f22fac4e90da9178626e834089ef105c09c82c88283056450840f7846a03da09dc13b028205841f9405180a213dc35445db85ce0c6a2ecc7210bab1c7417a871e89ef1a8402882ef0d450c4e02482de80a30144350404182aa01040a940db81b60c4a263c0d702790a5614a89d48213062408444c589d61f72236c2890d890c660c4831904ad0ede0128013033500f6275803d09c1096e12d898c86fb13dc24f403d895a12a4414846d105600f439f86c103120a2446943198b9610f201ec4c509922054265876b098e20b423686170c32044c1ec82eb0366127c01e837d06320eda01ec2930baa011c01e812a8bab00ac079840688db131c416846513f10bae11c829305d510b61ff882484f312e42608278855710c4216846c812f08d40c582ab03aa025c0a5825487270f041c9435182ca1052130c49d08520d42107c23b04c107e610781f882f305e40db40ef80b203ba0f0c24303c211fa0f3c56503cd07e60fc822e8ba7058c08a43a780b2032c05b4333874e0cca2e8ca39141117261d085c589e603a428444a3894617d20f5c8eb11e607ac47a45c18e2616f627587048b73012408340e381c604ea29cc36d07820e320cec011004206721a8c1f103aa0d4429c434b80f60d2a2d6c3470b4f28ac0f8452f90b614ba03ac87d08f62212039c07500e6291a125c029004e092a0ecc9af06c2011c0ec45a585020b4a2d1c6830e82061c36c4095812a1c040c286c28aeb0d2c2ba84408b3b12c412744cf884a133a2ccc66301d220022c7c0e90c6909fe26c827e855708d40ea82aa83b307640ee819a8b170624141823311b515f6231856f04de130a2b7c21d152915b600a85a68acf010404942b582c20ad21cec37309b6044c1db403980720e722b0c6e50dae062433a453b8aae0f4429bc04907290fc61f882b8894714dc251814b122d14de0a684a2836b08740da45358a6a052c0a388b48a6b22ac0a689188a5f228c470814911ad128e45981471151087e10f84a28603008c180452989d219c2293c3c709920a2427089d70735147e2b289aa80c7137423b402d805a018a070c0e10229144609d85058026009c180421782b215bc4fa417782ee085c0da44fb8332289427bc2390522011c12f42dd85ba03aa26fc0e90ab5067e254819e89ab0c3401580f304bd041608289d4896b0b1c16844a1852e0b4224fc2910b8510ce15b8075091612644df4389805e0e22206c57b0acd0c160558a0a815f156c055c23714b101960c483a48003187c275861500ca10cc24f812301ce02bc0558415081a187c182862b0be20f7c300860f000229642bc8559094217e414185e48943017402d827504f60aec260824107ea17ec0988a08893f1754140847d80021802219c40d0c3e13ac527862a881b187c275862b081a138c26b80ab00b20a8c037406580ca18aa206c4d5081718ac275861e880f2a2c0ce435b87fa0d6a1f5c4d705361822019c03300c508961148225016d0f160748a0a85ff012417f43bd816202cc251439d818e023a1bcc36f071d0dd61ba837902850da62068368871708e453441f183aa07c21bdc311104d0dc633f867b05de19f21b1c07300ea0ae215ac16505690a9e0ea82a686c308ec12f417b83aa05ea1adc35b0b890d6639282ef0e590c761b1831c867f0cfc38943518b3a11f21a3c18514090cfe42981d50f350cd61ee8422861b08f411f802a860b187c30b83ff0c290a36146826984d21582175c4db13b10b8607d8262851b1f2c40983c9108509a61e683cb0f71036606c80db0985096e272897284630b042e041db83b60f341e087ae83b71e941e387ec83a7007400c81b98776108a0d2ca2d02cd03de12d824e815b13a43be408d8992209200dc2db063d006600c801d08460f7400e40198b6202b400d801905d61d34387877b031608cc14284f68037007400c80f700361304118823b048212440dc82e1011a1b8c3b58719051a1d72046c26906de02340ed401b803216c42e8801b05c20694371876b0e32062c0e982f30ea90696134836f011a0694179872484d31bfc39f818b050a08cc13482f30f650b8639a876309f61bd2152c5bb09c103de00c84e901ee16c43be40f7803213741a784e901ee130411d874f0936023419f836f106503de00c84dd069e13a42e8801b0e9e03dc41941db86de109c38c81db0e59006e09c801b06190a360c582e083b7132c2fe40f786de0236213828c8033007407b84c1046208ec12081db054a124404681b90ea20c1438687e5105e1de40c582f50032160c2a5824f05061b3a182c305023e074c198c18b0e25047e17a811e860b1bf43eb876903160bd413482830d7d06e609c83f90bc20c12046c01d0de6183440687cf0e66062c21383050fea0cbc3d482f103721414073808c860b2a0409c8a35080e101419880d0854b076c182834f03de007419a883506de0a9219fc13906a20fe219ac40314d9)) (q (ReplayFast.packedGroup 6 0x164c2bd84ff02c62012006c193001a119c1dd81dd8f72014e40c883909de200a006c27d053a119c269800d054201cc11d89af05860c4c07980ff001e0b4c26189fb00a6280c09e83f106fe07741aa849a82b713b43e4400d86a2087c149829d087a134c00680f301fe0b4c1098a5d014a003c22382e306360b941fd81e702b613b4216c42d1065111e231857d13be130412e400d853a00320c9c29d0a620a84039823b135e03cc07f812305a60b0c029813d09c611c40c98447000114c6238829d0a57125c04f4351816a27f2149c16505260d42291c6b50d8e13bc35d40d5853a035408b44a386c2098c21e89fb09450c561f083148a3f0bcc06e820a8a1f13b43da430989da20f204fc2d3059a2974109809e82a30c240a887a6895f12bc1c744ab87de05844fb4387870e12aa256c1890a1d093e12784ad09c102f621580bc8a2313243154219855a086206fc27101bd00de059803689f30bcc3ab44d589ba0d3c1e0882482a313740a844bd897a1ec41e087aa897b0f1c1e687f28107020c0ab40d782ae035c0aa447d842614aa230c1030aad11462a285168797080453040d5825a174c09780d502590b6616c83cb0a610f9e1b783e6841f26bc11d820e887b031c0af8a5104bd10be3b883cb0ec5104e1618166881712bc21f43ff81d209b21fbc13100f205521f1c2330619069605882c303490f4611a830c877313ac3b843af846a05321ccc4eb0d89048e09182cc872f010c023815684eb0b1413a439589d21b4a1c5c0b1013f027c1174151879e054216cc2d9100502f621780bc8713004c04740379486144401b43458c62035c1fc42918a6e0e5a082c29102090cae274884883e307c42ae85aa861b0db4074863d07190be6140822a85ef0f4431f42e985a60b3452e816508410b5e53787ca85a315940f2420f841e117a164c99911250a96462897d068a25ca125c24b0bb50a5625e84c10601083e09e84c7076e083a08ac0c901210006000811481c7000407140f5800203d206dc00101b5003e000800e844b00041124231800208c2068c00101a109e600089fe844f000411341dd80020ee205bc001016d00ae000802a8383124c2438018827f04fc1fb41bf87c60a920d4c0b1013e08bc25a4137826e13fa0b1ca630bda0a5209bc1630b3500960128412823f1ea408f87bc80ab04dc02a414185ee0e5202fc323129d00c6018814080bb072c0e2893680b306f443d404f91de219c0df88e68003013c30f84ed0c520164027800108c21804086846900be01742fc85e50c4e18540d4831112a5016e191892e8003043400040598816013e23e828103ba09e42f1804f08fa0a0422883bb0382077413c860d00b2016c09280e707b2184c1b6838d0afe165c300822b0bd21244302809d091e188a13cc05900b611f4140812501ce11441ec81dd0382013c11586150c1e17ac2f2853905120a1c2bf85f10bf214f407d85c309220b4c2e781830c0e088411fc07b03ed07761f0845083830f74228418d838221da095c1dd057103be2c8859b0ab214fc2a58096803f0a740818a41003e045c4ea8a5507aa037c16989a70249007e52a84c102060a744ea89c9073203bc0c6801f05a62644095418d8206290452a84c10732012c11f84bb02da063401582f904f1086610c863484f3290414e8278852702d416442798096066c11ec22b08ed07b603d8574831b08f452a40cf884a033a0a5c0950b45051e0a3814b0292238a0a3c8a5028e22e20bac5d90e620bbc3944173858e0b320b7c1130251058e29f81f082a320fc18487fe829b1354074863c81c701dc0718292822b130c1c0837f0055038e174838a819f165c2b485a1087a0cac0df8452819b0a6c26b88b0818f057c15780e2818b0ffc3d840bf943e138205ec2791351022e13b868d00cf061c0c486dc80ab03c40a840358f9600be1df8826801b23e4063836100ce27cc49080cf00b609344ea826304be007c0ba823f005e259c4fd817313be23144b08949006a052c0b78055011602f4445800d05aa00ac025897305ae25dc0358115075e0e244c0406b82c60b32006c0cf00d6003205ec263005e269c4b3408b817a24aa017c25f04c6019c1b089d5003e031c4f9892100b623e40668971011606544f0830d12920b5401780bf018a24aa017c8f9006a00bc462888b0b5e104205fc1e9019e093405f88c503fe25840c684f913e228a444540bf819e052c2da408b84be019c06689710976130413188f9018e0d844f98921019e0934045851f118a258401a814b017e07b42da40cd85760884168408b818e010c2d7808a80cf23e4486892b049a098c06688c500ce0492066c159019a00d40a680bd0a45031e13181570b5e0b4c02182010b8e12540474067818e019a060c49905f902ee06080bb116d03de0c480f6863b109454443018bb6118a159c37307aa0e52083c0110601009e32c83cd0ca5005e0138017020d09e618e886c843b0b6c1ce413382660dbc1598a0a80fb09e410e807c8c8b1c6c32780e90f1516e64d885b88b5302ec2d4463f86e60e521c8c391046e185a31ec23704a918d625d84c103cd037e06f85d28c6304ec1fc462b89a21dfa07ac0f5020200aa296c48b0c55074e21b81d2803310dc00c41fb83f614b2016c0bb00590e761ea839c896b0a5c25a453b86e614ea104c4d30411) (ReplayFast.packedGroup 6 0xff40cd4117891e05c40c781170292057208bc18f091e13a408b418f891e05c40ca815d077613a440883c1031d066e3f4881110a20f9c4194195891e01aa0b8c48f02e1064e0028734832303a415e825109c1063e5258824829f13a40a74171800a075a0b3c1b30a8d057626585bf0a2d05460a8828705121c620a8c68d050a1a5a0a7c77d050a1d3a0a4c4e902a104f62478474824713a43cc411f87aa28fa021c0fb053a2904169815700860f2a08bc4eb0e05042e33784ed0cc503fe111826081d70dec3e540b3868a0cec07580b314a20fd2079c0f3023d03b6076884480b721cc02d892c81db1e540ea8706806f0cf416e803701d903ce079880705de0bcc3f040f385e20bcc3e740e3898a1faa006c2f105e61f32002c00d14460012070c49708ed037e51282ea81b30e6436a40c7892a11da006c005021a0032023c02f008d00361a084a7001903160358712818314bc42b83230a6a2294060814911a9030646f832311c1018e43181bb10c90016002829d00c6247c131400581f60012031c00501f6018a002c01f000902ee48781f310d500ce109822e80170b9443c400580160014243803280eb0e5436a40338066127c14e89af000a123404f405d80ba011e44181bd10f100ce002848900ea08ec0028479049a11dc23884dd053e113c21884d306c2076427384c3008e0364189816708260ae452f83bb01c2042c09e82c113c2122c24683e507e20dfc04980bb090a0d7411780b900661a9406082c90f3d030606081c513060d6c12d83db12ed0306060895112aa053c4ac40c186b603041ed89528183252c4838333129900ce0c7805f040e0b2444d80c1006613e43ac40c1921e223c199889081770a7c1694075800a01d405d8619064901d600280750177122423b4075853a0014271832508ce123403a4073937206d41674063853a037c1664005853a0b4c25380048067099c435400b853a018a002c29d000a002c019800480df076c410880d077e1f1202fc05f11050016002806f053a298c02b4005800a07ba037c06f053a26bc24f809f092e11dc002831480df0a7403781e7089a0c0c01480c1033501be0028a07000a01bc3e287c307c2143a037c29d000a01bc03980bb0cd6203438682d313f612543f282ef00f6232205dc07308ce0c92039c06f08ee11c426983b7053a02ec15080730476069422f80470246083c539800f05a60fc40c940bb853a11dc23884d300eb027c14e8a8b047213ec08c827a80df0a7410182d280d713a43884063801600ce14e891e801b0a741694005853a00344d785c3000a14ac031400d8896018c002400b84c600ec4ee8410800b0014140800d001600cc23b400d8016003202bc12d00d601ba006c44b08ed002e00282810016247c0ee400b8016003402b847080b307340e581c51261015e00282810067170c4d7852a805f072c0e28934801b0014140800b04c618244d785c3024600341a8821e801b0014140800b04c6182412e812304320034233828104ba12ec25f84c10afa0b8c2e1856f018e18241dd89af05260fec01986a5005e014e3d980c50f7100ce02981170a4600be02e805900e9002e005827c805b1f2427687b880170a3c0028281064a134c27384670426037c12c811901e603fc0178603001e00b422e815d077a09ec0fc822f0016064400084c6805b0a0406f80f301fe180c007802d014608a4512819b00520822016c28101be03cc07f8603001e060c3528259042627ec11084d303f208bc0c8802d016e0b1c4f08300805b003414080df01fe03cc07384d309ce0eec227824d015202cc1ab89ad001e000416a8317027a0e1400581a304ca0a2c2a885550ac613f402b82df09860dac12f853303a200b405d8033118d00be0028281051e037c07f80f3064a119c017809b014608a40078a25033600a40ae8208805f0014140832509a6139c14780df0232096410981f9045e06440ca802f08aa117413d84c3043e02a405980011342002a017c28f042608bc0ca8191000a0a0406f80f3064a134c273811904b2039c0068467039e09ec163845902e2003426984e70776038c1938a2100a6182c0178620864f02a4000836880a713b4029425f8b2615ec27f838d100a13b43fc41cf842608bc0ca819103f2278414084d309ce0eec16f825f0bb60e140078077039e017c0e285dd0a45097e05489ad001e0b9c22340df84be037c0924325889611c2103c20705cb071402fc05f12a50a3e2d2800480eb01d44404207851e155427e85a911960c8c46441f3864624420f3c0490096098a0eec6090242098a0e7c89d112e11ec443419389360cb41aa418f92ee063c4454163930a25f423d8960822f10b442040d58b1a15e2017c2f3040e2a32002c005001a0b5c00680d5005e204a06ac29d05a6045c00680d5044212544098673104e128c073849702c503561a7802f01a9058e1b6838d0afe14f40b189af03061fac11f871282c70e342bf853d0fd61c4c19f807b03e503561a780d50756212a06ac36d104d003614e82d307d60f842fe89a701a900161a0829d001a182430c8005123e058c2db8987111a1ee4193832512ea006c4bd4163801a13b43e4829d13020f241e187ee801b0a741dd800d093e2a2c11c84d703060464169827b0442068c53d845908ce130c1b581dd09da1f2429181cf0a66)))) (q (q (q (ReplayFast.packedGroup 6 0x941a040ad804a003428e405d892a02b2029c4a506810096012846908ce01ba012c025005f112c0cc4025804a129c4f740258502274c1dd84d7004a05b42ca89ef02fe11c424482c5045e032424a815701ce056c0d5834d01d61fa438887990f920bbc0c28390804b0a0426b8471021a05b40d485950b4a144c20a82cd058a0e9c0128489005e049400b8495067604fa017c2810352169428982cd058a0e9c0774025882a0c8426b828101de049400b815b092a0bfc012805d005e014c43c805f837a017a077c273008e056a012c025036d034633380d10e8d0096012817881d70c2427687050f2220ec0c280fe81a303a4404406f801a019e41c84ed10910036002800d00de019c316406f80ce00340378750812f0ecc220406f826e0034033828100de08ac19a82d30daa0d3c0c482d7025a147c413406f826e0034033828100de16c416982cd02e6088415d81d1084208b406884050922045a037c1cf03ae121c19885b1066a025c03781d8812f13fc2cd809701f603bc075878881df109c21d80ef031903ee32e80fb0cad07663cb866b10420f4440641d7866216c43cd86d50e2619cc19a834f01d2185c2a3859711420bcc16b40978abe152c29f86510dce1f1404b8780826f003427981d7001a019c14089ef045616c419882210e261e6c09b8487141d075e0068340839703a435b418d8de603a4320400d87d6001400682f90bee03340c686c5069a1ee43a18819038f062428f418d831a0d34276874f0f9206240e5415b83ae1b4a067c20b019e15fa006c4d702da27bc2d881c7094e088421b8005033204340ad800d0f72147c40c400d886e1e1c37787a3026e1ff424582fd001a25020adc10d069a056c0e5c51f09da20920e3c0050115063627686d280b3071c02c818d10e9071e0e381bd039621fa0ebc4ed0d8907460d887130f36062c11a81d10c2e039c0ab815300f204c40fb855d055107462a385410a7a15640fb83f71411069e1798726831f164c52d40fd85e215ac18e40ef831603ba07dc36d077e0eaa075c51f0f1901fe075884e80cf0014140807f031e0cd40e780fb0e6a1cec346872500ce147a07dc28904ee1a9435c851f0d79021625c80fd139e021410081ff080e12d452f837508fd01fe26e8437050208f2036c07f00d90226013815d008610dc013815d01f60a7417080870112171a0aec15102b906064f582cc82bb057419a81a7092217820aec1a7093206040ae408781f2021a0c0c1a7093206e40e8818103a2075a0c0c1810b761674035418189c2132c0c086e283a312440d3c4370322069c0e8848d03b107460d381d6822f2a0c08b8142834f124c0cfc437032306640914027800a054400280270322067c27583b90b161b120cfc41b03230cd40d3802709ba07441d0819f0322103a0e8c41b034f07440d380270ec6162c35c41d1834e009c0ed81d10c99076e0ee81918466132c21384df0322151c2a08597070e13d20e8c58b0c75009e0e88499004d067e326842f03221d8a013c19f004e17820cfc027090e2802013c335004d06060c5819e804f009c0aec1db0835009e0d380270c861bd40ae86e8804f16742dd802703ba132c0c041dd8ec605743aa40278b3a16ec32684cb004e13820d3c1a703721cd427085bb150a1c920edc3b90b7a132c2ce85bb04d213820e8c437000a0742077c0ef09fd07460e8809d033212340ea81d989d213741ca877d0b1607ba0eac4930331074604e84dd034a06620dfc2f5071d0276091809d037e127c0c7c18f0835027609181bf093e05bc09180ad066a027414486cb015a06fc0918281066a0274144822b039e16c4028863b0d3a09dc25e83af0d7102760df849f015a1d1c0df849f02460a040e7822b0d1a1cec36e872d0e6a1c941c9830b0139073e09682d2839b062c03d88bc838b0e8c34282870e2906fe091800502a106ee2f382890be506ce14184ac816b10d405a414186ee05020aec3cd0321048e0ae812309260e52091c1b302ba06ec0df81c509ba06242498123046a236c0f741c589260e5424984dd09d207bc2c5877d14be0afc0fe84a0837f057405684e9092621220ddc48d02b906ce002815d09ba069624981b0833716c43c84181837213820aec0ad02ba13740cd89ee82bb00140ae8399015a057428c84eb09ba1d0c3b883410b16121c41e415d800a057405683350d7219e436586ad0d2e1a3417a81810343172c48a419b894e11da0aec335000a02b40ae8067034a02b417e81a1033625020d2c6e30dda1bd426581bf079a1ba20aec7470eea1c240dc815c83431d7439687d10f3e0f340ae419b85ea140a0cac8e90ace22ea0c0c6790d960ac4346417d87b2107a0a4c4e909a9045e1c480d6815b125c26e848f068202b40a485b1052e11940568117000a04b40be416f89ba06c41448394825b044c0b783d9134a04b20bec4dd09d206c403582d7072a20943cc82350a4d02d61218180801313640d0800903ca078c10d82d102fa02d40f0827f07620a520c7c4eb08d905c61b983d509b6044c1da40d781ae0d4a08bc11705a505be1ec816e829f13ac50c83c71031052626e813c822f0a5c056c005015a123c0a740ad822e123c0564117891e0e5426e848f022e0cd41a04117892e045c24785e0822f045c244848f02e201ac28b815d0a820eec2c3841d09d2) (ReplayFast.packedGroup 6 0x122409440c1827a11ca04dc2f50312015c04d84b1096610fc18581be817f06140bd4057817e00840028057138a06c205fc021000a015c0d540bb817e00ea02bc0050176008406180c108e600ec08680cd07c21d0c3a5873b00ae1cd2069c5d505e2069a060c4690181030e23580050183030405d40218512008205dc00500021c64061802180420a0c00080bb021a033423587750ec61d540e387668177034c14180ba81a700ec141800107c21dc2067c18501a903361ef803a81830a1c1418750817f0f840d5403d89da1cda013c4ed0e91008600082830efd00363d980210d82003441a8027007a16ec2a180bf1056001439f8189140a03343c740bf801a02fc41a4027801a20d43608001050e1daa006c00d08d2009c419400d804220b4060882b01a61dac00083eb053620a453e881501fa0c443ec80cf07be050400640cf862213343608021019e1fda069c6c1018220ac41680050e7e034c2cf861d021a2052060c02708d620ca013c4ed138a20a2010c0df106a0f341e783c70fee20a440a84610aae0bdc4e6873f0186039c17680c1004e0c3c01086fe81bf0eec01d40c1905602fe24789f8817b029c34a40b183961a2a055c0ab04ad0276000872b0d560a0c3ad406381620b0c09a80c102a605542198a77056d016e0c2854c80930124025c0010111012602580890092041426e805b00c613ca024c049081d016e02584dd09d60d0402d883a80c713740c583a509d608cc11a819b0221012e04485b100960b6403180890002137427584f30f2220640c580be80c70224024810f081d012e0f484370112012c24f837d01bd012e044800109ba106c0c5859d0b760a3401f4049800a051426e834103d210dc0cc84910139011e2438340807f0004270824f0952173201bc0630e8500861598499073a0f5408980210ada141408382db01ea00ac01f812680430084547811307aa02f2010c2b3016600dc1218245004208740154037848a09042468373092e14ec24c8049009601140a7849307a6055c01b809d0276011c085414f86e60a420a3c511104d02560c28189012a158418286f0827f0684158403b854600ea09bc189030a1baa04dc18905ea094c2a385490b2e026a08bc189022d04be1df84f0825b207c3bb880b0f821b341b683bf0506142a06ac223047d032e33480e91015015e1b6846b0e4a1d1c30e80d50a2900ee53f89d3137a015c16980cb0075033e17980ce8253121c23b4125897a0cd40a7411d852e08aa08bc1850ded018e5058790809f013c03181c903862392088c0890edd03fe119826a81f710940d981890b9903be07480858312095c18c80850a9103b614b85fa81d7123c53740d791f2139447f40d38312063a066c5b10111030e00081508103020438b40bf899202fa060c2c3059d022e04586cb0e1206143a340bb800213b43be40b982ca13da05bc2bb141902ce14b81ce807729fc20880130076174c094404d809a1fe42eb83a0809b10dc1d0804d00cb11a41a6404d8742019405986ef05320132032c6b10ebe00143978283046602dc3fd80b900ca1fe205cc0b3092e1bba05bc34d08d20e82059c34d074202cc35881e9000a1cbc05b875f000201f423487870ff60d1c2e58520816f02cc3fc86b1000a1cbc0c385170a8e165c2348a5b0ff502ce23583a0815b1a0c276868880670b4c01982cc8153169c50240a7800205740e240a58446145c0c28166813710fc042c581095d020632580e90ec101fe0c686da80fb0a642ca407189620202037c1850b5901863928a050f05017e37885070e61016e2488089021e016c21b8001010a048a02dc0890002067a02cc01d03c50096125831a80471094229401188b629c2006c31f12f1002e1b38a12801314a43394001800a0004005800908ce06ec31640098012123c00540098002002c04d80110822125c004400b800202a405380a50136008c008800d0bde177c0ce82890c4a135c061810d019a186c18185ff08220c6c005846909da1882005ca9100150086052807102e1002604d80a9014e029454880110042179c117819700b100060028001092e00941f5800d001101361158470808f051c48e8147115e2362005c05f00150096012849700010096037828104560002004c0ad10950006004848f02de0002004c001001a02b2000c0ed004a0a0403f800108460b4c16681730b2a0b14210804d091e0f74289822f0012105c064815702aa122407c83ed00c215c423f826f032e011c36a404d8806102406b80c9016d00060128281039e0094076807f01de0a04232833501fe27bc08b85130352165420c8265084610841dd84170012000400b811909120c6c05987cb00fa016c05d86d5045e056405c816b042e1494069851b0aa604441458713069e03ac339400982d20e9c08e8274800311940d4841701f6165409289f30002276c18d82d7018219ca000c59508561364026848900120b3405a82710001045e23282810b2a16e44c8812f07760bb436a81b10e260d3c3cd8673030a0eba07fc49501d903be077848f01d903ee08a82d281df01fc23a40ed801a0a0403f87450e0e1b240c285950f2a11dc243884501da0b4c1668221057607c203fc3eb0049018624e8751104e213c409879b10a601fc030836d046a10a40d740eb830a0c32056c6cb05121d1a012c0ad091e)) (q (ReplayFast.packedGroup 6 0xce01f8491007e0114247815101da023c1268063002600cc02e875d0fa202741b785470a82165c2678073029d0176009848f02a2018c02e8135013619e202ec01302a2018c0c5805d046604f417a815c80bb05440c5801300c6049c17a8255076615242c080ca808b018c1d08045011e018c076808d0466170406c80e3030a06440a64045892200fe09785b1011e00fc02e804500ae17d2022c4a500d600242ad85470a7a026404485f50ab6151c2cb84a5014a0bec022849502a10266245812d019e17d204bc10b069500fe0478063002613b401f4025804a049a047c00500c6044c3248735036213cc009849100661cb40c783790afe15cc222832f00ef121c044407388ca054404580610881018e03b807300c6007c0cc40758b82038c047850901aa07b2031c06300ea0cd42488340811f13cc1a0818b00ff124c2e0407580c601cc0a889cd00ea0bdc08f8103020201dc04985090b8213cc07180d5039901de0398063020901d600282ed00c627340398151066a142403a85c109e6038c0c581ec80eb018c075407388920aca031c3d30075011e4b9888b031a25da020c16b02210066244800a801b01d402b818504ae0d3c2bb8540801701a400580470039002e5118019001a121c03185b108de10c402084bb048e01cc210800b0305010603480810032121c2378431001a018c0208421090e060c25583670a260264242404188420d8c15c8069003200340598481056a054c0208a830846028c0c180db075a130a006c13900fe02cc03b83630572120c0068169011d01de09c80b300fe1304124800d00ee023e020802a803305440348018810301a424580a680ff05ac0bc800c80d3041c0754045818a01ec096404380c2025a012c04b01d20472009c335138a004c02180e9004a0d3a021c005138a00940d84013802627140128008806705b40be4025866a004c00289c500660094211403381620502012c057000a124c2478199011624f41ec83bb002600144e28335092601fc2478151052e02040128061024d009609f84410e6a18bc39d40138842039c0ab801301920b3c05180a10846054c1ec89ef0171004e07380130846054c0ab8335004a2714098803305960f644f781071502030c00283fd008605c4034804b00ba01ac1f4858908a201d2021c089000a08c4025805d025602fc03a4025938a004c073815302ae108c08382cf045e0584289821503f60884166828107b20a740bf8043030605bc01284b7090a0114025805d030a01d2022c08900960174054812a804b041c11782150422144c012804508c611d2022c0c7020e0aac221849a808705840c181388027123c08380e702ae108400982d309220cd4211808f008a0e5c4e3804301e6022c4a0408f81ce055c08381530842124404780a303360eec0b0848f038204e40a883d70305066e0738157020e108400982d3059e1244047829713c5004e0a9842307760584540822702e208b4247810702ae12440478013028607041f0815080670b4c06482050065065e0a88189034a022a0c8c10b0741063e396848f01aa0542016c32900590636191802c830f0c44016418387ca105a0bdc3e50705050e1f28142801b0fe40064179867200320b9c337001905c6202800c82df0fbc006416d8806003209cc139001905ae1bf800c82d30e0400640bd800202f2084c057021102fe02b80be80df015c03740f780ae03da0b3c057073500860108a86813b1cb404e855a829b0474146814c82cb1a9c0ab4125846a08cc092415d87660de421f8583096210020acc13b025a012c04d8126807f00fc2cc40fd807e03f20a8c03f1095027601f809c810300fc04040b1807e02c20a3c03f028d01fe01f807e829f00fc42740f3807e03ca01ac03f0069052601f833e80d300fc0344141807e18e209ec03f0ec104ee01f86d4826b00fc379412f807e2152096c03f0fd504ae01f879a825300fc4134127807e204a092c03f0ea5048e01f869a823b00fc3394113807e1b6a087c03f0d6d00660dc8018814f00fc0e984951095022601f885280d700fc3bf405d807e1c4a025c03f0ea1001e02f80e9000d00fe02e803f0656124424980a6807f012c044810f024601ac01f85bb0b26060c06a844080d713a403584930fd2043e24c806b800a0224000806b086e12440c8406b821e01aa088c3f30019043e0448001007e16ec2ce857b0b2613a43a7849f15161b4c0c180e70a9e214424587e9003e032c408410b85de00b2083c497138a0416249847681fb03f402b884b08460eec0e0807481fb0a0400082e881f715242c0812f005903d61df802c81d7124c1a040df8316095a053c005014d0356178802c81970bd420581be80c30bcc016c0cb138a032c0308469005901863e080cb00c211ac06a87c880c3001439286a50f7e06243df80cb0d4a015c1cf80fb0b36152c3aa807d00c10356065803b09da0f843dc40cb8f9629bc06587bf0f96022406587cb01aa047437440d5807e16ec00280010f7e167439240cb81d61f2a059c2470255029e0538190811b0ee43bf4049819604b201fc4dd007e0d0401f84e900020cd4059808d0292138201fc049007e0f64211804989d6137408e87050092017428e403f823a000406a812509c2132437d803f000a1cea01fc18b007d0356247881d099213841e387be8187) (ReplayFast.packedGroup 6 0x26001800b003600642348467001a1b4c02b8009138a0134330883700c203ba004c003021a000c006802508ce11a400786d300ae006c004881b00c20212004c0030da6015c00d8305015e02ac0c4800900fa1dca007c00300321064032400d8006003423489c502b5003600184670016001400c802701a200640138013001a002c00d80050c8a003c1a14027804e015c0018467001600ec1dd8005003224f403680d6804f000c2338469003606244e28066801b000c233800b0036001400c800d03120344001800d003213b401480030036062403e8467004e27143b640278006015c00d818908ce00ec1dd80050466156c1368549021616041c6836d004e052c24c87da804f000c00d8189113e045c24c87d2801b13b4001807d08ce002c00d803b07760064006810d138a01343b6881707c6197a006c02700ae006c2868003004e006c01d83bb00320034014c9c50099009e00184670016006c01d83bb0032004c276804d01d2043432f865b00c203744d94025800611a4010c00b0036006440880e90ce10076009800b003600642c7804c802326cc10680610c6d003e03080f68017002c1698005040600ba005c00f05a60814001800f05a600ec0ab80e70232002c0fe8011004a003c54082d3059a0aec0a2801b0032125c246815505fa0074098815f00ae089402385d106ca0d7c15281630f09002e001803b059a003c0088157023203c40868021004a051400c849702aa0bf409c82af003a015c023800b08e1007600c82fd00550046001803b024228a40ab400f859a0b4c10980211396000c00c8025005a0bf41698021059a11f400d810d001e0004023897305c6014415281371279003e0018021059a0b4c012847d004e27140868513042608bc016803100320bf408d814513c6015400e85d3001e00a4008804700ae00ae028802a8053000c26980290bb60b8c15684848053000c26983850afa05dc0da84c1057200a4022813880630084238402d805a000c23380210c2100b6001846705a60084289802d0002011c0868320805b12240018021138a007404f402b912624b448780311281009e07c8156804b000c16682d30426126424589c500b214b4043810d00420014289822f0716046c13c808301e212540a18199004a11c420a80b5005605cc02040258006126416980210716271429681808043129c169401b800a009400d83590065006e0018035000a27143a1846b004200f400182a3006a119c4e2846b000a1d0c0168057004225cc00d8977030e009a01ac0350072006401282fd0006015c1518972806b000c01c8019004a008401d83bb000a19f4340867f0d0a26cc2bf8597006a11a421c8686806b000c00289c5015900b60018005006a006433f80210d0200ec1dd8467005a1a1a01cc025000a00640698174806b0094002801906e100960018035000a0d240124035806612640018061004200ec1dd80050e7626cc2bf85970dba0184450868c806700640c940258006001405d4021821a000a00fc46b02b500660668002802b0c7c023400d80e20082005c00309a60b9c0bd845680131b4c0c487928007000c19a83410922002400580030926003401f8487011602240a8807f09fe166c29f814903ea01e425c400d80160544004849300e9002e23280c08013007c001c005001206b400140098012014c0014009802600240968495091605440448427021204ea004c003094a0d3c0068015025600cc094836d018a002c0048013006a0e342d98096801b004c12684990019005600a80570bea000a00ac00300160934252812706820024012805d025205f41fe813302d900360ac849702a1002e00184a501c2093400184a5068217d4062801300ae061411182570a8e14f402d81f700f2055400581490912122c0ac8150801704c400184a50682004c00c808102720224006812c8007010c0018015007e002c14b8125025e124c2e080d902ce15042ac8077007e0494095806f016e0a9a00ac003025e00540738043074200e406c80e30136123c0a84043800a000c2794015802a00e6248812e802b018c0258005025e124c001800b050213cc0218015114a00e408a8501059e0aec15f8147011a03fc0d1804f01b1018e00280030b9204bc2498033002b000c09784930b820e840718043114a237408a80930122140400a80a103be042c0f5404b800600142e440438b82142403d80e2800704bc24780050926002c0cc808b0026000c476400b825e123c097800503aa001402184f30086002c0978493009606142e0404b825e1244021800b00ae00140978493009617041d080e30a12171403d8194809704bc247812f0086038c1d0800b00ae124c0a8809b05ea039c169893b045a0592021c0630016010c002804a80870014097848f032e123c0a880130085018e0058005025e123c02b80130926054439a813501be151c2cb84870a9e0222005c12f00c6123c06c812f092600140458151001600cc091810f0d1a004c030839080c70eec21180d880170014346812f0926043c35e80d9091e004c045800b01ea018a005c48f092619e4169800b01fa121c110812301520222031c36d0d1a05041c6830d0b0608cc2a580bd04ad017600980fb14150116072817a806f0e3411b8036805b26cc2068187005900fe00c8069003900ce0198019060d))) (q (q (ReplayFast.packedGroup 3 0x1ae4001801b00760eec008400f8006001c4e2801e801b000c0038019021a002c00d803b077618cc357868f01d2000403e8699141615242c080130719001e001800d000e11ac02b800900760eec06b8611001d004e001801b00760eec25983ff05da23e4007c003021a00240058005003200ec00b812100290036001800d138a002c332800709da000c2358020801b000c003846b0032271400d80e90699001e00780570012002c2388493001a000c00d8057138a04340028019030a052c08b805f000e02bc04a807d0dbd001e00d80050032001a007c009000a11c40ea80570036062449e400d927a0024238800503a9) (ReplayFast.packedGroup 2 0x6408680090016006c01d83bb0092061c1d4826709da1b4c23580230d9500160018007138a1b12000c003000e00644e2803b07760014006800f003a0134348836d000201f401b400f801a001c34b8003001e001c03e80010016006c008863b078a1a72008c00700321ae2007c00b000e00642a48581001e)) (q (ReplayFast.packedGroup 1 0x1c00c86b9000a001c005801b0002083431d40018002001c005801b0b06152c00484df0c75002600185790b0a15fc2d0836d000a00042688265000e) (ReplayFast.packedGroup 0 0x30546000c003810d0d7a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16113 : (runProg 6 (evenMask 217) (s16113,get4 s16113 0) p16113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h40 h63 h64 h76 h80 h84 h94 h96 h100 h104 h116 h118 h127
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have good : Claims4 f s16113 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5772,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1114,Z2406,(R (R (R Z4510 u63 63) u100 100) u127 127)⟩,⟨⟨Z270,Z6812,Z270,Z270⟩,Z1394,(R u118 Z2752 118),(R Z5079 u84 84)⟩,⟨⟨(R u76 Z481 76),(R (R (R Z7197 u40 40) u80 80) u104 104),(R u76 Z481 76),(R u76 Z481 76)⟩,(R Z1761 u100 100),Z3372,Z5292⟩,⟨⟨Z859,(R (R Z7759 u40 40) u104 104),Z859,Z859⟩,(R u121 Z2128 121),Z3713,(R Z5530 u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5812,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1182,(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),Z4684⟩,⟨⟨(R u71 Z321 71),Z6891,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u76 Z1436 76),(R Z2873 u127 127),(R (R Z5128 u84 84) u100 100)⟩,⟨⟨(R u76 Z587 76),(R (R Z7357 u40 40) u104 104),(R u76 Z587 76),(R u76 Z587 76)⟩,(R Z1816 u100 100),Z3469,(R Z5357 u100 100)⟩,⟨(R Z916 u84 84),Z2194,Z3789,(R Z5663 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5851 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u121 Z1274 121),(R (R (R Z2586 u52 52) u54 54) u58 58),Z4935⟩,⟨⟨(R u7 Z339 7),(R (R Z6966 u40 40) u104 104),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u96 Z1581 96),(R u121 Z2963 121),(R (R (R Z5171 u63 63) u84 84) u127 127)⟩,⟨⟨Z650,(R (R Z7541 u40 40) u104 104),Z650,Z650⟩,Z1923,Z3563,Z5397⟩,⟨Z975,Z2245,Z3866,(R (R (R Z5701 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z6733 u80 80),(R Z162 u12 12),(R Z162 u12 12)⟩,(R (R Z1339 u94 94) u122 122),(R u116 Z2649 116),Z5039⟩,⟨⟨(R u65 Z428 65),(R Z7075 u80 80),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u65 Z1695 65),(R (R Z3095 u52 52) u58 58),Z5220⟩,⟨⟨(R u71 Z746 71),(R (R Z7647 u40 40) u104 104),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u71 Z2018 71),Z3620,Z5471⟩,⟨Z1072,(R u76 Z2287 76),(R Z4170 u84 84),Z5741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5778 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1135 7),Z2432,Z4564⟩,⟨⟨Z293,(R (R Z6834 u40 40) u104 104),Z293,Z293⟩,Z1409,(R u126 (R u118 Z2803 118) 126),(R Z5085 u84 84)⟩,⟨⟨Z493,(R (R Z7222 u40 40) u104 104),Z493,Z493⟩,Z1767,Z3384,(R (R Z5302 u63 63) u127 127)⟩,⟨⟨Z879,Z7767,Z879,Z879⟩,Z2151,Z3737,Z5549⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5822 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u96 Z1222 96),(R u57 Z2518 57),(R (R Z4726 u63 63) u127 127)⟩,⟨⟨(R u71 Z326 71),Z6922,(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R Z1470 u30 30) u61 61),(R u57 Z2939 57),(R Z5142 u84 84)⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R (R Z7439 u40 40) u80 80) u104 104),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,(R (R Z1839 u40 40) u52 52),Z3489,Z5367⟩,⟨Z926,Z2213,Z3823,(R Z5670 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5861 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 Z1280 121),(R u118 (R u116 Z2598 116) 118),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨(R u71 Z363 71),(R (R Z7011 u40 40) u104 104),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1605 u127 127),(R u57 Z3021 57),(R Z5181 u84 84)⟩,⟨⟨Z654,(R (R Z7592 u40 40) u104 104),Z654,Z654⟩,(R (R Z1949 u46 46) u54 54),Z3569,Z5409⟩,⟨Z982,Z2253,(R Z3903 u84 84),(R (R (R Z5706 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z6743 u40 40) u104 104),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1358,(R u116 Z2697 116),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z459,Z7085,Z459,Z459⟩,(R u65 Z1703 65),(R u64 (R u62 Z3275 62) 64),(R (R (R Z5257 u63 63) u100 100) u127 127)⟩,⟨⟨(R Z780 u12 12),Z7698,(R Z780 u12 12),(R Z780 u12 12)⟩,(R Z2024 u104 104),Z3656,Z5486⟩,⟨Z1076,(R (R Z2318 u46 46) u61 61),Z4246,(R (R Z5751 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5787 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u71 Z1161 71),(R Z2450 u127 127),Z4594⟩,⟨⟨Z297,Z6857,Z297,Z297⟩,(R u96 Z1421 96),(R u126 (R u118 Z2812 118) 126),(R Z5095 u84 84)⟩,⟨⟨(R Z518 u12 12),(R (R Z7273 u40 40) u104 104),(R Z518 u12 12),(R Z518 u12 12)⟩,Z1773,Z3415,(R (R Z5311 u63 63) u127 127)⟩,⟨⟨Z895,(R (R Z7818 u40 40) u104 104),Z895,Z895⟩,(R (R Z2162 u46 46) u58 58),Z3775,(R (R Z5571 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5834 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1235,(R u121 Z2544 121),(R Z4905 u84 84)⟩,⟨⟨(R u71 Z330 71),Z6928,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1487,(R u57 Z2946 57),(R Z5150 u84 84)⟩,⟨⟨Z599,Z7490,Z599,Z599⟩,Z1893,Z3505,Z5376⟩,⟨Z940,Z2230,Z3837,(R (R (R Z5679 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5870 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1311 u30 30) u58 58),(R Z2634 u52 52),(R Z5000 u100 100)⟩,⟨⟨(R u1 Z398 1),(R Z7053 u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R u57 Z3034 57),(R (R (R Z5189 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z7609,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,(R u118 Z1960 118),Z3581,(R (R Z5417 u63 63) u127 127)⟩,⟨(R Z993 u52 52),Z2269,(R Z4126 u84 84),(R (R Z5716 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6780 u80 80),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1379,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R (R Z5055 u63 63) u127 127)⟩,⟨⟨(R u76 Z467 76),(R (R Z7102 u40 40) u104 104),(R u76 Z467 76),(R u76 Z467 76)⟩,Z1724,Z3319,Z5271⟩,⟨⟨(R u65 Z840 65),(R (R Z7736 u40 40) u104 104),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u57 Z2095 57),Z3674,(R (R Z5493 u63 63) u127 127)⟩,⟨(R (R Z1098 u30 30) u54 54),Z2339,(R (R Z4310 u63 63) u127 127),Z5759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5801 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1169 71),Z2454,(R (R Z4648 u63 63) u127 127)⟩,⟨⟨(R u7 Z317 7),(R (R Z6874 u40 40) u104 104),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u96 Z1427 96),(R u126 (R u118 Z2818 118) 126),(R Z5106 u84 84)⟩,⟨⟨(R u76 Z576 76),(R Z7299 u80 80),(R u76 Z576 76),(R u76 Z576 76)⟩,Z1805,Z3424,(R (R Z5326 u63 63) u127 127)⟩,⟨⟨(R Z912 u84 84),(R (R Z7843 u40 40) u104 104),(R Z912 u84 84),(R Z912 u84 84)⟩,(R Z2186 u122 122),Z3782,(R (R Z5585 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5842 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u121 Z1265 121),(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4919 u84 84)⟩,⟨⟨Z334,(R (R (R Z6941 u40 40) u80 80) u104 104),Z334,Z334⟩,(R (R Z1498 u94 94) u125 125),(R u121 Z2956 121),(R (R (R Z5156 u63 63) u84 84) u127 127)⟩,⟨⟨Z635,(R (R Z7517 u40 40) u104 104),Z635,Z635⟩,Z1914,Z3527,Z5388⟩,⟨Z969,Z2240,Z3858,(R (R (R Z5692 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6715,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1322,(R u116 Z2643 116),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u65 Z421 65),(R (R Z7063 u40 40) u104 104),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u1 Z1672 1),(R u121 Z3059 121),Z5201⟩,⟨⟨(R u7 Z710 7),Z7620,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u7 Z1990 7),Z3589,Z5458⟩,⟨Z1058,(R u76 Z2275 76),(R Z4154 u84 84),(R (R Z5731 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z6801 u40 40) u104 104),Z247,Z247⟩,Z1390,Z2719,(R (R (R Z5072 u63 63) u84 84) u127 127)⟩,⟨⟨(R u76 Z477 76),(R (R Z7132 u40 40) u104 104),(R u76 Z477 76),(R u76 Z477 76)⟩,Z1746,Z3352,Z5283⟩,⟨⟨(R u65 Z851 65),Z7750,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2119 121),Z3707,Z5504⟩,⟨Z1103,(R (R Z2346 u110 110) u125 125),(R (R Z4366 u63 63) u127 127),Z5768⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5773 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u118 Z1115 118),Z2428,(R (R (R Z4512 u63 63) u100 100) u127 127)⟩,⟨⟨Z288,(R (R Z6813 u40 40) u104 104),Z288,Z288⟩,Z1396,(R u118 Z2755 118),(R Z5081 u84 84)⟩,⟨⟨(R u76 Z482 76),(R (R Z7210 u40 40) u104 104),(R u76 Z482 76),(R u76 Z482 76)⟩,(R Z1762 u100 100),Z3373,Z5295⟩,⟨⟨Z864,(R (R Z7760 u40 40) u104 104),Z864,Z864⟩,Z2131,Z3715,(R (R (R Z5531 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5813 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1195,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),Z4686⟩,⟨⟨(R u71 Z322 71),Z6894,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u96 (R u76 Z1439 76) 96),(R Z2875 u127 127),(R (R Z5132 u84 84) u100 100)⟩,⟨⟨(R u76 Z588 76),(R (R Z7378 u40 40) u104 104),(R u76 Z588 76),(R u76 Z588 76)⟩,Z1822,Z3470,(R Z5361 u100 100)⟩,⟨Z917,Z2196,Z3801,(R Z5665 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5852 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1276 121),(R u118 (R u116 Z2587 116) 118),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u7 Z340 7),(R (R Z6987 u40 40) u104 104),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u96 Z1582 96),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5172 u84 84)⟩,⟨⟨Z651,(R (R Z7547 u40 40) u104 104),Z651,Z651⟩,Z1924,Z3564,(R (R Z5402 u63 63) u127 127)⟩,⟨Z976,Z2247,Z3868,(R Z5702 u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6734,(R Z163 u12 12),(R Z163 u12 12)⟩,(R (R Z1340 u94 94) u122 122),Z2665,Z5040⟩,⟨⟨(R u65 Z430 65),(R (R (R Z7077 u40 40) u80 80) u104 104),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u65 Z1698 65),(R u116 Z3105 116),(R (R Z5221 u63 63) u127 127)⟩,⟨⟨(R u71 Z748 71),Z7649,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u71 Z2021 71),Z3642,(R (R Z5472 u63 63) u127 127)⟩,⟨Z1073,(R Z2289 u100 100),(R Z4182 u84 84),(R (R Z5742 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5782 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1141 7),Z2438,Z4580⟩,⟨⟨Z294,(R (R Z6843 u40 40) u104 104),Z294,Z294⟩,(R (R Z1417 u12 12) u32 32),(R u126 (R u118 Z2806 118) 126),(R Z5086 u84 84)⟩,⟨⟨Z512,(R (R Z7243 u40 40) u104 104),Z512,Z512⟩,Z1768,Z3385,(R (R Z5306 u63 63) u127 127)⟩,⟨⟨Z882,(R (R Z7777 u40 40) u104 104),Z882,Z882⟩,(R (R Z2157 u46 46) u58 58),Z3738,(R (R Z5550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5827 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u96 Z1223 96),(R u121 Z2535 121),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R u71 Z327 71),Z6924,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1472 u30 30) u61 61),(R u57 Z2940 57),(R Z5146 u84 84)⟩,⟨⟨(R u76 Z596 76),(R (R (R Z7448 u40 40) u80 80) u104 104),(R u76 Z596 76),(R u76 Z596 76)⟩,(R Z1842 u52 52),Z3495,Z5371⟩,⟨Z928,Z2216,Z3830,(R (R (R Z5671 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5862 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1282,(R u118 (R u116 Z2599 116) 118),Z4964⟩,⟨⟨(R u71 Z366 71),(R (R Z7017 u40 40) u104 104),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u96 Z1637 96),(R u57 Z3022 57),(R (R (R Z5182 u63 63) u84 84) u127 127)⟩,⟨⟨Z657,Z7605,Z657,Z657⟩,(R (R (R Z1950 u40 40) u46 46) u54 54),Z3570,(R (R Z5411 u63 63) u127 127)⟩,⟨Z984,Z2254,Z4064,(R (R (R Z5707 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z6759 u40 40) u104 104),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1363,(R u116 Z2703 116),Z5052⟩,⟨⟨(R Z461 u12 12),Z7087,(R Z461 u12 12),(R Z461 u12 12)⟩,(R u65 Z1704 65),(R u64 (R u62 Z3276 62) 64),Z5262⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z7707 u40 40) u104 104),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,Z2083,Z3658,(R (R Z5487 u63 63) u127 127)⟩,⟨Z1077,(R (R Z2320 u46 46) u61 61),(R (R Z4250 u63 63) u127 127),(R (R Z5752 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5788 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1163 71),(R Z2451 u127 127),Z4614⟩,⟨⟨Z298,(R (R Z6858 u40 40) u104 104),Z298,Z298⟩,(R u76 Z1423 76),(R u126 (R u118 Z2813 118) 126),(R Z5096 u84 84)⟩,⟨⟨(R u76 Z529 76),(R (R Z7283 u40 40) u104 104),(R u76 Z529 76),(R u76 Z529 76)⟩,Z1788,Z3417,(R (R Z5312 u63 63) u127 127)⟩,⟨⟨Z899,(R (R Z7823 u40 40) u104 104),Z899,Z899⟩,Z2177,Z3776,Z5574⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5836 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1239 57),(R u121 Z2547 121),(R Z4912 u84 84)⟩,⟨⟨(R u71 Z331 71),(R Z6936 u80 80),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1495 u94 94) u125 125),(R u57 Z2947 57),(R Z5151 u84 84)⟩,⟨⟨Z609,Z7493,Z609,Z609⟩,Z1897,Z3509,Z5380⟩,⟨Z958,Z2237,Z3840,(R (R (R Z5686 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5871 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1312 u58 58),(R Z2637 u52 52),(R (R (R Z5001 u63 63) u100 100) u127 127)⟩,⟨⟨(R u1 Z401 1),Z7058,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R u121 Z3046 121),(R (R (R Z5191 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z7613 u40 40) u104 104),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,(R u118 Z1969 118),Z3583,Z5429⟩,⟨Z1023,Z2271,(R Z4130 u84 84),Z5719⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z6788 u40 40) u80 80) u104 104),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1384,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨(R u76 Z469 76),Z7110,(R u76 Z469 76),(R u76 Z469 76)⟩,Z1726,Z3321,Z5275⟩,⟨⟨(R u65 Z843 65),(R (R Z7743 u40 40) u104 104),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2112 121),Z3675,Z5496⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z2342 u110 110) u125 125),(R (R Z4312 u63 63) u127 127),(R (R Z5760 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5804,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1171 71),Z2461,Z4652⟩,⟨⟨(R u71 Z318 71),(R (R Z6875 u40 40) u104 104),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u76 Z1430 76),(R u118 Z2821 118),(R Z5113 u84 84)⟩,⟨⟨(R u76 Z580 76),(R Z7300 u80 80),(R u76 Z580 76),(R u76 Z580 76)⟩,(R Z1813 u100 100),Z3425,(R (R Z5339 u63 63) u127 127)⟩,⟨(R Z913 u84 84),(R (R Z2187 u110 110) u122 122),Z3783,(R (R Z5586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5846 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1268 121),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z335 7),Z6949,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1553,(R u121 Z2957 121),(R Z5162 u84 84)⟩,⟨⟨Z646,Z7523,Z646,Z646⟩,Z1920,Z3530,(R (R Z5389 u63 63) u127 127)⟩,⟨Z971,Z2242,Z3859,(R Z5694 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6716 u80 80),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1328,(R u116 Z2645 116),Z5022⟩,⟨⟨(R u65 Z422 65),Z7064,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1689 65),(R u121 Z3060 121),Z5206⟩,⟨⟨(R u7 Z723 7),(R (R Z7623 u40 40) u104 104),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u7 Z1992 7),Z3593,Z5462⟩,⟨Z1060,(R u76 Z2278 76),(R Z4162 u84 84),Z5732⟩⟩,⟨⟨⟨Z267,Z6803,Z267,Z267⟩,Z1391,Z2735,(R (R Z5076 u84 84) u100 100)⟩,⟨⟨(R u76 Z478 76),(R (R Z7147 u40 40) u104 104),(R u76 Z478 76),(R u76 Z478 76)⟩,Z1755,Z3353,(R (R Z5284 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),Z7753,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2121 121),Z3708,(R (R Z5505 u63 63) u127 127)⟩,⟨Z1105,(R Z2347 u125 125),(R (R Z4418 u63 63) u127 127),Z5769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5776,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u118 Z1118 118),Z2429,Z4546⟩,⟨⟨Z290,Z6817,Z290,Z290⟩,Z1398,(R Z2771 u125 125),(R Z5082 u84 84)⟩,⟨⟨Z485,Z7212,Z485,Z485⟩,Z1763,Z3375,(R (R Z5297 u63 63) u127 127)⟩,⟨⟨Z875,(R (R Z7762 u40 40) u104 104),Z875,Z875⟩,Z2136,Z3716,Z5538⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5815 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1210 96),(R u57 Z2509 57),Z4688⟩,⟨⟨(R u71 Z324 71),(R (R Z6896 u40 40) u104 104),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1447,Z2878,(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127)⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R (R Z7406 u40 40) u80 80) u104 104),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,Z1827,Z3471,(R (R (R Z5362 u63 63) u100 100) u127 127)⟩,⟨Z919,Z2198,Z3805,(R Z5668 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5858,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 Z1277 121),(R u116 Z2589 116),Z4946⟩,⟨⟨(R u7 Z342 7),(R (R Z6996 u40 40) u104 104),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u96 Z1584 96),Z3018,(R (R (R Z5177 u63 63) u84 84) u127 127)⟩,⟨⟨Z652,(R (R Z7557 u40 40) u104 104),Z652,Z652⟩,Z1931,Z3566,Z5406⟩,⟨Z978,Z2248,Z3875,(R Z5703 u100 100)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z6735,(R Z165 u12 12),(R Z165 u12 12)⟩,Z1341,(R u116 Z2693 116),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R u65 Z431 65),Z7082,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u65 Z1700 65),(R u116 Z3117 116),Z5229⟩,⟨⟨(R u71 Z751 71),(R (R Z7668 u40 40) u104 104),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2022 71),Z3644,Z5474⟩,⟨Z1074,Z2295,(R (R (R Z4186 u63 63) u84 84) u127 127),Z5748⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5784,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u7 Z1146 7),(R Z2448 u127 127),Z4582⟩,⟨⟨Z295,Z6847,Z295,Z295⟩,(R (R Z1419 u12 12) u32 32),(R u126 (R u118 Z2807 118) 126),(R (R (R Z5087 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z514 u12 12),(R (R Z7252 u40 40) u104 104),(R Z514 u12 12),(R Z514 u12 12)⟩,Z1770,Z3412,Z5308⟩,⟨⟨Z887,(R (R Z7808 u40 40) u104 104),Z887,Z887⟩,(R (R Z2159 u46 46) u58 58),Z3756,Z5557⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5831 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u96 Z1228 96),(R u121 Z2538 121),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R u71 Z328 71),Z6925,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1484,(R u57 Z2941 57),(R (R (R Z5147 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R (R Z7463 u40 40) u80 80) u104 104),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,Z1871,Z3498,(R (R Z5372 u63 63) u127 127)⟩,⟨Z935,Z2221,Z3833,(R Z5673 u100 100)⟩⟩,⟨⟨⟨Z87,(R (R Z5865 u63 63) u127 127),Z87,Z87⟩,Z1288,(R u116 Z2602 116),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u1 Z389 1),(R (R Z7028 u40 40) u104 104),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R u57 Z3032 57),(R (R (R Z5186 u63 63) u84 84) u127 127)⟩,⟨⟨Z663,Z7606,Z663,Z663⟩,(R u118 Z1956 118),Z3572,(R (R Z5414 u63 63) u127 127)⟩,⟨Z987,Z2256,Z4096,Z5710⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6764 u80 80),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1364,(R u116 (R Z2713 u100 100) 116),(R (R Z5053 u63 63) u127 127)⟩,⟨⟨(R Z462 u12 12),(R (R Z7090 u40 40) u104 104),(R Z462 u12 12),(R Z462 u12 12)⟩,Z1712,(R u64 (R u62 Z3278 62) 64),(R (R Z5267 u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),(R (R Z7713 u40 40) u104 104),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u57 Z2086 57),Z3661,Z5488⟩,⟨Z1079,Z2334,Z4288,Z5757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5795 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1165 71),(R Z2452 u127 127),(R (R Z4618 u63 63) u127 127)⟩,⟨⟨(R u7 Z314 7),(R (R Z6864 u40 40) u104 104),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1424,(R u126 (R u118 Z2815 118) 126),(R Z5100 u84 84)⟩,⟨⟨Z545,(R (R Z7284 u40 40) u104 104),Z545,Z545⟩,Z1791,Z3418,Z5321⟩,⟨⟨Z907,(R (R Z7824 u40 40) u104 104),Z907,Z907⟩,(R (R Z2183 u110 110) u122 122),Z3778,Z5575⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5837 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u57 Z1242 57),(R u121 Z2548 121),(R Z4914 u84 84)⟩,⟨⟨(R u71 Z332 71),(R Z6938 u80 80),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1496 u94 94) u125 125),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5154 u84 84)⟩,⟨⟨Z628,(R (R Z7496 u40 40) u104 104),Z628,Z628⟩,Z1899,Z3517,(R (R Z5381 u63 63) u127 127)⟩,⟨(R Z964 u84 84),Z2238,Z3841,(R Z5689 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5872 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1313 u30 30) u58 58),(R u116 Z2640 116),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R u65 Z415 65),Z7060,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1659,(R u121 Z3047 121),(R (R (R Z5192 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z7615,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,(R (R Z1972 u104 104) u110 110),Z3585,(R (R (R Z5453 u63 63) u100 100) u127 127)⟩,⟨Z1032,(R u76 Z2272 76),(R (R Z4142 u84 84) u100 100),(R (R Z5724 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6793,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1388,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z5059 u84 84)⟩,⟨⟨(R u76 Z470 76),Z7120,(R u76 Z470 76),(R u76 Z470 76)⟩,Z1729,Z3323,(R (R Z5276 u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),Z7747,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2115 121),Z3677,(R (R Z5498 u63 63) u127 127)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z2344 u110 110) u125 125),Z4332,Z5766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5806 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1172 71),(R (R (R Z2501 u104 104) u110 110) u128 128),Z4666⟩,⟨⟨(R u71 Z319 71),(R (R Z6877 u40 40) u104 104),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u96 (R u76 Z1432 76) 96),Z2826,(R (R (R Z5114 u63 63) u84 84) u127 127)⟩,⟨⟨(R u76 Z581 76),(R (R (R Z7302 u40 40) u80 80) u104 104),(R u76 Z581 76),(R u76 Z581 76)⟩,(R Z1814 u100 100),Z3428,(R Z5352 u100 100)⟩,⟨(R Z914 u84 84),(R (R Z2188 u110 110) u122 122),Z3784,(R Z5661 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5849 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1270 121),(R (R Z2584 u52 52) u58 58),Z4921⟩,⟨⟨(R u7 Z336 7),Z6951,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1565,(R u121 Z2961 121),(R (R (R Z5164 u63 63) u84 84) u127 127)⟩,⟨⟨Z647,(R (R Z7526 u40 40) u104 104),Z647,Z647⟩,Z1921,Z3531,Z5395⟩,⟨Z972,Z2243,Z3861,(R Z5696 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z6726 u40 40) u104 104),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1336 u94 94) u122 122),(R u116 Z2646 116),Z5027⟩,⟨⟨(R u65 Z424 65),(R Z7072 u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u65 Z1692 65),Z3071,(R (R Z5207 u63 63) u127 127)⟩,⟨⟨(R u71 Z742 71),(R (R Z7624 u40 40) u104 104),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1995 7),Z3594,(R (R Z5463 u63 63) u127 127)⟩,⟨Z1067,(R u76 Z2281 76),(R Z4164 u84 84),(R (R Z5737 u63 63) u127 127)⟩⟩,⟨⟨⟨Z268,Z6806,Z268,Z268⟩,Z1392,(R (R Z2741 u54 54) u61 61),(R Z5077 u84 84)⟩,⟨⟨(R u76 Z479 76),(R (R Z7153 u40 40) u104 104),(R u76 Z479 76),(R u76 Z479 76)⟩,(R Z1759 u100 100),Z3355,Z5290⟩,⟨⟨(R u65 Z854 65),(R (R Z7754 u40 40) u104 104),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u121 Z2123 121),Z3710,(R (R Z5507 u63 63) u127 127)⟩,⟨(R u118 Z1106 118),Z2401,(R (R Z4420 u63 63) u127 127),Z5770⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5777,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u118 Z1121 118),Z2431,(R (R Z4550 u63 63) u127 127)⟩,⟨⟨Z291,(R (R Z6824 u40 40) u104 104),Z291,Z291⟩,Z1403,(R u126 (R u118 Z2800 118) 126),(R Z5083 u84 84)⟩,⟨⟨Z491,Z7219,Z491,Z491⟩,(R Z1764 u100 100),Z3382,Z5301⟩,⟨⟨Z877,Z7765,Z877,Z877⟩,Z2138,Z3733,Z5544⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5816 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1217 96),(R u57 Z2512 57),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨(R u71 Z325 71),(R (R Z6912 u40 40) u104 104),(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R Z1469 u30 30) u61 61),(R u118 (R u116 Z2917 116) 118),(R Z5138 u84 84)⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R (R Z7418 u40 40) u80 80) u104 104),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,Z1833,Z3472,Z5363⟩,⟨Z922,Z2207,Z3806,(R Z5669 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5859 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u121 Z1279 121),(R u116 Z2590 116),Z4950⟩,⟨⟨(R u71 Z361 71),Z7009,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u96 Z1585 96),(R u57 Z3020 57),(R Z5180 u84 84)⟩,⟨⟨Z653,(R (R Z7583 u40 40) u104 104),Z653,Z653⟩,(R (R (R Z1945 u40 40) u46 46) u54 54),Z3568,(R (R Z5407 u63 63) u127 127)⟩,⟨Z981,Z2250,Z3881,(R (R (R Z5704 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z6737,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1349,(R u116 Z2694 116),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z440,Z7084,Z440,Z440⟩,(R u65 Z1701 65),(R (R Z3120 u122 122) u128 128),(R Z5256 u100 100)⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z7692 u40 40) u104 104),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,(R u71 Z2023 71),Z3653,(R (R Z5480 u63 63) u127 127)⟩,⟨Z1075,(R (R Z2316 u46 46) u61 61),(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R Z5749 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5785 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1158 71),Z2449,(R (R Z4586 u63 63) u127 127)⟩,⟨⟨Z296,Z6856,Z296,Z296⟩,(R (R Z1420 u12 12) u32 32),(R u126 (R u118 Z2809 118) 126),(R Z5093 u84 84)⟩,⟨⟨(R Z515 u12 12),(R (R Z7267 u40 40) u104 104),(R Z515 u12 12),(R Z515 u12 12)⟩,Z1771,Z3413,(R (R Z5309 u63 63) u127 127)⟩,⟨⟨Z888,(R (R Z7809 u40 40) u104 104),Z888,Z888⟩,(R (R Z2161 u46 46) u58 58),Z3763,(R (R Z5565 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5833,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1231 u84 84),(R u121 Z2541 121),(R Z4904 u84 84)⟩,⟨⟨(R u71 Z329 71),(R (R Z6927 u40 40) u104 104),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1485,(R u57 Z2945 57),(R Z5148 u84 84)⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R (R Z7469 u40 40) u80 80) u104 104),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,Z1879,Z3501,Z5375⟩,⟨Z938,Z2224,Z3835,(R Z5676 u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z5868 u63 63) u127 127),Z88,Z88⟩,(R (R Z1310 u30 30) u58 58),Z2613,(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R u1 Z392 1),(R (R Z7048 u40 40) u104 104),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R u57 Z3033 57),(R Z5188 u84 84)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z7607 u40 40) u104 104),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1957,Z3575,(R (R Z5416 u63 63) u127 127)⟩,⟨(R Z992 u52 52),Z2259,(R (R Z4118 u63 63) u127 127),Z5715⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z6774 u40 40) u104 104),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1378,(R u116 (R Z2714 u84 84) 116),Z5054⟩,⟨⟨(R Z464 u12 12),Z7096,(R Z464 u12 12),(R Z464 u12 12)⟩,Z1723,Z3317,Z5270⟩,⟨⟨(R u1 Z823 1),(R (R Z7723 u40 40) u104 104),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u57 Z2089 57),Z3663,Z5492⟩,⟨Z1088,Z2336,Z4292,Z5758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5796,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1167 71),(R Z2453 u127 127),(R (R Z4646 u63 63) u127 127)⟩,⟨⟨(R u7 Z316 7),(R (R Z6869 u40 40) u104 104),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u96 (R u76 Z1426 76) 96),(R u126 (R u118 Z2816 118) 126),(R (R (R Z5101 u63 63) u84 84) u127 127)⟩,⟨⟨(R u76 Z575 76),(R Z7297 u80 80),(R u76 Z575 76),(R u76 Z575 76)⟩,Z1803,Z3422,Z5325⟩,⟨⟨(R Z911 u84 84),(R (R Z7834 u40 40) u104 104),(R Z911 u84 84),(R Z911 u84 84)⟩,(R (R Z2185 u110 110) u122 122),Z3780,Z5582⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5840,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u57 Z1248 57),Z2560,(R Z4915 u84 84)⟩,⟨⟨(R u71 Z333 71),(R Z6939 u80 80),(R u71 Z333 71),(R u71 Z333 71)⟩,(R (R Z1497 u94 94) u125 125),(R u121 Z2955 121),(R Z5155 u84 84)⟩,⟨⟨Z631,Z7498,Z631,Z631⟩,Z1902,Z3521,Z5387⟩,⟨(R Z966 u84 84),Z2239,Z3854,(R Z5690 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6713,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1314 u30 30) u58 58),(R u116 Z2642 116),Z5019⟩,⟨⟨(R u65 Z418 65),Z7061,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u1 Z1663 1),(R u121 Z3048 121),Z5194⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z7618 u40 40) u104 104),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,Z1977,Z3586,Z5454⟩,⟨Z1044,Z2274,(R Z4150 u84 84),Z5730⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6795,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1389,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z5066 u84 84)⟩,⟨⟨Z473,(R (R Z7123 u40 40) u104 104),Z473,Z473⟩,Z1743,Z3351,Z5279⟩,⟨⟨(R u65 Z849 65),(R (R Z7749 u40 40) u104 104),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2117 121),Z3679,(R (R Z5502 u63 63) u127 127)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z2345 u110 110) u125 125),Z4344,(R (R Z5767 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5810 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u71 Z1175 71),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R u71 Z320 71),Z6885,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u96 Z1433 96),(R Z2872 u127 127),(R (R Z5127 u84 84) u100 100)⟩,⟨⟨(R u76 Z582 76),(R Z7303 u80 80),(R u76 Z582 76),(R u76 Z582 76)⟩,(R Z1815 u100 100),Z3458,(R Z5353 u100 100)⟩,⟨Z915,Z2189,Z3786,(R (R (R Z5662 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5850,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1271 121),(R (R Z2585 u54 54) u58 58),Z4931⟩,⟨⟨(R u7 Z337 7),(R (R Z6954 u40 40) u104 104),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u96 Z1580 96),(R u121 Z2962 121),(R Z5170 u84 84)⟩,⟨⟨Z649,Z7540,Z649,Z649⟩,Z1922,Z3534,(R (R Z5396 u63 63) u127 127)⟩,⟨Z973,Z2244,Z3864,(R (R (R Z5697 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6732,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1337 u94 94) u122 122),(R u116 Z2647 116),Z5036⟩,⟨⟨(R u65 Z427 65),(R Z7074 u80 80),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u65 Z1694 65),(R u64 Z3077 64),Z5216⟩,⟨⟨(R u71 Z745 71),Z7636,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u71 Z2016 71),Z3596,Z5466⟩,⟨Z1070,(R u76 Z2284 76),(R Z4168 u84 84),Z5739⟩⟩,⟨⟨⟨Z269,Z6807,Z269,Z269⟩,Z1393,(R (R Z2744 u54 54) u61 61),(R Z5078 u84 84)⟩,⟨⟨(R u76 Z480 76),(R (R Z7163 u40 40) u104 104),(R u76 Z480 76),(R u76 Z480 76)⟩,(R Z1760 u100 100),Z3357,(R (R Z5291 u63 63) u127 127)⟩,⟨⟨(R u65 Z856 65),Z7756,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 Z2126 121),Z3712,(R (R Z5508 u63 63) u127 127)⟩,⟨Z1108,Z2402,(R Z4492 u100 100),Z5771⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16113 ok16113)
