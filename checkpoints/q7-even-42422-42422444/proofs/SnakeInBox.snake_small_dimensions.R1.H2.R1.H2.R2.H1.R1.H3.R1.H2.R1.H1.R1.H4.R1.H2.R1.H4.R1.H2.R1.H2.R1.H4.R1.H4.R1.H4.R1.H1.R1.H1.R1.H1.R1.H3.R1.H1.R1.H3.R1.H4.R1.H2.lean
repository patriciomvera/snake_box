import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s30017 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100064886702120) (lf 57349) (lf 57349)) (node (lf 88859811084653856798556166) (lf 9371810766343270563868) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843418185) (lf 8634058116775067467840) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792259289136) (lf 8191264172823892541452) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1155085) (lf 105562176553024) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 128649974579240) (lf 1450033) (lf 1450033)) (node (lf 1777877) (lf 8486511200076538052698) (lf 1777877) (lf 1777877)) (node (lf 3293455) (lf 6493992586751244533782) (lf 3293455) (lf 3293455))) (node (node (lf 14161240211) (lf 1080949679992307736) (lf 14161240211) (lf 14161240211)) (node (lf 12752142490) (lf 1144008871808434220) (lf 12752142490) (lf 12752142490)) (node (lf 123709622460577) (lf 855771899257929760) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227975) (lf 828759099599880230) (lf 3227975) (lf 3227975))) (node (node (lf 2214846491) (lf 126450682920984) (lf 2214846491) (lf 2214846491)) (node (lf 12027628456416746422278) (lf 1053962166686400564) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1974505) (lf 1071965572093034566) (lf 1974505) (lf 1974505)) (node (lf 3482023) (lf 8560262135479863541828) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204359) (lf 94562832187403) (lf 1204359) (lf 1204359)) (node (lf 1333122667527872550) (lf 8855419025868775440412) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 1745107) (lf 1035944469373550664) (lf 1745107) (lf 1745107)) (node (lf 974947) (lf 7969714097152671875092) (lf 974947) (lf 974947))) (node (node (lf 647179) (lf 123151745351687) (lf 647179) (lf 647179)) (node (lf 132504104607919) (lf 1035947767908483112) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610245066907) (lf 720652915320291340) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 7231844337501482516506) (lf 3244315) (lf 3244315))) (node (node (lf 116558702747780) (lf 864785690750451736) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953575599) (lf 8634112148975479734316) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 1071946880395362340) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 8560172046994641551398) (lf 3490125) (lf 3490125))) (node (node (lf 12819095703) (lf 1053968763756265496) (lf 12819095703) (lf 12819095703)) (node (lf 12101460473106039095364) (lf 100060658991158) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1071986469458493610) (lf 6051198665889813790732) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3441023))) (node (node (node (lf 10000343173) (lf 1144008872681259052) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 100059182432296) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530437) (lf 1144042956669141064) (lf 119311307530437) (lf 119311307530437)) (node (lf 1769656) (lf 8560036929110215540756) (lf 1769656) (lf 1769656))) (node (node (lf 1695919) (lf 1035944469373550603) (lf 1695919) (lf 1695919)) (node (lf 1466531) (lf 1008900880973856812) (lf 1466531) (lf 1466531)) (node (lf 69825498701915) (lf 792714907404861460) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326247) (lf 8560027928508030550048) (lf 3326247) (lf 3326247))) (node (node (lf 1269787) (lf 123151745187864) (lf 1269787) (lf 1269787)) (node (lf 4362592289) (lf 105557948629044) (lf 4362592289) (lf 4362592289)) (node (lf 1892455) (lf 101166882029616) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 8560145030894435418160) (lf 3440987) (lf 3440987))) (node (node (lf 864779649745649808) (lf 1080949679992406044) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 42336231399437) (lf 8855392018564662329398) (lf 42336231399437) (lf 42336231399437)) (node (lf 110620845065368920025317422) (lf 6493929530858903093260) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 105562444922904))) (node (node (node (lf 1630343) (lf 126450682724363) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 1035927976698888232) (lf 7449485359) (lf 7449485359)) (node (lf 14967005383) (lf 1053968763756265548) (lf 14967005383) (lf 14967005383)) (node (lf 3318163) (lf 7674728321559367811092) (lf 3318163) (lf 3318163))) (node (node (lf 11879587985) (lf 1053968763756265483) (lf 11879587985) (lf 11879587985)) (node (lf 101717107859607) (lf 8855301941074556616748) (lf 101717107859607) (lf 101717107859607)) (node (lf 9371954918371161129118) (lf 855766401699790870) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3359031) (lf 7969930276531855818784) (lf 3359031) (lf 3359031))) (node (node (lf 2214830093) (lf 981890277923356696) (lf 2214830093) (lf 2214830093)) (node (lf 13356277955) (lf 139646433034292) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 936853185225162814) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408231) (lf 1071971072872398928) (lf 3408231) (lf 3408231))) (node (node (lf 12013854883) (lf 1053928081825628188) (lf 12013854883) (lf 12013854883)) (node (lf 7449731143) (lf 1035933474257174592) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452463) (lf 7969732107153134878732) (lf 140203773452463) (lf 140203773452463)) (lf 85765396856843)))) (node (node (node (node (lf 286731) (lf 9328754728) (lf 286731) (lf 286731)) (node (lf 127005338427555) (lf 1008892084880998428) (lf 127005338427555) (lf 127005338427555)) (node (lf 101553901283135817486237712) (lf 8855446067257749012544) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192074449) (lf 6051207677487115059220) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 81000834017453136398098442) (lf 981890277923356683) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055115281) (lf 119852807847976) (lf 26941055115281) (lf 26941055115281)) (node (lf 52232909905995) (lf 8634112174264247173210) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162391) (lf 6494019608349008805910) (lf 3162391) (lf 3162391))) (node (node (lf 29139004497941) (lf 105557411561496) (lf 29139004497941) (lf 29139004497941)) (node (lf 532533) (lf 8634031084182186917932) (lf 532533) (lf 532533)) (node (lf 1013431976446263456) (lf 972865489569775648) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3408201) (lf 882806693175001126) (lf 3408201) (lf 3408201))) (node (node (lf 2080595991) (lf 981901273039798296) (lf 2080595991) (lf 2080595991)) (node (lf 15503777987) (lf 1053965465221333044) (lf 15503777987) (lf 15503777987)) (node (lf 1630363545429098538) (lf 972891877848842320) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3391859) (lf 8560289158177139441734) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335435) (lf 94567328743468) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 8855473069064303984668) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1794259) (lf 1035947767908483144) (lf 1794259) (lf 1794259)) (node (lf 811059) (lf 6493992585651732906004) (lf 811059) (lf 811059))) (node (node (lf 1187975) (lf 131950724382792) (lf 1187975) (lf 1187975)) (node (lf 132504104607889) (lf 1053965465221333032) (lf 132504104607889) (lf 132504104607889)) (node (lf 999920078253867162) (lf 792710509358350348) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178785) (lf 7969714100451206758426) (lf 3178785) (lf 3178785))) (node (node (lf 10256632915856673923078) (lf 981879282806915096) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 140200686117039) (lf 9371999926323713490988) (lf 140200686117039) (lf 140200686117039)) (node (lf 15638225093) (lf 882796795557085222) (lf 15638225093) (lf 15638225093)) (node (lf 3260753) (lf 7969930279830390702118) (lf 3260753) (lf 3260753))) (node (node (lf 35736342732825) (lf 1144042956669141016) (lf 35736342732825) (lf 35736342732825)) (node (lf 58829979623499) (lf 1035927976699035702) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941739) (lf 828743704692031500) (lf 1941739) (lf 1941739)) (lf 100064618266635))) (node (node (node (lf 11074117765) (lf 4832264203) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 116553870114856) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307415701) (lf 1035944469373550668) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438225983) (lf 7674638249566820237332) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3288473613) (lf 1008926172627337306) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 819749695013699628) (lf 1499191) (lf 1499191)) (node (lf 15101321435) (lf 891794099207192596) (lf 15101321435) (lf 15101321435)) (node (lf 3260715) (lf 8781397864592202580000) (lf 3260715) (lf 3260715))) (node (node (lf 10671595675) (lf 139646432870424) (lf 10671595675) (lf 10671595675)) (node (lf 106115691389105) (lf 1008911876090232884) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808136231) (lf 936845488643768368) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244383) (lf 8781587024572645507120) (lf 3244383) (lf 3244383))) (node (node (lf 1008911880453079184) (lf 774704902646890524) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1495239061920104460) (lf 8486511180285328752694) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192090831) (lf 7010456379322219577356) (lf 132507192090831) (lf 132507192090831)) (lf 9060319256))) (node (node (node (lf 9195012228) (lf 131948911951883) (lf 9195012228) (lf 9195012228)) (node (lf 7449468967) (lf 954868679756480552) (lf 7449468967) (lf 7449468967)) (node (lf 122060287918278) (lf 1144046255204073548) (lf 122060287918278) (lf 122060287918278)) (node (lf 3514795) (lf 8560181044298291658772) (lf 3514795) (lf 3514795))) (node (node (lf 1204243) (lf 1144046255204073483) (lf 1204243) (lf 1204243)) (node (lf 855785096552530086) (lf 981879282807144492) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1585320401457315920) (lf 972859992011636758) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522871) (lf 828753601907441700) (lf 3522871) (lf 3522871))) (node (node (lf 121506840682651) (lf 1080969471201902616) (lf 121506840682651) (lf 121506840682651)) (node (lf 13624729795) (lf 126450682921012) (lf 13624729795) (lf 13624729795)) (node (lf 1071984270166999206) (lf 891820487486259268) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3359083) (lf 8560172060188781084734) (lf 3359083) (lf 3359083))) (node (node (lf 1351717) (lf 819740898920677404) (lf 1351717) (lf 1351717)) (node (lf 14966989007) (lf 954868679756578880) (lf 14966989007) (lf 14966989007)) (node (lf 9372026984762365821102) (lf 7969759128750899150860) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 85766739034123)))) (node (node (node (node (lf 548899) (lf 126452897726504) (lf 548899) (lf 548899)) (node (lf 1035927981061849222) (lf 1144000075715379228) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131956429430990) (lf 9372026958916594040896) (lf 131956429430990) (lf 131956429430990)) (node (lf 132507057856689) (lf 7305604288900155785236) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6346382602072256233604) (lf 1080969471201902603) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446953) (lf 139646433067048) (lf 62126769446953) (lf 62126769446953)) (node (lf 1558297154224209946) (lf 9372026973210245202010) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293463) (lf 7969786155846221561878) (lf 3293463) (lf 3293463))) (node (node (lf 46732801122309) (lf 119852807553048) (lf 46732801122309) (lf 46732801122309)) (node (lf 434205) (lf 8486484153190006341676) (lf 434205) (lf 434205)) (node (lf 6913024067) (lf 792723703497883684) (lf 6913024067) (lf 6913024067)) (node (lf 3162443) (lf 972878685722574886) (lf 3162443) (lf 3162443))) (node (node (lf 6375858207) (lf 1144030862041055256) (lf 6375858207) (lf 6375858207)) (node (lf 57729259987013) (lf 1080990361923141684) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407546245323) (lf 999917873659625560) (lf 131407546245323) (lf 131407546245323)) (node (lf 3252619) (lf 8191327260602071187536) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597603) (lf 1008900883591462956) (lf 1597603) (lf 1597603)) (node (lf 15772000427) (lf 94563100622888) (lf 15772000427) (lf 15772000427)) (node (lf 14698569875) (lf 1035951066443415624) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 7969732111551181389844) (lf 1728691) (lf 1728691))) (node (node (lf 1302667) (lf 126452897726540) (lf 1302667) (lf 1302667)) (node (lf 8855301943827497320592) (lf 1080990361923141672) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101305051) (lf 936825697434468364) (lf 15101305051) (lf 15101305051)) (node (lf 3326241) (lf 7453250302382673575962) (lf 3326241) (lf 3326241))) (node (node (lf 819742003734659206) (lf 1080958476085461016) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325175) (lf 100060658843700) (lf 17114325175) (lf 17114325175)) (node (lf 15906709669) (lf 999890385868931110) (lf 15906709669) (lf 15906709669)) (node (lf 3391829) (lf 8560289140584953397286) (lf 3391829) (lf 3391829))) (node (node (lf 53330676293657) (lf 819740897712603164) (lf 53330676293657) (lf 53330676293657)) (node (lf 129207314768067) (lf 954863182198439990) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941677) (lf 7453151215494289850380) (lf 1941677) (lf 1941677)) (lf 85771235328024))) (node (node (node (lf 13221798021) (lf 116557292929076) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907620) (lf 128649974415400) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 972894631594852500) (lf 1008926169741606988) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1720444884026638398) (lf 882806691967041556) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 5436219409) (lf 1144034160575987723) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578646) (lf 8633895976193365557292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321375) (lf 999880490264281108) (lf 15101321375) (lf 15101321375)) (node (lf 3244337) (lf 7674638256163890004000) (lf 3244337) (lf 3244337))) (node (node (lf 14698127515) (lf 954863182198259736) (lf 14698127515) (lf 14698127515)) (node (lf 106115624272048) (lf 1144019866924613684) (lf 106115624272048) (lf 106115624272048)) (node (lf 108203214782563847118569510) (lf 108864000294982) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3375457) (lf 891817192172601406) (lf 3375457) (lf 3375457))) (node (node (lf 2885984291) (lf 819740897712701468) (lf 2885984291) (lf 2885984291)) (node (lf 5436465227) (lf 9371981917422762115126) (lf 5436465227) (lf 5436465227)) (node (lf 132507192058031) (lf 7969687071156861091852) (lf 132507192058031) (lf 132507192058031)) (lf 119852807421963))) (node (node (node (lf 106507) (lf 100060658843659) (lf 106507) (lf 106507)) (node (lf 12819243183) (lf 1053947873035026472) (lf 12819243183) (lf 12819243183)) (node (lf 122059885166742) (lf 8486511196778003169364) (lf 122059885166742) (lf 122059885166742)) (node (lf 3244301) (lf 8560226080294565445652) (lf 3244301) (lf 3244301))) (node (node (lf 10134659219) (lf 819740897712504856) (lf 10134659219) (lf 10134659219)) (node (lf 855784546461073558) (lf 1080958476085690412) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123710025212121) (lf 882790198487318554) (lf 123710025212121) (lf 123710025212121)) (node (lf 3506497) (lf 855785095276511268) (lf 3506497) (lf 3506497))) (node (node (lf 88521223348365) (lf 119852807815192) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 981901273039798324) (lf 15235375299) (lf 15235375299)) (node (lf 1908841) (lf 999906878543347780) (lf 1908841) (lf 1908841)) (node (lf 3506539) (lf 7969930293024530235454) (lf 3506539) (lf 3506539))) (node (node (lf 11611185315) (lf 864776895194464284) (lf 11611185315) (lf 11611185315)) (node (lf 16040714443) (lf 8043735284817523802176) (lf 16040714443) (lf 16040714443)) (node (lf 62129856913489) (lf 882806691430170636) (lf 62129856913489) (lf 62129856913489)) (lf 954848892238331932)))) (node (node (node (node (lf 1204357) (lf 131950724382760) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 8855392004271011168284) (lf 57727112241189) (lf 57727112241189)) (node (lf 1080987069898670224) (lf 126450682921032) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1085498367919587504) (lf 7010483405318030360596) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 774704907278172292) (lf 116553870278667) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 91882494649641645491191824) (lf 1053958868151468072) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610379350171) (lf 8855491120846208843872) (lf 122610379350171) (lf 122610379350171)) (node (lf 3473689) (lf 8560145016600784257046) (lf 3473689) (lf 3473689))) (node (node (lf 954848892909928580) (lf 131948911853592) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11732417495893667069982) (lf 8486511174787770613804) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1859779) (lf 936838891574001700) (lf 1859779) (lf 1859779)) (node (lf 3375437) (lf 7305766428382346068006) (lf 3375437) (lf 3375437))) (node (node (lf 14966595743) (lf 1035951066443415576) (lf 14966595743) (lf 14966595743)) (node (lf 48933703852101) (lf 1144046255204073524) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411962027) (lf 1071984263790706792) (lf 131407411962027) (lf 131407411962027)) (node (lf 3416479) (lf 8781695128555888640080) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483134469) (lf 1053936877918584843) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 1035922479140667432) (lf 1417261) (lf 1417261)) (node (lf 1531272257522516036) (lf 1053968763756265544) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986798647) (lf 7231871355800711905300) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433735) (lf 131950724382796) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 94562832252972) (lf 3691421747) (lf 3691421747)) (node (lf 15101304989) (lf 693635715602530324) (lf 15101304989) (lf 15101304989)) (node (lf 3211559) (lf 7674701303260138422298) (lf 3211559) (lf 3211559))) (node (node (lf 48930482233365) (lf 4832264216) (lf 48930482233365) (lf 48930482233365)) (node (lf 140200551833759) (lf 1035927976698888244) (lf 140200551833759) (lf 140200551833759)) (node (lf 129757943185572) (lf 882798994580340778) (lf 129757943185572) (lf 129757943185572)) (node (lf 3539285) (lf 936849888971980842) (lf 3539285) (lf 3539285))) (node (node (lf 106113677910173) (lf 954848888546983964) (lf 106113677910173) (lf 106113677910173)) (node (lf 1053962173196812426) (lf 1080963973643862070) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 69826572574823) (lf 8559955859918876213260) (lf 69826572574823) (lf 69826572574823)) (lf 9328558104))) (node (node (node (lf 581639) (lf 119856096297012) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 100060390408232) (lf 1433647) (lf 1433647)) (node (lf 14564352151) (lf 1035951066443415628) (lf 14564352151) (lf 14564352151)) (node (lf 17114579134) (lf 7674701299961603538964) (lf 17114579134) (lf 17114579134))) (node (node (lf 14026940557) (lf 1053965465221333003) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957927) (lf 8043645201829859950636) (lf 101717107957927) (lf 101717107957927)) (node (lf 140202699612367) (lf 738672811387944982) (lf 140202699612367) (lf 140202699612367)) (node (lf 3391797) (lf 936849888300892192) (lf 3391797) (lf 3391797))) (node (node (lf 18143888236565) (lf 1080963973643681816) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 123151745351732) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 122058139828318) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490145) (lf 936856486981271620) (lf 3490145) (lf 3490145))) (node (node (lf 11476967587) (lf 954848888547082268) (lf 11476967587) (lf 11476967587)) (node (lf 5302214727) (lf 105558217130048) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994831) (lf 7305631306099873546252) (lf 131407411994831) (lf 131407411994831)) (lf 128649974185995))) (node (node (node (lf 1155211) (lf 1053942375476805643) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 116553870278696) (lf 16040452267) (lf 16040452267)) (node (lf 48933972287513) (lf 9371981933915436531796) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162383) (lf 8781623037976501747732) (lf 3162383) (lf 3162383))) (node (node (lf 10403111059) (lf 954848888546885656) (lf 10403111059) (lf 10403111059)) (node (lf 12819259547) (lf 1008900880974053420) (lf 12819259547) (lf 12819259547)) (node (lf 123710025179297) (lf 738678308946083872) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227973) (lf 7969930278730879074340) (lf 3227973) (lf 3227973))) (node (node (lf 990879889489084564) (lf 131948912115736) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14295802051) (lf 1080980466318344244) (lf 14295802051) (lf 14295802051)) (node (lf 62129453998121) (lf 936857583271673926) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375473) (lf 8560289153779092930622) (lf 3375473) (lf 3375473))) (node (node (lf 56627600613411) (lf 8265006121918684200988) (lf 56627600613411) (lf 56627600613411)) (node (lf 1712209) (lf 8855392024062220468288) (lf 1712209) (lf 1712209)) (node (lf 1657386792662138960) (lf 7969849200743446724620) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1035913683047514123))))) (node (node (node (node (node (lf 90117) (lf 9060286504) (lf 90117) (lf 90117)) (node (lf 88859811120685952419553286) (lf 85767007830044) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 62128917192781) (lf 8855419045659984740416) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107241) (lf 8781559983183671934988) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 80999653353768227677749252) (lf 105558217064459) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416622125) (lf 131948912115752) (lf 35737416622125) (lf 35737416622125)) (node (lf 1843417) (lf 8634085152666482901082) (lf 1843417) (lf 1843417)) (node (lf 3326223) (lf 828753600967917590) (lf 3326223) (lf 3326223))) (node (node (lf 1220629) (lf 1144000075715018776) (lf 1220629) (lf 1220629)) (node (lf 12752076954) (lf 8043735273822407524396) (lf 12752076954) (lf 12752076954)) (node (lf 1013431976714764496) (lf 882793497022201888) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260743) (lf 7674638259462424887334) (lf 3260743) (lf 3260743))) (node (node (lf 2214846487) (lf 128649974611992) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 1080983764853276724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 936859782294929482) (lf 1925227) (lf 1925227)) (node (lf 3506545) (lf 7969930297422576746566) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1335431) (lf 94567328710700) (lf 1335431) (lf 1335431)) (node (lf 1333122667527872548) (lf 9371927859933582409756) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 14698586323) (lf 1080980466318344264) (lf 14698586323) (lf 14698586323)) (node (lf 974931) (lf 8560009907512451268628) (lf 974931) (lf 974931))) (node (node (lf 647199) (lf 123154362794056) (lf 647199) (lf 647199)) (node (lf 106114751766673) (lf 1080983764853276712) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245001371) (lf 738667313829806092) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 7305631313796454940698) (lf 3277083) (lf 3277083))) (node (node (lf 1237015) (lf 94562832187416) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 8855473077860397006892) (lf 12953575583) (lf 12953575583)) (node (lf 15772442819) (lf 792724803009511462) (lf 15772442819) (lf 15772442819)) (node (lf 3178833) (lf 7674737338654227218470) (lf 3178833) (lf 3178833))) (node (node (lf 14966579351) (lf 1080990361923141656) (lf 14966579351) (lf 14966579351)) (node (lf 12101532535098593321030) (lf 954863182198407222) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1062978719843958954) (lf 6124985642184786214924) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3473791))) (node (node (node (lf 11074084997) (lf 100064618266676) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 105557411659816) (lf 97318390292645) (lf 97318390292645)) (node (lf 117112149942421) (lf 1144046255204073544) (lf 117112149942421) (lf 117112149942421)) (node (lf 1941725) (lf 8781397857995132813332) (lf 1941725) (lf 1941725))) (node (node (lf 7600842271574581133446) (lf 1144030862041055243) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466515) (lf 1053936877918650412) (lf 1466515) (lf 1466515)) (node (lf 12913153249393756454942) (lf 101165002981396) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3424553) (lf 6494001599448057430048) (lf 3424553) (lf 3424553))) (node (node (lf 10404098780955983101962) (lf 126450682724376) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 35738356162593) (lf 105558217064500) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616135) (lf 855780695350951984) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473755) (lf 7969885249331675054128) (lf 3473755) (lf 3473755))) (node (node (lf 1008894837821505680) (lf 1144000075715117084) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535388872717) (lf 8265123229802647207990) (lf 44535388872717) (lf 44535388872717)) (node (lf 110621361578709332299202606) (lf 7453160222693544607756) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 9060286488))) (node (node (node (lf 79174032212100) (lf 128651921014836) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154468903) (lf 1053942375476805672) (lf 3154468903) (lf 3154468903)) (node (lf 14967005335) (lf 1080990361923141708) (lf 14967005335) (lf 14967005335)) (node (lf 3350935) (lf 7969876226739257507860) (lf 3350935) (lf 3350935))) (node (node (lf 14027071633) (lf 1080990363466727526) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841255) (lf 9371810775139363586092) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843297) (lf 882787999464062998) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 8191291205416773091360) (lf 3408183) (lf 3408183))) (node (node (lf 10477894764999764770828) (lf 1008911876090232856) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13624713411) (lf 116553870311476) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 972881982244192318) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424615) (lf 7305793463174249873470) (lf 3424615) (lf 3424615))) (node (node (lf 15235080355) (lf 1080949679992504348) (lf 15235080355) (lf 15235080355)) (node (lf 7449862223) (lf 1053947873035092032) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762366017742) (lf 828753600296828940) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 85771235524636)))) (node (node (node (node (lf 548875) (lf 116557292929064) (lf 548875) (lf 548875)) (node (lf 127005875298467) (lf 1035913683047874588) (lf 127005875298467) (lf 127005875298467)) (node (lf 101553901350691461298487312) (lf 9371954901322555981888) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507192074417) (lf 7010438369321756573716) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 86321394720901) (lf 1008911876090232843) (lf 86321394720901) (lf 86321394720901)) (node (lf 62125695672361) (lf 123151745384488) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232909840411) (lf 8855473103149164445786) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 7231916392896497319958) (lf 3211543) (lf 3211543))) (node (node (lf 46731190542357) (lf 4832165912) (lf 46731190542357) (lf 46731190542357)) (node (lf 532525) (lf 8855392013067104190508) (lf 532525) (lf 532525)) (node (lf 1013430876934635680) (lf 1044923083607834656) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3424585) (lf 891813892429758502) (lf 3424585) (lf 3424585))) (node (node (lf 4228112411) (lf 1035944469373550616) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177349128326) (lf 1080987063388209204) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545428901930) (lf 999913475613114448) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3424627) (lf 8781650087062056714310) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597579) (lf 981879285827190828) (lf 1597579) (lf 1597579)) (node (lf 10994736874783047434250) (lf 94561490010152) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728707) (lf 1053962166686400584) (lf 1728707) (lf 1728707)) (node (lf 1666396739890462770) (lf 7010501419716539875348) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302673) (lf 116553870311435) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 1080987063388209192) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999920078253801626) (lf 101164466110476) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211553) (lf 7453223280784909303834) (lf 3211553) (lf 3211553))) (node (node (lf 10256632915856606773254) (lf 1008900880973791256) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140200686117023) (lf 9372026947921477763116) (lf 140200686117023) (lf 140200686117023)) (node (lf 15638225061) (lf 891803994811842598) (lf 15638225061) (lf 15638225061)) (node (lf 3293521) (lf 8560226090190170095654) (lf 3293521) (lf 3293521))) (node (node (lf 53328528777241) (lf 1144046255204073496) (lf 53328528777241) (lf 53328528777241)) (node (lf 99739700883462732043010058) (lf 1053942375476953142) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726061) (lf 7010429357724455305228) (lf 15906726061) (lf 15906726061)) (lf 126452897726475))) (node (node (node (lf 13221601413) (lf 9328721972) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 119852807651368) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330671253) (lf 1053958868151468108) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884563640414) (lf 7969786154746709934100) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5435957261) (lf 1035947767908483083) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 819749695282135084) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202833862875) (lf 909808497716707348) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309867) (lf 7010555469509138186272) (lf 3309867) (lf 3309867))) (node (node (lf 120407194837147) (lf 864791188308672536) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389089) (lf 1035933474257109044) (lf 106115691389089) (lf 106115691389089)) (node (lf 108203214782563847118798918) (lf 972874285662797872) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277151) (lf 8781623053369664536624) (lf 3277151) (lf 3277151))) (node (node (lf 1008911880453062800) (lf 7822194192156302082076) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1495237412451287052) (lf 8634085132875273601078) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192090799) (lf 7231817308207136849932) (lf 132507192090799) (lf 132507192090799)) (lf 5100470283))) (node (node (node (lf 9664798854) (lf 131950724382772) (lf 9664798854) (lf 9664798854)) (node (lf 7449600047) (lf 981890277923356712) (lf 7449600047) (lf 7449600047)) (node (lf 122060287918230) (lf 8265123246295321624660) (lf 122060287918230) (lf 122060287918230)) (node (lf 3547567) (lf 7674755343157132083220) (lf 3547567) (lf 3547567))) (node (node (lf 1543675923) (lf 85764591550488) (lf 1543675923) (lf 1543675923)) (node (lf 855785096552530070) (lf 1008900880974020652) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1585320401457315872) (lf 1044917586049695766) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277119) (lf 7969759141945038684196) (lf 3277119) (lf 3277119))) (node (node (lf 86322065875085) (lf 1144019866924613656) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 128649974612020) (lf 14161600707) (lf 14161600707)) (node (lf 1044962122311188646) (lf 909834885995774020) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3391851) (lf 7674737351848366751806) (lf 3391851) (lf 3391851))) (node (node (lf 29140078370853) (lf 7822239228152575868956) (lf 29140078370853) (lf 29140078370853)) (node (lf 16040730831) (lf 981890277923455040) (lf 16040730831) (lf 16040730831)) (node (lf 9372026984762097385646) (lf 7453277316283856453644) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 85767007469579)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948911853575) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652230) (lf 954848888547278876) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 123159329751184) (lf 116553870311496) (lf 123159329751184) (lf 123159329751184)) (node (lf 132507057660081) (lf 7969687075554907602964) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 702640716170477700) (lf 1144019866924613643) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62125695639569) (lf 981901273039798312) (lf 62125695639569) (lf 62125695639569)) (node (lf 1558295504352788506) (lf 8634112177562782056544) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326231) (lf 855785094336987158) (lf 3326231) (lf 3326231))) (node (node (lf 83418980732527781374738436) (lf 123151745089560) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 368669) (lf 8634058105779951190060) (lf 368669) (lf 368669)) (node (lf 6913024035) (lf 101166076723236) (lf 6913024035) (lf 6913024035)) (node (lf 3195211) (lf 999900283486847014) (lf 3195211) (lf 3195211))) (node (node (lf 10805829787) (lf 1035947767908483096) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852103) (lf 1144040757645852724) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407546245291) (lf 1044953869933412440) (lf 131407546245291) (lf 131407546245291)) (node (lf 3449251) (lf 8560262142076933308496) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 1008900880973791243) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 954857684640038952) (lf 15772016811) (lf 15772016811)) (node (lf 1744981) (lf 1053965465221333064) (lf 1744981) (lf 1744981)) (node (lf 15168323762) (lf 6494001592850987663380) (lf 15168323762) (lf 15168323762))) (node (node (lf 1433739) (lf 126450682920971) (lf 1433739) (lf 1433739)) (node (lf 1080969475564880016) (lf 1080992560946429992) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14832853205) (lf 972854494453497868) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 7674611231267590848538) (lf 3195173) (lf 3195173))) (node (node (lf 18143619768341) (lf 1144008871808172056) (lf 18143619768341) (lf 18143619768341)) (node (lf 17114325167) (lf 954863182198259764) (lf 17114325167) (lf 17114325167)) (node (lf 15637979301) (lf 1044926382142717990) (lf 15637979301) (lf 15637979301)) (node (lf 3424597) (lf 8781650069469870669862) (lf 3424597) (lf 3424597))) (node (node (lf 87045020344130017658339344) (lf 864776894657396764) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 981897982089117834) (lf 981884780365316150) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 7674512144379207122956) (lf 1957999) (lf 1957999)) (lf 9060024344))) (node (node (node (lf 1105927) (lf 116553870114827) (lf 1105927) (lf 1105927)) (node (lf 1062946280693907596) (lf 131948911951912) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 990910679573102740) (lf 1035947767908483148) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 140203773386943) (lf 891813891221798932) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 9731940489) (lf 1144034161448697946) (lf 9731940489) (lf 9731940489)) (node (lf 11437512780695877238806) (lf 864785691287486508) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967070927) (lf 1044916486538067988) (lf 14967070927) (lf 14967070927)) (node (lf 3309873) (lf 7969786161343779700768) (lf 3309873) (lf 3309873))) (node (node (lf 14698111123) (lf 981884780365135896) (lf 14698111123) (lf 14698111123)) (node (lf 106115624272032) (lf 5100863540) (lf 106115624272032) (lf 106115624272032)) (node (lf 131407277777123) (lf 111063023550538) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408225) (lf 936853188446388286) (lf 3408225) (lf 3408225))) (node (node (lf 2886000675) (lf 864776894657495068) (lf 2886000675) (lf 2886000675)) (node (lf 5436465223) (lf 8855491097756464660534) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735759) (lf 6493974566855176880140) (lf 140203907735759) (lf 140203907735759)) (lf 123154362794008))) (node (node (node (lf 221195) (lf 954863185621057590) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 1080969471201902632) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 8855446078252865290324) (lf 1777753) (lf 1777753)) (node (lf 3260685) (lf 8781587009179482718228) (lf 3260685) (lf 3260685))) (node (node (lf 10403094675) (lf 864776894657298456) (lf 10403094675) (lf 10403094675)) (node (lf 12953526455) (lf 1144008871808401452) (lf 12953526455) (lf 12953526455)) (node (lf 123710025212113) (lf 891797397742075930) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522881) (lf 936849888569327652) (lf 3522881) (lf 3522881))) (node (node (lf 121506840682645) (lf 123151745351704) (lf 121506840682645) (lf 121506840682645)) (node (lf 1613893) (lf 1008922871206674484) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 1044942874817134660) (lf 62129454243913) (lf 62129454243913)) (node (lf 3285391) (lf 8560226103384309628990) (lf 3285391) (lf 3285391))) (node (node (lf 11611185285) (lf 864776895462899740) (lf 11611185285) (lf 11611185285)) (node (lf 14966972615) (lf 8265096213702441074752) (lf 14966972615) (lf 14966972615)) (node (lf 62129856913457) (lf 909828289194442764) (lf 62129856913457) (lf 62129856913457)) (lf 981870486713761803)))) (node (node (node (node (lf 1335429) (lf 94561490010123) (lf 1335429) (lf 1335429)) (node (lf 57727649128487) (lf 9371900838335818137628) (lf 57727649128487) (lf 57727649128487)) (node (lf 131956429430928) (lf 128649974612040) (lf 131956429430928) (lf 131956429430928)) (node (lf 1085498367919390896) (lf 7231844334202947633172) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 139275) (lf 116557561364552) (lf 139275) (lf 139275)) (node (lf 91882494649641645491159056) (lf 1080980466318344232) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 121510733439179) (lf 9372026976508780085344) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490073) (lf 8191291199919214952470) (lf 3490073) (lf 3490073))) (node (node (lf 116558702747794) (lf 139646432772120) (lf 116558702747794) (lf 116558702747794)) (node (lf 96114251527134608588390430) (lf 8634085127377715462188) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1859747) (lf 972867688593031204) (lf 1859747) (lf 1859747)) (node (lf 3391821) (lf 7969849215037097885734) (lf 3391821) (lf 3391821))) (node (node (lf 10671579287) (lf 1053965465221333016) (lf 10671579287) (lf 10671579287)) (node (lf 57729796874309) (lf 864791188845625398) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407411765419) (lf 5534689831825006821388) (lf 131407411765419) (lf 131407411765419)) (node (lf 3359103) (lf 8781695136252470034526) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630618117) (lf 1080958476085461003) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 1053936877918584872) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531272257522515988) (lf 1080990361923141704) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 15638143161) (lf 7305658332095684329492) (lf 15638143161) (lf 15638143161))) (node (node (lf 1695879) (lf 139646433067019) (lf 1695879) (lf 1695879)) (node (lf 1499315) (lf 94563100688428) (lf 1499315) (lf 1499315)) (node (lf 14832803997) (lf 720657313366802452) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 7674755346455666966554) (lf 3227943) (lf 3227943))) (node (node (lf 1261056275853262868) (lf 5100699672) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9371810785588483047582) (lf 1053942375476805684) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 127558517031076) (lf 891806193835098154) (lf 127558517031076) (lf 127558517031076)) (node (lf 3227993) (lf 855785096081817648) (lf 3227993) (lf 3227993))) (node (node (lf 106113677893777) (lf 981870486713860124) (lf 106113677893777) (lf 106113677893777)) (node (lf 8634058124478159274122) (lf 8043735279319965663286) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438324327) (lf 8781316788803793485836) (lf 69826438324327) (lf 69826438324327)) (lf 100059182202887))) (node (node (node (lf 1122439) (lf 123154362794036) (lf 1122439) (lf 1122439)) (node (lf 3288719403) (lf 100060658843688) (lf 3288719403) (lf 3288719403)) (node (lf 14967054535) (lf 1053965465221333068) (lf 14967054535) (lf 14967054535)) (node (lf 3195139) (lf 7969849205141493235732) (lf 3195139) (lf 3195139))) (node (node (lf 10805715081) (lf 1080987064931844192) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957911) (lf 8265006130714777223212) (lf 101717107957911) (lf 101717107957911)) (node (lf 140202699612319) (lf 747680010642702358) (lf 140202699612319) (lf 140202699612319)) (node (lf 3473717) (lf 7231979448788838760480) (lf 3473717) (lf 3473717))) (node (node (lf 18143888236557) (lf 1144014369366392856) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 126450682888244) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777063) (lf 127555697967208) (lf 131407277777063) (lf 131407277777063)) (node (lf 3514795) (lf 936857586492899398) (lf 3514795) (lf 3514795))) (node (node (lf 12013838499) (lf 981870486713958428) (lf 12013838499) (lf 12013838499)) (node (lf 6375989323) (lf 954868679756546112) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994799) (lf 7453205258689818394636) (lf 131407411994799) (lf 131407411994799)) (lf 131950455947288))) (node (node (node (lf 1269899) (lf 1080963975187660854) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 119852807815208) (lf 12819226791) (lf 12819226791)) (node (lf 53332287234073) (lf 8855491114249139077204) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211535) (lf 8781695095570539806740) (lf 3211535) (lf 3211535))) (node (node (lf 12013723795) (lf 1008892084880637976) (lf 12013723795) (lf 12013723795)) (node (lf 12819194011) (lf 1035922479140929580) (lf 12819194011) (lf 12819194011)) (node (lf 123710025113761) (lf 747685508200841248) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342661) (lf 8560226089090658467876) (lf 3342661) (lf 3342661))) (node (node (lf 990879889489084556) (lf 139646433034264) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14295801989) (lf 1144030862041055284) (lf 14295801989) (lf 14295801989)) (node (lf 16175145191) (lf 972886380290703430) (lf 16175145191) (lf 16175145191)) (node (lf 3408241) (lf 7969930296323065118788) (lf 3408241) (lf 3408241))) (node (node (lf 56628003282983) (lf 8486367050803601473564) (lf 56628003282983) (lf 56628003282983)) (node (lf 53331750412361) (lf 9371900858127027437632) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657386792662138928) (lf 8560145011103226118156) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1080949681804935196))))) (node (node (node (node (node (lf 548869) (lf 4832165899) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 954848888547246108) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62128917192777) (lf 9371927879724791709760) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107217) (lf 7969930265536739541004) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 81000833945388945089052676) (lf 954868679756480519) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62126769446959) (lf 139646433034280) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101272277) (lf 8855446081551400173658) (lf 15101272277) (lf 15101272277)) (node (lf 3178773) (lf 8560036930209727168534) (lf 3178773) (lf 3178773))) (node (node (lf 46730922074131) (lf 94560953106456) (lf 46730922074131) (lf 46730922074131)) (node (lf 11946770586) (lf 8265096202707324796972) (lf 11946770586) (lf 11946770586)) (node (lf 1013431976714764448) (lf 891800696276959264) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293511) (lf 7969786164642314584102) (lf 3293511) (lf 3293511))) (node (node (lf 4228128799) (lf 131948912148504) (lf 4228128799) (lf 4228128799)) (node (lf 12027736546106405347334) (lf 1144034160575987764) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030076604459) (lf 972888579313958986) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539313) (lf 8560226107782356140102) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1597575) (lf 94567060308012) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 8486511165991677591580) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 1144030862041055304) (lf 14295916739) (lf 14295916739)) (node (lf 974899) (lf 6125057704176870785044) (lf 974899) (lf 974899))) (node (node (lf 81605370723245044590002182) (lf 126452897726536) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607917) (lf 1144034160575987752) (lf 132504104607917) (lf 132504104607917)) (node (lf 120410684874907) (lf 747674513084563468) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326235) (lf 7453205266386399789082) (lf 3326235) (lf 3326235))) (node (node (lf 84022336846697872777953286) (lf 94563100622872) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 17114341567) (lf 9371981911925203976236) (lf 17114341567) (lf 17114341567)) (node (lf 15772442787) (lf 101166210940966) (lf 15772442787) (lf 15772442787)) (node (lf 3211601) (lf 8191246172719034187814) (lf 3211601) (lf 3211601))) (node (node (lf 14966841503) (lf 1144040757645852696) (lf 14966841503) (lf 14966841503)) (node (lf 12101532535098593321028) (lf 981884780365283382) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1071985919098699946) (lf 6272559594774731063308) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3506559))) (node (node (node (lf 13221568645) (lf 105557411659787) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 4832264232) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510599237829) (lf 981901273039798348) (lf 121510599237829) (lf 121510599237829)) (node (lf 1933532) (lf 6494019607249497178132) (lf 1933532) (lf 1933532))) (node (node (lf 1187857) (lf 1144030862913814612) (lf 1187857) (lf 1187857)) (node (lf 3557072917) (lf 1080958476085526572) (lf 3557072917) (lf 3557072917)) (node (lf 105785658228184424664121374) (lf 855765302188163092) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522857) (lf 828753601639006240) (lf 3522857) (lf 3522857))) (node (node (lf 85232590831888008332066826) (lf 128649974415384) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362477601) (lf 954868679756480564) (lf 4362477601) (lf 4362477601)) (node (lf 61029942616103) (lf 882802293115224112) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490139) (lf 7969930285327948841008) (lf 3490139) (lf 3490139))) (node (node (lf 1008911880453079196) (lf 774704901304713244) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1495239061920104516) (lf 8855419040162426601526) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192090855) (lf 7969669056758351577100) (lf 132507192090855) (lf 132507192090855)) (lf 4832034827))) (node (node (node (lf 79174032212100) (lf 128649974415371) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243499) (lf 1080963973643681832) (lf 4228243499) (lf 4228243499)) (node (lf 14161600663) (lf 1080992560946430028) (lf 14161600663) (lf 14161600663)) (node (lf 3449251) (lf 8560172037099036901396) (lf 3449251) (lf 3449251))) (node (node (lf 14027202705) (lf 1080990361923141643) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841239) (lf 94563100852268) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332689952801) (lf 891795198718820374) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424567) (lf 8560226086891635212320) (lf 3424567) (lf 3424567))) (node (node (lf 88521223397525) (lf 1035933474257109016) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161584323) (lf 119852807847988) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 1044939576282251326) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457383) (lf 7674728344649111994430) (lf 3457383) (lf 3457383))) (node (node (lf 15235113123) (lf 1144000075715215388) (lf 15235113123) (lf 15235113123)) (node (lf 14027448523) (lf 1080969471201968192) (lf 14027448523) (lf 14027448523)) (node (lf 9372026984762366017710) (lf 7453232280287582666764) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 864776894657298443)))) (node (node (node (node (lf 286739) (lf 123154362794024) (lf 286739) (lf 286739)) (node (lf 819750800901554310) (lf 1053928081825792028) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 101553901350691461298454544) (lf 8855473088855513284672) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507191877809) (lf 7010456383720266088468) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 95118293082253) (lf 1035933474257109003) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446957) (lf 126450682921000) (lf 62126769446957) (lf 62126769446957)) (node (lf 1558297154224275530) (lf 9371981937213971415130) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227927) (lf 7305703369191469744150) (lf 3227927) (lf 3227927))) (node (node (lf 46732801155093) (lf 5100601368) (lf 46732801155093) (lf 46732801155093)) (node (lf 532509) (lf 9371900847131911159852) (lf 532509) (lf 532509)) (node (lf 1859683) (lf 747687707224096804) (lf 1859683) (lf 1859683)) (node (lf 3457353) (lf 909828290939273254) (lf 3457353) (lf 3457353))) (node (node (lf 4228112407) (lf 1053958868151468056) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 1144037459110920244) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630361895557480490) (lf 1044949471886901328) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3473779) (lf 7969930299621600002122) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1335443) (lf 981879282806915083) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 864785690750451752) (lf 11745468587) (lf 11745468587)) (node (lf 1728659) (lf 1080983764853276744) (lf 1728659) (lf 1728659)) (node (lf 1859795) (lf 7231862348601457147924) (lf 1859795) (lf 1859795))) (node (node (lf 1433745) (lf 119852807847947) (lf 1433745) (lf 1433745)) (node (lf 1080969475564880044) (lf 1144037459110920232) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 990912328639266970) (lf 882782501905924108) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244321) (lf 828753601236353050) (lf 3244321) (lf 3244321))) (node (node (lf 12282159251) (lf 1035922479140667416) (lf 12282159251) (lf 12282159251)) (node (lf 12819292335) (lf 864791188308672564) (lf 12819292335) (lf 12819292335)) (node (lf 15235326117) (lf 936839991085629478) (lf 15235326117) (lf 15235326117)) (node (lf 3342673) (lf 8781587019075087368230) (lf 3342673) (lf 3342673))) (node (node (lf 53330676293661) (lf 774704900767809564) (lf 53330676293661) (lf 53330676293661)) (node (lf 99740291179273090748661770) (lf 1080963973643829302) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974509) (lf 7231790286609372577804) (lf 1974509) (lf 1974509)) (lf 85770966892568))) (node (node (node (lf 11074183301) (lf 5100699659) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577741) (lf 123151745187880) (lf 130304007577741) (lf 130304007577741)) (node (lf 990910679573217476) (lf 1080980466318344268) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1720444884563640382) (lf 8560081965106489327636) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3288604689) (lf 1053962166686400523) (lf 3288604689) (lf 3288604689)) (node (lf 11437260579116744491030) (lf 7822239236948668891180) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101321423) (lf 936830095480979476) (lf 15101321423) (lf 15101321423)) (node (lf 3326251) (lf 7231916398394055458848) (lf 3326251) (lf 3326251))) (node (node (lf 10537361555) (lf 100060390408216) (lf 10537361555) (lf 10537361555)) (node (lf 106115691323553) (lf 1053947873035026484) (lf 106115691323553) (lf 106115691323553)) (node (lf 108203214782563847118798886) (lf 1044931879700856880) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3318163) (lf 8781695110963702595632) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 8043555121041219354652) (lf 1335331) (lf 1335331)) (node (lf 1495239061920055308) (lf 8855446061760190873654) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 140203907735783) (lf 7305604284502109274124) (lf 140203907735783) (lf 140203907735783)) (lf 116557292929048))) (node (node (node (lf 9664798852) (lf 139646432870411) (lf 9664798852) (lf 9664798852)) (node (lf 11879702699) (lf 1008911876090232872) (lf 11879702699) (lf 11879702699)) (node (lf 118761350283414) (lf 8486484175180238897236) (lf 118761350283414) (lf 118761350283414)) (node (lf 3178765) (lf 7969930269934786052116) (lf 3178765) (lf 3178765))) (node (node (lf 1812111379) (lf 774704900767711256) (lf 1812111379) (lf 1812111379)) (node (lf 828762948696850582) (lf 1035922479140896812) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1585320401457250336) (lf 720660611901685786) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309887) (lf 7674638258362913259556) (lf 3309887) (lf 3309887))) (node (node (lf 121506572230805) (lf 5100863512) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235342531) (lf 131948912148532) (lf 15235342531) (lf 15235342531)) (node (lf 1071984270166769830) (lf 936856483760046148) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3441003) (lf 7969885257028256448574) (lf 3441003) (lf 3441003))) (node (node (lf 88253503491431971867082756) (lf 8043600157037493141532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893198023) (lf 1008911876090331200) (lf 13893198023) (lf 13893198023)) (node (lf 9372022478413690945710) (lf 7969786150348663422988) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 954848891969896476)))) (node (node (node (node (lf 1106053) (lf 131950455947304) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 8486457122796149047324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131955422773392) (lf 119852807848008) (lf 131955422773392) (lf 131955422773392)) (node (lf 132506789224625) (lf 6051252713483388846100) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 774698310208405636) (lf 5100863495) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91880723694654925561987088) (lf 1008922871206674472) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610379350227) (lf 8855473106447699329120) (lf 122610379350227) (lf 122610379350227)) (node (lf 3408153) (lf 936849887629803542) (lf 3408153) (lf 3408153))) (node (node (lf 117108525670547) (lf 126450682626072) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 8855419034664868462636) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 882795696045457444) (lf 1892579) (lf 1892579)) (node (lf 3244363) (lf 1044936279760633894) (lf 3244363) (lf 3244363))) (node (node (lf 10805829783) (lf 1080983764853276696) (lf 10805829783) (lf 10805829783)) (node (lf 57729796874311) (lf 1080992560946430004) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307900137643) (lf 1071975467697684568) (lf 130307900137643) (lf 130307900137643)) (node (lf 3187075) (lf 8781623070961850581072) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 1008900883859898412) (lf 1089541) (lf 1089541)) (node (lf 15771984035) (lf 981879282806915112) (lf 15771984035) (lf 15771984035)) (node (lf 48933972369429) (lf 1080987063388209224) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800679) (lf 828753600833699860) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695883) (lf 128649974611979) (lf 1695883) (lf 1695883)) (node (lf 1080969475564863632) (lf 1144046255204073512) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14832853149) (lf 1044912088491556876) (lf 14832853149) (lf 14832853149)) (node (lf 3227941) (lf 8191120065332397817882) (lf 3227941) (lf 3227941))) (node (node (lf 48929945346069) (lf 100059182432280) (lf 48929945346069) (lf 48929945346069)) (node (lf 17114325151) (lf 981884780365135924) (lf 17114325151) (lf 17114325151)) (node (lf 15906414757) (lf 1071947979906990118) (lf 15906414757) (lf 15906414757)) (node (lf 3473749) (lf 8781695105466144456742) (lf 3473749) (lf 3473749))) (node (node (lf 87046200935750735069642768) (lf 85766739132444) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1053955576127045770) (lf 1008906378532192310) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856929895) (lf 7969660049559096819724) (lf 62129856929895) (lf 62129856929895)) (lf 9328459800))) (node (node (node (lf 188423) (lf 116557561364532) (lf 188423) (lf 188423)) (node (lf 1062944631225090188) (lf 139646432870440) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14967054547) (lf 1080983764853276748) (lf 14967054547) (lf 14967054547)) (node (lf 17114710238) (lf 936849887495585812) (lf 17114710238) (lf 17114710238))) (node (node (lf 10805715085) (lf 1035951068658057312) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503480342) (lf 864785691555921964) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 17114587355) (lf 1071938084302340116) (lf 17114587355) (lf 17114587355)) (node (lf 3326257) (lf 8560081971703559094304) (lf 3326257) (lf 3326257))) (node (node (lf 8043492070650799079562) (lf 1008906378532012056) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115624206496) (lf 116553870278708) (lf 106115624206496) (lf 106115624206496)) (node (lf 128108608643271) (lf 114361558433872) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440993) (lf 972881985465417790) (lf 3440993) (lf 3440993))) (node (node (lf 3422904355) (lf 85766739230748) (lf 3422904355) (lf 3422904355)) (node (lf 6376005711) (lf 9371999931821271629878) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735727) (lf 7010483400919983849484) (lf 140203907735727) (lf 140203907735727)) (lf 123151744958475))) (node (node (node (lf 352267) (lf 1008906381149601846) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 1144019866924613672) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332425) (lf 8634112170965712289876) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293453) (lf 8191327227616722354196) (lf 3293453) (lf 3293453))) (node (node (lf 12013707411) (lf 85766739034136) (lf 12013707411) (lf 12013707411)) (node (lf 12886417590) (lf 954857684640301100) (lf 12886417590) (lf 12886417590)) (node (lf 123710025212065) (lf 936833394015862810) (lf 123710025212065) (lf 123710025212065)) (node (lf 3547567) (lf 7969849213937586257956) (lf 3547567) (lf 3547567))) (node (node (lf 121506840682637) (lf 126450682888216) (lf 121506840682637) (lf 121506840682637)) (node (lf 46734412161093) (lf 1035944469373550644) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454243881) (lf 1071964472581406788) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309935) (lf 8191327250706466537534) (lf 3309935) (lf 3309935))) (node (node (lf 94569074278532) (lf 7822284264148849655836) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714439) (lf 8486457142587358347328) (lf 16040714439) (lf 16040714439)) (node (lf 62129856716849) (lf 936849886958714892) (lf 62129856716849) (lf 62129856716849)) (lf 981870490002604060)))) (node (node (node (node (lf 1597573) (lf 864785690750451723) (lf 1597573) (lf 1597573)) (node (lf 57727649128485) (lf 8486484144393913319452) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728595) (lf 981901273039798344) (lf 1728595) (lf 1728595)) (node (lf 1085498367650955440) (lf 7305631310497920057364) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 253969) (lf 119852807815179) (lf 253969) (lf 253969)) (node (lf 106114751783085) (lf 1144030862041055272) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510733373595) (lf 666609719791747084) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522841) (lf 6272613645666841002010) (lf 3522841) (lf 3522841))) (node (node (lf 116558232961156) (lf 94561490010136) (lf 116558232961156) (lf 116558232961156)) (node (lf 11732696719070564040734) (lf 8855446056262632734764) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15772475619) (lf 999889286357303332) (lf 15772475619) (lf 15772475619)) (node (lf 3440973) (lf 8560145025396877279270) (lf 3440973) (lf 3440973))) (node (node (lf 12819095707) (lf 1080987063388209176) (lf 12819095707) (lf 12819095707)) (node (lf 57730333810761) (lf 7822284278442500816950) (lf 57730333810761) (lf 57730333810761)) (node (lf 1071986469458690250) (lf 5682263784414951669772) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 1144008872412823596) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 1080958476085461032) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531270608053633044) (lf 1144040757645852744) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1900760) (lf 7674593213570546450452) (lf 1900760) (lf 1900760))) (node (node (lf 1433759) (lf 981901273039798283) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 954857684640104492) (lf 12282388643) (lf 12282388643)) (node (lf 1008927827197329564) (lf 738671711876317204) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3260711) (lf 6125057710773940551712) (lf 3260711) (lf 3260711))) (node (node (lf 1261056276323049494) (lf 116553870114840) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 1581121) (lf 1080963973643681844) (lf 1581121) (lf 1581121)) (node (lf 129757540286628) (lf 936842190108885034) (lf 129757540286628) (lf 129757540286628)) (node (lf 3359067) (lf 936849889374634032) (lf 3359067) (lf 3359067))) (node (node (lf 123705863938193) (lf 1008892084880736284) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535388921925) (lf 8265096208204882935862) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324303) (lf 6051207673089068548108) (lf 69826438324303) (lf 69826438324303)) (lf 100064618266648))) (node (node (node (lf 1237127) (lf 123154631229492) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 954863182198259752) (lf 3288719399) (lf 3288719399)) (node (lf 14967054487) (lf 1080987063388209228) (lf 14967054487) (lf 14967054487)) (node (lf 3227907) (lf 8560145015501272629268) (lf 3227907) (lf 3227907))) (node (node (lf 11879456905) (lf 1080987063388209163) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091751) (lf 8486367059599694495788) (lf 105015777091751) (lf 105015777091751)) (node (lf 17114587343) (lf 792716006916489238) (lf 17114587343) (lf 17114587343)) (node (lf 3506485) (lf 7969849211738563002400) (lf 3506485) (lf 3506485))) (node (node (lf 15944730714125) (lf 105557948629016) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 128649974579252) (lf 5033730115) (lf 5033730115)) (node (lf 128108608413863) (lf 130854232850542) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539297) (lf 972891881070067792) (lf 3539297) (lf 3539297))) (node (node (lf 15235063971) (lf 1008892084880834588) (lf 15235063971) (lf 15235063971)) (node (lf 7449731147) (lf 981890277923422272) (lf 7449731147) (lf 7449731147)) (node (lf 140203773485263) (lf 7674566187574735667212) (lf 140203773485263) (lf 140203773485263)) (lf 85771235426332))) (node (node (node (lf 1400971) (lf 1080963973643681803) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 123151745351720) (lf 16040452263) (lf 16040452263)) (node (lf 12691792317210304249880) (lf 9371999948313946046548) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3244303) (lf 7674566193072293806102) (lf 3244303) (lf 3244303))) (node (node (lf 14161207443) (lf 1035913683047514136) (lf 14161207443) (lf 14161207443)) (node (lf 12013887643) (lf 1053936877918847020) (lf 12013887643) (lf 12013887643)) (node (lf 123709890961617) (lf 792721504474628128) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162439) (lf 8781623046772594769956) (lf 3162439) (lf 3162439))) (node (node (lf 990878240020267148) (lf 119852807847960) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 116561454579844) (lf 1008926169741606964) (lf 116561454579844) (lf 116561454579844)) (node (lf 1908967) (lf 999907978054975558) (lf 1908967) (lf 1908967)) (node (lf 3441009) (lf 8560226106682844512324) (lf 3441009) (lf 3441009))) (node (node (lf 56628540153895) (lf 8633941003393546321948) (lf 56628540153895) (lf 56628540153895)) (node (lf 62127843434569) (lf 8265123235300205346880) (lf 62127843434569) (lf 62127843434569)) (node (lf 1657386792661942320) (lf 7674755338759085572108) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 9060122664))))) (node (node (node (node (node (lf 155659) (lf 9328721960) (lf 155659) (lf 155659)) (node (lf 100617059360931) (lf 981870486714122268) (lf 100617059360931) (lf 100617059360931)) (node (lf 101553310987325458780586000) (lf 8486511185782886891584) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507192107185) (lf 8560226075896518934540) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 81000834017446539126980612) (lf 954868683447631936) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416605737) (lf 116553870311464) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794139) (lf 9371954915616207143002) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 8781397859094644441110) (lf 3227925) (lf 3227925))) (node (node (lf 46732801122323) (lf 3489988632) (lf 46732801122323) (lf 46732801122323)) (node (lf 104465551409306) (lf 8486457131592242069548) (lf 104465551409306) (lf 104465551409306)) (node (lf 1013431976714698912) (lf 936836692550746144) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3342663) (lf 855785095410728998) (lf 3342663) (lf 3342663))) (node (node (lf 6375612447) (lf 139646433067032) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106338197510) (lf 1035951066443415604) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1630363545429098570) (lf 1044946173352017994) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359091) (lf 8781587036667273412678) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1204363) (lf 94563100622859) (lf 1204363) (lf 1204363)) (node (lf 10994466657705893576714) (lf 8855446047466539712540) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14295916691) (lf 1008926169741606984) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 6272631656766815633428) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 126450682888203) (lf 1187979) (lf 1187979)) (node (lf 132503030833297) (lf 1035951066443415592) (lf 132503030833297) (lf 132503030833297)) (node (lf 999920078253867210) (lf 765688911594078220) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3440925) (lf 7674566195271317061658) (lf 3440925) (lf 3440925))) (node (node (lf 10256524826167014998022) (lf 954857684640038936) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 140200686117047) (lf 8855491092258906521644) (lf 140200686117047) (lf 140200686117047)) (node (lf 15906709731) (lf 855775197792813094) (lf 15906709731) (lf 15906709731)) (node (lf 3244369) (lf 8560199068592405823526) (lf 3244369) (lf 3244369))) (node (node (lf 1318945) (lf 1080992560946429976) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 1008906378532159542) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 6493920523659648335884) (lf 16175177963) (lf 16175177963)) (lf 9059893259))) (node (node (node (lf 10000375941) (lf 9060286516) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 5100699688) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237781) (lf 1008922871206674508) (lf 121510599237781) (lf 121510599237781)) (node (lf 2089087) (lf 7010555462912068419604) (lf 2089087) (lf 2089087))) (node (node (lf 2214731789) (lf 1008926169741606923) (lf 2214731789) (lf 2214731789)) (node (lf 1387137825643986964) (lf 1144008871808237612) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12913288357932668928030) (lf 882786899952435220) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195179) (lf 8560036935707285307424) (lf 3195179) (lf 3195179))) (node (node (lf 10404368998033204142090) (lf 131948911951896) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1441187619047604256) (lf 981890277923356724) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 57731273252903) (lf 891809492369981488) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162463) (lf 8560226095687728234544) (lf 3162463) (lf 3162463))) (node (node (lf 8265006124671624773776) (lf 7084324429206577840156) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12248998395249496195084) (lf 9371927874227233570870) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203907735787) (lf 6272586616372495335436) (lf 140203907735787) (lf 140203907735787)) (lf 9328721944))) (node (node (node (lf 79174032212100) (lf 128652189450292) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243495) (lf 105557948629032) (lf 4228243495) (lf 4228243495)) (node (lf 14966907031) (lf 1144042956669141068) (lf 14966907031) (lf 14966907031)) (node (lf 3482023) (lf 7674737328758622568468) (lf 3482023) (lf 3482023))) (node (node (lf 7674638256168252833928) (lf 1144040757645852683) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642742935) (lf 954857684640268332) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287299617) (lf 936831194992607254) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473719) (lf 8781695102167609573408) (lf 3473719) (lf 3473719))) (node (node (lf 88521223397517) (lf 1053947873035026456) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235326147) (lf 123151745384500) (lf 15235326147) (lf 15235326147)) (node (lf 1071984270166999238) (lf 1071961174046523454) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3539303) (lf 7969876249829001691198) (lf 3539303) (lf 3539303))) (node (node (lf 8338730055520019054755) (lf 7084369465202851627036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027448519) (lf 1144019866924679232) (lf 14027448519) (lf 14027448519)) (node (lf 8855513644349823500462) (lf 7453250294686092181516) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 85770967253020)))) (node (node (node (node (lf 548883) (lf 123154631229480) (lf 548883) (lf 548883)) (node (lf 1035923583015338118) (lf 1080949679992668188) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 132506252353681) (lf 8855491103254022799424) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856721) (lf 7231817312605183361044) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 95118293049477) (lf 1053947873035026443) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695672337) (lf 131948912148520) (lf 62125695672337) (lf 62125695672337)) (node (lf 1558297154224275482) (lf 9371999951612480929882) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277079) (lf 7674638250666331865110) (lf 3277079) (lf 3277079))) (node (node (lf 46732801187861) (lf 116553870016536) (lf 46732801187861) (lf 46732801187861)) (node (lf 434221) (lf 8265123224305089069100) (lf 434221) (lf 434221)) (node (lf 7181492323) (lf 765702105733611556) (lf 7181492323) (lf 7181492323)) (node (lf 3490121) (lf 936849888703545382) (lf 3490121) (lf 3490121))) (node (node (lf 6375596055) (lf 1080980466318344216) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 1053968763756265524) (lf 48933166964805) (lf 48933166964805)) (node (lf 13355938164155175485482) (lf 1071971069651173456) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3506547) (lf 8191291228506517274698) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597587) (lf 981879286095626284) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 94562832187432) (lf 11611234467) (lf 11611234467)) (node (lf 14698569923) (lf 1144034160575987784) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 7674584206371291693076) (lf 1859763) (lf 1859763))) (node (node (lf 1695889) (lf 123154631229516) (lf 1695889) (lf 1695889)) (node (lf 1080961229026328720) (lf 1053968763756265512) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 999919527894007962) (lf 891789701160681484) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277089) (lf 7453232287984164061210) (lf 3277089) (lf 3277089))) (node (node (lf 12282224791) (lf 1053936877918584856) (lf 12282224791) (lf 12282224791)) (node (lf 12819292319) (lf 100060390408244) (lf 12819292319) (lf 12819292319)) (node (lf 15906709701) (lf 972868788104658982) (lf 15906709701) (lf 15906709701)) (node (lf 3375445) (lf 8781623047872106397734) (lf 3375445) (lf 3375445))) (node (node (lf 35736342700049) (lf 85765396955164) (lf 35736342700049) (lf 35736342700049)) (node (lf 99740291233317385788735498) (lf 1144014369366540342) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177901) (lf 7305577262904345001996) (lf 16175177901) (lf 16175177901)) (lf 85763786211339))) (node (node (node (lf 13221666949) (lf 9328754740) (lf 13221666949) (lf 13221666949)) (node (lf 792728653582860428) (lf 126450682724392) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990910679573217428) (lf 1144030862041055308) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1720444884563509310) (lf 855785094202769428) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5436088337) (lf 1080983764853276683) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578662) (lf 8264961094718503436332) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17114603743) (lf 972858892500008980) (lf 17114603743) (lf 17114603743)) (node (lf 3178801) (lf 7305703374689027883040) (lf 3178801) (lf 3178801))) (node (node (lf 120407060603027) (lf 100060658843672) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288670369) (lf 1080969471201902644) (lf 106115288670369) (lf 106115288670369)) (node (lf 108203214755541699262988326) (lf 107764488667204) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342687) (lf 882809992917844030) (lf 3342687) (lf 3342687))) (node (node (lf 2617548835) (lf 8855211860285916020764) (lf 2617548835) (lf 2617548835)) (node (lf 1695823) (lf 8855473083357955145782) (lf 1695823) (lf 1695823)) (node (lf 132507192058063) (lf 7453178237092054122508) (lf 132507192058063) (lf 132507192058063)) (lf 116557561364504))) (node (node (node (lf 1138699) (lf 100064618414134) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 1035933474257109032) (lf 11879702695) (lf 11879702695)) (node (lf 122060287819926) (lf 9371927890719907987540) (lf 122060287819926) (lf 122060287819926)) (node (lf 3195149) (lf 8191291198819703324692) (lf 3195149) (lf 3195149))) (node (node (lf 1812127763) (lf 85765396856856) (lf 1812127763) (lf 1812127763)) (node (lf 855785096552431766) (lf 1053936877918814252) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1585320401054597152) (lf 101165405634586) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3350935) (lf 7969786163542802956324) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230797) (lf 116553870278680) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161633475) (lf 139646433067060) (lf 14161633475) (lf 14161633475)) (node (lf 1071983720075411622) (lf 972885280779075652) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457387) (lf 8560181067388035842110) (lf 3457387) (lf 3457387))) (node (node (lf 10773096719422698307588) (lf 8264961085922410414108) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14966972619) (lf 1080969471202000960) (lf 14966972619) (lf 14966972619)) (node (lf 1974385) (lf 855785093665898508) (lf 1974385) (lf 1974385)) (lf 954848888546885643)))) (node (node (node (node (lf 1138821) (lf 131948911853579) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 8634031075386093895708) (lf 26940786663461) (lf 26940786663461)) (node (lf 1080987069898670224) (lf 123151745384520) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1085498367919587536) (lf 828750302298767380) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 774704907479523466) (lf 116557292929096) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 91882494582086001678942224) (lf 1035944469373550632) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610379350219) (lf 9371981940512506298464) (lf 122610379350219) (lf 122610379350219)) (node (lf 3424537) (lf 7969849206241004863510) (lf 3424537) (lf 3424537))) (node (node (lf 85771907383428) (lf 128649974317080) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823350956087) (lf 9371927868729675431980) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925347) (lf 891802895300214820) (lf 1925347) (lf 1925347)) (node (lf 3260747) (lf 1071957877524906022) (lf 3260747) (lf 3260747))) (node (node (lf 12819112095) (lf 1144034160575987736) (lf 12819112095) (lf 12819112095)) (node (lf 57730333745223) (lf 1144042956669141044) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407411962059) (lf 1044957168468295774) (lf 131407411962059) (lf 131407411962059)) (node (lf 3219847) (lf 8560289163674697580624) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 1035922479140667403) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 1008900880973791272) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933972254741) (lf 1144037459110920264) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 7010510426915794632724) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302663) (lf 131948912148491) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 864785690750517292) (lf 1466419) (lf 1466419)) (node (lf 15101305045) (lf 675621317093015572) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 7453277323980437848090) (lf 3162407) (lf 3162407))) (node (node (lf 48930482233367) (lf 105557411659800) (lf 48930482233367) (lf 48930482233367)) (node (lf 140200551833775) (lf 1008906378532012084) (lf 140200551833775) (lf 140200551833775)) (node (lf 129757943185604) (lf 792727002032767018) (lf 129757943185604) (lf 129757943185604)) (node (lf 3490133) (lf 7969786166841337839658) (lf 3490133) (lf 3490133))) (node (node (lf 87046201075363972919820304) (lf 85767007567900) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1053962173398212746) (lf 1053942375476985910) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 69826572574827) (lf 8191020978444014092300) (lf 69826572574827) (lf 69826572574827)) (lf 9060122648))) (node (node (node (lf 319495) (lf 119852807651339) (lf 319495) (lf 319495)) (node (lf 1062946280693858444) (lf 864791188308672552) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14564352199) (lf 1144034160575987788) (lf 14564352199) (lf 14564352199)) (node (lf 17114710206) (lf 7231979442191768993812) (lf 17114710206) (lf 17114710206))) (node (node (lf 11879456909) (lf 1035951066443415563) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091763) (lf 7822284272944942678060) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967070879) (lf 720658412878430230) (lf 14967070879) (lf 14967070879)) (node (lf 3375413) (lf 855785095008075808) (lf 3375413) (lf 3375413))) (node (node (lf 1286173) (lf 1035927976698888216) (lf 1286173) (lf 1286173)) (node (lf 106115221553312) (lf 119852807815220) (lf 106115221553312) (lf 106115221553312)) (node (lf 128108608643239) (lf 118759604944984) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473761) (lf 909834889216999492) (lf 3473761) (lf 3473761))) (node (node (lf 11208532131) (lf 85767007666204) (lf 11208532131) (lf 11208532131)) (node (lf 7449747535) (lf 9372026953419035902006) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485287) (lf 7231844329804901122060) (lf 140203773485287) (lf 140203773485287)) (lf 126452897726488))) (node (node (node (lf 614411) (lf 1008906378532012043) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 5100863528) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332377) (lf 8855473099850629562452) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326221) (lf 8560262109091584475156) (lf 3326221) (lf 3326221))) (node (node (lf 14161191059) (lf 85767007469592) (lf 14161191059) (lf 14161191059)) (node (lf 12819259563) (lf 981879282807177260) (lf 12819259563) (lf 12819259563)) (node (lf 123710025179345) (lf 1044919785072951322) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195205) (lf 8560145024297365651492) (lf 3195205) (lf 3195205))) (node (node (lf 720662262378037388) (lf 128649974579224) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 97926090784102505085681668) (lf 1053958868151468084) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273269289) (lf 909835985507401798) (lf 57731273269289) (lf 57731273269289)) (node (lf 3342703) (lf 8560262132181328658494) (lf 3342703) (lf 3342703))) (node (node (lf 1368103) (lf 8043645193033766928412) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 8634031095177303195712) (lf 16040845519) (lf 16040845519)) (node (lf 62129454063665) (lf 7453340366678639755276) (lf 62129454063665) (lf 62129454063665)) (lf 1008892084880637963)))) (node (node (node (node (lf 1138823) (lf 94567060275244) (lf 1138823) (lf 1138823)) (node (lf 10920940892388331929636) (lf 8634058096983858167836) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6107603027) (lf 1008922871206674504) (lf 6107603027) (lf 6107603027)) (node (lf 1085497268139327664) (lf 7674566191972782178324) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 385035) (lf 119856096297032) (lf 385035) (lf 385035)) (node (lf 132503030849709) (lf 1008926169741606952) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610245066955) (lf 693631317556019212) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162395) (lf 7010483408616565243930) (lf 3162395) (lf 3162395))) (node (node (lf 954848892909928580) (lf 819749693805658136) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575607) (lf 9371954890327439704108) (lf 12953575607) (lf 12953575607)) (node (lf 15504007363) (lf 1044925282631090212) (lf 15504007363) (lf 15504007363)) (node (lf 3457357) (lf 7674728331454972461094) (lf 3457357) (lf 3457357))) (node (node (lf 14966579355) (lf 1144037459110920216) (lf 14966579355) (lf 14966579355)) (node (lf 99135754527527676485877828) (lf 8043645207327418089526) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1071986469458690218) (lf 5903624713299868942348) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3408255))) (node (node (node (lf 9463472261) (lf 1144008871808172043) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 1144008871808172072) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522401300) (lf 1080992560946430024) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1900728) (lf 7969741118750436147220) (lf 1900728) (lf 1900728))) (node (node (lf 1695903) (lf 1008922873824018516) (lf 1695903) (lf 1695903)) (node (lf 12282388627) (lf 981879282806980652) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 747678911131074580) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 6493992592248802672672) (lf 3309863) (lf 3309863))) (node (node (lf 1261056276323049492) (lf 119852807651352) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 4362592305) (lf 1144014369366392884) (lf 4362592305) (lf 4362592305)) (node (lf 129757942939812) (lf 972870987127914538) (lf 129757942939812) (lf 129757942939812)) (node (lf 3391835) (lf 7969849220534656024624) (lf 3391835) (lf 3391835))) (node (node (lf 123708011454621) (lf 1035913683047612444) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535388921869) (lf 8486457137089800208438) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438291503) (lf 6272568601973985820684) (lf 69826438291503) (lf 69826438291503)) (lf 105557411430411))) (node (node (node (lf 1368199) (lf 126452897726516) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 1008906378532012072) (lf 4228259887) (lf 4228259887)) (node (lf 14564253847) (lf 1144037459110920268) (lf 14564253847) (lf 14564253847)) (node (lf 3260675) (lf 7453367392674450538516) (lf 3260675) (lf 3260675))) (node (node (lf 14026940553) (lf 1144037459110920203) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091735) (lf 8633941012189639344172) (lf 105015777091735) (lf 105015777091735)) (node (lf 17114587295) (lf 101165137199126) (lf 17114587295) (lf 17114587295)) (node (lf 3522869) (lf 8560145022098342395936) (lf 3522869) (lf 3522869))) (node (node (lf 18143888187405) (lf 954868679756480536) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 131948912115764) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 891817188951375934) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359079) (lf 999913478834339920) (lf 3359079) (lf 3359079))) (node (node (lf 11476983971) (lf 1035913683047710748) (lf 11476983971) (lf 11476983971)) (node (lf 6375989319) (lf 1008911876090298432) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485231) (lf 7969714092754625363980) (lf 140203773485231) (lf 140203773485231)) (lf 85770967089180))) (node (node (node (lf 1663115) (lf 1080963975456096310) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 126450682888232) (lf 16040583343) (lf 16040583343)) (node (lf 15101272277) (lf 9372026969911710318676) (lf 15101272277) (lf 15101272277)) (node (lf 3260687) (lf 6272631657866327261206) (lf 3260687) (lf 3260687))) (node (node (lf 12013756563) (lf 1053928081825431576) (lf 12013756563) (lf 12013756563)) (node (lf 12752142506) (lf 1080958476085723180) (lf 12752142506) (lf 12752142506)) (node (lf 123709890896033) (lf 101165808287776) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211591) (lf 828755801064947750) (lf 3211591) (lf 3211591))) (node (node (lf 990879889489035404) (lf 123151745384472) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1630279) (lf 1035947767908483124) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 1044943974328762438) (lf 16175145191) (lf 16175145191)) (node (lf 3457393) (lf 8781587035567761784900) (lf 3457393) (lf 3457393))) (node (node (lf 88858040197222780681601030) (lf 8855301932278463594524) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 53331750395977) (lf 8486484164185122619456) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488242360368) (lf 7969903243938975268876) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 9328558120))))))
set_option maxRecDepth 524288 in
private def p30017 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x154093412980aa04a2092c05502490eae03b83aa810b01c4042408980e202223adc403078908ae03a822a875f01dc1d747338f261cca39dc7930ec51c2e3c9870a8dcb1e4c37246c38f261b0a34bc7930d2d1c6e3cc871a8cbb1e4432e47118f221cea35ac7910d691a1e3c886868cf31e5433c46f58f2a1c42379c6f50de51b7e37a86de8d8b1bd4362469d8dea1a723acc75b0eb11d163ad87448e6f1d6c39b47218eb61c82387c75b0e1d1dbe3c0876e8ecb1e043b2471f8f021c7a386c7810e19197e3ce865e8ed31e743b4475f8f3a1d7a377c6ef0eed1d3e377874e8e5b1bbc39646fb8dde1bea3a6c74d0ee91d2e3b9874a8d5f1dcc357465b8f2e196a37bc7970ded1ace3cb86b28c571e3c31547878f1a18aa32fc7870c55004e32f80128cbb1974009465b8cb6004a80bc057202d412e02f904aa087065c8214fe380fa3f8a3cdc07d0f353f0e0718fc2876701fc1d9409980f2026204ac0790129083602f820c876b01fc1da43b980fe0ee210ac05f0429084602f8210841f017c107421380be084a11bc07d046d0e2e030838a82630174098409180f2024204bc079012d040603d810082ab01ec0aa4f9d80be3e72850c195203f017480f509f8a4600ca84ec0d5012701e4049509b80ba0654098509984be03341a18294a12f0084017838aa12b066427c81c2a1271384848c4290959423e2d582528ddb1d34376469f8f2a1a7a846c35505e9422e0758133024942260ca80c2a01309e42f6467f8ae6106a052c67f014900fe01f805b20111d1e02187469f7f010c7df406b815602dc035508781ca0f9c061508581ca0fa406140638046006c0315083a062021a840c0dd20ff016c035406d808a01b283ec5f5081141ee1d48a7aa0f31e243b0501784c6405a83bc6ff0e271e5c389507580fa09b406143b780fe0eda839c2a70185409e0529027024d41c623f837c877701fc1dd506f80be09bc061418b831601cc83741ed83da0c2414a506f81de0b2c81e506d815e0aca835c72308111a0e34180a4a0d3192418e506789ca3ed233cc6790149406680c82008f131e643c4862aa0cb1854159506386860a6a830c4e508191bae3b986ea8d431a34350505f84e617b282ec0c108311be63c886f8a0b7182c7dc505981e2406a383c6ef0e0d40c681880a4a0af0124123905583b207d233dc67b01493ed6052840d1f6a19e2829c2730c2d40960eb9024a0a303c402e81a10261413e20f8438844f01d41134fbd80b601047de504d854a07d2365c72d0dde19da33ac6cb0e9a19d281bc07901ae092c81b46638cc61cb250bc8ff128a2ddc08589e091ff23fc084810d142d23fe4c6810f11fd412e137820ca05702ac05b902a8e7f1e6439f46818d020292398c7990e6141260df8354a08f0fac061504587ee138280dc05d0342406a821c34b01b60702820c0431fb540fe02d80df00d51aee3c886ba80d3016c0208068a07b01540529027025540ee0718501039119be3cb866ea073405414b503780920242817c07500ae074c81782290d721b1e3cb86c6a06b015c81750338302056c0528085206319e43ca866c8cc7029433186828cfb19f405247018f221c02817c1d30401269e4d189ab0b76269a816c0431f7540ae0208062a0530f9406146d38da60292346c7910d19409e34687910cf91b4e33f8fcd0249198633086d28d131e54344502584f6017c16e820c8d471dcc351502384f60bb237ec7950df91c5e35187730e2d404e35481b4836703340d980a520261aa2810c0ab0555407e07881308d1f1a3c3b986bc8d7f198435f501d8f3e1dae3cc876aa0370b7c09850198d7e02943308680a02f074c0ff5015814a1b3c809c7950cf14046224811c8eff1e8c2fd86678cce1dfa807c01d201b00c40fa500b808a0192804c0d300cd401e06e82aea00b11ac23683f31f551ba62e686568cd719ac374500389021902800c1e103c618ca36cc7990db13ffe17986409ffb1a6c21d4ffb8c6e193a7fcc75109d51b863ce86e09fef13a47fac7310f321d4a7f9c41f08751e2e15c81fd059d1cce3c5862a8d371e4c39946698cd21a6a7f8c63b0a153fbe397873d8f3a1cf27f6c57f0c7919960df850a85a3199437282d09fd718ac3a087930f153fa61808303058208da7f3c3551fcb0aa415080c29fc7079413c82368f3709d411b441b8c9617e43cd879d0ef1104620880af08353f8600c802f06f93f7e0ed81d906093f76180830500fa076413b82369fb7016c0344fd981ea045a7d8c3691f613f5e03f83ed06d20eea7eac0f1022d3f4e7e98d89072a35ea7e9cfcf1b1a0e5c6bc46b78d6e1e543674fd1815e02fc0e14fcf873a0e4c6bf4fcd8ee61a3a2aac38b0aaa18ca7e5c0b5017600ca0eec1db03ba18ca7e4c3f701853f1e316846a9f8b06540e1474781b63eea0e5c7950e8d07160e580ab03893f0e27d8fc187d210627dfc05b1f7b03740334fbb80b6019a7dcc0e1069e0aca7dbc6fd1f6b1e543914fb384e617aa7d8c07f07da0eca7d7c4f30c8913d60cc81c309ea19127d2c07f06c63e927d6c3e71f5701841b0838a9f53066427d83e909c13e9e02d83e70715019602d80df00c93e961f283b29f470ea42c54fa18752124a7cfc79d0f3504060808154884f18b42b5856704fa0832212c425084e00ca7cec1df04ea085210fc1fd043d) (ReplayFast.packedGroup 6 0x17a28bec25b03a208ec114517b87c2150c1c15179818202bc031820ea2ef17d414d47f987da1fe28bac589062a089417f42b58e8a1e943a1876f0b6e161c310864a855b0ad405682aca2e70d4c0b98644a2e30c7c15d82fea2df16e42ba85faa2db3e7c325516b8b72459e202841aa2c713ac895c7590f4944a634d87a091cf12dc22648d78b0218fa090c4290951046e09080190235232e2db864c918309dc19d48b388461132453c5a70c8920de06c84168ff30da41c544a5914e1294473807300ee01c489588d7106e1fe446084b31166458c4654837a25245a441b512ba256229c8b391698b6219128b3c4b70ff223028b2c5ad0c3d45062d58644a27f0d8c1be51278b02449a890c5ad0c891fe68a088d7227e12c425c87411166232c3fc869b06ea107c890843ca28301dc038847522ca45043fc88b307fe0dd41e3871d0d36448421f516580ee01c43a1871f11660ffc1ba83c6a2c70ffc89887430e3e0f228b0c5810a6d457e26084eaa2bb12cc211844ea2b705440be51598e361d4a8a1d1432299455e210845086cb18b429c853700a20d941be51558842113a8a9c4b90c8945462588644a29f08c4182514d8b6e162a8a5c5170b3945260df8352a2871da438c51398ea613a2898c4c1092144b60398077223a107c7fecffd0e8141ce25a88e582a212a2470c1b109dd218628d8519006512964308645094a16c4898883690c3218447088d6894b218446b84a511c312e489c44a5894a1d0c3b785b311ca2384896864491cb01dc03a858a8f570a7c83944a580e601dc8a1841d094a124c46544a591ca218446b84cf228619542e385d3227e1eac037807700e201d421784a5076a12aa252c6550ba6175432c84a5033a030c20782fb0a0e445c6f351478baa030a8a1c8e510c2235c267913f0c8a450c2d788cb106e12a418981510ff1451613f85e691cb239443088d7227e01dc03880752286232c26588b3228e12ac32c86550b664524470858b0ee21c848a25149833a09fc43088d70f5601bc03b807100ea177406186450b26379c06c91170a0d451e43088d70996451c32a85910c89451e32a83f10bce09fc32c514587921004453514390c2235c89f807300ee44742488493118212fc20e847f08d2140c7d6844ca27f01cc03b84b1096e44fa8a0c07300ee12ec25a913f91964474460513d854a0d52446c2310b3d218643087710e4201dc038913d1165218644688e100ee01d42c585b310c2195a893c5170a71223644691270c8944be11882fe90c32184184912e911b01cc03b8071111a1fe425d84b51182232c459911d0e861c7c89ec3c907fe229a446d13d061a223289ec3250cae171c472913d227344e43fc513d80e601dc25d84b51182232c459911d226a44ee38f8742a2730c444305137854a186a893d12711ca16bc895513383b208da893d127226544d603b8071224944ce03b80750b6216a441b88e10b1616cc898c657061644be192888ca25b16ac895512780ee01c43b88721224d44ae41b9129861e2182893c8b3224b100c1e451238502069c1aa5121821e218288fc3250cad447620f8492a237015c38287010d7e19f40048200a23301dc1ee8678a22f01e406a80c2a22b00640fa5079a0f21532889c04b0125444633786fea21f097c1a18318a21b14742ce510b897205fa832c27106924192884c0190125441e2698429094d12862508100a20b02bc056909d0a3a17a2881c5f10a861702355c0830d5606d2880c0dd00d943fe0cd8130824b06341658124a1fb10a425884c9094d19d613181d30ce943ee065803b0786021a859c5a9216543e615780c10829427e27e86448a4b149484f50f78abe18ca87ac60d056543ce25d8644a1e300fc0bb50ef85b643b61b6836b0c6543ae2808410a1d30d9c1be50e787ce0e2a872c7330e821232871c5d30ca9438620f848c8497035c12550df84e6195a832c0e520c943761ea8678a1b7133c32c424b8496012404a50d9834604c2809c6892025435e28b8536a1ab169c869c5c70b414346139860b055d422602e9088a19f184c32250cd8182104a865c33b21930aec18250c78b5e0952862c3230185421613881a52109430e0d28fc8a18317ac2f490bf8a3a168a85ec4e7080d42ee1ad8380a173172406146ab8cde1aaa85bc20100220e0a858c3f7216142d617286329f9309fc7e450b38a2e168a858c653213942be1e18084a15b139c0da4013824e3f3400950ab87ce104a854c60f0c89429e1b0837c800b00141c050a5824e1a2434250a38cf2404a835c67920d5427613f85ea9fbf3f7c0fa508b87ea3eaa843c2c905e9420e1ad8382a0c71c8c20350618ca609fc19d503381b2025233ac0830cea08a2817c0e3038540660ba864486cf0d9c1b286329fa7133c32a479d80823eea3ccc75909d11e5e08e84bb02f51e56071841282e3011c0b8909c8d931b2437583188f2701c4841479180ae40623c7c0c72065155603085548f1b0f54830478184be418a0c5c26703151dde2b88fd28eeb060c845406780c2019a3b9c061210d1d8e131902e828701cc0a141ff80ae07fa043c071010d08a603a8228828b01cc0a2438380b20e0a041c07101050eb603b83ac870301641c0438780b20e1a1c2c0590709051e0398146840b015c102420180ae0802101c057040504ae02a812a824f)) (q (ReplayFast.packedGroup 6 0x1ff63ed805f00ba1ff431d8843063e0bba458c05b1a9d228e030805b10f733241c68cc690e7016c7cd48438ffa1ef48ed884290df101443d48438fb61ff431d805f00b634923fec7fd10170bcc31f47fd8fb61ef402d8021002a21bc31f88a3072a210c3fe8481023a488c4054843a40a016c451839500be34cc010801511aa210c1ff88b103fa120408e922310e5228e030805f00b634ac6bf88a30af215dc10c821b1a2e351c826920511c5228e02d8061004200543fe8481023a202c0868cc890df1f6c437805f00b6008400a8481112e211c08e810d197e200c0fe8f8890bf043421f47db8fb6228c05b80a900b618f442f81c9244a342242fc05b0042005442f87b30ffa482c08e880b021a333a42fcfff00be016c42f8d2e8fb7016c45187bd00be18f43ed8fff1a5e476e8ed881510191f6e90685810fb5483605b80a90392016c684805d19d2008400a81332462333a3edc7d3080a1f6a40ac5811006101440a51db8afa160442f88d5080a21ec0fe88e2917f0e4c695485f8afa4832421c84303fa217a408c2171a951ef640887bd245e482c45f47bd816e1ef405481c91022017402d8021002a48bc8ed8137027232dc918d20b0239476e02d91db1a0d48be02d8d8923b7476c31e522d99ba04d466047bd9022017c31e87bd245a3ca48edc0bb0152476a916c021002a482c08e88bf242b017c02e805b19b6017c02d8135197d1ef640887bd1147228c905c06100ba108423648a3914622fe3e987cd08ea1f0a451c8bf08f211dc45148bf917e11ec44b48d590ea07f446a47bda4164854408805b0f7a36228edc58108311ef602e805b19d20bcc05d80b701520184010801508da18f42108429023a1384667922d0f7a04cc684834b23b6195a916c0bb01523fb420c52218ffa04344055215902218923dec7b324421ef27cdcf9b1986017402d92098266337a7cdc05b19fd3e2e102868f02553cce673813319993cc60108015023920462408f31241618ec9088811004a00541be8f329f1348144524f3380c2016c6838d8d1af235b41c892249e6302dc05481c924224824408c63b242a2042792cf891e623c942a18f329f133e6c7c485451f153e6e2a385491f3548ae31b922aa2db45b43a847998f32193a915c64b0f331e643d25229842e3532913c4b502a205e2912c8a30f8606c4440481180c2017c02d8d791b1a34b42a392051021488e0868cd2a42b018402f805b002a008c90a81f5240a35e46c68d2d0a8e086c4528d490af20a94471522183fa1f5a90fc64509760df290eccfb043633f287ac0b9015243d23efc32506a91eb63ef87aca43712d4322521980b632ea90bc2bb05e1413600a8023209a0bd290ac05b242a346402f805b043234b290ac05b1b19482e46b920aa427344c10b8d40a42302ec0548412a41f200c906c86f03fa2292905c0bb0152016c20c8d54a413016c6aa52078b6214fa902c06100be480e28a856aa403018402d8d50a3ff15246a351fd817602a48ed510f830a443a8fdc2bb060147e61ad838f070147de0e78269040147d60228fda88a30074012802b0062109422851f39f960e2a8f8c3f50715473605f80af039141a61b183b28ec74004106426b832209ac83446cd831203bc095429380aa063c340428f88560dc4319428984c60812114c0770b0a074c114879104021d8c360828f0dde1702114c28904521b3436386ef0cf60a4c2e0428985160a248e685c090a30dec026853c8fdb18cc2cbc3f10b2e0dc41da47b78ede1d0a3d6c7ad0f9a043c3db47df90a21f7c08687ec90a3042c0848850a3df173432a51ed884218ca8f5c4b90a0d47a61938658856b130415a86270c46161c80e864a856b130415a91e6a27f14e429b8051227d479e260848ca3cb16d428785868133012c04c50bf80fe01f485f51e382060b1a8f0c63903fa41e28efc4010bf1477603f807b096a12aa8edc609083147662418640a3af3e7c3264dd58b4e3752315c62b0e6e10e28eac11d02f9472e25891caa3a716cc32b51d180f201f42d88252a1a701e403e82a521a5215603c807b10a9473e25b847f22a947363a68680a39701fc03d84cb0955215625c81bf02f51fc61d485868fc711dc7f947cf8fc61fc43dc810f0f9d1fc6085810910a91f8e3d887e3021a1fc28e4c3a90b19471e36f87388f2f01e4013801700f61e5c0bb51c5802e00a40fa51c38b0218f22a9c5530c65470633385f8a1a716bc1294e9f8166029c1594dd580fe01f48694dc99b92470470c815d1ba90b4616887a09b93372474f4e0d8982123a6e4ce0d02be37228e0c15902b636aa8dfc15d1bbd46f613a81df041d46ee13791b4a37318cc0f28304a36f1cfc3a984eaa36b075c107441781ca105a8d9c0e1069e0aaa8d8c3dd06be46be2a48386a35b03bc81351ab8c6a19328d4c0e1234f065c06151a581c2066406151a384da08dc15791a18b4e16728cfc41f091d189602e862491cb10a4472519da30e030c03d8304a3370efc1de8daca3331a6c3b65197832e07248cac48323270bd4320462580c211ba16ac3f50ca90b36166862505a9464622d836d0caa157c1c5518f8476089a8c6c48b0755462e026811ca3131a8c3398084828706240778142a30f01f413b80c2a30b03ac0778d9ca04f0154813518380a200ca8c0c51f0c6545fe05780ad0ca6) (ReplayFast.packedGroup 6 0x3ac04e8d7b022634140998183024e1a3435687bd063635e427e83fb018e184a1fdc4fd09c6016c030805d19ca060c09981b502be184a18dc4e300b6018402e8ce5030603ac09981270d1a1ab40548015019e06d40ab815f012632ba092c15f024908a603a81d30cb5049606380848227018402d809d1af6017467280eb017602a40928113082635e2089cea3067a016c030805d19ca0d2c6af818d00be34ac1a78d4704ba0b2c09586910dda0c6c323811301a208a481e818b00e233cc0b38cae8453016c03080bb016e0f541fd83d107fa35f46bb88db09c2125c650412580c2016c04e8d7b0a0208a2089c05f00c2016c695805d19ca02dc05490950382070c6be834f069614040c78d471abe35e412e80d105960f5481e92170f51027602d8061004a005404e8433086e0df46b4409d80b6018402e8ce5026a228c04e8caf01520054049805b00c20174672813508e6040c3e684bb22a9027602d806100ba3394075809d19e6062485287fc813b00dc02d806100ba3394075805f1a5602e405b802102aa055c08986850d0e1a243388125024e357c04e818305f6020c6828d3b047208f48d98d46914711cc030805d08de13243de47fd806e05740894593804a005425b837c845318ec24292310b2505c60b892111f36018402d82290c2335446a7838d1aa908a67cd82290b27018402d844b1ad235e41cd8d7e8897484c6b9838d1b1908a631d924682e33e6c923844b0172018402e805b00a6008c27192550452364492d87fd1ad234146728cc90a0219140c78d7902e20f541cd8caf1afe01c401d80cb078618446a3825d0cc61e4c2fa8239047a360469d8593046d1ff692d805d00b61ff46638ce31a06063c2808645242635b40b88d73195a032c69c80390a6234523fec05b114614041c88d0b24b61ff2451c39106b60e341ef925b09c602ec05c805b00a6228c92c8d071b1a063c3228171196218446a48f310e0e1d3c1c384c70a8215243238d8f0c0617aa308c6111f713cc6038825d01921a0a6c8c2291f36491c030805b1aa2353c67f838d0a023552307c05b00c235441ef80bb01721c1c3a78387098e15042a4864724ae3572114d2551f36491c225806100b6496c3078d69045235fc0d387fd897e48bc28346139e6232ba114c05b00c20e6c6bc81870c8a02e4030805b00a6008c6c886130b4e16bc30287fd1a8e08dc6c08d7704ba34ec1f185450451183e923847f0c1d3cc605d80a9247e1052307c44b097e069c9238f9b24b6191402d8f31198e0e443078cd2a4b7008400a84fd096e12e408c88a2a4b3017402d8ce3071a339a909c3952425228e02d88a31999183e321860f0a0d495e30485eaa4ab3e6c923806100be016c6958d29071a0e446968d3309fa48ba043c241010d494e2809210a0e3145429b4f9ba48e494c02d8025002a0df422480bb01523e6c66690710825494e9238843802a0094297884306f9198e331840aa4a31a0c3a784c283ff073c0ff52398c1648e2927c5b90a9549362dc8317235548d627e9234a49711141be5249871e353a923c44b097e1892922c06100b61ddc92283931b194916030805b0eee364a81ac1d30f21098e1319034a46b1914914c0bb015216b420a4d91817602a420a444ba46a48a4030805b1b221ddc9228d7b1af235fc1cc844b1ad14916030805b0eee49146c48d93071a112c6b7524580c2016c3bb8393071e36346b6844b889632e2920c06100b635446ab83931aa936463de9229246a49046c8524380c2016c6bf838f1ae5490605480bb082a13cc890523f802a40cc91ec5af0c8948ee2eb86569b23018402d8d911afa0e3c6b8923b0897009400a844b06f948ee02d80611afa36441cb8d97072648bc6c55239817202a41594d3987a6016c02992391a7201d413186790cda16a405d80a900b6009400a85b10a6202541da8d15195a35ac11f83bf010d48e605c80230b6216a411b52379b060f04658460f817602a43078414a46b48a43de847f1e6148ce6ad83911a9d48c6012801506f948a6914806100b63322917c0bb015242a420a522980b61ef42418ccf071e331c0128015244b473c1be52238e061c047e6867d000e049a90cc4e30f79484e1c88d6ca41b145429c52018c5a11b28d6d2291a65404632280b9015218442d882ae8f1f01cc3c74ea3816e376605481c89b9b060c6cd4ced99da3a8c0ae8dd899db057c0ac8dcc997314bc3224ca18c8a1ff605d80250ff9327e1af83aa91ab06248d6487589661912421c4450c89205640a8cbb193a056c65c4815902a32840ae8cec902b057c0ac8c9e8ffb169c1da47db84d209746ae860b1a811ef63de87db0ffa210c31d88d510ea480405c80a900be016c1c68d251a9e160440a85330566484a43ac63b00b602dc0548021002a07243e9887324020e348088d4e90df21bc43a48d5816e1ff405481c90fb6210c31d805b244a33fa421c7fd0fb61ef4421848111a9476e030805b1aa20e546ad4f9b80c2016c8ed48d5816e02a40e4806100b6008400a811d1f3623547c4813323b7334c1ca8cc89f37008400a811d016e02a40e49225112e3e6c423504d9fea10fa7cdc10d24313e26030805d00b633ac1ca8ce491ab018402d8d0b072a3412421c7bd11aa1f0a3fec7fd0f861ff43e988430f79238e2d6853691ab1f4c421c3ff0f91))) (q (q (ReplayFast.packedGroup 6 0xc4418489f891f7043408788faa12b15d420d4847807a211a832c26d056541868308311061227d2830c9d9061a2d1282dc9e1061a2d32808c1b111dd3f8e079811e9f9f15ec2f64fc98ede479273ace211cda139473a4fb9972216ec5cc49fd86120c444fe4fb584f217a23f3c03d06221f9a355c0c70d551bfe1f886fe810703340414f9b8c6a493a7c4c0d122ed3cc61f091029d5318bc18047b380f21eca30ac5ab0c29021e01c8086856b16dc15a4ea3819642ba6f2c27123511e36067878c8f0303343c04839896a20e269cc4b31a7132b60f08cac87570f441d546ad833e1ab26ecc19f09fd049601b81249ba309cc82d4d91862e3fea6c7c1a520c1239625a88e49b0b03e487f4d7d8b5a449a3bac0550ee9019e06e80668aaf16a48a541718aae05c26bac481241512860cf84a09aaf16647f145958b2a0924413c827012a20fe00d801d107708dc06083b490730544255483382a220b625486310609209e05680af046e00c41da44cb8996219418785b10b5a20ea410c40309d1132e432830f0996208240ec309061e2072410c5b10b5220e2265c827061e132c2d8807700e201d441f914d0ee21c841e484011041132e1848827061e01dc03a85b1103a0c9432c84cb0ee2474c2c544cb897e01cc03b87210e8a44d42488833099620b269fc3250cb134ee0df91ea9a7305443d64d158afa18f422d856699c7075c10648278b620c3c413486985760ba2432c8650b5a21a2432cce310c9340e2be863e99c716c4671881a90cb16a44324ce380ee01c46718d030ee21c8442683c908022122681c07700ea162c8a685b3223e21b2671c30b108932c61378212995b0b641084ca183ae084261cd0ed21cd236e1d990b29163145c2d4853891470d2c8cb487384764262437c3f7034a194c270428983a60a22421c42909aa11a2406c04d023d014e02991bf1d511ff607280e10a111f6e3eb8c3d0b6a31023ebc5b90b6e30e23e9c5150acd1f3606e82b28f9336347e78d928f67016c0698fc88d1f1a3c09447ad884612a23d3c52100650eae1ae83bd07551e6e2ac91f08dff166c1da46f783be1e6a369c0db20fd1ab61f784a309c11a1e07c901a8d0b03840e081c905560acc32dc4b9247917960d0833a842b075c10a45e38bc603042f2461584620942309c5b90c9a1e84372873b059e18a42a641718c5a044e800826f041d02de12f80d10bee3ed204ec399078600ec06583d306b647e437f87010dee1c9c1bb8477080d00f6089803d013a017402d8ce9071e02dc671411380b600f402e8171013a484492c8ce702263e2490c901119ba3e2402d805d00be336c2998cd9042e2032041c15f010505c691a81708b2719c435a81ee82e300f402e805b19ce3e2404e925902e214cc66c417180ba00f402d8ce7013a49642c98f8902e2404466e805f19b6040c10b87b3239e4882307c0bb0172180c2f4403d807a120c3de44ff8946055218dc1f50a7908a603880771bc9014e0af81591ba100f604e805b007a0e4c1c780531ada02de012801524160df2029c171007a027409a81030f7a473c918805d00c211bc1cb838f020602ec05c805f00b6490c8ab8d290f9a11d43e984cf00a61f5c2a492571ae9014e05d80a90afe105201ec171013a040c02d84ff007a0f4c1ec8d891b0a482c32d87cd1ade0dd43e4403d89fe016c0b880b70f4e342402f8d2f0636027401e82cb1ac608a40298d9307221eb46b7422980b602746c4838d243235bc3e985930a15014e0c1805f00b634bc07590651a9609740669026807b1e9c0c1805b00be34bc07580b90152014c3ba868b0c1e1b4c06780c7019a36246598d4b0f5a35bc1ad803d072208a46c98d3f0c2a0914157460f80be016c697825d04ce09a46a58d631b2a0d2487a9239248902de02d809d0d0e36241c68d6f016e164c0b8810322aa48c205bc0b700b605c418d80eb09fe02743438d8907a6376402f805b1a5e014c1a7834b1a96358c12e80d1059606343d386d28a031d6437844ff80b602740b880b7015204cc68485011ade0e346c484ff0d0a072227fc103242213fc22983fa8a03016c0b881331a12017c697831b020602dc0548025002a1ab46c48501038607241a58d630596487c02f805d0c8648c42d6844f10de18c417845018b26027402d8171026634243568cb924890c6e0b8805b0636140430781351aad183e02e805b19bd1406280805b02e2040c18d8873013a22c41c692531aa9140602d831b02e2040c43992530a02355218dc05b063649046aa809d071a353c280c84323b50c6e02d805d19be017c692809d0c2649249198d4f1aae0d6c18d86931f9a1c1c2808cff0f4e060c3ed84e309ee183c6ac47db80b6017466f8183013a48cc02f8d25017602a4029841923fa1f6c30a8d5d1a820f8406680a48a03027402d8d4f06b649246ab923300be349428091fd1aba0f848d7431b80b6027430992491aae02ec054831b00b605c402e8cdf01d633fc0c181268c27184c0b847ada45202ec05484130b2619123d4c5331de51ab605d80a906361a1a344c18301d6049a343d2110d0b13ec312465b804a00547d2915d06f9184e08180bb0152009400a84fda44a104a041c24101050ff6185829687f706fc3d6431b8a02104a158c5ad0b620ac2089c025002a492a04ec06100b605c402e8d5119ca) (ReplayFast.packedGroup 6 0x3540e4522b84da08da7c7c3251fd20c0c51dc2790cad210615d833125aa0bc241ec2ff1aae18ca08ac4bb022a108c69c8151095a0fbc41292ec906316dc915482586c60ed208ac82525e20dec1bc842109761ef4240844f022a20bc0198fcb01621382417c2c10a3618ca415c3a90569209641292f1061e20f442092f2904b4bc441892d914764bac412830f105e20ac979482988060ffc6164825861e3e3c15a83a9105220949794a3b90624bac96d84c114754bde20183ff187d45d61ff8af09f2f143c2dd917523553e3e2608aff07523e3a51dc30f15be2c9c9468ad10c6e2bf42018f97164216e420d857514753e5e593857d15de104451d85791f2d3e3e578841107fe3e3a97ac1bb06a920d62dc841a90634bc41878831106a4bce1bd83790976108496b848122aa04549798033058218ca979c51b0a2a47ca978c4bb25d918862db83a91f4618842c38225062a189c18181411f413f7629b8fdd0a7d4bbe2868586a5db1084240844ca5d712ec89052d980fe4b641f786ad09c24ba605e81a51fd14b6669c92d8a5cf130415a916116454b960ee81f495b70c3c1848ada8c4316dc2c386210c994b8e15d833106014b8615d833105fd4b7e1b88536904f12d441388328fdb196432a82f90fd94b762609232a5b70c3c58952d788424b5a56fc30915bd4b667eb83b906de4b5e2408468a5ab1bdc17f4ac786162b1a969c305060209dc11b52d187fe13a2967c30f15a54b3631782fea59712cc89052c98b5a14542bd8536a58f0aec19682fea58b3e7c7fd52c38b5e21d218dc5ad063540762dd883f203a46aa89bc5ad226d4b061dc8fd724254afe15d8632a23f447c11b52bb96e22dec5b992bb16e94af61878b02a57713048b052b985760c1a93fc2c305fd458641f901d255d271e93f8ac29077271c41d9160938f0c2418889c6a56f0c3c57e449b89364ad67eb83b7077202fc909529d821a10ea88fc51b223d4a4e1878b1a8b1f107c28785bb0c6a20fc2c7876d0f3e1ccc94e864ca5230c245f649cd86122f623b4c73d0ed24a423c4c30f1399163e287841f0e7e1dac3c4911d2526163a959c22506094ac63d292aea54b4a945a452af8b7618d432552ad8b760dd41ff8f7ea5570c3c58f52a9861e2c5a953c30f15b14a961858ac0a5472d1c1858abea53f4a7c950c309061e2b8a94fcac706162d4230dc61b076d4a7618a82b705fd302e1848c0aa5270894949529b805a08da94cc0d501214a5e0858948a52b0fc430b529382820adc1825291907e2dfc8f38b86a51f2af418989d8893716b424d528d857645c418f82f30dee0ba2945c30b16854a2617982e8a50f0cd432c465f857218e432f5053a0a6187a82fd05f0c3d3f763178fdca50b14340f48538a50702f40e05281821a23d293fc30b169949f61858ab8a4f71ce434e813ea4f309e417f526fa4de2d4293bcb8d0b762e1a4e3c30f138d45864e2830b13a520ce25a88328937126c18d83b507e20f9489bc5810c2d0c6e018801d063520fe28785bb0b0d20ee1869136904f20ec41f882722c149d618789caa3ab0c248d7c30f15ad45860a891d495bf0c3c56f513786262ada41dc02d005e20ea1e5c72107950c6e1b8836306353f3e0248092893701fc90d849b226e191424e8303060a18bc15d91611f9e438c1da80250f56030c12980d9235d3f3e89b8fcf0675458605f83b506c64582939c1fd06ea3c2289bc0ad01820a7c1da8253003a024a7e7c2a50c3609441298049012602b406c91371f9e187a937c5bb169549a618489dc8937126c117858124de49a4121853906e2165c1da83e50c2d49be937926d005e090c30d83b4a4e30c244fd526f8a2a15ec29c853703e60d8c7e583b4a4db14542bd853893af275c1868b428c370f9430d526b87ca0ed2934c61f0c320f94804449b8cb2191432a82f709361fb2933c3310cb149961b483ed0769498e7b88f6d071a3d9a930c6310601497e15d832f05fd497618282ff033a055292dc3110fdd4966087912c910300f44405257817e04c292ac4050af217e2929c2b9058d493e2158032a4971da43bc52498c6e0c5c3265247805e007408e43bb86e20eea852c50f0c6a4292249c7b7092549161b883630a6d07960f281d90a7148965b8922516ed490e4ef830d1695490631684688337066c07c81549fd7143c7f5522f81c61062914c12308dd440e9179102a44b48a45bd50f5a44a43d23e9c57d0fa541c62be9070a47f050418a8733056e0c0291cc76b0ef617e291ac63b19fd48ce31a85b90c9548a65bc82b516e531ee9148c7aa46310145ae505b81ca0aca4fec9fd20b527de18889f6a45f0c4418489fea45316e463a49f7861227da912c31106122802910c5b70b7630ea90fc5b70b76325290cc5b70b7631da481c10f021a240a909c36f005e11c414782bb026148462db85bb1721479e20f91e6a41700cc16187c9885a18ca3bbc7770f9147f620f911d1fde10e28f5c42d025a11c28edc10f021a23ca8e9cf9f1b2141ae068906aa37f0c344ee51af8b02187a8d4c73d0ea1465e39e911c8c370fc430d51778546095a8a5c0bd03914296852858ea24f16d463c458f8a1e16ec2c7511f83b214f23ebc7d7187d440e4f1830d169d43fe8a685b70ede1e8c32650f593ca0c345a850af83e614f2852c7330ed942662dc91aa93f3)) (q (ReplayFast.packedGroup 6 0x2bf45808b0309d246a43a983a90e7e467c5844b03880645d2580c07b2686448257ecae9160624a41ba83ff021a41342744acf959602ec2c7830f159e2c4c5848b2909822bbc57dc37507fe11d457bcff7209d2b3e56580bb106a163c1878acf161a2c0c26083a9056a45845858881160d2b3e1878acf0752107c99f8af323ce1d0434d830f0c7a11cc99e843b021a248a567c30f15d22c5c1ba83ff08ea2b3c4948141146a043464b843f162a1cd42db857923812b3e1878ae908ea24a451a810d087e1cd4397870d0cce1cf41d28acf0aee22045884acb817605f441a858f159618f47c78d3f08e6050425f830f15ea2bdc492841f233e04347fe4ad1989a10146094acba56e2b44405830f15ca2b2c5808af715fe28c431b84c10b6e10142bc841a95a3325c0a0888110160c3c57a8acb16022bdc706841f0c6e0ae47f58afa910316b496492e524d920d60be928d0b1e02ec2b885810afa104444084b502a219147c7852f0bc6209c25f8afd061e20d4568840316422c9c5798b2506ea16d47bf4b278b6e106c7bf863506ea2bb2590cb0d260e2b32568cb2b16162bc49568b22906b4bdc5948b2715a220d45904afd95fa0c3c5658aff15f62b9458085b50c72459a57ecc67183631846328bb70c6e45aa440c581082215f42b8928d01760c3c4408afd064a4c3c69f8657097e13742d985e704e60d441aa863b034e4b9c97c840325254be65858b1515e20ea41ff84751f194b9e97b8b27252717e427691e18eb21e0a57ec5710bc62bf4949840323c24b9c58b8ae90b6e11d47ca863b1ec14b9e1d4841f056a4cfc57951e196064784586529396562c548f0c3a925cd2bf697b8b2916262c9c5688b21098220d631b883491032bd457e8acb15fe2bdc5188afb083e0ae428785b523c105f60be932911013f7e20183ff17c92b5620183ff184522062c780bb061e0c248ea8adf15aa2b4c9a08ad882fb02ec97c9359096a0544413930b11024a4c4608631058612b41f783b5003a0d8c7ef817ca527054425a80bb26160aec94992bea6b3163c05d830f06124a848ea8adf15b2130456a83a923ce0ad48b0874115c22b7434d8fed259211cc1b9904ea69716dc92452e580a20d94972533180a24036806837ca6471bdc990c2dd05fd4be62c780bb0ae216042be830f06124a8456f8ae115a62b742db84050c6a106c25f84c1104e2b62958c631058612b41f792ab876a007408e817c96370ea48f248c1860a23041804b198e8a4ac2567ce0d162a2ba49918a348b1f02ec2c7884115b63e3c1928d3f0282054432b8acf0c7a11cc1878af916362c145759331161d2b3e1fb85b3017615c42c0857d0bce09e417f82b7061e2c6c5828acf146e2c6458781fd0a1e18e420f9078a52710c4969801b25f13f7e8c5853a90830aec198884125c2499c32b8d57265d163e955858f15b6325c946930b01763f7c949830f15f22c1458e8acf05724c845878827097e4d5c3cf86d90e6218f4239892b021a10fc163837326954c8620f863d08e624ac086843b0e6a1cbc3b78f9f0e7a18827efc58f15b6325c94685710afa0c3c57c8b1b163a28dc5758b19159e487c0fe84010c6a143c2fc854d1fbb1d7c3bc4c97a61616b42c08fdd0a7201447ef4b1f8b6a325a2c7c0bb0282054456d928d25264c841878af9163e2c3c56783a9083e0ae488e858f0e822c6434d857d0c7a11cc94e892aa6af16dc31b864a9f1f0c947c75355896a44829a9c3ef0769209e0a884b5104e12aa9a8c5b30ca94d3e08687e2a69b09f4106534b83d214ea852c5150a75163e20f858f044a42929a4c5ad24d94d1e2d6853ea68b2d9c5ac8b7d17120dd420f83a9209e3fbc97f5139883e0dd41ff933d209e0ea4398931522714bfe97f848ca68705240b48fe6a683107c1d4933f88ea4cf61ba83ff08720f1499dc71f0e694ce63ac92ff09d14c465b18b5516e22ddc9888b72a66f0ea48f3417d82f205f406a8094a66b16dc2fc5333803600c41be533187520dd48fe532f88c618ca5f5cbdd06ea2faa996c5150c65383620f8e0ca657317c1ba8c36a6531354472532786122f7a992d1d525d14c8e2db9254a6430c3c582531f85820bfa98dc6370c254286850846aa61718bc28d92d2a5f3047490252e9957a0c2c5a2488181624ba2427c84f108d21ae9858b828f8700f43e1485ba5e60bfa427c309110102ee97884bb224210441bc931b07720dec05d8421090235d441792f910b621ac433884f0f72212c42c931708f64c761d48f8c90b7217442d92f8a63712ec2118d3902a212b498cc3ef10494c5e201840516a54c565cb84c117014c4e1d491a8a6230ea41ff91a8a61f0edc945c3ef07e2195255dd28b15754c3628785b50b114c2e55f8b81168e2d5c5bf828d080a16d47a4530995720c2c5a051a989d246a424853078b6e18dc20d530594860c2c5155303958a0c2c5a752fba5a605e40be801b03760252902d2d50602065c0bc411581ae0aba05dc30925e20dec1bc81150976108441780bb25f201ec97d8325260102ee89080bb11020c9432b86450a5e4812980c301060601f497952ff897e34fa97ec07b00fa0c0a902c0b9240a179a97dc0a7016207243cb52f9a5e600cc0a692d2a5e70b041618032a5d7146c0f34f8f860601f47c752db818202bc15752d9864a0d4a96ac17902fa) (ReplayFast.packedGroup 6 0xca985c3e908254c2613e820ea60f104c1f586189817302c5c652d583624bea79ccf3925a94bee1ff84eea4df49bc5a65291842e3492939c3ff0749497e21682bf0c650ba631882e8a427043471051e3809e04728cec12f08e1460662183ff18d1427637287a09fbf03d407b86329e7306640bc4c6b896a129a4e6c1c902ed20b607d846c8fdb0ffc92f46d989822bea33ac08d02f5182e21884a8856f0c2453940258a2e16ac118859f25f600940a884b5105a0c0c13f8653034a432a012d2fb0a2e16ac118859f0b460fc403f8fb1076600941b1836f0a6e460415b85c70c16172c3228253011a05bc9858302856f4c0c28b85ab0462167c2d183f107660dbc1b18537230215c429e81e9004a00c47d892fb00fe0e9c2d981570b0642742ef85d7260e18cc10680ab018a023415b82530502105c070864509761fb48c984730c761b6433a89cd0bfe1e0c3ac84e9097e484a33ac2391fbe37d47878f391eb200ec33a46d9856e31ac36c8bcd155630d464a8c5d24e631ca4e6c405262e100c4e64fdf9e3e3f7c1848bee9fbf0c247ef4f1f96da0ffc5af46d9a5223c7c2ff877b0db21cfc1639311020605da78fc401264d31ae5268b8716b22dcc59b8b671e3e2e2a3f6c57106de0d8c635919308e618ec984919d262a17fc3bd87830db21d6427484bf0fda478c0bb5315880a20a460a519d978a31545518c8b10524672984cb3514962e0c5bf9317233931ae6408c27190a2f0c6358a9f18a23c7e0fe837508023c7a92fc37508ea3dea8cec1fd1e1d427628b85ab0462167c2d183f107660d8c012807f228241c42f5909d015a4c241815181804a08c42d582bb25c2497c8c082ff065a42748ce860b011a094a988c14105f2124425f8658980b30141848b84a60f177c0618335260d4c2e86185e508e14c260a4816f018609cc12952fb8b56486c11885170b56168c2cf83f125f601fc1d98025218a0c0c0a480c3053a094c0b78644a18b0c84862530782920c0a981c5ab22a54bee04682a304a54be64cb8479185d4ba62db841aa5cf0c3c5af52e588da436423452cf82a212b28b5c30f14952b868b58ae0837b133c0de90daa58b0c245bd46cb864a436a205c6cb081506f625c848323b214140de88a2a57b3ff424752bb861e28f295bcaf3061e2d82958c33502920c0251dc33314760bfa956c4bb089d4aae18789228f6f161c3db8490a54b17dc81c52a38c661e9e28f87a6945b0c241878a2c8e670ae431b8732a527134c1da84aca51b1304962872ea4fb1b2c20352778b9a47bc30c90850c2d49b626e8654a44b0c3c5a251e7861e2dca8ebc57f0c7d3f962ea8fe523834bd406151b9a3ae1de256dcadb254946be17a863e963f487c58f8c9a97e70c245f951a9890245528b1d1630c9d467e58b830f170945d61878b2aa2db188c247516b86124c0a570cae1169d459e8b684eaa2b30c3c577513986123032891d2110b6a2e4a7f7d1b925a51f8e7f787e295c30c3c570504d8d3a1d727f5c1fd1e553dfe06d817e9e93143c31c85b51e4307f42a64d158cae325e1fb865898cf44743db858698cb2d541878ae698c30c3c5744bb7a2b20f12592cb1916492ca61d483c4964f12047f64b25a59e2d02590c47712452c66184927c96274af45b84adf95be271a567d1af16892106235846d07e61382413c40107891886023811c8b1f09f43b1417d8a6e01440fa40bb82fa02ec4138151261612d421484d30c6612b416192aa82fb18840be858f2242210464b83251a7e01ec32b83f7108e4d0a420c6211082163a55dc0bf082521062c0863f10820bd22c7c0bb0c4205f42c78b73254a25049a285fd88f22d622c7cabb1f1e0c9469f81410cae12fc2d985fd0b1e2b3a2fec93d16aa11ec988458f96264c5c2fe919f16ca24fc5ab847706ea13a42c787570ae247022fec7430e7e199c3a985fd224613b2589cb8316da4d045af4abb938e4ba455d92a29623145468a4abb95764d0498447698bf61dec3b4877896030fbc1db486b851617ea418c42b0c651da63b58f9f1f2d18860be80bb0c4215c42be858110624a342088afd10d62d9c5c48b7d17162e345ac83a924ee10043b487790bf12bf65b18b7116ee0ea4912486b90d64c54567cb6b16ba2bec5c0486b8bc621ac5b28b57170a2afc5c18b7f14962cd41ff9211051607f47a48cb11e5921ae4358b6116022dba435d211098221ac5808b6916da18d48b3486b96a620ac5af48318c4216042be817d01764a9420882ad0bc621ac4188aba8c432b3c310817d15752b3e310817d01764a949518831a5d22c04984462182fa02ec4188b8d16b22d9c5b98b7d06ea1884440c4730c7918865c483a9209e47f439a872f02821dbc7cf873d192e18845c5483190162b3c5b78b3116a62d945b18b6b098211d44408b6d080a20c2440c4c116d62d8c64b888102822da458c8e0c959f2b3c57e8b0116ee0ea4912888125752c0623a913895fb2d845ae84c107520ad48b08b5f11022d6a567cb7116ae0dd41ff858f96ae292c2c78411170615e441acf7d23ea36322c7cb571496202c59a85ad11020d945bf882f03fa15dc1088f2123ea34ca0bec0bb02fa163c0a884b5104e20d496992fb1597006c016811c906b12d40a892b08b1f05f441a858f01762b2c567863d1f1e0c9469f8473028212fc26e87bd061e)))) (q (q (q (ReplayFast.packedGroup 6 0x42168dd88b09c2747bc3de4dd58b4e18f46ea85c7210a195430b84f70f791ffe05980a700f201f415982528f2f100c277405380a6384a255c07900fa431a013c0b5016201fc03d84aa803f15c431f801f21920bd200fc02b003e029c0138017005201ec2b8863f1f7618f4980848106960d2408e879723a21f3c0fa87ff286f32f410e8cc08fff1ffc18887dc9c5308fc11e8e28a86b15c48f750bf8b5642faa19c62f0acd430686085a09b03151c6c04e11869218fa676cced1c2150c62b891ae994f329ca188ca3047632a2a18c23d047e3442a17c07d00f60cc495c50c980fa01ec8644d37884211fc2364d0f8e020e0a653cca71a1e090469b542d885212ba0a9c517005e08c4161888d21660c141f88153076550ae03e807f216542be2d8837b215d024e06b8092a853135432a54278c86185aa12c9352847254408788f0a84341bc2b4541fa1020d528e0d3a9238150760df8504a74708c48b850e384ba080280ac4dd21c517462e893a29f47034480a44938f6e0ea47d1862709251ede1d487b6a83714742cf4f218c723c82842c5a70b8e4212a0cc5810b5a421689b90850c31505e9ed8cb10c314a2e945924507694e7e19292d99a2a196496c865685fb0bf4250883ca5b34e7c96c5415811a095aa09c32505e90b961728130a82308bc182540f8b62095aa06c5b10a71502e06d81c296232c4432a539188021802374d391006517362e6857b0b5a1ba430b540989be19626f4c19f1bd1501e2149368a35b12fc96b4d1fa35a347aa02ca3305222c2aa01c4e5036d421632a90850cad109625d84249bb316dc2c440ff8b5608c418182ff0c5e03fc6ec85a2a2db0fdca0041ed8d721aec35986d103d93a8607980f70951080e1338202992f178c64b85e69c4313047cf873d22da192a70ec3290cb1386e28180e30a09375e242863c9b97372c0ae81591bad372e6e5815f1d4138467088dae9c2736d4709815b1c41383e707815b1c35384670e815b1c21164e01c82410b26021aa00c27f0bd1337666e81371a954ffe68d813719b14ff6800820ea7f700b408b40ef81de049a9fcc3ef20d14fde0ef855b041d4fd62438154a7e7013c08b53f181ca10529f7c0ab017e1052412c3e51049405613090151f114fb60998da88df71bec33b53eb808607d4512c5b10a6d27ee51288fd036227ea9f4ca111412130450350ad819e42b24f7c9ef137a07f451253e78a2a15f429c427583be09d4106502b81e240ac0984fd580823f529f2c04102394f8e06d81c8a237446c1c1800b00221e429f0c42108d51dfe2dc90990aea0a443bf4fb384e641b47d950bd872642f29efc3e307ae13a29e2c5a927894f7602a805705a54f6e13e8212a7b30a04300440987a210229ebc4810c794f56085843ea7a718b425484ad06e24d4a93dd27b087d4ebe32a84d524730fbc1d948cb8c6211aa226c8cb062a4eba212c42508991b263b287a2844f10b423641d583aa1b241134587a472161a9e8c4d510714f3e02e930101f200ca168c63705a23fea9e6cff5087140a60c9807b01c640a283ec0d120f94f2e8008210a3f30f4c8fc53c981b6142a9e3c3d906be0e029e2c5170b3d4f0e2e3859e8f5b12cc3d653c18e621c229dfc51d111949860a89260a77b0e9c2ce53bba47a02ea9dcc1331a154ede69285491aa14ed615d912ea767171c2ab53b18b5e0a9430c53af85020d429d6c88d04624b32446c5ab1119020e01b80829f1309847c4468982661a22967c4b5259d1ece0d287b2810f0324043414f896a053a9c3c5b1270d22ce25988b2a447015491148d580e623529d5d15301754ea6151829d018547be241863c8dd347bc2e686e90af6421430c5277a4ee1ba29d3c5b30bf14e96027837ca747038c82353a18cae09e451d830301fe05528a3c5d3228d4e7e1a8827323490ca619583290185417e82f8616a73b13047fd5177811a45da9cdc04b2733013c0bb5397815a02bc2f45395825a11b49b1846aa72704b41765391a6221f224e6c07b00f2029c05889cca71f14641bc8536a20f12d4883538d8a7e14e428c837ca71706fc885443d883e10f2883cc6b095a441c0cf80c2a7130f9420953878a3607c429c5385815a452a9c1c17f02f64e06079918aa6ff00cc0a69300a6fb2aec270520996e6413c5be4f3799fe48246614eef94922914775c375148d37b603d807d060937a60d283009bc3182c79b8ded047e3bba305c60b047609046f4460b9bc208f477542ab814e02cc155414f829e182a849c4290c6512ae84984aa9d470304751426d84da09cc2cf4abb81562aea9bdd3270c314d0e99393069e77145c9a14ef19e7637bc1208ef0a68714e49a1937980a214da810c0bd20413a8e05782aa83b700ec751417d8c5e076c0be5115805a44529bbc73d22614dd61ba8b64a6e733a46675371952a07f4638536f824e001c33c536d854a095a674cce926d704cc684536986de0eca4aec95d061224e29b3c27b041d4d9613f85eca6c70fcc1c55361a1ce47c430e4fcb896a10c40a79293096a31ac25483b5029e3f2a0a5c14b09514c1e983861ea6bf299c9aec30914894d6e5b0830917cd4a461b091f29a274a44689535985da03f43195345872a35429a1c5170b46415429c5311857a4c4299fc0bf07154cf622c8632a64f02b405785eca5234a446a05311857e) (ReplayFast.packedGroup 6 0x3681f8db2800f063402a82cb000e19f481e86bb001a0812003c00700123e2a27ec5f520d50b9e0c181851b360b9c6d541d187aa419a093c26901be13f46d783e7024e1c142a0819d8ee63e9a093c05b0d721af43638fcd0252049c16591851b5601ec816819d230e36840618da504e207446d34705a3ee1a868168da089fb037c134854907c21c148d886a1070e36c46d6835907ca011427e47058e061c147e686bf024e0034100529781be3eec0218da1042e40d290ec7270e461a349b752178aba45e41c551a580b60374061519b830a097c33c518386ce460a38ac0d1071a01641e880770e4e19f4204917b0bee36e21d7d085019e069c1af805907a201dc02d90811b4e45ec8cd87150e4e19f40c28187030606046d58db71b3636741d78d7722ff11746da43af80f60f442f785f51b76430c8bf8583075e121c0cd910b10dd466e38093c6a31f47d48cd517b84b2096c12e82611b4a368c9fb8dbaa10b0e34829d1f51b5940e620381e180da466a0efc1df03c20bfa031c1d71b42018c6dec1e303c23a040ef81e9015e036c06f80dd1b4e093c0ef8da5047636d46d98d9f09ce00c41c58dbd0aba14246dc821d146d1a160cb8684a06b42046d3502781a217dc20650258476085c14b4f8985ba36a2798c07520691e46066818707f91d361f4805b01be430c00f8db90b83182420a458585f6369413186c10dde17042c185851b62128c7eb43fd8be6151410d83fd00ea01cc37bcda505f636721fec25d00ae1e443409039039a074c3a682391b4a170417d858305ee4b4a14cc4671b3502de13080d107a601641ca902707fa3e2410d821d193a36a46d18da10e8e40946cf8dab030a0a648bd835900160d7c34180b71b621bbc2728f311b6e160c9a94299a04e0ff47c4821d1b4232746d487471b3e086c6d190251b5606142fa80d104c20a6411c83d300b21c14380874d0cfa3cc403a85830dee36921fec3fd0436087464e8da91b4636843a390251b3e0d0c6d543fda04e09842fa80d107f9409e2a1839507a61b441c2c70107091dce00e80648d9b007c2f885f31b66369c13887728d4315241ad83e1070d07460e8918e82871b343508142a00335bc1c68d889d03115c3194dbd88c2400211fcdbd047e08ec6e04dbd9b7a08f47404ffd920626427d4d31105d53e4e097846a9f033e047c989cb021a27127c9c10902162af27c0c92711da043c48e414b896a052a7bdd19b1cc139ae7bd8e6b078236ca7bdc3c3077a36c26bbc3d309ce0e4c2064d3d803a0e2a690c04f023d10261de84089a3f241c487810f11d5003e8139223001e0e02654c305033a0bfa4efc8fd142a04344ef4be7996a32a410d8ca48d27487468544998022169c7d78cf317ce126411882528933169c31e845d17ce186434988b108aa12642e58d1f1a4246ba481c903252e2792690c17d05e1347e6ea81a50676145c95f4d11a07e0e5a679c0d926152f9e2d380111f5e2f9a673c2191a411c1e38b8706995f33e4632c21919f512666ea80110b4e3ebc31e8455093218645f3c0e5261512662d38faf0c8a0fa4306877709321e541aa8c65092e2f9a632c62f0b320c125f3c63305ee168a3bbcfa910de0d523bacfaf07d2486c9be448d883e3ff424647178e2e06c40d589b28e2f29b40d489bc8e0f244c48481ad11d5009e270802701851a4e31e85cb0b8a11549fe444b9982334c10d8cbe872f347c2258397089634422e4c20f05e113c68f184958a2e3f7a225cd1f043a08646914397843634320c5c5a704da172c30c40118c7a169c00890d6828f2f841848b5a8023004427888a68023384c2d386170b92414c30f942b234a0dcc23980110b8a16cc25f8dd5028e411443781a3090242140c5844b092a192c3d283970eb2307c27581b117b644f46324495986e3094617904f0e621d4c27581b117ce44f495b444b889630dc6128c2f187a413c31c8731175e1d4c40584eb03622f9a225c6350c6e485c5d443978f3e1cc4827843f021a2d5a0c5c97512de25ec4b886350c9644a482741478b4e1914a1585a70c2e172430f8e13092a135c45885170c661eac0be40118b4e187c22591010b4e185c2e28ce5028e0e5c0d2877503160e546b0861f033e33d48428d2d0a8e099c16586cd0d221a4c35f87070512081469e80110b360e1c1ec8d82872f169c30b8ce5028e187c1cb844b2856172470984810f561c5a3bac77519ca051c3bb839519cd1dde67587758b4e187c672814708ba0e5a0c5ce130b4e185c30f8ce5028e0e5c225942b031635943bb90c28317169c30b85c50c3e062c16590851a65062e2d3861f0c2e17146728147072e384c2e49053089650ac8d28d8d1a16060c06783d300b242146998267031633dc0cf848101861eac06b8cb5195e01c4027867d19a61a343ba4777854e120438bccaf00a222c2225cce5028e1c5c22543978eee03747dd804519e60e5c1c883951ef533ce6798f7d071e3e4a679c38d07263e02672c45b0c79051e0a387171afd32be80688b08e2f169c840861e828f169c30f90811c26169c30b85c920a6187c00f91a50b8a37543bb8d791a0a0e6c6b48645019e160c22284f1218e42146bb8d2b07a2339424384b5093233cc458818100a240dc1be8caf06b2056c1d78717028d3396270886f0346067c6af8ce5031633ca863c49727f1)) (q (ReplayFast.packedGroup 6 0x1b4443986a0824f1b4c6cf80631b7609fc6d5818504f2369403a80671b4e003c6dc827d1b46086c02b82591f4e06746d985f70f021b4436786bb0cf2405c1ea82cb053236da031c00f1b72018c2a085450a86368c6d781271b4246d4056806c824f003c6dc80630a8636bc2a28da30a82049c0568dbd041d049e0078db900c615042a18daf0a8a368c036cfbb22f234f2032c2610cf9018e00680631b5e003c7eb4063801e018c05780651b4e01b42d98063001e36e41f38db30be201946d38127025245e46d141278da6367c1f98db707ce36cc272800f024e2ac455394270a0d049e057800f00db3efc03690a480cb018c1f68db100ee1b4c6cf83f31b6e061c1f38db309ca003c6dc85f11f160f3c05785b30502098430e8065102607843314065815e003c1f08db880c7003c6dc801f00b6225403180651b4e086c10e8da31b42010c0eb803306c20db49f5406580c6003c6dc801f00d6037483781291b45018e0078db9003e01ac0328da300c6369c06e906e80c701946d180630da6367c46a8dab030a0d0c81f8db307ae003c6dc85f3050216cc6d9861d102e204c7d14065801e36e400f840d0da6367c0328db7030e06bc6d581d11b4e3e9c2f981270f0107460328db7035e36ac32486d31b3e061c1f1800f1b72007c206805b00d6037483a8da504c63cc435e86c11f161d2c3778db30b8617bc20c84e3098d06be1f1800f1b72007c3698d9f00d61e446d38271234901960078db9003e10343698d9f00d601940518185030236ac6ce86cd0b0901960078db9003e10343698d9f00ca369c7d385f3024e1e0405b8dab1b360ff41ae87731b69049e02b800f1b72007c02d88950da21b3c35d9119040247dc6d881cd1b420da4021803280cb003c6dc801f081a016c03580dd20ea46946d2827104c636ac35e86eb00ca0b2c1358d9a80cb098c35e86eb06320c7413186b90d8e074c3698d9f045616f479881af00c902de3698d9f112a1e0485d8daa814309741e983950a8e409c39387010d7642da003c0070da6367c0c1825d00ae003c6dc85f71f4e0e740e887731b6d001e03b8db100e6367403a8da5014209747d38006801f02dc6dd800f1b5e1e6c00e8fda801f02dc6dd90811b4e45ec81f8db31f161b4c6cf83811b36060c02a83d30d0636d400793ed23ea41046d68da1071a049c33e87012362420c3478da2824f01d44028da5042e368c2ad91bc801f1b4c6cf83811b3640fc6d98f8b2102369c8bd83d30306049c842800e824f42046d3917b0702366c81f8db307a61b4c6cf81831f16002c84281268d070f4c0c1813707261a44005800e816f42046d3917b207e36cc7c586d31b3e0e046cd818300aa0f5c2fa86831b5e02dc6da8137243a35da05bd03f016e36ca348c13707264612341d03f1b660f5c8408da722f63e2c1c08d9b1b52414c6d1868300ea01dc0398da51b623674003c7f90a82001c17d8daa8d070e046cd86831b6e1dcc8354683a07e36cc7c583d70702366c02a90811b4e45ec3698d9f03061a0c3a785f509ca198c8878db10d223ec2887d03f231e36ca829c55d242e32b487643818702003281ac3f104e646921c0d035112a01ac1c08daf1b5241fc0988fdb015e119416d801d0aa90e061c090528e071b4c6cf84e509ce45fc6db438186b60e341e98da90da6367c44a806b0262406c1648dab07021c0c375910ea30b060c093508387a60e3484140b79b5e02dc8c28db8a3630f4c83f91f51fb602b46d6801b071a0d6c10785410705461631d8da8875f1b4c6cf83d307e20fdc6d88db7075e421427290271b710eb605783aca177406c6d450478a2e14f2805c3610f3509ae44a806b0262119c164826b1b6d080e07282029faf36e484080b71b4d3e261f784a30765235613d8f890419225664e80191fb51dce3698065026e367a37bc06b04361bdc6d3474d8ac218ca37bd1a519391afe0c381d080cf0fd40358273234a005c033429384ba03340c181cf04021af435f874b08b636dc1ea829309ca3cc403b8da51b62166c7eb8691890e130a347c5470c7636e2101c273208d049e911838080cb049c00e82031b72019400e80671b4e45ec3698d9f019a0da46d8807706c236b46d98e6b07a2116c6da84e70732101c44a87230cf2060c14c4289a0823682101c12706d20d846d682031b6639ac1cd896c84071dcc093c3f30da6367c9b1845b08ce36d46cd81271b4615942ae8dbb1b72007c2068203051236ca101c3d704051036035825904c21a3a144c0df201640b48524203830601547c584e70be20e7490e840c824f0fcc2338d9b08c24d8c2a081271b660a247c582031b7215642aa8dbb04d223540038d9d05f236aa101c289024e36cc1f986d31b3e01ac00f81290406096412e868fa34a369a101d3630a82119c6cd8183040636ac7c58f3111aa1bda144c1271b66116c1eb8dbb0f3618f2101c2cb0d1e080a094c219043636847df8da6824f1b4c6cf83f308ce366c0c193630a82016c03580df024e36ec3cd874d1b7236ac00f82cb018604a413c86911b4a1afc14441278da6367c6cd8183252e049a835c45b1b693e2e0678f8aa0cf0e3485d503d8c1a10627e6d2f30c653e9e0668f8b9b3e1b4c64e47058aba083a1f0c21d0d4101ae0358c9c875b41fc64e435d87c20f8c6d7845b1b6d08161e8835d0759) (ReplayFast.packedGroup 6 0x2bbc0b6815103fa19148908ae905c6149c57883a90aea3c9a247cab90c1e2b2415c8b1915a60c444e486070c2618f42be8aed03fa18e416982cf062a048c24780bb0b52411c87984f0891f12e40df9049091e4fc428546139572183c564860715e20c444e48b1915a6184c33e853a8c27208c40f863b0c264e7c579467d809e11247f0811c8c2718dc2b8857d0c762bb40fe8613062a45248b986618b5202ea303c5810c0d183e58c8ad302e30bcc15d831f02e10bb617582ed04f64ff2303c5ad0a711816184891c8b8716a482342f985f22c842e145f189aa34fa2e2c77d0e763c822e1c2f915cd103e1bf846c85f311d423d892684ff00ec1bb86fb010901ee2e2827f0ca6170c0bd817f01e601ec0a882f910de17c43228605081e18ca301c30f15fd17162e28e130152170c32983f70c8a1ef4301860f0b56434420a8ff106ad17162e1817b02a205340bf886f0b8a005402e80611a6e0472301c60322a517c632983f70be1171632985c307ee17142f8d0b1114e4d922e2c27f1b1e194c2e1817b02fe053415d807b0b8a18142f886328c0b1e9c88280410c0a181c07345f18ca6170c0bd815110de09fc2e2840f88aa142c20785a922d9172e09b8cb2836b060c0da45c58b8605ec0a8915310dd170e25a84b910dd09fe32981a504fe0fdc861918700f6432c0bd8855096a41122dec3292812451a2c2c55b27b50206040823f1cfe09047444561815a4a0a28fc9df0a3e042c08789428a3f262c0848b748a0f0f6c8c644c782f6011c0bc40f781ee493a247c4cd0a1210ee1f3846e881b08c40a9802524b91026804936505fd0ff6079815487db03cc0c9815487c70c445b043e18982459a1d7c4c1236e123a1d6c4c11c423fe21c2d315105231521c1cbdd07030c245ab437187fe2edc97d436f8afe49da1aeccf919fa085c67d40c78076031c0ad918902890d662338838863b16ac118825485cf100c2fc42e386e20ee214dc5810b4e35f402890d6853336646738d34852f0a5c14c8cf91a3a139468c429998ca086469884e51a590a5e6c68d0b09ca365a149c3251a290a262e3865684d717149df42638b5e0a9430f42598b9642e211dc51f0712159a115c42118dd0806311843a83c300bc00e811683a7042c08689dc83a30744085810d13c5074650c810916f10736984859e835f40046bd417190163ffc94482eb06a205c499e419d8b5e1052094c0e51f81049e2da85730bf102de2d8853c81430534182824702ed01ae2d582310b45019e13f91a680cb03340324063819e4372007c5e30bd60fc42d1400d84860ab2005c4e5098d001e64e80670a82002c00380b71b4d001e006800b00ce15040038daf00c636ec0078db9003e016c03583d3072a17dc094827d01860fc41d78db10e4e0d7c687400b80ce15040038daf00c636ec0078db9003e1b4c6cf805b112a02b406e80df1b4e36cc1e983950142368c005821d1b4236a40218ce303ae0b6417380330e9a460c1ac836f1b5a0e0c6d887010e29002e033800f1b7203746d380df1b66001c6d7839507a615040058d9b0e06049a005c00f1b7203746d380df1b66001c6d7839507a6019c2a0800b024f409c1c287268017019c0318dbb0142368c2b080df1b6603746d380c50a82001c6d7800f1b721b4c6cf84e309ca36dc005825b04be36946d5827510de0b8c849400b83060e541e98059024e1bf433c800b0705049e2fb86cf068a0a6a050c0071b5e003c6dc80df1b660e541e980dd1b4e031405780ad00ce150400f86d31b3e1bdc12e819d0141019e0038daf001e36e400f86d31b3e019c6d18547024e02b405780c501ba037c37b8da71b66028412e83d3072a06763818dcd2235049e0038daf001e36e40338da30a8e018c6dd801f0da6367c02d806b024e04a46d3820304e640d46d980c31b620f4c1ca83f706be36dc1c18fb70f1904a66d1800f1b72007c02d806b02520eb40614129801e36e410d80071b5e151c0318dbb0da6367c13c827f1b4a36ac13186b70f01049e0038daf001e36e40338da30a8e02dc6d385f7001902de0038daf00c636ec0078db9003e1b4c6cf805b00d6080c13990351b66030c6d88f8b07a60e541fb835f1b6e0e0c27287010e4e40e2033c0631b761b4c6cf827d27b646f498491b505ce369400d8da11f7601d40038daf00b2003c6dc80c501ba037c6d38db304b608ec10e83d32549001e0318dbb024e001c8208da100ce368c6de930880cf003c6dc80631b76019c6d3812701be36cc2fb90411b4208743698d9f016e1cac33087811b56001c7d383f504ba409414b8da50472355c1c582f7106102de003800f1b72018c6dd80671b4e049c06f8db30bee3e9c1fa80b70715001e0078db900c636ec0338da7024e037c6d985f71f4e007c02d88950a8215946d1825d0436001c36886d50d761cb410081cd039e36840218033016f0d841b48dad1b620e6c2044007825236940318dbb00ce369c0078db90aca368c10d825d0a82049c06f8db30bee3e9c3698d9f016e0a5c6cd8239033a368414980071b69067602190548253018c6dd80671b4e003c6dc85651b46086c12e8541024e037c6d985f71f4e098c35d86d1204a0a22093c0631b76019c6d383f5001e36e400f86d31b3e016c03580c304b209f413c827f1b4636946d5821b03a6049c2a082010d76))) (q (q (ReplayFast.packedGroup 6 0x20a61e99066904713cc67947d387ca20da3d3c5a727851dce2d7936c87db05941f647218b52435a38ac0d922251c0e19993a08df710a488346f7857e4d6236ac0191f951b3609a936a8c37136c94344f781aa444a0c4c1170236013c45940ef831203ba212c04d0066045c8c5837908490dbe13c859b226506be0d7900107260e3c6b641af835e35a41cc8d78829709ec10940e781ce13dc36689fd02961b5437b414b96ba0dbc5c7861b172a15cc27b8b89080a052c5cb85b90df617e236acb5d06de2e3c30d8b950ae6052c27b8b890daa2e045b58afb06ea12fc82786978caa1cd42d9866705cd186e5ae80e7169a27f427b86cd02962e242d7921b16d643cc5c08b7706ea413c39887530d2e4bea1b7c0e713fa13dc3668b8910c6219c30d8b950b5e486c5b5836f21e62e045cb8b7709822bec5ae461b81ce27f427b86cd0c361bde5bb86e38b6243ca30dc4f71712186c5b5840302962d7437b83750daa2e0457d904f097e1cd432a8667274d1b56073932913f9186e07389fd172e1b545bb8b5d0e062e0425a815127a6239421484bf0dc64afc30d470389ee2e242608afb16d51b5627b8b8924622e5c3818715029613dc5c480e7169a1b54274470381ce27f427b8b89097e130469c8b808dab1b543ab46fb89ee2e240738b4d0f061d642778697836225121b8c4b527750c7e2d790f281cf039c0a5c7d316b9039e37d89e1063e2e5427b8b8916d6100c3b9837101ce19540a585b317020b9c3bd877d0e621c2c5ae8697209e21541cf469786e60dd434b40e786e22dac3b984f717120c7c5ca84030df627844318867097e135426e84e917021d5c33382e70c0216cc1408657065206ec528828b1586023427b8b8916d62d742088afb01ce2ddc8fa92f086e32e5c1b884bf0dc618d431b8829171d0dc65cb8b6b09ee2e2418f8b950806052c5c084c116ba104457d8f9109022dda0a5cb6b0ee613dc5c4831f172a100c37d89e1107210a40a783a724ca052c96b847116ba2ddc098837505e61d6c1b88721034e1e0c38146fb8df62e5c27b8b89063e2e5443188670d9a0c9469f8657281212fc26e85b327520d540d384eb0eae199c5b5877305cd1bee18f8b950f4e13dc5c4877310462d743aa84050e161bea42ac37f25ae2dda414c6c116751e9e27b8b89063e2e5441187a70ead1dce18f8772904713dc5c4894503560c7c5ca923109dd207e2c0880a902f083c8dd851b0a711a5e9788b768c3718dc59d431f89ee1b342d78b5d0d2e2ddc8798b5d09ee2e2434b8b7716d60ffc36692c317021f4c18f913d0c364ec413183eb0f29186e5ae87d309ee2e2434b8b7716d61b349618b8107fe0c7c89e84210b5e186c7e2848109ea11aa30dc57116ba1f4c27b8b890d2e2ddc5b586cd227a069c97d87550e160ffc15285af2586186c43180ad015602bc071911701b648dc1d2431f89ee2e2418a831f064a2cec5cb8637102713043cc469789ee1b345c487d3128a160413183f910261d4c3aa87310d2e205c4f081ab021604fa40bc4f70d9a16bc90d8b81209e0dd45b5481389ee1b342d78b8909de13a40d381ab227a278490d8b8109820c945cb47d389ee2e2423d89448f2316e411f47778fa6480c906827d19c51dd6772863b1db11b8e4a288130dc613dc5c48b970eea1e442d782a52762098c2d983f90eee192c43a87a516ee1d6423b84e88f2313dc366477595be1b8c2d784f717122d340d88b97238611cc2408b770f221d543a886971f3e04fc325810b0b6627843ba9136902716043714805894211b2371cb9509ee2e245cb86e3171e48cc2dc87a30f4f199c528925516b91e460d8847709d51b8e2be8ce50a2a15f4901856704fa1bf20f3c20b03cd13de5ae84f70dc62cec4fe82f323b11bbe79b908106ad1b8e37186cf172a47bc2678b970c6e1bbc2dc857d171d1bbe37184bf0d9e2e543c886ef08351e4636787738e2a2e5227bc6e3099e1e445c786e30ee613dc3a747738ee612e43d347918ee612e43c883f90f4f120c28547918d9e2e5437184bf172e18d42dc909514a11dce25c9169037e271a3a5c19b0601199625c86648dfb0fdc2f446e389061b8a37dc5b30b722e3c1d1837f0fa51b8e4a286e30d9e1d2c5a6878113c21dcc37e84b716ee046c08587a70df615f473b46fd8e962d343c089e1128a386c37e8b770236042c3c887a788f22d723c8d07f199d1bf63a58b4d1ffe1bf48d44781897250723b9c5710c791d3e2be863c8e970cf44fe8adf0e5716c48a946d58cce1b5430047158dee2d72381d3d906ad1bf6210868e8df72e5c5ca8b8f0bc616e473c46e389061b8a37bc57914a11bbe2008b6a8dc7196443388630dc6386c28285031fa61bae1f580668dc712e44f0830d0d962d3236ac29114a11b3e2c091ee8d9b2b0c18980bb13c11b062be880a8023004482f46bd87d640f20f6c217039e0904064803903d91ade28785bb0a991a8626b814a8d23168c2ce82790bd508fe8dc85f88103020411f8dbe8d1f4284282468381c20722309c46d01e24b92171c2e3145d183e109827b05fd13c62ba8f48891f0c9491d42e39572183c56481030622272417186070c26123c578863d0dc61b9c2b8857d0e621d945768f4915de16a4322915321e612d45758ae715d20be47f942e395ca2b24316862f0a2a145c7f793cb15da) (ReplayFast.packedGroup 6 0x4d146aa500181b23f3a4e7c9cf20020c4c4f149b3862226ca812c1bf0175408e7fc8a449f9b14b47e64fd7a37a3f5a80bc03310c220c22eac42d27290cde19b85d50cad400618789ce9ffb0aec7cb4ff9861e28ba29dd18b23c614ea15bc2b714a53fc605e80ab055d3f5e7eb820e9fdf294c7f4c31113813f9e056905c9fcb069427041cda37a0732536ca6d061229327ebc26f04a106b64fd81a9035a26627e6c4410c653f2e18889be9f8f3f3c1294fc599ce47b27e0c0bf1576417a6d2c5ad1b493ea63178fa89f6f41048fa853e9f5305f429c4fa78a322c627d1c4e1208a0fa430b46a194de0c24527409580320252197c4290d410cb6196832f01853e2e52a830914e93d5e15d82ea8ac718b42b184709e93190c30c4f318c5a11942b5474b8e960bc2793c3f71b713b5e67386329b7b2e6c1848b2e941b10ac6de48e7941a0c44073468f880630622edc30f165d12de21084b70bb511fe23f88e68bb7473c23f868e8bb317642ed80c29d4326d41888a449d2743b42aa4e89861e2bb2742c4d50cb139fe2408ffe9cef27a41888b2e9c53325c32b4e218c86095a0c4cea10311070605780bf038138760a48da89be713740614df19be60efc1de8df09be73d5c1e18df299bb33747694e1b84a20954709c0d7056537963f392809bbb0c3c57845bda02a16f24e4c9c906220c4c55c49c993aa0c3c4e4483d89420554161883c812f035c04b4cf3817620ea00ac01519e535de00a8d768dd300543744dcf802a3f32561c0151585373600a939e8dd700543754dbf802a4b62212c015084903de00a80f69b7b00549514dbb802a3f9a12cc01504b116f600a85bc80cf00540334db9802a4702430c01510c1009e00a80269b6f00549054db5802a38722e6c0150b9936ce00a94188ba300542e8485b802a216a6d4c01527510ca600a83289b4f00548144d9b802a451a6bac01526fd1bee00a86fa99d300548624ce7802a4c42659c0151fc9229600a92f2912f0054980484f802a41d2423c0151bc91eae00a87aa9067005486140c3802a030a019c0150065109e00a84268153171c11880a890071dac3b040a9815219523f3c10f021624e2312c015099e120c31247c382a24b8a3ded07b15011e9e126888c8dfb1bf44f8831116811bf6184830d13a916465ad831114150cae26a84290cb20cac8f48655096a053c9e886450262164493284708153435405487a68d0b03ec80d462599663f4a2b7c231259a01aa292d261259d0fee2948632869b18cc126c0150a49080e258850481730ccc2ef86568153148c91c4061a3c20b9a02fc015106641cc1178ce680bb0d34342405b802a16ac64c823100d616843178ca9040500f60709064804703948374015807a005440140218e661e8200ac7c30f7a120c31291d9007a005442780211aea04748f78d9b00c201749008023017202a402f805b112e211c452810d1fda15bc6d486fd21a20d2412680fe80b7016c3de91d90a821f9a02dc7c3002a213c0108d75023a1ef4241805d00b6369c90a83fb19d11f9e01e884f05e6483a011c7bd002a008c0fa872b0fcd196e8e3925286ef0d6c1bb424d909e02e405484b92716196c12686448fcf1f9c4234db190420b9c25f93509b5f33fc6ac84e51aa936b60fe85752635093612682ae9b5716ac2cf4da980be016c6d48cbf042e33026d4c05b1979196e42780a9002a4e2c32d80949b4f017c90a8e3e9b4b12f43224cd999b6085c66c4da386ba337409b93ff042e336a657ccaf1a152f9e349815f17cd368624383b28a0314041a34d9f8892478a6cec5b50bf1366e26786249afb19ac1664675837619d24e7c9cf06222b126bbc32525fa4e7a2c7c62f0c6215ac2c794328baf175c5884d57a82e07f46994d3989e23f742fd44538976114a69bc2111a63146c0eb853886730ce4a0445bd8b7a0ca432b4d2186620a220acc15902ba056c70f4159800e05646ee4d1d84ae20ea687c0db06ad33f65f2830916bd31966329082982301c403b8dce893f127c1f7936896572cac1438c108dd320c43744cf38c66339e218842f0065339682d80c1082d2b7e28b8adf0d2132ce32c85050dd6140a406c80d1a4214f2100c7310401327e03583f111192c8630a831d0b86035c88949d7911a2c84035494593ae0c244a24c998462423a2aecb1f193101b690b855d006201b4056820e993b20a4632d11121f52c6658c8fc6976f015402b8e84972f10a4235490183a22404087894689fb0f5c27e4b959c52001a5c7c51d1d012e261568f3c97030be45824b7787b241dc9e34b6b84624f12327c6350982193a2fecb7716d617f45b94b779272250423a893c96d711ec23b8b5496bb0d8416a838a969b100c3004a5187d61062065c0cb14a12cee2878f2096430fc41d94a1b826e32da481c9031ffa286c0848b7a96334d8c9004adf8bb64432569cfb126d211b2561c0b32622408c7d44a51877e2942473c42111cd29461e8879294331cc47f949f3835624da4f0c2db08d9277e0868e5a938f2fd42dd8bf6928b0c444f948d59c9e3b5c0998e9284cf099c1328efe914f26744b481ad120122562e3942885ab137416a48738612039a433c40508023142431d2fd1fd11bae07186ea8d6f18d435b4855819e35da41bc3d720f91b5601686d487b30f6464f4205877a081235ec0e50d79)) (q (ReplayFast.packedGroup 6 0x96430b43af883e0eba92ec4bf08dd3916148828715892e560038b9504823912927c8eb0622241a85ac45921690afe15f9392a4871044736523b88f2217a911c2bb246e488a291c523163148de15d8331225d484690880e680cf45242d183f100cd48d6117931ea41b02f405f85ec90d30cc44344f27829a0c12348c6910b3929468938a5094770c949588a3b1a7e3c9c32b5063a0c635d28bbcd8502620b0c1804687a0b21a1c0bc515d9ede152478e5063846a216a70ec6f520c5270e2d993be8f134834188878924191eb62438fb08d7f12cc3d645d5805e1752290c5a91385079e29081e6819f033c35f4cb38ba632ca56fc0bb139d06b619e81ac80bb09c402e49c381822b7a063c181018d0626259818922b9044e08982f081ff03fc32c424d8622270a03cc5ab0c2a0c748bb8079011e38746748c9f0c5e09340a6914e9c3b08c42b78303275a0fc470e523186ea49ca917c5b923bd09ee109827b06a148ae333922a9c37386c7eb511ba236142a915d1df104e16cc9de52238662195c93c8e2889ab135493351878382461a910c42106f24e5490ec37b06f23f12406cfdf1019079e15e81e6840f081c00742eba65e0baa6dfc3271b7d48662d4921aa42f16a48a9521587d64022904cb7316ce2d641ba92088b1b0ea40a0858ca41f0c444f5520d957e0c4c4ed520b81ba095a900c311136d47de18889bc85130c9414451e588024c5c5ac4d0f9a1e41fa4eed1e513b9417682e928e91db47dc188830f11d947de48e831311dd479618983111581317e61b840118bd386e8de82071c35478620487ab0c3947768de9320a3b748ac1a482fea363195c32c84550e990ba617491b105e1471ea1585dc97cf40045f351c185e2117432c4d2b8202066c23545df9a5635922eec5df0bba030a8ddccb106a919763a9877b1b6112ae2d784aa820b041432e51b98752200e8f2880309e146de2d482110fb634c23cbc0e50825018603087969c1f47842ff4dcb9b96383c0034fc98e6a0ea47e445a18b3e168429183b2a36310b4231901b0cb103de01980f701e211aa4b6c97f12d9389e5ca8e268d230fdc348519b9b0a23040d083009ed7340409b8ce09ecb0bfc654833a9dbf1fe4845859c99bb397474c81331dbd172e2e58d1b04823372675cceb19a53d8e9318f6b1eca0e4c7b14f6b871e0e647b54c7d832e4f8a63dcc7d243231ea78cc5450a863c628c8d19b23223d8c1cd8f6aa3373dbc8cd8f72a34f37ec7b983c31ed1449e05680af0bd540a6820902898fb31fc8938c7ca34b12a4257864324d64a541da519b871a3da28c8c39507223d928c7c5dd24d91e4631a8790a31b3d1c79582171df546262028bb8a30f13342844417a5b6105a8c2ce951ea60b2c7875183a6c60e2c6efcddf08d5459e1c4858ea19f459c69745058a16141407290cf07d210520cfc19f08dd45fe2458d86a2f71aa41325179a03611ba829cfd307d6414a5f3cbe708953dee740856a941b07f447e47c98f9228340194e6b8ff247c42ab487b90f6333272fce6b1ef6397a8b9ccbd042e32fa8b6d01b08e110ee7e1843b0829377e05f901e9b8b37141ff8405151d371655584011515172e6e285cb1bbd33ae9dc8cea92e716b428d853c92db25e44b6840312e534ae67582cb1a6525fe695899d080225fa3edc2750b0a4f123ebc7db0fad34ae1ff8405130934a6695838f1a5136066c08d2b0a8634d28b3cd2d073234a28adc5a70c2e4e242ce400f801e167a8a4c59f0b4201fc12648119a5e204468d4d818a8a36028a3c5330c2122fe45f8d2c838702b405e81c2a28b0f9c20b51179a5a34a41c68d2a8fb71f6c88b511b87d2141287cc0e521f140a68148d5aa23316dc11f5117a442310a1e6c2730bcd05860b083cca21b100488651119fa248ba887c4050356042c826c4ef209a04fa3ebc7d7188117162e282e6a21b0dd408583a5278210fa684cd0b246a3422883c7751dc144169e887f910853f164308fc48f5b108c3d683630959437625a815127a506ce20182e70f2e208430093df04c2061c0d950d780fa01e412a50d58a1e16ec79050cba7a2499442144ab89561eaca0a80c2a18b16dc8ef47ad88464a4c3d650c3861a49a285ec1a913fd18161858604a17716c490d50b98612294a841c309210542de83f803f00d23dfa850c01b1fb542568ed9060a11f0c344d7508583fa2d2a841c30d11dd41f62028af8a0f72fa41d48bf0920324040e8898e9be710146ce4de589be37ca513c7e71bca27524ffc9ff0362289a83bc2d523213e9e28a8fa680bf477402f400b87aa002a837c0cf20dd09960678264a0eb12d48ad46d5805e1b52608c0731821111e0b9844702350bf617d82fc83db09740f644fd84c213f2381c0bd0e051dde2be8776902f09bc40b40a185860282066c0cd2335018e0c380628017061c005506f87a642f2132c1872805075613281d4a0d74bf49e74f3b8b523cea42dd2fd10b54046186901113b9110e319836708864e92226c5b70ef61e7c22685fa945b28b4982458da5661632833cd85060504561388114905b20b43195065862226e282ec31124e9414e86d91451fa5411e921831124e141161f585e8935b41144d6830f135d41161888313145540f6017842b25c940e60dc8355034a06842374fc79f8e094281ac0bb139120f60cf883ca053) (ReplayFast.packedGroup 6 0x26e64dc8a490212243a453c9ff114d2d561368fc6944f0c94152826327620fac674936501b232622b0d12720fd06560ca85090ac225ba0cac509032a47ba2b0ca050a0612e48e185091ffe07042b0863d0afa17aa502c5030a1218f40ca84b90cb21904821834b0c8628140d786fc940b18f43208dd109ee14cc68e496f88d211bc216909a8fcf25bc4ea87e716a925be5138a05021225ba0cac79b0c8200bc215846b032a43bc0984b9592aa253c201895896bf1f5c3254b219696250c0d88b8695072e547134a0f80364fea4dacd0b1a0a0e5468347b3917e34ba03dc7b300f525e601591670f91235625c81bf20920bec0bd48a989724e0a33acce902a219d2101c4830405111e2238978912f0094590444796be111c0b888d4888f30fc2238311141e26d48794447975a0ae444b8c43187e30d44548c23021a0c245f286411a0630ec54181fd088e0c540a58cfd1c6a12fc260811b11ca30b2223c35106a632c471a844702361914330d1690cc133f631b82cf213a3fea61fd1d9115322a41798cfc95e311dc7fa48a9915230ec5d6897925ce2bc42d88b5f1a4e30fc2878311141e337490d8c23185a107c32f872b0e5e4d3c61a4d27862200945074cdd8842120497892ad06f2460c30948a996be145445492931bb922a65af88a90b623772454c57d0a2a41c43bb805106c218f44548a0988ae373a44bcb5f112e0c245f28a090c7a3774632c2931a7e16c41e68a0b88b61dda1e6c3250b9216c432b8d3f13f60f34056827906aa094c80c84f494130c245f283250cae0a4c2be830f15e216c42e489fb079a09e4188835504a6406450749fb8b9238a24dac6e30cc1225e44b88d586122f9244bc2f31aed209625c86248e2f0bcc6df45c9804a03fa1dcc5b101750ece7d7937c80ff01fc2d685c9248a1c5c1dc83b3015e02fc12c474d83e607c401947178e2e127489041138c5e044a38bc5ad0e9a14e438b874d8b5a4914316851726a6469238bc5ad248a238c02888968b9316b42e483e50e4241a428b92cb227d1726935882525bd0dde6b28d430436349a12ec0d51f9d00462d68581002107fe13e93fd0e9a156c16c858e83f7097410b81fe83f314ac3194105820a07e47aa813900d2393a0fcc069020a47d47a7907f01be3d4c01f904101ba3bc40d38def11aa117c64e8f50820b410408281f90ae247d485241f9820a150401f81f90c763a5c034907f1c16037417081fb06ee04e47658df903da3bd21bbc0071c8e07b471541fb9e3604e471b41f9820a150401f81a71bf63bdc8408f41048207b478e81fb03f23dbc034845f19b907ee7bb8f3f026e0b8474c41f9807e37ec81f91f51ee631947b441ed839e07b410b90e2820b07e48fa903f0c760414840904120fe02bc7ed801d071646440d3803f00d20d541bb41f9a0fe04140fc80af03f63ffc2e446f982fe05ec07993e48b93037c8fa8f63208200fc03480dd06ef3dfc3218257164907ee69e8fda83f3041401f81a703f23ef484641f9834e382c0d6cd8502ed04160d68483035a00fc0d3903f23ea142c28484b11d2e01a483f8fdb1c1602bc00e819b08ce0b841d98dc91ec626d45058a03020a397a0d6c1ad034e507a0d6c2f5035a01043ce8fd5022e02b401680f50b9106b64fd82f5035a1c5c01f8e0b05c240fc8fa81051cb6396472b84e707322822082c1391bf23c6c02b81fb03f200dc0af807102723dc47b383c303b619c433680631eea119c37c8f671ec63db41bb835b020927ee17a81ad0e2e00fc0d3863b207e47d403489fb1cba37ec7b991a719ba01c409282e10cda3c7402b81fb00c611747bc49fb8aea27fc8b28fbf268d06b64fd81ad0356301a815d07f1fb602ac00c8130941349e45044e97a0fe3f6c03480ab003204c4705ce0b026604dc72d4e0b9c1604e474b4f3f9eee04e409b8d651cba40ac74c49ff93fe06ac85e8c089d9718ec83f8f3f01b604e476552938afa5032947cd5319df35642458ceea45711842aa514ba3e2439c30b506d8c7611ba7b5d14f0c5e01aa768c71f24553b3e2bc9390840713241014207a37a081c0e64e178236385a747cfdf23153a2e7678e8b12413a360cb81990cb1335e8e69127229617aa50dc0bd20d91b369b98a1b0d9a04e466b4a1b943632ea745c291050e24c26e9cdd305220a2c56b4dd396160a1c5fc4dc19ba63a347478dc1013a3a2a6e9c1371ba53b3e145828712d13b367b58d629ba73b446e98ecd013a3b3a836c0ab0565368e6d188109abf03048364a0d872a357a478ca0d11e133866b18cc5026a3382944c0e10565482e01f920b20fd4a1e83f80df2791433605690cc9eff00fc7bf907ea50724141858908a503052c9ed8656a4f306ac0d48bdea0fb41f41ff8401163941f683e8afea4ef0fac2f552759202240c2dc851e8c47188c9e6527392322414146890883cf08bc0f34dcba6ce4c2432b4ced9b96014c1c78cec958746f49b382fe93e715cc2dc830d00c20c444f942bf825a0afc561820ea4e316c428d81f10a7911460f084509fef13047fb8ff29feb3fd48af524b8bf6492c986526d897e106a7facff51fe511062948440a4d315cc91752638a2e003a7e6cce71f994986260912b89d244ac919467f8b7219fa76bc1d703991bde01681cd0ded1ba629b853900a21ba2220c37b08820de476b42598b4e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1abc0028265010a000401c80631dd234947df8f0105060222002c0371c6a102c76280050156055c0ad80ec8083037c78783c300823c2201bc0df1e1e0114789840b1d8a13941ea800b018a00dc0af80871e12010493e80848083001406f8f0f015e0efc8348f0c800b121c331800500b2055c69280db00823b1202cc55501be3c3c0228f1307aa001405584e5030e0164783807b1d06130c3a4868d0d1238d40348d24810f0f0c93e81da80b3011478980df1e1e0e746f1805904ca0d0c1eb4059808a3c4c0c380df1e1e139403883d50016031435486b103961cb4262878d080e191c32485ef077e3c5c9cb8f0d0b36099c114867900b23c2a03dc0fb05c901060af8e3500823f62022cd2500f60da4784800b01be3c3c06280dd01a6036c0228f011bc63b1478580710786116c2338f111d06139c02a81831a3a13f471a8f170082021c33886730d1a1c4435780ef08fa06d4756843302ae3f8a043c0df1e1e076c87d815702b608e411e8ead05fa3bfa03dcd2501b63b140228f0b08b6119c78881371d0501161b48f0901a601ec6f140059a4a031c78880870016037c78780c50156034c06d8de31d8a139c0228f09078600140ab815f02b638d475684ff07fa3c3424383d11c3a0eaa002c0d31bc6037c78780451e120f0c0028f0b018e3c4406d8ec509ce021c00580c503b619cc33b86af0e5a101c05190ad026e119c7414045800a3c2c06e8f01010e002c06f8f0f015e0d849b1922b08c23c5487b85f70c3a111a002c0d31bc601c406d8ec501ba3c040638f11010e037c78780c5014e03347848045000a0efc7868363093e4c649fc8f89090e3ab40ad8181014a0514074834c814b0f4c02c84e70d4a1a8c34f872d014a1aa442a8285036d001606f8f0f07a6036c76280c71e22021c005906f0e4e1c9438087130cde00140698de301b63b140928e35018a02ac042826102ae056c24380ed87fa3ab2066c0db1d8a034c6f180df1e1e0f0c83787270e0247e2063c08704b63c2c1ce8de31a4a0da4784807b81be3c3c1e180dd1e02002c03d8f17106e1c943378c3e80f7016406f8f0f07a60f0c0638f070016031403d886f09c60d7c20340c781b63b1406e8f0100e203343368c3e80f7037c78783c306b60f4c02c800b090e01ec75684a316ee3c3203dc03b01be3c3c1e180db1d8a0374780800b018a056c3c780c704fe097c07480ed08663c1c71a807b008204621b4d1f51a490d7e39387011051098606280ab024a02141ec8c3a84b7116c043c0df1e1e3c4c04384e50aa9076622b8e92819f2e3c3fc40879e260764785839d1bc61554130807100b2037c78783d5001603140578187010e033c031867b0e461b1c2038d25077e0f0c06e8f0d1e123c042fb83b51e29021e13080df1e1e0f5469280dd1e02097c12d8f071dfe0da439287130cde021c786835f077e141c61a408781be3c3c06280ad0b36157c0438ee9226608e417d83bd0111157e1e186ff06c63c221b4c00b01be3c3c0628407077e0da478642619e2e0f5c038805901be3c3c00582610bea033c2aa4369851e1bfa0eccf130dea076478683691a4a0374780826104b63c5c37f8efe877b056c75641d981be3c3c1ea83bd0e4a1c4c33781d907af3c0406e8d2483b3037c787825f04c2096c7838f171dfe0e746f183bf010e3ba40ec855f1e12014469280db07ae30b4762455f8756122c61a43d7815e029c1b080330716157c7ef43bd8016037c78780c5080e0efc1de8de31e12035c780826107ad1bd611486639bc60e760698d248453037c7878f1307aa002c0628071073a3a0c02a818f04510e761ce85559d8a102e06d8d2487af409c78b900b1e290e76789818700e2037c78783d5001603141ce82298cf249443918487080e0efc114439d834e002c06f88a108be1422005c0df1e1e02bc0058f1107320e4c1ce8d251e123c2c78a80dd01a6036c1b0900b1e02378c7628f170bea139c13083d71e261bd40c385550816119402a8e8287af037c787800b1e22349406e8f0107263c2c1ce8f1507323c248058f1704c20f5c06d8ec509ce034c6f180710bea031405584671d06015409b81830cc6347485183bf187738d427f8f0c8deb037c787800b1e220e647848d25008a0e4c78583611a09002e06f8f0f015e310c0058f150736349478480dd01a6036c1b0845b1e02378c762838b08be115c78985f709ca061c74180550816097c130825b1e0e3c5c77f82f721ed102e06f8f0f07aa01c4062866324a20efc24382299f623c32005cc4301be3c3c057840b20161564784845f08b634943fc8e831e26037406980db1e1a37c411480551e02378c7628c3f0cda1bd40e58063040a002c12d85830c8e402477f440b98863c5c67e8f1308163c2422f8e8300aa063c61d8d249a3b057c80986889a0b029c4524c3b81be3c3c1eb80c501ba034c06d8f011bc63b141308071206230ea205ccfd1e26037c78783d7018a349406e80d301b63c046f18ec50bea0f0c61f84e5081533f622d8c4381be3c3c6928f0b071a47d478443b586c61bfc1da8eff0b0614cc8be8ee89877011461f83bf1e1a0d8c61d837d089238d261fc08720823ba261dc0830a663ba206fc0df1a4913fe0ab815b1d5a03cc27f4c3585f63ab2616c1251c69308e698934c97cb4ccc9384bad811e095a4ffd19b08e1) (ReplayFast.packedGroup 6 0xea45be90bb237d033e25b851715b629345ac8ac103162e2c14580cf170e12dc10a85a91162170c76f811905e618ec59b87db23ea07f46918d2f082e22fa08cc4b7042a22c42d4818b019e04643ed81cd040e0af48f4832705d5046600084b7042a16a406785c31dbe062c5c3885d03fa2cdc8fa8d1302324b6c13687170bd508560c580cf170e12dc80785a91cd63b5c10a84171f7e131c00081fd166e451c40544c7842a3efc0c58417019e12dc8078e6b0b522e1c1798b3703fa13142999116842b2b040c58b8b0516033c5c3821505e62cdc82081fd1a450856560818b17160a2c8208d408317160456d84b71162145c0c580cf1016085459b8b590b4e2e1c52681fd0989033e0678ada847716a428e857d06be08ec6db40cf896e340c179857d0b5222c479d863d0eee05f406744c58aee130e7db8d32896f02ec4ee44a38b662daa21ed0f301d9087e2788b8681732d248618adb16ce02e493392e3246e0cc43e192e10cae12fc0a080e716fa089421e40b995b629342f78b37286218043be86c30e7611f45c3821f09e207a4073831d0c2a02e4709447d85ea340a230d21b0a4a054483a8595060510f62d9849282a7054c44b442396562ad2205c28b051a29d2203cceb05be35921fece8b24e50f8e6af8a1b01ca416c42792c687b3395431d8e6c87af420468743d39a8218ec6a643d1821a196c42f427b83fa0004658827a8797448c2fd43c3a39612c431243bfa12a274a1dec5dd0f4d0c4e187816084430c440b041f7861224220c1c9a90b6a26920b0c1610626251a0b0c16127ae07dc0b085ef1276060c4a191ef120e25042ba8403127a24ec07e893908220dd47be8f2b2666372a0c1c161127603f42eb80e7030624dc8f79083077a4ca498741f781fa058431e893b03ee088428a85d70ad6039c93293d7030624dc24183bd927224f407e8941268224fc9e89082844307dc0b08943077e03f431e8181a4ce0cc415d845d05e1058607e893b0afa241c4a183bd0cb2195c25f85b3030207dc0fe89350576061c43482f10a1a145c754863b0346119c07c884302c205520c0c0fd0afa0ef432b85b31a2a24e420089070ae217bc0c083cd123a0a2c11085fe830324e44838571126e0a440c082218efa1b0c11043bd9286241c07e8325066224d417a82e9a50206720c3d2bf06620aec17440fd81fa061c4a040fd81fa12042108313128e252449d840312721d3c4a186350cfe12fc26092d708d624fc3fc8359031103f607e81870bf9065e332878107f249b207ec93b0626251c49c84011292061c4a083bd128603f4895819711d90ef61de893b0626251c49c84010afa061c208893d06ea20d20c3c3bd0786061c4a143c392760c4c4a389390802252431a80fd0f2219fc30288ed062a12fc49b904921f234ea1dec313128e24e42bc890686270ef42d686cf0b020c4c4588517053644fc859823120a90efe49a81fd120d0ef62c093d6862724f40738941062624e449d93410b5a160449f921b11de0c344768937054a05c49d8930701be4c9a189c93d01ce250449d8313127e4d0449c43138b021ee46d985cd0b5a486c477811b210624dc40f890725020c4c1548fb70c3e344474286eb17cd0c4e2e98d9b09b636d20cbc4bf0982239449f418188020604300416186620aec07387c3060224fc0a087b7127503f62b984010c6a48bc33f87910ef61de43c184bf0e361cc43b58f9f0eb216c40cb893702c2454449f91d909060bcc3c084b7127a0dd407e843c832f065c18b80e71ffa24d20b0c5b11282130449f90bb10ea23bc49e85fd02c105767ee84f081fb1b3c480893b23de15c42be87e706ea10048ec815d099e3f4c86d80fd1409057628f893b120224fc477890324ea18d40ae841b0626039c25f891d0a2e327c002806a81fb0ed480d80fd005e1e6c23443b588de232c2ac8c388763108c1b2415d8b76143c1d4883f18ce0ec43b8815d07950ec61d4843d073b466441f43698c66339c9e5435fa6f214e21a6c21919490cb615d874a86530f8c5084323a01e415446d42fd86460d52172c32d25710abe95786c90d6d0a162ec93be85070ffc8c4427f804a039a139c10b02122cca133c17b098e00de06c803684c300fc37c425b9aca28346b0423d967a07f45294229864a17220b0c37507fe058497d41538a2e01ac0f881f302a60ec401941cb845a0c8418141b7861a278a0dac04701e605ac08b419d83fa00020cbc315062e4ed449a41838306061e2be91ee830724e448387b9128217f458885cd0b66251c202925526721e0a0c0c291120d057e746868320764592051d2db01450016a03800482b72f5c5e885b517a905160478252824b37147ca4119a76e3572076cb7317e603a60b891e7160a16c45de8a9501d24dc46388c1f0aee2f9410880ed01df410490540ed988e307c699858118e610442008d2c81d3479c58285b101bf41c49f3877701a7014485340cd832e502a063c4b5228103162da82911a71029e53e847714f10296146828b1485028e157832921bd02267958f990a923e12043cf2d0a8e3e1a042c0ad04e6508203dd0a90821016693f8154808b0fdc3299364808313ec9854037833a40ca005c4871f4900167d884688003349483f8663008a3c4c2058ec501be3c3c27283d5001603140388041080e1c9439187290cde)) (q (ReplayFast.packedGroup 6 0x34fc99484bf151e2bec5514419888e106448c8a9b14a6043411d8aab08ea206455a8ff5154642e45398fef0376118447284d319d1106620c8ab504762aac54d847514a624640868ff51546489c7f7441994a620641848a73061e28f419282930fbe50246d44153a856054a20bc58518450fb62b98df2873b11ec96a404181c6010219fc51525250cbe23d923085df15d42e242eb81c610ea172c47b221d0b4623c910c84d70b648ee423b856e120c7ff891914ca3fbc16481bf097208ec9c58179007e361424186cc8477085454d8103097206fc241850b04061e041f48aa3097e191410fc41f0242099c23c81412579085625c847f197247ba0ebc5150b624e1c1af8db70f920aec4bc41738afa4292090d35f02e2408c9ae8a6702420c54750880702e62a1432b8d152812075c65983cc82e729dc48580a7948a3a8439590bb0dc6009453e8a7b14f2029c3de84c1021a1232090c90b024229140b882148243291411d8a7d1d4229640b982e50cb22a14090826b14f1048611d8a7d148a296415c8ea109761204210846b024636141688121043d0b960b98ea105ca29e425d84810842113c828846a85cb05cc5228a59047629f4750830914ce0c94542826b857a239453d4173948a08ec0b9826b0612299c1928ea1148a201c7f284b5061e19d4517426b94b208ec53e8a451d42134c26e8a7b150a4e743cf8731269e29e425d92ed21e614bc9eb4173897e296411d8a7d148a05cc239848114f20b941358d1509a62a1453d8ffb22524d3a172c23b14fa2914750832f09be29ec54282bda51a4d3a135c23b14fa29141848a6704d6201c15e8dbb0b7a069c542863722c50af64038a7d148a04341848a6704d6030c2238419148a3a84403830f145e36a41aa81cb14ee05441f684031cb109ae5228ea1100e02b405580af1b723fe211fd08125ea41fa0b9c23b1d4205cc8fa806920fe041422980db014e3b720b9c23f04763a847668ce102e618f4322826b0a5e4bb2135c0a71ac508fe11d8a451d42118c2338613255a29e405389de84773a8425c91d909064d7453387810cca06fc17984cd216e242c11d8ecd22a63614133423b9d42201c4128a8523b24d7453382f314b218dc241866507f212e43c084c9099a06fc8f785710d0e454c8548267088e08fc17d8791223216cc53f8a810a3a2b4c2d2421f898229ea10ac30914cd075e2be81d70a2a503481141d783ae16b405441d794b2085454281e9088e087c28a857d100e16cc2db85691502075c11d421f948a15f431b93d70c7a242c53c8473021a494c36b86dd1f3e1cdc325843f1fe64a7425f837314f6107483890730b62272210ac57d0a2a18fc31e8b110bc2338c2b5845b282619620e9d3431e91062e0c5844717422ebc2ed8311159227a401290bb0e562eac5d2882b174d062e36785ad0b02176c184831115922e6c4f490f301be033a09ec1bf0972412424185048233090c30c92150c3d033e9d8826307d6434c3ca8a27227902e628787f0810b0d2c0a58cfb1a5e04e409b8cbf20b2336a035c06b1716021406780b90b02098a05cd03f16b2033c042806b1716293405c8b870aee16bc40f85811aae2cda05cc0cf010a01ac5c585af23ae0bcc054cb2701bd01ae04280a901ce04f45c3848f171a046459b8637019e02a4073813d170e450428e80b90f461d0c9df823100d616cc1d3864d0c960c5425f912f0606050424e8b7d223a03b46c28481119504f62a080b90f461a6406780a901ce16ac2f7808510ba145c0c582f31ffe1c5c2398b8d040e16e48d5831506a60bbc0d38123027a05820c5c0a901ce033c2a091b7149a2cdc0fe80010b562d64262863b0152039c28b85ef019e2d9c20891e51e5234b42fe90af1fb5046605480e7010a4e8c06740b996ce29345ac857916b202a407380cf0cce128c8ef40a9815205c404240a9819e16c40548a4d01be2e1c05c80a9019e2f945b380ed166e200c0fe857504220ea45be90bb02c2046c0e98e40817302a40678be516ce2cdc2c185ef010a15f45c3821123ca104452685b5100607f479683a90bc617c45be40a996ce033c2d8887516fa2d6420083a901720dcc594871d0e764f5c59b857d015102e606785b1166e41c45c38803149902a610f8a4c810b02a45c381191716062c0738b49149a0a4405c8b8d0afa14542db8b6710ba2d648f284110af23d1c7cc8a1b1abe02142f440b9949a04645c58b6716920a448f280b883172d248618025019d057e9a592491386039a08cc0cf01522e1c1358b492186033c2d7921b087a039c5b38b7d0752033c2d780a9170e21742bf863f1fda11cc5ac843306ea48248fe873502821c7c3b78b2907f2185c30f85b30b9e0a9c2c582f5044a0b92054c0a9149a15dc5ac40a981522e342a08b4902322e2c0c5924d21322cdc0af82bb01ce3e5c3b5877b067e0f2a0c5c7a30cce04645c580a9171a2d649178b668233160408c415f819e0c549da41198c7a11cc0548b8d02be039c9eb811906e22d9c9048b7d07520e720afd3d7019e009408ccb4902c240440e2818a815304645c580cf02be171ca1480a8839b16048d7415f81ce2d9c08c8b8b019e16bc5a485810c7a4a2c0af8fb71b0e342c80883a921762df20c5c0ed0236074c7114119819e2d245b391e5023200948614119819e039c28785b50b0e) (ReplayFast.packedGroup 6 0x43450c40959b0a407c098809502ed05968e1816481e303c458c8fde832f18f425c90a90cc905962a083691ffe065c0b240a38692028c0568e28832f06f4035863d0ae2150466e9105082217f40cb823d09da2db20cbd3171e5207f45988b351666123c59741658a820da47ff816501ce065c2cb921700d616a4208931724363ca40fe8b3f24c22cd22cbc54106d23ffc90b8b6d047a01ac276c44708220ffc794419782ca039c0b084ed032e16e490b806b08f62d82276c4ed242e01aa276c16108f6111a0bccfff097206fc3328179207e12ee6c286cc832f059407381970c7a485c2b8816100d611ec5a981fd0c72100c17782e70c521df43c186e50e761d641698551024604dc1bf925d09d9065e0cb863c87970d547648d3502723ef472141658a820da431e85710c8205847ff85830bc6165c0b2831506960d241e584bb032e2cf225dc1fd16763b243b381371af9065e2b881611ffe2cfc31a819700d611ec59743cb9e5e3d2c10b8efd208236520b2c5970a82160c2f183690c7a15c47ff816506aa0a0425d8f2f047a07f459f8635032e0f2c035877b0ef21dac7cf883f24660e9c25f84c110722cd225dc16506aa0a042cb85410b06178c1b4863d0ae23ffc25d87810cca12fc1fc903f1a6a08f40fe8b3f0c6a4ba225dc5970ae20584035847b08ee2d84223850f0bf61df43bc873b1f3e3e6c86a923306fe46b459941658c82165c2a085830bc60da47ff834f037206ec0df81650975165e2a085b51f7112ee7978f4b042e3bf43a38d9482cb160c0b0917700d611dc2a085e302ca31ec59981fd1d0e2ccc0fe854118f6178c09a85970f3a390a0b2c4bb25e210848aa884102ca1afa2cbc5410bc631ec599859583fa34d21b4cfff250208440a582131962006c014802d0062078c05e80c106aa412484d8369085213841c5846e8b173e74656860e8b0f104479445859c5a38c41cc8e2e8aff3e0c7ca85491e51157e6948d2e8ab348b46a54555a07e038c36645478b32179a29cc525245a04d466c4525a2e6330228eceed1e0608648c6450783fa2ed227fc4210c2513f66e08ed31d2204cc72544fb89f613f4761821d1d8d13f610c82171da913ee75f8ebd04363b02273d1f500d2455a26dcd8900d20f62264c5171b56498c8938b54898f48f424d84b5160112de58f8c92894718d4202867e891f107c57d837508ea12fc34b84388913405419c8337018503162ba80c488c70c4447c40a982c24aac0b080a912ee0c4401288f48153123c4ae81710152128c24440a98152111c2d985b70b6a118c4bd44a38152111c0ee87c70aea128a244c4b712ba02a43e3848912f61274149c293079912de4a680a9088e07743e387a10e7613c4251c49d12e912264a6863702c20ae42d880a9088e07743e393570c8a12744ba850f100607f483c848912e20c4425a88f4893b15f40eb40a98152123e1898922815316b42c0895d101602a4067c5810d9e033a231cb1112e9118628b88311cd5114e23d847901d9113e4dc810b021a26ba1dcc04f022e0d662948fde85130a2405d41dd82c203e4188830f11d61cac48240f9a49e03e448981dd024210142be891506b2113c2b88473121e0ee448b8d9d0b6a143c3c185870eb20e9c27484bf107224449a0890c877303e40ee8359089e04842b88473121e145c2d4890d06ea486c488904f1da21cd20eec1dd249d07de85d9219017507760ee85a9077107760ee891b1226113c487890d02421b6490d891083bb113c1b28121121a244c487863f03ba24449a08afb122e12fc28b85d70e423b7c32c8fe122d907769e894290b2e44fa07cc2b70b0203e448d8dd5122e113c48981210b5a243c0b0890d25164d04188891127a223aa07cc2b708a603e41ac8121089e11cc487843906ea243207cc2b70b5a077483889130b0214dc28c914b0c5a1c8448b8915268e18fc3da872f1f3e4abc25f84c108e224448d28d8501f20bcc3a6928283bb244c1ac82b7089e160431f85ad08e6243c1b981dd0c5a146428a8517122a452c48b846108721cbc7cf92af097e13042388911234a361417981f702c1118615b8453a49e113c487841f26aa24420eec359056e16042d68473089e243c29c835f08a610fc21c904f083a24440ee8d1f217607d2229d24f0e621d4c15b85810b5a244c1ac812108e6113c4868365227e4b4425f84c118d624421acc35923860ada1acd24f06b2246c31e857d0c82113c4878913024217bc8828911121a104457d87ed097e2d747f091790cb10d664898121089e243c23a874f0242101448a912b097e13044888429172e11a43fc8359285a23ac6c28641121a0bcc4f9444f82c20c3c18889050dc623aa21dc30914910ade5298fe9056e10ec20c8a5310320c942278453248e0c3c8318a3d009a01e2229c44f14a612ec8a092ba889f10ec40c8419047602ec51d862f058610f637185b12316478c29e443b94a64aec55a84190206294c1848a7302e2299415c8637087607a492986d70e7a009455985b1151e08ec55590bb21e62a8c99b8a9a8877009455985b104762a3c55593e7217643cc5588aa31536143c260841f0752439220cc4191fde12ec8d44419953608ec555844708ea294c48c810d0832069c0d589c108762ad49138aa31b8a3fda20cc44708323fbc21dca9b14a608ec555830914e6))) (q (q (ReplayFast.packedGroup 6 0xc8e28b83bb09c213cc17ec1af1cbe280a165d2e5026210a408082ca83f310b4416409d9ffe0b8c065863d0a4a027429882f905fa11bc234863103f10bf67ff82e305fa445497290d909420b2a17ec63d0a5614cc7ff903d23a249c40f98db685f33ffc27a896e85971b3440a88f083f318f47ff864103f210b40f0d09b20360d5204ec2e30a4a02ac04e8131085a060e07d81f8813b02ac292800708da10a40808533013a02a40c188f0813b15546638cc9199e0274666418390f6038c40a40cba10247d401f907f1fb6410481f80ab01b6006497281310852040406580a919da23c2065c4fd042e02f670a8e31026e382201dc0371ffe022c0d6803a8117078408d838b26c610846ef403b806e060c8ab803b08ca119c7ff86410c7a022c141825d1b0a1fe425780bd005a00bc07d86330a560b2a05ec6411ffe04c484d901b017e44f420a80cb22d1022e141825d1b0a1fe417c81312136406c05e80bf07160db41aa8863011643448d042f9805a00bc88a82cb8a4a0d248354283815602bc84b813084bb006400e933f0261032e28484bc8193426c06a9108807700dc0c180f100ae18f43208fff05061b341a5834f19c214942ac825f199e32dc165818d04ba1fe46658cc7000e032401d83c10196403c8738ccd07322e82065c2390f26032c1e783dd199a335407185c0850700dc0788fff02c20c4447841838c7a19047ff8fab06c202d405f83f303060a0c098846b11962e5c080853302b61492141c42d08d603ec1fd4183941e013c07b40f1806e060c141836105f203c49f942f9a3ea32fa141d1f51ffe0be20c1c0371ffe060c14182f9997e0b8e27f811a8507420401f8069208240fc719800709da09047124183830606b683f8fdb015e34f20c1c18307164d8c05f8cbf0236407c9f0418383c232fa0bace3d1c7e0e6471c4037a38600da0b2c453186211dc61040378e9e00da0adc349060104f629c881081173fc417e4037806e04f431e85711ffe33740458447134631dc631837524761cd4187870d081e0cbc3958c94811700dc7ff863d19ba04f4045841102b605940d681f702ea25d44c58981134a1b644c9417582ea04340c141ad880a1a3a0c1c47709b505d67ff8c2118922efc63c8c6d15aa11ec31b88131b120c5411f41659ffe18f466e808b082204f42b8832b02ca05d46108c4915aa11ec6c4830f010a2c1a0bac63d08ee04340ba8c19080a136a0bac4770c7a100c26d416592ea262c4c0848f1325022e365808a82b731646188411133203a4200810d08a6136a045cfff0c8218f409e84b9037e1e0433284cd216e080c04584150e560ecc07292f50a621a1c6d1830f125904f67ff874f1722058431e857116b633745ba847916d210041ba83a50e121c6c3988827209e0e9c5bf84b521fa42dc2088d88810b42dc32180ee809316c40774037a38605942a08fff19ba056c04281eb009200dc923861302ea4d8c80f846a806f15047ff8037243616a436a92e50ff24b3a01bc0371ffe15049e58cdd030604f4236846b26c60d8480781998b8602ea09ec6410c7a3ffc6c28177007e04f40cc8355203644542928cf9027220420cccff101ae02520c1c6411ffe0d2c0dc9177037606e4320834b1082195c8e380ba809305948e1815b010a15040248641085a18c43168fff19ba060c0348e8f023a188400d80bb23b623546534183809202ec01bc0370f01022e0a591ba806f133425c86650c8a4e2c20a808b006d05d605f8ff1071640e2024c5410c7a10a421686310c5a3ffc66e91b70b52485c2308175030601247ed90e9027a170c36692570645060e2d48429085618b47ff81b9037625bc91c859d238e1a42024c0490a7a47d49cd84bb027901260218049027a06b436641758b523a3c221853c82b700940ba829d0c820d241a78fff0c7a150466e90bb17ca08442d880ef0e5604f42088e29192e060c2298d891b2a34bc0fe828302b6487c5e541838a823ffc0c587d703fa0f2c79741758a823ffc66e8be523a2060c0128174830716c4215842d0e9a2eb401941758a8218f485d91691ffe33745f282110b6203bc395813d030611ac0ba81b903420d520bac5b1203e04c407d86330a56095c408852502ea04e41ae41838a8216c4077872b08223ffc66e8be50422060c26e83f307ee4b947f081af03161f5c2ca4183a1760f347f284e103320d5209ec0a90ae210444bf813d03fa25644a8894f12a6255436c848f12b504f605485410f66433c3fc900b16ba3cb42ab89a70b72060a042cfff0a82337417180851262249c48f81fd027a24ac20282f9124a104479487ed2666084209ec63d0ae21b2c3c09217126612fc157892e810b0b8c7ff85410c7a33742b8840f159a07f40428b810d961e0490b8b0d097e0abc58440859ffe33745858af5080202142088f291b12052c11f40858c823ffc25c9287010a04f2207cfff0c8218f466e8479021a103c25c81bf0f0219942669287027a1414343841501b24e0c0a58da2881f104483e84da85c73ffc2a0863d19ba15c4054844715ce2b240fe82e30db61b5c36e8765081e1cdc278862715de485c575847725390b8e054810d1ffe2b2492981e905c605e4572841101762bac58191b708ee3ca2207c2b90c721b843af865f05a6153c20e8123081d13b671e80071c76327471c43698cba) (ReplayFast.packedGroup 6 0x2dc053809d0b9a16b42c08db327ae02f48b288e306ca044c0228470817b235c8e182df05b6470205bc20f236a25ca053d42f25c2122406c80e50b9a16b419b91bd1a42447ca07927103e60aec1989267202e0bc422e85d4813b50bc2e6901507160aec8764099a46a02ea04bccb5069a328a049c219197d022e13a8cb104a1014e11782fe807717cc15b4037806e00ec029809309c618f40ee8fff0afa470c0908411056e11ec2028099012e022c8ab8b5d0139022e04582e28133077408d844f1cd9025e15b8fcb049a128c25f84c1062206244dd40938c7a024c8fb906508fe0ee48e740938866046c0ee810d1ffe470c09082b7240211e4219840106ea39b4731903f27de3f8409882eb0d99014e01d803700a6470c0ee8097021a3ffc31e8093037e1e040bc820309a2407c0df81dd0cca40fc8a98781097e12e488d817922d214c4090821f0a0a099c23c8a3502d6172a049c0991ffe024c0ee8aa91516029c865930f153e0ea4090841108a637147c640a783ba18f47ff830f146e2a2c04c8aa9056e024c55685b70afa029c20885e308a6049204cc09701320c3c0128a368133077408684b9037e1e04332930322a6080c88d84bf061e087c51a40979ffe024c31e857101da29743c08665037a065c11d84bf07f22a7431b92e915320c3c9818a32812718f42be8cdc80a7138c01d863d006e07747ff812108f6014c2be91c319ba07dc2088dc5150e2a4c049830f1466021401281af24ca4c7454c409388f614cc7f08ef923c60b147364053806e00ec02981dd021a048423d84e30c7a15f48e181f71b8a2a247fb830f15220a4c518405383ba0434219812108f6138c31e85711ffe0ffc1ba885f0e6a1c341cf837f207a014c9d291c32485014e09084e30fda470c208403b8c7a00dc2c08fff0c7a00ec523805300d629042b882b708061d3c527809314aa0cac5258121091e337452440938c6e16e420d84bf0982239452540538076077425c81bf0f0219940bc8203223612fc08182151496292410f9152807718f47ff803b05c615f4045403b8242024c31e81dd0076014c524844f08f20f640908a470802470c7f740538242473c523806b07fe11ec6c4403b812e1c5409089af0c7a07747ff809900760274524847900a6038c4b782f90b5a3f0a04ec42125ca032423640998afa3eb204bc12103ba455c524844f08f23bac73140938c7a07747ff803f23ea40fc090908120fe01a47ed904109ce1b4c04980ab015e106400c801d089e3fb43b98131000e16141c58a2b048213f2049d03f23ea00fc4d7857103ba0484840907f00d23f6c82084e70da602b4055801b00322924227820d026211e41688007017a05d472581cf0b2500de3a7803681030c3c7c0405b847a2e4201dcd85100a11ba01bc0371ffe18f401d81030126020482080990a66455c28f87cf0fce025c0fe90cf0abe0f9c3fc90e7201e016c8e18a17120210541e685b5224e34d204cc0810c7a14cc04090410126040c7ff91570a3e1f9c04b81fd2002433a04bd42504e627ac08689d08103040c31e85710c82020404b809905020d2406b82a5053a027428f8901222602dc2e18a171c5216d448185fb0ef61de43b58f9f0c5e3e5a04ed11322ad026604081030c7a3ffc04c809d22ae444c0558131019303ec06a409d8132024c040803f10223ffc28f87e7013a509423c827313d50276091863d0c8200fc2b88fff03fa18e40648355062a406c166842d01f61b9c31987650a1a153c294837f0abd026604b8081007e024c0818fff013a04f428f8161284607f415c863901321d9c33582cf0b623e9c18a853d09ee0d5204cc103013a147c7ff8081007e024c09e8161284607f43f38097238616c47d389010a7a13c438a8a171dbe1eca04bc081007e024c0818fff012e204404c8f8101e20404065835c813302648ab40cb81963e02080d2990032426a065c13906250206081864101020d3c84080cb02021b3447641018196190404083490c7a3ffc6c28303060218c431780fb05824b943fc828321a2468a065c64101020d247ff85b104aa032c6c2822f060218c431780fb25ca02dc12e92908197190431e87730b620954112829d06920a040818571013a147c480831d13f6285c93a924a8103503c0498103019623b409e86d30206032c04e8f810102024c1aa82fb05ee04048fa8fdb0036170c9694101820603c609e8312819719047ff81e11ffe02046c2807d005a006401780fb25a6145c6db40818c823ffc0408d850195035621683fb22ad032e182868506050206081809d1f02378404081350625028e2148100813b10848029156812719047ff858a807719047ff858b0c7a00dc7ff80f100760b8c065809d012614c405192e5030611b2051d0370c7a10b42998fff0c8219140f08fff05c611bc411887b01521b3406a84f4812702747ff864105c6032c292834901264b9431880a308de128418040a38a4a19041a48fff0251024e00c8092813b3ffc32082e3019602741a4834f2386028c15181f925ca0b2c2148421017e502420a81a3102a066c0cf41a391e21b340d18cd10a124fa44f784531ce907e611380fb0253361418040a3a3863ffc32082e3019602741a492fd069e18f496d8ff1059610b411381f908d2361429485170a4e205405186450646125c101812905f9)) (q (ReplayFast.packedGroup 6 0x2d920a9c481006d04a62088d8c818f031c223809f02520e0a0a7c6cf19e504a6367889f0b9a36cc2e380cf064a0a247c7883d1a7d031e063809e820315d443540c787022f7444f871716ae227c0638c29061e127457440c797ba00dc4b881010c762e945ab80c7183a043409085410aea07f49408e4100d234ca080cba50242340c1748c28818f2d5c1888a070dc6318204fcc2f170a027c2d892a8813f301404f86c1006e14542be88d320e20d7c3bb8361141102de2088d54813f2a946468577013e02dc64880c7020216a429385b118ae323c58b84010b6a0a2c2ff877d0e161cec1d284f106ea2f1c11592be8203031c60280370c760f5c05b8c05018e00dc31d8997170a3244080830f162e04a428b86f71cfe47646378c8705ca0434511843d198504a66488c8d191e178c2da8d5c82033234552827b178d035e1e98d4a818f031c5e3880b1809031e6468aa5018616c48cf40c383fa0b2469b84c4816f2a9464685770b5a16047db80b70592355a05bcbc7103e301204fc473132e4be423d8c6f190e00dc8ec82f5014e467a04dc2db01f6426a046cd331afe15246cc40778aea1da203ad0d50ec21d943b587a31f2d01ce1a581c480e3054c20640458d9e0112037c2d92645019e2f1805f84621322001c0030202017c3f283111089017e001830901ad000e08081630005002608680ec8007000c004830b103a206a004c003103a2112001c00900be000c012930e8007000c004805f00ce009495a406780e601c403a8b010d5a08c46e3405f800601c402f8007001201dc03a8de718220bec1188df70136019c8e68ddb030601bc700808d06821efa037c07700e2192470183eb1bfa13941a0888a80cf000c0388077182201d46f382fb1bee0524118800900de13840338e01247a1eac0c181691bd6376c1a188890982222a04dcc1100e601dc03880750cb2195c25f85b3099619140b48ddb011a1f443e584930fb1023603b8071026604e46e1845d1bfd019e038807700ea379c7da84e11c063804324817911d1017e02f8003182205b40b5405f8012017c05f83ef004a4b0202fc025076d002600184b502a2031c0bd91cd0dc601bc83a81511822132c9239353096a05440bd9075029e12a48c5863104ae211c180400380ce05d4046808f0472026c0048003013e01bc039807700ea4b8c05b805f261e3ac41248247048a4064755833f1d6e3a947ce8eaf042e07bc35a86d1068a0a5202fc08d011e186c90d805f049213641818333018502de8a7823105860c0c19a83bc80cf05d4033831f0b5e023c039807700ea160401284c71d62091c9c6406782ea02dc094806702f301cc03b88df11a222ec89a86e30e32465c461406782ea02dc094808d011e019c445830900d5019e037807300ea05e48a785ab1ed608c431782c30fa64524759830300ce20cc74e84e51d6905e603b8189115a0ad445a412980e601dc46e889111d2233c89884c10e8a1e946c8887d057647ec1828315048e193c19f84a4816f05d40cb80b7112222dc474844707fe04a418a831723f621f2094c4b502520234047807300ee01d475d8eb31d7209dc02f83ef034a009a05bc08f016d04a63e99090816f12d403780c700be1b549e984bf016e10bc95f81791106223c094889282f305e403b8075033622d44388637062e43fa0cdd13502521c648e98878832f12d40ba808f00ee01d444588dd11be065c063805f27a6236424f85b7229a4afc3b788770f4649220cbc06f095a10c421780b6831301cc03b8071224a04a438c93771199060e4498179861221b20bac16f02d7132c32241018202058c080803708e605ac0ba886502c21f84322810b096244b442b4175806e11cc265915102ea1ebc92c87d082eb043489683110fe505ae0808037090a496c42941638996454a080c10102c605ac0ba807700e605e42489131097e00dc2408d3f118505e601b807700e21d0c38f8481113222ac1ff83c882eb05d4426803708e601dc03991fd06ea21220bac07700e644743a0869b006e11cc8fe934f0f960dd43e2416b806e11cc42b87d1090222f444e810d115a01dc038817482c70404463803708e6120403580e90faa0434896410182020884265921b0f5d040601b847300e601c40b584cb243604040bc81ab0216058c353869b27aa0c444248375109905e603b80710fc21fa43f5810d02eb0ffc1ba843f26760f1a080c10100d505ae0b584cb10e905ae42984cb0622486c3f7413d889e0772094c07700e201d48a19124824b156c984410186221fda07fc1b122bd03c61848b7481af0c343f040d59e66341a002c2310b56463c07f85a1066a363c69580051ed5032e24080bc819332540fe8bcc817b00dc8c940b780662294a0840a78b62029c24082bb084247b4996852d21ae4882053c4810576108497692f122ae22cc32190030c7a47b4507852b08a24cb47eb8b1920b20cb204ec06b02c240440d589d2808b135405380450c120cc432b4045a85e01142d6809d0912029c07280d9017a503c0f885330a5a0aec37440a7808a50bc2e68339066e405405380b70f5645a42559165097a110491040b7a85e011404e80c90a52497c90e80b68193011404e80bda7ae02de05d8da4814f0ce480a80510a6614b48b2925f0f564874806409da02a225483493b2808b348419b942f0b9a) (ReplayFast.packedGroup 6 0x160400a80451f521b3c03e8e11012a1ddc24082a111ae46cc154814f00fe0d943228f3b005502562c085ad2296115c996402b88e2361401584bd1f820252047c015029e01f42c086cf0b5a3a8c15581cd11ae18f47d48097016203c428b808e811b360404640f1802a16042d6863d008a12041af837d0a6d02c628a8f7a812f0b8440b8d310ac61ba2047c79720bd021e8e6908880fb160431e8015029e16042d6861f0c320fac3678045224200d403e8445219a037c1be829b0bd901f68908015029e16042d686cf25921c840e94035802a16b401a90712692120499840358b0216b430f86cf219a00540228fa9029e18641f585ed11621c8414d803521d1011600e900f271e4e3200ac0450b02046400a40458b0216c49c7801510ea145c4eb4035a8563f32015d1a5248a12ba00bc0870a8a150c79140158b02033c00a82bb235d005600a8de9019e16049c38045002e16c40eb802b07d21eac2048618805716049c380cf008a005400b81d71bd247841fb9136802f01f400b802b0166432405840158b024e1c2d880f121920aec37485190a2a005410a874c802b16049c385b101e20aec86486e90a2a2b0c28c850d0c5a1b3c053849b008a033c11c853f06e6080c153829f03ee087c01a804b009e095400a822522964674920847103921eac239812311ae0b7c8fd8141045603e46578097030a0a5c1f58299011e08f40d8926e811f02a407e808f047506160c2806b047a0c44355423d821a217c39c869d027503e60fb86cf024203e4121872f0e7a29b411e86bd136a1c1c0d886fb14ea3834535423d8c2e0fe411e4243a476413c9ea89af0df6292a11ec7350e621dbc3a988e114de29d45388f250c921622115c6cf0456048412d83eb1ace0174350422b995e331411583eb05320174590810d04770c244b2422b84b60a5c054810d00d5087e2d880f10b0243249c382bb0dd2145428c8861042b452c8f542038b62160429f85150a32095c9b0804b23d62182078c0cf008a16042d880f126925034316862f0a32452c4ff40f1808a080c2c091d103ae011436780f0840707cc2c09387019e0a7c1218f650c6218bc51280b106c211c42f2906681633d943178db710b602c419d408f8aee023a022c581008a033c8d7419f8406290a067d0d3093a033a0b7c18b165d055655d902e823316c428b8231227e42ca047c60d0119017678c915c802b005415d8071219216c400280450d9e03b4830814d0b024e1c1b292bf247a146456181d302de18f43a6908104aa08ac21d4015a0c2067c15d830523f60c5497180150f3e01c42d880050e56023c2c080f10232091402e92072732087a078c5b103a648f2047cc7b258a46ac0784015857601c400a906121ba424a00ac2bb0b62005400c81f3042a32a41828255011e055210ac19f044e0854286801503e60aec038800520c2181c395830915f9085611282bb00e21dac10a8004845718b417d81690226117414b8caf0c1a06c414c898d132216ec4c54227808a488a00ad0c9002a218428682bb00e21dac0029061029a0c1411282158612085210fc0710b62160408c938c842b2d8c07391c916e1005615d8071033e1dac39f82bb219200141848633083a2d8c5ba80e717ca143c00a8b710b1a3e820cfc2bb0b624cb42be836481a30c24002c00517ea2b3c443849c80df145495f82bb0afa01bc2b5856907ea500479882f0800b4c9410a8bf9000a16d410f4005a64a001415d822717f608545fc80d123561e7c3d087a30ed61cec333807117ee067c14085b1044e2fec31a82150a822fe42c1850f261a178c112825314d215d42a58d9d17b600fc1c98d5d1b3218ec6ca40d1800a0aec18a912f17ee08ac12f80d0845708545fc80050576089c5fd819f80ee29a2068c005059208545fc822717f60aec18a912f17ee143c17f82250b121dbc3d1923303220c64376876b0ef6221406885f90aea29a2068c0d107aa067a113c541000a0854912922315ad00165ce847d17ea18e45ed821517f22fa4200800517f619fc25f822701da13045f888e513ea0c445a2422788fa2fd45ce822703fa29a2113cbe908fa2fd45ed821517f200145fd92690efa1cec3728b9d0c72100433f84bf0b7215cc2a685510c520dfc241922905a5001610a847d17ea2e745a28a6925020c3c0ce8ad7235e18ec113872b04560f0c00290528457133c5028fd2844f08545fc847d17ea2d145ce8a69061e2b5c5ed80ed02ba087e10f8bf6844310447954215839a01142c085ad14d22fec36780ed042a2fd411089c7044e13045f891c317b611cc4af8fb70aee3664993920d039234240d5921b13e9089e1108bf70d9e2fec10a8bf520c245841b8907a84434c9410fc02520c1085699288870af6075a101d085165907e60d88cae815702ac810930683ef3efc880853e829f07e40fb814e83f31b3c00981f7a7660c6c2e393ae83cf07c40f341e189721bf20d9d31700d5016682091f50a79004e69f8f8f064a17c405d870309be055494d80588007000c00941a3800606ca032c00300c9018e0018062833f000c340419b8f523d620cbc42308162b8c1488a3e83134c5c78f408b9942022a0c1c1fd055d05f60be82fe82bb05741f6417ba2d628d20bccd7b0c7635fa0bac0691cd105ae8ec90db0906133c7e991ef05be0ed450241639d9e)))) (q (q (q (ReplayFast.packedGroup 6 0x5ca065c0590da6190c13040c580de0044601802114d615e42be8b47012e375c2088867061e36340428ad880df00841848011170601bc19e8097018a027c0de806b080a05848c981b108f6120427787570cce0c2c55f85b101be2dfc1f6827e818b0c24037833d02c24654010830900d611ec0d88011170610140378b350c8e13bc1858751157e3e7c2d8924902be017c908406f80220084062809725e20c245b8937500dd03161848b830196292c14882bb06e601bc0108b651d9e1e0c3ac80c51bae05ac2be809f01d22dfa062c02100d60e740b0406f8042032c1848b83018a027c2db80f116fe14542be8b7114960a442c180970af217ec3bd8731257e107407f872b00de18fa07fc06b08ea10e2062c30901e203145bf40f186122e0c0658a4b05220aec2ba85b50bf61dec3b5930d044a03a4970809e81d30a442da807681970aec1848b8301ce00842d485170196170c29b81e90ae2292c14882230d8a1e140b140cb8612039c28b80cb0ae247d48f6833d061205840108a4b17060a445b8847901ae01c415640cb8612039c28b86330b5247b41b240c78ae60082059c47b004100566428015161d02ae2bc802080eb15d403a4097812e0c441868b4701561e22058c401004102ae0678b830b6221640b880370152127459a8c651496039c2f18b7f0116027c2db81fd0aea3cd431d8000812f1e244ed89f7012e00dc4f687f5002216c46328a21013e26ec0548a1f0b6e12742f18a1d011604040fe85750c763cd2054c011006e31942d8849d00bd025e4ed817113ed023e13a941a80a303b447d806a808326ac0868c7e804301040288037090a0084047809702e2037c2c840978082023c8a940518082078405540418082023c87980b28083025c020802100a230c45ad8c21185202a40b2934f0e620c3c3a98aed044e05c461e80ff17c10146681874f011e4f9c020907100a215f43608011016200ae16c802a8163014428a80b1041607d43ff86e8818b14542be863d0c7e03147bd82dd236103162be863f0c7a0b5c16c865908b6480a04bc09702ae02ce37e81710081025e04780972436275204bc04102e20c240a789f0808302cc01b8097011e15f428a835f0eee0e2422b80411096373a020c0b3012e023c9f3804120e207a41b9816f015200dc23983d1012e15f49eb830f1136127457340b388fa025a055c08f0c89025e010814700422ea40208097004216440108c2116b600dc2398c3d186218dc047921b18521304054810d057a4d3c2468ff5062a1cbc18783a7034e3e7c576856f227a2d7a04bc08f21e602aa020c021012e01040a340ab8042164204bc02100822d6c744801118ca00da020c0cb011e037a010c021018a239c09080c70b76008404b81711cee010401b80c501661504047808b03fa000431d8011088e15d42f18f34812f1bf4010c011004215040598041018a031c22385e30fae048404b82f301e20c240108541018a031c05985e30fae111c04b82f3011e454c90d817c812f023c8a9844708223d84044830902e2025a010c08f22a604640628011088e031c0a780ab02fa43cc0748c1b182a305c5a98c130a1e130420f8021246503a601b8473016603142a087d7088e031c0748c2b1866130497b912a81d3111c28780e9184e0bbc09040e98a1e20ac05c806b01d21db420f873282fb2f8c5ee8bdf10562f62055c0ab018d053e047921a823303140088447018e023c5d58ba122a62e9c415921b174904062a0827a818f02cc9ad810101660314620850f011e486c5b080c702e243cc8a98baf184a30dc20f865f0e5e4d3c054410181660ca2062c011008202cc2a0808f00bf009402f4041964a03140208ab901662d8401b8473011e004422385b9024204044e4877b0ef2486c8a987311f3e2d5c96e9208818b023c87989c880832c9401b8121090200dc05985410022111c2ba830f15e603142dc82f30c76062c0fe8dad062a162c79a80410bc503160088447006e11cc059808f15e62b9c2dc80a9021a476457580c51fe62ba490d89c8818b1cd433382e715c902ce0628011016615049118b24818b02cc59280b30022111c3238121023242ec06380251b7a03145ec91b917c503160088447018a21ca08cc6fd01671b2c01b84810a820464059808f0c8e486c06385412502004422381210aea00dc04780a9029e07f40ce863b0985053e01b84730022111c5978ba717460da45d041199392004401b85410166319207cc1fd033a18ec72040b380221c5c19380b3285638a2078cb410b721dfc1488315276a0aec03b80e681570c5c6d68120812f2f642018bde811f190c04791691649023e2d8808f012e16a48ac4097811e16a40734095890600da047c64322d2160c01b8483206902260c4806a80ff118c0b040418b5222c479d836f02f900d63ef80139a7e00dc27c8035008200dc6bb863b02e2004c1318c6480fb3714090404592da355201ad42b006e145c2d482291b9a0c9431d88b106be41540be4017802e0222015c5152406429c29b40118056207c2c0863d002a16b47d4814f0d9e02ac01a807d1d460ec499680108057073401585ad002a053c01b8a0b008a01f405f801080fb00ac2c086cf0b5a3e8a022c02b006e16b400a8a0b029e134c008c02b0022160424c86cf0b5a104c3cb937a805716b4047881f006e) (ReplayFast.packedGroup 6 0x33c06686d3069e069c04b811b02aa087c0e1943682ab00dc24180cd0da6025c08d813d02aa3332066c161019a033c04b811b03a2083406a4273843e04f2133c9af0156086e00889e2841b00dc241822483a30bcc01b863b012e046c241806b02c200fc8409041207e3f6c83f801b015a08340e881ab138a26bc090851d0436087c71e41d1812e046c27d813d1c3d033e04b811b006e11cc31f80cf1e6e40fc11383d8819f00dc2418fd10da61e546aa40cd812e046c0b080370906074406786ef2222355484080cc83a300440e8425f89061e520e8c0970236058401b848304be1b4c888826703a23332133c0370c76025c08d8261027a3332130c0ab1b19097e04b811b02c2097c02480d484bf00dc241841084bb031c5c880ab149d08a6017912a80130024035409399a6024c65e41c3997600dc31d82f3069e070c671844a843f02ac0088900819b03341a8421384261d8c31685668417080c6bc42098412082c10f8d68841335cc1118d7e818b18b4213856b0ace08242e885d92089029e114825d018a029c67a40c58416031212ecd8b041635c212dc02f01622a2a0dec1bd1aa1095e0a8830084ab07144538e1684a73f7c8f1420184021d4a128c9a509822662126c95b09822552124c0a31181091e8a98410848b13a43118798834b06940e942438a1a289211ec5b106c908d609d81e1209d06f66ad821f1aa9064e0e693530029062e0be932c81f7466c07d813083070ea40c1411783264fd2053cd830916362a04bc481006e025c17a9002812f12049eb857d0baa029c008842109ce025c23f92f125da11448ab84110c86062c08b80c3200621449b18e6b071618bc7d38f9301820b7c9fa911f060d025e24093d70afa1754210837b06f214a47e2802923e6025c80141af806608d48a485a302c70fc46d0402782fa009c00a41458462058c2d585f9169a16cc14081450f4d009e0d781bd004d060e09d90e122762ca20afc4c10aea060a05cc3a90172057c8b0422b83e204ec21f42299b2e45fc67b42279d2a04cc76c422580221042063c0c7042a0ada010c3a10041088e1c68020843f0e5401042158aee0082105c39b0041080e1c8802083e311e401041e7871e00820f0c4750041074e24384e0802b12a400a41cd895a00520dec4d3002906be26b801482a3054400a419d896a00520c5c4b300290616258801482fb10a400a40a9a85602a2043d385010d017e2d4805e824f079c093417b8c721e2a0b7c2790a8d05ae85f8284811f023c8db400380aa000a05cc50f0c6a02e41d4841f0eda319c91f901c828f12fc260814682cb0ffc010416385863c9a0a5c2750422052c98f415f898203b2037c06f16460a4456e406f850e0a2c606402b80de00ac874415d90720052017c405004100660168019005e0afa0a9d21b0029053e2538014822718b4089414791ca005209dc3750041049e2d882bb03e208bc97591711c35048e0108375002231a2090cf471df609047034119892a367a078c6cd07f903a62678483006e499c8c940c599e2122c6b540c3835e008204fc477021a3fda04bc9e10c65023e2d48417011d01be0108411214e40a200ac01500de025c5ff80e9173e031404f8c0101861f6c0ce8a6a813f0054037809717fe027c5fe8011180603a45cf802102ba29aa062c0c50c76030e00a806f012e2ffc04f8bfd0022300c0748b9f004229ac0ae80c30b523002062c01501d2464a04fc01501d2465204bc0c5002b027c0bd80f10042048c1ba80950022104400a83ff006e120404b8119170604842bc857d0a2a032c6c6411981e200840918375013e004400a8037023211cc42f830f0e6a2c543868579065d048e04f803709022c4a04fc037090203c40748021013e0dcc1ba8bbb0b6241c4549808b024631b204fc011002a00dc240811901e211cc07480210b622f9406f8211024e2a4c15b8a4b1542217c2b987350e62199c32e9269013d049e07480370902037c008802102422f146458123833a18ec0614121804203c400a83ff006e11cc2bc83a50e121c34387871b0eae1e0c1e28db105ce0e9c04f85b30b72155c8628c88802b025401b8481023203c423980e90042025c5e1806b01da0ae40868375087e1cd439c830f0cce1b7c58782c703d201e46418015012a232407880210802049c24e8c808233046401b848113110466090811903b904860748952823310cc04a803701d20084008841112fe05844ca8579023218ec18789290b62037c0458feb1325046607481011a06264a078c037090603c207fc611004103c60088153188a31445b2803700423154208838512fa0434078863b151215e473880691b1903c60748bb31a06314c0808a8881d305c403780c517fe2d1c0108a6b0aee258407880ff17fa11ec08c8005021a0044601840501d21a5438487530ef604ec1d283a309d2049c091837306fe12fc600906d0e4103fe07f811980de2d1c04b86e3254d03fe04b84b900de00844b080c517fe2d1c002810d08f20044601816b013e16e424192870baa333c6ca918b23c6170c2f140f180de03c48ec8bfc81e30084037896108f629ac0628bff0aee2d1c80180050022300c20280e90e122fac1d240e9804201bc3988beb2475031603780c5000a0044601802114d615e428a857d168e025c4b0810d0196334c7ef918b23c6)) (q (ReplayFast.packedGroup 6 0x25c08d800f006e18ec077807e804b009405b809f136e16c400f815310124d3c20f849d0e5e1ce40628a8c816f16c401b8473016e1cac0a9880f083e3fcc24e872f0e722a9c062c6df00f502de01b800f0c7647bc4de409f804a16c42f78037001e18ec04b84e30806027c0a9811b0fba12744df8411018e39c204fc5b1001e00dc31d801f269e107c39a872f0e721c7c36f925300f607a429f833f11620dcc5948aae804b16c400782f3003e26c4400872b004a054c24e8a5f14b6298c9a78fc914c101fe0558cd280f3004c03c8095001e00dc1798473012e45a401285b1033a107c7f987350e5e1ce439886670e7a1b7c3a9807f01be023601b8473130226644d0882107524bfc128407f801e077400f831105e600dc239833d0aea01ec3dd89550346253a03dc037001e18ec00f9253250a197a03cc00f003e077418882f3006e18ec04b811b0f6212742c588f111fa15d47204013806e003c31d91ef003e0c3c2f78013146e104457c80b100c1004e01b800f0c76025c0178013135a046c0558061207e334a009c013003e0c3c01785ef001e00dc31d80bb08220184518813b04561cd438f875b074e3cea030c00f006e18ec055826100d239c2009c01f061e17bc01b800f0c760774476892b015602ec0178411124a39c409d81191ef9003e0308013012e003c03f8013001e025c00f81091aee340c0089275061e272c1eb85b100ce3572009c097001e00dc241806100a201e40178011002501e60308079002200dc241863f003e1044162819a80f3003c030801f021e043409d88f680c3003c04b811b1a06330c022d1f5207e41fc7ed8e511caa02bc00e82230716394a020c011056d009e188801e8027025c480400f801e004c00781a7003e00dc2398041004e0184022802f22be13043a982290e6201e404f82351a06260203cc00f037206ec04b80410c7e15c401b802700c2011426084730452069c8af87570cce007c187802f266a1d447cf817100f22d341408351062a3fec6818bbe80f32bd4624816b189501160208061001e06fc04b8037004e18fc2b881710022007c23980ed00f6413c02287390e6225b405886df061e00245da925315f218dc0f4844d00f2316a03dc00f037e025c076817102762ed46818c5902022a2a022c00f037e025c076804100c200dc013863f0ae205c400f8473209e1cd4333830f266a011449580a91335011600781bf008a025c03d803680c3010400781bf008a025c01b806101da4cac4cf8c5f00f700247ac867d1ca901860078097006e009c31f85710082069c008801f08e600bc27787530eae1cc4333830f00f6313c4628b0d00c205146818c7a80f74d3c11a89868083025c008804118fe05c45e08637001e06fc62680ed008a00dc2398165004e13044098f5f062a11741a8918503be412a013c1bb037e01ec01390248083003c0df8097006e06ec0d3801108e602dc0208027011a31744ce813b001249ea013c19d02a2072c0134041801e06fc04b863f008a004400f803708e6326c091804118d205941ec867d1eb102de0df81bb034e007c812807b016e02348ba40b7803e0c3c58e408d803e00dc239915f1fea1d4c0868731046a261203dc19d02a2009c19082330605015e56a8ad0808b003c0df8224801f00441ab800f0496015c208800f06ae092c0228057812e22a2022c357001e3efc6aa8357001e092c7df8011012e00dc31f938312da14cc0ce80ff08b6117c3d68f37251e05348c5400f86a6004404b8037001e1cac20883d70c7e01147f085290cfa35544b686ef034242d40984045801e1cac04b863f006e0d5c1eb801108220d4c1388157067a03fc22d8045248e07443cd87050002015c2088d591aaa35741348cff00c645ea022c037082203fc22f86ef0089003e1a9835704e20044803801106a60d5c08a8271006e340c03d867d221605fc0bb863f0c860bec6bb80bb0a52003a03dc63f1a060d5c00890f925b60d4c08a809700f614f4321817f248e0e2c07f407b806e0d5c00892db21f218bc0ec80fe806b080c1118e70803f004401b848300d6062400f4021806e11cc04b843f209e054c480401f804200dc00f8483002200d4405902b025100d601b8483002218ec1eb80b6804315c44058037003e117c22c801104ba163c996401f819a01ec2b8801f101618fc01a81bb0372228c01080cf02aa0fa468a8471018a0232010c07b0ae200d406681b90376007c01b84830042098c12c80ba804301ec04b8021038602ac5bc813b16d9008601b848300d600d40d3847300f615c431f80cd04ba13bc3aa870b0ea61cc41a786d3101605a40108d491ada0dfc10e87770a6a34620b4c0370906025c2398a49209e054c0ce8660806b01ec2b880cd02c2025c01a820d01aa004412e85151fbe14ea0aac037090642aa046c01104b901ee066815503761b4c03d880b0c7e363406788a301820f9c1f582130ada02342ef8b3880f700dc241863b1aaa033c1f383e907ca11c46a9817d19de05a403d4155806e033401a820d02a9074604b8aca806b00dc01f8069047e420482090b7207e3f6c83f817706ae190c0ce8e21003a02b40578da10c76187c17d803521824eaa0e1c0971ddd05566aa863b1b19033e12f8036819b00dc2418161019e03347e886d302aa00dc31d87951b1905560b080370906) (ReplayFast.packedGroup 6 0x98405b40c582a2046a043c00301c2021a054ce7d01523b82006c003001902e605c8f2b043a34b47de851c8173086410b8d8d1f7a3d1a054c135026e387a04fc06b0172031404f94350006058452481f10bde01fc05489af0e560ab4515828d018d02e606285ef013e01fc0b08291015602e400581f101424204063cf450c763d1a05cc0030172352439582ac818b03140088b78818b000c04f80c500220adc12e80c70a2a032c39582ad1c8a3522063c1610236099c08581a9199a1b4c70f40c582c207c4054821b014202e625c90b68143028403f40a982ae042c08d83d91ce1027e0018005013e02a405bc011169d02a600184b91486058403f81f1015642dc050cd8d0c76362204fc003148600140b0811b13a6042c4a28011220607c409d801301560f648fa8f7c812b000c17a807e8017002c4ec409383c6081a040c003145901fe6aa8081007e41048408011281e01fa047c38b012e491a046c3591b3d020e0f880b301d902066aa803f1bea1b4c76c806923ea410483f90811caa3d6477980ad1e7a04e411380831eba40ac22f845d0ce20b247ad8f5f08b21c0435d835b07be0e1c0fd854127fa000203fc00307fa2e2203dc02f2301014e018805280f3000c87a4053914a014a030c003253d013e28b85a90e9e00442ab85210d2249dc0ca403780063e2a013c003181500962088089220d0086001883a803f2da40588b90802f000c17a401380fe330c31d8cce801f000c48082548017000c18680048007004400f83110026002c00780030ff6025c4808017023600dc31d85b11f6e334c10a849d1451005e001800b0022273a001c037001e18ec8f78011004a000c36b86dd0e6e009c00782f30016256404b898f006e18ec00f91690b6206740668021083e268c1b982430cbd000e00f800f05e6002c0128959133a025c4c78017061e24c48b485b1033a03344d180030e5e08d2001c639002607f420f85b1003e0ae4370807b0cbe05ec169810702221444289818d0005009600b80970016003c17980250e6a1cbc3b7873d009e2f0443f8027015212748b48bd3179e06741d4841f107e4bfc5eb404f804a1ce436f8097009e0184076404f8026007c01287390dbe0c3c00b800b001e0bcc04b8061161616c4066808b009d0186009800b006e003c31d82f3003e043492981e911622b7c8b485b1240e503419f91f50c5e022c049839702da056a012c01700c2002c00782f3003e025c0128bc080c3005c04b80130016003c179801f004e45a42d8819d019a022c030934f009f013c0fe8c7680c300dc239809701da00247f9404f801e00dc31d841102ca3edc6964027806e003c31d80bb285616a439085171162054c7d4836706be44540d74025821a08aa00bc097001600dc00f8473002231344c2810d002e3fcc0ce91690c05005e00f800b001e0bcc5dc8985012e313408688b9002600dc31d87390dbe494c18781e915fe4e1c2d8849d01de4e349038211009e024a009c0410017003c179801f012e002c0098017061e02a45194017801e004c179800b012e007c187801701522bd200bc00f002616a40058097012a03b400f830f019a0bcc201801701522c1a00bc037001e18ec00982f3011e009404a85ef0aea07f411040138026002c04b80950bde02ec8b485b1033a03340138c7b002e2a1c54c8a9701722a7200bc0270026025405d85b1019a45a40ce80250016025c0768017189631240af8c4e804f004c04a80bb0b6203342f78292802f004c04a80bb0016025c0768403002d00960058097012a03b4007801305e62ec42018a5d003e0c3c00b8acc8027004c04b800b004e284a009c00b012e007c012801320c900960058097001e0bcc907801e8027002c04b905d001e0bcc2d880cd004a02a404b8037001e18ec2d880cd0236002c00f88ff18ea08f400940258016025c04a80ed003e0c4450a850f0049005e04a85ef001e00dc31d8411010a0982009c037001e0bcc2a08575279603e2005c5ef001e0bcc01b863b003e025c0098095021e04340ee800b0b620334045801700a223dc47888fd080615d411040258b6a0bba00bc00b0b62004c00f810d0206054c00b806106e60092030c00f05e6253c2d880cd130218e400f82b9083e00dc239862b0a1e02a44c14017801616c40a9841f019a003c00f8013021a077404a810f02060bcc01b8473067a005c15c802506e6413c39a872f0e62199c39e86e10ea602a404685750c7246e49ee81a3133500962d88037001e18ec9c3853f0a6e07cc31785191bda21846ba834b0141005e00585b1019a003c00f8013021a077404a85ef05e62e544ab85750276007c086800f012a0bcc4aa803708e6413c57b87310cba0932005c01f0026043404a8025003e0c3c00782f3006e18ec4958925080602ec2d48f3b011e1c840a980cd0f5a0d8c0058163002e24b2012c0970102007a009c5ef003e00dc2398311002601e42d88025013e054c20f872b1fe61cd439787390ede1b7c05b80cd018a100c2088060818b1cf42d885ef001e0bcc05480c5018d033600782f3012e037a063c00f05e602a401b863b003e2f246499253075207a497f940d096e4bba062c00f05e601ec58d8bca816f00dc2398ff30e721b7c397841f0b62003c17980b7176a22bc24e807b18b102de2f784e3082200bc030409f8b62))) (q (q (ReplayFast.packedGroup 6 0x26604b80048003340c0004093805e024a000d1d90022104403f80990296000204cc0bf01820264017850718b1030615b8c6303fa2ee205fc1650162032415b40b992da01fa05ac0b5004d01be1888309027101b60378a3900da010e14682b6806740b48e2900f222a010c0268032816b12dc2dc855c815f071c0b040a388062dba04dc873019d026612d8093882201fa048c309026d014e2f193db01264c22024c06b005e2e42018d041006247d42e1804902f500c628486d30c8200c4281818509721424029809101863f8408b8300812300c428184b90a121d3c87681730715014e018874f00a643b406c838a80a7142405c896e806314243188641013611aa016c031003600a44528091015e00c43a7838b01824d8c8f88655017e044400881ab009a006c7dd851b005a00a4319846500a6028c04c811f024203c400b8d40814702fc28184b90391024631e857d002202bc00d80310052339c1c5936301b202fc230804d005a20bc09380e308ca028c0488fbb023a043c3668815016a0582071c011024e02ea06cc5030972070a057d333009a006c7dd80c2813300c4014801b0131013685080970099029e6a280a701ad013600880af00621d3c1c5804d2666030c06c841101c62b2c88540e3a66649c401040db805e014205cc2df08dd02d61848106814f079c6a3404d8c7a02bc018804d0afa0e2a026c0e301b6030c04b9332808f025c003c007009a19f4026807f0c76001c0348047011f07446b6404780fe013431d8047000e115c852918b01ea4cb2026c74f008f073c00380a70172004403480c3012e023c9238acb016a0fcc0d58e6b01ee0134023940f02f502e600380a70c7a025c0e540a780fe001c0e981e303b201fc00381d300d218ec22d81e308ae0e2c06093fd012e02bc22f87f9002e046c0ef862f05e2057405380f3036a05b417d918b0c8a34640a280b9049e02020efc1df00fd078e1b6836b03bf4afc00b41d380fe18ec03481d283b311249d241cf8906073a0e9c1d10cfa35b20e8c20b1b19073e003874f012e01a40e780c30236491c25c93630a05073e31e81cb8a52094a00ec01d211e0352041c0831b11000e00191388393000c12441c7800608ea0e2c003077d03c600180f080df000c03741c38006461a0cfc003033d07060018e9e837f000c9c2409d800602720cbc003032d06ee00183e28373000c1fe40a5800602920d7c003164106ae0018d5e8353000c94441a58006335a0d1c0031ba506860018a1a8337000c4e64195800633920c6c003264905ee0018cf282ef000c57041738006070201ec003007905c600187cc82d7000c7d9416980064f8a0b1c00320b5057e00191cc82b7000c9504159800647520aac003208d054e00189f8829b000c4fe41498006440a0a2c0030561050e0018a568273000c4f341378006301a09ac003140104ce00187c0800b000c002413180062fb2094c0031685048e0018bee8243000c0e3411580060aca088c0030675043e00181c88213000c0e24107800623ca080c00312d103ee001896281f3000c4b340ed800625aa070c0031695037e0018b4e81ab000c52140d180062d42067c003181d03360018964818b000c4a540b380060ab2036c00314dd012e0018ab68077000c49040398006302200ec003061226ca003c03b002233347ed804b1c9200e473883d91cc2333401f800703ce399c0368e3d003a010c3cd8e2f1ce6085c0f682b70a8216e41c582d5006d012e8408ccc807315c402580391c920044059404b9cce333410191f51cc100ee8fa8ccc807300e47179041199900e60f4821d007600e46668fdb003a05cc8f84039843a00ec84580cd0aca012c71e8007039e00e4062403b850215c430e803b1ce503361b0809706f90316001807f210e07ea01cc03904821ae435981ee8167000c66681f70b620ab204fc00301a201ca04ac00301a101ce04f81610166000c04f8073012a03140638161000a06c400584e30c8e3b848e682bb060205240a884c103a63e42063c003000a002c239830b157a0aec18093b516c605040a880e709824c4a062c09f012a058423b8073018a031c736810b0006058423b84e3019a06c44708ee10ea6071439f80a8819b000c4e98d89007e410484080851c0a3be47a28241156d031e001809f00fe0584062863b019a290c063803f0da6410484080e113a6021455b8121016f000c05580b6818f000c06340cd813e02540b0847700e6031427181b111c21d4c39f80cd01530aec180814101510336001807f0c76071470f82731dc90266831809880e7000c03f80730c8e0b7c0d080fa80e7033c03981510006027c27180c502c2033405791cd20fe0352054ce0d02a101ce00180c5013e138c03f800b02c201cc07089d32022387c054813d043e1dd2067c0cf018a027c271807f00e6037c04a40e18356042c70f40df8006058406a84e30592027401f8ea71cfa05640a140cf8006031404f84e302c2033c066819d01be3ce400a40df8006067427186312409033627186470982069406640cf8006473487880d4819b000c7378e9b02663b8c63e8d8a818b0584001809f0166040c067809f019a0c54059811b02063fdc0ce80c502fa005425f84e904021e62066c09f02c202cc00181610206027c0668ff7019f00140d8904c819b025406291fa818f) (ReplayFast.packedGroup 6 0x9740008d988013025c00691ef00d60024005813d021611dc0e28291005e00d2004c097019247bc035800900c20056017841100e5002604b80c923de01ac0048b7b01a200dc23b8291014600d2004c097001a47bc03581031102002401388130f3201cc0ce817d097e00540a787d302fe06fc6d34027a3de06ca004c635110200248f7814700d5002604b91ef00d6009c0d88005001204a409d8244804f01ac27587510eba3e7c37986510b6616dc073802701aa038401580b70049009e1a38291277e293a00cc09700323e02006d1ef007a009c064805f012e018c03580450576013401e80272422003452480d5149e0c3423b81b10c6a26bc1f080b8801b025c031803d009a01ac02282bb004e00345ba81af08ee3fd405c8154801b025c0068063019200f42f1804d2422009c2ba8e7b023602146cc404d812e00f4013800d00c6032401b8045172603442ba829100be039c2f185b51cf63d3408d81bb0e56001c051806a807b009c02290c90939003604b803d008a003405a80a700c6037c5bc82b7004e07c4026813f0cd21bc41a3828102920214349404d80c6037c0d891ef00d500f604b80450576009c0318b7901922e640d3814923de01ac57880b8801b029c02282bb004e0adc17f804d045e0034015803d15860dda006c097009a011415d82ff23f6029c03180df056e003405f805527023312006c37723de00340fc806a814f025c022806301be2de40648b99062a47bc03580a9036d015619f8026809b018c02282bb004e0bfc11680df056e05c402680bf20820cfa026c09705760bc4097812d23de4f9403581690362015427d4027809a018c059863d08e6029c02580d501820a2c0348026814f013431e84730166029c04040c180960354145808e809b0134031d1ef00c502e60ce8151229e02e2054c2bb04ae1f8c05440b982fa05440e6828f0325018e04b83090072018a053c291014e02c6034808e814f0a44055801321023932047c0ab01ad018e208800680bb025c0ac810d00f500e60608131016200e201ac1b10a022382000c001006a024c05e4001806a16e4323805d011e000400885410b6602cc9e285570b52145c02c91bd0ff2018c0f880a7012e0082053d1ff1a45018e05982b70ae203f449881b903d6029c2998062814310dc04b81a28137391406f400180ba00d404985710a8216cc9e285570b52145c02c91bd0ff234bc2a48000811f16cc01a805d012615049da888d011e148a02ec01100b9018e68685491a2d01762dc85bb013500d62dd803510e6011403185410b66169c30c805d016a46f405c81130b3d017603184990b66150405085a70c32185c07280450c7a3c94324805d011e030c238862d22b5030e2d3909f0c2d018e2dd85b300c6039c9e285a90a2e22c40f29057001a0d7c64c81f480c70c2401ac5b9008216ec2dc85410b6600d4031810101f202862d380d30c2d018e01a8541035a011404b800503e200d410a85bf0a82364c22d8d970c92359405a808d011e43b45db91ef0716439c0af80a10186342c031811b0d52055c1324035812e001410a85bb0b72150400880cf01be040408681f101b215248f780351b2634cc6698acb041e04647f3800e806b47d4034903f006a399206cc1750001034e1f387f907160db42ce40c980520112000c1790001030e2038000817f09ac00040b985c2000205ac2dd0001024e31d8000811f0b7c000408d85ae000200bc0010592005a015c57d005501fe025810d007501ee0b0860500c900ae04b80010022005c8f7851500f616c419f8a2506be00aa03dc00123de005c03d851501764afc2d4836480f718f4241810880cb0c3c01d405782820ebc0a84021800a0084a024051999e33040f881a2805300a4028863d00220aec19881871a2a195c316855302de4b82026cac50616037a004c009025100a600080510c7a0b7432b827d024a00a432c804d1bc90146000805703020b7402884550cb1015e000845b20ee3a0416b865880ab410465d405180020b740ff8656808b005c0004043804239145154027847233048fa803f1fb641fc82085c31506006c056823680430a1c021401984720082007c001018618ec104808e8013100c06f40018012000419880090002190432c845d1ead00268ec8d030012410400880970032330c00780010032330c00886410592009c22f845b0ff2337c6ac8d5300aa03ac0c7812b07b61a34022914521d63f9c93b8d4119fe01946ae4045800219040048019004e01146a782c91986117c66f80eb08b635640c7812b0d1619bc38987f91aa6055c008807f040a0eac0ed8583251e32ac2f1816701b1011604b80d2804f002411280ff0a6606f200cc0010012025c00c918a801318fc02280c900221904004808d00f5002602280c90022038c004400f801e014493a802f1aba294403f4009808a330c0088097004e024c0048411017e01fc08680568127077468981950171009e0228cc3002246f40298d5d278a02d40138093134d009e008809701b6009a071c52f00f5036e8de8053278a3574908810d18f50116008809700d2038c007903f008a036c03f40e3a10200fc8fa940f03310326320800108be115c06440d99b5e02d46ae40c985760bb2060c02f02ca048a03dc41101fd009e013841100f601fa007c097001d02fe208818900fd)) (q (ReplayFast.packedGroup 6 0x242be800100320264002806d00220024049800b000e04340f8800501660052002c1f1001604340068011000e16c407780130e560012006c011001215f4005800101220044004857d001600040018011001215f40058001005e006404c80cd021a10440234005812e046a000c09700320014007800100220034091813b0012024c0058101010a04340f88ccf039635ba006c09700220024049800f000200640228029010a00343959169007210440ce808301da498407d400d812e00140f881e10e5603ea000c0970022005c00480930ae2003c2d8801b03fa18e400582b9059200640028541003a007c00081490116017c033814d001a3cbc287862f20f2203421a8e42803f01e400ec0970022005c0048093003607f41648019000a150400580e92502052401081528037002c1888097002200240498019000a150409c8029020e071408d813503e2000466785611cf10066184800a802f0044003400f8016003c022802902b500560588e4a801f02040058309001e0004323800b00ba025c0088009012615c405985410016005c0f481eb007607c4011801500a236544088acb2611005e0058065012e004400480930ae202cc2a081f1004600540288d1b159644548e28424801f025c0c6400b8016003c2f78040801f001c005c097001e0044004857d0016005c0748b93003e01ca00bc0970016004400780090afa024c0248073172600a405e400b8022104400e8011001e00242be8b910522024c2b8800b01d22e4c81f808f004606ac0d0816b01ca484442793c4801f00640358483003201ac0748025001e00040088016801f025c012800f003201ac074854100222de400d809a804b004410a800f003201ac074854100162e640008023804605ac8408d9480473d2c2b080d6801f006403580e90a82002c00e85ef05220024049800f004a008c7a585e30b52014a011c0970012024c0d581a10382008c137802d041d009600785ef0012024c00e8291003201ac0748541001600947a585e30b52145c02c808e804b003c2f78009012600742ba8291003201ac0748541001602cc0b58f2f0e5607f401293c501ce17ec3bd87790ed60c347cf89e51ffa2742012c1a103560024049884f01ba3652007c5ef0012024c00e8291003201ac0748541001616cc2da80e70b52145c02793c50ff246f4012826d02e204540b181a9001e1ff4863850a804b3c142a48f428033150400584e30022002404980250b66006401785b501ce4f142ab91bd0ff210442bf4019804a16cc00c80110012024c2a0800b003a2e64014928100b6009c5b5804301663c12013c097002216cc32a84bf16f2138c00e80e7061a0c2c4f18ac522d22db404481830339009610a80110032002c00e804502c200a40128b988033025c00882150a82002c00e8647000205840128b79003205da012c291005e383c470400b804a025c0b085fd03e21cac0054025812e009c0128abc804f0c2c00ec09701aa00740258005002200242be80df0166024c145802701d200a4940806b033e07847824027812e0074025801101be035414580090afa038404980b3000a03448b787791f3e48cc25f816103e2030481f8030803b032406a823901a20074008800901be15c4049857d01c218d4000802701ce143c2fd877b0efa1de4333876b0e763e7c6ec8f211f364264325837f032212fc0ea8469083a1e1a013c09701a2004406a80090afa0384000809301be16c400e80050a2e058402c81f1011e05ac6ca402583e2058200ec0d50022002406f857d01c2025c2f7800901261504002801d01d200a4940806b033e00860f0802f0b0d00762f78541012e005c14880e100020a2c02580050037058400cc009012616c402f81f101de178c6ca401797320a4406840158da601a40cb8015002e025c003809b004206e481f810d012e008400480930afa00c40f8806d2162000473c4017812e001c148828b032e008400480930afa01b400081b920fe01fc0f891271cf1005600a80970042001c0048093007e00cc7ed81b923ea41fc00d81f1015a006400b8e31021a01fc05280de802f024c10b80170b8608dc30540198012024c72283432425005e049807f1c7e15f410740158372001c0048093020a47d476e8e1901423b6a003c0170102001c5208029012e00dc2d8801d22a6091c0448072800f001c01b80290029001e003872b0039001e04b841100fa027c003810d03b900561848142801b01bc0a6815500ea0072004c00902c20c2400b800d0192002408085b1026603b406281dd057601c407c85b703ae178c0558fb71b31003603d8009812e0024006810d01290026022809723de01ac06480090362037c00a80d08013025c00c80c916f62de48f7806b00120c5401780c70c7900668f7806b08ee0064004831501920aec17f830100ae03440128231158d009600c8009062a0aec06491ef00d611dc1808057006e2e640688291001a040c0cd80e7004a2e4c05f85e30aea0bc42da8f4d010e3b9a012d1ef03ae02ea00cc09723de01ac0048315001a0324481800b1202027409e8019021611dc8fd82bb225e07140a080e7052216dc03b83ad0316147a004c097001a47bc0358045001224045bc80df08ee06c431e8027004a14540658d01011a02d47bd402584ba0092013c0c9173200ac0d286d31722) (ReplayFast.packedGroup 0 0x400880090afa02bc00880090afa002c00080030022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30017 : (runProg 6 (evenMask 217) (s30017,get4 s30017 0) p30017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h64 h76 h84 h90 h93 h100 h102 h107 h114 h124 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u107 Z3047 107) 121) 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30017 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4132 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z940,Z4990,Z940,Z940⟩,⟨Z2042,Z5628,Z2042,Z2042⟩,⟨(R (R Z2904 u54 54) u64 64),Z7024,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z247,(R Z4422 u100 100),Z247,Z247⟩,⟨Z1182,(R (R Z5134 u84 84) u100 100),Z1182,Z1182⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5818,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3388,Z7204,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z431 65),(R Z4748 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5267 u102 102),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2498,(R Z6784 u4 4),Z2498,Z2498⟩,⟨Z3645,(R Z7578 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4854 u76 76) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1787 u43 43),(R Z5393 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u124 (R u114 Z2703 114) 124),(R Z6868 u4 4),(R u124 (R u114 Z2703 114) 124),(R u124 (R u114 Z2703 114) 124)⟩,⟨Z3830,Z7813,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4207 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z995 u4 4) u28 28),Z5033,(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5667 u100 100),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2939 57),Z7078,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4485 u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1217,(R Z5167 u84 84),Z1217,Z1217⟩,⟨Z2334,(R Z6716 u4 4),Z2334,Z2334⟩,⟨Z3445,Z7299,Z3445,Z3445⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4771 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u93 Z1581 93),Z5303,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2548 121),(R Z6805 u4 4),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,Z7610,Z3677,Z3677⟩⟩,⟨⟨(R u71 Z748 71),(R Z4894 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1840 u4 4),(R (R Z5443 u100 100) u102 102),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R Z2769 u125 125),Z6887,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4252,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R (R Z5073 u84 84) u90 90),Z1088,Z1088⟩,⟨Z2164,(R Z5704 u100 100),Z2164,Z2164⟩,⟨(R (R u124 (R (R Z3120 u122 122) u123 123) 124) u128 128),Z7105,(R (R u124 (R (R Z3120 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3120 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4571,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5201 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2404,(R Z6737 u4 4),Z2404,Z2404⟩,⟨Z3506,Z7409,Z3506,Z3506⟩⟩,⟨⟨Z599,(R (R Z4792 u76 76) u90 90),Z599,Z599⟩,⟨(R u30 Z1609 30),(R (R Z5340 u90 90) u100 100),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2613,(R (R Z6829 u4 4) u28 28),Z2613,Z2613⟩,⟨Z3737,Z7703,Z3737,Z3737⟩⟩,⟨⟨(R Z805 u76 76),(R Z4918 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1931,Z5470,Z1931,Z1931⟩,⟨Z2848,Z6906,Z2848,Z2848⟩,(R Z4000 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4295 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5097 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2226 107),(R Z5743 u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3326,Z7147,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z368 71),Z4695,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1375,Z5244,Z1375,Z1375⟩,⟨Z2451,(R Z6755 u4 4),Z2451,Z2451⟩,⟨Z3572,Z7479,Z3572,Z3572⟩⟩,⟨⟨(R u30 Z666 30),(R Z4830 u76 76),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1689 65),(R (R Z5362 u90 90) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,(R Z6851 u4 4),Z2652,Z2652⟩,⟨Z3786,(R Z7762 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R u65 Z851 65),(R Z4948 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1996 7),(R Z5593 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2869,Z6955,Z2869,Z2869⟩,(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4148 u84 84) u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z956,(R Z4995 u100 100),Z956,Z956⟩,⟨Z2053,Z5635,Z2053,Z2053⟩,⟨Z2910,Z7039,Z2910,Z2910⟩⟩,⟨⟨Z271,Z4439,Z271,Z271⟩,⟨Z1194,(R (R Z5140 u84 84) u102 102),Z1194,Z1194⟩,⟨Z2306,Z5828,Z2306,Z2306⟩,⟨Z3422,Z7227,Z3422,Z3422⟩⟩,⟨⟨Z452,(R (R Z4755 u76 76) u84 84),Z452,Z452⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5273,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2505 u128 128),(R Z6789 u4 4),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3653,(R Z7589 u28 28),Z3653,Z3653⟩⟩,⟨⟨(R u7 Z716 7),(R Z4860 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 Z1805 107),(R Z5399 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6874 u4 4),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3835,Z7830,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4212 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,Z5048,Z1046,Z1046⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5682 u100 100),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2946 57),Z7084,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4504 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1228,(R Z5174 u84 84),Z1228,Z1228⟩,⟨(R Z2344 u125 125),(R Z6720 u4 4),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3469,Z7303,Z3469,Z3469⟩⟩,⟨⟨(R Z518 u43 43),(R Z4776 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1588,Z5309,Z1588,Z1588⟩,⟨(R u114 Z2589 114),(R Z6810 u4 4),(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3692,Z7623,Z3692,Z3692⟩⟩,⟨⟨Z770,(R Z4900 u76 76),Z770,Z770⟩,⟨Z1879,(R Z5449 u100 100),Z1879,Z1879⟩,⟨(R u126 (R u114 Z2803 114) 126),(R Z6891 u28 28),(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4267 u90 90) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1112,(R (R Z5078 u84 84) u90 90),Z1112,Z1112⟩,⟨Z2177,(R Z5712 u102 102),Z2177,Z2177⟩,⟨Z3231,Z7123,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z337 7),Z4624,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,(R Z5210 u100 100),Z1341,Z1341⟩,⟨(R u107 Z2428 107),(R Z6741 u4 4),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3522,Z7422,Z3522,Z3522⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4798 u76 76) u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1637,(R Z5345 u90 90),Z1637,Z1637⟩,⟨Z2632,(R Z6834 u4 4),Z2632,Z2632⟩,⟨Z3753,Z7726,Z3753,Z3753⟩⟩,⟨⟨(R Z809 u76 76),(R Z4925 u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5489,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2854,Z6923,Z2854,Z2854⟩,(R (R Z4006 u76 76) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4303 u90 90),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1148 7),(R Z5117 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u107 Z2236 107) u123 123),(R Z5751 u102 102),(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,⟨Z3337,Z7156,Z3337,Z3337⟩⟩,⟨⟨Z387,Z4727,Z387,Z387⟩,⟨(R Z1389 u123 123),(R Z5250 u100 100),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6760 u4 4),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3579,(R Z7491 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z682,(R Z4835 u76 76),Z682,Z682⟩,⟨(R u65 Z1698 65),(R (R Z5368 u90 90) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u123 123),(R Z6856 u4 4),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3801,Z7774,Z3801,Z3801⟩⟩,⟨⟨Z864,(R Z4954 u100 100),Z864,Z864⟩,⟨(R u71 Z2012 71),(R Z5598 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2875,Z6978,Z2875,Z2875⟩,(R Z4075 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4170 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z967 u84 84),(R Z5001 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5651,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2917,Z7061,Z2917,Z2917⟩⟩,⟨⟨Z294,Z4459,Z294,Z294⟩,⟨Z1200,(R (R Z5147 u84 84) u102 102),Z1200,Z1200⟩,⟨(R (R Z2319 u46 46) u61 61),Z5836,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3428,Z7244,Z3428,Z3428⟩⟩,⟨⟨Z460,(R (R Z4760 u76 76) u84 84),Z460,Z460⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5287,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2521 57),(R Z6795 u4 4),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3661,(R Z7593 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z725 7),(R Z4867 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1821,(R Z5409 u90 90),Z1821,Z1821⟩,⟨Z2748,(R Z6878 u4 4),Z2748,Z2748⟩,⟨Z3854,Z7843,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4226,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1058 93),(R (R Z5062 u84 84) u102 102),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2128 121),(R Z5688 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),Z7091,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4534 u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1232,(R Z5184 u84 84),Z1232,Z1232⟩,⟨(R u126 Z2377 126),(R Z6726 u4 4),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3475,Z7337,Z3475,Z3475⟩⟩,⟨⟨(R Z540 u76 76),(R Z4781 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u93 Z1592 93),(R (R Z5316 u90 90) u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u114 Z2599 114),(R Z6815 u4 4),(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3708,Z7630,Z3708,Z3708⟩⟩,⟨⟨Z777,(R Z4906 u84 84),Z777,Z777⟩,⟨Z1914,(R Z5454 u102 102),Z1914,Z1914⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6895,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4274 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1124 u94 94),(R (R Z5084 u84 84) u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2186 u122 122),(R Z5725 u102 102),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7129 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4647,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1364 u28 28),Z5218,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2434 107),(R Z6745 u4 4),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3547,Z7439,Z3547,Z3547⟩⟩,⟨⟨(R u93 Z635 93),(R Z4803 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5351 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2638,(R (R Z6841 u4 4) u28 28),Z2638,Z2638⟩,⟨Z3758,(R Z7734 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u1 Z817 1),(R Z4937 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1981 7),Z5502,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2858,Z6928,Z2858,Z2858⟩,(R Z4019 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4327 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5123 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R u107 Z2241 107) u123 123),Z5769,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3375,Z7165,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z415 65),(R Z4736 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1393 u123 123),(R Z5255 u100 100),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2481,(R Z6771 u4 4),Z2481,Z2481⟩,⟨Z3618,(R Z7522 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z689,(R (R Z4841 u76 76) u100 100),Z689,Z689⟩,⟨(R u65 Z1704 65),(R Z5374 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2666,(R Z6860 u4 4),Z2666,Z2666⟩,⟨Z3808,Z7787,Z3808,Z3808⟩⟩,⟨⟨(R u114 Z897 114),(R Z4979 u100 100),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u71 Z2019 71),Z5609,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2884,(R Z6993 u28 28),Z2884,Z2884⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4180 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z974,Z5018,Z974,Z974⟩,⟨(R Z2081 u100 100),(R (R Z5658 u100 100) u102 102),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2926 u128 128),Z7073,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4475 u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1206,(R Z5153 u84 84),Z1206,Z1206⟩,⟨Z2325,Z5847,Z2325,Z2325⟩,⟨Z3436,Z7263,Z3436,Z3436⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4765 u76 76) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1574 u29 29),Z5293,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z6801 u4 4),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3671,Z7598,Z3671,Z3671⟩⟩,⟨⟨(R u71 Z740 71),(R Z4884 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1829,(R Z5416 u90 90),Z1829,Z1829⟩,⟨Z2758,(R Z6883 u4 4),Z2758,Z2758⟩,⟨Z3875,Z7848,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4239,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R Z5068 u84 84),Z1076,Z1076⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5698 u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z7099,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4544 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R (R Z5196 u90 90) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2390 126),(R Z6732 u4 4),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3500,Z7365,Z3500,Z3500⟩⟩,⟨⟨Z559,(R (R (R Z4787 u76 76) u90 90) u100 100),Z559,Z559⟩,⟨Z1598,(R Z5322 u90 90),Z1598,Z1598⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z6821 u4 4),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3715,(R Z7647 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z787,(R Z4911 u84 84),Z787,Z787⟩,⟨(R Z1922 u102 102),(R Z5461 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2830,Z6899,Z2830,Z2830⟩,(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4284 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,(R (R Z5090 u84 84) u100 100),Z1129,Z1129⟩,⟨(R u107 Z2219 107),(R Z5733 u102 102),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),Z7140,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4659,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1369,Z5239,Z1369,Z1369⟩,⟨Z2441,(R Z6750 u4 4),Z2441,Z2441⟩,⟨Z3564,(R Z7448 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z653,(R Z4810 u76 76),Z653,Z653⟩,⟨Z1659,(R (R Z5356 u90 90) u100 100),Z1659,Z1659⟩,⟨Z2645,(R (R Z6845 u4 4) u28 28),Z2645,Z2645⟩,⟨Z3762,(R Z7743 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z843 65),(R Z4942 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1990 7),(R (R Z5587 u100 100) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2863,Z6939,Z2863,Z2863⟩,(R Z4035 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4355,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5128 u84 84) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2257,Z5782,Z2257,Z2257⟩,⟨Z3382,Z7169,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z424 65),(R Z4741 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1485 93),(R Z5261 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2487,(R Z6779 u4 4),Z2487,Z2487⟩,⟨Z3635,Z7557,Z3635,Z3635⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4846 u76 76) u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u114 Z1746 114),(R Z5379 u90 90),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2685,(R Z6864 u4 4),Z2685,Z2685⟩,⟨Z3826,Z7794,Z3826,Z3826⟩⟩,⟨⟨Z921,Z4984,Z921,Z921⟩,⟨Z2030,Z5614,Z2030,Z2030⟩,⟨(R (R Z2899 u54 54) u64 64),Z7005,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4142 u84 84) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z942,(R (R Z4991 u100 100) u102 102),Z942,Z942⟩,⟨Z2044,Z5629,Z2044,Z2044⟩,⟨Z2905,Z7026,Z2905,Z2905⟩⟩,⟨⟨Z268,(R Z4427 u102 102),Z268,Z268⟩,⟨Z1184,(R (R Z5135 u84 84) u100 100),Z1184,Z1184⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5819,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3390,(R Z7217 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z440,(R Z4750 u76 76),Z440,Z440⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5269,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2501 u128 128),(R Z6785 u4 4),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3647,Z7583,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4855 u76 76) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,(R Z5394 u90 90),Z1788,Z1788⟩,⟨Z2719,(R Z6869 u4 4),Z2719,Z2719⟩,⟨Z3831,Z7823,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4208 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z996 u4 4) u28 28),Z5035,(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R u121 Z2115 121),(R Z5669 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2940 57),Z7080,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4486 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1222,(R Z5169 u84 84),Z1222,Z1222⟩,⟨Z2336,(R Z6717 u4 4),Z2336,Z2336⟩,⟨Z3446,Z7300,Z3446,Z3446⟩⟩,⟨⟨Z493,(R (R Z4772 u76 76) u100 100),Z493,Z493⟩,⟨(R u93 Z1582 93),Z5304,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2550 121),(R Z6807 u4 4),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3689,Z7613,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z749 71),(R Z4895 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1843 u4 4),(R Z5444 u100 100),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R Z2770 u125 125),Z6888,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4254 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,(R (R Z5075 u84 84) u90 90),Z1103,Z1103⟩,⟨Z2171,(R Z5706 u100 100),Z2171,Z2171⟩,⟨(R u126 Z3207 126),Z7106,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4587,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5204 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2423 u43 43),(R (R Z6738 u4 4) u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3510,Z7412,Z3510,Z3510⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4794 u76 76) u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1614,(R (R Z5341 u90 90) u102 102),Z1614,Z1614⟩,⟨Z2619,(R Z6830 u4 4),Z2619,Z2619⟩,⟨Z3738,Z7714,Z3738,Z3738⟩⟩,⟨⟨(R Z806 u76 76),(R Z4920 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1937,Z5481,Z1937,Z1937⟩,⟨Z2850,Z6911,Z2850,Z2850⟩,(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4298 u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R Z5098 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2228 107),(R Z5744 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3328,Z7148,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z369 71),Z4698,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1378,Z5246,Z1378,Z1378⟩,⟨Z2454,(R Z6756 u4 4),Z2454,Z2454⟩,⟨Z3574,Z7480,Z3574,Z3574⟩⟩,⟨⟨(R Z674 u46 46),(R Z4831 u76 76),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u65 Z1692 65),(R (R Z5363 u90 90) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,(R Z6852 u4 4),Z2655,Z2655⟩,⟨Z3787,Z7769,Z3787,Z3787⟩⟩,⟨⟨(R u65 Z853 65),(R Z4949 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1997 7),(R Z5594 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2872,(R Z6961 u28 28),Z2872,Z2872⟩,(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4150 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z958,(R Z4997 u100 100),Z958,Z958⟩,⟨Z2054,Z5637,Z2054,Z2054⟩,⟨Z2911,Z7044,Z2911,Z2911⟩⟩,⟨⟨Z284,Z4443,Z284,Z284⟩,⟨Z1195,(R (R Z5141 u84 84) u102 102),Z1195,Z1195⟩,⟨Z2310,Z5829,Z2310,Z2310⟩,⟨Z3424,Z7240,Z3424,Z3424⟩⟩,⟨⟨Z453,(R (R (R Z4756 u76 76) u84 84) u100 100),Z453,Z453⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5274,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2506 u128 128),(R Z6791 u4 4),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3654,(R Z7590 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R u7 Z719 7),(R Z4863 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1814 u100 100),(R Z5400 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6875 u4 4),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3837,Z7831,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4222,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1049 u29 29),(R (R Z5057 u84 84) u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5683 u100 100),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7086,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4515 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),(R Z5175 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2345 u125 125),(R (R Z6721 u4 4) u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3470,Z7314,Z3470,Z3470⟩⟩,⟨⟨(R Z519 u43 43),(R Z4777 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1589,Z5311,Z1589,Z1589⟩,⟨(R u114 Z2590 114),(R Z6811 u4 4),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3694,Z7625,Z3694,Z3694⟩⟩,⟨⟨Z771,(R Z4902 u76 76),Z771,Z771⟩,⟨Z1893,(R Z5450 u100 100),Z1893,Z1893⟩,⟨(R u126 Z2807 126),Z6892,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4268 u90 90) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R (R Z5080 u84 84) u90 90),Z1114,Z1114⟩,⟨Z2180,(R Z5713 u102 102),Z2180,Z2180⟩,⟨(R (R Z3232 u61 61) u64 64),Z7124,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4631,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,(R Z5211 u102 102),Z1358,Z1358⟩,⟨Z2430,(R Z6742 u4 4),Z2430,Z2430⟩,⟨Z3524,Z7435,Z3524,Z3524⟩⟩,⟨⟨Z629,(R Z4800 u76 76),Z629,Z629⟩,⟨Z1638,(R Z5347 u90 90),Z1638,Z1638⟩,⟨Z2634,(R Z6835 u4 4),Z2634,Z2634⟩,⟨Z3754,Z7729,Z3754,Z3754⟩⟩,⟨⟨(R Z810 u76 76),Z4927,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5490,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2855,Z6924,Z2855,Z2855⟩,(R (R Z4007 u76 76) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4304 u90 90),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1149 7),(R Z5119 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u107 Z2238 107) u123 123),Z5761,(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,⟨Z3339,Z7158,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4733 u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1390 u123 123),(R Z5251 u100 100),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6762 u4 4),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3610,Z7508,Z3610,Z3610⟩⟩,⟨⟨Z683,(R Z4837 u76 76),Z683,Z683⟩,⟨(R u65 Z1700 65),(R (R Z5369 u90 90) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2663 u123 123),(R Z6857 u4 4),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3803,Z7777,Z3803,Z3803⟩⟩,⟨⟨Z875,Z4956,Z875,Z875⟩,⟨(R u71 Z2013 71),(R Z5600 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2876,Z6986,Z2876,Z2876⟩,(R Z4079 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4177 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z968 u84 84),(R Z5002 u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5653 u100 100) u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2920,Z7064,Z2920,Z2920⟩⟩,⟨⟨(R Z295 u102 102),Z4467,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1201,(R Z5149 u84 84),Z1201,Z1201⟩,⟨(R (R Z2320 u46 46) u61 61),Z5843,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3430,(R Z7248 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z462,(R (R Z4761 u76 76) u84 84),Z462,Z462⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5288,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2522 57),(R (R Z6796 u4 4) u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3663,(R Z7594 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z733 71),(R Z4878 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1823,(R Z5411 u90 90),Z1823,Z1823⟩,⟨Z2749,(R Z6879 u4 4),Z2749,Z2749⟩,⟨Z3861,Z7844,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4227,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1064 93),(R Z5063 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2136,(R Z5689 u100 100),Z2136,Z2136⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7096,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4535 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1233 u84 84),(R Z5187 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u126 Z2380 126),(R Z6727 u4 4),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3489,Z7338,Z3489,Z3489⟩⟩,⟨⟨Z547,(R Z4783 u76 76),Z547,Z547⟩,⟨(R u93 Z1594 93),(R Z5317 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u114 Z2602 114),(R Z6816 u4 4),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3710,Z7631,Z3710,Z3710⟩⟩,⟨⟨Z779,(R Z4908 u84 84),Z779,Z779⟩,⟨(R Z1919 u102 102),(R Z5456 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2825,Z6896,Z2825,Z2825⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4275 u90 90),Z88,Z88⟩,⟨(R Z1126 u94 94),(R (R Z5085 u84 84) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2188 u122 122),(R Z5727 u102 102),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3257,(R Z7130 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z361 71),Z4648,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1365 u28 28),(R Z5235 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2438 107),(R Z6746 u4 4),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3550,Z7440,Z3550,Z3550⟩⟩,⟨⟨(R u93 Z644 93),(R Z4805 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R (R Z5352 u90 90) u100 100) u102 102),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2640,(R (R Z6842 u4 4) u28 28),Z2640,Z2640⟩,⟨Z3759,(R Z7736 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u1 Z823 1),(R Z4939 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1984 7),Z5503,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2859,Z6935,Z2859,Z2859⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4330,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5124 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,Z5771,Z2242,Z2242⟩,⟨Z3376,Z7166,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z418 65),(R Z4738 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u124 Z1427 124),(R Z5257 u100 100),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2482,(R Z6772 u4 4),Z2482,Z2482⟩,⟨Z3619,(R Z7526 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z691,(R (R Z4842 u76 76) u100 100),Z691,Z691⟩,⟨Z1712,(R Z5375 u90 90),Z1712,Z1712⟩,⟨Z2672,(R Z6861 u4 4),Z2672,Z2672⟩,⟨Z3823,Z7789,Z3823,Z3823⟩⟩,⟨⟨(R u114 Z909 114),(R Z4980 u102 102),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u71 Z2021 71),Z5610,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2885,(R Z6995 u28 28),Z2885,Z2885⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4191 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z977,Z5020,Z977,Z977⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5659 u100 100) u102 102),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R Z2928 u128 128),Z7074,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4476 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1207,(R Z5154 u84 84),Z1207,Z1207⟩,⟨Z2326,Z5851,Z2326,Z2326⟩,⟨Z3437,Z7284,Z3437,Z3437⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4767 u76 76) u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1578,Z5294,Z1578,Z1578⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z6802 u4 4),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3672,Z7601,Z3672,Z3672⟩⟩,⟨⟨(R u71 Z742 71),(R Z4885 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1830,(R Z5431 u100 100),Z1830,Z1830⟩,⟨Z2761,Z6884,Z2761,Z2761⟩,⟨Z3880,Z7852,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4243,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,(R Z5069 u84 84),Z1077,Z1077⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5699 u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u124 Z3117 124),Z7100,(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4551 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5197 u90 90) u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u126 Z2393 126),(R Z6733 u4 4),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3501,Z7383,Z3501,Z3501⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R (R (R Z4788 u76 76) u90 90) u102 102),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1604,(R Z5323 u90 90),Z1604,Z1604⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z6822 u4 4),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3727,(R Z7688 u28 28),Z3727,Z3727⟩⟩,⟨⟨Z798,(R Z4913 u84 84),Z798,Z798⟩,⟨Z1923,Z5465,Z1923,Z1923⟩,⟨Z2836,Z6900,Z2836,Z2836⟩,(R Z3989 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4286 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5091 u84 84) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2220 107),(R Z5734 u102 102),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3319,Z7141,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z365 71),Z4662,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1370,Z5240,Z1370,Z1370⟩,⟨Z2443,(R Z6751 u4 4),Z2443,Z2443⟩,⟨Z3568,Z7453,Z3568,Z3568⟩⟩,⟨⟨Z654,(R Z4812 u76 76),Z654,Z654⟩,⟨(R u1 Z1663 1),(R (R Z5358 u90 90) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2646,(R (R Z6846 u4 4) u28 28),Z2646,Z2646⟩,⟨Z3763,(R Z7749 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z845 65),(R Z4944 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1992 7),(R Z5588 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2864,Z6940,Z2864,Z2864⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4358,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5130 u84 84) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2260,Z5783,Z2260,Z2260⟩,⟨Z3384,Z7172,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z427 65),(R Z4744 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1487 93),(R Z5263 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2489,(R Z6780 u4 4),Z2489,Z2489⟩,⟨Z3641,Z7559,Z3641,Z3641⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4848 u76 76) u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u114 Z1758 114),(R Z5381 u90 90),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u114 Z2693 114),(R Z6865 u4 4),(R u114 Z2693 114),(R u114 Z2693 114)⟩,⟨Z3827,Z7808,Z3827,Z3827⟩⟩,⟨⟨Z924,Z4986,Z924,Z924⟩,⟨Z2035,Z5616,Z2035,Z2035⟩,⟨(R (R Z2900 u54 54) u64 64),Z7007,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4143 u84 84) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,(R Z4992 u100 100),Z943,Z943⟩,⟨Z2047,Z5631,Z2047,Z2047⟩,⟨Z2907,Z7027,Z2907,Z2907⟩⟩,⟨⟨Z269,Z4429,Z269,Z269⟩,⟨Z1191,(R (R Z5137 u84 84) u100 100),Z1191,Z1191⟩,⟨(R u124 Z2280 124),Z5820,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3412,Z7225,Z3412,Z3412⟩⟩,⟨⟨Z444,(R (R Z4751 u76 76) u84 84),Z444,Z444⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5270,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2503 u128 128),(R Z6786 u4 4),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3649,Z7584,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4856 u76 76) u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1790 u43 43),(R Z5396 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2735,(R Z6870 u4 4),Z2735,Z2735⟩,⟨Z3832,Z7825,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4210 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z5037,Z1023,Z1023⟩,⟨(R u121 Z2117 121),(R Z5671 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2941 57),Z7082,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4494 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1223,(R Z5171 u84 84),Z1223,Z1223⟩,⟨Z2339,(R Z6718 u4 4),Z2339,Z2339⟩,⟨Z3449,Z7301,Z3449,Z3449⟩⟩,⟨⟨Z514,(R (R Z4773 u76 76) u102 102),Z514,Z514⟩,⟨(R u93 Z1583 93),Z5306,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u121 Z2551 121),(R (R Z6808 u4 4) u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3690,Z7615,Z3690,Z3690⟩⟩,⟨⟨(R u71 Z751 71),(R Z4897 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1844 u4 4),(R Z5446 u100 100),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R Z2771 u125 125),Z6889,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4263 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R (R (R Z5076 u84 84) u90 90) u100 100),Z1105,Z1105⟩,⟨Z2173,(R Z5709 u102 102),Z2173,Z2173⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7107,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z334,Z4588,Z334,Z334⟩,⟨(R u30 Z1305 30),(R Z5205 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2425,(R Z6739 u4 4),Z2425,Z2425⟩,⟨Z3515,(R Z7413 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z621,(R (R Z4795 u76 76) u90 90),Z621,Z621⟩,⟨(R u30 Z1620 30),(R Z5342 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2620,(R Z6831 u4 4),Z2620,Z2620⟩,⟨Z3739,Z7723,Z3739,Z3739⟩⟩,⟨⟨(R Z807 u76 76),(R Z4921 u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5485,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2852,Z6913,Z2852,Z2852⟩,(R (R Z4003 u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4299 u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1143 7),(R Z5099 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2230 107),(R Z5747 u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3333,Z7150,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z370 71),Z4699,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1379,(R (R Z5247 u100 100) u102 102),Z1379,Z1379⟩,⟨Z2463,(R Z6757 u4 4),Z2463,Z2463⟩,⟨Z3575,Z7481,Z3575,Z3575⟩⟩,⟨⟨Z679,(R Z4833 u76 76),Z679,Z679⟩,⟨(R u65 Z1694 65),(R (R Z5365 u90 90) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,(R Z6854 u4 4),Z2658,Z2658⟩,⟨Z3789,Z7771,Z3789,Z3789⟩⟩,⟨⟨(R u65 Z856 65),(R Z4951 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2007 71),(R Z5595 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2873,Z6965,Z2873,Z2873⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4162 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z964 u84 84),(R Z4998 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2055,Z5644,Z2055,Z2055⟩,⟨Z2914,Z7059,Z2914,Z2914⟩⟩,⟨⟨Z287,Z4451,Z287,Z287⟩,⟨Z1197,(R (R Z5143 u84 84) u102 102),Z1197,Z1197⟩,⟨(R (R Z2316 u46 46) u61 61),Z5831,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3425,Z7241,Z3425,Z3425⟩⟩,⟨⟨Z456,(R (R (R Z4757 u76 76) u84 84) u102 102),Z456,Z456⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5276,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2507,(R Z6793 u4 4),Z2507,Z2507⟩,⟨Z3656,(R Z7591 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z722 7),(R Z4864 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,(R Z5402 u90 90),Z1819,Z1819⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6876 u4 4),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3839,Z7833,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4223,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1051 93),(R Z5060 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5684 u100 100),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2961 121),Z7087,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4523 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1230 u84 84),(R Z5177 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2346 u125 125),(R Z6723 u4 4),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3471,(R Z7322 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u107 Z535 107),(R Z4779 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u93 Z1590 93),(R Z5314 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u114 Z2596 114),(R Z6813 u4 4),(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3696,Z7626,Z3696,Z3696⟩⟩,⟨⟨Z774,(R Z4904 u84 84),Z774,Z774⟩,⟨Z1894,(R Z5451 u100 100),Z1894,Z1894⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6893,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4271 u90 90) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1118,(R (R Z5081 u84 84) u90 90),Z1118,Z1118⟩,⟨(R Z2183 u122 122),(R Z5714 u102 102),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7126,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4635,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1362 u28 28),Z5212,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2432 107),(R Z6743 u4 4),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3525,Z7436,Z3525,Z3525⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4801 u76 76) u100 100),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1640,(R Z5348 u90 90),Z1640,Z1640⟩,⟨Z2635,(R Z6837 u4 4),Z2635,Z2635⟩,⟨Z3756,Z7732,Z3756,Z3756⟩⟩,⟨⟨Z811,Z4929,Z811,Z811⟩,⟨(R (R Z1950 u46 46) u54 54),Z5491,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2856,Z6925,Z2856,Z2856⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4311 u90 90),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1158 71),(R Z5120 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u107 Z2239 107) u123 123),Z5763,(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,⟨Z3372,Z7163,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z392 1),(R Z4734 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1391 u123 123),(R Z5253 u100 100),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6764 u4 4),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3611,Z7517,Z3611,Z3611⟩⟩,⟨⟨Z685,(R (R (R Z4838 u76 76) u100 100) u102 102),Z685,Z685⟩,⟨(R u65 Z1701 65),(R (R Z5370 u90 90) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2664 u123 123),(R Z6858 u4 4),(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3805,Z7778,Z3805,Z3805⟩⟩,⟨⟨Z885,Z4958,Z885,Z885⟩,⟨(R u71 Z2016 71),(R Z5601 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2877,Z6988,Z2877,Z2877⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4178 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,Z5016,Z969,Z969⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5655 u100 100) u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2923,Z7068,Z2923,Z2923⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4469 u100 100) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1203,(R Z5150 u84 84),Z1203,Z1203⟩,⟨Z2322,Z5844,Z2322,Z2322⟩,⟨Z3433,(R Z7252 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z473,(R (R Z4763 u76 76) u84 84),Z473,Z473⟩,⟨Z1553,Z5289,Z1553,Z1553⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6798 u4 4),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3665,(R Z7595 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z736 71),(R Z4880 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1824,(R Z5412 u90 90),Z1824,Z1824⟩,⟨Z2755,(R Z6880 u4 4),Z2755,Z2755⟩,⟨Z3866,Z7845,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z35,Z4228,Z35,Z35⟩,⟨(R u93 Z1067 93),(R Z5065 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2140,(R Z5690 u100 100),Z2140,Z2140⟩,⟨(R u57 Z3029 57),(R Z7097 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4539 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1234 u84 84),(R Z5191 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u126 Z2384 126),(R Z6729 u4 4),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3491,Z7340,Z3491,Z3491⟩⟩,⟨⟨Z550,(R (R Z4784 u76 76) u90 90),Z550,Z550⟩,⟨(R u93 Z1595 93),(R Z5319 u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u114 Z2605 114),(R Z6817 u4 4),(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3712,Z7632,Z3712,Z3712⟩⟩,⟨⟨Z780,(R (R Z4909 u84 84) u100 100),Z780,Z780⟩,⟨(R Z1920 u102 102),(R Z5457 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2826,Z6897,Z2826,Z2826⟩,(R (R Z3980 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4276 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5087 u84 84) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 Z2216 107),(R Z5729 u102 102),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z7132 u28 28),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4654,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1366 u28 28),(R Z5236 u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2439 107),(R Z6747 u4 4),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3551,Z7442,Z3551,Z3551⟩⟩,⟨⟨Z647,(R Z4806 u76 76),Z647,Z647⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5353 u90 90) u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2642,(R (R Z6843 u4 4) u28 28),Z2642,Z2642⟩,⟨Z3760,(R Z7737 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4940 u90 90) u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1986 7),Z5505,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2860,Z6937,Z2860,Z2860⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4342,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5126 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2253,Z5779,Z2253,Z2253⟩,⟨Z3378,Z7167,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4739 u76 76) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5258 u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2484,(R Z6774 u4 4),Z2484,Z2484⟩,⟨Z3620,Z7535,Z3620,Z3620⟩⟩,⟨⟨Z693,(R (R Z4844 u76 76) u100 100),Z693,Z693⟩,⟨Z1723,(R Z5377 u90 90),Z1723,Z1723⟩,⟨Z2673,(R Z6862 u4 4),Z2673,Z2673⟩,⟨Z3824,Z7791,Z3824,Z3824⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4981,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),Z5612,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2888,(R Z6996 u28 28),Z2888,Z2888⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4203,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z983,Z5031,Z983,Z983⟩,⟨Z2083,(R Z5664 u100 100),Z2083,Z2083⟩,⟨(R Z2929 u128 128),Z7075,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4483 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1210,(R Z5156 u84 84),Z1210,Z1210⟩,⟨Z2330,(R Z6713 u4 4),Z2330,Z2330⟩,⟨Z3439,Z7295,Z3439,Z3439⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4768 u76 76) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1579 u29 29),Z5295,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u121 Z2544 121),(R Z6803 u4 4),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3674,Z7603,Z3674,Z3674⟩⟩,⟨⟨(R u71 Z745 71),(R Z4886 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1835,Z5433,Z1835,Z1835⟩,⟨(R Z2766 u125 125),Z6885,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4250,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R Z5070 u84 84),Z1079,Z1079⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5701 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u124 (R (R Z3118 u122 122) u123 123) 124) u128 128),Z7102,(R (R u124 (R (R Z3118 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3118 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4559,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),(R Z5198 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2396 u102 102),(R Z6734 u4 4),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3503,Z7398,Z3503,Z3503⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R (R Z4789 u76 76) u90 90),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨Z1606,(R Z5324 u90 90),Z1606,Z1606⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z6824 u4 4),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3733,(R Z7692 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z799,(R Z4914 u84 84),Z799,Z799⟩,⟨Z1925,Z5466,Z1925,Z1925⟩,⟨Z2839,Z6903,Z2839,Z2839⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4288 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5092 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2222 107),(R Z5735 u102 102),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3321,Z7143,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z366 71),Z4663,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1372,Z5242,Z1372,Z1372⟩,⟨(R u107 Z2444 107),(R Z6753 u4 4),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3569,Z7457,Z3569,Z3569⟩⟩,⟨⟨Z657,(R (R Z4826 u76 76) u100 100),Z657,Z657⟩,⟨(R u1 Z1666 1),(R (R Z5359 u90 90) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2649,(R (R Z6847 u4 4) u28 28),Z2649,Z2649⟩,⟨Z3764,(R Z7759 u28 28),Z3764,Z3764⟩⟩,⟨⟨(R u65 Z847 65),(R Z4945 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1993 7),(R Z5590 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2865,Z6941,Z2865,Z2865⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4359,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5131 u84 84) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2264 u43 43),Z5785,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3385,Z7197,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z428 65),(R Z4746 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1490 93),(R Z5264 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2491,(R Z6782 u4 4),Z2491,Z2491⟩,⟨Z3642,Z7563,Z3642,Z3642⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4851 u76 76) u102 102),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5390 u90 90),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u124 (R u114 Z2694 114) 124),(R Z6866 u4 4),(R u124 (R u114 Z2694 114) 124),(R u124 (R u114 Z2694 114) 124)⟩,⟨Z3828,Z7810,Z3828,Z3828⟩⟩,⟨⟨Z926,Z4987,Z926,Z926⟩,⟨Z2036,Z5625,Z2036,Z2036⟩,⟨(R (R Z2902 u54 54) u64 64),Z7022,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4144 u84 84) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z954,(R Z4994 u100 100),Z954,Z954⟩,⟨Z2052,Z5633,Z2052,Z2052⟩,⟨Z2908,Z7029,Z2908,Z2908⟩⟩,⟨⟨Z270,Z4432,Z270,Z270⟩,⟨Z1193,(R (R Z5138 u84 84) u102 102),Z1193,Z1193⟩,⟨Z2295,Z5822,Z2295,Z2295⟩,⟨Z3415,Z7226,Z3415,Z3415⟩⟩,⟨⟨Z450,(R (R (R Z4752 u76 76) u84 84) u90 90),Z450,Z450⟩,⟨(R (R u93 Z1499 93) u125 125),Z5272,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2504 u128 128),(R Z6788 u4 4),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3651,(R Z7588 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4858 u76 76) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1791 u43 43),(R Z5398 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6872 u4 4),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3833,Z7826,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4211 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1044 u29 29),Z5039,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 Z2119 121),(R Z5680 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2945 57),Z7083,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4495 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1224,(R Z5173 u84 84),Z1224,Z1224⟩,⟨(R Z2342 u125 125),(R Z6719 u4 4),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3454,Z7302,Z3454,Z3454⟩⟩,⟨⟨(R Z515 u43 43),(R Z4774 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1586,Z5307,Z1586,Z1586⟩,⟨(R u114 Z2587 114),(R Z6809 u4 4),(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3691,Z7621,Z3691,Z3691⟩⟩,⟨⟨Z758,(R Z4898 u76 76),Z758,Z758⟩,⟨Z1871,(R Z5447 u100 100),Z1871,Z1871⟩,⟨(R u126 Z2800 126),Z6890,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4266 u90 90) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,(R (R (R Z5077 u84 84) u90 90) u102 102),Z1108,Z1108⟩,⟨Z2175,(R Z5710 u102 102),Z2175,Z2175⟩,⟨Z3211,Z7119,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z336 7),Z4623,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5207 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2426 u43 43),(R Z6740 u4 4),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3519,Z7421,Z3519,Z3519⟩⟩,⟨⟨(R Z623 u29 29),(R (R Z4796 u76 76) u90 90),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5344 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2623,(R Z6832 u4 4),Z2623,Z2623⟩,⟨Z3750,Z7725,Z3750,Z3750⟩⟩,⟨⟨Z808,Z4924,Z808,Z808⟩,⟨(R Z1946 u46 46),Z5487,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2853,Z6920,Z2853,Z2853⟩,(R (R Z4004 u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4300 u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1146 7),(R (R Z5115 u84 84) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2233 107),(R Z5749 u102 102),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3335,Z7153,Z3335,Z3335⟩⟩,⟨⟨Z386,Z4707,Z386,Z386⟩,⟨Z1384,(R Z5248 u100 100),Z1384,Z1384⟩,⟨Z2472,(R Z6759 u4 4),Z2472,Z2472⟩,⟨Z3577,Z7488,Z3577,Z3577⟩⟩,⟨⟨Z680,(R Z4834 u76 76),Z680,Z680⟩,⟨(R u65 Z1695 65),(R (R Z5366 u90 90) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u123 123),(R Z6855 u4 4),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3792,Z7772,Z3792,Z3792⟩⟩,⟨⟨Z859,Z4953,Z859,Z859⟩,⟨(R u71 Z2010 71),(R Z5597 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2874,Z6976,Z2874,Z2874⟩,(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4164 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z966 u84 84),(R Z4999 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2076,Z5647,Z2076,Z2076⟩,⟨Z2916,Z7060,Z2916,Z2916⟩⟩,⟨⟨Z290,Z4455,Z290,Z290⟩,⟨Z1198,(R (R Z5145 u84 84) u102 102),Z1198,Z1198⟩,⟨(R (R Z2318 u46 46) u61 61),Z5834,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3427,Z7243,Z3427,Z3427⟩⟩,⟨⟨Z459,(R (R Z4758 u76 76) u84 84),Z459,Z459⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5285,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2518 57),(R Z6794 u4 4),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3658,(R Z7592 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u7 Z723 7),(R Z4865 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,(R Z5408 u90 90),Z1820,Z1820⟩,⟨(R Z2745 u61 61),(R Z6877 u4 4),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3840,Z7834,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4224,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1054 93),(R (R Z5061 u84 84) u100 100),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2126 121),(R Z5686 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),Z7090,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4528 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1231 u84 84),(R Z5183 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2347 u125 125),(R Z6724 u4 4),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3472,Z7326,Z3472,Z3472⟩⟩,⟨⟨(R u107 Z538 107),(R Z4780 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u93 Z1591 93),(R (R Z5315 u90 90) u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u114 Z2598 114),(R Z6814 u4 4),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3707,Z7629,Z3707,Z3707⟩⟩,⟨⟨Z775,(R (R Z4905 u84 84) u90 90),Z775,Z775⟩,⟨Z1897,(R Z5453 u100 100),Z1897,Z1897⟩,⟨(R u126 Z2813 126),Z6894,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4272 u90 90) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1123 u94 94),(R (R Z5083 u84 84) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2185 u122 122),(R Z5716 u102 102),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7128 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4639,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1363 u28 28),Z5215,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2433 107),(R Z6744 u4 4),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3545,Z7437,Z3545,Z3545⟩⟩,⟨⟨Z632,(R (R Z4802 u76 76) u102 102),Z632,Z632⟩,⟨Z1649,(R Z5349 u90 90),Z1649,Z1649⟩,⟨Z2637,(R (R Z6840 u4 4) u28 28),Z2637,Z2637⟩,⟨Z3757,(R Z7733 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u1 Z814 1),Z4934,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1977,Z5500,Z1977,Z1977⟩,⟨Z2857,Z6926,Z2857,Z2857⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4322 u100 100),Z194,Z194⟩,⟨(R u71 Z1161 71),(R Z5122 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u107 Z2240 107) u123 123),Z5767,(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,⟨Z3373,Z7164,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4735 u76 76) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1392 u123 123),(R Z5254 u100 100),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6769 u4 4) u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3613,Z7518,Z3613,Z3613⟩⟩,⟨⟨Z687,(R (R Z4839 u76 76) u100 100),Z687,Z687⟩,⟨(R u65 Z1703 65),(R (R Z5372 u90 90) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2665 u123 123),(R Z6859 u4 4),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3806,Z7780,Z3806,Z3806⟩⟩,⟨⟨(R Z887 u50 50),Z4959,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u71 Z2018 71),(R Z5605 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2878,(R Z6992 u28 28),Z2878,Z2878⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4179 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z971,Z5017,Z971,Z971⟩,⟨(R Z2080 u102 102),(R (R Z5656 u100 100) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z2925 u128 128),(R Z7072 u28 28),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4474 u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1205,(R Z5152 u84 84),Z1205,Z1205⟩,⟨Z2323,Z5846,Z2323,Z2323⟩,⟨Z3434,Z7261,Z3434,Z3434⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4764 u76 76) u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1560,Z5291,Z1560,Z1560⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z6799 u4 4),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3666,(R Z7596 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z739 71),(R Z4882 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1826,(R Z5414 u90 90),Z1826,Z1826⟩,⟨Z2757,(R Z6881 u4 4),Z2757,Z2757⟩,⟨Z3868,Z7846,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4235,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1072,(R Z5066 u84 84),Z1072,Z1072⟩,⟨Z2151,(R Z5692 u100 100),Z2151,Z2151⟩,⟨(R u57 Z3031 57),Z7098,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4543 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,(R Z5195 u90 90),Z1235,Z1235⟩,⟨(R u126 Z2386 126),(R Z6731 u4 4),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,Z7347,Z3498,Z3498⟩⟩,⟨⟨Z553,(R (R Z4786 u76 76) u90 90),Z553,Z553⟩,⟨Z1597,(R Z5320 u90 90),Z1597,Z1597⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z6818 u4 4),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3713,Z7639,Z3713,Z3713⟩⟩,⟨⟨Z782,(R (R Z4910 u84 84) u102 102),Z782,Z782⟩,⟨(R Z1921 u102 102),(R Z5460 u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2827,Z6898,Z2827,Z2827⟩,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4283 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5089 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u107 Z2217 107),(R Z5731 u102 102),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z7137,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4655,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1368,Z5237,Z1368,Z1368⟩,⟨(R u107 Z2440 107),(R Z6749 u4 4),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3563,(R Z7444 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z652,(R Z4808 u76 76),Z652,Z652⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5355 u90 90) u100 100),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2643,(R (R Z6844 u4 4) u28 28),Z2643,Z2643⟩,⟨Z3761,(R Z7742 u28 28),Z3761,Z3761⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4941 u90 90) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1987 7),Z5507,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2862,Z6938,Z2862,Z2862⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4343,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5127 u84 84) u100 100) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2255,Z5780,Z2255,Z2255⟩,⟨Z3380,Z7168,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4740 u76 76) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1484 93),(R Z5260 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2485,(R Z6777 u4 4),Z2485,Z2485⟩,⟨Z3633,Z7537,Z3633,Z3633⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4845 u76 76) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1734,(R Z5378 u90 90),Z1734,Z1734⟩,⟨Z2676,(R Z6863 u4 4),Z2676,Z2676⟩,⟨Z3825,Z7792,Z3825,Z3825⟩⟩,⟨⟨Z917,Z4983,Z917,Z917⟩,⟨(R u71 Z2023 71),Z5613,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2897,Z7003,Z2897,Z2897⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4206 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z992 u28 28),Z5032,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u57 Z2089 57),(R Z5665 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2930 u128 128),Z7077,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4484 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1212,(R Z5165 u84 84),Z1212,Z1212⟩,⟨Z2332,(R Z6715 u4 4),Z2332,Z2332⟩,⟨Z3441,Z7298,Z3441,Z3441⟩⟩,⟨⟨(R Z491 u90 90),(R Z4769 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 Z1580 93),Z5297,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u121 Z2547 121),(R Z6804 u4 4),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3675,Z7607,Z3675,Z3675⟩⟩,⟨⟨(R u71 Z746 71),(R Z4888 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1839,Z5435,Z1839,Z1839⟩,⟨(R Z2767 u125 125),Z6886,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4251,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R Z5072 u84 84),Z1082,Z1082⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5702 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u124 (R (R Z3119 u122 122) u123 123) 124) u128 128),Z7103,(R (R u124 (R (R Z3119 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3119 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4562,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),(R Z5200 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2401,(R Z6735 u4 4),Z2401,Z2401⟩,⟨Z3505,Z7400,Z3505,Z3505⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R Z4791 u76 76) u90 90),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R u30 Z1608 30),(R Z5326 u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z6825 u4 4),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3735,Z7701,Z3735,Z3735⟩⟩,⟨⟨Z800,(R Z4916 u84 84),Z800,Z800⟩,⟨Z1928,Z5468,Z1928,Z1928⟩,⟨Z2843,Z6905,Z2843,Z2843⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4294 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5095 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2224 107),(R Z5737 u102 102),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3323,Z7146,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z367 71),Z4671,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1373,Z5243,Z1373,Z1373⟩,⟨(R u107 Z2446 107),(R (R Z6754 u4 4) u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3570,Z7459,Z3570,Z3570⟩⟩,⟨⟨Z663,(R Z4828 u76 76),Z663,Z663⟩,⟨(R u1 Z1672 1),(R (R Z5360 u90 90) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,(R Z6849 u4 4),Z2651,Z2651⟩,⟨Z3784,(R Z7760 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u65 Z849 65),(R Z4947 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1995 7),(R Z5591 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2866,Z6942,Z2866,Z2866⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4360,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5133 u84 84) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2269 107),Z5787,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3386,Z7203,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z430 65),(R Z4747 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5265 u102 102),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2495,(R (R Z6783 u4 4) u28 28),Z2495,Z2495⟩,⟨Z3644,(R Z7568 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4852 u76 76) u102 102),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1765,(R Z5392 u90 90),Z1765,Z1765⟩,⟨(R u124 Z2697 124),(R Z6867 u4 4),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3829,Z7811,Z3829,Z3829⟩⟩,⟨⟨Z938,Z4988,Z938,Z938⟩,⟨Z2041,Z5627,Z2041,Z2041⟩,⟨(R Z2903 u64 64),Z7023,(R Z2903 u64 64),(R Z2903 u64 64)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30017 ok30017)
