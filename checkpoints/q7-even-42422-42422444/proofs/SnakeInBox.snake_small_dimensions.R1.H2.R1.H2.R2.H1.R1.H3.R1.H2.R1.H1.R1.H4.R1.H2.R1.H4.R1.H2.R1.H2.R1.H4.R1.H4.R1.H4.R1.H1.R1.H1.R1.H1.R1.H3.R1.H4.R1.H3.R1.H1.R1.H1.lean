import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s35399 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94568469331996) (lf 155653) (lf 155653)) (node (lf 1053937981860438178) (lf 1103464381204840456) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14698569923) (lf 8191210142822503530532) (lf 14698569923) (lf 14698569923)) (lf 9372026984762366017742)) (node (node (lf 1187857) (lf 139650191573046) (lf 1187857) (lf 1187857)) (node (lf 8855301943827497320592) (lf 134702925594656) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136904298930389) (lf 1071975470918910040) (lf 136904298930389) (lf 136904298930389)) (lf 9372063017957162926262)) (node (node (lf 10134659209) (lf 136355548954736) (lf 10134659209) (lf 10134659209)) (node (lf 140200686117039) (lf 8781397851398063046664) (lf 140200686117039) (lf 140200686117039)) (lf 9371950412022486253726) (lf 3277079)) (node (node (lf 12819095703) (lf 136353669906516) (lf 12819095703) (lf 12819095703)) (node (lf 7181393995) (lf 747678904554356756) (lf 7181393995) (lf 7181393995)) (lf 16175128805) (lf 3178841))) (node (node (node (lf 1409359877) (lf 105563585773596) (lf 1409359877) (lf 1409359877)) (node (lf 97318390243469) (lf 1103464381473275916) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406036) (lf 972878685722574886) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16175194321)) (node (node (lf 14027202705) (lf 1867876) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578646) (lf 1103489671985922086) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066907) (lf 8781650087062056714310) (lf 122610245066907) (lf 122610245066907)) (lf 1720444884563640382)) (node (node (lf 1269787) (lf 8265105215404137693238) (lf 1269787) (lf 1269787)) (node (lf 106115624272048) (lf 5682263784414951669772) (lf 106115624272048) (lf 106115624272048)) (lf 123709958062288) (lf 3227943)) (node (node (lf 11476967587) (lf 131956697071716) (lf 11476967587) (lf 11476967587)) (node (lf 182524299477004) (lf 8781587010278994346006) (lf 182524299477004) (lf 182524299477004)) (lf 1630361895557480490) (lf 3490145))) (node (node (node (lf 13221666949) (lf 123156845821996) (lf 13221666949) (lf 13221666949)) (node (lf 7449468971) (lf 1103475377126588436) (lf 7449468971) (lf 7449468971)) (node (lf 119311441748119) (lf 855785096081817648) (lf 119311441748119) (lf 119311441748119)) (lf 2007251)) (node (node (lf 14161207443) (lf 123159664394326) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1103496270666399806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53332690034775) (lf 3227907)) (node (node (lf 18143888236557) (lf 8855491097756464660534) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 6125012663782550487052) (lf 15235342531) (lf 15235342531)) (lf 1876069) (lf 3277119)) (node (node (lf 125355399856260) (lf 8855401042256591503444) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893198023) (lf 101166210138144) (lf 13893198023) (lf 13893198023)) (lf 16175177957) (lf 3162479))) (node (node (node (lf 94568470151309) (lf 139649520484396) (lf 94568470151309) (lf 94568470151309)) (node (lf 62126769446959) (lf 1103490770423824406) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076770979996205891734) (lf 972881985465417790) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8121147447)) (node (node (lf 47830836371475) (lf 128657893703776) (lf 47830836371475) (lf 47830836371475)) (node (lf 12752076954) (lf 666607513789169672) (lf 12752076954) (lf 12752076954)) (lf 140202833862871) (lf 3244301)) (node (node (lf 990878240020267148) (lf 8043735284817523802176) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026937276495052932) (lf 855785093665898508) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13208400242012121219142) (lf 3440973)) (node (node (lf 3288653833) (lf 9150639020528540401750) (lf 3288653833) (lf 3288653833)) (node (lf 1080987069898670224) (lf 1071965570347876384) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 110621361578709332299202606) (lf 3375481)))) (node (node (node (node (lf 548883) (lf 1277980) (lf 548883) (lf 548883)) (node (lf 26941055131661) (lf 1103473177297993736) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972254741) (lf 8781541981979301953572) (lf 48933972254741) (lf 48933972254741)) (lf 9372026984762097385646)) (node (node (lf 5435957261) (lf 119859653066816) (lf 5435957261) (lf 5435957261)) (node (lf 3691405347) (lf 134704670638112) (lf 3691405347) (lf 3691405347)) (node (lf 1117015867454570708) (lf 8191246185913173721150) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 206716307161176)) (node (node (lf 14563860617) (lf 116560447045686) (lf 14563860617) (lf 14563860617)) (node (lf 17114325175) (lf 972878683709308936) (lf 17114325175) (lf 17114325175)) (lf 53332689952801) (lf 3195163)) (node (node (lf 53330676293663) (lf 125358687682646) (lf 53330676293663) (lf 53330676293663)) (node (lf 119860593516738) (lf 7010501419716539875348) (lf 119860593516738) (lf 119860593516738)) (lf 136355549855972) (lf 3391835))) (node (node (node (lf 2483134469) (lf 8412697168098940895260) (lf 2483134469) (lf 2483134469)) (node (lf 792728653582860428) (lf 1103473177566429196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1761367) (lf 8191210143922015158310) (lf 1761367) (lf 1761367)) (lf 16175177905)) (node (node (lf 1812111379) (lf 2031736) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 1103512761730449446) (lf 105015777091751) (lf 105015777091751)) (lf 999920078253867162) (lf 140204310388959)) (node (node (lf 1270064574955216914) (lf 8265123229802647207990) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 1597507) (lf 6272559594774731063308) (lf 1597507) (lf 1597507)) (lf 7181475939) (lf 3162411)) (node (node (lf 12013854883) (lf 136354877866086) (lf 12013854883) (lf 12013854883)) (node (lf 6376005711) (lf 891797393312579610) (lf 6376005711) (lf 6376005711)) (lf 130307900137643) (lf 3424613))) (node (node (node (lf 145136608681988) (lf 131952938975276) (lf 145136608681988) (lf 145136608681988)) (node (lf 11879702699) (lf 1103492969312894996) (lf 11879702699) (lf 11879702699)) (node (lf 135804250415303) (lf 999900284157935664) (lf 135804250415303) (lf 135804250415303)) (lf 2023603)) (node (node (lf 1220629) (lf 131955757547606) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 1103512763743715396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 69825364451415) (lf 3350935)) (node (node (lf 1946378253) (lf 9372062982216054931510) (lf 1946378253) (lf 1946378253)) (node (lf 1613893) (lf 738667307118886924) (lf 1613893) (lf 1613893)) (lf 195719848296484) (lf 3162439)) (node (node (lf 3691372583) (lf 9150566961834990714964) (lf 3691372583) (lf 3691372583)) (node (lf 16040714439) (lf 1071947978161569824) (lf 16040714439) (lf 16040714439)) (lf 1957999) (lf 3342703))) (node (node (node (lf 647185) (lf 8634040091381441675308) (lf 647185) (lf 647185)) (node (lf 7583834161) (lf 134700509429786) (lf 7583834161) (lf 7583834161)) (node (lf 53332287348821) (lf 972885284000301124) (lf 53332287348821) (lf 53332287348821)) (lf 7986798679)) (node (node (lf 1252047979033059346) (lf 126459138850916) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 368669) (lf 693629111553441800) (lf 368669) (lf 368669)) (lf 122610245099727) (lf 3211535)) (node (node (lf 2214846487) (lf 8043744292016778559552) (lf 2214846487) (lf 2214846487)) (node (lf 1468229558850871362) (lf 936849886958714892) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 15504007367) (lf 3244369)) (node (node (lf 1342097980676988962) (lf 9150621008329054142554) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 5839167571) (lf 7969741127546529169444) (lf 5839167571) (lf 5839167571)) (lf 132507192090831) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 123155772080156) (lf 1335429) (lf 1335429)) (node (lf 3288703013) (lf 1103489669972656136) (lf 3288703013) (lf 3288703013)) (node (lf 1531270608053633044) (lf 828759099599880230) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 202317723713616)) (node (node (lf 3288604689) (lf 128655746220096) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 134702523777060) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275482) (lf 8191246189211708604484) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 1121531563521802424)) (node (node (lf 14564139157) (lf 136351656640566) (lf 14564139157) (lf 14564139157)) (node (lf 140200551833759) (lf 7305793433487435923464) (lf 140200551833759) (lf 140200551833759)) (lf 1585320401054597152) (lf 3326235)) (node (node (lf 87046201075363972919820304) (lf 123159932829786) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1053962173398212802) (lf 7674755343157132083220) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16644964582) (lf 3162463))) (node (node (node (lf 9463472261) (lf 9371972895929856196636) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693858444) (lf 1103496267310956556) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 47834326425623) (lf 7674737338654227218470) (lf 47834326425623) (lf 47834326425623)) (lf 974947)) (node (node (lf 5570224147) (lf 123159530176596) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669479) (lf 1103512761998884906) (lf 135802102669479) (lf 135802102669479)) (lf 15101305051) (lf 140204243271902)) (node (node (lf 120407060603027) (lf 8855419040162426601526) (lf 120407060603027) (lf 120407060603027)) (node (lf 5570617411) (lf 7231790286609372577804) (lf 5570617411) (lf 5570617411)) (lf 15369789635) (lf 3326251)) (node (node (lf 8338730055520019054755) (lf 139653681234026) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731147) (lf 828759098794573850) (lf 7449731147) (lf 7449731147)) (lf 1071986469458690250) (lf 3408231))) (node (node (node (lf 3020136461) (lf 8043600165833586163756) (lf 3020136461) (lf 3020136461)) (node (lf 11745452199) (lf 134700240994326) (lf 11745452199) (lf 11745452199)) (node (lf 122609976631447) (lf 7674737344151785357360) (lf 122609976631447) (lf 122609976631447)) (lf 1108019663920054450)) (node (node (lf 14295408787) (lf 125358956118106) (lf 14295408787) (lf 14295408787)) (node (lf 16711688377) (lf 1103500669920936016) (lf 16711688377) (lf 16711688377)) (lf 105784551419033653416149022) (lf 3383707)) (node (node (lf 1946329101) (lf 123158187999296) (lf 1946329101) (lf 1946329101)) (node (lf 55531042021381) (lf 936825693675978764) (lf 55531042021381) (lf 55531042021381)) (lf 15906676901) (lf 3293511)) (node (node (lf 127005875298467) (lf 8855491114249139077204) (lf 127005875298467) (lf 127005875298467)) (node (lf 62128917192783) (lf 936845484885409824) (lf 62128917192783) (lf 62128917192783)) (lf 69826572574823) (lf 3457393))) (node (node (node (lf 1216014783430770704) (lf 116560447045686) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 132504104607919) (lf 134702523695130) (lf 132504104607919) (lf 132504104607919)) (node (lf 1549291054346977364) (lf 999907981276201030) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 16712130775)) (node (node (lf 12282159251) (lf 139653278580836) (lf 12282159251) (lf 12282159251)) (node (lf 11732417495893667069982) (lf 101164196823048) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 140202699612319) (lf 3326223)) (node (node (lf 4228112411) (lf 9150566950839874437184) (lf 4228112411) (lf 4228112411)) (node (lf 118211393151171) (lf 8191327223218675843084) (lf 118211393151171) (lf 118211393151171)) (lf 16040911015) (lf 3375445)) (node (node (lf 11745468587) (lf 9150639026026098540640) (lf 11745468587) (lf 11745468587)) (node (lf 6107586579) (lf 855785095276511268) (lf 6107586579) (lf 6107586579)) (lf 140203907735727) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 131951865233436) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 1103500665089097736) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510599237829) (lf 882806693175001126) (lf 121510599237829) (lf 121510599237829)) (lf 202317723467824)) (node (node (lf 11879456909) (lf 1736788) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 1103500666968145956) (lf 1499191) (lf 1499191)) (node (lf 122610379350171) (lf 7674755370644922777670) (lf 122610379350171) (lf 122610379350171)) (lf 16376496348)) (node (node (lf 118759605059732) (lf 8486457137089800208438) (lf 118759605059732) (lf 118759605059732)) (node (lf 35738356162593) (lf 8191327221019652587528) (lf 35738356162593) (lf 35738356162593)) (lf 123709890961617) (lf 3277089)) (node (node (lf 2885984291) (lf 126458870415456) (lf 2885984291) (lf 2885984291)) (node (lf 5436383245) (lf 8781388851895389683734) (lf 5436383245) (lf 5436383245)) (lf 61030076604459) (lf 3318163))) (node (node (node (lf 10000375941) (lf 1409068) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 1103466581033435156) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151126) (lf 8781623047872106397734) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 679987)) (node (node (lf 12013707411) (lf 131955623329876) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 134704134553680) (lf 100617327796375) (lf 100617327796375)) (lf 15101304989) (lf 1148553160883421374)) (node (node (lf 14698111123) (lf 9150593966940080570422) (lf 14698111123) (lf 14698111123)) (node (lf 14161584323) (lf 7969660049559096819724) (lf 14161584323) (lf 14161584323)) (lf 15504007331) (lf 3424567)) (node (node (lf 125905692565637) (lf 8043744303011894837332) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448523) (lf 747687700647411744) (lf 14027448523) (lf 14027448523)) (lf 1071985919098699946) (lf 3391851))) (node (node (node (lf 95118293049477) (lf 116559775957036) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 1103478675795738646) (lf 16040452263) (lf 16040452263)) (node (lf 135804653068439) (lf 8191327243009885143088) (lf 135804653068439) (lf 135804653068439)) (lf 2023543)) (node (node (lf 14295408773) (lf 136354072559706) (lf 14295408773) (lf 14295408773)) (node (lf 12819194011) (lf 5682227753418909384712) (lf 12819194011) (lf 12819194011)) (lf 123710025195727) (lf 3260681)) (node (node (lf 121506572181645) (lf 131954281152576) (lf 121506572181645) (lf 121506572181645)) (node (lf 125358554259650) (lf 828753600296828940) (lf 125358554259650) (lf 125358554259650)) (lf 1892455) (lf 3244363)) (node (node (lf 126456052433063) (lf 8634085150467459645526) (lf 126456052433063) (lf 126456052433063)) (node (lf 132506252353681) (lf 891820483057057824) (lf 132506252353681) (lf 132506252353681)) (lf 61030076833839) (lf 3391859))) (node (node (node (lf 1433759) (lf 125356540198966) (lf 1433759) (lf 1433759)) (node (lf 132504104607889) (lf 134701180551200) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564384981) (lf 1071967774337515594) (lf 14564384981) (lf 14564384981)) (lf 17114783927)) (node (node (lf 14429905047) (lf 139653412798566) (lf 14429905047) (lf 14429905047)) (node (lf 12953575599) (lf 828752500516749320) (lf 12953575599) (lf 12953575599)) (lf 8265145767599913156766) (lf 3277077)) (node (node (lf 6375858207) (lf 125358553464916) (lf 6375858207) (lf 6375858207)) (node (lf 126458200121538) (lf 828747003763834900) (lf 126458200121538) (lf 126458200121538)) (lf 131407143526567) (lf 3490133)) (node (node (lf 15772000427) (lf 9372063008604333998182) (lf 15772000427) (lf 15772000427)) (node (lf 14295916691) (lf 972878685588357156) (lf 14295916691) (lf 14295916691)) (lf 140203773485263) (lf 3408255))))) (node (node (node (node (node (lf 286725) (lf 9150359765465805717532) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 1103466580228128776) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 8191237164420267802660) (lf 14698569875) (lf 14698569875)) (lf 9372026984762366017710)) (node (node (lf 1140957193) (lf 1572928) (lf 1140957193) (lf 1140957193)) (node (lf 1080969475564880016) (lf 134703328296992) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15101272277) (lf 7305793463174249873470) (lf 15101272277) (lf 15101272277)) (lf 2039929)) (node (node (lf 12416376981) (lf 139654083887216) (lf 12416376981) (lf 12416376981)) (node (lf 140200686117023) (lf 828759097586614280) (lf 140200686117023) (lf 140200686117023)) (lf 1843297) (lf 3293463)) (node (node (lf 14966579351) (lf 139652204838996) (lf 14966579351) (lf 14966579351)) (node (lf 12175328519692063694914) (lf 101165002129428) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16711999717) (lf 3227993))) (node (node (node (lf 2483101701) (lf 9150449837458353291292) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577765) (lf 1103466580496564236) (lf 130304007577765) (lf 130304007577765)) (node (lf 9002984002601856041108) (lf 999900283486847014) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16175194289)) (node (node (lf 936845489248239752) (lf 1884262) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11437512784544503480342) (lf 1103492970520854566) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610245001371) (lf 8191291228506517274698) (lf 122610245001371) (lf 122610245001371)) (lf 1720444884563509310)) (node (node (lf 1270031589472165906) (lf 8412679167994082541622) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12953567416) (lf 666609712812425228) (lf 12953567416) (lf 12953567416)) (lf 123709823844560) (lf 3260711)) (node (node (lf 12013838499) (lf 136354743648356) (lf 12013838499) (lf 12013838499)) (node (lf 1695823) (lf 738675003700281370) (lf 1695823) (lf 1695823)) (lf 13355938164155175485482) (lf 3514795))) (node (node (node (lf 13221798021) (lf 125355869110316) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 134702523645972) (lf 4228243495) (lf 4228243495)) (node (lf 122610110881991) (lf 909828291610361904) (lf 122610110881991) (lf 122610110881991)) (lf 2007219)) (node (node (lf 12013756563) (lf 125358687682646) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1103500668712976446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 69825498701915) (lf 3260675)) (node (node (lf 2214830107) (lf 9150639002936354357302) (lf 2214830107) (lf 2214830107)) (node (lf 14161633475) (lf 828747003226963980) (lf 14161633475) (lf 14161633475)) (lf 195719848542276) (lf 3309887)) (node (node (lf 1026915284114751620) (lf 9150548947436481200212) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972619) (lf 891803990382395424) (lf 14966972619) (lf 14966972619)) (lf 16175177901) (lf 3244399))) (node (node (node (lf 94568470126724) (lf 7896161321232462676012) (lf 94568470126724) (lf 94568470126724)) (node (lf 4362477613) (lf 1103496267982045206) (lf 4362477613) (lf 4362477613)) (node (lf 9076798002144061472918) (lf 891820490707484740) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8523800679)) (node (node (lf 47832446984211) (lf 131956428636256) (lf 47832446984211) (lf 47832446984211)) (node (lf 11946770586) (lf 7010429355525432049672) (lf 11946770586) (lf 11946770586)) (lf 123710025162911) (lf 3260685)) (node (node (lf 120956816359564) (lf 8265096213702441074752) (lf 120956816359564) (lf 120956816359564)) (node (lf 125358554259588) (lf 882806691430170636) (lf 125358554259588) (lf 125358554259588)) (lf 13208400242012121219110) (lf 3457357)) (node (node (lf 3288637449) (lf 9372062999808240975958) (lf 3288637449) (lf 3288637449)) (node (lf 1080987069898670224) (lf 1071971067906097184) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 110621361574202983892762670) (lf 3408249)))) (node (node (node (node (lf 548899) (lf 116558702215196) (lf 548899) (lf 548899)) (node (lf 3020251173) (lf 1103475376321282056) (lf 3020251173) (lf 3020251173)) (node (lf 1531272257522516036) (lf 8191327236412815376420) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 9372022478413690945710)) (node (node (lf 2214731785) (lf 123158187999296) (lf 2214731785) (lf 2214731785)) (node (lf 3691405331) (lf 134705073340448) (lf 3691405331) (lf 3691405331)) (node (lf 1794139) (lf 8781541996272953114686) (lf 1794139) (lf 1794139)) (lf 25233924184)) (node (node (lf 14564139159) (lf 119858981978166) (lf 14564139159) (lf 14564139159)) (node (lf 17114325167) (lf 999900281473581064) (lf 17114325167) (lf 17114325167)) (lf 53332287299617) (lf 3244315)) (node (node (lf 53330676293661) (lf 128657222615126) (lf 53330676293661) (lf 53330676293661)) (node (lf 128656686538946) (lf 828753600833699860) (lf 128656686538946) (lf 128656686538946)) (lf 136355549855972) (lf 3440987))) (node (node (node (lf 4630618117) (lf 9150566931048665137180) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693907620) (lf 134702523580428) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232775721031) (lf 7305793449980110340134) (lf 52232775721031) (lf 52232775721031)) (lf 132507057660081)) (node (node (lf 3422724115) (lf 2080894) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091735) (lf 134702523826218) (lf 105015777091735) (lf 105015777091735)) (lf 999920078253801626) (lf 140204310388927)) (node (node (lf 10671595675) (lf 8412697182392592056374) (lf 10671595675) (lf 10671595675)) (node (lf 4765294659) (lf 6493920523659648335884) (lf 4765294659) (lf 4765294659)) (lf 7181492323) (lf 3195179)) (node (node (lf 15235080355) (lf 139653412798566) (lf 15235080355) (lf 15235080355)) (node (lf 7449747535) (lf 936833390257373210) (lf 7449747535) (lf 7449747535)) (lf 131407411962059) (lf 3457381))) (node (node (node (lf 9731907717) (lf 136350985551916) (lf 9731907717) (lf 9731907717)) (node (lf 11879702695) (lf 1103496267847827476) (lf 11879702695) (lf 11879702695)) (node (lf 119311441649815) (lf 7305793455477668479024) (lf 119311441649815) (lf 119311441649815)) (lf 1859795)) (node (node (lf 1243008891726479364) (lf 136353804124246) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12953526455) (lf 1103496271203270726) (lf 12953526455) (lf 12953526455)) (lf 69825364451359) (lf 3482023)) (node (node (lf 18143888187405) (lf 116561118134336) (lf 18143888187405) (lf 18143888187405)) (node (lf 6778560579) (lf 747674506507845644) (lf 6778560579) (lf 6778560579)) (lf 15369789637) (lf 3211591)) (node (node (lf 6912663591) (lf 8855446078252865290324) (lf 6912663591) (lf 6912663591)) (node (lf 16040845519) (lf 891806189405683744) (lf 16040845519) (lf 16040845519)) (lf 62129856929895) (lf 3375473))) (node (node (node (lf 385055) (lf 9150593961442522431532) (lf 385055) (lf 385055)) (node (lf 91882494649641645491191824) (lf 1103472078994309146) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426882133) (lf 1071964475802632260) (lf 66526426882133) (lf 66526426882133)) (lf 7986798647)) (node (node (lf 1252047979033116695) (lf 128658162139236) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1564735) (lf 738665108095631368) (lf 1564735) (lf 1564735)) (lf 140202699612375) (lf 3244303)) (node (node (lf 4228128799) (lf 8634040102376557953088) (lf 4228128799) (lf 4228128799)) (node (lf 1468229559387742274) (lf 972878683977744396) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 15504007335) (lf 3260753)) (node (node (lf 10994736874783114616866) (lf 9150639022727563657306) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 6107603027) (lf 828759099465662500) (lf 6107603027) (lf 6107603027)) (lf 132507192090799) (lf 3506553)))) (node (node (node (node (lf 1597573) (lf 125354795368476) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 1103490769484300296) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522401300) (lf 7305703377987562766374) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 202317723713584)) (node (node (lf 5436088337) (lf 131954281152576) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 1103489671851704356) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224209946) (lf 8781541999571487998020) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 2007277)) (node (node (lf 14564139145) (lf 139650191573046) (lf 14564139145) (lf 14564139145)) (node (lf 9371810785588483047582) (lf 7453376393276635529224) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 123710025212121) (lf 3178785)) (node (node (lf 10625756967207516225552) (lf 128657491050586) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5436432453) (lf 891795194289324054) (lf 5436432453) (lf 5436432453)) (lf 16644964580) (lf 3211615))) (node (node (node (lf 10000343173) (lf 9150638988642703196188) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 1103500665357533196) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 8191246172719034187814) (lf 52232641372183) (lf 52232641372183)) (lf 974931)) (node (node (lf 3422773267) (lf 125358553464916) (lf 3422773267) (lf 3422773267)) (node (lf 135802102669463) (lf 134703329247300) (lf 135802102669463) (lf 135802102669463)) (lf 14832853205) (lf 140204243271870)) (node (node (lf 14698127515) (lf 9150566945342316298294) (lf 14698127515) (lf 14698127515)) (node (lf 6644359235) (lf 7305577262904345001996) (lf 6644359235) (lf 6644359235)) (lf 15369789603) (lf 3309873)) (node (node (lf 1351717) (lf 136355548954736) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 972878684917268506) (lf 6375989319) (lf 6375989319)) (lf 1071986469458690218) (lf 3424615))) (node (node (node (lf 9887652997286160605188) (lf 9371765739143089799212) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12819226795) (lf 1103472078725873686) (lf 12819226795) (lf 12819226795)) (node (lf 118211661586583) (lf 8191246178216592326704) (lf 118211661586583) (lf 118211661586583)) (lf 2040053)) (node (node (lf 117108525670547) (lf 126458467762266) (lf 117108525670547) (lf 117108525670547)) (node (lf 136352328261814) (lf 1103503968455868496) (lf 136352328261814) (lf 136352328261814)) (lf 105785658228184424664121374) (lf 3178761)) (node (node (lf 86322065875085) (lf 125357211287616) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565910645915652) (lf 828752500785184780) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15369543845) (lf 3342663)) (node (node (lf 100067236438178) (lf 8412697199984778100822) (lf 100067236438178) (lf 100067236438178)) (node (lf 7584096337) (lf 111063023042592) (lf 7584096337) (lf 7584096337)) (lf 62129856897071) (lf 3482023))) (node (node (node (lf 1302673) (lf 117659958689846) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 1103486372645683226) (lf 106114751766673) (lf 106114751766673)) (node (lf 1549304248956297302) (lf 1071965575314260038) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 16712130743)) (node (node (lf 14429642899) (lf 128658296356966) (lf 14429642899) (lf 14429642899)) (node (lf 11732696719620923834398) (lf 891787497707929608) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 140202699579599) (lf 3178773)) (node (node (lf 6375596059) (lf 9150639008433912496192) (lf 6375596059) (lf 6375596059)) (node (lf 127008023044291) (lf 6051225691885624573972) (lf 127008023044291) (lf 127008023044291)) (lf 16577781959) (lf 3391829)) (node (node (lf 129204361732267) (lf 9371999954911015813216) (lf 129204361732267) (lf 129204361732267)) (node (lf 14430150867) (lf 882806693040783396) (lf 14430150867) (lf 14430150867)) (lf 140203773485287) (lf 3416479)))) (node (node (node (node (lf 106663500726404) (lf 136349911810076) (lf 106663500726404) (lf 106663500726404)) (node (lf 97318390292621) (lf 1103503963624030216) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307415701) (lf 891813892429758502) (lf 119311307415701) (lf 119311307415701)) (lf 16175194349)) (node (node (lf 14026940557) (lf 1753174) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 1103503965503078436) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733439179) (lf 8191264204709729747014) (lf 121510733439179) (lf 121510733439179)) (lf 2089087)) (node (node (lf 972878684649324680) (lf 8634031089679745056822) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4362477601) (lf 8781623031379431981064) (lf 4362477601) (lf 4362477601)) (lf 1013431976714764496) (lf 3326241)) (node (node (lf 6644080675) (lf 128657893703776) (lf 6644080675) (lf 6644080675)) (node (lf 182524299526212) (lf 828753600967917590) (lf 182524299526212) (lf 182524299526212)) (lf 58830516477995) (lf 3342687))) (node (node (node (lf 11074117765) (lf 116559775957036) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 134700106776596) (lf 7449485359) (lf 7449485359)) (node (lf 103367511405016791359471638) (lf 8781650069469870669862) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1666396739890462770)) (node (node (lf 14161191059) (lf 136353669906516) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 134704671424600) (lf 105015642742935) (lf 105015642742935)) (lf 14832803997) (lf 3162371)) (node (node (lf 981871590655615122) (lf 9371954895824997842998) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 15235326147) (lf 8191020978444014092300) (lf 15235326147) (lf 15235326147)) (lf 15772442819) (lf 3473719)) (node (node (lf 94569074278532) (lf 8265105231896812109908) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027448519) (lf 792723697592205344) (lf 14027448519) (lf 14027448519)) (lf 16175177963) (lf 3441003))) (node (node (node (lf 774704907479523460) (lf 119858310889516) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040583343) (lf 134702523662358) (lf 16040583343) (lf 16040583343)) (node (lf 9076798002144061571270) (lf 8781650074967428808752) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8523817079)) (node (node (lf 117108525670533) (lf 139652607492186) (lf 117108525670533) (lf 117108525670533)) (node (lf 12013887643) (lf 630578716770140168) (lf 12013887643) (lf 12013887643)) (lf 140202833862875) (lf 3326217)) (node (node (lf 86321998758028) (lf 136352327729216) (lf 86321998758028) (lf 86321998758028)) (node (lf 116561454579844) (lf 7305658327697637818380) (lf 116561454579844) (lf 116561454579844)) (lf 61029808365639) (lf 3342667)) (node (node (lf 1035927981531652258) (lf 9150593984532266614870) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 131956429430990) (lf 909835981346619424) (lf 131956429430990) (lf 131956429430990)) (lf 69826438291535) (lf 3424627))) (node (node (node (lf 1695903) (lf 128655075131446) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 134701314785312) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136904298930391) (lf 972891881070067792) (lf 136904298930391) (lf 136904298930391)) (lf 16577781975)) (node (node (lf 100615985488019) (lf 131957099724906) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953575583) (lf 7969732104954111623176) (lf 12953575583) (lf 12953575583)) (lf 9371954918371161194654) (lf 3162391)) (node (node (lf 10671579287) (lf 126458065109076) (lf 10671579287) (lf 10671579287)) (node (lf 126458200178887) (lf 7305604288900155785236) (lf 126458200178887) (lf 126458200178887)) (lf 135805726941351) (lf 3359063)) (node (node (lf 11745452195) (lf 9372063010803357253738) (lf 11745452195) (lf 11745452195)) (node (lf 14698602707) (lf 999900283352629284) (lf 14698602707) (lf 14698602707)) (lf 140203773485231) (lf 3441023))))) (node (node (node (node (node (lf 548869) (lf 100066027552796) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 134699301470216) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043744303020015894674) (lf 7453376408669798318116) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8855513644349823500462)) (node (node (lf 2214731789) (lf 116561118134336) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564863632) (lf 134703730999328) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16711885013) (lf 7453376422963449479230) (lf 16711885013) (lf 16711885013)) (lf 206716307161176)) (node (node (lf 14563860629) (lf 139654620758136) (lf 14563860629) (lf 14563860629)) (node (lf 12819292335) (lf 7305703361494888349704) (lf 12819292335) (lf 12819292335)) (lf 53332690018385) (lf 3326231)) (node (node (lf 14966841503) (lf 119861129461846) (lf 14966841503) (lf 14966841503)) (node (lf 129207314800843) (lf 891794094777696276) (lf 129207314800843) (lf 129207314800843)) (lf 16712081639) (lf 3277145))) (node (node (node (lf 4630585349) (lf 136349911810076) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577741) (lf 134699569905676) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002017000365523092) (lf 1071957877524906022) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 132507191877809)) (node (node (lf 1204243) (lf 1917034) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 1103496269055787046) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 8191327257303536304202) (lf 120410684874907) (lf 120410684874907)) (lf 1720444884026638398)) (node (node (lf 10404368998033204142098) (lf 8634040096878999814198) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953567408) (lf 6051198665889813790732) (lf 12953567408) (lf 12953567408)) (lf 1859683) (lf 3309863)) (node (node (lf 15235063971) (lf 128658296356966) (lf 15235063971) (lf 15235063971)) (node (lf 5436465227) (lf 747682203089240090) (lf 5436465227) (lf 5436465227)) (lf 131407546245323) (lf 3375461))) (node (node (node (lf 7231862348606289805445) (lf 126455380754476) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449468967) (lf 1103486372243030036) (lf 7449468967) (lf 7449468967)) (node (lf 135804653084887) (lf 936849889374634032) (lf 135804653084887) (lf 135804653084887)) (lf 2023651)) (node (node (lf 14161240211) (lf 126458199326806) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 1103496271069052996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 69825498701911) (lf 3285391)) (node (node (lf 15944730714125) (lf 9371999931821271629878) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 7305604284502109274124) (lf 15235375299) (lf 15235375299)) (lf 195719848542244) (lf 3350935)) (node (node (lf 125355869642884) (lf 8265123246295321624660) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040714443) (lf 936839987327189024) (lf 16040714443) (lf 16040714443)) (lf 15906676909) (lf 3285391))) (node (node (node (lf 253969) (lf 8634031084182186917932) (lf 253969) (lf 253969)) (node (lf 7583703085) (lf 1103500666028621846) (lf 7583703085) (lf 7583703085)) (node (lf 9076798001593970114710) (lf 909834889216999492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8523800663)) (node (node (lf 1252030385236402194) (lf 136354475212896) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 532525) (lf 7010438362724686807048) (lf 532525) (lf 532525)) (lf 140202833862863) (lf 3293453)) (node (node (lf 1302559) (lf 8634031095177303195712) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 891813890684928012) (lf 1630279) (lf 1630279)) (lf 13208400238163494748198) (lf 3490125)) (node (node (lf 162730942447652) (lf 9150593986731289870426) (lf 162730942447652) (lf 162730942447652)) (node (lf 131956429430928) (lf 999917870841004064) (lf 131956429430928) (lf 131956429430928)) (lf 132507192090855) (lf 3424633)))) (node (node (node (node (lf 1161964990027153412) (lf 117658213859356) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 24741897609229) (lf 134702523547656) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522515988) (lf 8781623046772594769956) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1974385)) (node (node (lf 3288473609) (lf 125357211287616) (lf 3288473609) (lf 3288473609)) (node (lf 1378131176212152338) (lf 134706147213344) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 52232909840411) (lf 8191327250706466537534) (lf 52232909840411) (lf 52232909840411)) (lf 16712130777)) (node (node (lf 12416360585) (lf 123157516910646) (lf 12416360585) (lf 12416360585)) (node (lf 17114325151) (lf 7969849198544423469064) (lf 17114325151) (lf 17114325151)) (lf 1585320401457315920) (lf 3277083)) (node (node (lf 10625612834976808796176) (lf 136353804124246) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 128657491869899) (lf 7010510426915794632724) (lf 128657491869899) (lf 128657491869899)) (lf 16108011748) (lf 3473755))) (node (node (node (lf 4630683653) (lf 8486529180390187106332) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693907596) (lf 1103489670241091596) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232775720983) (lf 8781532975879558823974) (lf 52232775720983) (lf 52232775720983)) (lf 16174948529)) (node (node (lf 5570207763) (lf 117661971955796) (lf 5570207763) (lf 5570207763)) (node (lf 135802505339063) (lf 1103496269324222506) (lf 135802505339063) (lf 135802505339063)) (lf 990912328639266970) (lf 140204310257855)) (node (node (lf 120407194837147) (lf 8486484158687564480566) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033730115) (lf 828743704692031500) (lf 5033730115) (lf 5033730115)) (lf 15504023779) (lf 3244331)) (node (node (lf 12013887651) (lf 131957099724906) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 828753601236353050) (lf 5302214727) (lf 5302214727)) (lf 131407411962027) (lf 3506533))) (node (node (node (lf 9664798852) (lf 139649520484396) (lf 9664798852) (lf 9664798852)) (node (lf 12819243183) (lf 1103500665894404116) (lf 12819243183) (lf 12819243183)) (node (lf 135804250415255) (lf 7969876242132420296752) (lf 135804250415255) (lf 135804250415255)) (lf 1859763)) (node (node (lf 10182981046450943836164) (lf 139652339056726) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136902151184567) (lf 1103512763877933126) (lf 136902151184567) (lf 136902151184567)) (lf 69825364418591) (lf 3514795)) (node (node (lf 2214830101) (lf 117660629778496) (lf 2214830101) (lf 2214830101)) (node (lf 55531042021443) (lf 101164465258508) (lf 55531042021443) (lf 55531042021443)) (lf 15369789605) (lf 3227975)) (node (node (lf 10847144912193109418018) (lf 9150593983432754987092) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8781650092566125297862) (lf 101166881308704) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 69826572574827) (lf 3408241))) (node (node (node (lf 647199) (lf 105565330604086) (lf 647199) (lf 647199)) (node (lf 106114751783085) (lf 1103473178505953306) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769431) (lf 909835988728627270) (lf 66526963769431) (lf 66526963769431)) (lf 7986667575)) (node (node (lf 10256777044239291965458) (lf 131956697071716) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 35738356211759) (lf 747672307484590088) (lf 35738356211759) (lf 35738356211759)) (lf 122610245099679) (lf 3260687)) (node (node (lf 6375612447) (lf 9150548936441364922432) (lf 6375612447) (lf 6375612447)) (node (lf 1468229559387799623) (lf 7305793435686459179020) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 16577847527) (lf 3293521)) (node (node (lf 1342130966160048171) (lf 9372063002007264231514) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 6107619411) (lf 7231916400593078714404) (lf 6107619411) (lf 6107619411)) (lf 140203907735783) (lf 3539321)))) (node (node (node (node (lf 1335443) (lf 126454307012636) (lf 1335443) (lf 1335443)) (node (lf 3288702989) (lf 1103492968507588616) (lf 3288702989) (lf 3288702989)) (node (lf 119311307530437) (lf 7969786164642314584102) (lf 119311307530437) (lf 119311307530437)) (lf 1657386792661942320)) (node (node (lf 5436219409) (lf 136352327729216) (lf 5436219409) (lf 5436219409)) (node (lf 1466531) (lf 1103492970386636836) (lf 1466531) (lf 1466531)) (node (lf 1558295504352788506) (lf 7969930296323065118788) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 2007261)) (node (node (lf 101165137297544) (lf 7896161326730020814902) (lf 101165137297544) (lf 101165137297544)) (node (lf 1581121) (lf 7674737322161552801800) (lf 1581121) (lf 1581121)) (lf 123710025212113) (lf 3211553)) (node (node (lf 1335331) (lf 136354072559706) (lf 1335331) (lf 1335331)) (node (lf 5436432397) (lf 1071939182068498454) (lf 5436432397) (lf 5436432397)) (lf 1925227) (lf 3244383))) (node (node (node (lf 11074084997) (lf 100067101294636) (lf 11074084997) (lf 11074084997)) (node (lf 3288719403) (lf 1103503963892465676) (lf 3288719403) (lf 3288719403)) (node (lf 65426780905495) (lf 8781541983078813581350) (lf 65426780905495) (lf 65426780905495)) (lf 974899)) (node (node (lf 10134659219) (lf 126458065109076) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841255) (lf 134703463465030) (lf 105015642841255) (lf 105015642841255)) (lf 14832853149) (lf 140204243140798)) (node (node (lf 10671579283) (lf 8634085132875273601078) (lf 10671579283) (lf 10671579283)) (node (lf 13356277955) (lf 7453151215494289850380) (lf 13356277955) (lf 13356277955)) (lf 15772475619) (lf 3309875)) (node (node (lf 6778363941) (lf 139654083887216) (lf 6778363941) (lf 6778363941)) (node (lf 7449731143) (lf 7305793443383040573466) (lf 7449731143) (lf 7449731143)) (lf 1071986469458493610) (lf 3457383))) (node (node (node (lf 95117487743109) (lf 105564659515436) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040452267) (lf 1103473178237517846) (lf 16040452267) (lf 16040452267)) (node (lf 135804653068487) (lf 8781541988576371720240) (lf 135804653068487) (lf 135804653068487)) (lf 2007269)) (node (node (lf 10537312389) (lf 128657491050586) (lf 10537312389) (lf 10537312389)) (node (lf 12819259563) (lf 1103512764549021776) (lf 12819259563) (lf 12819259563)) (lf 105785658228184424395685918) (lf 3211529)) (node (node (lf 121506572230805) (lf 126456722931776) (lf 121506572230805) (lf 121506572230805)) (node (lf 125908377182403) (lf 7231862344203410636812) (lf 125908377182403) (lf 125908377182403)) (lf 130307497435301) (lf 3162443)) (node (node (lf 126455515504802) (lf 9150566962934502342742) (lf 126455515504802) (lf 126455515504802)) (node (lf 12396716473473078771728) (lf 118759604551712) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 69826572574767) (lf 3506545))) (node (node (node (lf 1433745) (lf 119858981978166) (lf 1433745) (lf 1433745)) (node (lf 132504104607917) (lf 1103496268250480666) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709622509781) (lf 936859785516154954) (lf 123709622509781) (lf 123709622509781)) (lf 17114783975)) (node (node (lf 12282224791) (lf 131956831289446) (lf 12282224791) (lf 12282224791)) (node (lf 96114251527134608588390430) (lf 972852292208558088) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 140202699579551) (lf 3195157)) (node (node (lf 4228112407) (lf 117661971955796) (lf 4228112407) (lf 4228112407)) (node (lf 117661570228418) (lf 6125012668180596998164) (lf 117661570228418) (lf 117661570228418)) (lf 16577781927) (lf 3424597)) (node (node (lf 11611234467) (lf 9372063005305799114848) (lf 11611234467) (lf 11611234467)) (node (lf 14698586323) (lf 909828290805055524) (lf 14698586323) (lf 14698586323)) (lf 131407411994831) (lf 3359103)))) (node (node (node (node (lf 1089541) (lf 139648446742556) (lf 1089541) (lf 1089541)) (node (lf 130304007577771) (lf 1103512759717183496) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510330671253) (lf 909828290939273254) (lf 121510330671253) (lf 121510330671253)) (lf 132507192107217)) (node (node (lf 11879456905) (lf 1785946) (lf 11879456905) (lf 11879456905)) (node (lf 11437260579116744491030) (lf 1103475378334548006) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 121510733373595) (lf 8781560015069509140550) (lf 121510733373595) (lf 121510733373595)) (lf 69826438225983)) (node (node (lf 118759605059720) (lf 8855392018564662329398) (lf 118759605059720) (lf 118759605059720)) (node (lf 106115691389105) (lf 8781650052977196253192) (lf 106115691389105) (lf 106115691389105)) (lf 123709958095064) (lf 3162407)) (node (node (lf 2886000675) (lf 136354475212896) (lf 2886000675) (lf 2886000675)) (node (lf 182524299526156) (lf 7010510428015306260502) (lf 182524299526156) (lf 182524299526156)) (lf 1630363545429098570) (lf 3408225))) (node (node (node (lf 13221601413) (lf 117659287601196) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 1103472078591655956) (lf 3154468903) (lf 3154468903)) (node (lf 122610110882003) (lf 7453376411968333201450) (lf 122610110882003) (lf 122610110882003)) (lf 2023669)) (node (node (lf 10403111059) (lf 139652204838996) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322647) (lf 134705074077790) (lf 135802505322647) (lf 135802505322647)) (lf 1008927827197329564) (lf 3187075)) (node (node (lf 1286173) (lf 9150620988537844842550) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 8781316788803793485836) (lf 13624729795) (lf 13624729795)) (lf 15772442787) (lf 3522871)) (node (node (lf 125355869642914) (lf 8412679184486756958292) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966989007) (lf 891802890870751264) (lf 14966989007) (lf 14966989007)) (lf 15906726117) (lf 3457387))) (node (node (node (lf 85771571798148) (lf 123156845821996) (lf 85771571798148) (lf 85771571798148)) (node (lf 1450033) (lf 1103486372377247766) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 909831590682116158) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8121147495)) (node (node (lf 954848892909928580) (lf 125359358771296) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12752142506) (lf 7305541231908302716936) (lf 12752142506) (lf 12752142506)) (lf 123710025195679) (lf 3178765)) (node (node (lf 120956816408724) (lf 139650862661696) (lf 120956816408724) (lf 120956816408724)) (node (lf 125357547602052) (lf 8781397853597086302220) (lf 125357547602052) (lf 125357547602052)) (lf 65428391780423) (lf 3375437)) (node (node (lf 3288653861) (lf 9150621006130030886998) (lf 3288653861) (lf 3288653861)) (node (lf 123159329751184) (lf 936857579513495584) (lf 123159329751184) (lf 123159329751184)) (lf 110620845065368920025317422) (lf 3506547))) (node (node (node (lf 1695919) (lf 131953610063926) (lf 1695919) (lf 1695919)) (node (lf 1080969475564880044) (lf 134701583253536) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15101272279) (lf 1071971072872398928) (lf 15101272279) (lf 15101272279)) (lf 16577781943)) (node (node (lf 118209782145171) (lf 136355146301546) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114341567) (lf 828753600028393480) (lf 17114341567) (lf 17114341567)) (lf 9371954918371161129118) (lf 3211543)) (node (node (lf 12819095707) (lf 128657088397396) (lf 12819095707) (lf 12819095707)) (node (lf 1035945575865442498) (lf 7674539170375017906196) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 131407143297191) (lf 3424599)) (node (node (lf 15772016811) (lf 1103458883646619656) (lf 15772016811) (lf 15772016811)) (node (lf 14430134467) (lf 7231979450987862016036) (lf 14430134467) (lf 14430134467)) (lf 140203773452495) (lf 3473791))))) (node (node (node (node (node (lf 286739) (lf 105563585773596) (lf 286739) (lf 286739)) (node (lf 3288703019) (lf 1103472077786349576) (lf 3288703019) (lf 3288703019)) (node (lf 1744981) (lf 8191246171619522560036) (lf 1744981) (lf 1744981)) (lf 9372026984762365821102)) (node (node (lf 3288473613) (lf 117660629778496) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 134704133701664) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 7969885257028256448574) (lf 16711950553) (lf 16711950553)) (lf 25233924214)) (node (node (lf 12416376969) (lf 9150449851752004452406) (lf 12416376969) (lf 12416376969)) (node (lf 12819292319) (lf 7969786148149640167432) (lf 12819292319) (lf 12819292319)) (lf 53332690018337) (lf 3162395)) (node (node (lf 999903581552459926) (lf 123159664394326) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 129207314768067) (lf 936830091722489876) (lf 129207314768067) (lf 129207314768067)) (lf 16712081637) (lf 3359067))) (node (node (node (lf 1409392645) (lf 9150539909450900865052) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 1103472078054785036) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834291348) (lf 7969849215037097885734) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16175177937)) (node (node (lf 1543675923) (lf 1966192) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 1103500667102363686) (lf 101717107957911) (lf 101717107957911)) (node (lf 999920078253867210) (lf 8191327260602071187536) (lf 999920078253867210) (lf 999920078253867210)) (lf 14093884494345342271550)) (node (node (lf 1270064574955225115) (lf 9371909859828724056118) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12953518256) (lf 6124985642184786214924) (lf 12953518256) (lf 12953518256)) (lf 6913040483) (lf 3424553)) (node (node (lf 11476983971) (lf 131956831289446) (lf 11476983971) (lf 11476983971)) (node (lf 5436465223) (lf 101165404782618) (lf 5436465223) (lf 5436465223)) (lf 131407546245291) (lf 3391845))) (node (node (node (lf 1122313) (lf 128654404042796) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 1103489670777962516) (lf 7449600047) (lf 7449600047)) (node (lf 122610110881943) (lf 972878686393663536) (lf 122610110881943) (lf 122610110881943)) (lf 2023635)) (node (node (lf 7748434236364146507923) (lf 128657222615126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 1103500669115629636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 53332690001951) (lf 3318163)) (node (node (lf 1946378261) (lf 9372026953419035902006) (lf 1946378261) (lf 1946378261)) (node (lf 8338874188302428700867) (lf 7674539165976971395084) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1603336999258325028) (lf 3195205)) (node (node (lf 3691307043) (lf 8855419056655101018196) (lf 3691307043) (lf 3691307043)) (node (lf 14966972615) (lf 972868784883023904) (lf 14966972615) (lf 14966972615)) (lf 1080994218402152620) (lf 3309935))) (node (node (node (lf 385041) (lf 9371900847131911159852) (lf 385041) (lf 385041)) (node (lf 62126769446957) (lf 1103512760656707606) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777753) (lf 936856486981271620) (lf 1777753) (lf 1777753)) (lf 8523800631)) (node (node (lf 1252047977422446610) (lf 139653010145376) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 532509) (lf 8781325793804024987656) (lf 532509) (lf 532509)) (lf 140202833862815) (lf 3162383)) (node (node (lf 2214846491) (lf 9371900858127027437632) (lf 2214846491) (lf 2214846491)) (node (lf 1468220762757849154) (lf 909828289194442764) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 16040911075) (lf 3178833)) (node (node (lf 1400875) (lf 8855464095949909688410) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 828753601907441700) (lf 1728595) (lf 1728595)) (lf 140203907735787) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 119857237147676) (lf 1204357) (lf 1204357)) (node (lf 3020251149) (lf 1103486371437723656) (lf 3020251149) (lf 3020251149)) (node (lf 12544182333624451366932) (lf 828755801064947750) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 62129856716849)) (node (node (lf 5435957257) (lf 126456722931776) (lf 5435957257) (lf 5435957257)) (node (lf 1499315) (lf 1103478676735262756) (lf 1499315) (lf 1499315)) (node (lf 1558297154224275530) (lf 7453376426261984362564) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 16711884985)) (node (node (lf 14563844233) (lf 128655075131446) (lf 14563844233) (lf 14563844233)) (node (lf 140200551833775) (lf 8191210127429340741640) (lf 140200551833775) (lf 140200551833775)) (lf 1585320401457315872) (lf 3293467)) (node (node (lf 10625756950164884652048) (lf 139652339056726) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 128657491845314) (lf 8781397857995132813332) (lf 128657491845314) (lf 128657491845314)) (lf 16644882660) (lf 3490139))) (node (node (node (lf 4630814725) (lf 9150611967044938924060) (lf 4630814725) (lf 4630814725)) (node (lf 1062944631225090188) (lf 1103492968776024076) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106488855) (lf 7453376409769309945894) (lf 48934106488855) (lf 48934106488855)) (lf 1085498367919390896)) (node (node (lf 1812127763) (lf 119860995244116) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 1103500667370799146) (lf 101717107859607) (lf 101717107859607)) (lf 999919527894007962) (lf 140203773386943)) (node (node (lf 10537361555) (lf 8634058111277509328950) (lf 10537361555) (lf 10537361555)) (node (lf 5033746499) (lf 7010429357724455305228) (lf 5033746499) (lf 5033746499)) (lf 15772459235) (lf 3309867)) (node (node (lf 15235113123) (lf 136355146301546) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 8781397861293667696666) (lf 6375989323) (lf 6375989323)) (lf 131407411765419) (lf 3359079))) (node (node (node (lf 1155085) (lf 7822239236948668891180) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 1103512760522489876) (lf 16040468655) (lf 16040468655)) (node (lf 122609976631495) (lf 7453376415266868084784) (lf 122609976631495) (lf 122609976631495)) (lf 1728691)) (node (node (lf 10537312403) (lf 123159932829786) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 1103496271471706186) (lf 16711622839) (lf 16711622839)) (lf 105785658228184424664186958) (lf 3547567)) (node (node (lf 2214830093) (lf 119859653066816) (lf 2214830093) (lf 2214830093)) (node (lf 6778691653) (lf 891789696731185164) (lf 6778691653) (lf 6778691653)) (lf 15906676933) (lf 3260743)) (node (node (lf 127005338427555) (lf 8855464092651374805076) (lf 127005338427555) (lf 127005338427555)) (node (lf 1712209) (lf 891809487940616224) (lf 1712209) (lf 1712209)) (lf 62129856929839) (lf 3441009))) (node (node (node (lf 647215) (lf 1490998) (lf 647215) (lf 647215)) (node (lf 132503030849709) (lf 1103475377529241626) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769429) (lf 972886383511928902) (lf 66526963769429) (lf 66526963769429)) (lf 17114800375)) (node (node (lf 10671546515) (lf 136354743648356) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956087) (lf 792708304429383688) (lf 69823350956087) (lf 69823350956087)) (lf 140202699612367) (lf 3293455)) (node (node (lf 2080595991) (lf 8855419045659984740416) (lf 2080595991) (lf 2080595991)) (node (lf 12027736550504854511682) (lf 7674737324360576057356) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16040911047) (lf 3342673)) (node (node (lf 1342130966160039970) (lf 9150621011627589025888) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 5839151123) (lf 7969786163542802956324) (lf 5839151123) (lf 5839151123)) (lf 140203907735759) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 128653330300956) (lf 1597587) (lf 1597587)) (node (lf 3020201997) (lf 1103496267042521096) (lf 3020201997) (lf 3020201997)) (node (lf 117112149942421) (lf 855785095410728998) (lf 117112149942421) (lf 117112149942421)) (lf 1657386792661942320)) (node (node (lf 9731940489) (lf 139650862661696) (lf 9731940489) (lf 9731940489)) (node (lf 1466515) (lf 1103496268921569316) (lf 1466515) (lf 1466515)) (node (lf 122610379350219) (lf 8191327254005001420868) (lf 122610379350219) (lf 122610379350219)) (lf 1941725)) (node (node (lf 118757323341960) (lf 8265096208204882935862) (lf 118757323341960) (lf 118757323341960)) (node (lf 4362592305) (lf 8781587002582412951560) (lf 4362592305) (lf 4362592305)) (lf 123710025179345) (lf 3244321)) (node (node (lf 2617548835) (lf 139652607492186) (lf 2617548835) (lf 2617548835)) (node (lf 5033730061) (lf 7010501420816051503126) (lf 5033730061) (lf 5033730061)) (lf 61030076801099) (lf 3277151))) (node (node (node (lf 13221568645) (lf 105564659515436) (lf 13221568645) (lf 13221568645)) (node (lf 3288719399) (lf 1103464382010146836) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151174) (lf 8191327237512327004198) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 811091)) (node (node (lf 10403094675) (lf 128657088397396) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 134703731900490) (lf 105015642841239) (lf 105015642841239)) (lf 15101305045) (lf 140203706269886)) (node (node (lf 14698143899) (lf 8855446061760190873654) (lf 14698143899) (lf 14698143899)) (node (lf 13624713411) (lf 7674512144379207122956) (lf 13624713411) (lf 13624713411)) (lf 15504007363) (lf 3359031)) (node (node (lf 125905692565667) (lf 139654620758136) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449862223) (lf 7674737332057157451802) (lf 7449862223) (lf 7449862223)) (lf 1062978719843958954) (lf 3359083))) (node (node (node (lf 95118293082253) (lf 9150449846254446313516) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 1103475377260806166) (lf 12819226791) (lf 12819226791)) (node (lf 122609976533143) (lf 7969903263730184568880) (lf 122609976533143) (lf 122609976533143)) (lf 2007253)) (node (node (lf 14295474325) (lf 131956025983066) (lf 14295474325) (lf 14295474325)) (node (lf 12819259547) (lf 5460866824533992112136) (lf 12819259547) (lf 12819259547)) (lf 123710025195735) (lf 3227913)) (node (node (lf 121506572230797) (lf 128655746220096) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377182341) (lf 8191093036038052151308) (lf 125908377182341) (lf 125908377182341)) (lf 9003074083391570215076) (lf 3195211)) (node (node (lf 126456052375714) (lf 8412724221582542372950) (lf 126456052375714) (lf 126456052375714)) (node (lf 132506252353743) (lf 891817184522125344) (lf 132506252353743) (lf 132506252353743)) (lf 69826438324327) (lf 3359091))) (node (node (node (lf 1695889) (lf 123157516910646) (lf 1695889) (lf 1695889)) (node (lf 132503030833297) (lf 1103500666297057306) (lf 132503030833297) (lf 132503030833297)) (node (lf 136903762043093) (lf 972888582535184458) (lf 136903762043093) (lf 136903762043093)) (lf 17114783959)) (node (node (lf 14429708439) (lf 136354877866086) (lf 14429708439) (lf 14429708439)) (node (lf 12953575607) (lf 1071931485487104008) (lf 12953575607) (lf 12953575607)) (lf 9371954918371161194702) (lf 3227925)) (node (node (lf 6375596055) (lf 123159530176596) (lf 6375596055) (lf 6375596055)) (node (lf 126457663250626) (lf 6493947549655459119124) (lf 126457663250626) (lf 126457663250626)) (lf 15503777959) (lf 3473749)) (node (node (lf 129204227498147) (lf 8855491123045232099428) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295916739) (lf 936849888569327652) (lf 14295916739) (lf 14295916739)) (lf 131407411994799) (lf 3383707)))) (node (node (node (node (lf 872488965) (lf 9150404801462079504412) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 1103463281961631756) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406084) (lf 936849888703545382) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 132507192107185)) (node (node (lf 14026940553) (lf 1835104) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503578662) (lf 134702523793446) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066955) (lf 8191291226307494019142) (lf 122610245066955) (lf 122610245066955)) (lf 1720444884563640414)) (node (node (lf 118759605043336) (lf 9371900852629469298742) (lf 118759605043336) (lf 118759605043336)) (node (lf 106115624272048) (lf 5534689831825006821388) (lf 106115624272048) (lf 106115624272048)) (lf 123709958095056) (lf 3211559)) (node (node (lf 11208532131) (lf 139653010145376) (lf 11208532131) (lf 11208532131)) (node (lf 182523896823820) (lf 8781397859094644441110) (lf 182523896823820) (lf 182523896823820)) (lf 1630363545429098538) (lf 3440993))) (node (node (node (lf 11074183301) (lf 119858310889516) (lf 11074183301) (lf 11074183301)) (node (lf 4228243499) (lf 1103473178103300116) (lf 4228243499) (lf 4228243499)) (node (lf 119311441748167) (lf 8781541985277836836906) (lf 119311441748167) (lf 119311441748167)) (lf 2007267)) (node (node (lf 12013723795) (lf 119861129461846) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 134706147819630) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1826911) (lf 3195139)) (node (node (lf 18143888236565) (lf 9371981917422762115126) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 6051225687487578062860) (lf 14161600707) (lf 14161600707)) (lf 8634112179769926238370) (lf 3162431)) (node (node (lf 1026915284114751620) (lf 8634040113371674230868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040730831) (lf 792724797103849504) (lf 16040730831) (lf 16040730831)) (lf 15906726061) (lf 3506539))) (node (node (node (lf 94567664820356) (lf 136350985551916) (lf 94567664820356) (lf 94567664820356)) (node (lf 4362477615) (lf 1103489670912180246) (lf 4362477615) (lf 4362477615)) (node (lf 9076798002144061571222) (lf 936853188446388286) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8121147479)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (node (lf 12752142490) (lf 5682263782215928414216) (lf 12752142490) (lf 12752142490)) (lf 123710025162959) (lf 3195149)) (node (node (lf 120956816408716) (lf 7896161332227578953792) (lf 120956816408716) (lf 120956816408716)) (node (lf 1026937276495052932) (lf 7969786150348663422988) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 61029808136231) (lf 3391821)) (node (node (lf 2617548809) (lf 9371981935014948159574) (lf 2617548809) (lf 2617548809)) (node (lf 131955422773392) (lf 999907975236206624) (lf 131955422773392) (lf 131955422773392)) (lf 110621361578709332567638062) (lf 3252619))) (node (node (node (lf 113261375897744) (lf 136351656640566) (lf 113261375897744) (lf 113261375897744)) (node (lf 1080961229026328720) (lf 16443179040) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16711885015) (lf 999917876880851032) (lf 16711885015) (lf 16711885015)) (lf 16577650871)) (node (node (lf 963870386419851410) (lf 139653681234026) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 140200686117047) (lf 7969741112153366380552) (lf 140200686117047) (lf 140200686117047)) (lf 9371954918370892693662) (lf 3227927)) (node (node (lf 14966579355) (lf 131955623329876) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 738671705165398036) (lf 1663051) (lf 1663051)) (lf 9076870067985174806694) (lf 3490135)) (node (node (lf 15771984035) (lf 1103463281693196296) (lf 15771984035) (lf 15771984035)) (node (lf 14430134419) (lf 7969849213937586257956) (lf 14430134419) (lf 14430134419)) (lf 140203773452463) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p35399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4c3da47638fa61d8a3d5c7d30f551b0e3fb86c28f5f1fdc3db479b8fee1eba3a2c7450f911e663a2879a8edf1d143b7428d8f320a323cbc7990f8d1e163e287968e8f1f143c247198f8a1c6235fc7f10d7d1cd63f887468c771f7431d46c38fae18ea146c73505190036361800c8d831b0400646bf8d7e003235dc6bb0019386e0b8823f05e135960578d649c3312ec6904e0f82ce383a6dfc3bb1b7d34d63388d348843195c21045578caa155a213c657084d108e32b8422883f195c20f44258cae1092348c6530d21337619e8cdc9c2f00d466a4e15813e35b2709c25b1b11384629883469c1f02a409f81229c1b14ec00d4d9d82e20a6c6ce4e0b8aa60d72704c4fd09fe0fec2564d7f8b7e08b23adc5e70d6d1d0e3cc87428e0f1d143ad46e78fde1c1a35ec0911afe142c35e86e69c0f029c0724e05802e0d82701c17f1bd138060a6818e9bff02dc00d4dfd8c4609fa6fdc19f04b237826fcc01906c137de0cf81c09beb03c40634df384aa182a376c503032501c637680709aff0e946bf4df188fa148a6f7c011009937b60508deb877601fa6f4c0a11bcf0ef403f4da5849e369237cc7c50df1379618c818c9bc7026c0b14de18ae207526efc7490da537766bc8dc29bb71c243a54dd98fb21ec26ebcd97032536e61978db89bab02846e84dd38e961d5e3f887569ba3092403f474d84ee01fa363c0710d8e039a375c0710dce1bac3f787df0da61d346e7c049000a0d9a6e6c24b00fd372e28183d49b930c644104dc7877a14026e2c29b1b01370e1d28dc1865e0da26dfc57706f536f600280488de31bc40384dbb8b0207026dcc599070533462848cd09b6f1b9c0384db58b0206f23ecc7f30fb218ea6d9c62d050536c628483d48e831f143a04daf8c5a09fa6adc0711ab6064a6d6c20304f536ae37f870a8e5f1e643974da980fa0f8a6d3c1a104591d4e3a287529b4b188c1414da38076087c6d0c1a103751ba637480709ac701c46b1812299a301c41ea8cd10dcd1c360cf870c9b3f020c02980490dae1b826cec0af01c9366e1f684c1092136661f5840a9b2f1bfc38b4d9584ea06ea372c72f0f321b926c9c099044209ea02dc0990442016a364c6c90edd364612581d29a9301c46a480488d9b1b343bc4d8f849635126c6c7f90f131fcc3c447e58fce1f92377c6ef00e11dce3f987729b17199426286a28feb1fdc3fa8d2c8deb1bd43f886d49b130efc03f4d7b879613f2391c0971af5176e376872300e2176c0e647298fde1ca26c3c51708c136160ce855f03991c863ef87209b071c5c36bc7df0dad360603886c701d935fe04a80708dbf1fc436f4d7d996e1e926a7c63b1a9e1e9202dc03b00b51cae3f8872a9af700c402d4d798ea61b2603886c90de135de37580709aeb0cac6b9c07106d21bac6b8c7df0e9935be197843306dd35b601a804c84d709ac0384d6b877201fa399c6c700e11b1636280708dff1f7c37f46c78dfe1f7c37546c58d8a1bb2135c6ef04d61b1c3994d698bae211237dc7ef0df5359e0388d499a921b4a386c2570552074a380c7c50e191b16362870101c935960b780e48e3b1fbc38e47098fe21c223a4c7ef0e91358e38487f10dd11af635e8d618e26063a6afc0911abb06340388d5b9a921c4a6acc07304f5355e38087c50e45355637d87ef0da5354e38a8d518fe21bd26a7c7f70fad1c9636387249a9b16746a5c7f90f731fcc3dc41c582060c9a0dec1bd002207126a4c7ef0dcd351e12b8d45833e074a6a1c2571a83067c0ea47d18ffa184c365c6cb0fa134fe32d86d10d4134f60098019037534ee01b8cc69973196c65c4d398cb61a1a69bc5ed0d651cf633f82cb01f20a4416146cf8d9e1cf269ac65708ee1a42699c1a903561942366c6cd0fd51b4636887f49a6303e41624d2f8cba1a12696c65b0d451b4636887e10d1134ae3398653059a1a42694c65b0d11349e13486129a4b337c00d4d238cce1a8a39bc7f70e6d348606b815c9a3f0fb42484d1d8cae0fcc23c84bb01ae108268dc3eb081934660e5829e8fb71f6c31d47758fce1dd268bc66f0d6534562728d089a270c7431786970d1e148a688c7710f0f1fdc3c34d0f8f0e1fdc3f0477b8fee1dea686c2df05c20a541004d0b864a342613c827100fd186e30d86989a0f06bc12a82009a0b09441004d038d3e34063088cff8fea1fdc3e5479f8d0a14341f2c7e50fce1e7a1edc3db00ee0f9267ec66705de0a7a67dc3e9081533e6007801706b533de0d181a105c533d616f82e3034233ce129820099e30bf416f4cef88ae113c0634463867a118a676c3c1067a0e42675c3c70306115c27c473f8fde1cfa674c3770cf60dd2673c74f19cb1f143804ce386ee33862b485730ca1337e0d181a50ca133761e0837499b70f2c03f4cd98c8a192c22f47918fde1e4266bc6530cde1a4266ac09d0099334e3a48cd18fde1d9a667c24f0c11118e1e0838888bb118c323845c999b145434c4ccb866e330a664c3bb09f70cd41bb44f789f601ec27b4cc7813e0132662c3bb06ed330e1dc838899830eec1ba4cbf8d0e151465ec7e30f4f1fcc3d34cbb8702125265cc6870d421f8465bc7f70fe932d63238641059e121c3484cb3818a04ea658c6610d1132be1fb83f90035076e0d3825103b532b62608cab87da123a654c94d08da25420f2c1cb03c9) (ReplayFast.packedGroup 6 0x2e0c5bc814116592dde5bb81dd16e53f1634b822c9f8719843434fc1896e11d47824fbf96fe05045924fbd8a5215127ddc381091d3aa61c085a08fdb0fd425645678ace1942367cea9045d0a8615086870d9e1fb27dcc4e10a393ede26184909f6b19c43484b47829604fc5a34fb38bce18ba7d8c67108fe1a427d7c251034e07527d6c24b1a813eae01e805e835b06b40d786509f5319440d782e29f4f08d43774dd3875a0cbc1b78dd307053e9619c83f306b53e8e1d8832f0abe0dba7d0c55f06d93e7e05786c69f3b0ebc3de4f9b848605e46bb4f99810e024456d44d58a0a13527cbc0990436017a7cac6630d413e4e1e4837a9f230924100827f0b7616c27c7c62d07760f7a3fac7f50fc13e362948cbe9f170fac2484f898a923e1e65e86869f0b0fec77745478a52151a7c1c39507262cc27c0c6131eff1b2c3f44f7d865e0eb47bdcea106cd3de66c6849085470e242dc429d853a18d41514f778e8a1cc27bac16f015e048a7b9cce50db20122717c02d1c5d177e2cc85de9ee3094c03f46f588121bd40244f6f814e02bc59046f58dea03327b6ce6900913dae01080489ed3010c7b3c55303813d96021801a9ec7066410681e89ec314dc7afc67d0ca13d7603b80750d5e181a102c235033208140f54f5b80fa01dc6f7cdef03a93d660bd80bd01fd3d5e2218f55878e0dea791c3c11e451cce0b4873301d53d4e2cf8f5185d6079c16e4f4f8f1e1ffc3c687b70b9a16747a6c6310d3d0a1604c805e84fb0a1403a827c9e970bdc14782dc9e8f3d1c1934f4987a6340a790c4b71e413d1e72d85229e8b072c60b4f438a4e15127a0c3e908d2103279dc3e91e753cfe23484c51b16143c79ec7a10ffd3cee2348d8b081a3ce63ba87fa9e6f121c79ac4b90a393cce25b86989e6312dc20f4f2f87f612a2796c4b91c713cae12983129e5313641c54f2787ea107a792c5bb0d313c8e19e83769e43148c28e83271cb60c8a78fc5c50d313c762a18f1b8f521eea1b1c5bf0d310d661ac801306c53c6601e833706b53c5e25983f508413c563b987a70a8618dc2054f1387ea1092788c6550d313c3e09981609e1b03e433f84649e1719fc1614f0987e6108a783c7b70b413c161f984209e0707e41714f0188ce146a77fc52f0b613bf632186989df71e742864ef98cfe03e423c845e9def130c2494ef58fd61a22779c7e30d113bc625a8eef826612a2776c6330d113bae299853100353ba61fa84a68e9b09bc3a64ee78c7a1a62772c5f10bde01fc771c3d90a3d3b862f8807e9dbf035c2104edd84ea0c9276dc1f90b653b66088815c9daf07e416e4ed58ec61e32769c2750c5d3b460d082009d9f1f943dd439d87a60e72766c6ad05bd3b2e6cd8ec98f161f943444ec785fa1aca762c3bd1d870f6403f4ec18a52168275fc3eb09293af61d887bc9d77003c0dd4eb9866a0dd26eccdd90ac53ade04d8eb5807a0172759c03f03813ac621987dd19ce03b2757c027010a3ab43eb86fb0db93ab60a580529d5708e418c82f09d5319540e04ea78a6a16c2752c4b902c53a8e01283691d43377c0244e9f801e017274ec03100b93a6e1df86049d3313a474bc3fb094d3a562508cb29d2701dc03a8e310a6a181a748c6770d65393e0298e4f031d3a3e04e8e8d806e0132745c3fb0962135c2534e8981fe111c08f4e49866a115c7244e4d8b7a3932743c5190d31383629e8e0c9947328c1d483b31931328e65183a719353a1634d85009d07195c34c4e8189761a6273fc341067e19426b1c23f1ac539f6126831d1b6539ee6aa835a9cf3089402f4e778bde1ac273ac4c1031d36ce0508db29ce70f1c1be4e7182820632737c3a90f7939b60c0807e9cd719dc27086b49cd31b6c3b783d49ac31bec6b04e678b76179c2da4dfd849e37f2732c62d07bd18ae31586989cc709046bb4e6180fa0f7272fc313051e0b8a72ec2fb00fd396e12681851bd1336e0c28cda9cb3182430385350b6d395e19583669cab17a403f4e538b7e08ba728c0b501fd384e0c08e129c9f1b7c38a4e478796391a66dc25b19b5393629785b69c9716ec2db4e49878e0dd2723c6af1c611b96048814b004e08243724e458a16063a721c3bb07b9390631386989c7f026c0ac805c9c7b0cd41ad4e3b80320d7271cc6530d31365e283842d031e365c0734e378062025c0264e35886603b2719c7bd1ac138c612d86089c5f10240664e2d99ee06ea6d5c13d01b91be60738dab0249003637c800c9c570cac1b44e298cee1ac2713c5bf04553896357825b0625388e0ac86989c431dfc31d4e1f8e12383a70ec787091d381e05781670dba1b9c0914ddd8aa636de19a835c9b63026c02f4d6f866a0d7a372c0530dca07aa6aac33b06721942654c03b044e017a3fbc1730f791fce6aa8d648fe319dc27086b08fdf1e8428642c78d1e164215fc2bf0c920b1a2edc2450bb51f9e1d68ddc8fbf0ea46d847dd875e35ba3edcca912b51f5e0b48e068fa705a407347c9874e0da23e3c03f03751f161e9839a8f831f9c3ed47b38fce1eca3bec7e70ef91ce63f387388e4f1f9c39347a98fce1ea23afc7f30ebd1b063ef86c08f071f7c3c146f78fbe1bda3dec7ef1b6d1aee3f786ba8f471fbc3e047558fde1d523d0c7a30f411e3e3d1878e8eff1e8c3bf47798f461de23b2c7a30ec91ede3e987bc8f6b)) (q (ReplayFast.packedGroup 6 0x175c6ec5163898627aa8b0cd0f1fbd457e1698114a2bb004c0e0515b9a1e1a1a783c5291e0e1e328acc3c50c5d455e33a858aa2ab430408e515384e608c21f2c51107ca1a2a78dcf1b0b411fd63fa86888b4714ac2eb85a2a2a31734840514f8342155a8a6cd290d0a452e32f88cc934b26944d64ef58ef2197c77a51498952190434c51478b9a34fa8a2c81905ce224a8a1c8ff1b16231a79fc8e1102e22dc47f8f3f118d445688a8cb09e7f3cec0a68f3ea28320741738896a27f06e42ab513d8fca34e289dc5d11f2944e640882e7111544de77386b4a1af435c3dd5135901244ce1738882a2632234897c2e7102544b640582e7110944ae40b82e7112144a6234889aa24f1adc35a86752179449633786b4a24702dc06e512184aa181a88fc65b0cc2220288ec46f08d2232a88dc48922330b4c55d511788de22a288acecf0b41382e0218e0a9c9f02147274e8983063a226cbc16d1b2d358e0b88d62a227023c8535095878a4252849c08b21254176048905c8d9f1a4c3674dcf811e373a888c08b031d13561d484d49d6305dc75846e5846a1b923f3c08f0fcd10ee32f843aa10f16fc84346378b9a18da807c173201d3fbe32b8fee9f430ed47d04f8f81423e3a6d7c0a11b5d3ab60138eaca21f08fc0f447df81261f7a6dcc3ad1b7136161208d849b3f007c6cf50f7896a43da86dc4b321b543260d490c8a147010c851509184964242847c17f211d44360bf907aa2170b447e94f99811a3e62884c2ef1a4538960c28e249f0b12d47c24e79813639e277fc5bd1dfd42162b59084a20f0b447d84e9582fe3a5271fc0391c7d341e2d68d06a20b170c2dd9103220a01dc030805f21ea004c1c751058b8616ec881838d071643d40098062a20743bc87f805ea2030e341c583f5066e1092777c38d07160d0c77750ff8022004c87ec20100fa0e2a87dc6970d621adc32382d9095143e629585a0a1ef04cc25550f58d2e43ce09990f18952193c17150ef80ea01dc1008019071543b61e5825500fd43ae1e384431d7143a61fa90e781ae1092872c3d30a19438e32482dca1c3097419250df8f7643763f28686a1b704cc84e50d9851e0b0286bc7a90a89435632f90d39d9232b2868c2ff2029433e0da8f42a19b092c0ec50cb802a003c0e050c9854a075a863c19f03ad43161c48e4ca18718647bf868aa183394408f50bf8136018285ec3c504aa16bc30250bb8796061435784fca00b067480250b989d63cba85bc03f01b942d61a78546887711ac1f4843aa1670ba442550b1896e10824fcc6690cbe19944fc50af81421482856c67f0cfa0de24d5c9a51356172c4d849a58ba217344d250ab813a0a0a67ac2e3043233d2854c67f08ae0b12853c50b07a942966ab80ea9d3b025c74e50a3843242862a9909f834206fa84ec3f50951426e29c801aa103196c8405099866a330284bc56f203942562d7838a9a0b069c682509382de35846b250918ae20762847c3c3094613f2846c801036a204a845c27b0b860a0a844c4b92085180e0c083128c03180403e8602a10f07e411550858c8a18fc3258d332107092c0ea4ff58cba149c7fa8686a0bb052c82e50818da21a7a83fc68f0b2541f628b848b09f141ee251813aa0f3119424450778a060f7283ac16901221b1a839c1bb0aad41c60f4872f1f4d41be673836ea0db145c1ee50478d160fac823506b880a1942834c2231d0e0f8a833c17720cb10cc073506388321a62830cccb20bf3c5c1ad505d8426014a82dc6990c5209fa82cd0470d091dfe21b877f1de930fe122823d187d415e33f82c8a0ab12ec78250538dee1c2a828c5191c81413e2a88592a09b3dfc308504b8cf61192366c6cd0d1541263248464a08f1b3420550458fea34e2821c5c30d3141060b48192a07f17cc359503d8cae19541af503b8d0a1b0e36187e0a073192c3228460a06f164c2c8852d0aad1d5e3ab871e968b2d145d48145169d2d160a5813f16893e7e2a7869895d3196c34f4ae18536090c3994adf82de3e7a56dc4b30d312b6656c8ae115ae050456f4ad995b22b6c0a28ae895b3052c09f8ad8a06b09d41934ea386563a8a583c1dd03be2c1a819c6a30fde1ffa818c4b502660572817c21904f540b617e8324a05712d434c502983c22fae0ef8beaa04f161c0e05025893a0e226e7c6d90e9e373a755c16b1d55408e33f8e7ea043192c32781b0a03f0a3c16f501d87920dda80dc5771a81406603b80750d5e182a80bc3370711405633c86b2a02708ec0438d76a02334cc0e9500f891a04a2806c16f015e03b2805c1770ddd40261a28650a00f128c2315005847a0732801c0c108a603fa800c17501d91be60b780af027e1be27ffc6511ffb0f142d5834507153fee23a8fb89ff31edc3c64ff785960c8a7fac7e30f4e150a7f9c5ed1fe319d43584fef87e63fb633f86509fd714a42a14fe98972147a7a7c67905fe1ad231bc4c31e9e18dc3198fe78b3a352c34f4f4f89863d3c7ef4fe58d2e057c0ae803900bd3f8e3b287ac9fc319fc22d4f1d8a523c742ce4fdf8986123a7eec5cb0a561672702c00f1c093f6e2418f169fb300f40314fd784ba184a7eac1b30a893f4e24286909a6f19d469b4fd1872a319a7e7c1b50a9137660e58dd89f9b32dc3504fcb869e18ee31d8fc98ef2102a7e3c38119592e0e2e486a096f3) (ReplayFast.packedGroup 6 0x197465f51f58f7244e28f9c4a50ca147c61728890a3d719fc07c845ea3c7095416e5165a3c6225a6b4cd69109944de2eb88de8ec319bc358449b89361d848b291eb226e47be40082e5100d47ae25a916b1ddd459624d91650ec147663d58feaa2cb44dc87e4f1b8cba1a1a3b2c84323b221123b0c76521e61d84405876109363c6a3b0c76521e6126c3b0837f103a200440b91650caa438c1c5807d0b0220542eb91390f6e1ff47ca82eb1a1a127434c516586fe205c47bc813069e14a48e48543041e23da879c4b521e51d8624d876123cd40261a1900893af11ac23789d68ec31d9424d876122ca161c859516585d2213478884b1093a2104170858108de0bac8b28844a1c7006400990e2a3c301f403b91e0a27314ac2eb859c8ec31d9424d837f0ec247ac24e82e105c60bac1478d4da27214a417490b3109a20d43338d4d0bae47b62c28844a3d71d8424d8e3921651d8624d8761096247a689c8529069e0ba4426884108de44523b0c49b06fe1a6489c8529069e1d841cf814f23d135366a686a0a3d30d6454147618ec21ea42a1513985d2210a87ec2e72271409e881813302bd1d963b288989e370ba441d4765893643f481381e706fe3c6c8a4881722922004409834f1d82085e3dd87bf0f521d9485a8217073d3c6e24d90fd204e079c1bf8f1b23cf0ba44234f1b85d23c6c42151e585ca211a8f0c27b22b144e61748836a1fb005400b90fca04f43fc813801921c70d1419b9072a04f006c0d781a11b770d6c2ab48f38076017224dd149093623cc71c849d05c20b8c14a828f21c636ec8b8838b00261d34813822a9b7747a46dd8312a1c701cc03d838b00260174813822e91e723cc8a490e3226e44b2871c8f32292126c6dd912c91e7452440488f3226e44ca824c89511162234447846f069e458c69748f391e6452424d8dbb225523ce47991490936479c8e190e31022471c31e865510364794233846b08b620327f0cfe12091438e8a4849b1b7647a48f391c305ce438c25891c721e2190c32a813705ba0c4c44a91e108ce11ac7f08886a1c70b9c4799149093636ec4455049a092116c18990e291e7452424d8dbb2256126c8a48dbb0a0644e48e1913311e6201a8f4c07500fa09bc1c5822d002601726ddc27522b208ac116838b0076006402e807501363b4c6dd860aa3cf193c25282e291e7206c237881d0cb61a243f08cb711e620148d385d70b022052479c28f05c60b7425282eb1b161a8440685d711e620528f1c5d7111d44e68a49139229244ac8a49197229211bc8f191e59026475c40e51e388de0b9c8f0c897111a475e29491d1869e44562a18cbd1a513f8e85a88f79fc60e7a479c67d01f2119224dd14911e619548e3849b23ae44dc896912b232e3fcc8ea81e706fe4454402881111ee205288ad1d51fe6079c1bf82e72336222c43688f78a5611bc88a449b91e6161c45288f30caa079c1bf91d104ea1a648ac849b07160d142c0832505d60b54328865923c21f8c3fc8687120a23dc2eb86a0a3c31ee42d0852b1145471e2588698a2b30ee48ac48f3a3a244dc479519185960c8289bc2fd226e1ad424e8f3f8c9233c2479d1d104ea079c1bf88a111e622dc45e8ec10f6e1ff479f88bb1c7212748c991910bae161445a519190e2199c8f086a09e7f0dfc0f39191116d23ce8e1914923c6205c47f88f311fa38e42588275064a0bac8838f3ea34b0ee41c548f3869e196c7fa88f3238e119c23588c707f646928e3c37f1de61d7c3b991c6a3c709d40f3837f1d821eec3df87a90eca0d3c85a839f0366013c11851e185d60c928c8d1911d81477e896912b1e3644c28eec34f1fd5476e47991d9869e3fd28ebc6530cde449471c86b105aa126c7ff51d58612474e33c86b4a3a3452489a51cf88fe116a8e6c80d23970d3c67d51c990263c6e1a78f1aa38f104c0a8839ea38b0a3c7b051c3867a0f041c55149896a04cc8a451c18276397a8dfd0e30d6941268df817d0302412417151bf85ba0b84324817b08c946f6147830705b946ee17191b985ba05f409d51b78cee19428daccaf083e108419b80d3003546ce264848ea36301ec18951af8b9a13248404d0f9a1e12526ffc41f08420cdc6ff49d3898a274a77dc7891df546b6090815ea35711bc4cf51a98f5e1f2a8d3c66705de1a82783c8ef120a3c1c47251a1861246828d2c67b08b5468e23d867108b5468633c86b8a33f1de43d6519d8cea15fa8bfc8af22fe22da8cdc81505ce223a8bdd17b101d44f689e87faa33305ec05e813aa24f0bf4893519790360b9c44a519586260b7a8c9c2f7203d45fe8bf88bca323196c86f518f91b218dc4824f079e0e3f7a8c6c7e50d15462e3f1868aa31311bc658518785d6048416f5185850e0b7a8c1c7b90f9a18428c0c6630ba21a7a8bfc8b90c6e22c28bec0a1050545ee1738888988b31145e685091891269e2e685d7134d45e616883229373130c26289b892eb11b44ba51618d0a0fac8b04fdf87d63f7a8bbc889110a222c44a889722b70fac7ef865b22b545d600d829722e70ffc32851718cde39da8b7c0f308c934461f58d111d7d45b646a88e111fa23fc1f5846f1fbe3446688840a9e3714a478d8542a2d73b9c73b516985be459e1759044a2cb175c69f51639e2a1f8a6ecd16313e123a646888f111d221e41f5852b0cc6))) (q (q (ReplayFast.packedGroup 6 0x3e1e45788bd11623e1c45a4ed38b820e341c783b9078a3b4c87150d387da218a7e4c5c31da53e1e261849a9807196c86f91388f7f3e1c7f5476388da434a0a4c1491131126e89c8d4b22ed052624d8149220a1d8c32a85c10f7e1a641c6838f00f639dc8ac8017068a0cdc32485570432453c60147638292126c7e487628ecb47c4423476382923fcc3b188eb23b623f23b1c149220a126c3b191330eca19542e08699071a0e3c25c807b1cee456400b8345066e192409d8cf50aad44ce24d8fc9a2e20e323d6cfc90f591d9624d87631e0205241c6838f00fa006489982010ec9453e25c813b05c5344e1f489d48ecb39dc3248ff306fe1d948a786970a360b8c233812105ca22346898888a29f412425c916aa267052424d838d071e39dc31e86490ec6005c03d837f0b861a6425c813b05c6079c8ef47bf8b821efa3b1c7631807161c0a48c03220b126c17e86b7078a0e32601c5c10292475424d838d071e39dc8ac8017068a0cdc33b855705a6385c2448c02a1fb0d0c8e75049a1fa47ba783c2fd0d6e46fc1e285f1232a0e423b1c1491fe6126c1c683c51cee45c435b86490c7a196433b82fd0ec5344e1a78d109807475403d8e770cee2d5607f811c8ec70e3c009801920921d8c17287648ec70dfc2e18699097a07043b1852916aa1eec76081e7045e055c1714b558f5220c61a785428ec7237447788d1118611bc86941498936052434b8763071a0ee428f4763914a126c0a487630b0a17041bf91329053223c17288448ec7126c0a485c106fe1d8c475834f22d91d8e1bf849b0292170c88285c1071e0cdc0098019038620a43b1482d83a615fa414c829105a239442588d91e0e130c1a7820b180520b6416834f042e3b04105820f16a920b64208f51107d20a690f88ee8ec70dfc48288f111ce213446d834f08de0fac20582170eee3b043d5820b216905260a488a48b4714cc8a741498ec6052424d8ced06fe47242c392031e0245ec7f4838d071e01f403d83c50032005c1a18585040204ec8d1908d1a1a0b8c68986490d22119c2d185290a8a1eb43bc91cc8b4720c4414882d07d614ac2eb86632272168c3dd87f90f82478435051c98ec6194c0a4849b06fe1a641c6838f00fa01ec1dc83c5002e161c769920309724722901c37f0b0a44ce45588a122661e948ee51338f0e1ebc90148e9863a2fca3b1c49b22661d8c47486551e021a6425c838d071e01f403d83c522b2005c1a283371da6470410c85569e030ee41c648f79006208e17288228ec71d8c899814909360dfc1c683b91fd223dc40047638ec644cc0a4849b06fe0e341c7807d00f60ee41e280171da6472425c851b08ce3c0447788d923a30fac8ec4f01a3a23c028e4d1c103ce47228e8c3eb1a521f8c3b98789081a102c2478ebf015200b426581230e161bdc0654f0191a2203c29484b91e0247423b1c763226547d6021835e8ec7052424d881d11e212e446d83eb06fe0e341dc8f010ec523a6871838e8b4714ac1f587890f721f6475f88e90b45475e0f382e29117486444551778bae198c34f5133915644cc24d837f0b0222a444f846f22b634a446991f50fc544ce24d913323ae45da90ec34f1e29475e90e837f244223bc46c88e51e0e14a41f58fdf0986079c3c5878f1e961ffc43f8d230cce0bac8eb87c09ea30fac294865b1fbe130c3c5878d0f1e1f043db87ff050e3b047a88d2ca44b14a469487e30f4e1ee42a2820b1d81488632d837f243e14a4910915b1082488e0da8cbea443233c23791d0a43f23448ad88dca43b23c446d890511ce0fac23791d9869e47643bb840aa2ef44cc24d837f2426485c8bb921922b6486e172884aa4330b94420521791124856172883ea42721341728896a267126c899827523d345641c651e185d6475e14382dca26744cc24d8ced06fe0e341c7807d0686475c47788d911ca0fac783876303ce119c7f0911ca3af227c23791d722c311bc32d916111a144ce24d837f11e2236c48288e707d611bc3b1c34f08161ddc3d587630f6e42d41cf8ec10366013c0f3822e829344cc0a491e6a32b0064100517ba3c20e32899c149027a126c1c683b9078a3b4c8954d4d8c924652474c1e711d11efe87191e10721052624d87bf027a0dfc1c6838f00fa01ec1dc83c5002e004c09d80dd02923b4c8c98d0d21c60bac6a64149827a0e3403b838f0026017419b801700f601f41bf81492262161c8cb47bf89361efc89948e982420a1c17147bf827a33b41c6838f00fa01ec1dc83c50032005c1a28ed3040204ec8718f4b05c6074c14386490afe47a429088e908ce14a41a782e9222a21320a4c14903ce47020a4c13d1d821efc8bd878f1d7e051c0a4834f1661470609d91c0a40744e44698fdf11bd47068e082e09fc72ccc2198b3a8937126c2e192031fc643ee41d82e9101543d634b90f51dde0f1487d521185ca2252907c2e511191d963b2884aa1df170c35b91bf078a17c4877807ea41b079c760520b85fa46fa7f1c49b0b86480c7f19209902e170c8f35205890e1472160c28f1e960bdc33982cd1a0a0b027f1c49b0b86480c2e0837f240a47fc1a782171d82083c1058fe2842f0d3c10b520780223642902d1fd0935480e34b902721e948061748814a3ff0ba440951fd8b8620e28fdc137061a12a432386b4a3f31e6c3f051f78a4e) (ReplayFast.packedGroup 6 0x195476a922724a24884090812b1a0e475491f84bf1132227c90b83eb24e21e7490f4ed5888a445c7c3889f22fe22a21cdced5073545fe8bf929f242d45fe8c6878b22fe04848c992130eca0e047ef517f9f6e3afc1c088fe9f0f111445788b7070245fc2c08f86a53f0b2c94d529d81f2415a94dc2f706454a661f58cbaa52f0f4c92145a38b46080494ac01100320d6a91fcf4b1a0a19e491f529381f225d2683c67906120a3c8ea90150bde341c27c84510ca13d7e32a852d1ebd4a461c0915a9f6f0fac7db505989d63e1231ac6390c6a4162366c29505b9103e366840ea51f19342998cf2a51b20ec945c2e51109445e44f911711314826904923125134824943c3c309fd4a0e1e6807e92eb4a0c88e89751301279668889e4a50b499416e528392ee2674934c46b130d3e7e6108b0903c2311a49fc65b0cc2197449f41fb8b4607ec934444589763e7c222528191fe130c46a527f915249f6236889aa4db236423688bea4b319bc17e92491a2e0f2c92c84f8a1d30f0c1e28760888b12ec8748444a49f1a143f587a1243f14341e98892888b347422250e785ca20d2222c4bb243e11148734efb824249b2222c4bb088a48cc9278efb111549ee29585cb0b3d3bee4498efb0ec949e6330865f10e5493e32382fd249e492293bc83924e70b944415143907a0b94443507391aa130446344458976450c1fa90db0266107c21284bf095a48c423380db078613fc91c8445248a33cc3269073114e22a445591511149450e9159142a35f453446d918f898223328a6c4c5098622fa77dc89b1df622728a1cd1d01ae450a449c84905ca224a8a1c4bb084a193c1f3842708ce48d470c812124e6058c8d7918f229a450c17582dd064a49d6124809904fd450e3f08cb70fc61e248a18cbb117e362c46d5273897648d42128e190242109c23391af24e6463e48088fd11b20e048c7527387ce49c43f1914ca35f233c46088e111ce23948d788e2a4e31e2493882e5112232ec4445271908e32ec41f4f9f8caa3e7a937d26505bd49b625f8f3ea4d702647d55269a4ca006c0978cf2a4cf01dc27c5265852a498e14b801aa4c3058c04b8116a4bf309c0ef8b0ca4af0b7c32492569e7f3cfc924525d85fa0c8a77dc3d307023bea92dc249040149660bf9230a49f0fcc927525785fa3434170925584aa1aca929c65f0cc22482928c28f061219e48f882c8a49f193c32382df02fe493627c83cb0d65492e16e8d070ca1354e0668d53031d492617e86b4a0e7170483952478b9a2ba2922c655052a14cc3284637870218da915c4bb24553bee2608efb1959487e25d8467243d26b61e989aca09b41346944f538a56175c7a98f949e9317347a452438b9a1842920c0d702c525a62628968a47f0bdc16590d8a1bb43743e7523d89922ba291dcf811a7148e61f98477083d48de1e48374a46b12ec919c5c11e2148c603c81851a19476e0f391daa45f132434f522d99be06ea8f7c673051e0b7468291eea457121490f522981920572913c28f06120b7a910c28f06120b72905c3b31d4545ee25a902721e5449e19b838e9e0f130c8c04437886e2d5e3be878a928b449c90548178cb619844a24051829248248bd880124120e341e283b900a23f241c7833706864882028c80124120e3c87188eb00320e3400981c300ee017c42388e111aa0cdc1a181490eca3c1c47f84c300a21a5c21282e901ae205a028c6570d3212ec40b8051036a2d5a910c149240644aa90fc0d7084d48260a484b321b6200432b92090d31479e8f38816a2e306e40db801a900305244009171096e120428d83b91e020e2c1fa83371e6145c690f8801071a16148b8837f1156227c44e84c30936228a4e9c4c313a5487e0a488010b0e12148e451ef859e43628bdc4b71e0245ea400c801115146d690d8894a30f19f46a6c5390ca1352e26484c313b520064008149071a0f146a58ff31cee1adc324867705fa461c1c78013002e00641c6865706fe353429491ef097646d434c84670b8620a469787e311161e9c3c487b90a8a3b04105883f195a20f28f7c07b06fe04ec17181e71d82466c3dd87e51e35353619b834324060cdc1a2801700f604ec82485c305c6456410c85572261352e400838f066e0d0c0a48d4d24060e3403e838f00320f141dc8fc904023d2c1a2801700f633b41bf813b1a1a47bc17592191a9648069008844a4332134174881c9a9b20041c783370686052432b9203071e0d141a1801700320e341e2807b00fa33b41bf813b2282300c8cd91c51a9a20b2901c4bb21cd47f610c862ea3e3341416e51ef99e619242bf882d1a0a095c1704cf385c633cc16f51e188f2116a8efc28f1fdd476e17582e0a39f01ec09d5187896e461a8b5d0cb238143be32682dc9003052432b84b321b61a642e18801216742cc40d480182920fd425984a9026e45ac32b869921de17042e190db23b6200440e881306fe473c8e451db85d2052432b84b323fa1a628e7c4672449473665e8684a39312cc1fa841f1e2e0cdc8d1c04106b943be17e90eea32b19ec328516ba2d6052486d9048a30f0ee48bdc4830a3545b6147830505b945ae0a4914f8cae170c56d513989660fd4021803f084944ce261878b0ff63bdc882d1871a59438e2e090e29a97175c89c8d4b1f29437e329828f0ce619422d1c5a30401)) (q (ReplayFast.packedGroup 6 0x1dd43e0925b1e813e1e86c9257026604848f288af115a0fb4260865f08da366c5ab878b01be1f949288f86a3cb085c45d50d9a1b2222a361c6c31961436694690d92412486c23791e5244e048434587e30f12450c6cd9216a3cb479493c921b05ca20fc3b1883ca43711bc099922705ca20d441e8cb107d248563f18773069e102a904d0d9042e486a41bc8371122221c32f91f1836a387286cd28d216a11bc448888707d2476285ac217112938763428cbd997a3ef23b1c3810ec52d5e5ab8490858338743d2421783f60b0410b88dc9f9b3f343e542178582085c470496585d647b2492c0710f0a134210bc217220e42d22a3c28f23e2436210bc965058242d492c88e7119e23041f684c9124a21044588381069e123c10b878b1d821ea41058546a3db19941f684c91ef21a8a704d12525a213e24b2c965220e3e1432983fb026619c47d4828f09d2416425a84ed1c124a9403a8f8509d204cc25a90d78716004c96d4965896a04cc32981fb216a495c34c89650b8d42d6160888a92cb04cc96c864f05be0bec32984b50d324a2496390f6924b12ec904449b82420572160c49b220e0b021f8c3f105161f62160c49b058225940fd892511e24b9486b89d311a20b4419182eb0d461fe43c488c31f8e23aa492c49b058225948f690b509864854168832305d624943fc87730f12231c90f84bb116e11a4962c34f1b31485685a82d106460bac26182c125c61a8c3fc8789242a06d47e3883ca16b23fc29488cd109a0e04656878b0f1a1ea43db85a10416151c85a8349245622f290fc8c71b3604846908f4ca42b0b4419182eb09860b0497186a31afa3ef2904d10b0c8e4b82492cd8b1a4624928f6c96521ae126c46d914d11aa47b446b883f0b0a234c8bb87f90f4e433a8f6d1ed05d645e28f6c8db0b9a453435287fd0d960b447eb8326a1af126c4b2865303f604cc25a92d90d32193c17182df05f6171c8139209258a38227a6c8c7116e3cee9148f3a912f3d342cf449b92ca435c90a91ed12ca435c90a88970986224c44883810936161441451eda5ce130c172876511260e0424d91eca30b04848c25215a5ba485a86bc96525ba435c90a82e5243e211a90ac96525ba485486bc889243e224218bc7cd0ff2184c18b86a4842314a430982070422435c96f52e785ca2132972c6650cce248a971c6650cce21ca970c0d7090a10824b4c4c312d14b7e294859ea5bb25943298133096a4b743388f8507f613b427484ad1f520e2c1478013254a01d496d52dd896a04cc96c864f19e60b8c0089027246213fc03b92db80be057a7d4cfa919e5409e25a8133204e12aa96cc4b502663bc42569231250d4b5e4268f3b10794b56295866b0b964b4e0e58562a5a3345c1e5912496af2d5c21c52cf878613e27fccff90b394b3600c840492cb259493b50f5a1ea3e2a965c1fb24191fb625d81330fd94836964888c9a230e041a78d991a221ddc09087b7241a0b8a95ecd5506b9259692b8133257921964b282e510c94b261728842a51f39fc1be517b869e36648cf85489c5b117c23083c709f9341e716801b066a155a40bcdb102bd111603b84fe83f7341c9618133251e12d48bd923103f6111440b41fba2f607ec88384b51c7204cc91892c789fe4b1603b8fe4a58704cc92b9276a583197c76552bf80f60f72683cd0703f649dc95ed10724b14aee2e484bf0ec14ade03e8255256d4ae609583cb09f14ade74884f90d6d1f563ea850ca56b19d435952b387fa46da7bfcf7f0c3149c630987cd24e21f2a927c3c30719341e9278d06a563099430952af869240da956c3fd0ca14aa62e6923aa54f35443a552718f7232dc7a9524f8b0e227c452889d1156484631b88a6a2a30b9441c50ff810a1b7c75650f58f161dd46cc4f49849e0c923eac7a10fa93cae1e9895892030f4c4bf48fb807a058247ac5cd234d205e2d1864f095a0f0c1c58013066e38b495685568f37168c0398fe48b470b8c79582de888b04cc222917b096a0a3c95685a28da30c248f7440f8f361f2a0fdcd07026607ec425840f24ae4842207cd0702664a8c0fd890111ca0f4c47e884b120a45ec2e684bf081e464c43f92ab0ffa1b2c1328614881f46d40fdc4451a0e04cc95184b524e21b4485c922724ae49e4946846f03f612fc92741fb826612d425490f109560f9c20090f521fe05740fd80c90692103a368d271088a341c09992a3096a19548bd84bf255e464c7a4846f0da2205c8a8888107a619843cf4817a326205c95346d182664a3c25a89030cb61b4447d8d2d22ee2ba417592a911e93d2625f88b7117a3d2445c52af8d324ab6918815f1fca01d403b8d0d1cbe440c7045271888a445c68381331116495c93887fb0fca464c6588876a4e3341c95188e311c245ec93888e6a5571734333869ea5530b8416f85c91a0a193c324857f238612b2953c3d30f3d3d2632d8f48a4af0bf492b52a586263432951c4b524654a861e1838a8b470b8c16f82530b4545ee09984b522f612aa938c4bf248d496e144800d801a032a90fc637242545fe0cc86c10e5a07a277dc1a124b5341e45484451a0e227c88b917f1df622728c6c67724913bee1f5918d1072229443783810cc20b944418ec91df54636455929111493bee2478efb092945fe22288989f0f32c44384ed58256342a683c445222e) (q (ReplayFast.packedGroup 6 0x38c09984b505be0bac47888b31e76230a41ec46f11651e364eb846d137902ce965800d801a02cc470476385fa495c359812b0f1902ce43c800d01660a3c420876310ed20de2338ede801b003445246c385d60b84881815e801b003468e887901c61b0c237883710751b0e07186c310f202cc147883d107e213441d83811ea120f6685876311011b0e0068d1d0d851fbe68483268d8704cc25a80b30c9e12b41bf800d1f0a12fc82c8879051e1fbc426883b106a1b0c8c447ef801a416443c87ef08de20de45e865b106d1fbe059800d20b221e414787ef1a1622023f7c8790ec7198441b46c38fc61f843dc8cb71d82476c696421787560904038400d8166003432787f510f214a41478287042e49e43b1883f107a20d493f83ed0d851d8e059828f10f249e410b927f23e10d361f5903a801b00341a688790ec6363441f4763869a21e4059828f0ec6212a006c34d10f202cc147813d251a49cc006434d81660d34327813325b23bc427784b5095a035c3f748c785fa495c92492b90d651fd6099925725b11fbe25d91008a6f14dc84d46ad89d21ab22a3c13305bd126e26488cc816702cc44f4351919a1a22059c879016611b42378351118e347445b435186a221e432d80b308da11bc41b87f48423173410843518166085c4918d1d24fd02ce05987ef10f2151c1a8849b0986347445b8d2907d623363f187e10f1232dc8828490893721e43f780b30a8e0d4449188cd11fd0d46245813d118e41cc3b288ff1a520d443f188b70f1212ec06b849b1b350d461f68d290fc61fac3b987891e2a1e842068d9b06a2143c05480cb20a6383a2a3c5471071233632b83f319791d9632f87648a8f02cc3f788791c3a342c25d80d702ba048468e848b12560bdc7a582cb247e151c68291af119a196415f83ed01be2d5a3b2c76519e1387643c89231a17196c8f848378a52488a3b2c1211d9502ce43c80b308da11bc3b287f5907a347441d476590f202cc3b28d1d08da450a3b2c879016611bc94540b38eca02cc68e8d0a8efb0a3417582df02423b22146c65b0fe902ce3f788791e9a02cc91388370242259c41e40b3853214a424591af2426196c8a18e1d07da04f48f68d8b02421fe43fd8cf30fb21df40ca80b308720a343878f74906f0b9441b4f4d8fde21e468587631b19387617582df0242259a6c6c4bb107a259c0908d208ec749e41728763110d342e3f78d1125191fbe3f78d1d10f21fbc49184e911aa14a441f865b24451fbe6858879042e3634356926d1c3a46bc46d88d50a5220fc9128d29222a1fac1c987ee9c3b235441f82fd247e0b7443a81e719621f8c3d387b925be17243598675219e234a6c6c89d10f2248c09982df05c604cc0f382171b1a11b488e88ac9b1b0bac25a865b1e9a1a243f187e10f7232dc7608d2d06fe12fc2554d0b9a1613a490b4d0b9a16363490b869b026612d416f82eb1c3a20ec91492d69c3b04cc16f82eb096a0b948a18f3b110936364918d0b8d5a485a65ec2fd0cee492c74844e9826613a467946ad82660b7c32b83f521b64b643568fa892cf11b4960492390f2038c49188ff109a11bc0da8cbc925706d493c8e1c9247038c45e48ef92ce0b9443344e98266006425a8f8507f613a41c584ac90f3085c454434d896a04cc071864f051e4b6477884ad09d213b4952807521ad0a2e1fe8f608513130c7db8d8d1a45082e16c82c881c707ec07188dd0416038c0fd828924ae0484099828b069a48fc144478d8bde342a1a6c46f069a19dc92484bf0f1a198443c478d88de3b24468434d869a24ac9608922869b19844688ecb11850a2e0fd80e311650a2607181fb108607ec071920e8417038c10b81fb11dd038e071867704160a2492b82fd24923a4409584f3108223842e482111a16238a144c88b0417038c82c813d21b21e3410582890cee11bc41f884707d60a2c7de8834851714a43308cb10fc61f6414382df05ba04840f3907085130c24006c46f107e211c41a83eb0a52198465887e30ee61f646cc840d05120a2c1a683510019082e86c878d01c63e2c85a82e5041542d67c590d90f1a038c82c867724923a4425f84f324ae04ac090846f216a0d3c87a50b58b922354685821111ad082e82c846f11120fac33b889104163ef691392210242079c838918a8417224482c846f11120fac33b886d0cc214a43428e1d0fc6082c3ec918520e13e2e17290d90f1a0c2417e886d0cc2224423791f090970b94444478d842e212c3c682e521691e3686c80e31f1648241f582170cee495c9248e91024212fc248878b0f1a1ea43db85c91f7a23f2904c21720b223627c5c2171096085c17282fd11293b267648f8aa3cb13cc35850d981c619dc946925705fa492409586b309e620ec2e490d9116e084610887cd0f4e1ee47decfbd04164b7a86ccd0b117132f665e868aa0e31e243dc849125be3e1e25f85c90d7119b611a907081c7038c460866d21b248fc0718f8708d6494c47091f110813e1e10b88e48cdb22c4071d0d91f0e038c237923f24ae04cc09082fd24f219b446388bf0a520fac77987890f721f642488287097e0b7435b88cb83ce1f062e4859e8cdb11bc765887507d211bc90a8cb081c73e1c86c923f24ae04cc0908217027a232c46c88fd10fe44741f484c11b3614a433690f516ae1e2c1a6835101c6) (ReplayFast.packedGroup 6 0x1ca438948d583f216fc1479221237a3d8416e83051c6201fc3118057045912562df852f03f216dc2d983c507120d0c23186830caa125431185eb0d3208b425d805702ae056471b807f05c60b840c0864919b6235224ac5bf0a5e07e42db85b3078a0e2419b88650d060b4c1a1801308c60dfc475807500ae08b485584950be61642491c2dd12071aac32848fd82420b5c24984bf237d125602b822d04ba020403980750d06172432a879b0c1213f434c82e10ab212ec09088ef08ce23f424a89230c26240a24ac7cd0f9e1e243f28eed0929248e694908109861f8c3f487890d963afc30989ca91ff0bbc69f48fd91b634a469f87e90d96184c49882ef12dd23be7f0897518de31a463f920b161123ae432852f0b7e07e42d985b7078a195443c8699118e0b8c32488ea90f317ec03f830d10f123ae34186550d3212ec46382e104b6336c3018283045a01340ac88d5a0f2045a463c12b02ae01fc127822c90cb07e429785bf0b6e16cc1e28865110a0b84095807f0bd617dc136822d02ae38e42c848b78caa40aa44bc6830b21221617c8e5c90f304ac17048778b7e21a625c869890cb015c139822c90973bc487b883788020e2a3c6c5cd1a051e2e124827e8ec725f4235898a835f06bc00684b90ec6193c4328ede8ec71e2c43281af0ec620dc42588690f19212e43281af1a3a212a400d24f10011e2e432800d035e1e2c3b148698cae003425c8fc107e619fc06d92bd083d21960d784830019213e09984ac8f1b003425c851d0a461e341eb8500906f00341fa813319e6006441b484b801a12e406b8e19084e058c7ac92611f5520fe33189dc906f12e486d8f2909591e6e03a807306251e2e25c86570d321e2c3cd86471dbd1e6e00684b90d661874291478b861a0c2c00684b90a3a3b142914763801a12e40d78657106d136619a8378869b0f5c76142118a5216720d7c8a50a52003493b81af0972084432782870c86192414786990f36213c26c878b0ec6213432d834d10b51d8e43283eb0a521d8c1f58529109622023c5c4b90c861a64324884f0f1620ea3cdc00d0972084432188368ec7196c81d4211a4ee06bc3cd82110ec620fc41d47638f361d8c3c591d110cb342c46d478b9a1622f23b1c8650c7a1d8a108d277035e21a43cd821123a2235c3c588da842320ec10888b890d3003493b81af09720bf416e81e70d161f8c3dc92df0b921acc31e88368f3704cc3cd4865801a12e436182fd064a18ac68a8fe88f17451c3c5886385d64382425c6611f9520fe688883e8423084445e47f58cc21efa3c5c5cd1f0234a20d7c00d097206bc32782870c861924147878b10961a648da884f1176136447e887f11b224141a7852907d6199c31d44d9897204cc77884dd09b23f943f783d90fe9213e17e83250c3e1aca425c1af0c86003425c8836908f12e440bc47d1f711e2e00684b91c72171c243864309d11dd626d8ef0835f06bc3ba878b11f91f6617e8e6a8f1700340d787750f16205c3ec48378b8e1a623ecc1af0eea26023c5c4d71f091dd600684b908f638e42e3865309d3390429141af89d206bc3ba87d90f16205c4f089fb13d60fa41a784c908161dc43c3849102421e6a40bcd1111b11fd676c85228f17003427481af0eea12e4099878a8fb313a40d788ba8f37003425c878b99e60b8c0ae815f00223e5c6d88597064d1dd645d877511b2344447e477582661dd42d1800d097204cc679801102ba0b8c6828019204e136440b85230716041408884ad0c8e0b123bac00d097201ec26e8eef21ed06be00684b91c72171c0d78775025604cc25c8f37090e14041eb85228eeb003425c8e3905be3f9417d807705a21fba0d7c1af024204cc3cd88d510ca23fc3ba896b05ca21a23bac3eb099212443c5877525891e6e0d78133242e1e6c688895f05ca218a3cdc1af02421e6c68887d912ca47ba3ecc4c907da2214248878f0ffe4424172884e8f37344447741af801a12e471c8cf305c61e6c0d78cb521bd1e3609592308efb199426483ed1ef21a7a3b2c0770a011b0e186812b05bd166e18585f10d6513a600684b909d2495c17e832502560b74124820100223e5c0b1859b0c7a1a642e3861f1a121ab627286b68b370bf416e832504920c8c9248de90b2f044429144e989d2165c4238d111075165e2cb859b07d60fb44df459b916e0d3c20587770f563f3a2cbcd11251513a6961921686a312e477286b083f70fac86940e387d60fb44e140b38616495416e400d801a02cc0fd88dc816707ec00688eb016634740fd8351050e21e400680e311e213a441e88d11166130c1f5859689d307ec43c800d107a07ec006887901c60d4447880b31f0a12fc32d86890c9e12d409984ad0fc232dc36186a2816707ec05983510c920a1c3278879001a1fd42cd88c7097620dc46888f11186196c4e9868907da1f8c3f087890f721f6465b84e91959166e00681fb06a2193c05987f510f2192446388f113a61e3446882871166230c1f485978cb61a248ad87e30fc21ee43ec8cb709d3166c2cb889686a313a468e81fb09d202cc3568879001a0d4423688c286a32344461865f0eca13041f6835111e113a642584e901c621e400681fb11e220f446884c30cb61df4459484b801a07ec425887901c61e3447889d311a2196c45988c307d20d42425c1fb001a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8489986350a1e24ac0bc8af7162e03ac68c829b171d2c5e5d0850917292bde37f8ce50e2e2c5c5f18be11b9e2bda58bc509031a022c58b450f848e1a74287850d02d6024c6ae4d19814e039a31ac65b0d121f8439b88af11a621d431a8d189a0f003425a8d8b03fe1704297855719f216042d1865505b20b540ad8041020604446dd8d0721c6355477f8681217611726c5c52f0b8216cc2db85e91a97438c1c449f984ea08c22d1c5a31a9640d4193926b13f1352e2e08d4b0b46195434c81571b160bac25d84b510d20c746d1852f03ca155c68283490c5e172471189dc9db30ebc6514e2399722352494c9171b3224a26d1c5a30caa170434c81571a96362c434858105d622ac47088a898b3316458c81e1186d362e2e082df064a193413a80991f56155a6a5c5a30b82195434c81572326056425d84b510d238dc01d8da319ee0b8c17081bb0c9e193417c82fb00ae079476985531a96045c2449263068e0dc44424d4b852e19343278e6d01fe49941b88346997b16640f54beb86860e224eacd4b1329168e91a85a290d71a8c6c58d4b13a90b96172886a92df256c17789108b47170432a8869222e168c4fc80590b82195443485811c6e3b642ab864b0c9a14c42998cbd12de3ebc7118beb0035388e326864b05a604440858d1105b2031c00d496f92de0b8a65ec0591c6e32f4711811e997b38dc1698cbd019e006a65eccbd00353b662d189f903ca01642e0865510d2160471b81b70a9a3b642448ee505a6388c65a493d8d46348c49e4d8d8d1624fc3f0873711c2220468c88f891c332e482284bf00a243dc6c688e0996b32d408a801b08963a242208051068d3b961478d0b9a1619fc32883fd00353b6610f8e371dca3b6408f4ee58442087c71b815305c60a3c16990c71f3d3b661698117051e0aac16e49f98b821954434800d0a5e155c01d81bb12de33da3b2c0730ec920fe4fc883e9d9703e44f08f0b04ae0752764c153023d3b0e12d860a98b70f1c1bb4b1d98b630ec0f08b1c9cbf10cc56f4e5d813234524ddc4c3137532361c38efe97cb2f94646831918b138b607980c69a2703cc08b40e381c6344a4e4c0e31a262722470d13711c104b609684a89c3b157c7514e19881626e26cdc4b523d1363694084c30bae234a2d1c5c10caa3a042d140d381a604bc0ae45a38b02168a484c909121a11bc48845a38b82195443485a3001a14bc78c85b71dfe17a401e8e371b46188c34c84fb00be12d40ac835b00e613f46cd833986720b4c14789cb1aaa0acc08b45a3807a0d6c0f280570b8219544348e370aa6168c720862d18fe05640ab822b1b1a366e7d789be9b1b0ce419a82d3051e272c80f8d55057a045a4bec12b060e25f22d1c03d1c6e168c317826f1f2e1a640ac815705c60b84147860322bd2d5616982ad253a407c27b812b2505168e01e835b06720cd400c8cf910d238dc311869918c208ac0ab8df300f60f2c6c68b5505be35542d1867f055a25d44fd4b558c920a3c22d82d316a936364e582d3137d34c633e8d2d852619425f5c48901e6033c5f580c695f305a436349bf937e2be48148be69a2b2f543174d11a53a1222685c67f22e50a4e14882929a0b00f46d84d038306047267ec67f01f238b4230807b06ed32f60788116996b03cc08a4bd580ea01dc30549bf97aa26fa149c293003531fe1de83dc98c309640ea49bb898a27524dcc9b9137527764c189dc98bf0f743174891a2ca2242624cc7d0d3a317a585cc23189207845854beb817a04525eac1e303ba2bf25d8cb6b18ee0e5463d4983936e46ac4c14b5781f247ac22e83fd06ed2c0e85d84fd09ee060c82b49fb98422fe40ef8b0893df03d408b48d591ca236426188d493c319fc69849df96c63f4463249dd93ba1a2c4db49dd8fc61dcc4ebc9971b32260a4e9c0f9057d272e7868488938b256c4a5846f12a124f6331893c93873184623831917a926ee4dd84c9138926fe6088beb160526f6621848d1761262e340865092fb03d40c3496f82ae1a624b5c7390ff5259605c80bb0ca1257e2df8e38924712d425348fd839633f2477c489022d2356455892b1151231e2618994912b1a3c6334879839627ba439c65510d1219602b815e8e4f100c2544617925622242648886892b1a1c69c865f0cba277a0f2c52f0b7e07e42d9886503ca04cc25a90f105c2096c35781851cbd0796432852f0b7e07e42d985b7078a19542318389066e0d0c2ab88d512be07942c385810bce188c2f582d3218e1a6411684bb00ae055c71b82e305c2192466d860308ca0a2624489751f3d07964af86550a5e16fc0fc85b30b6e0f141c48343066e23542ab8463051217cc43c892300ae08b412e8591113a19240d9837f0b92227c45383d30c2e1f343e787890e4e23f465682e10d5e43f446281e510e50a264af86550a5e16fc0fc85b30b6e0f141c48343066e235424a846310ca259425d896b0b0617dc2b688d911de122448288c70f360b84090887f112a22ec47282ef0511231e463807f05c203dc66d846492d718247188075118e0b82477c4bb05a62364482896b045a093c8558ccf05061564039808109fa23ba4b5c4bb00ae055c17182e10c92336c22d89751a9631fa4b2c65506c5257e32a8876892b14bc2df81f90b6616dc1e2865507120d0c46a8869092924ae89e8ae891d7) (ReplayFast.packedGroup 6 0x82a19cc92d22ee24ba105c4b9222e038c25c85c1041614c402282e50b4608bc7d78441127e1a1c3f1877304620d240f284b513ae3a3c7d789fb088224fc34387e30ee60d2432a88830672032420988e105de21c2105c4b9222e170417285a306b606e41178faf046200dc06a81e5096a0e3c02284b913f612242a586550c5a082a220c28f13c1082e10583391612077c61043398672110432882db02b5110622081148673113408a420b96a62fd41ca8bf6808b22ac17281e501c60b4c1478339097212d42d185c10caa082c02285310aae2c6c24484f712ea01444be8b5507ce191c19f8961045a12d425c84f7092a1f8c3b98b0f1f5e0144147896915ee0b645f2828f05b20b240838f99161a0c645e381e115e92c3669f8b0d184e321c1db8e1c961f386464b4969989a2d7c1cb8c5692c309bc6d98623079a1d32022c2e503ca038c169828f067212e425a85a30b821954022896112d215343288405025e2bde58782de92d30a3c15682df025e2bda4b0c2e5036e06e407182d30b4617044b083ff15ed258607c828f097212d467e801b022204bc063420b85ca079407182d3051e0ce425c84b50b46170432a89c51a52082c57b85310aae2c6c24484f700a22d541f3896112a225a4652839716e12d561478b1b0ca20d1c156837b07920eec8fe82dc963719fc9564af7a2e20112105c12f019e056a022c28f045e155c0fa8faf0c961914022801b025e033c6fa4045851e035402281070416056a19cc0e305ca170432a81e506722bdc455433985a60a3c25c84b500260cd46aa867f055a13dc16f8155067234ec0268b1984ee345257bc2e503ca33e425a835b071e06e457b4b17916236644674af78b461704172822f1f5e079407182d3051e12e425a854b15ee101494e8b0f85d6238257bc2e50b4617041188277045e07c407182d3051e12e425a86550ca236cc31190ad16a925863f187730816258c4b084c311992b9e2f585b295cb252c235894c95c7135c79749bb809a045a4dcc0d71fb525be2e08872927b0d541fb8424925317942d946358b8218d246ac5c10aae010446a4919830a0b7a46ac5c111aa36ea393c3bd09fd04c60988726918f0fec7f6486b80fa231a42fc249049e16ca172c2e52465214603992be85cb12e400684b5123221ac6a58eff0c42214414785811b1607fc17284bb10be3b2c4ba48bf85d632e242fc919097200342c084b510d6352c25d8eff0c4221441478d8b03fe0b942d18ecb09122ec2428c4b9001a12d46c581fd123221ac2d18851127a22fc01f812b02b5214607184b5097612e448c800d0b0221ac6a58eff0b92170488b8d8b05ca14bc2d185571f5e214416c879b02b6035402689be90a30d2425c84bb096a484c428896f10be31045b0821317e1214684084bf1a5242043f18773110623fc4948c450986098c42842e58972003425a891910d6352c77f8621123212e40068581096a362c7d781fd15c60a3c43584bb0b4617043178b0312fa22fc172846716ae25d245fc93d006a028c03f42e595c60a3c48c84b9001a21ac25a85811b163ebc2e0862f16061724071852f0976168c32a855706920b9415682d91aaa056c06a8dba85cb4a746889213117e256c17289bb17c922fe69490810fc626e43b98d9908160fa445f4ae381c60b4a4f2c0791ab124f66d08d8a9233038c25a84b9001a24646c5824904f601dc6d080130712246e3118efe923314bc2e085570c463bfc2d9833704920e24463c07704f5038e2e0865510d2170432a8e810b821954071869890d717042f491591dfd20fe03a807d18bd143e31185b28927005475d40e38926168c2e0850f04ea40d411683250e1a0b640ad810d0192040c088911705ee0bac0f280e3136e1ffe2c0893f0d0a1f8c3b98d8d0c72103445e40e38b460bdc17d82eb096a0794249878f05d616042a988e501c642ec31088c716e2325c1cc8ca681c709d47e487ff01c613f23ffc7ff098631623ffc9eb13d224cc2eb81cb1871038e1dd83bd08ba20fc4c080e3133a103479c886a8f1f1604470469f9232175c48d450fa22e003429784b50926168c09e8d8b1b42068401f858102b6048416c82db06460c9476a82cb04f2188c1d18f9106fe143c4db893f0d0a1f8c3c488db1d7e22f2287c2cb062a27944ce899509863bdc488878f0f12199c3ff879d0d3e143c49e49e59a521f8c3f2878913ca22c475f88ce93cb44cc44e44938b821954249869893bb0cdc00d49cd871e14c446ac3370aad124e2e085a313f2124c191832704f212d42e0800d0a5e362c2ab81ff05b2188c7c8815b21c601046dd4635802200646dd44938b8216042d189f9096a00346c58faf0a5e155c1a4813d0596341c1928e8f0c5a188c77f837f08c6438c1ad8389003a01041d183c302b6048416d8493222e277431a925f17fd18d631a8b191816077c61b46358d3a303458d81df1871124e16584670912042c21489dd0c6a124c4f289cc8927196c34487e30ee61e244948ae311aa124c46748d58d3a2b9414d88d5171d2b965cc8ae703be2e7a571c65b0d121f8c3b9904515ca23545718b8903be2e32572cb9d172e077c57248d582ee029c68c86fd0e0a35443cc80cd1b32134231ac3150c6a2bdc46a869d0a1e1e743c4849313292bde4638b0f1802077c6144635862a196c34487eb0fca)) (q (ReplayFast.packedGroup 6 0x194c32b8833105e20ac160882695cf18fc3498ae6a1fb195c44c50f589e639da7d4c07f02fe3ea2878c0f7022d43862df85350b65437633592d2a1b302dc88650d780ae08c2869c25d0a891f0629287c09d03195c74050cf8886337285cc25720210d0e1a1849f0721225644a8c94a16b3c547794e3b802238ea858c5f321a142b62e28230a15717cc3b0509d8cee13d435a509b87960f0c753491982fe246283fc3fb17d541e6284819097a3023c0458bd0a0e7023411a80709d67067c759507185fe0c7a82ec3f320af19fc81dc0f908c12b6e32b8ada95d3130c57450298cbe13043cf50278906109a6a9c0a702d2354a7fdc4b1097204ea220c031088136c601d8db09df30fcc77c42c187d614a41a7854307020b027e0cfc1096e11d47f6c041083d3f861f68fba9fb747cc1714f9f8b7e07e417082dd0c9a030c88685b6974f0f2c30349298a6a24a25a1cf9f174e2d0a7e8c62321793f2e05b80bb09513ef625d84249f6f17947534fa98d2a05727cfc14b16852d060a5813f16813e66300860507961ad27c8c3bb06f524b649686b49f173e2c534814b14453e2e0a2813f14492dee5bd8b32969b2d345934b859982004c0264b8188ae03fc00b8cc096f72e140a08b7a969b2dd40a08b8096872d3409f8b42974f05145d34f85806a48b27bfc0230091181e12d86069ef7007c0294f79815e039a741c4b71d053dd61e184a3202d3d861e190169ea3069c6f04f4d89a20294245813a86770cec1ae4f498d06164a79dc2391ab53ce62b586509e5f154c83f4f29853603aa793c71903253c3605083de9e1710bc2384eef865e0eb41b44eed803e0122772c07300f60f7a770cfc1096e120c08f851d022e108416581831dbf030407f4edb801e005c1ae4dd782d2375c0724ed99a76148a76ac5bf1e5939160498e449d9b069c12881d29d97027475fc24b05053aee1e0833d06f93ab62e8913b04d21f4271ad0851f5a155a716c3372541388e1db83ab0a19302e2de8c0a9c3b0edc2f14e198b8608aa6fcc4b109b612a26fac25903b1379e25990b88387010c6fc81c29b9f12d471c4da38cee1ac42758d9b87860e223c9c4d1024a1c243c94d8d8b9a362e3df8211072618426aed1590bd216c25cbc7b50ff91ede1c384a68a8b14a43d587b7172e151245fc5cd117e0c9412e923a9ab3460c2ce4d4b80862772688c48d1759341e0fe81f1001933f60a9813a996b15dc27d4339804202a409f808b024a0ce40244ca7a1920df494780190562075a652c177085a346264bc3b31cad321e1d3842f1cad31e604f81851bcd31a61d6832f06cd317e05481670249315e283816d2221313605e910c98930ee485f805d002600ec843838a8deb008437a4c4582ee38d2620c09f1853145c63f4c278b5e4482606c09b077201740098388981714bc2d94c018bce16ca5ffc4b321392fde29a8b8c97eb192432381331d9a3bc21f7c0a707de10e25f8c4bb1dbd2f96821800c85e71d041794be3811606345e3cd8300912ec60d98f42974343743094b9f8866308a5cec28f1dad2e663d387b91e862e5e96f81b303ce08aa5cac5e71dfd2e3e5c681f921dd2e362df8eda971315f46304b71804e41725b5c3a71b9d2d8625f8ed8925316ec494484f896a213a5afc4bb25c12d5e0428eac95c712c45714131896a04c25aac4b31e4d2d4e25b8ffa961f19cc167897c961b05a468c4b0b804a012257bcdcf19ca1f4c00480011ef52bd601a8d2493f721a400649e184e609b403f487b896221ea4efc2fd064a09cc92b49d78cea17fc35949bd9efe1a1a4bec4870d2125a6020835a92c31acc12a80b305c2030c09d4955890642c2497c5ef1dc124b6181830100fd23861808f490d652336241851c90f7136c28f48758986348a3ffcf4b05ee0864192478f80ae454a34fc03d0082056a2d1c07500ee181a07ec0fd08c2316c22f457b8c8e1924063444da4ca006c067812f07fe38b2220c09700bd0dc64aa85d712ad0ce638486d485cb056c08f811508fa3d62105c57b0ca105561dc83dc81a712ec069801a808b48d42c088a9008a48ca071c5330c69011602284b9096a0b942d181e504160554071848912ea2dac63b839718d1038e25a82e503ca055410580450972168c2e08339037206dc071822d1f5a110422691170b820b942d1822d036e06e40f28370889b14c4226801a86e31a7c1fe834706e21d3409582e305c20a1c1758d8c8d3f499400d812f19e90556927814881c712e488b80e30972170417281e5067208640228faf088224fc34387eb0f4215346cd81f1036e06e410584b50d3e25744cf878f0c5e0f3c4288e150a22143418989c3196a03240aa87ff063226f446d478f9be60f2403d831311991a7e19c85c109720b940f282190a9a366c0228faf088207c40db81b90416038c25a888311c218bc4288e1506261a7c1fe834706e213f4585878f05de1a7443d8875070231e2470c5c91be60f2469f82eb119b125434fc01b025e49ba24ac3fd068d0ce610582e503ca011407184b9096a168c2e0822f0462155c4e68faf0c9a18b43119117088222ac49f86871106238417582ef13be0ce4624869d072631e219cc7e1196e420419c88cd07d61a7a226c64d0c9604bc0678e2c84170b9402284b90b461704105848912ea154c11782311f5e3a3c4fd420b8aa6) (q (ReplayFast.packedGroup 6 0x143c3678a83145a367c09e814b216e291a367c2190d9e195432b91f48a1f195c53c8a93144e367c09e814b147a0d7e02080dc81e70cdc1b040f181de08848b98a9281df18b41378275004a03bc0788221152e012436d80f307262a52079c221152e086c06785c30c1a1dbc3ef8a9b078603cc31f850f071903ce24584a314d6059c32b804906721b4c36c8a3d0dce1c6401c80dd027a39140928a99015e041452940f184ea09bc31680ef004a033c34a86570b8618340788a31144e086436780490db61dbc3ef8a3501e60f2c1c98a2f0712122c2518a2302be059c19c90b7143d03ce31f85b325420e4c51740f1819e080c0788399152d03c632b8d9f027a052c85b8399149503be53c8a871b260e6451240cf8caa194c13a825d2196033c07780b5016e03c4169829901e6294c5358d6519ca1b6454786550cae381490a40f3819e03cc047808b0c5a2a1a079c0f101de0444079835e8fe70974306862314b2299c1d5911286bf09d432980f105a60a640778111016e02d40678a7714ca1fcc7bf40f38d2a194c32b862d0a46445a078c0cf01e2022c53f40f181de02d452d80cf0caa03c43a68a7f0746011c0528017001e194c32b826f0c1a047488c8ab906be2acc58586d30db61bec3b787d307aa10a4281848881e301ec07780b514b602dc538865521962a4406780150d2a190413780f1030a2af42548a7f011620b45598b0b01e61b4c0cb86fb153e359414c8d90905b005c007903c81e7033c07780b50caa432c54880b714e229fc0458a5b02de008c052801716161b4c36c86fb0d7603cc83380e7065a050455a8429156e28ac1be8ced043624a2079c16f19ca1c0438c80e71cea0492078c63d0c860b0c0e9882c81df18b4137801501e2190c32080ef018e05f431e82750ca6033c023811505a60b240ea817f15a21a5432b851f0aee272a078cad1019e1954865801504de03cc078810b03a62a44416c1df153d03ce32a90cb019e2b44137874d2232447400b800f0c1a03cc54b83a30caa18f432986570c820d7c5498b0b0db61dbc1ea83930a062a5424483c307821192079c0a50caa033c568826f0e9a446488e80f3002e003c00a865715960d7c1d186550ca60974311858f14c220b4550c6d31efd20b632986550b1e0e8c37d87a303be2b2441683c10aee2a8c1c98aa0905b156431f863d0c1a20b414c80e500d605dc0ba85e1051a194c4544ac98ab22b245548ea30aee2b32530c55914c215dc0ef8a549597033c568826f0e9a446488e8017001e298c8a986d307461954329865706be2b14311858f15aa15647518acb07820f1c2bb8acf15a62a940bb82451f39454e7bf80cea23b023c0458a86a23318f432986570c8237b46f483d722de1222568c0f3019e011c32a90cb014a09d454c802321e20a64078811b14ca44640728ce50db20124047862d15a144660ba81df15860aa455350f18ca64462079c0cf008e18f4320846722a643c4079911d0e99454e23380cf008e09dc137915322ca01fc0778116a2cb194c32b83d712e9454e23391378d2a148c8a94f6d811e3db27d4ca4311cb11a441940cf801e09dc02680ce88d3194c32b88e508d211b445d48e58ca6239489b40cf819e18b450b40cf84ee033c7d44a118ca60b4c50640cf819e005c00786550cae0d8402e8a11073227f27d4c65504ea09dc00780170cae09bc306916506c228441c98399142a27f41e18fa900b945964ff8a05079e1a5428f8a1b0fbe14243b486ff001e45940268a0ca2cb194c169829901e21f5c50091370226459453288e588d6239290fca1f14960e545244a85872a052c542521b9f5e3eb411746cf8032004c3675215811e3dfc5858a928bbf09042ef520f8d8e35e4905c00906cd4826171817d05b947f604d8c7ea32b194416a85b69ff306cc8434fbf892e3d825d1c3f3232914461e9851096ff0fa4235840c891f0e047fc848e96f708fc3624b739f7e2dca5a4cb49174605145bf4b4b828a2d2a5a2cb4516f547ce27f84b1095947c60a0818e8fbb1f746ed900ea3df0fec2574d4d8cea35328e6d1cd1fd547b609c81f5250904e600d813924dd476e297801703f20a5c5c68e4d05c60f1409c8388a27f17141ab913ea3a307e484391b5845e46ae04c805ca317195478f518985b61942714c4eb1c5146167d790850b65460e34a8df08e47086c3915165906629945868a88a23b117c1e38460a1fb029c0bb80e694c329645308a5f011e3a8a5c0c6530cae2e044564a5994c618b452c4a8f952e18b45474b81a23a2302420c8dd036a2102419c0c908ce20cc08b8b8101f2226a5c0c467019220cc08b811f0d2a4594291851d03062e0434a90fd0a3945ce32a865706b1454e329865712e943f629181830caa18fc31e86530b26163c762862d0c4215fc1578257064a0b4a846c08b009120ce87e84091066102423380c90d2a195432986931c6e454c2c9816322ca148c69d862d1526423451651658ca6195c88b483388ce1a5432a863d0ca6195c3208a7f1506041c69d80370a4635bc419508d829608c484651538caa454a8adc7490f01454e0de80350382068489ec69319aa38dc11651378cae22c2899c9e1064944862e48b8c9bbf377c6345115813644161dc83dea20707e47a54d4f9a9e150a419c46112e90f8628183e0905f023c585482b8caa) (ReplayFast.packedGroup 6 0x33c08a89ff05523abc3eb8a0f13fa1bf410d82210e56282c5068a06819f09d4077828d0d9e28043168a17142211a407880cf0c7a190c13b826f0b86044416187f30aee486c0ea873100320e8c1bb47f38c7a190c367827501de0a34508846902220b0c500862d142e033c13b8a13074e1cc413a80ef051a28444fe862d142e11a43f981850e9a0f0c1ca8a148e6305a40498657043603cc0a98a0b027a280c0578d650d8a1bfc1208717143a063c66d850914350a36234810f01e21cc42e1828d1d9a38dc117428d81e21cc423481130d9e18b423386950c7a190c320827704de170c16182eb009a004401881d50aee08bc0b182d90fe612fc0c2874d0786426c2568309243e3e2c415828d10391fce34a86530cae190428f89ca8e6300d450446cf88d203bc08489ee88d318b434a852308d21b3c55d86530cae4a4c48446cf88d21b3c08c803304ee0132367c7f3023911a607880ef019e1a5432a863d0ca6190413a85c305a60abc15487311402286408b8a0f1d66281c367921b0c5a148c2bb846908c22e02367c6570406086c0798a0b02a606643678a028e6318b408680f104ea194c16982af0e6228dc0b48a4d0c7a190452591370852117c23080eb078e1bfc3a6871702fe391451c81411c6e287a398c10d0ca609d407882d305520abc101883314ca1cc456187d70436088437e8aaf15321cac506c199221d20ce41984290c5a44da472c3c911c9282632a8df691cb2e242be801906f903c6077820301e2282454f810d020e28fc52a8eaf1c6e28a2078c0ef01e223943f989ef821628323f9c27501de284407c86530cae28643f9897491cb03c40808107148603c408487f3020e239455d47f38d2a148c28e83d703061d32287c169085e03aa162c3a7214d03c607880ef0d2a194c32b8203058a143c50089fd010a3abc4ff8111143218b42918a170c46287412283ab0e6610a44ba450f81e20b1408681130c5a080c398850f0d2a148c4728a1f1d1e0e645234731946629947578a4c8a1f28c45258eaf14c50b16077863d0c8609dc13a8203058a28445158a5b1d5e290c10bc033009903c607880ef0c7a190c13a82c5029338dc50840f181e2086c31187f30c5a03bc10b86951402285c0a48093075604443998a231431085e018913c8293280450b89ff02d2024c1d580a70d8903c631180ef1c6e2872077c0cf0ca609d407781490436143c169829901e20aa415587310c5a188c0ef82168fe708f41228ab0842f022c54e8a550fe62a94554816919ca085a3f9c65714aa1f5c6b28a3f14da054c07947318a1e09d432982d301e20aa407781df14f503c6287865304ea1cc408580f114a2044451d80a7150205d43f982d3053218b43118a87223a2a341d58b7a81e31fcc2878731021603bc011825d011603c452e816b047e188c52c8a6707563522078c08b01de1fcc0cc850f0e6204440a4820302d227bc522823f0c5a188c5258a4f07561ba46bb872b0dae07ac5858599148e03c452449ef811603bc13a86530a1e0b4c14c80231ee61f5a3f9c2750ca6143c16987310216044414c8149043603bc0118a57148229f43eb808b1ee51cc613a86530a1e0b4c14c8149043603bc02380cf0cae27bc512811701e604f40a9873114de295c5578a7d2126142c3168aac8e630524023865304ea143c07782d313de289408b8657019e03cc0a98299040606643988a8114a21b3c53447318292011c32982750a1e03bc16989ef144a045c32b80cf01e6054c09e82990e6229745398ac32126142c3168ac08e6303bc0cc8149008e194c13a850f022e195c06780f302a60b4c14c82030e62299453b86cf8d9e3592398c0ef0332080c516910f0e621dbc3f94a2d82d60524023865304ea143c08b8657019e03cc09e82d305321a5451691110e2e1bfc075862d144528b60b580ef033209d4329850f05a60a64101850308d21b3c0754a2582060abc0ef8a3e93df09d4329850f05a603bc02386950192045c4f782af01f21d3451288e522ca148a512c1df154d28862728e768d9f1bf4395910e8a1f29fc04580ef0292086c55581990c5a188c55c8abf07562a8412082030e521ef40f5816502da16643a68abd07862ada0a4c0ef004609d428783cf011e012436986fb029228ac32982d30d9e0a6450f8a2d021628943eb8a20945b1b3c50f8695146620cc511c52308d11b3e32982d305321a540888103146628842918a2d1449052628780ef0b8606cc1178399072a1b3c13a82031b3e04f4287808f01de008c02483990da61bec1e785c3036608bc06786950ca6195c16982990292288c06e8111020601042918a83158e297c516c469144f05a40754a238a1e0e6432a865706b2291a0a4c13d0cae052c5428f8b1506443416c833715162a040a483a902f216bc3de824715191b3e32b8ab3156e0cdc0fc81488a1f170c07781b3045e033c32b82031446289c06e80130082143c0418d9f1dda1b4c36782d90c5a2a1c0a08a748d9f020c32b862d15822a1c367816b0282052453a85af221a2b545698247076e1ef2513c13d1b3e143a511ca230c5a292a511c2030c5a28c46cf814b150d20b66de87c88d9f2b141cb8ace8a1f18b45184149a5420522079c03901b903c601e86550cae03ca077c26f04ea03bc045808314f2364c51240ef81de033c32b820301e2)))) (q (q (ReplayFast.packedGroup 6 0xdf61e4837c94db090459e8235165615c45264a6b830203fa534c239048e2cac59e80a1077e3732533c3c3167529961258fad03b228545924a6384ae027c59181691a76013463c8b3100222cec19581d50866156483780ea94c30f2403f4a5f8ab2296c59b82511652092c5958259167a08cc03e80751f4e1ef43cb871314be178430683de94bf01f403c869b0d3a2cec27f85031646297618c819294b70944594824b1656096459e823300fa01e404a83ab0c1e1bc437487450e1217742f085990d361a7459a8b3b0a02122c2518b211ede04a252cc175053635dc6c08721000e073252bc233049609345938b2f033a0a6c52ac1cd1aae4032529cb3d00fa01d41d583b5076e0ec459b8b3316762cd41b991c30a6a24a415184d707c52946377874305323aaa15dc16902d62c7c15d8b2e949f028459b83a5074e0ea41d58b3516662cec59e833d08ae48da526c09d15ae028459b807503be2c9c5278a4d03a9293e04e8ad703be2c9c03a8a511666293c0ea4a519646027456b816901422cdc040807700e62bdc2198f7f08522cec36986db0dae1ef43b78a2304822cbc59e8e470d5e18346e584fe949f006403b8376949b287c1d283a707522cd45998b3b06c23aea525c31d1c492926214843313dd291e0b68b22948b0ea46684a4387562cda520c1850d5e16bc8f98500947f10a458f8169147b34ec598809f009a35b451d8b25166607743718b2d16561d3c73e8ce51e522cba51dc035164a07745958731163e2cb404e8b2302d2044c0cb8013212e2cf41228a3b166e39f46628cc1165e1564214829b214a073251dcb1f012628ec1d58b3519ba0f0479184290cf62b7c590900720fe117a51dce8d1f0528e62bb8f5b06ed28de04e807e946b2c8c07a80470102047c15782ab164e2cbc1218a3382d61ef2518c60d04f928be0508f83166d28b60b582390f79288e11f8d7681eb03d45118a2b82162cb207ac10901e928a611b823d165637545944a25877e1abc28b84fe81eb289407a8b36944b03e41d383a51666337459a4a2381f20e8c50f811f05660a9c07a8b37074e0eac5998b3d143b15bc94740f581ea028404f8b2b15ae047c50dc2af142f078459340f581f203d450f873115ae047c15782b3054e2c9c50b8b33143339fc6604a1787460ed459e807f049e20aa50ac1df14272cb41578b26941f35547b2475981260cbc1d28a151656284450987590ed235dc0b5816d02d2059c5978b3b163e2c8450b82c5141d285e1d2860d0c1e2cf466d8f5d0b2a0e0c24591991d4a42ea50ace8f1f05284e50981690e622c7a509ca11074a024c3de8767065e35c41b4855918d220cc0498b39058a10bc7c1860d0c1e2c7c7468591167a041c03a807719ae1822508c233046a08dc11d8b29164e3d4459e4a0f82122ce2396c1a7033e08bc2df869703520b8c1148b29039e07442ac8019002a058c09d848b0e5a2cdc0508de9234a01fc59d8b351d320efc07f8b3d163e16642198dd28e5b069c00a8b2304062ca40e88559032a0e9c0498a0f167a09043964a0f834e067c11481d12121283618e8b2c8e5b07a4396872b1ae21ba41b68169085227be07f8b1e89ab1a7426a47c384aa0f142d790bd07160e3400c849d20860802005c9ef164e067c04a87a30ece1f0c6b88797076a0f5400585591f5e350459482571f4e2cbc0ba8b1f03ae131e1578b2c80170ed43e48dc306da002c59a84c702e22cea505d2070099282612081eb1eee1772503c249050609ec0fc8051140b0f0c1a14a0385522cb2500c21910d527fe0ee81e1164a2b5c4fec9ef1c2a2cda4f7c2450abe0ed404a860f03c22b5c596811316722c8c16287690eda35c43cb836906da1774194832f0856165459a92a11675272e59c883382262cb2336ca1f0d3105c61d3866d0f8635c41b48329065605c4598466d8476183c04a83a70bba17842ca869b0cda0da46b8876907aa140c84787af9642059c591466d86524a820b8cf6109462c84705817102de2c945978b1f0cda1d760ee8b268cdb025415d839f8fe62cb2005c32b16620ca411d860f012a0e9c37886ef0e8a1cbc00585dd0ab2157c5938e0b164a0814199cfaf1651081e0f18b2480170cbc1958333001602541d3839f0eba1ebc2d082070cd91fce591816702da05ac5908b3b165e3d642288459143e1fcc85c8b268fe73d6422b82d916522ccc0838ad708521fcc59e8e25063a20ae0f08b2a8fe71fcc7d080051d411fce1da855f048a287c1b481df0ea235c43a98b250e4a1b6c6c282990fae35dc751804916462cc400e816702da05ac5908b3b165e02f47ac845908a2337c16b8d5500351f5e0458b228e63041c59646e38abe0cac1da836e8d9f088468245678ada159a34ac5c5206d18d602b816288d32d0c5bc4449889210fc3284361889e1154699412d896a04b2146c3ed091d05260788b91072e2cda078c39907262cd2077c019035618d41b040cf81de033c50280f1019e05240898a3b10662a220a4c0cf14fd03c6067810d14fd033e077827704ea033c14c8a11042e18b413a8653019e0a641698a43040603c451580ef14221a5455c814914b6042487885231f5105265ab86e30e321b8437f814b004e194c32b8169161a393c72284290a06446a078c275019e0a640778148819f03bc13a820301e21b3c1468a111402) (ReplayFast.packedGroup 6 0x2cb253ac0070abe2cf41e58a6f849e01fa3aec9cb013e0ef41f08b331646001c3ae8b2b00fe373472d824f164e2cbc59e816b0e622c7c2178a3c8ebb34ec70a809f077a0f84599800716620cac03f8b2d14222c8c0488b25020e2c7c0b4842f147e0ed459e82590eb928fe6bc83668bb705a4217920e87c30f840098cc702930cf419a814916610f8662d83e10aee2c9a276c007046608ec2ed43e1878e0dd422b8b1f089e10a462d8559143e13b459b83e1150e15bc6718b3d048a2b7c52c8b2105ae2cba2edca3716550f862768b3707560f82276c3c706ea115c0b283e1a12e2cf21bec7252009059651f8b2281f70e942ed400787c22cdc00383a5166a0ea459d8a75166603ec8678b3881f703ec59383e1166e001c1d48b3b030a2cbc0c18b1f05362c8c0bf8f6f14ea2ccc1d28b35067a0eac59e8a870a16375c54691c308c61794276837c800f0f8459b8a871646001c597818102fa061458f8b211ede2cec0b28b390286365a0b2ca8b14dd001e1f08b37150e2a1459180fb164e059412180710e32001c58f818316761424522860d03262a360398079062a0c641418b2a800f03ec59383e1166e2a1c0b282431aee1c8414d81cd000e1b12545c3e114ea2ccc07d8b2700f62a2c59e856f09f62cc4546823d046e2ca45958fd102912a3603d8a7516662a2c59e856f09f62cc41f08b37150e05946bb86d716152a2e1f08b37150e29d459980fb164e05941228d770dae077c5858049164a2cc400e8ddc9513112c58f4a8781262c8a542c55914ea2ccc1f08b3700f60ddc79183351f062cd2541c049000a0da253ac0fb164e29d458f8181165e090c0b283e1166e2c8c049818316762a1456b8a450c1a0e9c6bb8d7115062a242af8a8716792a261b481df06562c945968f2f16612a1e1f08b3714ea2c7c591809302ca03ec5938181165e090c0c18b3b148a183403d80790ab218248928590950b29d458f810915070f8459b8a75163e2c8c0c18b3b0a122ce4290842b01ee261a53ac3e1166e0e9c07d8b2702ca2c8c0498a7508662cec0c2817f165e3dbc1218a8185361b1253ac3e1166e2c8c1d3809315ee2b5c4e58b2307c22cdc0b280930a1629d453cc6ff0e2e3914173819294eb03ec593850f14ea29e253dc73115ad0f8659180fb164e29ec595823701220f8253dc62d1dc90f861f08b3b14f62a021f0c3e103062c7a1f0c17f1642061459780fb164e0a6c6ce8d5707c129ee1d98a7b16650f8607d8b2707c22b5c70a8b25032e01e40e681dd0ab22cac3168db322f21642540c3e115ae03ec593816500e233943988b1f15022cec0c2817f165e36745904a8187c22b5c59180fb164e2a0c7b7817d165e2a045704a8387c22b5c0b280e7150310b44e54a7d82262ce21f0c0fb164e0f845978b2d1cfa20aa53dc3b7075e176e59e8a7f16690f8607d8b2702ca01ec03980790486176c58f818316762c8c0458a7b165618b453e8a810e260f840c94a8182ca3e743de8b35076e0ecc59e8b3314ff0cf484b4a7d862a36ca53dc0fb142d176e07d8b270536059403d807300f2287c2ed8d9d01d62c840bf81e11676077c595842d164a36bc31690691671176e07d8b270536090c0b2807b00f21c0c67287430e4a077c0f08b25165636bc3168db304320c545918b2905ea022c0ce90050d36176c2ac8ccf16790f8e31283e294f30a6c5974a7781222c8a53ac165030205f40c28b1f1ede419459d4a7194062cba531c57703a903ee5318b1f0e6203ea531ca7114c603ea538c07903a60044039804d01f5298e53a85590ae215dc59e8b33076a01cc7468b3105322c8c03c8a77166e298c5978a7101222cb459582cb1b6529de1da832b012629c41b48b2f0e9e05f40c28ce51ede311459d4a7580e601e46f74a6d876a2cf207dc07915ae03ec6a081d9164a285458f8b2d055229b207dcad702ca01cc03c85590ae215dc2ba8b3d16660ed453a8b1f0302060c5978b3b1646091c34e808b1d461ba43778b310e561e5c2f0860d01f6074c76681951652443c101826504fe2caa07dca1f03a2285415c80fb141e2c9253ac571167a15dc59983b514ee29d459d818514d929de56b807300f2074c0cf8b2503c62cac5968a77050616141694a7795ae2cb40f18b2b063a29b65368b2294eb2ccc219855902ca0a6407587050ea629d2212c4b7084929d6219836c94db2b5c0458b2f02ca01e453682991a8a3b340ec8b25165215dc2b88b33167a0ed4539ca230dae3dfa536cad701162cbc03d8079143e29b459281e316562cb45398b3d048e29c4599857703aa329c214836116760edc3994a7380f601cc03c86230ae237f43028faf1ca529c60b28247076a1ccc2198b3b02fe3dbc3624a6d95ae022c03c819f2036350459985590ae22cf41da8ea31ed22cc2526c21904fd0d0e14c81d281c3067c5928b1f14da095c2198b3b030a10a40ca8559143e011c5268a7106862cd40708b370142078c595434380ee069c0d4853900320d0c6a6876509460b8a1a1c49f05460d0a538cb25163e10bc59c84331676065403f83bd07862cdc59a80e114df20cc56b40e1865e008c6e187e70e96038435f4a4d8ae2069c594819f164a10a400c837d166610cc2178b3b1672336c0c28a4d144a028a536c1a71652067c59284290032090459e8a6d19b62cec2198b330afa)) (q (ReplayFast.packedGroup 6 0x1b063608ad70746073400b80070f5e01fc7b8825b14a62cf46608a428f5f027c1f08b3707522cea360c1cd0006030458f85770ade2c9c59e829b03c20eac5978b2b154a2cda29fc0c1163e001c29f41cd802e07341bb453f9cb602845978dcd05362c9a0e6c0c1163e065c05283a3078e0eec59d8b3702ee2a1c363801708520de2001c003078e2cec0608b1f074605dc1dd8b37150e03a605281970d89000e0078003166e03a46638ad681d303a43d78b2a81d3000c59b801706ee0dd400386c1014237b45468dd114a5000e00b83770ab20dd40cb8a870fae2cec1f08ad70f5e03a4595870319ca14fc39286d9164e012400181cc8f5f005c1ba80e919ca1b643d78a168faf2a1c00b83750852030458f8197014a05dc1d48d808f5f29dc5858cb5166114fe00a80070d82092c29f40e981822c7c052842901d11b060608b1f014a005c360824b049a09245938b2f16520dd41bb84290ab24004387cd5720091b060608b1f032e0294003807f01022c8c0b486c48af3030c0628ce28a7f2a6c59e857d03a90aae12580150685098e6c081ef8532075a0d5c70f0e861cbc0ce829b221e098c70d40c18356030459e824f1656096459381e114f5030615580c1017e065c50f81ef0a7e1cc456b857919c22cca2bcc3b50fae1ba229fc1ef0556065c51486e90e622aaa0f7c0bd164206ac29f8b2b04922ca41258b27033a0aac03e8197014a005c395870903de04a42ca859909160e4459a453f8a7e2c9c00a80bf0182287c59682af03ae15d479c453f835601d400781e1154d11260ee89fd16490aae05e87ae835715e406080bf002e287c0d58ce3166506ae003857900fe02043608b2f08922c9c05e8b21032e029400b81ab167a157c4ff83b5165628dc0508ad716462cdc0b38b2d00e21bbc3f382ab063a1c043cb8b350f3604a434d848b0bc616541c841ab88922c9c2bc800700fe1b0459780c1017e287c2b38aaf165206ac304860b0c4618842d78b2b166e2cd40f08ad70eb22c8a0d5c0bf0182159c00b80150d5606ac32882010c0a14fc13b85c30a9a08c2557c0bd017e475a554c2ab165915e65548578955b0f0c59a4aa98d822cbc2248b27150e290459b8b3d07762aa45994aab8fae2b5a554c9ff16562a9673e8b2c8af31b045978579165a29c615587f28af30e8c03b86c1165e112459380bd1642065c03886ef0e021e5c2bc8b3d14e20f04599855f13fe2cac55285950bba18345068282954b029400b812909160e3a538c0bd1642065c1d18449164e01c43808579167a35dc6b880a5166a403c59d83c71666157c6e04579814a0f2c1e28579167529060038081150e01fc1df8b36945302fc05e83b7076a0ec459d8b33166a33bc75d46c1817a0bac05f82de8893131c00a81d2832f065c11980150892074a2bcd00f166911260cb8449167a091c5384449832e08cc00a8de0841715e410541978466005c0078007164e090c11b823d165e2cac5948197146e2b5c93282d9089233d42d6c1df16491126593823d1652090c59782d9002e003c9328197048a2cf400a8007143e16b42248b3b0d820ffc8ba8459018d1b063578a4108061402224cb27047a2ca41228b3d0b5e2cd42ca8243165e0b645908b2306c22cdc037806b014a005c284848d201e1c443838799070613441978429246e2cca0cbcb27048a2cf41e28b3507922ccc19783cb16760d8459b823d165208dc5958243165e01bc0528017001e499416c8b21091a403c38587110e0e0e0c1c98595166233d459281970d82008c7478ad686c3091459e8007077e28a20d5c6ab0b5a19420d4c1790fe60aac59741a7954a287c1b08b3b035206ac2248b39034e00641bb8b3d1652090454383c1166a16e42cc84ca954f013456b44cb8a0a0eac4cd87f11d1626ac4d8899307aa132c3644aa580320de2551c16d14891c760ca80190022287c2ac8aa305320a448c381d108a62c9c66a8245039a2b5c38e86d319822cdc5438b0b03be2cc459285531c752a8e00a8011000e287c07f90030cf6337c6998b25164e33540ef8ad6954305a45914a55848a10cc2af8a5495370eac1da8b3711cb37b45994705849e24bc03f828307963d3a199cb2b04b215c4075cd41040d03960ba8a870e0a2a7436986d70e921bec07580e50852002454d8b3d11ca2ccc1d387c9144615641994a9d950e0122382c175150e0014000802301ca2c9438286ff1f5a1d4c2ac87c9166615f459e8a9b8756091c6bb4a998da61ef454bcb2f02d62c8a54ac3191e752a4e1e480071523093c51b46bd885a05b41d4850b150e001c11b86bd0de22b7c363813d0f323d345904a3d8852122c2684a0b8142001c5468b3d009a282c5938a3d14762cca51ecb230eba2cec0b68731163e10cc51e4a0b814218b47658a0b151f0b2c5964a8d849e3622545c1dd1c2a2c92532c32b076a15641b487530db60094523d08d164528565118b28905b291c54383b5048201c43788ce50ea62854416855f164e433414c8a65163e10cc9058c44905b09041da8a870de21d4c3de86d31059285654386f10ea61ef43698559105907b6125827f04060a0c1e18a75166a370c3a5872b142a2ca4120859903d928561e18b3504323b3459282f7165e28541238b1f02ea1f9a542c241197929d62ac8a75164e092c866828304fe486c2e2858b059a) (q (ReplayFast.packedGroup 6 0xccc02483a3000600740128b3113ba32d459a83ad16650cce369873f1d550aa615490cc85573a2459d42a981422cdc151cb2d01cb0a6415782a9163e039459742638046291a0b2c165164d071e297855681db098c04f8ad7038e03b2131c1c716560efc0038263164e07845458ad684c7096403f41e9866a425a0e3c621077e3c320d5c16d1f39065e0508a8c8253001c094824f1bd104a656b80ed965607841998b2681d30a9459640c19a8a081a001c01700062ccc0948b2101820e8c1d983ad16762cd42518388818306ac59d80ed054603a40608b1f032e029457c8b2281db03a41318b2700062ccc0608b1f032e03b40e38b3d0abe2964597824d0f5d03b603e80e904c62c9c0d58b3b00062ccc0608b1f014a01945438a77166e2cac29f824f049203b459e8b290e06157c1be41c781d2098c59380c1163e065c052825b165e05d46e240e984c62c9c0d58b3b00062ccc0608b1f000e10a42178b3901d22a1c53b82a3166e2cac03e85170a7e093c12484f9167a2ca42af90050eae0d0a074c0c1163e2a841318b2700062ccc1558b2f01d2093412d8b2b13fe2cf2074c0c1163e098c59380e9165a0a641558b2f00062ccc2178b3903562cec0948b21032e001c37886e90e8a1cac0e581c707222cac525831d167a0b641898b290d3607a42f0820314610e460f083908557030458f8263164e065c0528a8081d303040748b1e84c7098c0608b1f0556092c5958a7704ae2cbc0ba8129164203140618a1f14be19ec79c426383562cec15582511652096459e819704962cac53b80c1163e095c59781750de21c1c1a187bd0e2601f40528015000e2c8c18c826302ea10a437684f8868704a459080031666122c2518db916690aae0948b21018a005c0078015143e074c0ea856b1a610a8e0038081150e01fc1de8b36835700540d58b270546095c1a181ab164e0a8c12b80c1163e05dc0018b330866065c0528d81002a0ffa151c1ab164e005459782a3055629dc595824b07ff1b042ac81d485572cbc0018b33014a030458f82a302ee10cc0cb8d80854706ac59382ab165629dc14c80c1163e05dc00184bf02522c84062801503ae074c8258a5e83570a8c595800316660ffc59e855f0356000c59980c1163e0294124824d16522cbc14d870f188906ae0608b1f03562a1c3608b3705362a9459743ff85462cac0608b1f02ee000c5998433032e02941278a410d8d0a8e0608b1f02ee000c5998433032e029453b86c68357030458f819702ee000c5998433014a1b1a094c0031666030458f81970af62cac53b812916760ecc72f412985462cbc2bd8b2b14ee15e42248b3d0242000c5998017001e1abc09483ad074e2cd459b8621184e15a2094c449167a0a8c59786af0af62cac0d5800714ee15e403f80c1163e05bc0908197014a005c00786e90e12499409480c709160ffc3b2439182262b5a151c57b16560a8c59380c1163e0a6c1c8457b88922cf41518b2701822c7c0b780031666065c0528007049e29042bc807f01422cdc1d38b2d1cbe1b1459d82990536292c597457988922cf40608b1f02de000c599819707460f141e586f1166a2cec3a9832f08660d9a2b4d26505c50e460d58a7705462c9c2b480031666001c1d183a700fe2cdc04f882a835729dc2248b3d05462c9c06081210af62c7c0b780031666029400b800700fa096c12a8b2f16520a6c0d5856902520ecc1d683a709162cec59a8b37072217ec2808d7b07fe361a224c2a3164e030458f80031666178c38f8b2b14ee11242bc8ad705361f5c597471f8bc601f40018b3305462c9c2af80c1163e05bc0528007049209345948b2f033a295c14d8a55085210bc6c2857916762ce438f8a870e122cdc83e81288bc7000c59982a3164e157c0608b1f014a001c2f18081150e01fc59b83bd07722cec3ee8b348bc7000c59982a3164e178c3d7c9ff1655178e0608b1f05462c9c2bc8b2d05362cbc0018b33076a05bc0cb86f10ea61bbc3cb86e90e121ebc2af80a5002e001c18e83130d3617842f181290c1a1654245828322fa01dc59b839113fb370c59a4579800615e459947af80062ccc1da82a3164e157c0608b1f02de065c05282990d8a1b060018b3301822c7c052800701022a1c03f8b37077a0ee459d8eb116690a8e00a82a30d8229dc8418b2a8d830a8c360801503de15a2360c0031666001c1d183b507660e9c59e8b3b166e09646f4807f013e0ccc56b457d8d5e1d92151c2a3150e29dc59b8b2b14162aaa151c5590ad615c4151800316662cf42bcc3b50ad3030458f816f01d10a8e0018b33167a0ed40608b1f02de065c0528017002a001c14c82ab165629dc0e98ecd0dd21bbc378807d16521c243cb87530252122c1518391166a0cbc2cc900f06de178c59d84291d0907361dd8b368007030458f8017143e000c0bb816f16762c841e385788007030458f80030f5e2c9c596829b165e1b0456b857d039a156414c8197002e003c0038a1f0fae27f45958ded063a2cdc1898a870d3619d493281df164a15a42b78651167a031437787970bc6165467a49fd8d8220ae0f08ad68faf093441547af8aee0732360c0c1002e003c1f0804d00ee0dd467483ff1066117a2bec57d0d822cba2bec06d039a1564001829901822c7c00b801505362c9c2be8ecd03a6294c52d8cc1166d) (ReplayFast.packedGroup 6 0x1c346a282af0bc22cbc58f869d02ea2cec3f38b35078601fa075c0e5029203ac56b40e98aee0d0c0038a6081cb052456b8b2b01ca059459b80e9164e092c2bb833281d3059459b8b2b000e067407483ab05e503a60ce8b2b000e0bcc59581cd01d22ca411e8165166e2a1c0d48d770e42401414c86f10f32067459680e50006001c03f824d165e0a6c58f80ff021610a422b8b3909aa2cea0d4c19d1656001c54b824d00fd06760748b29033a08f45968165166e2a1c59580e5039a01f41d183c707820f2459d8b35167a08740d48177163d08762cc86f10dde1d1439785dd150a1834101827e81d3052456b8b2d03be2c940b28b37150e2cac07280071ba207b407483c70792183418e8b3b167a2c8c597824502d629120b2cb2b1f1e03960728e6501ca001c0b28dd11651059659981cd02922b5c59b8165166a370c3a88725150e087417a8b27047a401413887e705320e7c58f42f581ca001c6e6421d82ca2cd45998b3701ca001c10e8dcd164d08760e6814915ae370c3a5872b033a08f43f38da5167a2a5c542824d1b5905965998b37074e2a1c07281cd0006001c6e68b2702ca087417a8b29050636941268b3d165e2a5c5118d710e420db46c2842905320a6c4f742f5800e374210ec0e5000e37345938b33043a0bce5378b3c84e30e9c5438b2d063a2cbc54b829b0493288c3909004843b0e9c0a48ad7150e073412281df164a2cb418e8b23165e05ac0f68b291532288c6b88a8283db0924526416581ca001c6e68b27166634243118b3d166e18a450f869902922b5c0ef8b2501d22ca44168b3b074e2a1c0e68fbf1d462cc2074c249205d039659981cd02922b5c50f807d043a1a5c07281651b4a36cc1418b3d166e18340f68b27210a486c17a85750b0209c459a83c3167620b45948a0701d21942138ca871b8635c43b4839316620d6420c8b39058a2c8a0f6c2030746052456b81df164a0864594882d033a09c20b2c0e5074607340a48ad703da2c9c591808b06c22cdc0b28b3d07960bcc59d8d711f362834597416582922b5c12281df164a2cb410c831d16522a5c41687e702c90d860a48ad71646022c1d1807d0006001c0768de907720d8459e8b3b166a05b46bb8d711f462a3c52442f381da0f144fe8b3683db039413a8697243615c459e81ed166e0bcc17acecd1b1e08ba179c003000e0f6c7fd919283db052456b81ed167620b459482a31d9903960e6807d1bfa09fc59e814915ae18b459b8a870c1a21ac1d182f5164e0bcc5928b2d063a2c8c59780e502d63b345398b2885eb052456b83a3048a2cb418e8b23165e05ac3f38b3507862cec3ef869d0eda1e5c2f042f39b6a3eb210ecb3300fa287c82d807d02922b5c003866d211608741118b29164a077c5938b2d063a2c8c59782bb219a1cb46c8427194122cec2cc8aac839b073459382711b4a2cf42af8b33072209c40e68b2702922b5c179824904f608642d642f3950e09c46d28b3d039a2c9c2af8b330ab23c8c59a83b1048a2ca40ce859901e22cc419a84fb06f2316c03e886b1676422c10185b5150a132c3978b3920162a22138c1cd164e0bd4311862d04e22cf459b82450abe2ccc543800715360c5403f83c716762834597869d02f20bcc03842f5839a2c9c2ac82f51bfa09fc59e807d0abe2ccc27d8b311e462cd41c983919f1e2cda17ac1cd164e09b42ac814915ae16442c682f51666157c53a8b3d03be2c9410c8a0d224a333c30083c51c990bd62ac81cd164e0e4459b80071e4601fc1e382f507922cf217acb3b166a0e945438315048a2834597869d02f21bbc3a181cb05e90e4600380ed167a157c47241cd8ab2092c7d68faf039a2cdc316827f045e17142c641cd8ab23ebc594800707222cf4125807f039a2ccc0a48ad7105a2cec53a862907c2486c43543e1a19a3ebc7a54391a19a188c6fe8705243616fc30041cd8496052456b8333039907be69981d4834f08ec6bb416594ce2cd20a4c165034e2cf40f78b330292425a0f7c1ef165628443988b1f02ca2cdc5918a8713960dbe1d385da834f07bc5958a1102ca2cdc5438b230e622c7c0b483ab0c1e069c599883316721b2416241a787c2059459b8a8707561cc458f81ef1656284459181690de21e642e48b2d034e2c9c284836f166a337451e846286df07bc5958165166e1cc458f8b230d7a29f20d3c165166e287c2bb8a391eb643240d3834106f62c6c0eb41ef86de2cf40f78b2c86df059459b8b23000e2a4c1c88b330eb22cd20f7ce8f16620274026811306de004c0f78b3314720ffa0f7c165166e10a41d58a8716461cc458f816906ca1d641958a3f03de11721b7ce8f16621cc458f811316720dbc217842d16660f861f08b3a86df059459b8b391646142c1d58a870e622c7c0b489870a420f845998759065628fc0f7cb35078613b20b2c16514162caa0b2c1ef01da2cf4398809f009a004c6608a3902c907be5088a7701da2cf43988b1f16461d7459d83b702d22ccc6638433002200dc6bc8b310dc60cac593836f0ab207bc39943ff94762c9a1c8c3c515210df61d38e2a86670ccc1e48343834e298a199c2a9000e01fa15dcb2d06662cac125823f0576022c14c8007055e039458f8b3706861ccc5bd8f6f1c0637b47f143438142001c1d18dcc866708fc15d808b0532078c5928a51033e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x74c34344cb9a021a92263c9b51342131c1a7897e898f22e406484110eee1dc43d58cb7106218c4353449b8d4a33fc7eb4453826635ea1ffc6af0796391c7928ec28517096c0c286af073e057c09990bb079614041458e471d863b148c18f2487c314dc74980330c3a187c051428b8d5e0e7c0c2815f1c4a04cc09782d902c60f2c28090bb19b60f84147869305161a4c06a847d161e006c29b8d310a46074481083d9209d0f860c286af073e057c09990bb1c4a0f2c28082d907c214d41ff85b688930e9c57b441982d2063a1ffc67f17d6401c23e903a87c3096c0c286af073e057c09990bb0796140430388691d8a460a1cfc4b5097242ea1cdc61f0d310e462b88df486c319d427285fd0d610d0e73f837486772284199c34f11310c869558d7d1fd50c762e692de80d311c43c087830e921c5c1b3806d00d2063a17bc3b30a0e10ac1b3915b08e10bd633a86b485e7315c6c1908c858702a437a42bb82be00e40ae4161807e00ec0b042b983f2476c0f291ba856737cc76182dc855702dc09d42a98072017214dc29b090a26da153ce7f06f10a8e24289f4853726c4151838105350a8e25b88e70966119c4cb847921aa263a14dc4b311b50a062f38e9084e327544fa426389ba04b212cc46d21a9095e12b825915de077c5df425983c60774576425797762bac0f08bb884a3170c7f2424d8b7e07e4117424987a6184211ecffb0d3108de2f386b2843b17945fb42078bd639520e9c65b11b5046e01f80350235073e29691de839b0bdc8c841c9896e148a0d4c4e123a9069e0bf92ce833b191c32782c282e331842d9416584ea0c820a4c5c307bd04a61c0839b1fc103ee2dd8eff067616c207ac5c50aad03c61f6849a81db11ac8e540eb8b7e438411585c91fad03a6778884f12324a1a072c18509fd03862df81f90b6d030605b8cfc80df02440d3401d849e1894140400b812639ba003c6010c120f142db40038016052456b8003164e08dc1228243047a077c5958b3d165e2ca45928b2d063a188c10c827c8007002c037814915ae001c0018b2f047229a45958b37054603a2001c00b00de000a005c00b1656052456b81e1164e002c595801d02922b5c0608206801700740708b33001601d400380a1153603ec59b40e182920e9c1da83b3166e2cf40948b3a8183067c005807503aa406c2b88a6d1665007600e80c1164e000e5018003163e002c040807502922b5c0e981d91a8e2c940f18b2b014215dc59b8b231666038457b40c180062c7c005808100ee052456b81e11656028459b8b2302d21ef46bb86d31ae22c2c0608b31000a000436286c7039610a43e48eb91665030600580810292012456b401d80062c7c005808102922b5c597817501822c9c14d801c8183039459580c1165e03a60a48ad71b1e2c94011800b00062c7c0508b3702ea02047668b2914461b5c54e40e58182052456b81e303c20394592819f164d0396005807502922b5c0f081d3164d030614c8003163e2cbc0ba800b0102052456b801d8f7a1b1436980010091000e07280f901820394005814915ae000c59382a90cf603a2001c00b01822c8c07280031666115c59d816d01422cdc1d4844b1672142c857801d010224340e487bc800700743a4800b01822c8c0508b3701ca10a4040814915ae000c1d38fa118d20db459e8b350ab23f44594823d0dd605b43f982aa81d300743a4800b01820394214807502922b5c50f82a90ab240442298b33149e0db200ec0e50016052456b80c1003a2c9c154867b0da602040018a1f04c62c2c5928b311b1e067c15c8a0e803b1e04369800b01822c8c0508b3701ca10a4040814915ae077c5928b2d02162ce4285908d161611c400e8b31080e428c2a98b291ade08f459983a70dd629c454b40c182922b5c5958a1701ca03e4595800b00ea05240608ad681cb000c00380ff142603940748b2a81cb000c00380ff01ca2aa459740e580162c8c0728b330006001c07f80f5053202040a48ad702d603ac59381df164a03b42ac855f167a188c0788b31145e2c2c59a86d7217a2852078c5530b1903b6005808102922b5c0ef8b25164605ac7518b312146092459440eb8006001c26380fe81cb28ac001800701fe002c0a48ad701ca2cdc050811f14362caa072c003000e03fc00580770292287c0728b3d023e0acc1538a1c81cb03ac0728b2a81d7052456b8003000e03fc005808100ee287c08f82b3054e28d49478e7f0da61c7400d801d009103960a483cf00160974051400b81ca002c59380e9829220aa005c0e514ee052456b80e9046609641288257167a2ca459780eb166e0eac30780f11666078c592819f001603b42ac85e10bba1a742cc8b3b166a3da40b88d75166103b60a480ed15ad03c60758b3701d201f465a857716623c8c07840eb81ca287c0758b330aee36fc662834102ca431c58d90c9165905960a4820715ad03ae0a48ad701d603b607280ed218e081a076c14915ae03a41288b2904ae2cbc15d8b2281d703a412c8b3d01ca073c0a48ad703c62c947b48a65166103a60728a7702922b5c00380e9166e35ac59a80eb16660eb419781e301da2c945968b3d1a821c346a282af047615645978b1f02ea35ca075c0e9166e001c6f540e981ca052456b800701d22ccc1d380eb0ab215c459e823b0c1e078c5928b2d0016) (ReplayFast.packedGroup 6 0xec0e044cb8a6a14bc82481f9051e0b741828f03237a16fc2d5847b1c7212748b5447b902a465c0629145209207e42df85b518162e34409864d0c8a14ec16e920908f620149108305099627e60fc85bf210e1d341c291d1001e27e223dc29923ee06cc843874d04de0f0c73b8312818b205482481f90b7e1834062864d0a5e3c0c16e9209102611ec8cb89ff0b9217442da9141061647dc0d99087049a026403f838523a2003c09d49ffa32e412432e8ba123ee180e12e8ff888f7201c82481f90c1a2054062864d05ba0bac29d863f0a4a09a423d86130f9e1f2c3d98cb721ba3e544029221228111ee82481f90b7e17242e885b5228243a43b08699092e0e22062c807209203845c683c50b9220540fc85bf228a031440986030c261f343e787a70fca3d0c0d99087049a217c6678099244201fc402830d24123c6c1709197026e11ea301d04901c209744f89087007606cc8fb919713fe180c1c392649207201c8248bf70be645042e48903051e20148d387fd0d96349c4034903a0922fdc2f991410b9214d40fc82dd13fe0bac3beccb9232d0316824880703f2451432a852f12fe172413486130f96031465b85f32282469c402828f237a19f47818f5f1fb632ca062c807228a412439d826912fe0f142e4852f102a03141c38603232e19745d0473ba10e09340e380991d6903164bf852f0caa07e40dc81b724ca4a1400d8f031c6203144814603a09227fc32482870c9e0b9c4fe8805171a172407081f90b7e11ec17082eb1c4a096c30190ab0e6620548a2866b039609a414f86130d961cea301c2e7101e20141bf91410c06469c3fc87890efa20447ef8cad225a203423b845e8efb0b9c407837f1c7212dc231912d08ca0fac8d9880c88f70b9c40782970c92193c1bf812105ae44348cc91252282469c3be87f9101a1e2422f8ef708f620424ffc9fd0ca62e3407081f90b7e3c0c16e920904b61a64189849d0cde32cc32849fd8ca603840fc90df0ce60a3c8de8fdb19663c0a4fcd1c100f60e224fac3d90c5d27ce2df853d03ee16ca4f8c1f91afd27be261918e8b3b0e4c2ce49ed85fa0b724edcd2f1d9e49ea416c82d19b127660da884c9397136c7f849a199ba15fa4c7c2351aed26160458083169d25fe0fc8c0a92c30d0c2bf46a38cc6130c35149278ce2040a472c3d30c3107765fc8c4703ba308246dc52b21b9233608b8833802e004c06e482d98b640e23f9c7f30e2d20ae2318beb08c11fce37f86e28eff33e41af45b987e63cc2114c2830451090e46e88130316223211fc243047e303a151c5e71c51057e05f8a6a80c311e466e837500ee48dc242848308ce193432783650fe60a8c2d885bf0b721a5c03082db02be42cc3bf889a8faf198432d89268eff0fb432f877f113d0a8e3eb87f308f2121424182a2886f14a46a742a388ce0d9415184371136197c1f6877f89821dfa21bc98d135e130421b89b6854733741ba83c70e5e119c1b2882b13e2276c13882a3086f199421b482b88ce0d9441589f313b2132432d83ed0efd20ae460865f08ce0d9421b84c911cd10de1f684371fc104a626083d302511fce23c837519ba0f1c397889c80c33eac90180608fbb27544f647d788f20dd41e38379246e3fc2068c0d101b2006a375c1670dd5158e33185628673059c19c42f3804a0bca3d7c18514490dbe049836e8bbf0ec42ef42c581260b123bbc09b18911db62dd8d5c835f15040d7470580f21c122f0c4b70bc10a9e31f82a687c702841f14765874e395a3aec21b24e91d6628a91fc803b028400e4757811a2f423a9c0831dd91d4613a8e188e8b11e482e47438856325a39fc13f18bd1cce2dd8c008e63170c4fc472f89663ba2396c67721e91c962dd8fb68e430fcc7e0471f8616258238ec3cb16051c3e2e08dba8e0f120c790470586024ada381c4f123f51bd64c28997098a2642378c1bd038206847e241a78946069a376c03f1a491bae04291f08dc705bc7bc46c984123dea363c03d066e0d72362c17d1ee1146e25b84810a350a9e322864d054d15de293846b0aed1b061a7846f21690f9618d83e48d7b458c345410388ee040c69a46a7896a2f92352c5c31d011a4e192825d174119b62e482488c3f13bc73b461d898640ca30ac5c304ea0a2c4fc45778aee33ea303c28f05ba3ebc94e45e3808a163a0e8c1d10361178624084208bbb12e47a383228bb7120c5f845ada3320b7a2cbc4b90a4515ee3508cff0c2915e623e845c8aef467c2a14575896e23322b5c8a71146220c263886e87c70efc1f145638a56175c2b1456989ce3b1229fcfcd0c2113b624990b689bb149c41844d58cde442a265c1b323ed040e1f98f05083e01041ae833502061182263c2ef1d59071e2de81c688a713ac92443ff8f9e1ecc86e43e18a4a18c45c185b2873f0b3c7d8428b837a07042e18da683a7383472541c58796096c0c2839f0516058c0e287ef03a63b142cb41d38d5e0e7c0c2845302bd07160e98cdb073e0a2c0b181850d5e057c1f081c508a50f8635781330ec9071631e86930c821abc12d83cb05b23964803847d2306118405081c483a7336c0c286af073e057c1458163016e048417583cb0b9212fc09982d70a0242ec1ff86990cf60f843288ba307ce10f429183cf07b22e9c2de84c70996441c4db86110f9a1f3c3c487e50922)) (q (ReplayFast.packedGroup 6 0x1ab426a8a4c8d5b0bf432b84b710421ab4192482185fa139c35b839b06491a9e0818a390449171e33c8f4f0596187c2788d0920e113563528657097628f2112c88305ce089407681030d4a49da112c7ad1041040e076822509aa228411281031152229c40486a705fa3fdc43786610d0e1f8c3f487b90f6a1b2c2e388a30cea296435988a50b92362a2e3c52725aa437445285c91f3e1ada274cf990d65089644181030f5904ae09589e0818b19e40624103820603b425d86570d3208942e384e924812636279807e89d313a48164225820603b425d86570d324904112902c8fdb06d445046358c6a1fb41ca839316c51fb6632839916cd18d65b48c75072e319a114c235181d04e627386050d6d04a627386b48207220c8a8863501da04a433784bb020612143f6813916be035c915864f07f20fdc71d8f690d8602cc07f835d14de3824930803d05b208a23f6d1c90fd918d607686350fb5253603f8de30b2d18d631a80ec8253220c09491508fb7035c25d848302c6148c6828a068253229c07686351a3a035c09489510fb6256c4a68a0b1e5640a44a7412981da18d406b8d1d0cae282c538846717e2281c323864f07f20fdc1a48e3b06ba283c01e824d14d226744ca898d025226ba538c8a901da18d434587e90d9629c2505c4bb02661fb45058a13220129c644f83d307ca186231ac0d70976195c34c84830a3a148c31a84e5029129be47d835c94d349f444f49618c96193c4b040ed81da29a4536c2d124b929a60768a690b251ab613c86ac94d30bf469b858e8d5b342449786ac94a30bf49269248949b2024353c2e91071163674a813b052e492a274c75d013227b413f864914a10b0626d8a4c81db22644418a690b1a03b43d690591142454416085e703f2293c3b040ed8f5a29a432980ed0b1a13a46e785bb0d4d13a62c680ed14d222848a884e9058129a60769117115203b44508543113d212e2f381f914d113a62f38b8d03f219343228e6705c6069c35840ed9106163407684e90f5915de3d890dc8ad31ee43d844e98ca612e42b4857708ce13a22b4c65321124b22076c58d0ad2254c4ad884b129a2b9477a80ec8ad315a43d64a69949e1ac22b4c58d0972205c2b445778972422479281ae8ad345442bb85c32112033c33a85ed1fe6166c2b4862e9097138473587f108fa0c3449783d90a41163644c858d110518c613488e48b1b1eb445391510b26228431890590b1a2964160c89d05822292318c593109622843189129113d292e09992268c6318c444f484b9096164a2d3c3092442169c68b484b9142454476a88a50582227426d90f721d2212a41bce0d17191eb617388088f3b136c6fc8837095512a62f3875b0d62191c32284a905b21cca1a8c6790d6a0c441a840ed81da2532319c4b1149518c61a78f150f3a1f3487292bb0491150e1a786c10c6218cc3d6854294cf48747794a658d96434c3094a4f9cce293c3994a6387023c72480c90112ed0b061a7838105824aec78e4a61897e3fc200ac0152599297e33a903e8aef22a444c88a3067622842bb889a934707e487780e08b53195c09987ed205616a4170406380c63f6401d81c6909f193c427498193020d3c4d147b78eee1edc00d4a5b8962179c2dd8ee714ad29662f98bf694af136c3584a55869e252a529c1a70b61294618585fb0d65293e29d8d9a949b492431e864705fa0bd435b91bf1e7e12c43e184a69497136c28e4a49a1e63bc40fa8776948f17cc7f84a45897e459a521c55f190129062369028947f48cc0de4a3d9e4a003251dc5bf0b6528e617e8edc946b12c47924a3189663c4a517c3a706cd28ae24583889453122c0924a258b8a3a0250fc16d031d28761778f44943717cc8ce4a1783c62bfa50ac64f0eee07fc17148fb808223ea509c5bf1dfa3c0a508d1ff108528361fa8cb2941713bc5ff4a0986fe32b2207d2d5081e184a503c4bb084d280e2e589ff8b3a18424fec655248a45d24fcc65712ca105c37649f7862242724e7c309046d240e23e852091fb23f45b94003800605140a08b868007000c09f8b5091fb2d240a5813f167d232e25884b70809127e24f83c317d5204e1da836c900f27dc4f39299139d1f5e32f87d6900b0344211477d8ca21dde2018401003509ae18c826a8b570e9c1d583a51939132e1d5860f07a911ee05d90b6852b42dc1af855682730b3c3398fd2818b0c2491088cb0d65015682481f900aa04e432686450a5e14d47819209018a451473385e708f61ac4874910d0e9a432c843413980aa41240fc8b8d0e6617cc3bb4055a092201c0fc91410996201417786670b562e342e486a10ff61ce402a9209050e04e410e88fd102904e682481f90b562e343be85bf228a240c0034055900e41242d58b8d0efa450426588050cce0bbc2e486a10ff61ce429e80e103f20c4c03f82dd05c20a1c3218297052a04ec1c38139093a01544f888fd0736466c48191448efb17dc2f58777818a45122d5c4cb209207e42df864d0a6a0b7490480c50626451412d826f0b6a27c43bb862e899741240fc85bf051e46f416e83050996421c126809900fe14f429d8535018a451410389f90b6914f607083c51719132e82481f9051e0b74175914109962e344fe85c90ef9132e82481f9237a16fc29e852f0a6a03148a284cb0b6a17a43a689f10383) (q (ReplayFast.packedGroup 6 0x21bc06988a486fb0f4c124851121ca1864711823b02da357a15dc46b14cd06c671b8afc81a70aec82480d303620aec1be84b9102e11f4330921311260fc4343437d857641240d882bb01a611f433084b9102e147425f837d0d0e1f8465b910924250df634184b9102e011468e866106fa48321a5c52b0bae437215dc2bb0b8a0d2c0d888730f590aee33086870fc606c406985a10b5a034c0d8834b0cc21a1c3f185a10872080c23e84b91f720aec33086870fc232dc3f187a723ba113447a88ec8b431e9c68e8ab688730d2c0d880d3087216842d6d12d0cc21a1c3f187a723ba44c22d0c6610d0e1f8465b847d09723ee428e84bf22122264226c6610d0e1f8c3d391dd11e110e62e18e8303610d2e89a81b10972034c330834b24661a1c23e84b91f7225644ae83f18fc232dc3f486cb0b9a4aac1f4ca8f0c210d2e1a5866112a60df652a87be869706c4069882106921fd451b888c836344d40d880d31a3a2a2a15dc6610d0e1f8c3dc88b30a521efc65f802f06960aec1be88ae8577416415d88bc83631b240d8913486fb0e041f8837c836310e41f48661113e06c445344398b4210e40698cb10fc61dcc9518683008a227468d80c9089916861f4843901a63474330893d254622bc1c085a10b0222d22d0cd1d19621f8c3dc852b11fe168445e81e70e5a48cc54c844d0e9a05647e2443981a610e43308a671141166e341858e8873347444c43e98d9244d406983e90cc21a1421c85ad12a2198434287eb0f421fa4365813d0d06173c022844d8b8a1cb454c86770b361dec0dc81b70caa1d3403f844d00ae14c4959815b05b608b23bdc74d21ae01fa2d6c7e30ee6032468d88890877171445b44399a3a252a1f4c3e90cc2252c533895287d3034c68e913486fb0844760824122fd0cee44d846b1131034e069833b110629a42d6837d05ce44b4235880c86fb29a432a889908d62a048a140d391061eb444191510676034c091c5c510e5034e40088830cc2203c40083db0d06034c244813d0cc2220c34387e10ef61f8c3b9893d118233ec1f48b7f019223242ac82d3023231ec06f8f59087610e45d9837d02e602a409148c98cc224f434387e30ee6230467d88a7137614ac46449bb8d0e1fa436587e30f72280c464c1b111bd230646081b1119124f645881b11171200689a80d306761a0c9518489113a0e04169880118ed22b671b8e8f0461034e19d80d30b5b26ec55c40d38676220c2d6866101a6203e8a28ab503630f4c55e40d381ae12ec49e86830d9217142c8852d227e034c93281b703ea08bc11581b100ae3afa2d6c33b0b82220c2d682e70cc21a1c3f187891022203456d8fc7101d16b691a833b95760cec2d686610d0e1f8c3d388318a5220c444c446d954222b423688b093b7079c4ed433b91422aec330833b23992aee55d8f48957b0f944de4abb95762af45329048957b1b2455dc6a522692ae68248a378b8a12dc78849e593ca21ac51b9154940f12cc91949bb8972035c241815d140e3d641ab92611375173e4ac8f2b0a220924872861902da388c2e78d5e956f20841a48feb22612ad617388109567439c436483fa19a37d431741d9a19a07646fa883e911f072c447498d89ea2632558c2cb20e11b2600690488b2f120c2cb43118a5a0c422a1c46f0a85132e04a84ca833f020c36440ef833e03ba554c093155111260458448955f12d47874aad89c6240a0afc2b702bd1a562c086948e3f01e438f479382e61e4a516c0911459002e0b6800a81df00440774aab8b7e4742554c16d20f106be0d7920c954f3e3445241239bb6048a20bc6511aaa105c4b44a9d861a0c2c03f459781ae165c69d8ee091ff175c47f428584420a12490c11d153a29aa48bc2fd05e9245648a8921122d2456237846d12292a9649b846f123921161748844954311bc9344a9d823e02d408e483d907a2372490c46b1241294e09b8a5294df170c5378750826b005c007928524de07c409a807e95372d345a08b4b17492a66186909c952f0fac7dd491f927611bc48f49fd94de08aa390c381113916e60068a4c88eb14b433d83f308ea1c842dc835513f92a4e33a82fd24ae0b0492486b30b1b05fc2c64a91813623ca547c4bf079e1482546cd9911ad212642482e910312a2e3419116951304441914a87807600fc0b1457981f215e2187c30f0be2405253ac35514e92a0e2758e96950317144344a7d908a0ba4006881494f701e4039827e94ef01d46d44a758a5a0d5c5054a73995e03444aa4a7187b20f5c73641719f5e05c22f4c5e9202d03f633f80fc94df23cc11643118a6220b2094c679062204a2532c4b70cae035c2418a070a46410c682816294a71ddc25741bf8032004c0df4a3d823204740198cc68393120c0e444fd80e601dc27e444580e6111250ac03d02c5282e32b8caf1a612626205912c860b0c14183807e884310846ff497980fe3fec77141c18456070411645ad931211ac4bc44219fda1082164c5ad059117f62ff85fd00fd268617f8ff690b7130c86d885a85771f8465b87e30f7204cc25a9109097e3bc487990f703ce0dfc76082bb142a22924c3c0ed1155208623a85b88d5b1bd426184c9130d17de2e68a648bbb177479a45f58bea17dc03f46a793423a9a081c5e70b760a0411b875b0c92191452982de81db089408180ed0d4e) (ReplayFast.packedGroup 6 0x75e4b7814282c7050c0eb84bb0caa3c7c0b141d78286058c0918a8b0286058c21d866103ae048c34287e30ee61d7c2e28683206e227c1a4881904fb2a3445c416382c6050c00681d702c6034c13e8143082319541d0c4b905fa40b43158a891d4a1d7404c89ed04fe192447042e5917222fc45e427d914a034c4538257917e22aa0ebc14302c6034c34181d703bb28e402241d782c6050c2e0865513f5058e0a185bd1d020b9434181d7038e0d2433081dd04ae1a1c3f18773222e071c1a481431b320794341814302c612d490b41dd82860794341814303ba119c25c82d30b9e071c13e8ed9137d077625c81e502c70b4c2e7827d03ba26fc087816285cb1a0c0eb82d30b7a050c74086830a5e050c02285e7038e16f42d883371b46160446a8f190e1e0cec01b8a3705ca12220ebc1c7069216f433081430caa1a0c43481d7028e3a0412bc8b91162054434341d78b7a050c32a88690d06101c88b86830286051c2de865510d2071c1a486610d0a1f8c3b98d992056235c46781518fd21b2c3f1875f0f89051e29781c70b7a1954022902b0bce15fc2d88fc921c605420a1c14303ae051c2c085a10b822a3c32a8683116a095c3a891170676471c45781f9114a1f641c08c031179095e2d081d721f5050e0a385a103ae038c547880b028643ea0ebc86f137a202454785a1028e160407183a11516170420881438e623a743a882750b02075c4df87f50222095c76e82d90285104645288450822198434287e10e6e1fa43da87e30ee6072c29590dd0b921f042e4840b0c720a7c1758e9108d5104645286610d0a1fa43da82e914fa0d2c42643a1901226f454781470742198434287e30ee61fa43da88a50b02104445185c111b617243f8846b0f830d242ab86451d8d11ae67d889a88232a3c0a385a101c60e8433086850fc61ee4452858103ae170432a8683082209d43988751238e3a740f387f508fa3b7434082d520a2285c3e0862e8823198434287e90f6a2294455834b10890e86452858108d6228c44d81cb0fb222ac69c91f90ac5054617e88c0828f229c43786610d0e1fa436589bd114a2a4c0a389b502a2204440a83d304924a5c237879f0b92298440e4151937a22943308a93028e26d434385a105d21a0c88b88a30a5a05441a480f5107105463f187730ebe104c0a88aa10741051e0a3880905d21a0c81b85c51071051e549866110120d244de868705d21f8c45287890ee6195441c85c5238e22741f59299028e1042549c5a1113126f60e38a67149920661e98683103116864378a93151e293433086870fc61d7c3dc85a108ce29a44de85810e621d448a788a31c6e079c44e92331572229455dc38121f12ae629781c703ee44fc1aa841d1a26006a4dec5c50d06229c5508819937a097455d45a1951e29342d087310ea209d471b8ecd0fea26fc08882571dba0b644048143828605345bb8b748b432ae433086870fd61e843f486cb151e0c542d0837d103116863418a4d0b8a40dc1a48a931572198434387eb0f421f8c3af88a7154216842884abb8462013c95783a095732a4c44f4ab78bce302a55ac2fd02052a861e9889e952712dc8c58a93096e48ca549c8490aea07241de860d07be028404d90ad151e18340e48ee50aea0ef424184b70caa2a6c5508a930d3211d4280854f16a92a863068896953719542de8f3288a719dc2294a9989ce01fa547c0d3038e4124533caab007a093252ac5e714a91f163e2824906fe299a540c56f08c63bfa533c5c91dfd295677f85bd0afe18bc4359016946f2c245fc81df03c630846238623230915fe3108ccb1dfd1196232864b0afd285e2e0896319f2155a501ca911f8927be0399266887b19dc21e815b05b21ad22dacf23203a16d222fccb32332117a4d5c5e70cea1a9e29a86a6909707e44d5884a93c7144c08b45fb92e60e044b845f98bf617e403f428580760a123bdc5c30ef5275e2dd8fb286030c044eb49bb870226ea4eac5c300ea09bc12989fc93773f742b492d4936b3f0c8fc92d48aef14a45cc8576860703fc27884ae827301e403d8303027126ce1fd91b692c7258c2ab49b186f623fa4d5c6450e6516ce2d985b50a760e224d3c4f10259269655580390499258e6aa906a91830e247b088c090af081c2d9482397aa27d2401c82310ae208c401420180f208049044959935e0e044ca495385ba4824189493d87961402256cd0322a9100609984b508020e1c256492180fa46c247fc6470c8a0d1a47ec07500ee18220b1c44102c5200e1738802919346d4115482385d2208a460c5f90d6d1f7633b85f923c909c64ea82710fba13044f148b78b82155a230ce7f08c114de33d85370afd224e8e189291e4518ae291851d014218ac444c3bd07bd205e27184df1a1120064008ad8901f26cc1e9899c901b17042998556900323f40ef8a9a8b9f3b341c88c0a8af717342bd444d8b9e1132003c0070b651fd63fa8b0715f607845f747f5982a285c5f447d5810a356a106cbe716b2083460747638ec626ba2b9c92106450d0e2b983428deb086477d46ad8d5a1bd44f7899e8b9f26ac2e7479d8116064a29fc5cd0a7d1866258879c8b9f269c4da45ad8faa18622d0c14f074111364d289b087ff0ffc124435189c20d42149ceeb05263fba21cc67914ad0fc61a7896287d317341f4924681a7)))) (q (q (ReplayFast.packedGroup 6 0x34e48fb8cbf0fc61fa43f085250f4e1b2c65b8549069e08f433686c31e911e3e2e48bf68d871a7c2dd8adb0d861c962f28bf703791b0e46f88d324024484574466d9a721fa436590fb116a22c410e8b8d0cda22e211ec69f047a149487d88b50b7e08745c681f9117217241f088630c2508f611e81bc8d83179c3f8428d89920a3215dc65f05751a7e0759134844b08944ae46858b7624a476689aa8cf70c748d4929684a716ec03c825310ad14e617e8a5e83a314e40e846618972253231fc4b10a4518ae0498aa28beb09d453745458c0a3e641e283cb0c8e248a075c09501da03aa232c1f91f3e46fa21ec52b0519109e31186b6825716fc843824d0f1e016409588850a7a1934706812f1e05105e0fc8aab14ce2694007801314620e1432691b91e050e16070853d07110b961eb888481d703ac455423d8cae105a07ac91909fd03ae1c2823d01d6229469c87e30f4e3fac3dc85290fd21b2c23240eb81ea16fc172823d070a03ac740869e825707e44d182e1171e0f1409542e5847a03d41c280eb05ca195c20b88a5117e229a172cd390fc61e9c21388a523ba0b92213c8770c7e190c2df878f210e09b42df81f9171a48242fa8006847b03d41c28d390fc61e9c11e88a5087a20c211ec42701e903ae69c87e90d961f8c11e80eb114a10f43d388a51fd614a43dc84658c56229a21ecd390fc61ee43a8914f03ce1c8476040eb847a10f421391031a721f8465b87e90d96421c53389a504ba28c407588e510fa235c43a8ae905d617245c740eba10e09740fc8d390fd21b2c32d88e3174203ac342423d887a34e43f486cb0fc61e9c11e8545114a07342324545a20608f621e8d390fd21b2c3f187a70d061b044528feb047a11968ee8661252e22c211ec5c304ea1d4439885451d9a3a742e485d70c5e08f404d8e43222e31fc3fa89bf0912042c33d84648d83109c34fd08704ba07e469c87e90d96196c3308ba101d62394342c5d111bd19864718543117118ae2e689fe887b10f404a8f48887b1d4413a85c31a721fa421388a50a8a1724317832504a60bec1a6442784ea421a0e6c2750399105e2df8f32870b0254450423d869e22d207ad29f012a08f407a8a4d09aa3d2207ac23d012a03d447882f1917a150c47340f5812a08f407a8d390fc60bc41c281b5084d0e1604a8d390fc61e9c32d883b0d820d3c420854885e30e1409e8d390fd61e843f486cb062a20f400688dd11660df447687250b760dfc1789160870b105c421423d870a10f4241823d243110f61c2809511e22764315843d1f9e0d3c45e462b90a6219c330834f1f1110f63d587e9223e1a1a213c7a7066615221c2c427090615d45228384884f025469c87e30f4e20e445083331f9d105e69c87e30f4e28447e7834f21f50e8669d810d084d0e1625b86570c560c9211ec0d70bba08f477042f18266452481584bf0c8645a211ec441021a3a920ebc25b0649051e1c2805081eb1a0c2c78095812a1a1436181470a5a03d41aa913f03ae0e82117c03d0461051e342852d0d8603d42e28cf90692025433e8581028e1954341828f1ebe39ec20b88ad07ce00f4126822f046207c412e828300e60bc4913823d087a231c4ba869e887b0a3c7af867d0a5a19544b18cb301f210f408b469f8d161f8c3b98a4b13110bc603b85a307ce19f41478e7b05e2119c08f811701f20abc4b042f1807a0d244088aaf0d3e3a9409082f090231a2c3f1877313111f061fa8d308ebb347482446c3828e49da2bcc4e10fe215bc2bc4685812a1d743e08685102210ec14783092442475436190150c0e20564f790ec902320443e081470d91204604a875d0d061644405c679139d1f163588e9b1fd1035606a8a148f83225c4b786848ebb1a1434180450b211d0633c828f0e6f0c2480a91e309d11ae60688a308d2b0fcc23c88048bd314bc2de85b70bd2302a342c147226910461848606852716c424f86b881fb0fcc1aa80fd06ae0d54149440b89b2449c1e643a183a229d2178c68b0fc61dcc3c4840b05e2240486142f193a232ec4e342e585ca2292148c9650529077608f811501f212220ebc1f51415074614881d082c713fc39383cb0c5d05469198590828f025494d82cb0129050e68e8a68812b050c04a8a25028e050c0068143028e034c04a923502c619541d0868501a5051e0a180950b7a3a0204ac1630286051c0eb81dd08220254069843b0b8a1e3c34182fd205a097413682f124921acc274898d0b921a5448a83490d163e040a842f18cea164204ac16303ae1a0c4848163028e075c0ee814301a6104421d8737062a04f434587e90fc21fac3658cb70f421d743e092a9248e451c2e6823902f21844178809507521d0403847c186fa24ea3aec37d12691cde48e8941126e251c948893083bb050c0a380d30d060774208c147028600340ebc1430caa12e478f8143028e034c0eb8411028e075c06981630d0b21f445288bf1101051e0a181e5028d054648e8aa5208e24c20a3c73702a2050c34181470b9e164413ec52f1502286a0a8c163038e0d2434286830286051c43e8151038e0d2434287370d06050c0a38d390d0609f20a8c91f12760544345427da22e1f8c3b98b1702a209f239bc1430caa16f481546858b7a21cc0a145a193c240b2235c5bd10e5051e2e08655038e051c022902b14a9) (ReplayFast.packedGroup 6 0x401c60e41a58142304411d809f15fa026c5ac801f1782020454f843f18360ed40df908d0da61d2451687bd182e05b40b3816918462eb45cd89bf002b027c08f80bd002a10a422c845106ce0ca43764015817a027c03990c102be0af45078d55034a337c4fc84a1002906fe21f8c1b076a0284608823b013e026c5ac8bc1010214dc37c86e90dbe26fc021855306ba06fc1018b5710cf2e2c20d88de8df32f040b6816b02ce05a46118c17175a2e6c28b8f590612111229bc43f0b92027c05089bf0aa6010c1ae80170a6e11fc2c7443f8142304411d809f178201dc54f8335213233a421486f921d6112c21f8c2317360edc83a89bf014a337c7b246f9a13210a403b833519d233240508c110476027c5e08a9f121239245cd886707623074665848f0916135c5d683db0df216048d18b8a90cf10a419a9075137e02944338f6492132f0461084290142304411d809b16b202040398c230a0e0edc0b68e33124a04f40a0848b08be2eb247dc7670e260234285819304d2444a478c133142507de2df82311c4e01640fb46098c1217e4302473390be27f2081c64d02060b5439948ed83e208b2473c5bf03f22e3c4d18f9f128a0f1447e8ccf13f9001e2df8ed703f2193400348e3a316162a332c6650b9a48ba470c08b1c6505460a8858e8cd719ac331894891bf154c1ac455f88561d0c3a7874708e5123e2518d9a828b051405483b5047601c43808a2b02490fb61f6848e86db395c1b68c6b0abe30623c9c48d0f2506ee54381ba91ab29ec19241438d06050a467c37f0b923bfc45241438286445a460c4bb124d22d6166929a8e77079439d429f8cce0a7c4b58d2289d313a435cc1e508c9074e2c38044838316ec0fc82750ea227c40e090cb06fa00ec0d28cf703a614f481242898b0e0a2415fc09511510a2601f8587008a16042a988a91156228c69c87e90f6a29340dc81b7034220c415f828f24ca0a244378387069622922f4c1b923d906862a9803f0b0e01142c085c10caa06dc41891c70342407c0b242bf85be3b5c84780508513059401f8587008a068480f427b82ca438c661838905120f1403b807d0b8218bc165827a851300fc2c38045057e466480f4165807e161c0228a4d0b0e1ae42f48289007e161c022816501a622d44798280917f188c10c8c0a916b17a40b280d30b0e00fc022807500e601dc1c480170eb707e48e046b99dba0b4a2f4c03f0b0e0114859803f0b02161c76e82d3122226dc4ad8a1d13510a262e089cd038e00fc2c38045202e01dc75a8e8d066e08dc9378041012a161c45f42378b0e01142c08f230b8219548cc81a1139a14bc0e390171ec217a403d813b196633e48c4868120c611720d0c54d034208dc00b813b00e623cc140910d00a10a062e0897f03f2188c1164237870a0e3a0d0cd3d0926473c1c4411b8962128c28f403f916a2adc46081a10aa614bc2f388b9046e19bc3ad83c30cf219241408655007e275c08d82d3156a145426d90431a7a366a08dc9d7046e19bc55b8d370cf2076c2f3875b0502046c28b84ac8237214427c8c8d0d720a2201fc1a10432124c69e81bb007e366c89c910d09e2136c2448cf101fe0b4c08d48c1916a14bc3ad85c10caa155c7df8f24917f200441248b98b8222e42ab8d3b1d1e18ba45cce151c2e18ba45ac051249e125c91948b1936e175c4d74881816a355437646a38cae12ec3518a6517c9206617280d28d47195c25d8f248bcb32dc35145e393d2072c499403f910222c400685bb0bc600fc022854d2466179c17e85b1096a34f4661838910d6275a01fc5e305b2427c01f803b02b5178e458800d110220642f385e50bc5206640c84b5147d206644088b1001a06f40228eff10321ada458c4b9147d22b62278ce29103161c0de487d9e061934070487381ae409a433c455089e337a113cdb1044e3332431c56f1f25021e043898e90af1bec3a484330766482c8334853804a0124417808b17891a9e2f986a6909b28d41c54845a0124692420d00907110806100813b19e520f603a8e608d2319cc348483b98360ecc611460b8b5e182a146c52b051907460fa81d08007000c5d58003168e2df2418c5c51f5e075471a807513f914ce2e28533036e155a2a5c64b227e32ba1abc6790caa152c1ab448f8982123a1aac4b7090629cc6578355083d207650682ab12a903be2e08e3501de075240cd0e31b352046295848e8b3f14bc00345698ad2167a3fac3f50cae44e491647d18a1a3cf48c041ef83aa00540f7435786ae10541aa8d2c836b06d441c47b78fa23e5206dc4bb01b623ec7de473d87b60d64244873c8e6f0a3c17f87368e7b26044ba880f19290bfe14783091dad04d61828134833b03e486882ff0e7a274c0ce8b8920ad09fe050807f07ae09fa111c2230d3d07de0fb86148e4b0f641298a708d4b01e403d860a8c2b12d409887b68a4b0f1c1e486b686fb00648ae42e58a820b947a442f18fd61e843f486cb06f90b962a082e514721eaa172c23d0a820b9435287aa85cb1c9407581b305ca149417842e58fea09d411e832501d6150425c8a870c2a015c1728fc919b63fa2392c5410d0603ac392858e8feb15043d5c1bd01d51b0e0fc89528cdb0bf4232423d8a8208f22a4c017027501561738054847b261c89a869f036608f4292c65b154d08f632d869f0366)) (q (ReplayFast.packedGroup 6 0x307c0358c1b074e002c0408077006e0e5460e83371ec2123c1ad848b175a106c0b38b8b0e7e05143808c2500e2083c114431b863630921a1c00b00d6306c07d8bc1024f2d6457e8015183e15b40c4870b0e2e0e6460c8127044b1bac1ca8bad040b3dd460e4127802a307c28189ef09160e5460e84a3175a05040b3812681f701ac0058081012e026457e814f183203ec4df80490042219a07dc015183e002c0358c1b029e30641d380810da61b6c3b7834301f60f520c4c429088e11245cd40fb8a061d24394803d178202646088097002a307c1d3808100ee01cc4538a2d182e081461287ef01f6307420a86c681f708ec3a4837f1dde3af407d855903120dc411284158aa626fa102c077040a1abc60e8445085231a21a1c749001601ac0a78c19178202646088015183e306c1d38a9f0c1a183c6128a2d182e391c2ac85671b86105478c8c1c829f2f0404c8c11012e2bf400a8c1f18360e9c040807700ea009475180490ab21b4c36d86d70ede053c306860f184a391c3028c1702d6288c1c98c0f0b5e30720a7c015183e1d243b284291782026460883a701022a7c1c983d5183a140c0d38bad02ce28b4037898f182e30944848c0e80d7002c03b8a9f08860d0c7aa400b8016005460f8c230a122f02005cc2300d62d645e0800b002a307c1d4808100ee05b40a78d770dd215b43958afd072a0e6404e8c1d1832304401b8204829f002c00a8c1f029e2bf404e8c11046a303c1598015183e083e1cc9095066e30620a7c00b002a307c040801f0ada1b841ca8399183a306419b9095181e083c0a780528017005460f800b05670e5460e400b984a0acc608809d15fa2f0400a8c1f001617543ef856d0ed117561598c11178205b404e8afd002a307c1d480770baa0e6460c856d0f2a134c24590168adb1b5c3a9400b95fa2f0400a8c1f00161b4c3a942b3802a307c11d860f0c562f02035c06b1836308c00a8c1f013230445e082b30ada309411d860f0c5515b660e8015183e308c1c98c19183a2f040b680991822025c57e8015183e01dc03a856d181e08d43f3862b0ab2183447e86051c9a03b22b6c03d0132025c4df821f21410ace5e0816d0132304400a8c1f0752020415986d30db61b5c3a4876f131e1e142658c0f0652425461242b3978205b404c8c11002a307c1d48081153e0acc1ea84cb0c1a30942b68c0f131e24746b887848adb425485e856d201124765e0809715fa00148464785802a307c04c8c11099630941d480811ffa0f543068bc102da025c57e807700e62a7c1b387c9085210cc2ac8b9b217a23f4607869b20e61e14269848b17d60e2432880170cf203fa159cbc1002a307c3b48d71126a02646088015183e01dc54f8239047608d460b8c25181e16bc1c5832920121f243558559056501ae48e8927183a0cf40358b59013224a2035cc23123a249c60e833d00d62bf404e8929982208ec11a8c25212a303a035c927183a01ac00a8c1f075201dc3a986d30f220e6423189291831249e00a8c1f072a0e4c5ac8c190132304411d8926923b005460f8c23075224745ac8099182224dc2658931184a30740f48393183124de5e08015183e24d600587669263118c00a8c1f01022a7c1ea84cb0c1a30942b78ffd1d7626cc47e4929891613442148eb8923b24745e0492783d23092492c1e91831247648e8429002a307c491c395123f337460e491d984605b400a8c1f07520204492848b072a118c60e491982963584586431b813a304400a8c1f1782025c5ac81a50dba1ca401b831a922b04245cd49098b5e0b54502856720310c6e00a8c1f00ee0e5460e8205866e42541c5835d181e16542a9820517cd069601b8395183a0cdc0d2835b08362e2a0d2c35d16e2154c5f340158102026c04f8b5915fa007c00a8048810f07a460d40158da61d2439481a5184a026c5ac8bc1153e021c18d806b00da05b40b5816702d2308c60b8bad1736071416c8c4d181e30747b1839717ce306400a8e4918351ebe7078bac8df304f40a08bad016e41ea18dc09b16b2027c57e81a5184a1b6438c8bc10c420f6c281814f222108568868bac837f15040764087834a30945e0809b16b2028460881bf042a2e2c04386f9183a0c6c611844310c51be60508c1101362d645e081a5184a06fc10a8b8b14fe021a18dcbc1034a30940df80810142304404d8b590db21c6436981ab047208d460b8c0f063606340a082d917590c6e0508c1106362f0210ac6d50dbe08545ab41bf82da05ac0b48c23182e2e6c22387ae810f306c36c87190da61bec0d28c251782026c5ac80a11822020404383ad1076307428b81bf0852111c5cd86e301ce2eb4052908f221a1abc09e8de5182d06fe28b87af034e305c5d683191ce1021e36987490dae28b40438c17181e06fc21487af184614de42b849f820a2e6a0dfc36718d20ca484a8c1c834b0284608823b013e2bf404d8b59003e2f04040908d0da6069461183b702da1ef20d2c0810142027c04d8b591782069460c8afd003e423436c87190daa1b7c36b8c1100ee2a7c0df8bad0282059c1cb819f031a404c60e8c0f06320ed424f8c1718360b5419e8ce2837f1b5436f86d3034a30640508c110476027c57e809b16b22f0404081bf145a1ef460b816917360e5c60e8c4d027a067c21fc2d9181d06fe1da83b11836) (q (ReplayFast.packedGroup 6 0x14240308a5c803f2f0400f8b59002a307c0058c2307520004040850902da01ac60b805317360e6460c80290016308c03b842908663ae460d406b8016308c0b68015183e142400f8b590102063c030c00b184605b400a8c1f0a120ea404087130e361e443b784d30fbe1a6c34e860d072a30942d18c1d0b5e08fc3de401f802a307c0058c2307520004040809918222f04284801f00a6305c18c8aa9145a1c4a029c16d02be10a4014c4d10f321c6c0c7401f802a307c0058c231782142404c8c11012e2bf404080771736106438b87130e361b5c42b876f10a6306c2658c1909f615bc612400b8002005460f808100162f040a2801f183200a457e8853004a1b4c36c86e70e32014c5d6806107322f8c0c78b590a0602644f78c1109160c640928c17015e02fa030c01f183200540148afd10a61b6c3b786d90e3200040058bc1028a307c040807116b20264608806113de140c2658193184a0c642be8c1680c301c45ac8bc100a62eb409f8b8b000202e400f8c19029e00540358c1f0726307419e80f300c22d52038c01f183200545e08c1f00e6049c0c4406b803e306400a8c1f01f6014c5d6813d003e3064000800b1782051400a8c1f01022bf4429802507321b4c36c8be316b21b9c38c8099031e3044281831913de305c245815f024a02bc5cd4053803e3064000800b1782051432686490c9e005460f8081153e00a457e885307321b5c5ac8099029e30448c49007181e30741d2898e805301ac00fc00100162f040a28015183e02040438afd013a025c01b8c1116b200a461090eb18360e9c03881a3021e2e2c0ad8027003e014c36e8a2d0f7a305c11d81c51849068e5e0808715fa00dc04b8b5900523084038809d1822002c0008015183e068c0af82d717362eb470381a4834730445e08c17063e3722038c13d0282052c5d68b8b0836448a014c08715fa025c5ac8bc1002a307c0398029024e0aca014c08715fa025c5ac8015183e01c40ba802880e3005460f8bc10002002c0a2850b010e2bf404b8b59013a3044727807102eb0e5419b8c1c828b05ac0b48c17017f057c5cd4029812e2d6400086490c9e2a7c014802717ce2e2c05c8af4810f011c04380bf0239049e0a5837081870ce45d640bf808e2f048758c1b024e026401e8047000226fc0d18f66810f00040058073017e0a3c07f40718002084c5f3804324c9007e000864d0c92193c54f8209003d002e0008015183e10a40058c19010e2bf441786d30db21d2437d87190eca306c221845718422e6c03886e3182e2eb40ba80c3028a2f020c4c393183905162859111072604f48868c1c81f7025c060c39916b1021e005806b81f63062005c015183e002c1d583a7010e309200fd189181d002e2148001002a307c005801f1842110c2238c1b1736030457e8b6b19ca01aa060cc1b010202746088bc102d2483c11d831a803f007c04b8b59006e000400a8c1f072a307419b9264803f002c2148001002a307c57e8bc10a1603045cd82b7017e115c7448c1b00822dac38c874708e2101c0a28167003d05166d58e448183005460f8bc10a1602040b48a7900e310a4000806b8dc6007e16b8bac80172f0460b8429010205ac00f8afd013a304411c800b1842110c2238c1b241e2e6a005c01f15fa02746088319047205ac0058b59002a307c28587d4803f05ac0058b590002005460f8081003e0014610850b211a1b4c36c87bd0e3208fc37582db1759002e00a8c1f012e026457e8c11178200142ea8c20800b110c0c48c1a8003005460f8081001601ac610807115fa05145ac809918222f0428580c1040a0004002908d182e1b6418c816b1e4d081654f83ab074e0e946128c1b183a113c22a8ffe800b03040a28b59040a306401e806b184201c457e8bc1002a307c28580991822002c54f80011eda18343078c251c8e3e942b34001818210a41028c19178201c457e800b002a307c54f802100462e2c5f38001184a001460d8449173611642288880800b0814492400180020014060842900d630840a28b591782005460f850b01323044005823b099641d43b48b9b1ae2115c1b38c1a8183081460c806b184201c457e814516b22f0400a8c1f0a160264608800b010201cc54f841518360e9c2228c250476183c265836f1eda1d9c5cd8021004628b43de90c117162f9c60b8167016a0af45d68d550dda12840604445802a307c20a8c1b074e05145ac806b184201c457e8bc10132304400585d5088a305a2eac16b145a23ea222c0770d5e15f431f80e4882b081460c80771d7108160358c2100e22bf40a28b591782005460f850b01323044005814f10a61b6436d87190ede132c1c98c25183a0cf4498806d0f3a0c5418c8c170d5e1e6c854856f1ce505165e0807115fa007c0358c210016005460f850b211a1b6438c86eb175a051460c839504090dc637c8b8a80e3005460f809716b201c4114c399183101c60388c1b001601dc54f8335115a0dd2038c09716b22f0404e8c1100d630840058015183e020407d8c19072a307419b8f61091e122c5d6814102ce01c439f812517160646057822880e30e9c28587110e021b9c3b780710e260b141308190868710bc114c1011735083e1558bac81f7025c0a28b5880d703ec5ac806b1832051600a8399183d01ae1a18bc1013a304407d8b59002a) (ReplayFast.packedGroup 6 0x2645ac80c9020b0e5c60e40c9805e001423e8cdc8133000401582a880db433c611402f80da307c0178c19083600bc60c802b00023ad44b4817516b101b6015806d1832106c3bf406d800a2f0428b8c23021e2bf40458c1b004a012429b86d2805f008c015c0050a0604f40158b5902a62f045d6816700da30640178c1f0126063c38b86d7105e2bf404c810f18410266002802f0972119c291402f80da30640158b591782054c5d68167000a04f4281802f15fa009401cc08b178e063a017c02b16b200e40028001153e00bc1dd805f21120f7a017cc1b00da3064195810f184200ac5ac8bc102a62eb40b38039027a00140008a9f00be422404c8e7904423e5c6668be7181e308c01781990e861d2c0c886be8133140c0008c110122063c38b8d710e862224611406d80562d645e08153175a059c01c813d000a000403680c9013203ee69d8afc8133140c045818f0e2e1c6436b80991efe2f9a04ccd05153e1b3c10f82271822303c41d907280db00040368e8d15f901b60158b591782054c5d68167000a140c09e8c1f0126063c38b86d700022a7c7bf8be7195221a2015c005027a140c0158c1900da2bf45e08099183e021e0418753010e1b646118719143d026604c8bad178201b457e802b1832001454f80fb1842106c743854f06b103ee041813d0a0600043a986d50db21b7c38c818f18ae05ac6118c17077a1b1472d8c0f033e3042064c4b9077602c66db923307bd02660278005097246b204bc169083210bc04b871280db00ac04c8c1880a7309411d8c10805700ac0428bc0805700140158c2100a62e6c087813d0a062bf45e084190ada1c5a029c0b1005700ac5cd806d00a603065d680050a061d4c36c8719017f1bac5e040b988c6116a036c02b17360d2409e80050a06000454f817b178202e460d8399072e307c60e8d6b02022bf4179875318461b4c36c8ccd09461d2438c8f01031e07f42d2806d22da0db42148e5081730e6405f402b805610a42178c1b072e247a015c00508ce177409e80b90e9e00ac1cc8c1b017f307c1cb8c1d2386118c1dd800500022a7c51a83de817304f400285030e3210645e0402b865600ac2818a9f190e0dac1b38c69183e156403683b5183a30945e084191c9e1c5c10186ff003a1b8c6088bad04121f0c60740b1820a3082057c39516b1025e3a486fb06ce002407340878ea61b6438c822480b705b404987690ed624d436b87190ea63dfc3ce8b5904be2f9c02d8c1080df011c08e4029800201bc11c8c2519b6305a011c0010051007e1548b58800b2f0404b8001010e001400f883308fe04145cd80231982306c44d843318fe308a011c0970002008c1548c190182307a04bc087000a008c60c8097183e030409e800102a605645d680b102ce229c087809300022bf4012882f17c61b4c36c83150e32063c1e887bd046609841418c10812f001400080af012e05641ed80b184a238e204bc023012e3062057c0231832054c04bcb5900020e5c428883d1ad63072002c0870046306400f8489021e2f0457e80970c1a009404584290002012436986db0e921dbc0028c1f1c8631fc60d883b1cad001600287df1845025e0118c19010e007c0878afd004a2f0404581051736122421484670192012436986d50df61cd451387d3001202c42c9854106a610341ed8779183e1fac658880e810f308400f9117004630640008cd7010e3ed40578c1f042e0e4c60e83c31a0613fa043cc231f6a1a0c6108bc10046306400085070abe306c66e8c1d0726390c60f4023810e306c04b8023184202e4611842b113502e6011801f012e30844ba80871836226c1a18691095902be66b8727030628f2011c10f15fa007c04b8bc1011604145cd848908ce021c60d80410692032454f896906b20ca419b8c1d075a02e460f8449086610d421885871202104c3b8878711be1a345f38e7b00463dfc14386d30daa18ec3a4875503361f2435f852b015e12441c140b98b0e0f6a04bc097010e306c00f8001085202e40878afd06b211fc0828bc11736112460f83db07ba1cb4022835e817310a4610809915fa021c60d801f000225a419b8c1d002a31a45ac874f1d6a054c38c8bc1027a2eb462b81671846391463f8c1e81330104000804c812f007c67c4087803e01c60208e3c80d710a42168375078e308a029c10115f9007e0298c21003e307c5e0850b113d018666e818880a7106c60c801f183e000406b80298552030200fc001003e30640148c1d065a390c63f8c1b1846014c23c889b0866127a029cc231836101c61082f7178100a60008154803f107454f8e4107b500566ef87528003007c5ac809715fa0264608800b18462f0400a8c1f010200a40008c0e805305b428483a9046a41cc315871904d2064a000c01f16b20264608800b18462f040b68015183e14241d4800101020b5454a8c16803f005460f83991832007c00a8c1f00ee0e5480b8c1c803f122c00f8029175a014c5ac81411781014e0058001091600a45ff8bad003e04f45e0813f171602e40794029802a307c0058c230752000416b8c1705b605e4607802916b2025c04c8afd18222f04839850906321c643ce402980020b5c60b82db181e002c6118179002a307c1d480810052304404e8afd0ada288a014c00105ae305c0058c2302f2005460f80811782))))) (q (q (q (ReplayFast.packedGroup 6 0x122c78b808900fe08cc3fb8bad017a0d6494a81251a96306c04a842b08e502260028b8b02f6030c5e0404380020ee41ee8afd0002022402191048113140c61080051716008460c840900921b4c36c87490e8e1d0c2388c1b08523372021c0430c5a26fa021c001153e154c02183d70c4e022434c40438aa6010c00283591c7632bc2f0859281130f7425b8358810f047457e80bf000a2e2c04480a9175a307c1ca8c1d066e123c0434089817e02240028b8b004e047457e87531b3e1b541018d51019a101c09385530385049e101804f000226fc3c5820c824b229c079835919ba0f4c0218429012a11ca08ec101017d03ce19b905f08c5039e60f811d124502fe1148c1e8113307c1148c1f0566022419a80f31842183460f80051716009c05f8c230a0a0ea47b68afd08c600dc82f40bf811203cc00280bf023102260798c210c1a307c60d8395183a0cdc5e08395183a022428582c50ed61c640c786eb02da039a08ec0051716009c221844b18462e6c06580a70dfa35441cc80cd1832101c01b8e3c81e7307c11480f30203000474640f38c1a307c044800517162bf41cc8c190ea61b4c36d83950dce1dbc60e800919ba306c1d383d50a0603cc61181a71ec22eb4245873f178103ce3ef8bc0819700145c58429089643f45cd40c98192000400280ca819311e478c4009866e10a40028b8b0012433c2258c23173605dc68c8ce50db21d4c0648afc8013002460f80c180c22f02004c00915fa11e406040098112306c1d380051716009c19b842900921b4c3a48367001203cc5cd8447010f308c5e080051716052c284808681e72dac67286e320ce039e5d6848f1845032e75a90551e31030619b80c0819300dc23c835a818300dc1ad40bf88ae337205dcb85183502d65cd806b01620e5c60c40b188522e6c00290990232306c6208b9e80d700145c580a70296009c58686fd1aa2032a030cc1b0772000454f806101622bf462083df07ba308c0358b590062017c8448e9c8163018460d83b9000a2e2c000808b01621b4c36c87490e3202d409e814b16b201746068eb7217e004c2518c190716308c41d832b10ae0d9c5cd842902f63d646b581f922d902d61dc800107ba140c28b818f02da308a058c08b000a3dac5c54061800a2e2c0308afd0042022c5e3806115fa022c0028b8b175a059c09f83b9000241dc0c74061975a0ee4002800107ba14640308b590062057402e4071800a2e2c09f80a9184201c47178afd01323062057c00517161c2c70740a5849e096c608806f182d026619b803720c101c60028b8b02ce391460f808b05863064665848b067101be0488de480d7140c5e083b3000a2e2c000816d010a052c719818f04661c5c6b586ff02f62e6c2198d1880c300145c5850317821bac70f8714805f1d0c9538e2e805710ac21989151841005660f8015066a337460e839506b600f45ac4023800a2e2c0c1817f17362f045d6813f0831007e60c8189183d005660c8061183d00160158015183200140118c1e800b01c460d8015005e0014035801f096e208420f83f71981007e00f8b9b016a040404c8afc80d701c460d83bb005e308400285030db21d1c0358375085211cc00a802b003e2e6c002807118360dd441080b5216e1a7a035c07118360054017802b000a0cfc7988832803f01bc0388c1b000200ac00b806b003d01be06f807118360054017802b000a2a7c0378afd0066037425b8821083e191c3278a19039101be017806e813300ac3a980f316b1025e012908c80e300540178c21005600142818071080e12dc20f80bb012e2e6c2178f0b0f021d2437d885718d21b8c61182151839025e0028071002a00bc5aa8c190056140c000919917822eb40808afd004a022c02486d90e321bac00f4071802a3064015800105522d64082800100560aa45ac8365005e30840028503012e2e6c217807110762f0404c90d9175902663f986ea812f00bc6108015183200ac0808afd0ea61b4c3a48743184631340604071805600bc610801518320014281842f1cae1d3c67287470dc611cc5d6869f016e42da00ac02f000a029425880711836005460e8ccb1f7e1482038c0a5083a00ac038835e802b00ac00080a51d6a2d6400284b1005e308428183ad065e005457e8101173610bc5e0836702d2021404b874f1af205046728719175a143c82082ab05da05f460b4015805600040528eb516b200bc6108005002a10ac61180990a2a307a052c02f184200ac00080b1183602bc60f8eb716b2029460e83ad017e2bf43a98083002a1b4c214842b085e308c5cd83bd03062f04256807f060a08cc5198c16817f02c460d80a5183a0eb401580af183e3adc5ac802f18420014281810117362f042178085012e226c0a08e8b08ba138c10740a5805e02bc60f8d3b15fa00ac75b8b590162306c0208c210ea61b4c36c86fb0e321d1c052840701ba02d405b8b9b175a10bc37140a5805e308401580050a063c2c2388b9b085602d40528c22815f00bc1e785230009026604c80ae816302fc60f83bb0082000405840bf81322d640388335008200ac0028395183a0f044ee84fb06be38ec23a8374814b443405f8bac80e301c404c8b5880e30cd4035c0b5173602dc5d6816f014a00bc61080050a0601ac07386ff0e2e02fa017c02f0192306420d80708193) (ReplayFast.packedGroup 6 0x2d641ee808307bd00a600a8c211846002460e80051716000460f804f0a162d6466d8c2500522bf40108393211a3db460c86d30c1e00f43948c1100be3e5c1428203181e2f9c0cc8a848053013c00fce3716b100566118001185200145c58c2300b62bf4010808b00921b4c37386d7003e005460d804f16b200f40218b9b02d200a40bf87ae8087308c00f804f16b200f4021889b002a306c0048c1d075a0cbc0028b8b00b62bf4010808b00921b4c3a483690cd21b5c2338001153e060c0148167028a05ac5d68c17017a3d6466d82bd184a35542ad801b032a1aec05580ad1c420fba014c009183a0eb400087bd046600a403f8c110796309473180619f2e303a02dc101003d013e0028b8b0296021a00fc001003e0ef402783dc803f002400f404f9832002460e85170726307a021c0151836002460e8005171610a42238c69009e2e6a00ac001000a010c22190eb078e0dd419f805b084a005202dc443078e0dd40098f5700b6110c1e38375067e004c0008005008643ac2448a311f7a33ac27c805d022a05fc5ac846901cd016e00280010b06013408a818301da13fa021c3c720d90026021800900b601b2004c00916b22f040028b8b0296021c030804280b72f040b6800916b200145c5814b010e0ee4042804300023374214844b173641dc48c403182122bf2004cbc1001230640028b8b000201c460f8093006201ec1d183c107860f1460d8c2300d230940b68509031e04f409f8e9d00ba2eb457e800f105e3a8c02d813b0da61f7c24587910ba2134a018c071183e2f040048c19008600145c58099006210a4221844718362e6c1d38e57009f339c5864031809e02640218005153e029457e8e9d088200c4289815d06c6128c9274031814a2bf422082031d3a04f40188071183e0e9c04c8bc1012600145c581a7175a05740548167096a13e41c68185182e358c60785af1f2e309460882470c1e09aa052c071183e002460c8099178200145c5882f0da61b9c0528503034e1eba052c071183e002460c882f0db21c641d380991782024c0028b8b0002008c03f8233014a2eb4251848f0a020e3400983450bf22e3402f40a582ce04fc4704099978201c460f8093000a2e2c611816d0a123804034c71300d2013c0048c190e2e1b5c4178afd1ae2308c015876481073a74844844080e32f040218001153e0ee4030833d08c644544268e4280d310a40048c1900861d2437d87651836110c0658c22809f337460d4009800a2e2c0278b590012021c0a58bc08013010c0278b5900123374060404f807a000402e8fab066e0d6c51286c6808700140278b59008600c4034807101e63062038c083009e2d64021803100020172034c04f16b2010c018800100ba01c46118c21183610ac0028b8b00d22eb4054804f16b204f40178c190192226a021c07118460dfc57e804301162f02038c00517160f0c0348bad009e2d64038801300620e2457e848b06722f02038c0711832013c5ac800100ba020e09e8bc1000a2e2c6108069175a02a471786f7015d01c60278b5900022a7c7d58fbf06c638b2034c04f16b200040418c2300d204f474f910c80d301c460f8c210106308c1e184a3202e30640028b8b00d22e6c0538e2f0de61d246438463183501a60418c23009e2d646268ec9009e2d640188c2100e2307c0418c231782142c25180bd0786405c60c8005171610240bf80010882366c803838d0652306c41b80690bf210a449e408380e2307c0278b5918420dfc0028b8b0a0a020c05f8bc102da0264049818f0e2e1c4c38d86ff0f061dbc6528b9b02f602f43ef80c3000201fc052838a817f01c460f804f16b204f41bf8e9d01072bf4047804280e3013c5ac8001153e0ee4041849d00e204f402e90bf00260d8c1c540718106129454f8001009e2d640388c23184202fc0968e9d1d6e2f0457e82f3183102fe041849d000a3c5c000804f16b20ee46108b8b1ad602fc02e90bf1d6e23cc0098c190d3e0e2c204895f104d02fe0418a9f0002013c5ac807118460ee4610837f02622f040b680990716029457e808b008502962ca82330062110400d820303e606544f98c0f03d623ac05240998a0e00145c58329066e0cf460c8c1b081210ac0344083953e00040278b5900e2308c1dc8c21000a2e2c80b84630712306460d83291782102417b4071894605fc2478f01002614ec02f85bf171a33342fc8d7a809f30840028b8b0002013c0138bc1010a052c041808718460ee40388bad094605fc6658d6b1832102404c8b9b1aa6140c84781a70cee20aa04cc4a3077231341c681fd1d4a423c5278a7680e32f040028b8b0296021c61080a902ce02bc37b8e2f00e2306438a8ccb0e1228a2041c37f010600145c58c2100022a7c042816d0296141c043818f01321c5c60c8d710e8602fc60d408395fa020c02140bf867a0f0423183df109a0f72021cc21183a00145c58afd004200040218c1f0a0a0ea40248f6d0da61b643a486fb0f461d1c6528b9b018602fc60c84090e8611c460d84292386118c75d8595091615642b78089184a01fc1198e1d099a1ef2061c7910e920ea42828c1d07820f1460d8c250856204c2ae85d1145e11cc2e98687099e0cc43fb8d0e817f30840218c1f0a0a2bf41d480051716008402486d30df632945cd86d90e8e3db43068001202e)) (q (ReplayFast.packedGroup 6 0x148423388ab1a7e22a2030c04d0e76014c4eb8655211214bc07089f10572068402e828f0f35017e69e8da12189014e48d80030a5e170432a805304ea438c2c385810c46461402f8c0b001e4a7c34c8a35119609ec17e82d51315017e48d827521c614bc2e0865500be3ccc387405f8c46302c45f8da080a7246c32a852f0c462e344358a3500a5000e001891b0a5e1704001885f0caa017c2588ae3026e410c13f811a80bf000c02983d709be240a029c52f0b820e2480b90e3117e155a001c6550b8221a4297876d0006014c02683890026438c02e828080a71604001852f0eda014c32a85c110d2161c36083d913ea20fc2e485af00be05941c49017046e0bac171801721c6155c4108287216e0a0474e847d022e037c454893f19720a84489405f8962135c28f40039dfe1884001405b85f60c92001ceff00062ab4103400387b201cc32a85c110d214bc07080630b6e07fc02985870d823a0c79280a300b6000c169879b00960a547fd82df08d219247c2809511ed012e007801709261c3a001c6550a5e161c2e088690eda16dc0ff83d901c2018c051805b010201cc214860d0a060c943f782d905aa465408681070226012c06385211b42006c22a80950652206c5a28003074e0f54669836680b7191c1fe804b22e9014e32a85c110d214bc94f828f0cfe194458d88c7070a1604031804f20fe16dc77f81ff1f5e18843118d0b253a0c140518037006a155a027c86b0ed9013632a8a34809345dc5cb8562808f04cc25a904317ea190c30f854710ca2a72021c1330b9a0c7410881e706fe213c171403985fa1ae2018c52f01c206dc0dc91db070e006a017c1f105f20b82016c529018900ae2e6904c805341fc05c40279f6a0134007803314d60462011c4b511e100862e58269081d007e3ed9048803b12e434f401589b6295c12d86b480131974335400587961abc76140019782005400e8c1f0a12024c0048c1d075e05b40028b8b000205347194001803e3064000802303d2309411d80211821008e60d8009183a0cbc36b8d71003a307c0498005171628bc0138f6b15f9000600e804f16b2007c60c8015183e1424049816d00021c5c02f818e804300740278b59003e306401e824100c1007e00e8c1f0012062200ec01f000a2e2c00e8c19005a002460e8015075e05b40118b59005200846a48afc8053022c0d84023803a30640048104804300840048c1d1c6e2d6408480b4804330840148781000a2e2c0048c1d002a007460c8021175a1024283802308e22a7c214842b1eb2306c1dd8cc106f60cfc8e240298012307400e8c19002a0ebc0b6801f00862bf40008a9f0e921d0c60d83970776390c1ef808316b10086054813f091a38bc829873e803f000400f842900422bf405d802780560052010c01d008e08cc0028c19002a00040138c1b077601fc0108114804f00145c5802d00ce01243698233001230741d780011d46215c2ac8b9b006230440108027077e18943044027984a174c01388a68043002460e817b1a22022200fc067000a2e2c00e8c19005a002460e801f1736008457e8029005e3df460d402f846600041dd844b06f639b460b856f048e3092014c005023d008600f8b9b000a2e2c01480a900422eb2014c01f173600040178c0f047e0904014402f803e2e6c0188c110466007460c8015000a2e2c01c8c25048e305c0c08ded1836014c01781091841014e0028b8b027a052c3918b588073002460e8015075e00145c5819707c605ec2818bad027e1e4a018c001047208ec014cc171c26309200fc00517162c340148afd00d6007a014cce50db2019c0028b8b003a30640168048804f18b43108052804305ec000823300fe0efc6128247048210fc60b401d803a009c6108039175a00a40bd80310012307400a83af02da00145c580010042022c02486d30db21d243aa81ab0e3208cc0c7807f077e0eec6128c1b065e31a477784c10bb20e0a014c015000a2e2c5cd805b15fa008404580490da61bec42b802880b700e45d680271842002460e80b516b23adc0ab80b1113611e423e835924660f6a01cc027184200540048c1d000a2e2c054848d06721cfc57e870b0dfe04245cd906700532c3460d84292131009e00e801502da00145c5850701f6008401c401d800a2e2c09e814b1d6e2d6200acc23002a002460e801d075a306c1d88c250046115c4314023800a046200ec027184a00a460b816b002a308461180051716000402d8afd0042022c846806d0daa1b6411c823f0dbe1c6460890ed003a008c0bf8b590a162eb410d8c1f027e0b0c6828c1880b7009c6128029182e00546118005000201bc02d823f00d243b2037cc23002a00140498091183e30440cb80698306046202dc027184a00a460b816b0dd21b7c3de8713003e00760b580051716052c0278b5700de06341018c11062a0072013c029182e05ac0028b8b048e016c60c806916b2009c042804f01f601b66b3908c80d3016c60c8029182e091c00a8c211846000454f8069183e0ef46828149199a0f72034c16b0002024c2858e3300bf04f475a405b801230740148c1702d6091c0218afd1c6e0e5c5ac40438116359c04b4029802a001408f8c23000200a466d8c248053308c0c2800100520ef47b88e5b001230746078599000a2e2c0008a9f182238545f381990dca) (q (ReplayFast.packedGroup 6 0x94008862d0a423fa42c08f2308fa0de426c8013235618d42c0802500160044316852108fa0de47f485c10006012c1bd803d0032004c6ca807d0b0e1bd403d801705a646848e040118096160402985870022002c2e086550c5e27d41eb8f91007633143f8801707fa011474391eb00be42dc08b919901ee01fc026802f05a5017e85b811e8097002c310890310c500960058003004a0e8c1c6805f0c42328c5b083a5193d00962c3802500062564008804b0c46170400191e90b02002c2818c4f16262f6c64d808300d5012e02985810016000c2e0860d0a06012c28f862f00d20184031807100ce01940418c9b193e449c0428c9080e330c4617808f010a449c615406780e2019c2a9912703be3012033c50300ce2f745ec808f010901c61228c3f193a1bd44e640678116140c0338085193227341c7838d050a005c03d8b6f1ff638cc0a08bb680cf140c64789cd071e0e34142801700f62db47fd8e3302822ed2031c0610b82012c317801100062c4c58a89cd224e0a140318b1080c3000c2c3802512b1012e2c3802500063c04316804b12b2313a025c067002218b403080031e021604005860d00962f6c5ef8be1010608ec0f181e10dde2ef45e187971a863ebc5eb8bcb0d3a177a025c06700063c0401285810b0e002c0258c9b03c607846038c3318e2350c86382cb19120c642fd404b80ce0044316806100063c042c380250b02140c041804b00d701ac0f08c2e80d73ebc61e90730e321e740f18319180a350c642404b8a06078c0f0806b181230d46398d43218e0b2c02585fa80d708ec75e807111c1019e00880031e0200942c38959162501860408af301222c12012c00b00c2019c03586210c5a017c0128081811a022c5e7405f80be0ebc1db8c9c80bf326c1d88ca0804b0254035862d00c216040058503004a017c5ef8c3318a6350c644816b063228b4389879c804b0254033806b00c2140c00585530c4218b40408025010e020c0f08c52810f07846a4824518a9020e2e0865502da05cc0bb8ba9172621a48cc405f8a06002c04a855300c2019c03586210c5a02042a6801100a616042c385c10caa020c6a090c7061e0114548805f055e0a94158865108f63a1c08b4083985e2f0c6098c3502da08ec470813d15220e5c5ad4081991e32446258bd9192602440b6823b1d7a1c4c3ce83191906318c386808680d7019c03080950aa6002c2e0860d0a06020c035862f1bf60204625808783c230aa040c75716c2020404281e118a10216734882e810330bc1c98c3080d7019c04a85530b02000c31186f51f5a01ac61f8c2f18620e4c615406b812a154c03380810016020c0b6806a8107324464d8393193d02065ed8bd907262f72035c00b00ce188c0358061012a0a144c2860d0a061ef43b3808107aa2f72040c0610a06019c04a82850016188c03588e1130a1ef4038c71305ce1e72035c5ab16c2327a033c00b00060142030c0950aa6004400185c11622018478091e9162a0a14031c39915b901860088b13012a154c588806107262c52030c09500222c4c03085810b0e14640a840618022002c2a98b110a4214741ec84b911e60e5c56e405f96ca31b41cb8c6280a7002c2ba40118016000c2e08e370022154c70a8e170a4247a408986348023161c0298621001622e432286b1008a1704663864d001e00443168e37000608c410040538b0e025471b800b0a3e07242908fe9021e044c0298e8d19f201cc7fd84691049014e00585210226000c2e089cd1c6e18d2005c00b09ce000c2c086a50b821954033806a80972f8418c8c8a8017012c00585c100ce017a005c0630b8213943a680530c5e24bc35791330caa170400180610096018c2c385810c5e002c35786a90be2422474181ef00db0a3c164400b8d5e12fc06982d31bea26a4005806d0bc61a6474185131392270c408876280df0f64497406d92e625c421e896c80bf24f46e3862e80971604025881700de01b402f406f8006170428a8325000a18ba036c6211be1012e270804b09c2137c27180030b821d340368581104501b626f84e30e9a25bc2e0865500fe27f434c82550a2a18ba035cccd0c5d01a612580ee80c30184033c65500c6422413a913480c719542e08869149901862e4805f8b8218bc029c5152465013601d8d3d1989012e2c3805e80773314664803a808314ac2b48560807b27341e6840b054e155a01dc3410aad000e026852f000600f400980530eda0e2477f86210096161c0208045006a00ec051820700b6412202fc0452091010600180130a5e014c3b686550bce3bfc51a8388807b014c2c0852f0006161c04a80110b8205c42ab803700be275c02288250c5e00f4020804b01462004103817d064a200a02fc52f0b82155c32a8a350afd012e00180530a5e17040dc822f0aad000e32a800301060a042c388a900a614bc3b685c10caa02548e3805e8007000c2c3852f0b82012c14485b71b420afa025c0030b0e014c03089d7008a018c2e0862f0b0214bc3b68a9b00960a5403380a30a3e081c258817d00be0254071882502e22002033c0a319b50186001852f0b8218846058eff1b42438c741870e8007014c297876d0b82195484480030c423bfc1448725146a3a0c74388cd0711000e026806100a617043178edd05d617244eb80030b0e14bc3b6805b0a02) (ReplayFast.packedGroup 6 0x18142928553068d02ee01f80ba817f02f401f866f0cea238a05ec03f017a19242a38848817b02f405f805b017e005433a864914fa2fd416e89db23cd02fe07581bd0c7a16f434c86590c920b7c24e8eff0b921a4a05ec66f17ea42ca01fc323064a09e405e86b7125e00fc0858137030d00fe76e863d064a02f435b839b096a19bc01f90b2817b13bc2788d08807f3b74075803f140e06f201fc32504f218f476e80eb037a124c2e0803f205613b405e8d6d022d02f633c86471eb20c0a05dc66f22ad004635980110bfa164205cc34b0f621ed43dc87fd1ea502d64ca89af07da2672058ca4318dd02be01882b8815b125c028408580060214022408783f2021a055d22709324752054cc5d17a60c6462140a7890e009a052c23d1032028432b84bb06c6025c42e809705ca028455982e50a820294076885510c20bbc82240a5897e08f40df885b10c102860508977069e206404b85411fea21747a4821d133102862a180a51032025c2a080ed1e922164050821d12f5029617280a50a86252a052c2e50d0627141f886bd12ed028e2a1889e81433fd41a788bd12ee0b9478d87e1196e206411e887105de21d49468023115d027e4f984b503ee2a1c30a409785ca025c04f8d1d013e12ec6908203013e227c0df800d014204848a18967242d02861fa8401026603a406d9264813f0b94101888b0a864a3204cc6111f0e143204bc2032091018e165819c8053018c2df80291d0219b2014c0630b7e3a0423c86570cee0fcc031841719be00a42598de708422a0a014c063006e07e42df86770fba11942d9830d1c4a117c014887c80c7025c031809708ee026204ec3d3114d02660139134812f025c01b808f01a5025e68e9197011f463427a84f30b41022e942854905c101e68cb823d226101c61698634806f00dc03c828f00e21d141b9867f07e6195c66f90cb141e1a52038cef90e8a0f1c32b902306ed00de01b84791a3a03e4147867f07e6195c784841f01b21a5c4648071035a034201bc74508f203e403c8e3b1db60cd4068801b006e045a03cc28f1fde03e423c83108057227c45288a707a600aa037c06f09d64752037c06f0b0227dc187872d0aa601e48c5877b097a0d5c07e407981162ac403780790d91022e33c862306121aca03cc72d0546405c5ca406f861e1604037828f00f10206298849480f30c2494e406f83aa350440640679d9a4334115402785a2009a01ac231006a1bc2013cfb51a5645e42b98327013a009a02dc33b14d2007c0338575096e195c34c806f00f2016c0bf82fb04463432037c46714d20cec00f81c900ce15d404084b700de3b8406c808b0cae1a646e382ab205a088c92b408b8cae12dc34c8b550d3e15541be835c81030cec5348707003f0cec534846701a6007c00a867902520a3c8ea92270166139440e80d70cc1007e19d8a69096e226c00f808b2282176c04083f7011e03541ae408b867629a40458095036e06e41aa408b867629a423391350bb629944dc80810692193c452865f0d0e1efc04580f113cd024e00188a6811f0fe41fb91710129023633c9227061248848ea817f102a1aca045cd390fd21f843658cb707d1022634789be810f14bc51d859f11fa1cca042cab50019020e1e18146810312ec439407d8c8e0a4a038c3fd08c101be08983a080d7195c3e0406980e644ca033c4b90b2e21ca032c1e51141018e25d92391d02153c4604061936e26bc4d4828d1329017e02990890d86275476b405383f2190c57386c2809b21e449c404b8aa63ad4398404191ea469c01ec78f114900ee3378736806709bc476403180621cea00ac4db002a291c160803323aa034a019c03300760b048cb4033a06200544e585ff09b60bd4319836109623f2c020872f095605f403f803d21ee037485b8033022215c44df4041802a21ec26d8a470cea0104320864f1089010600a84db148e18cc3ba8040807b028443d4015807612c4381801510f601bc2c8401589b61d8400a86b708720b0452b86471bf205f43f88f590962129c43d830b1ad6027c8af40158c66121c01e80150962136c2548fcb0c66120c3bf90b7038e162200ac03d0962136c7e5887b0096295c1df80150c31012e43d863309b612c432384a7008301048d2401589b61ad400a8a5702fa25e43024041890620ca01ecbf510f612c426d8fcb002a295c1df803d094e37e413189790f8a16944348e390caa162201ec1330c8221ec52b83bf002a136c25884ab007a1f142d28868807b296c30c403b8962136c902402f85ea151435b4019941216c2008c5ef125e13c4496400b8a4e072c2b2842f0539000e32a85c1238e000c452896f003202542a685810006195401d804b005e0b9c34587e30fc21ee465b800b051e00440db81b90ffe342c8a088910c2d00469008f532431002e2c0801912de00ec025802f05d21a2c3f487b50016013441a400b8006002c2c080190096014401d80d300221a2c3f487b506ca170413a8edd1046016c17c8041069a0f342e4803c809b48046b488da809725bc00c801100a6002c00184670a420f5c1ec862d08ce0d94020832501a60a3c16f919908ba0cea020c885060a034a01dc0190016000c01d403d90de236c451403ba3aa034c81682fd084d00be4b78808804b175c1a58b97234d00662c388a88027175c02040118016)))) (q (q (ReplayFast.packedGroup 6 0x242c38031008b01144d4827111622c72022c045018101762e2862f002716040e98031000619545ea861b002612f2018c03700120794018897f0502476c42585eb11e601cc3ad40458fc232dc3f187b9233645047a9912a806f161c02e803700de011202ec58700120b4c02e404d935201340e589070316207a02ec5c5000616040ec80950b0e1604025c0011352072c48840378d3e161c0049196802700242c381d31b4a16042e286a50026034c1698391135200044fe8adb04aa03442f183130396241c4a183810151004e2e28adb006e160400181d30b0e1724009869f016a26a2009c0091b4a06dc0dc80030caa161c2a68dfb1ada004c147871d1a1612244ba86ad18b1004e2c385530a9a16042e481b70006171432a80370a96218c821828f057219448f488ff100a119c14d889b0d5a42040304009839a3b7405681f9015a001451c81d305b20bac2e286550d32012c7e480091c2a153410f80810a6616047d7858703ce000c44f82d51da612f42a586510cb21a0402e84fd0d2a11e4058836500261a1c3f187e90fc21ee43da8cb710de229404d834b10ea234a04dc997157623e2009c9a90136250c00989488137072c482809b11620324616409b986e30e42eb8dd880bb390c05886948013012c7e48081079e28e40e985870b02000c44f80050b8a195439881c70aae026c325864d0d3238fc02e84bd0d3e21440078423135204ec233829b00120b7c175861d126602e44f540819472074c2a98eb70e61012e76e8a390b0e16040258681015a17240e980050caa035416a81f501021534328854b0155020644d809500c1012e2e28275147202b42c080d103a60014001865501aa37cc5ea83c90d3207d402580810d2a12f206ac1f90159034612a91590c1502b6001889f000a28e413a85c50caa1d4411685810b0e074c4798edd152201dc27e8e5d0d320bac3178e4d057212f42e4837f11262fac143864910de478444d86ad015a26a44db81cb053d02b64958259132d001621d85c50caa1a6451c8275000a3f142fa80dd0b0200c472e4005a06a0b2c76e80ad0b8a10ec8a7800305a203542c08731000a38dc32583fb0806155c53580d081ab02b40dc81b70eee1604002ca391dba0b642e28275000a12bc8ac85af1d8500160188004815b171432a86991dba0bac001914f14723f242c383cf00620b5406a80ad05b207d444f91ef097e1d6439881b90a9a1df432c911720661e7c48240d5947219540018fc910a209d42e28163229e161c244858108761a6476e81cd015a0b6434084af0c963b7c45c80d5022d037613a8a030ea102ae00184bd246501be055800300dd035e4528ea9115d02fe05f852d051e195401580d71a15036e06981e522590366447886c816b226c4d7852b016902c61fb8e10809f000c55a80b1009e281c52a404f81622e548718ab70a5e22dc0278da122720e22058cb9521c6179c6d180d900062ad405840d98b0e000c24440b18006202c2f3858705a62adc2c081db00022e5475d80d9135225d405840d98b0e000c4ba8ab70b02202c0ed852f0d061704169800101b2217c4f240d98bce14bc62388b903c22c22066cd3d0926101205fc1b703a1025e25c913480d7439444f402b81b600ac04b84b7012a19542a88698805702fc04b80950cfa018c3f587a1113e29a41e9802b0fea46bc286402b913e0f4c53480630fd61e84286852d012e44fc3068a69113e02fc25f91af09660fd403584a7070e00ac45540bfa53e036c33e80bf113e29a406e40bfa4e6195433e80d9017e048c41c40bf8c1a02fa04bc581012d01f62f985bd0a5a0a3c184807d1ebd025e45380cd012e227c236867d01bb018c3f587a10fd21b2c184809987a60262066c097113e11b403188ab019a036e2c088a6819b1fac3d0889b098a439204bc0cd00c61f8c04b80db1156000c45387e1196e1e2444d889d099248f433288cf1955036e258918a812f000c45380630fd21b2c04b8309256a1724309825d23a612fc45280150caa1f8c3c480db064a02fe00a80be81b7048c192928d152e485a04bc361002a19f404b8a5e81b3297c1b08015012f17cc32a8eff04fa0ad442040638d0e197c031868b00b6025c32e88c521620bfc8a1409780c634e48a5868680c703640318b53006e34e468e921880c7018c06c80371a72025c06d81cf01b1018e06e868b08ce018a06ec0d9006e1d7206cc68b1516036c2bc80d881b7104406ccd391155035e0dc8094803f202c00f40979142025c43040d58caa0a42068c35f11dd033694f92768197163c00185908157000c91980ab0119019e863806681932ebc5ae8bc9160230ec0a082f2818f248407240c5890a009a01ace370069030e0e5868f000102de17e8123016d030600f868a817f034c33c812906120a3c913901500da32cc1058740817b0bc434540b788d60c9425c86f50d9a06ea017c677005e04ea01fc66f216500be33a803f017a00bc4738675007e0c8c16386790c8e030427786b7078a12bc7ac8077017e12cc34b803f017a00bc33780bb002a191419280b71d1a19bc70b9036816f045c05b82950e79030605e803f0cea0c9413682730c0a01fc27886b6805f18f43238325096a269c136836313c213bc01740bb817a02fc01f80bb01d619d432286490c8e0b7c76b82dd0bd2127424c81f10d6e) (ReplayFast.packedGroup 6 0x72008c0150021003600a80050d0601e4341800d0b22005e00a8005002e006c2f9897f2091006e00b800f000a007405f86c8803344ac0169130802f1a0c0028079002b005400b80190d06164c04a8d3d0926007c25a813319ee058400d401f800a005400b80190d06164c169801d0b9e000413e8ab3039620a200cc01d0d06079452c858a802f005400e8017000a003c050801d001a483200bc0231095005600b880b0029005e3418593002a48840078d0714960bfc913828f0612002432a852f2312025403e8d41253a033200ac0170032005405f87408033018c3f587a10fd21b2c3f18789001e002400b92210612489c52581e70242006440388dd116611bc04c401980c61f8c3dc800f0146229429480d6802f005400780470612023469b8606802b0014364800f801e005400c86830972462c2c94015801e211c00b8015000a00da00ac00f002a007423580052419005600c801500c61f8c3c481a90612475491384bf0242007c01780390922347c1f589c0807306a4184922723aa12fc00a80630fc61e24090801f005e006446b402f80121acc2e480630fd21b2c958401f913a07ec2484019801e006400f830f02520024510800309721dec84480cf00fe2a1c02b828a80331a0c00c801c803f000c007800506a2007c40581ae801f0014007904880331b0434280ca801f003c17f8019001e005400483090e3e1acc7cc857100d900662e1800f061e00245108129002a1d3403f89f50bda1a7c6a0830900d9003e007823d00230014898400f800a007452c85cf0d060b4c000805501b1002600c8011005e001400480190c7a003c2de88692091003e0178005001e19dc90680378576450a017c009003203b42de863d0c9221a4057803e803319e400e80190cea19bc2c7401d800a034a00cc0190126002200cc8a50cde002400a8675135219e443f89bb11b1003e33788bb001e005e002928c801f003c33c8017000a036a00bc66f1175003e33788bb1166002433c800501a608f425c863d06c64a32004c009002e003c00c86590d1219e44a589770142034c459800d114e1fa43658630803319e400b80a1001e034c00486770cb2006434487e90fd61b2c3d0801d113e230c446824911ca439428885c904ba099c25f84c10486227404f8842803b19640048017001e006434486790cee227c06987eb0f424394288816d07a61fa436587e30ee61d7c12488e50b92388c11d809107ca3bfc443837f0dd23d041ce826521fd006633c80170142002400c8679001e034c453800d11a222345fa912e803319e400780d30032003445340198cf2003c06986590d121f8c3c488dd003216ec45340198cee191445388c30bce0062008c6450c92004200bc66f1151004676b86ab17190036009804e801319dc3378974800b0034008918b001e00740dc81230012001401782fd002e0c9409c827303da022a017c01100720032007c011001a00240078675112d003e0078011001a002417e8005249229444f7832502fe0b840f68094801f023c006c011012a00bc007800d0a721a0c0428590801f004404a802f001e0bf435992490caa0014341858d19e2495c08185390b2100be00782fd0d66492400886551342001405b87d909ce1634678925719ee193c14b85bd0f8e3e1407f89e30d31003e0088649006e000c04a804b05fa33c402288d5001e00ba025c011012a02dc01b40459b4227b201bc011008a16f402786790cee1a0c01b404580220254002864913da1c147684033849e075a00bc36106020bf448b8069153100462cd8f4905fa34da002c0050f56114c17e80bb249213c42779132800b114c0028655002e1a0c17e869901761ad4278849913be0042002c005002e1a0c01980378b9e164433a86a6800b001402740338d06171c018c02b0b21005e2a880948027161c018801300de00dc2c090c700120b4c069804a802700c401b85530a9a06dc0dc85810006171432a8013002e0a3c685877d00a200cc15691ed05ba23fc10c8f9110c618ba019c003006e00c40098017051e15340dc8655036e342c02885c50b021ddc01981d30b0e154c02288510099014604180f500a10136022872715b612bc89181dc808b2c6447986348067385470b8d151ad9005e01b85530b0e002400b8e151c6e35b4038879b0511005e2c380370062002406985810aa606dc0e9883105a60004001804d002606e42e280450066005c189818500a2294a022c22100c1005e2c380d30b020b4c0008003009a2bc40f08bcd0c5a0a2403840138b0200dc2a981b703a620c40188587001206e4001801700ea01cc03b8277071a004c16980d306260004045804d043e01c470a80608027005c2c080370a9a06e432a81b7051e342c00184fd04ee004c2a981d3106200242c3803100ba3854022405d802e09dc02e40178b0200dc2a981b703a620c4018854d0372161c00480030caa23cc00b807b10a20e340388307051e04d40368d0b136245c200bc5c5006e074c47980331ada16042a981b7106200c42c380090372000c00b82d301a60c4c000808b009a0864030caf103c22f3200bc5c5006e074c4798033002600c42a681b70372160400480030caa0a3c03f8d0b09ee014403082190c5a47041e6801706f1018632a80370a9a0a3c0db800303a606e468584f71ada004c2c085531062)) (q (ReplayFast.packedGroup 6 0x2e2c180028013002c00488aa801721bc33382ef062a001c002800324ee44d400588a1001a1614453400d80821ff436585f7007a349a005c0030b0e0794453800f114a09a42bd4009800603b42c18007914600060008003116a21bc00880270ab2001403380c2800344d400380010012175c45240098002002400180051b9e229444e80030b0e2284002865310d213541998a628013002c2ac800d002200040038003114e18042268017059a002200bc003000a3cb41ed800f18f9002e00180051e5a005c000800b114e001c00c801b003a000c0138467001a00042ac844d114e001c00f89931336130c4d687d0803f229c295801f07fe264200fc637113d00764ab894f0c6e254200dc4c7000d00660028dcf0005005e000800b114e001c00280030ca6243c796890d0c6e40ac485400b800e00140018dcf002e242c00584bf09863cdc486400b800600146e780171216001c00585d70b0e2284293866307023f9a00bc0070016175c00180110b0e22840028dcf039615dc012804904ea253c79684c312a1002e00088a4800f00344554001801a22ac008800b001a00042ac801705d6001c0198b8e802f002c00088a722761fe43d385d1002200342ac80050032021c00b401983ca04ac5d888a0802f22847a186030f6d002e00088a700221564004856a8003004400280030b0e00040e08e388003002c00088828017002c00885591106000c2c38005004e38e413a8751006a3ebc044400b8006161c4508011000a194c00b889f0f5a3a048158899113a137426187a5196e002c884886e802f000c008865310ee1eb2005c24d002a1eb2000c0030b0e2284008800d0ab2005c14c81cb218e000400c889b00361a3c005401b8006194c26284c9113e28d444e400b85de072c14c83150cc6442414f87fb050e1ce43d98ed700be002c0638c368033000c2c3837d002e0c5414c855903960bbc008800d000a11fc00c801b22120a7c3fd82870e720a7476b86c301be1e6c41682528037000c33882990022003425f845b0c9e0fec44e84c300be227a00cccc5212e0ddc2da8a010c5d005e0d980030b0e228418a8011000a21bc89a8f431daa373c5ce87a5113e227417585e48027000c339839f059e25f427b86ad17f5004600988a124ee004444c88390006009c23380050ca61fb41748809205645ec44e4013907200344558003000a194c2c388a70ba24ac452687cb205621a465b889d1e0e227a008c003018a49da006c00301da00442c3800d0ab200ec93b4011801a49dc006800301da161c4538011087622740f2886f002626ec4ab4013800603b42c388a700422292008d135001b29b4001400991061744756826905d62e7414792711149001600488a7000a220c2e191508013183400280031106002400892770b7e171445288a10b9a00343dd87b90f521f3418b8feb248612fc19983cf0a36003a006c0090022001493b85bf114a17342e2800d1141004634b80031156261c2d3918b0da100260028009114a16fc93b4009800a1a5c0088009114100464378005110615044c385cd11ea1fe43dc800d842244d402187208013462c93b4005801200142df88a4801300140018027114a20e42dd85bd0fda229c45081bd130e0ba4132880900120bac006835906661a3c5f9400d8006009c233848108ee16a444f8aa1229a16b2004c8a1000603141ac833317da23a45fe40058006001445382d10c520c9a002c003000a29b44554005800a228434b918b0b2a000c01384870b71001694f886f0a521734333800505d61a8429f87f90f4e1ee42ce8fea800b000c0138467000a18e414382dd23b2079c44c867b0902227a002c6670d2e000c0048005097e1e341c98320801314a42e680271e3a35641998481154100161bf8381113a129c39783e7066610da001c8a9000600142dd85bd1e9100164548013001a018c3f08cb70fc61e9c00880050012000c0fc81e5114200345ce801505d609341f08fd4801b0024001801103ca001434d88a91e92014c006401580ae01645ce828f060a3c0c29e812f1c19004e00880090006019417288a88023002493b88a905ca228432a902b000a002493b800311520b94450808508d6050c69487eb0f42227c453889d098601aa002c0090006001493b81e5130d001600288a8801322a489a8009000b001445540099152196c0019135149a16fc0fc82e51142004c297897f114e14f42e48cb917420bac12e806913f9000e45288a9002200245268003103244d47a581e700c61f8c3dc831d039a229a008c0030a82261a004c8a90006206403187e30f7222943d38feb0cb61fa436583331b1a1a8c4534003914a22a40019135000a0042001c8a9000616e44508013002a034c0048011802222aa00ac8a9062a001400880150f9e1f940318fc310dd005645480030b72228400988a7133e0f4c04a81b90c22113400a889b00b600ac3eb8a410f3e227425f8a48802b04f468e89830179004645480030b72228400988a71a721fa43659243001f027444f4003914222a400188a7114a004400792768023000c45386550b8a21a445488a5226a003e0028256801300240148030801b228405288690479002600a800d0012150400e80630fc61ee40028018801300440078005001a1b24004800d0036007400b8309051e02cc274401b80de) (q (ReplayFast.packedGroup 2 0x229c2e482eb0935004600380030b0a229400292111139003e0048003116a220a005c001000a002445080ed037a06d400940018002002c4514005800a04f489a929f0011001600280030ca640ac40440098006001c004858311421614062802708ce0d6419983db001e2252006c0051c72000a004c0091105) (ReplayFast.packedGroup 1 0x400180a70002025c0064001913e000407688ab0016001c002800900062274261800f0f5a00442c28535171a07e400a8b9d1afe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35399 : (runProg 6 (evenMask 217) (s35399,get4 s35399 0) p35399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h36 h64 h76 h80 h84 h90 h93 h100 h102 h116 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R (R (R (R Z4265 u26 26) u36 36) u90 90) u100 100)
  have u67 := (R (R (R (R Z4266 u26 26) u36 36) u90 90) u100 100)
  have u5 := (R (R (R (R Z4267 u26 26) u36 36) u90 90) u100 100)
  have u69 := (R (R (R (R Z4268 u26 26) u36 36) u90 90) u100 100)
  have u20 := (R (R (R (R (R Z5076 u26 26) u36 36) u84 84) u90 90) u100 100)
  have u38 := (R (R (R (R (R Z5352 u26 26) u36 36) u90 90) u100 100) u102 102)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35399 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4921 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1072 u69 69),Z5962,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u121 Z2126 121),Z7536,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2872⟩,⟨⟨Z334,(R (R Z5326 u26 26) u90 90),Z334,Z334⟩,⟨Z1232,(R Z6314 u80 80),Z1232,Z1232⟩,⟨Z2280,(R Z7765 u28 28),Z2280,Z2280⟩,Z3069⟩,⟨⟨(R u76 Z574 76),(R (R Z5415 u26 26) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1588,Z6817,Z1588,Z1588⟩,Z2453,Z3427⟩,⟨⟨(R u71 Z748 71),(R (R Z5670 u36 36) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u38 Z1879 38),(R Z7069 u80 80),(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u116 Z2693 116),Z3725⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4979 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,Z6034,Z1114,Z1114⟩,⟨Z2185,(R Z7593 u28 28),Z2185,Z2185⟩,(R u116 Z2910 116)⟩,⟨⟨(R u71 Z370 71),(R (R (R (R Z5357 u26 26) u36 36) u90 90) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1364 u28 28),Z6418,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2334,Z7831,Z2334,Z2334⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z599,Z5474,Z599,Z599⟩,⟨(R (R Z1654 u94 94) u128 128),Z6885,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R (R Z2505 u80 80) u128 128),Z3501⟩,⟨⟨(R u65 Z843 65),(R (R Z5695 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),Z7286,(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,(R (R Z2744 u54 54) u61 61),Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5201 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),Z6122,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2219,(R Z7688 u28 28),Z2219,Z2219⟩,(R u121 Z2952 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z5383 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,Z6582,Z1389,Z1389⟩,Z2402,Z3321⟩,⟨⟨Z654,Z5503,Z654,Z654⟩,⟨(R u65 Z1701 65),Z6919,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2560,Z3610⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5758,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),(R (R Z7413 u28 28) u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z2809 126),Z3818⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z5257 u36 36) u100 100),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1191,Z6206,Z1191,Z1191⟩,⟨Z2239,(R Z7737 u28 28),Z2239,Z2239⟩,(R u57 Z3022 57)⟩,⟨⟨Z506,(R (R Z5399 u26 26) u90 90),Z506,Z506⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z6733 u80 80),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2433,Z3375⟩,⟨⟨(R Z703 u94 94),Z5609,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1763 u102 102),(R Z6992 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z2634 u52 52),Z3674⟩,⟨⟨(R u20 Z976 20),Z5812,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z2080 u102 102),(R Z7473 u80 80),(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z2850,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z4940 u26 26) u36 36) u90 90) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1079,Z5978,Z1079,Z1079⟩,⟨Z2151,Z7551,Z2151,Z2151⟩,Z2876⟩,⟨⟨(R u7 Z338 7),(R (R Z5344 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1250 57),(R Z6334 u80 80),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2289 u100 100),Z7779,(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u76 Z581 76),(R (R Z5444 u36 36) u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u93 Z1592 93),(R Z6844 u28 28),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2463,Z3443⟩,⟨⟨Z768,(R (R Z5674 u36 36) u100 100),Z768,Z768⟩,⟨(R (R Z1919 u69 69) u102 102),Z7086,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,(R u116 (R Z2713 u100 100) 116),Z3735⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5030,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1123 u94 94),Z6050,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2189,Z7602,Z2189,Z2189⟩,(R u116 Z2917 116)⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5361 u26 26) u36 36) u90 90) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,Z6446,Z1372,Z1372⟩,(R Z2344 u125 125),Z3254⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z5481,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,⟨Z1659,Z6889,Z1659,Z1659⟩,(R u57 Z2512 57),Z3517⟩,⟨⟨(R u65 Z851 65),(R (R Z5700 u36 36) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1986 7),(R Z7300 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2755,Z3778⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),(R (R Z5205 u26 26) u90 90),(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨(R u71 Z1158 71),Z6146,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2223,(R Z7694 u28 28),Z2223,Z2223⟩,(R u121 Z2957 121)⟩,⟨⟨Z440,(R (R Z5387 u26 26) u90 90),Z440,Z440⟩,⟨Z1393,Z6626,Z1393,Z1393⟩,Z2413,Z3328⟩,⟨⟨(R u30 Z660 30),Z5508,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1712,(R Z6932 u80 80),Z1712,Z1712⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3642⟩,⟨⟨(R u20 Z922 20),Z5766,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2022 71),(R Z7422 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2825,Z3825⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5281,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u20 Z1200 20),(R Z6234 u80 80),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2243,(R Z7744 u28 28),Z2243,Z2243⟩,(R u57 Z3032 57)⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z5403 u26 26) u90 90),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z6764 u80 80),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2438,Z3384⟩,⟨⟨(R u7 Z710 7),Z5617,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z6996 u28 28),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,(R u116 Z2642 116),Z3691⟩,⟨⟨(R (R Z1044 u5 5) u29 29),Z5830,(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,⟨(R u57 Z2086 57),Z7497,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2854,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4945 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u30 Z1087 30),Z5998,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7578 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z342 7),(R (R Z5348 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R Z6362 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7800,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u76 Z588 76),(R (R Z5452 u36 36) u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1598,Z6856,Z1598,Z1598⟩,(R (R Z2480 u46 46) u64 64),Z3449⟩,⟨⟨Z782,(R (R Z5680 u36 36) u100 100),Z782,Z782⟩,⟨(R Z1923 u69 69),Z7158,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u116 (R (R Z2717 u84 84) u100 100) 116),Z3750⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5046,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1128 u94 94),Z6082,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2204,Z7613,Z2204,Z2204⟩,(R u57 Z2939 57)⟩,⟨⟨(R u1 Z402 1),(R (R Z5375 u26 26) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1376,Z6490,Z1376,Z1376⟩,(R u126 Z2377 126),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z632,Z5485,Z632,Z632⟩,⟨(R u1 Z1674 1),Z6893,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u121 Z2541 121),Z3525⟩,⟨⟨Z859,(R (R Z5704 u36 36) u100 100),Z859,Z859⟩,⟨(R u7 Z1993 7),(R Z7343 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2766 u125 125),Z3786⟩⟩,⟨⟨⟨(R u38 Z267 38),Z5214,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u71 Z1167 71),(R Z6174 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2228,Z7713,Z2228,Z2228⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u76 Z470 76),(R (R Z5391 u26 26) u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u76 Z1439 76),Z6674,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2423,Z3341⟩,⟨⟨(R u30 Z669 30),(R (R Z5591 u36 36) u100 100),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1732,(R Z6941 u80 80),Z1732,Z1732⟩,(R u116 Z2599 116),Z3649⟩,⟨⟨Z958,Z5783,Z958,Z958⟩,⟨Z2038,(R Z7439 u80 80),Z2038,Z2038⟩,Z2830,Z3829⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5317 u26 26) u90 90),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1217,(R Z6254 u28 28),Z1217,Z1217⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z7751 u28 28),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u76 Z522 76),(R (R Z5407 u26 26) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1574 u29 29),(R (R Z6783 u28 28) u80 80),(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2443,Z3390⟩,⟨⟨(R u7 Z719 7),Z5630,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1802,Z7031,Z1802,Z1802⟩,(R u116 Z2646 116),Z3707⟩,⟨⟨(R u93 Z1051 93),Z5848,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u57 Z2102 57),(R Z7522 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z2860,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4949 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1103,Z6014,Z1103,Z1103⟩,⟨Z2173,(R Z7589 u28 28),Z2173,Z2173⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z5353 u26 26) u36 36) u90 90) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,Z6386,Z1341,Z1341⟩,⟨Z2325,Z7818,Z2325,Z2325⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5468,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1614,Z6878,Z1614,Z1614⟩,Z2491,Z3472⟩,⟨⟨(R u1 Z817 1),(R (R Z5688 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u38 Z1937 38),Z7214,(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z2735,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5196 u26 26) u36 36) u90 90) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),Z6106,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2212,Z7629,Z2212,Z2212⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z5379 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1381,(R Z6550 u28 28),Z1381,Z1381⟩,(R u126 Z2390 126),(R Z3263 u125 125)⟩,⟨⟨(R u93 Z644 93),Z5492,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1694 65),Z6897,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2548 121),Z3575⟩,⟨⟨Z909,Z5753,Z909,Z909⟩,⟨(R u71 Z2007 71),(R Z7398 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z2771 u125 125),Z3803⟩⟩,⟨⟨⟨Z290,(R (R Z5248 u36 36) u100 100),Z290,Z290⟩,⟨(R u71 Z1174 71),Z6190,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2234,Z7727,Z2234,Z2234⟩,Z3018⟩,⟨⟨(R u76 Z481 76),(R (R Z5395 u26 26) u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u93 Z1487 93),Z6715,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2429,Z3355⟩,⟨⟨Z696,(R (R Z5595 u36 36) u100 100),Z696,Z696⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6961 u28 28),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z2613,Z3665⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5798,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z2076,(R Z7461 u80 80),Z2076,Z2076⟩,Z2838,Z3835⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5321 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1228,(R Z6294 u80 80),Z1228,Z1228⟩,⟨(R u76 Z2272 76),(R Z7758 u28 28),(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u76 Z529 76),(R (R Z5411 u26 26) u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u93 Z1581 93),(R Z6796 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2449,Z3417⟩,⟨⟨(R u7 Z725 7),(R (R Z5666 u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z7058 u28 28),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2652,Z3713⟩,⟨⟨(R u93 Z1058 93),Z5868,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2119 121),(R Z7527 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2865,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4935,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,Z5966,Z1076,Z1076⟩,⟨(R u121 Z2128 121),Z7543,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2873⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z5340 u26 26) u36 36) u90 90) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1233 u84 84),(R Z6318 u80 80),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u76 Z2281 76),Z7769,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3071⟩,⟨⟨(R u76 Z575 76),(R (R Z5416 u26 26) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1589,(R Z6829 u28 28),Z1589,Z1589⟩,Z2454,Z3428⟩,⟨⟨(R u71 Z749 71),(R (R Z5671 u36 36) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1897 u5 5),(R (R Z7072 u28 28) u80 80),(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R u116 Z2694 116),Z3727⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4989,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1115,Z6038,Z1115,Z1115⟩,⟨Z2186,(R Z7594 u28 28),Z2186,Z2186⟩,(R u116 Z2911 116)⟩,⟨⟨(R Z386 u80 80),(R (R (R (R Z5358 u26 26) u36 36) u90 90) u100 100),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1366 u28 28),Z6426,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2336,Z7834,Z2336,Z2336⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R (R Z620 u5 5) u29 29),Z5475,(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z6886 u80 80),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,(R (R Z2506 u80 80) u128 128),Z3503⟩,⟨⟨(R u65 Z845 65),(R (R Z5696 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1977,(R Z7293 u80 80),Z1977,Z1977⟩,(R Z2745 u61 61),Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5202 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),(R Z6130 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2220,(R Z7691 u28 28),Z2220,Z2220⟩,(R u121 Z2953 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z5384 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,Z6586,Z1390,Z1390⟩,Z2404,Z3323⟩,⟨⟨(R u30 Z655 30),Z5504,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1703 65),(R Z6922 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3611⟩,⟨⟨(R Z915 u90 90),Z5759,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2018 71),(R Z7416 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z2813 126),Z3821⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z5268,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u20 Z1193 20),Z6214,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2240,(R Z7741 u28 28),Z2240,Z2240⟩,(R u57 Z3029 57)⟩,⟨⟨Z509,(R (R Z5400 u26 26) u90 90),Z509,Z509⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6739,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2434,Z3376⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5610,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z6993 u28 28),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,(R Z2635 u52 52),Z3675⟩,⟨⟨(R u20 Z982 20),Z5816,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z2081 u100 100),(R Z7482 u80 80),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z2851,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4942 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u30 Z1081 30),Z5982,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7561,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z2877⟩,⟨⟨(R u7 Z339 7),(R (R Z5345 u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1251 57),(R Z6338 u80 80),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2295,Z7781,Z2295,Z2295⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u76 Z582 76),(R (R Z5446 u36 36) u100 100),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u93 Z1594 93),(R Z6845 u28 28),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2472,Z3445⟩,⟨⟨Z774,(R (R Z5676 u36 36) u100 100),Z774,Z774⟩,⟨(R (R Z1920 u69 69) u102 102),(R Z7097 u28 28),(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,(R u116 (R Z2714 u84 84) 116),Z3737⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5034,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1124 u94 94),(R Z6062 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2194,Z7605,Z2194,Z2194⟩,Z2920⟩,⟨⟨(R u1 Z395 1),(R (R (R (R Z5362 u26 26) u36 36) u90 90) u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1373,(R Z6454 u28 28),Z1373,Z1373⟩,(R Z2345 u125 125),Z3255⟩,⟨⟨(R u93 Z628 93),Z5482,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u1 Z1663 1),Z6890,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2518 57),Z3519⟩,⟨⟨(R u65 Z853 65),(R (R Z5701 u36 36) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1987 7),(R Z7302 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2757,Z3780⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5206 u26 26) u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u71 Z1161 71),Z6150,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2224,Z7705,Z2224,Z2224⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5388 u26 26) u90 90),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u76 Z1426 76),Z6634,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2417,Z3335⟩,⟨⟨Z663,(R (R Z5588 u36 36) u100 100),Z663,Z663⟩,⟨(R u38 Z1718 38),(R Z6933 u80 80),(R u38 Z1718 38),(R u38 Z1718 38)⟩,(R u116 Z2589 116),Z3644⟩,⟨⟨(R u20 Z926 20),Z5771,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2023 71),(R Z7427 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2826,Z3826⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5296,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1206,Z6238,Z1206,Z1206⟩,⟨Z2245,(R Z7747 u28 28),Z2245,Z2245⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z5404 u26 26) u90 90),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1553,(R Z6779 u80 80),Z1553,Z1553⟩,Z2439,Z3385⟩,⟨⟨(R u7 Z713 7),Z5621,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1789 u3 3) u36 36),(R Z6997 u28 28),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,(R u116 Z2643 116),Z3692⟩,⟨⟨(R Z1046 u5 5),Z5833,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u57 Z2089 57),(R Z7512 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2855,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4946 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,Z6002,Z1088,Z1088⟩,⟨(R (R Z2162 u46 46) u58 58),Z7581,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z343 7),(R (R Z5349 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),Z6370,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7802,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z592 76),(R (R Z5453 u36 36) u100 100),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1604,Z6863,Z1604,Z1604⟩,Z2481,Z3469⟩,⟨⟨(R Z783 u12 12),(R (R Z5683 u36 36) u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u38 Z1925 38),(R Z7195 u80 80),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u116 (R (R Z2718 u84 84) u100 100) 116),Z3752⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5052,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,Z6086,Z1129,Z1129⟩,⟨Z2207,Z7615,Z2207,Z2207⟩,(R u57 Z2940 57)⟩,⟨⟨(R u1 Z404 1),(R (R Z5376 u26 26) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1377,(R Z6538 u28 28),Z1377,Z1377⟩,(R u126 Z2380 126),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u93 Z635 93),Z5486,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u1 Z1675 1),Z6894,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u121 Z2542 121),Z3550⟩,⟨⟨Z864,(R (R Z5705 u36 36) u100 100),Z864,Z864⟩,⟨(R u7 Z1995 7),(R Z7358 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2767 u125 125),Z3787⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5221,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u71 Z1169 71),Z6178,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2230,Z7715,Z2230,Z2230⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z473,(R (R Z5392 u26 26) u90 90),Z473,Z473⟩,⟨(R (R Z1442 u84 84) u90 90),Z6678,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2425,Z3351⟩,⟨⟨Z683,(R (R Z5592 u36 36) u100 100),Z683,Z683⟩,⟨(R Z1736 u36 36),(R Z6949 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u116 Z2602 116),Z3651⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5790,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u38 Z2044 38),(R (R Z7447 u28 28) u80 80),(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z2832,Z3830⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5318 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,Z6258,Z1222,Z1222⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z7753 u28 28),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u76 Z523 76),(R (R Z5408 u26 26) u90 90),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1577 u29 29),(R Z6786 u80 80),(R Z1577 u29 29),(R Z1577 u29 29)⟩,Z2444,Z3412⟩,⟨⟨(R u7 Z720 7),Z5648,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1805,Z7054,Z1805,Z1805⟩,(R u116 Z2647 116),Z3708⟩,⟨⟨Z1053,Z5849,Z1053,Z1053⟩,⟨(R u121 Z2112 121),(R Z7523 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2862,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4950 u26 26) u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1105,Z6018,Z1105,Z1105⟩,⟨Z2177,(R Z7590 u28 28),Z2177,Z2177⟩,(R u116 Z2905 116)⟩,⟨⟨(R u71 Z364 71),(R (R (R (R Z5354 u26 26) u36 36) u90 90) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,Z6390,Z1358,Z1358⟩,⟨Z2326,Z7820,Z2326,Z2326⟩,Z3211⟩,⟨⟨(R u76 Z596 76),Z5469,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u30 Z1620 30),Z6880,(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R Z2501 u128 128),Z3475⟩,⟨⟨(R u1 Z821 1),(R (R Z5689 u36 36) u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),(R Z7217 u28 28),(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,Z2738,Z3757⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5198 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),(R Z6110 u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2213,Z7631,Z2213,Z2213⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u65 Z422 65),(R (R Z5380 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,(R Z6554 u28 28),Z1384,Z1384⟩,(R u126 Z2393 126),Z3317⟩,⟨⟨(R Z647 u69 69),Z5493,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u65 Z1695 65),Z6898,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2550 121),Z3577⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5754,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2010 71),(R Z7400 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z2800 126),Z3805⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5250 u36 36) u100 100),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1175 71),(R Z6194 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2236,Z7731,Z2236,Z2236⟩,(R u57 Z3019 57)⟩,⟨⟨Z484,(R (R Z5396 u26 26) u90 90),Z484,Z484⟩,⟨(R u93 Z1490 93),(R Z6716 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2430,Z3359⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5596 u36 36) u100 100),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6964,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z2625,Z3670⟩,⟨⟨(R Z969 u67 67),Z5800,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z7468 u80 80),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,Z2842,Z3837⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5323 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1229 u84 84),(R Z6298 u80 80),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2274,(R Z7759 u28 28),Z2274,Z2274⟩,(R u121 Z3058 121)⟩,⟨⟨Z531,(R (R Z5412 u26 26) u90 90),Z531,Z531⟩,⟨(R u93 Z1582 93),Z6802,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2450,Z3422⟩,⟨⟨(R u71 Z742 71),(R (R Z5667 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1816 u67 67) u100 100),Z7061,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,Z2657,Z3716⟩,⟨⟨(R u93 Z1060 93),Z5871,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u121 Z2121 121),(R Z7528 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2866,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4937 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,(R Z5970 u80 80),Z1077,Z1077⟩,⟨Z2131,Z7546,Z2131,Z2131⟩,Z2874⟩,⟨⟨(R u7 Z336 7),(R (R Z5342 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1234 u84 84),(R Z6326 u80 80),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u76 Z2284 76),Z7776,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u76 Z576 76),(R (R Z5417 u26 26) u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u93 Z1590 93),Z6832,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2459,Z3430⟩,⟨⟨(R u71 Z751 71),(R (R Z5672 u36 36) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1911,(R Z7075 u80 80),Z1911,Z1911⟩,(R u116 Z2697 116),Z3729⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5000 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1118,(R Z6042 u80 80),Z1118,Z1118⟩,⟨Z2187,(R Z7596 u28 28),Z2187,Z2187⟩,Z2914⟩,⟨⟨Z387,(R (R (R (R Z5359 u26 26) u36 36) u90 90) u100 100),Z387,Z387⟩,⟨Z1369,Z6430,Z1369,Z1369⟩,⟨Z2339,Z7837,Z2339,Z2339⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z621 u5 5),Z5477,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6887,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,Z2507,Z3505⟩,⟨⟨(R u65 Z847 65),(R (R Z5698 u36 36) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1981 7),(R Z7294 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2748,Z3775⟩⟩,⟨⟨⟨Z87,(R (R Z5203 u26 26) u90 90),Z87,Z87⟩,⟨(R u7 Z1148 7),Z6134,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2221,(R Z7692 u28 28),Z2221,Z2221⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z5385 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,Z6610,Z1391,Z1391⟩,Z2407,Z3324⟩,⟨⟨Z657,Z5505,Z657,Z657⟩,⟨(R u65 Z1704 65),Z6925,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3613⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5761,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),(R Z7418 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z2816 126),Z3823⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5273,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u20 Z1195 20),Z6218,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2241,(R Z7742 u28 28),Z2241,Z2241⟩,(R u57 Z3030 57)⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z5401 u26 26) u90 90),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6755,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2435,Z3378⟩,⟨⟨Z705,Z5613,Z705,Z705⟩,⟨Z1765,(R Z6994 u28 28),Z1765,Z1765⟩,(R Z2637 u52 52),Z3677⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5821,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z7483 u80 80),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,Z2852,Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4943 u26 26) u90 90),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1082,(R Z5990 u28 28),Z1082,Z1082⟩,⟨(R (R Z2159 u46 46) u58 58),Z7563,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z2878⟩,⟨⟨(R u7 Z340 7),(R (R Z5346 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1256 u26 26) u29 29),(R Z6346 u80 80),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨Z2310,Z7791,Z2310,Z2310⟩,(R u116 Z3105 116)⟩,⟨⟨(R u76 Z586 76),(R (R Z5447 u36 36) u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u93 Z1595 93),Z6852,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R (R Z2475 u46 46) u64 64),Z3446⟩,⟨⟨(R Z779 u12 12),(R (R Z5678 u36 36) u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1921 u69 69) u102 102),Z7098,(R (R Z1921 u69 69) u102 102),(R (R Z1921 u69 69) u102 102)⟩,(R u116 (R (R Z2715 u84 84) u100 100) 116),Z3738⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5042,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1126 u94 94),Z6070,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2196,Z7611,Z2196,Z2196⟩,(R u116 Z2923 116)⟩,⟨⟨(R u1 Z396 1),(R (R Z5373 u26 26) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1374,Z6474,Z1374,Z1374⟩,(R Z2346 u125 125),Z3256⟩,⟨⟨Z629,Z5483,Z629,Z629⟩,⟨(R u1 Z1666 1),(R Z6891 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2535 121),Z3521⟩,⟨⟨(R u65 Z854 65),(R (R Z5702 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),(R Z7322 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2758,Z3782⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R (R Z5207 u26 26) u90 90),(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨(R u71 Z1163 71),Z6154,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2225,Z7708,Z2225,Z2225⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z462 u12 12),(R (R Z5389 u26 26) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1427,Z6650,Z1427,Z1427⟩,Z2420,Z3337⟩,⟨⟨(R u30 Z664 30),(R (R Z5589 u36 36) u100 100),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1720,(R (R Z6936 u28 28) u80 80),Z1720,Z1720⟩,(R u116 Z2590 116),Z3645⟩,⟨⟨(R Z943 u3 3),Z5772,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2024,(R (R Z7434 u28 28) u80 80),Z2024,Z2024⟩,Z2827,Z3827⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5314 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1210,Z6242,Z1210,Z1210⟩,⟨Z2248,(R Z7748 u28 28),Z2248,Z2248⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z519 u3 3),(R (R Z5405 u26 26) u90 90),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1558,(R Z6780 u80 80),Z1558,Z1558⟩,Z2440,Z3386⟩,⟨⟨(R u7 Z714 7),Z5623,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1790 u3 3) u36 36),Z7009,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,(R u116 Z2644 116),Z3694⟩,⟨⟨(R (R Z1047 u5 5) u29 29),Z5837,(R (R Z1047 u5 5) u29 29),(R (R Z1047 u5 5) u29 29)⟩,⟨(R u57 Z2095 57),Z7514,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2856,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4947 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1090 30),Z6006,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2164,Z7584,Z2164,Z2164⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u7 Z344 7),(R (R Z5350 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6378,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7808,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R u126 Z3205 126)⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5464,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1606,Z6864,Z1606,Z1606⟩,Z2482,Z3470⟩,⟨⟨Z811,(R (R Z5685 u36 36) u100 100),Z811,Z811⟩,⟨(R u38 Z1928 38),(R Z7201 u80 80),(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z2719,Z3753⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5193 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1132 7),Z6090,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2209,Z7617,Z2209,Z2209⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z5377 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1378,(R Z6542 u28 28),Z1378,Z1378⟩,(R u126 Z2384 126),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u93 Z637 93),Z5490,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u65 Z1689 65),Z6895,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2544 121),Z3560⟩,⟨⟨(R u20 Z877 20),(R (R Z5706 u36 36) u100 100),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1996 7),Z7370,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2769 u125 125),Z3789⟩⟩,⟨⟨⟨Z285,(R (R Z5235 u36 36) u100 100),Z285,Z285⟩,⟨(R u71 Z1171 71),Z6182,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2232,Z7717,Z2232,Z2232⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u76 Z477 76),(R (R Z5393 u26 26) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u93 Z1484 93),Z6686,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2426,Z3352⟩,⟨⟨Z685,(R (R Z5593 u36 36) u100 100),Z685,Z685⟩,⟨Z1746,Z6951,Z1746,Z1746⟩,Z2605,Z3661⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5794,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z2055 u36 36),(R (R Z7449 u28 28) u80 80),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2834,Z3831⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5319 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1223,Z6274,Z1223,Z1223⟩,⟨Z2269,(R Z7754 u28 28),Z2269,Z2269⟩,(R u121 Z3055 121)⟩,⟨⟨(R u76 Z525 76),(R (R Z5409 u26 26) u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1578,(R Z6789 u80 80),Z1578,Z1578⟩,Z2446,Z3413⟩,⟨⟨(R u7 Z722 7),(R (R Z5663 u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1813 u67 67) u100 100),Z7055,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,(R u116 Z2648 116),Z3710⟩,⟨⟨(R u93 Z1054 93),Z5852,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2115 121),(R Z7525 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2863,Z3880⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4951 u26 26) u90 90),Z35,Z35⟩,⟨Z1106,Z6026,Z1106,Z1106⟩,⟨Z2180,(R Z7591 u28 28),Z2180,Z2180⟩,Z2907⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z5355 u26 26) u36 36) u90 90) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1362 u28 28),Z6402,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2330,Z7822,Z2330,Z2330⟩,Z3231⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5470,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1637,Z6882,Z1637,Z1637⟩,(R (R Z2503 u80 80) u128 128),Z3498⟩,⟨⟨(R u1 Z823 1),(R (R Z5691 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),Z7218,(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,(R (R Z2740 u54 54) u61 61),Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5199 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),Z6114,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2216,Z7667,Z2216,Z2216⟩,(R u121 Z2949 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z5381 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1386,(R Z6558 u28 28),Z1386,Z1386⟩,(R Z2396 u102 102),Z3318⟩,⟨⟨Z652,Z5501,Z652,Z652⟩,⟨(R u65 Z1698 65),Z6900,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2551 121),Z3579⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5755,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),(R Z7404 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z2803 126),Z3806⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z5251 u36 36) u100 100),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1182,Z6198,Z1182,Z1182⟩,⟨Z2237,(R Z7735 u28 28),Z2237,Z2237⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z491 u90 90),(R (R Z5397 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6724,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2431,Z3372⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5597 u36 36) u100 100),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6970,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z2630,Z3671⟩,⟨⟨(R u20 Z971 20),Z5809,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z7469 u80 80),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z2848,Z3840⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5324 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1230 u84 84),(R Z6302 u80 80),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u76 Z2275 76),(R Z7762 u28 28),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u121 Z3059 121)⟩,⟨⟨Z535,(R (R Z5413 u26 26) u90 90),Z535,Z535⟩,⟨(R u93 Z1583 93),(R Z6808 u28 28),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2451,Z3424⟩,⟨⟨(R u71 Z745 71),(R (R Z5668 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1817 u67 67),Z7063,(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2658,Z3719⟩,⟨⟨(R u93 Z1064 93),Z5954,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 Z2123 121),Z7531,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2868,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4939 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u30 Z1078 30),Z5974,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2136,Z7549,Z2136,Z2136⟩,Z2875⟩,⟨⟨(R u7 Z337 7),(R (R Z5343 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R Z6330 u80 80),Z1235,Z1235⟩,⟨(R u76 Z2287 76),Z7778,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u76 Z580 76),Z5441,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u93 Z1591 93),Z6835,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2461,Z3441⟩,⟨⟨(R Z754 u80 80),(R (R Z5673 u36 36) u100 100),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1914,(R Z7077 u80 80),Z1914,Z1914⟩,(R u116 Z2703 116),Z3733⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5019,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1121,Z6046,Z1121,Z1121⟩,⟨Z2188,Z7601,Z2188,Z2188⟩,(R u116 Z2916 116)⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5360 u26 26) u36 36) u90 90) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1370,Z6434,Z1370,Z1370⟩,⟨(R Z2342 u125 125),Z7843,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R Z3237 u61 61)⟩,⟨⟨(R (R Z623 u5 5) u29 29),Z5480,(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6888,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,(R u57 Z2509 57),Z3510⟩,⟨⟨(R u65 Z849 65),(R (R Z5699 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1984 7),(R (R Z7297 u28 28) u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2749,Z3776⟩⟩,⟨⟨⟨Z141,(R (R Z5204 u26 26) u90 90),Z141,Z141⟩,⟨(R u7 Z1149 7),Z6138,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2222,(R Z7693 u28 28),Z2222,Z2222⟩,(R u121 Z2956 121)⟩,⟨⟨Z436,(R (R Z5386 u26 26) u90 90),Z436,Z436⟩,⟨Z1392,Z6614,Z1392,Z1392⟩,Z2408,Z3326⟩,⟨⟨(R u30 Z658 30),Z5507,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1706,Z6927,Z1706,Z1706⟩,(R (R Z2585 u54 54) u58 58),Z3633⟩,⟨⟨(R u20 Z919 20),Z5765,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u71 Z2021 71),(R Z7419 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z2821 u102 102),Z3824⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5276,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1197,Z6230,Z1197,Z1197⟩,⟨Z2242,(R Z7743 u28 28),Z2242,Z2242⟩,(R u57 Z3031 57)⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z5402 u26 26) u90 90),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6763,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2437,Z3382⟩,⟨⟨(R u7 Z707 7),Z5616,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z6995 u28 28),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,(R u116 Z2640 116),Z3689⟩,⟨⟨Z1023,Z5825,Z1023,Z1023⟩,⟨Z2083,(R Z7491 u28 28),Z2083,Z2083⟩,Z2853,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4944 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u30 Z1084 30),Z5994,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2160 u58 58),(R Z7568 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z2888⟩,⟨⟨(R u7 Z341 7),(R (R Z5347 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6358,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7797,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u76 Z587 76),(R (R Z5450 u36 36) u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1597,Z6853,Z1597,Z1597⟩,(R (R Z2477 u46 46) u64 64),Z3447⟩,⟨⟨(R Z780 u12 12),(R (R Z5679 u36 36) u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1922 u69 69) u102 102),Z7106,(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),Z3739⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5045,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1127 u94 94),Z6078,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2198,Z7612,Z2198,Z2198⟩,(R Z2928 u128 128)⟩,⟨⟨(R u1 Z398 1),(R (R Z5374 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,Z6478,Z1375,Z1375⟩,(R Z2347 u125 125),Z3257⟩,⟨⟨(R u93 Z631 93),Z5484,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u1 Z1672 1),Z6892,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2538 121),Z3524⟩,⟨⟨(R u65 Z856 65),(R (R Z5703 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),Z7331,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2761,Z3784⟩⟩,⟨⟨⟨Z247,Z5212,Z247,Z247⟩,⟨(R u71 Z1165 71),Z6166,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2226,Z7712,Z2226,Z2226⟩,(R u121 Z2963 121)⟩,⟨⟨(R u76 Z467 76),(R (R Z5390 u26 26) u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u76 Z1430 76),Z6654,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2422,Z3339⟩,⟨⟨(R u30 Z666 30),(R (R Z5590 u36 36) u100 100),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u38 Z1729 38),(R Z6939 u80 80),(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u116 Z2598 116),Z3647⟩,⟨⟨Z956,Z5776,Z956,Z956⟩,⟨Z2030,(R Z7437 u80 80),Z2030,Z2030⟩,Z2829,Z3828⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R (R (R Z5315 u26 26) u36 36) u90 90) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1212,Z6246,Z1212,Z1212⟩,⟨Z2254,(R Z7750 u28 28),Z2254,Z2254⟩,(R u121 Z3045 121)⟩,⟨⟨(R u76 Z520 76),(R (R Z5406 u26 26) u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1560,(R Z6782 u80 80),Z1560,Z1560⟩,Z2441,Z3388⟩,⟨⟨(R u7 Z716 7),Z5629,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1791 u3 3),Z7017,(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R u116 Z2645 116),Z3696⟩,⟨⟨(R (R Z1049 u5 5) u29 29),Z5845,(R (R Z1049 u5 5) u29 29),(R (R Z1049 u5 5) u29 29)⟩,⟨(R u57 Z2099 57),Z7518,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z2859,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4948 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1093 30),Z6010,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2171,(R Z7588 u28 28),Z2171,Z2171⟩,(R (R Z2903 u52 52) u64 64)⟩,⟨⟨(R u71 Z361 71),(R (R Z5351 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6382,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2323,Z7812,Z2323,Z2323⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5466,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u30 Z1608 30),Z6877,(R u30 Z1608 30),(R u30 Z1608 30)⟩,Z2485,Z3471⟩,⟨⟨(R u1 Z814 1),(R (R Z5686 u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z1931 38),Z7206,(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z2731,Z3754⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5195 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),Z6102,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2210,Z7627,Z2210,Z2210⟩,(R u57 Z2945 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z5378 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1379,(R Z6546 u28 28),Z1379,Z1379⟩,(R u126 Z2386 126),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u93 Z641 93),Z5491,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1692 65),Z6896,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2547 121),Z3572⟩,⟨⟨Z897,(R (R Z5707 u36 36) u100 100),Z897,Z897⟩,⟨(R u7 Z1997 7),Z7378,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2770 u125 125),Z3801⟩⟩,⟨⟨⟨Z287,Z5245,Z287,Z287⟩,⟨(R u71 Z1172 71),Z6186,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2233,Z7719,Z2233,Z2233⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u76 Z479 76),(R (R Z5394 u26 26) u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u93 Z1485 93),Z6713,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2428,Z3353⟩,⟨⟨Z687,(R (R Z5594 u36 36) u100 100),Z687,Z687⟩,⟨Z1758,Z6956,Z1758,Z1758⟩,Z2611,Z3663⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5796,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2064,(R Z7454 u80 80),Z2064,Z2064⟩,Z2836,Z3833⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5320 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1224,Z6278,Z1224,Z1224⟩,⟨Z2271,(R Z7755 u28 28),Z2271,Z2271⟩,(R u121 Z3056 121)⟩,⟨⟨(R u76 Z526 76),(R (R Z5410 u26 26) u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u93 Z1580 93),(R Z6792 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2448,Z3415⟩,⟨⟨(R u7 Z723 7),(R (R Z5665 u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1814 u67 67) u100 100),Z7057,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R u116 Z2649 116),Z3712⟩,⟨⟨Z1056,Z5857,Z1056,Z1056⟩,⟨(R u121 Z2117 121),(R Z7526 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2864,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4964,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,Z6030,Z1108,Z1108⟩,⟨Z2183,(R Z7592 u28 28),Z2183,Z2183⟩,Z2908⟩,⟨⟨(R u71 Z367 71),(R (R (R (R Z5356 u26 26) u36 36) u90 90) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1363 u28 28),(R Z6410 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2332,Z7824,Z2332,Z2332⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5472,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1653 u80 80) u94 94),Z6884,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R (R Z2504 u80 80) u128 128),Z3500⟩,⟨⟨(R u65 Z840 65),(R (R Z5692 u36 36) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),Z7226,(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,(R (R Z2741 u54 54) u61 61),Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5200 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),Z6118,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2217,Z7672,Z2217,Z2217⟩,(R u121 Z2951 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z5382 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,(R Z6566 u28 28),Z1388,Z1388⟩,Z2401,Z3319⟩,⟨⟨Z653,Z5502,Z653,Z653⟩,⟨(R u65 Z1700 65),Z6918,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2556,Z3606⟩,⟨⟨(R Z913 u84 84),Z5757,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2013 71),(R Z7412 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z2807 126),Z3808⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z5256 u36 36) u100 100),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u20 Z1187 20),Z6202,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2238,(R Z7736 u28 28),Z2238,Z2238⟩,(R u57 Z3021 57)⟩,⟨⟨Z493,(R (R Z5398 u26 26) u90 90),Z493,Z493⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6732,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2432,Z3373⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5608,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1762 u100 100),Z6988,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2632,Z3672⟩,⟨⟨(R u20 Z973 20),Z5810,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z7471 u80 80),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,Z2849,Z3854⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5325 u26 26) u90 90),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1231 u84 84),(R (R Z6310 u28 28) u80 80),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u76 Z2278 76),(R Z7763 u28 28),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z545 u67 67),(R (R Z5414 u26 26) u90 90),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1586,Z6814,Z1586,Z1586⟩,Z2452,Z3425⟩,⟨⟨(R u71 Z746 71),(R (R Z5669 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,(R Z7068 u80 80),Z1871,Z1871⟩,Z2665,Z3722⟩,⟨⟨(R u93 Z1067 93),Z5958,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2125 121),Z7535,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2869,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35399 ok35399)
