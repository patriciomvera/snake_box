import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s28790 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1035933474257109003) (lf 548869) (lf 548869)) (node (lf 7084274890716363292816) (lf 8855301941074556616748) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 117111747289221) (lf 1080992567120494668) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407411962059) (lf 936849888569327652) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 918828891648401540) (lf 837755302798655512) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101166882259080) (lf 8855337974269622157364) (lf 101166882259080) (lf 101166882259080)) (node (lf 1679437) (lf 93467883945996) (lf 1679437) (lf 1679437)) (lf 3293443)) (node (node (lf 99516071190661) (lf 981901277200547864) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460881) (lf 1035933479894564928) (lf 12953460881) (lf 12953460881)) (node (lf 1745107) (lf 909828288926007304) (lf 1745107) (lf 1745107)) (lf 3162439)) (node (node (lf 981886983952629915) (lf 7527172387765978988572) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1432179319744348190) (lf 119859653312576) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 53332287299617) (lf 7674728321559367811092) (lf 53332287299617) (lf 53332287299617)) (lf 83571944390680))) (node (node (node (lf 2483200005) (lf 128656551280651) (lf 2483200005) (lf 2483200005)) (node (lf 12013887651) (lf 1053958872580653100) (lf 12013887651) (lf 12013887651)) (node (lf 127007486189767) (lf 1053968770869805140) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 936857586492899398) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 8264916047727113371672) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 1026940573888315444) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 107762877497376) (lf 936861435992506508) (lf 936861435992506508)) (lf 3293455)) (node (node (lf 10256524826167014998022) (lf 1008889887468552216) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 20669964324) (lf 1080976073238118476) (lf 20669964324) (lf 20669964324)) (node (lf 14295908548) (lf 74773770731528) (lf 14295908548) (lf 14295908548)) (lf 3342681)) (node (node (lf 88521223348365) (lf 954848890963263516) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356162593) (lf 8412634141893413404744) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 936849887629803542) (lf 15504007363) (lf 15504007363)) (lf 954857684640038919))) (node (node (node (lf 1122439) (lf 126458467762187) (lf 1122439) (lf 1122439)) (node (lf 15369347237) (lf 8855464070661142249516) (lf 15369347237) (lf 15369347237)) (node (lf 57729259986953) (lf 126458467909734) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911023) (lf 936857581124190278) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 8855247886883911794712) (lf 14027202705) (lf 14027202705)) (node (lf 4228259887) (lf 1035926878395613236) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 1507416) (lf 16040714439) (lf 16040714439)) (lf 3244321)) (node (node (lf 18143619751945) (lf 8264916049926136627228) (lf 18143619751945) (lf 18143619751945)) (node (lf 170427993604118) (lf 1080987068354396256) (lf 170427993604118) (lf 170427993604118)) (node (lf 66526426865737) (lf 7453178237092054122508) (lf 66526426865737) (lf 66526426865737)) (lf 3408241)) (node (node (lf 12819095707) (lf 8855473069064303984668) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 8855446071655795523656) (lf 13356277955) (lf 13356277955)) (node (lf 125909249589412) (lf 747685504979615776) (lf 125909249589412) (lf 125909249589412)) (lf 954862086109429812))) (node (node (node (lf 106507) (lf 128658162089995) (lf 106507) (lf 106507)) (node (lf 127005875298467) (lf 1026922981702271028) (lf 127005875298467) (lf 127005875298467)) (node (lf 936859236700815496) (lf 1035953266674679908) (lf 936859236700815496) (lf 936859236700815496)) (lf 1728691)) (node (node (lf 29139004465171) (lf 8412580072309605793816) (lf 29139004465171) (lf 29139004465171)) (node (lf 62125695688749) (lf 128657491673142) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178595529) (lf 5903633718300100444168) (lf 132505178595529) (lf 132505178595529)) (lf 3391797)) (node (node (lf 828746454143238280) (lf 981884784794320924) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 8265060184905422045248) (lf 12416639129) (lf 12416639129)) (node (lf 123710025195727) (lf 792710507210866700) (lf 123710025195727) (lf 123710025195727)) (lf 3416479)) (node (node (lf 87046201075363972785569808) (lf 8412535047308448284716) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 55531042054213) (lf 1008926176989413452) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857387475110) (lf 891800694129475616) (lf 130857387475110) (lf 130857387475110)) (lf 900819990092513334)))) (node (node (node (node (lf 1335429) (lf 954873081225707592) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624741008) (lf 8265042159511796252716) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7822338331541218279556) (lf 128657491918932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1071985919098699946) (lf 101166210678822) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 81605370723245044590002182) (lf 8264843990133075312664) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1342097980609806346) (lf 8412634130898297126964) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 44535388872717) (lf 114358605185036) (lf 44535388872717) (lf 44535388872717)) (lf 3482023)) (node (node (lf 117108525670533) (lf 1053958871238475800) (lf 117108525670533) (lf 117108525670533)) (node (lf 8855301943827497320592) (lf 954873084648259656) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1794259) (lf 1071957875511640072) (lf 1794259) (lf 1794259)) (lf 3293511)) (node (node (lf 18143888236565) (lf 7822338307344378200092) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575611) (lf 1008911877701107776) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401054597152) (lf 828747003898052630) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 954848891969896476))) (node (node (node (lf 13221568645) (lf 1026937272333533268) (lf 13221568645) (lf 13221568645)) (node (lf 29140078338083) (lf 1026940573351444524) (lf 29140078338083) (lf 29140078338083)) (node (lf 15503843527) (lf 128657088512084) (lf 15503843527) (lf 15503843527)) (node (lf 132507192090855) (lf 111063023157322) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3288604689) (lf 8855211858086892765208) (lf 3288604689) (lf 3288604689)) (node (lf 26941055082509) (lf 119858848006196) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 10738270240) (lf 5302214727) (lf 5302214727)) (lf 3408153)) (node (node (lf 12282175639) (lf 1026904285978066968) (lf 12282175639) (lf 12282175639)) (node (lf 101716973740181) (lf 1026937275756085332) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295793812) (lf 7453151215494289850380) (lf 14295793812) (lf 14295793812)) (lf 3473761)) (node (node (lf 87971467526284) (lf 1080983767806246940) (lf 87971467526284) (lf 87971467526284)) (node (lf 1441187619047604256) (lf 8412670170690432434248) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8634112179769926238370) (lf 7674728322658879438870) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 119858311258156))) (node (node (node (lf 1122313) (lf 131956026171504) (lf 1122313) (lf 1122313)) (node (lf 99517413499013) (lf 128654404157484) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745221) (lf 8486529217773582450784) (lf 57730333745221) (lf 57730333745221)) (lf 62129856913457)) (node (node (lf 1812127763) (lf 918836588766134296) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 1026922981836488758) (lf 7449600047) (lf 7449600047)) (node (lf 62127843434573) (lf 13959364688) (lf 62127843434573) (lf 62127843434573)) (lf 3162411)) (node (node (lf 10330573015638421454856) (lf 774704905868115996) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 105015642841255) (lf 1080989267377651812) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287234073) (lf 720652913172807692) (lf 53332287234073) (lf 53332287234073)) (lf 3506545)) (node (node (lf 14966841503) (lf 1080949680529866780) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 8855464086054305038408) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 8781442900588476366880) (lf 57731273252903) (lf 57731273252903)) (lf 1008905279020367879))) (node (node (node (lf 1155085) (lf 125353386246244) (lf 1155085) (lf 1155085)) (node (lf 12416589991) (lf 7527136372163099492404) (lf 12416589991) (lf 12416589991)) (node (lf 114362699776136) (lf 1080992568865325158) (lf 114362699776136) (lf 114362699776136)) (lf 25233924184)) (node (node (lf 46732801155093) (lf 7822320290746845429784) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446929) (lf 1053965470321606710) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353741) (lf 675614717875765256) (lf 132506252353741) (lf 132506252353741)) (lf 3522869)) (node (node (lf 10404098780955983101962) (lf 954865386053599260) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953526425) (lf 918839885153534016) (lf 12953526425) (lf 12953526425)) (node (lf 15101321375) (lf 891789697939456012) (lf 15101321375) (lf 15101321375)) (lf 702645106632753163)) (node (node (lf 106113677910169) (lf 954865387127341100) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111478853827) (lf 119860458618956) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273498697) (lf 8781587015776552484896) (lf 57731273498697) (lf 57731273498697)) (lf 116560715898964)))) (node (node (node (node (lf 1597575) (lf 128656283328584) (lf 1597575) (lf 1597575)) (node (lf 2885984291) (lf 981896880496148524) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 8486511196778003169364) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1925293) (lf 792726998811541546) (lf 1925293) (lf 1925293))) (node (node (lf 1695889) (lf 8855139800492854706200) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 981901279079596084) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724082885) (lf 9932832788) (lf 114912724082885) (lf 114912724082885)) (lf 3211529)) (node (node (lf 7822122132367603810436) (lf 1026940572009267224) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170899) (lf 128656283746376) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 882780299661443080) (lf 14698569875) (lf 14698569875)) (lf 3440973)) (node (node (lf 10477894764999764770828) (lf 8855355975473992138780) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015911309471) (lf 1026926276210622528) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709957996704) (lf 7674566193072293806102) (lf 123709957996704) (lf 123709957996704)) (lf 128653329661963))) (node (node (node (lf 11074183301) (lf 128657088217099) (lf 11074183301) (lf 11074183301)) (node (lf 55528357404677) (lf 119858311135276) (lf 55528357404677) (lf 55528357404677)) (node (lf 48933166964805) (lf 1080987070501879904) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192058031) (lf 130854232637544) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10805715085) (lf 7379508360984463310872) (lf 10805715085) (lf 10805715085)) (node (lf 1351106279510409228) (lf 8855446060660679245876) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027448523) (lf 111061680865316) (lf 14027448523) (lf 14027448523)) (lf 3195163)) (node (node (lf 6715326495144419672198) (lf 1080992563630833688) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101167217918100) (lf 123159933567072) (lf 101167217918100) (lf 101167217918100)) (node (lf 14899888326) (lf 7305586270103599759372) (lf 14899888326) (lf 14899888326)) (lf 3424613)) (node (node (lf 6375612447) (lf 1053965468576776220) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 1008926176720977992) (lf 106115691323553) (lf 106115691323553)) (node (lf 195720049893412) (lf 7453205266386399789082) (lf 195720049893412) (lf 195720049893412)) (lf 128654403534855))) (node (node (node (lf 9740205143286557491204) (lf 1026943867054456839) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1368103) (lf 981884786404933684) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 1053968771675111520) (lf 48933703852041) (lf 48933703852041)) (lf 1657386792662138928)) (node (node (lf 14161191059) (lf 1026922979823222808) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 8412580088802280210486) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192781) (lf 7453115184498247565320) (lf 62128917192781) (lf 62128917192781)) (lf 3440941)) (node (node (lf 101715094462613) (lf 981883685282676764) (lf 101715094462613) (lf 101715094462613)) (node (lf 855785096552530070) (lf 126456320426086) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 122610245066907) (lf 738667310608580620) (lf 122610245066907) (lf 122610245066907)) (lf 3408249)) (node (node (lf 35736342732825) (lf 981883686356418604) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235375299) (lf 1035937873511891016) (lf 15235375299) (lf 15235375299)) (node (lf 1612345848116068390) (lf 936849888300892192) (lf 1612345848116068390) (lf 1612345848116068390)) (lf 1035926877187244039))) (node (node (node (lf 81000834017446539126980612) (lf 1080990361923141643) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879620745) (lf 8412580087702768582708) (lf 11879620745) (lf 11879620745)) (node (lf 120410282221763) (lf 93467615510536) (lf 120410282221763) (lf 120410282221763)) (lf 1949886)) (node (node (lf 99516071190675) (lf 1053952274168610840) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783085) (lf 1080992565644099638) (lf 106114751783085) (lf 106114751783085)) (node (lf 132505178546321) (lf 720650713075810312) (lf 132505178546321) (lf 132505178546321)) (lf 3309887)) (node (node (lf 102814874558611) (lf 102265051349020) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816351084699) (lf 8486457142587358347328) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 675621313871790100) (lf 1827035) (lf 1827035)) (lf 900803497418096664)) (node (node (lf 123705863938201) (lf 128655344107564) (lf 123705863938201) (lf 123705863938201)) (node (lf 125908377182403) (lf 1008918474770874444) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642341) (lf 828755800930730020) (lf 66528037642341) (lf 66528037642341)) (lf 15704998023)))) (node (node (node (node (lf 873787397950718084) (lf 1026932874287022156) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235063971) (lf 8855355984270085161004) (lf 15235063971) (lf 15235063971)) (node (lf 113812943986883) (lf 8486529211176512684116) (lf 113812943986883) (lf 113812943986883)) (node (lf 1876173) (lf 101166881767472) (lf 1876173) (lf 1876173))) (node (node (lf 1433759) (lf 7084324427007554584600) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 1053958873117524020) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14027432133) (lf 114359544709146) (lf 14027432133) (lf 14027432133)) (lf 3162383)) (node (node (lf 7822230220957885309060) (lf 8412724187497681911832) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550824099) (lf 119860459159628) (lf 12550824099) (lf 12550824099)) (node (lf 186922882998292) (lf 891787499989942280) (lf 186922882998292) (lf 186922882998292)) (lf 3178833)) (node (node (lf 1279039888305586188) (lf 8412670146501176623132) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819292335) (lf 1080992566315188288) (lf 12819292335) (lf 12819292335)) (node (lf 15772459235) (lf 747680007421476886) (lf 15772459235) (lf 15772459235)) (lf 810742494416699403))) (node (node (node (lf 73735) (lf 123159933149280) (lf 73735) (lf 73735)) (node (lf 15369281699) (lf 8855446056262632734764) (lf 15369281699) (lf 15369281699)) (node (lf 57729796874311) (lf 1080989269525135460) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407411994799) (lf 936856480538820676) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879456905) (lf 8264952076524132401176) (lf 11879456905) (lf 11879456905)) (node (lf 11879686285) (lf 8855464075059188760628) (lf 11879686285) (lf 11879686285)) (node (lf 13893198023) (lf 111062083518506) (lf 13893198023) (lf 13893198023)) (lf 3473693)) (node (node (lf 48929945346069) (lf 7084324429206577840156) (lf 48929945346069) (lf 48929945346069)) (node (lf 1499191) (lf 131956026589296) (lf 1499191) (lf 1499191)) (node (lf 122059885166742) (lf 8781325796003048243212) (lf 122059885166742) (lf 122059885166742)) (lf 3359079)) (node (node (lf 10805829783) (lf 1053967667600064540) (lf 10805829783) (lf 10805829783)) (node (lf 106115624206496) (lf 1080983770759037000) (lf 106115624206496) (lf 106115624206496)) (node (lf 15369789637) (lf 882790196339834906) (lf 15369789637) (lf 15369789637)) (lf 864790088797028363))) (node (node (node (lf 10268844169) (lf 128657893621771) (lf 10268844169) (lf 10268844169)) (node (lf 15503515811) (lf 918836590645182516) (lf 15503515811) (lf 15503515811)) (node (lf 110514274869385) (lf 128657893818464) (lf 110514274869385) (lf 110514274869385)) (lf 16174948529)) (node (node (lf 12013756563) (lf 102264782913560) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 8486457137089800208438) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192721) (lf 5903624711100845686792) (lf 62128917192721) (lf 62128917192721)) (lf 3178801)) (node (node (lf 101715631349909) (lf 1053941279320604700) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288719541) (lf 981894682815037504) (lf 106115288719541) (lf 106115288719541)) (node (lf 122060489179290) (lf 765688908372852748) (lf 122060489179290) (lf 122060489179290)) (lf 3506553)) (node (node (lf 53330676293657) (lf 8855247897879028072492) (lf 53330676293657) (lf 53330676293657)) (node (lf 55530505150531) (lf 8265096220299510841420) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143297191) (lf 855771897110446112) (lf 131407143297191) (lf 131407143297191)) (lf 128654940471307))) (node (node (node (lf 112710479093893) (lf 15704580216) (lf 112710479093893) (lf 112710479093893)) (node (lf 101166882275492) (lf 864790092555223092) (lf 101166882275492) (lf 101166882275492)) (node (lf 981897982156300482) (lf 81373255860236) (lf 981897982156300482) (lf 981897982156300482)) (lf 3162371)) (node (node (lf 117110136283283) (lf 8412634115505134338072) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460909) (lf 954868686601748544) (lf 12953460909) (lf 12953460909)) (node (lf 8855378520966094717072) (lf 792708307113869320) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3473729)) (node (node (lf 120409073901723) (lf 8486367050803601473564) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816283967642) (lf 1008926176184107072) (lf 102816283967642) (lf 102816283967642)) (node (lf 1827023) (lf 720657310145576980) (lf 1827023) (lf 1827023)) (lf 1026904286984699928)) (node (node (lf 106113677861009) (lf 981890283426283564) (lf 106113677861009) (lf 106113677861009)) (node (lf 125908377215173) (lf 1026932873280389196) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040943819) (lf 765702103586127908) (lf 16040943819) (lf 16040943819)) (lf 954868683179196480))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 128655745875979) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8264866511433774596240) (lf 864785694508711980) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125907840311429) (lf 1080976068808933452) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407411962027) (lf 101166076461092) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 918828892453732493) (lf 7084252369413516525592) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1400875) (lf 7822338320538517733428) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 96766418878476) (lf 44535388921925) (lf 44535388921925)) (lf 3318163)) (node (node (lf 117108257235077) (lf 8265096191712208519192) (lf 117108257235077) (lf 117108257235077)) (node (lf 16174817457) (lf 128655746875456) (lf 16174817457) (lf 16174817457)) (node (lf 14698586323) (lf 936849886690279432) (lf 14698586323) (lf 14698586323)) (lf 3211591)) (node (node (lf 981886983818403986) (lf 7822320292945868685340) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115691405495) (lf 8412724209487914467392) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457315920) (lf 882786896731209748) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 774704900767711243))) (node (node (node (lf 9463472261) (lf 112159246712908) (lf 9463472261) (lf 9463472261)) (node (lf 15235113123) (lf 8855392013067104190508) (lf 15235113123) (lf 15235113123)) (node (lf 15503794375) (lf 8855473099850629562452) (lf 15503794375) (lf 15503794375)) (node (lf 62129856897103) (lf 108864000032838) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3288473613) (lf 8412490000317058220056) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131685) (lf 1035947773143072820) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 108862389141536) (lf 1695823) (lf 1695823)) (lf 3326223)) (node (node (lf 100615582834835) (lf 8486529178191163850776) (lf 100615582834835) (lf 100615582834835)) (node (lf 20669964308) (lf 112162669264972) (lf 20669964308) (lf 20669964308)) (node (lf 14295908500) (lf 6272559594774731063308) (lf 14295908500) (lf 14295908500)) (lf 3318163)) (node (node (lf 87971467575444) (lf 1008926173768187932) (lf 87971467575444) (lf 87971467575444)) (node (lf 175926223028272) (lf 1053954476413124680) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 101165136805910) (lf 15504007331) (lf 15504007331)) (lf 954857688062918700))) (node (node (node (lf 1237127) (lf 15705260039) (lf 1237127) (lf 1237127)) (node (lf 12148056197) (lf 1026915281094344748) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852101) (lf 131957100593264) (lf 48933703852101) (lf 48933703852101)) (node (lf 8855513644349823500462) (lf 108858631192646) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7674638256168252833928) (lf 810731503863889944) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449485359) (lf 1080992565509881908) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 1507432) (lf 16040845519) (lf 16040845519)) (lf 3277089)) (node (node (lf 48929945329673) (lf 8412490002516081475612) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107957911) (lf 123157785542752) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972287513) (lf 828750301761896460) (lf 48933972287513) (lf 48933972287513)) (lf 3441009)) (node (node (lf 14966579355) (lf 1035913684256079900) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 1008916275747618888) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 747685506053357600) (lf 1892455) (lf 1892455)) (lf 954862082686615563))) (node (node (node (lf 221195) (lf 1080989262411497479) (lf 221195) (lf 221195)) (node (lf 8486322024707295297670) (lf 128655344173108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 936859236700815496) (lf 1080992568731107428) (lf 936859236700815496) (lf 936859236700815496)) (lf 15168323762)) (node (node (lf 46732801122323) (lf 1053947876122034200) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446959) (lf 1080983769551077430) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353743) (lf 6493929528659879837704) (lf 132506252353743) (lf 132506252353743)) (lf 3424565)) (node (node (lf 828750302635278472) (lf 1053942378832248860) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526453) (lf 8412634137495366893632) (lf 12953526453) (lf 12953526453)) (node (lf 15101321435) (lf 936849886958714892) (lf 15101321435) (lf 15101321435)) (lf 3383707)) (node (node (lf 88521357631641) (lf 1053942379905990700) (lf 88521357631641) (lf 88521357631641)) (node (lf 55531042086981) (lf 1026940575498928204) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071983720075411622) (lf 7674755349754201849888) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 128655074705415)))) (node (node (node (node (lf 1597573) (lf 119860190306376) (lf 1597573) (lf 1597573)) (node (lf 8265006124671490523280) (lf 1053952275510788140) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8412634141899923931268) (lf 1080983771564343380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1974507) (lf 1071957877524906022) (lf 1974507) (lf 1974507))) (node (node (lf 1187975) (lf 8412417942723020161048) (lf 1187975) (lf 1187975)) (node (lf 102816082665643) (lf 1053954475070947380) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920104460) (lf 9396092940) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3514795)) (node (node (lf 117110136348821) (lf 8855392002071987912728) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 119860190724168) (lf 12282405043) (lf 12282405043)) (node (lf 1728707) (lf 7305793433487435923464) (lf 1728707) (lf 1728707)) (lf 3342663)) (node (node (lf 18143888236557) (lf 8265060165114212745244) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575607) (lf 8486529200181396406336) (lf 12953575607) (lf 12953575607)) (node (lf 123710025113761) (lf 6125039690877872898070) (lf 123710025113761) (lf 123710025113761)) (lf 954848888546885643))) (node (node (node (lf 10000375941) (lf 1026937269984591883) (lf 10000375941) (lf 10000375941)) (node (lf 55528357404707) (lf 1035947772606201900) (lf 55528357404707) (lf 55528357404707)) (node (lf 8486430125394151096454) (lf 1080980466855444564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194347) (lf 114361558171728) (lf 16175194347) (lf 16175194347))) (node (node (lf 5436088337) (lf 774702706844860440) (lf 5436088337) (lf 5436088337)) (node (lf 1351106279510458404) (lf 8412724202890844700724) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 130852622024736) (lf 7449731147) (lf 7449731147)) (lf 3490073)) (node (node (lf 10671546515) (lf 1053968766843273240) (lf 10671546515) (lf 10671546515)) (node (lf 99517816152213) (lf 128657089052756) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967005383) (lf 7674512144379207122956) (lf 14967005383) (lf 14967005383)) (lf 3490145)) (node (node (lf 2214846491) (lf 119857237393436) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 1053958874459701320) (lf 175926222913568) (lf 175926222913568)) (node (lf 1876069) (lf 7674755344256643710998) (lf 1876069) (lf 1876069)) (lf 119858310512651))) (node (node (node (lf 9739988966106397196292) (lf 131956025982987) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229502117) (lf 1080958476622889004) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 1053967672163467360) (lf 48933166948361) (lf 48933166948361)) (lf 62129856716849)) (node (node (lf 10134659219) (lf 954865385785163800) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 128655344189494) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192783) (lf 13959495760) (lf 62128917192783) (lf 62128917192783)) (lf 3195179)) (node (node (lf 10330573015638421438472) (lf 837768497206820892) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105015642841239) (lf 125356808798308) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769369) (lf 8781370831999322030092) (lf 66526963769369) (lf 66526963769369)) (lf 3539313)) (node (node (lf 1318945) (lf 837768498280562732) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 1026930674257133640) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 882806692772347936) (lf 61029808136231) (lf 61029808136231)) (lf 1008905279020367883))) (node (node (node (lf 42333143965709) (lf 128658296324107) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879637129) (lf 7822284277342989189172) (lf 11879637129) (lf 11879637129)) (node (lf 12175202411205714526218) (lf 128658296471654) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 206716307046488)) (node (node (lf 46732801187861) (lf 981894680130682904) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215908654132681342992) (lf 1053967669344895030) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085556881) (lf 693629116385280008) (lf 123709085556881) (lf 123709085556881)) (lf 3359031)) (node (node (lf 1270031589404983306) (lf 119859250954268) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 864792845495992472) (lf 981901279884902464) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101321423) (lf 891789699013197836) (lf 15101321423) (lf 15101321423)) (lf 774702707851493400)) (node (node (lf 123708011454623) (lf 119859251085356) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571876035) (lf 8412724216084984234060) (lf 125907571876035) (lf 125907571876035)) (node (lf 66528037642343) (lf 87967910264864) (lf 66528037642343) (lf 66528037642343)) (lf 125356808921188)))) (node (node (node (node (lf 1335443) (lf 1080973870792310856) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 8265060173910305767468) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1053965472334872660) (lf 1630279) (lf 1630279)) (node (lf 1974501) (lf 792726999885283370) (lf 1974501) (lf 1974501))) (node (node (lf 1302663) (lf 702645112806801432) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 8265096207105371308084) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027432139) (lf 12349259798) (lf 14027432139) (lf 14027432139)) (lf 3227913)) (node (node (lf 7822230220957885309074) (lf 128657491427352) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12550856883) (lf 1080973874214862920) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 882780300735184904) (lf 1744981) (lf 1744981)) (lf 3457357)) (node (node (lf 1279039888305635348) (lf 918820093944234012) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819325111) (lf 1053968769527627840) (lf 12819325111) (lf 12819325111)) (node (lf 123709957996704) (lf 720658409657204758) (lf 123709957996704) (lf 123709957996704)) (lf 1080949679992307723))) (node (node (node (lf 13221666949) (lf 1080980467862077524) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275589) (lf 8412724198492798189612) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729259987013) (lf 123159933026400) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194319) (lf 7674737355146901635140) (lf 16175194319) (lf 16175194319))) (node (node (lf 11879456909) (lf 7527082313574408159256) (lf 11879456909) (lf 11879456909)) (node (lf 11611234445) (lf 1008905280631341108) (lf 11611234445) (lf 11611234445)) (node (lf 14027448519) (lf 114360215797796) (lf 14027448519) (lf 14027448519)) (lf 3277083)) (node (node (lf 1253401) (lf 128653061980184) (lf 1253401) (lf 1253401)) (node (lf 828761849185206420) (lf 125358956822628) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14899888278) (lf 7453160222693544607756) (lf 14899888278) (lf 14899888278)) (lf 3457381)) (node (node (lf 2080595991) (lf 8855446047466539712540) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 1026940575230492744) (lf 106115288670369) (lf 106115288670369)) (node (lf 1603338648727093284) (lf 7674566195271317061658) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 128654403534859))) (node (node (node (lf 9740205143287027277830) (lf 1026943867054456843) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10846928735012479320070) (lf 8264961099116549947444) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874249) (lf 8855473106447699329120) (lf 57729796874249) (lf 57729796874249)) (lf 1657386792661942320)) (node (node (lf 10403111059) (lf 1035930179077980184) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 1053947878135300150) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418129) (lf 7674476113383164837896) (lf 62127843418129) (lf 62127843418129)) (lf 3457325)) (node (node (lf 88520954929289) (lf 8264952078723155656732) (lf 88520954929289) (lf 88520954929289)) (node (lf 828762948696850582) (lf 131957100331120) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610245001371) (lf 738667311682322444) (lf 122610245001371) (lf 122610245001371)) (lf 3424633)) (node (node (lf 53328528777241) (lf 8264952087519248678956) (lf 53328528777241) (lf 53328528777241)) (node (lf 8338874188302428700867) (lf 1080992566852059208) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526599) (lf 101165807894560) (lf 131407143526599) (lf 131407143526599)) (lf 1035926877187244043))) (node (node (node (lf 95118293082253) (lf 126452897874022) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416491657) (lf 8486367063997741006900) (lf 12416491657) (lf 12416491657)) (node (lf 129207314784459) (lf 12349145096) (lf 129207314784459) (lf 129207314784459)) (lf 1818814)) (node (node (lf 117108257235091) (lf 900803496411463704) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460911) (lf 128655075246134) (lf 12953460911) (lf 12953460911)) (node (lf 132506252353681) (lf 720650714149552136) (lf 132506252353681) (lf 132506252353681)) (lf 3350935)) (node (node (lf 120407060603027) (lf 7822284264148849655836) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466155454634) (lf 1053958873922830400) (lf 104466155454634) (lf 104466155454634)) (node (lf 14967070879) (lf 675621314945531924) (lf 14967070879) (lf 14967070879)) (lf 954846692946640920)) (node (node (lf 106113677893777) (lf 1080966176693944364) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747322053) (lf 8486529206778466173004) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129454227529) (lf 7453250307880231714852) (lf 62129454227529) (lf 62129454227529)) (lf 15704997899)))) (node (node (node (node (lf 872488965) (lf 1026932871938015243) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 981901278542725164) (lf 11476983971) (lf 11476983971)) (node (lf 13490512067) (lf 1053967671358160980) (lf 13490512067) (lf 13490512067)) (node (lf 1876141) (lf 104465953521726) (lf 1876141) (lf 1876141))) (node (node (lf 1695903) (lf 7527046284777389129752) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 8855392017465150701620) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 114912724033677) (lf 91270202834976) (lf 114912724033677) (lf 114912724033677)) (lf 3211535)) (node (node (lf 1237015) (lf 8486511163792654336024) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 1008918479200059468) (lf 12550824083) (lf 12550824083)) (node (lf 186922681532436) (lf 7674755336560062316552) (lf 186922681532436) (lf 186922681532436)) (lf 3391829)) (node (node (lf 88521223397525) (lf 8486457122796149047324) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819292319) (lf 128655746334784) (lf 12819292319) (lf 12819292319)) (node (lf 15369789635) (lf 792716003695263766) (lf 15369789635) (lf 15369789635)) (lf 102266124468235))) (node (node (node (lf 188423) (lf 123159932829707) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 1008900882584829996) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453641) (lf 125358956281956) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943823) (lf 936856481612562500) (lf 16040943823) (lf 16040943823))) (node (node (lf 14026940553) (lf 8412526029114077249560) (lf 14026940553) (lf 14026940553)) (node (lf 11611185293) (lf 1026919679140855860) (lf 11611185293) (lf 11611185293)) (node (lf 14966972619) (lf 12349472816) (lf 14966972619) (lf 14966972619)) (lf 3490077)) (node (node (lf 18143619768329) (lf 7527046286976412385308) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307581975) (lf 14631256184) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 5903651734897633214476) (lf 53332287332425) (lf 53332287332425)) (lf 3457383)) (node (node (lf 12819112095) (lf 8855464061865049227292) (lf 12819112095) (lf 12819112095)) (node (lf 869299194036617376) (lf 119860190183496) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369789605) (lf 891797394520850458) (lf 15369789605) (lf 15369789605)) (lf 900818886352863243))) (node (node (node (lf 13490069641) (lf 1035953267681312868) (lf 13490069641) (lf 13490069641)) (node (lf 12282355879) (lf 954865387664212020) (lf 12282355879) (lf 12282355879)) (node (lf 114912455614601) (lf 1080987063925211232) (lf 114912455614601) (lf 114912455614601)) (lf 132507124760752)) (node (node (lf 14161240211) (lf 7527136356769936703512) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 1053958873251741750) (lf 16040452263) (lf 16040452263)) (node (lf 101553901283135817486237712) (lf 828743704423596040) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3211569)) (node (node (lf 101715631349897) (lf 8855247889082935050268) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416639157) (lf 1053952276852965440) (lf 12416639157) (lf 12416639157)) (node (lf 120410617757850) (lf 765688909446594572) (lf 120410617757850) (lf 120410617757850)) (lf 3539321)) (node (node (lf 87045020344130017658339344) (lf 810742498980167724) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042021443) (lf 8412670172889455689804) (lf 55531042021443) (lf 55531042021443)) (node (lf 130857387704518) (lf 882793494874718240) (lf 130857387704518) (lf 130857387704518)) (lf 1080962874132037643))) (node (node (node (lf 112711552966797) (lf 131950456012912) (lf 112711552966797) (lf 112711552966797)) (node (lf 96768164659336) (lf 7527172400960118521908) (lf 96768164659336) (lf 96768164659336)) (node (lf 1053955576194228418) (lf 84671790792716) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 3195139)) (node (node (lf 86321931657349) (lf 1053954473191899160) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879686289) (lf 119859653853248) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609906966672) (lf 855785093397463048) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3506497)) (node (node (lf 120409073868947) (lf 1053947876390469660) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 1026940574693621824) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 720657311219318804) (lf 1826975) (lf 1826975)) (lf 1035911486239457304)) (node (node (lf 123705863905425) (lf 8265006130714777223212) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111478853765) (lf 1053968770332934220) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943787) (lf 792723700276658212) (lf 16040943787) (lf 16040943787)) (lf 119859653435456))))) (node (node (node (node (node (lf 1106053) (lf 105562176946240) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624773784) (lf 7527172396562072010796) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 125908377182341) (lf 1008926177526284372) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407411765419) (lf 891813892429758502) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 918828892453707908) (lf 7379400274593406222360) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 10994466657705893576714) (lf 981896881033019444) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921869) (lf 12349177868) (lf 44535388921869) (lf 44535388921869)) (lf 3326211)) (node (node (lf 117110136316053) (lf 8412670144302153367576) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686353) (lf 105565599498304) (lf 16174686353) (lf 16174686353)) (node (lf 14295916739) (lf 101164197281800) (lf 14295916739) (lf 14295916739)) (lf 3227975)) (node (node (lf 981886983952621714) (lf 8412616103305648078876) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115691405487) (lf 1053965470992695360) (lf 106115691405487) (lf 106115691405487)) (node (lf 1585320401457315872) (lf 7674755343157132083220) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 810733703893778460))) (node (node (node (lf 10000343173) (lf 119860995194891) (lf 10000343173) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 954857687056285740) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893165251) (lf 1035944470581657684) (lf 13893165251) (lf 13893165251)) (node (lf 62129856897071) (lf 1071965575314260038) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2214731785) (lf 8486276976612030644248) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131661) (lf 128657491656756) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 114359947362336) (lf 6376005711) (lf 6376005711)) (lf 3162391)) (node (node (lf 10268893331) (lf 1053967667331629080) (lf 10268893331) (lf 10268893331)) (node (lf 169328347742228) (lf 119860996030548) (lf 169328347742228) (lf 169328347742228)) (node (lf 117112082825364) (lf 828743704692031500) (lf 117112082825364) (lf 117112082825364)) (lf 3408225)) (node (node (lf 87971467575436) (lf 1026940572277702684) (lf 87971467575436) (lf 87971467575436)) (node (lf 175926223028256) (lf 918844283200045128) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442819) (lf 101165136936982) (lf 15772442819) (lf 15772442819)) (lf 954857684640038923))) (node (node (node (lf 1368199) (lf 15705260167) (lf 1368199) (lf 1368199)) (node (lf 15369412773) (lf 8855473077860397006892) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874309) (lf 15705260152) (lf 57729796874309) (lf 57729796874309)) (node (lf 1974385) (lf 114356189331536) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 7084369463003828371480) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 128654941028404) (lf 4228243495) (lf 4228243495)) (node (lf 8781650092566125297862) (lf 13154189380) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3227943)) (node (node (lf 48930482233353) (lf 8486276978811053899804) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015777091751) (lf 1035953271103864932) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865689) (lf 7305631306099873546252) (lf 66526426865689) (lf 66526426865689)) (lf 3457393)) (node (node (lf 12819095703) (lf 1080992563899269148) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 8486529204579442917448) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 7674638256163890004000) (lf 61029942616135) (lf 61029942616135)) (lf 119858848129076))) (node (node (node (lf 352267) (lf 1080989263955099748) (lf 352267) (lf 352267)) (node (lf 12416508069) (lf 1080966177230815284) (lf 12416508069) (lf 12416508069)) (node (lf 110514207752328) (lf 128658162253924) (lf 110514207752328) (lf 110514207752328)) (lf 206716307046488)) (node (node (lf 29139004497941) (lf 8855301930079440338968) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446957) (lf 119858982223926) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085556937) (lf 828744803935240200) (lf 123709085556937) (lf 123709085556937)) (lf 3473717)) (node (node (lf 828750302635262088) (lf 8855256896282189807644) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115288703129) (lf 1053954475876253760) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101321423) (lf 101164465848332) (lf 15101321423) (lf 15101321423)) (lf 98965106622475)) (node (node (lf 106113677910173) (lf 900822191598796844) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530505150469) (lf 128657491853388) (lf 55530505150469) (lf 55530505150469)) (node (lf 62129454243941) (lf 8781559994178788212768) (lf 62129454243941) (lf 62129454243941)) (lf 128655075369014)))) (node (node (node (node (lf 1204359) (lf 1026930675263766600) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 900814491527741484) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 119860995489876) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 91266445148198) (lf 1925349) (lf 1925349))) (node (node (lf 1302673) (lf 8486204919017992585240) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 8855355988668131672116) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495237412451287052) (lf 87970862596116) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3547567)) (node (node (lf 117110136283269) (lf 954846691940007960) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550840499) (lf 1008916280176803912) (lf 12550840499) (lf 12550840499)) (node (lf 1728659) (lf 7453367386077380771848) (lf 1728659) (lf 1728659)) (lf 3162443)) (node (node (lf 15944730714125) (lf 8412634117704157593628) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575599) (lf 1053967670015983680) (lf 12953575599) (lf 12953575599)) (node (lf 15101313232) (lf 828750302432985110) (lf 15101313232) (lf 15101313232)) (lf 1026906483658555399))) (node (node (node (lf 11074117765) (lf 1035944471588290644) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275619) (lf 128657491591212) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646665) (lf 1026943874973335648) (lf 1646665) (lf 1646665)) (node (lf 16175194343) (lf 1071971072872398928) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436219409) (lf 837768496938385432) (lf 5436219409) (lf 5436219409)) (node (lf 1351106279510458380) (lf 8486511179185817124916) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731143) (lf 12349374500) (lf 7449731143) (lf 7449731143)) (lf 3522841)) (node (node (lf 12282159251) (lf 8855473066865280729112) (lf 12282159251) (lf 12282159251)) (node (lf 101716973625493) (lf 1080980471284629588) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967005335) (lf 5903633720499123699724) (lf 14967005335) (lf 14967005335)) (lf 3514795)) (node (node (lf 2214846487) (lf 8412724189696705167388) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389105) (lf 8855392028460266979400) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731139018789) (lf 82470352125974) (lf 57731139018789) (lf 57731139018789)) (lf 1008900880973791243))) (node (node (node (lf 79791760533807327459983364) (lf 14630838392) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229436549) (lf 7084369478396991160372) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259970569) (lf 8855464099248444571744) (lf 57729259970569) (lf 57729259970569)) (lf 62129454063665)) (node (node (lf 10403094675) (lf 119859250921496) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 7822284278442500816950) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 852056) (lf 53331750395977) (lf 53331750395977)) (lf 3309867)) (node (node (lf 88520954929301) (lf 7527082315773431414812) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642742935) (lf 128658297012326) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426767385) (lf 7231862344203410636812) (lf 66526426767385) (lf 66526426767385)) (lf 3252619)) (node (node (lf 35736342749213) (lf 7527082324569524437036) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235342531) (lf 1053968770064498760) (lf 15235342531) (lf 15235342531)) (node (lf 1612349146718330950) (lf 891813892027105312) (lf 1612349146718330950) (lf 1612349146718330950)) (lf 1026919680147488820))) (node (node (node (lf 42334217805837) (lf 1080990361923141639) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416508041) (lf 981890283963154484) (lf 12416508041) (lf 12416508041)) (node (lf 113813212455107) (lf 1080990362460094566) (lf 113813212455107) (lf 113813212455107)) (lf 16040845503)) (node (node (lf 46732801122309) (lf 8265042148516679974936) (lf 46732801122309) (lf 46732801122309)) (node (lf 11216124826914795126800) (lf 8855464076158700388406) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353737) (lf 6125039683181291503624) (lf 132506252353737) (lf 132506252353737)) (lf 3424567)) (node (node (lf 102815008792731) (lf 1026922980091658268) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276699) (lf 8265096213702441074752) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321375) (lf 5903633724897170210836) (lf 15101321375) (lf 15101321375)) (lf 810731504870522904)) (node (node (lf 88521223381137) (lf 1008908582655885356) (lf 88521223381137) (lf 88521223381137)) (node (lf 117111747289283) (lf 1053965471798001740) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454243913) (lf 1071944679627096096) (lf 62129454243913) (lf 62129454243913)) (lf 125356808634379)))) (node (node (node (node (lf 1597587) (lf 109960223457352) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 8412634126500250615852) (lf 11476967587) (lf 11476967587)) (node (lf 12027628456416746422278) (lf 8855446078252865290324) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1974477) (lf 101166479114282) (lf 1974477) (lf 1974477))) (node (node (lf 1433735) (lf 6641602569237720039448) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 8412670159695316156468) (lf 129205167022243) (lf 129205167022243)) (node (lf 112713566560397) (lf 93468823470106) (lf 112713566560397) (lf 112713566560397)) (lf 3260681)) (node (node (lf 7822230218758660702340) (lf 1080983767537811480) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388643) (lf 109963646009416) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 7674737322161552801800) (lf 48933972254741) (lf 48933972254741)) (lf 3490125)) (node (node (lf 1279039888305635340) (lf 981901277468983324) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819325103) (lf 8855473088855513284672) (lf 12819325103) (lf 12819325103)) (node (lf 15101198496) (lf 720658410730946582) (lf 15101198496) (lf 15101198496)) (lf 85770967646236))) (node (node (node (lf 13221798021) (lf 116557293224020) (lf 13221798021) (lf 13221798021)) (node (lf 11611185315) (lf 8486511174787770613804) (lf 11611185315) (lf 11611185315)) (node (lf 40136939708425) (lf 1035953273251348580) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194287) (lf 891820484265033796) (lf 16175194287) (lf 16175194287))) (node (node (lf 14026940557) (lf 7822230218754297856024) (lf 14026940557) (lf 14026940557)) (node (lf 97318390243469) (lf 8486529193584326639668) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 12349390886) (lf 14966989007) (lf 14966989007)) (lf 3391773)) (node (node (lf 18143619768341) (lf 1080947481506611224) (lf 18143619768341) (lf 18143619768341)) (node (lf 99517749035156) (lf 126458468450406) (lf 99517749035156) (lf 99517749035156)) (node (lf 14094483606) (lf 7674521151578461880332) (lf 14094483606) (lf 14094483606)) (lf 3506533)) (node (node (lf 6375858207) (lf 1008892086491807772) (lf 6375858207) (lf 6375858207)) (node (lf 106115624272048) (lf 1035947774485250120) (lf 106115624272048) (lf 106115624272048)) (node (lf 195719848296484) (lf 6272631660065350516762) (lf 195719848296484) (lf 195719848296484)) (lf 1080958476085461003))) (node (node (node (lf 10268778629) (lf 1035951066443415563) (lf 10268778629) (lf 10268778629)) (node (lf 10847144907794593103878) (lf 864793395116638260) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745161) (lf 1035951067651424352) (lf 57730333745161) (lf 57730333745161)) (lf 1657386792259289136)) (node (node (lf 12013723795) (lf 128655343943704) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 1053952276181876790) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192777) (lf 630578721601978376) (lf 62128917192777) (lf 62128917192777)) (lf 3506477)) (node (node (lf 101715631349911) (lf 8412526031313100505116) (lf 101715631349911) (lf 101715631349911)) (node (lf 855785096552431766) (lf 15704998008) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122060489244874) (lf 828755799320117260) (lf 122060489244874) (lf 122060489244874)) (lf 3449251)) (node (node (lf 35736342732817) (lf 8412526040109193527340) (lf 35736342732817) (lf 35736342732817)) (node (lf 1613893) (lf 128656283205704) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 101165808025632) (lf 131407143526567) (lf 131407143526567)) (lf 128654940471303))) (node (node (node (lf 112710479126669) (lf 131957099913328) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416589961) (lf 1053947878001082420) (lf 12416589961) (lf 12416589961)) (node (lf 120410416439491) (lf 9127526408) (lf 120410416439491) (lf 120410416439491)) (lf 15973728446)) (node (node (lf 99516339626131) (lf 7822338305145354944536) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686383) (lf 900825491073204288) (lf 16174686383) (lf 16174686383)) (node (lf 8855446076609906966728) (lf 8781370829800298774536) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3408193)) (node (node (lf 120409073885339) (lf 981890282352541724) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466155454618) (lf 8855392024062220468288) (lf 104466155454618) (lf 104466155454618)) (node (lf 14967070927) (lf 828747003763834900) (lf 14967070927) (lf 14967070927)) (lf 954846689523597323)) (node (node (lf 123705863938193) (lf 102266125090860) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840344261) (lf 1053967670821290060) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500738633) (lf 765702102512386084) (lf 66527500738633) (lf 66527500738633)) (lf 131953878499339)))) (node (node (node (node (lf 4630585349) (lf 1035940071326973963) (lf 4630585349) (lf 4630585349)) (node (lf 12013854883) (lf 8265096202707324796972) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 8855464092651374805076) (lf 127007083520195) (lf 127007083520195)) (node (lf 1679533) (lf 936856486981271620) (lf 1679533) (lf 1679533))) (node (node (lf 1695919) (lf 7822194189957278826520) (lf 1695919) (lf 1695919)) (node (lf 1053944578930204834) (lf 954862085102796852) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14027432077) (lf 96767761055776) (lf 14027432077) (lf 14027432077)) (lf 3244303)) (node (node (lf 30238247673875) (lf 1053965468308340760) (lf 30238247673875) (lf 30238247673875)) (node (lf 6863008549520194945170) (lf 1026932877709574220) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531272257522401300) (lf 936823495189987336) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3490133)) (node (node (lf 88521223397517) (lf 1053958871506911260) (lf 88521223397517) (lf 88521223397517)) (node (lf 7084410014100092207262) (lf 981896882375196744) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15369789603) (lf 882806692101259286) (lf 15369789603) (lf 15369789603)) (lf 864785690750451723))) (node (node (node (lf 319495) (lf 125358956118023) (lf 319495) (lf 319495)) (node (lf 12148121765) (lf 8486529189186280128556) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745223) (lf 128658297274470) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943791) (lf 107759119564868) (lf 16040943791) (lf 16040943791))) (node (node (lf 11879587985) (lf 8486313005409049673752) (lf 11879587985) (lf 11879587985)) (node (lf 792728653582860428) (lf 1053968768722321460) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 114361021104176) (lf 16040714443) (lf 16040714443)) (lf 3522845)) (node (node (lf 48930482233367) (lf 7822194192156302082076) (lf 48930482233367) (lf 48930482233367)) (node (lf 170428463505446) (lf 1026943872825852000) (lf 170428463505446) (lf 170428463505446)) (node (lf 66526963769429) (lf 6272586616372495335436) (lf 66526963769429) (lf 66526963769429)) (lf 3285391)) (node (node (lf 14966595743) (lf 1026906485001322524) (lf 14966595743) (lf 14966595743)) (node (lf 106115221553312) (lf 8412724213885960978504) (lf 106115221553312) (lf 106115221553312)) (node (lf 125909316706469) (lf 891797395594592282) (lf 125909316706469) (lf 125909316706469)) (lf 918833285130780683))) (node (node (node (lf 13490135177) (lf 1035953265466703883) (lf 13490135177) (lf 13490135177)) (node (lf 15503581351) (lf 119859251150900) (lf 15503581351) (lf 15503581351)) (node (lf 114912455598217) (lf 1053968771943546980) (lf 114912455598217) (lf 114912455598217)) (lf 1859795)) (node (node (lf 7748434236364146507923) (lf 7822284261949826400280) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 1008926175513018422) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 666607517547266056) (lf 123709085573325) (lf 123709085573325)) (lf 3309873)) (node (node (lf 6789122479188201341064) (lf 810733702887145500) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107974297) (lf 900825486644019264) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826911) (lf 828759097855049740) (lf 1826911) (lf 1826911)) (lf 3187075)) (node (node (lf 87046200935750735069642768) (lf 7822239236948668891180) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 46734412161093) (lf 1053958874728136780) (lf 46734412161093) (lf 46734412161093)) (node (lf 130857387704486) (lf 7674737335355692335136) (lf 130857387704486) (lf 130857387704486)) (lf 98965107179572))) (node (node (node (lf 774704907479523460) (lf 6346382606463792283672) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101166211170440) (lf 8412616116499787612212) (lf 101166211170440) (lf 101166211170440)) (node (lf 1053962173398221003) (lf 87970325725196) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 3227907)) (node (node (lf 99516339658901) (lf 8855355973274968883224) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686381) (lf 1008911882130292800) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609906933904) (lf 882806691161735176) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3522881)) (node (node (lf 837756402579759250) (lf 8855301932278463594524) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738356211759) (lf 128657491755072) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 101165002588180) (lf 1843297) (lf 1843297)) (lf 128653062103064)) (node (node (lf 123708011454617) (lf 8412580083304722071596) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907571875973) (lf 8855473095452583051340) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772442795) (lf 792723701350400036) (lf 15772442795) (lf 15772442795)) (lf 119859652853771))))) (node (node (node (node (node (lf 1204357) (lf 918844284206678088) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624773776) (lf 981894681472860204) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8412670172896167502018) (lf 1026940576035799124) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 129207851638955) (lf 936849888703545382) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 253969) (lf 7822122132363240767512) (lf 253969) (lf 253969)) (node (lf 1342096881098178570) (lf 8265060178308352278580) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 42336231399437) (lf 111060070252556) (lf 42336231399437) (lf 42336231399437)) (lf 3449251)) (node (node (lf 99516339626117) (lf 8486457120597125791768) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607889) (lf 918844287629230152) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916691) (lf 101164197412872) (lf 14295916691) (lf 14295916691)) (lf 3260743)) (node (node (lf 1286173) (lf 1053952274437046300) (lf 1286173) (lf 1286173)) (node (lf 106115691405471) (lf 8855446067257749012544) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457250336) (lf 81370840498196) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 810733698323546123))) (node (node (node (lf 11074084997) (lf 1008922871206674443) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 1008926174841929772) (lf 1351717) (lf 1351717)) (node (lf 15503777987) (lf 1080992567657365588) (lf 15503777987) (lf 15503777987)) (node (lf 1648378493358686254) (lf 936859785516154954) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 5435957257) (lf 1053936881005592600) (lf 5435957257) (lf 5435957257)) (node (lf 24741897609229) (lf 1080983769416859700) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 10738139168) (lf 7449747535) (lf 7449747535)) (lf 3326231)) (node (node (lf 10671562903) (lf 8855464059666025971736) (lf 10671562903) (lf 10671562903)) (node (lf 169328347742228) (lf 1008922877246570580) (lf 169328347742228) (lf 169328347742228)) (node (lf 117112082825364) (lf 7231790286609372577804) (lf 117112082825364) (lf 117112082825364)) (lf 3440993)) (node (node (lf 86321998758028) (lf 128657491460124) (lf 86321998758028) (lf 86321998758028)) (node (lf 1441187619047604256) (lf 8265096218100487585864) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772442787) (lf 7453367393773962166294) (lf 15772442787) (lf 15772442787)) (lf 119858310512647))) (node (node (node (lf 1630343) (lf 15705260043) (lf 1630343) (lf 1630343)) (node (lf 15369281669) (lf 1035922480349102124) (lf 15369281669) (lf 15369281669)) (node (lf 44535120437257) (lf 131956026048624) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856913489) (lf 130849266532440) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1812111379) (lf 1053942378563813400) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 1080962874669400116) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 13556842570) (lf 1712209) (lf 1712209)) (lf 3309863)) (node (node (lf 10330573015638421454868) (lf 1053936881274028060) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105015777091735) (lf 128658162794596) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769417) (lf 7674566187574735667212) (lf 66526963769417) (lf 66526963769417)) (lf 3482023)) (node (node (lf 14966579351) (lf 128653330415644) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 1053967670552854600) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 792721502327144480) (lf 61029942616103) (lf 61029942616103)) (lf 119858847449099))) (node (node (node (lf 614411) (lf 1080989262411497483) (lf 614411) (lf 614411)) (node (lf 11208532105) (lf 102266661961780) (lf 11208532105) (lf 11208532105)) (node (lf 114362699792520) (lf 1080989262948466788) (lf 114362699792520) (lf 114362699792520)) (lf 25233924200)) (node (node (lf 46731190542357) (lf 864774699392434200) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695672337) (lf 8412724203990356328502) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178579145) (lf 675614716802023432) (lf 132505178579145) (lf 132505178579145)) (lf 3506485)) (node (node (lf 1269787) (lf 918836589034569756) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 8855355995265201438784) (lf 12416622745) (lf 12416622745)) (node (lf 1843423) (lf 882782499758440460) (lf 1843423) (lf 1843423)) (lf 702645113813434392)) (node (node (lf 123705863954589) (lf 918836590108311596) (lf 123705863954589) (lf 123705863954589)) (node (lf 112713432342723) (lf 1080983771027472460) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500755045) (lf 936836690403262496) (lf 66527500755045) (lf 66527500755045)) (lf 128655074705419)))) (node (node (node (node (lf 1335431) (lf 1035937874518523976) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 7822338316140471222316) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 8412724220483030745172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925325) (lf 828759099868315690) (lf 1925325) (lf 1925325))) (node (node (lf 1433745) (lf 1053928084912439320) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 918833288083767348) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495239061920055308) (lf 12349243412) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3178761)) (node (node (lf 6641530511650192507012) (lf 1008926173499752472) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170915) (lf 1026930678686318664) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 7674728314962298044424) (lf 14698569923) (lf 14698569923)) (lf 3391821)) (node (node (lf 18143888187405) (lf 1053954473460334620) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575583) (lf 8855464081656258527296) (lf 12953575583) (lf 12953575583)) (node (lf 15101313184) (lf 7453205264187376533526) (lf 15101313184) (lf 15101313184)) (lf 1026906483658555403))) (node (node (node (lf 13221601413) (lf 128657088634964) (lf 13221601413) (lf 13221601413)) (node (lf 55528894341157) (lf 1080983768879988780) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 128657894621280) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192058063) (lf 12348883032) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9731940489) (lf 7084360455804573614104) (lf 9731940489) (lf 9731940489)) (node (lf 1351104630041640972) (lf 1053965470187388980) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449862223) (lf 107763145932836) (lf 7449862223) (lf 7449862223)) (lf 3162395)) (node (node (lf 12282224791) (lf 1035911485232824344) (lf 12282224791) (lf 12282224791)) (node (lf 101167217918116) (lf 116560715776084) (lf 101167217918116) (lf 101167217918116)) (node (lf 14966907031) (lf 7231799293808627335180) (lf 14966907031) (lf 14966907031)) (lf 3391845)) (node (node (lf 4228128799) (lf 8486511165991677591580) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389089) (lf 954873080219074632) (lf 106115691389089) (lf 106115691389089)) (node (lf 195720049893444) (lf 828750302701420570) (lf 195720049893444) (lf 195720049893444)) (lf 1035922479140667403))) (node (node (node (lf 9740205138888510980100) (lf 14630715403) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 7822239241346715402292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333810761) (lf 1026943868396666976) (lf 57730333810761) (lf 57730333810761)) (lf 1657386792662138960)) (node (node (lf 12013707411) (lf 1008908581313708056) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 981890284097372214) (lf 12819243183) (lf 12819243183)) (node (lf 62127843418185) (lf 7231754255613330292744) (lf 62127843418185) (lf 62127843418185)) (lf 3391789)) (node (node (lf 84122774184073) (lf 7822230220953321111580) (lf 84122774184073) (lf 84122774184073)) (node (lf 855785096552530086) (lf 1080990366889279590) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 12691900407449987383320) (lf 7674584201973245181964) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3375481)) (node (node (lf 53330676293663) (lf 7822230229749414133804) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161633475) (lf 8855473093253559795784) (lf 14161633475) (lf 14161633475)) (node (lf 1612349146718330918) (lf 909828290536620064) (lf 1612349146718330918) (lf 1612349146718330918)) (lf 1026919677798285323))) (node (node (node (lf 81000833945388945089052676) (lf 1080990363466727526) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416589989) (lf 8265006135112823734324) (lf 12416589989) (lf 12416589989)) (node (lf 120410416455883) (lf 131957099790448) (lf 120410416455883) (lf 120410416455883)) (lf 1949918)) (node (node (lf 86321931657363) (lf 8412616101106624823320) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702701) (lf 1053968768856539190) (lf 11879702701) (lf 11879702701)) (node (lf 123709085524113) (lf 828750301493461000) (lf 123709085524113) (lf 123709085524113)) (lf 3522871)) (node (node (lf 120407194837147) (lf 128655343976476) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911211163) (lf 8412670166292385923136) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070927) (lf 828744804740546580) (lf 14967070927) (lf 14967070927)) (lf 810731499300257803)) (node (node (lf 106113677893785) (lf 1026922981165400108) (lf 106113677893785) (lf 106113677893785)) (node (lf 125907840311491) (lf 8855446073854818779212) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755017) (lf 1071944679627227168) (lf 66527500755017) (lf 66527500755017)) (lf 126456320278539)))) (node (node (node (node (lf 1597603) (lf 954875280248963148) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 8486421102795223040044) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 1008922872817385556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974445) (lf 7674755355251759988778) (lf 1974445) (lf 1974445))) (node (node (lf 1695879) (lf 837764098891808792) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 8486457135990288580660) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 13758980237) (lf 111061009776666) (lf 13758980237) (lf 13758980237)) (lf 3195149)) (node (node (lf 7822230220957683957892) (lf 119856968957976) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388627) (lf 954875283671515212) (lf 12282388627) (lf 12282388627)) (node (lf 186922882998340) (lf 891787498916200456) (lf 186922882998340) (lf 186922882998340)) (lf 3539277)) (node (node (lf 1279038238836817932) (lf 8265096193911231774748) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325087) (lf 1035933475465379904) (lf 12819325087) (lf 12819325087)) (node (lf 15504023779) (lf 8781370837496880168982) (lf 15504023779) (lf 15504023779)) (lf 810742499986800684))) (node (node (node (lf 7231862348606289805445) (lf 123159932829703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148056227) (lf 1053965469650518060) (lf 12148056227) (lf 12148056227)) (node (lf 48933703852103) (lf 128658163056740) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943847) (lf 891820485338775620) (lf 16040943847) (lf 16040943847))) (node (node (lf 10805715081) (lf 981883685014241304) (lf 10805715081) (lf 10805715081)) (node (lf 11879686309) (lf 1053967669210677300) (lf 11879686309) (lf 11879686309)) (node (lf 16040730831) (lf 12349423658) (lf 16040730831) (lf 16040730831)) (lf 3440925)) (node (node (lf 13745439023113) (lf 6641602571436743295004) (lf 13745439023113) (lf 13745439023113)) (node (lf 101167217803412) (lf 15705260218) (lf 101167217803412) (lf 101167217803412)) (node (lf 14899789974) (lf 675616916899020812) (lf 14899789974) (lf 14899789974)) (lf 3539301)) (node (node (lf 10805829787) (lf 8486529180390187106332) (lf 10805829787) (lf 10805829787)) (node (lf 106115624272032) (lf 128657491820616) (lf 106115624272032) (lf 106115624272032)) (node (lf 1603338648727093284) (lf 7453250302382673575962) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 94567060668460))) (node (node (node (lf 13490004101) (lf 128657893941344) (lf 13490004101) (lf 13490004101)) (node (lf 12282290339) (lf 900822192135667764) (lf 12282290339) (lf 12282290339)) (node (lf 114912455614661) (lf 1080992568462671968) (lf 114912455614661) (lf 114912455614661)) (lf 132507191877809)) (node (node (lf 14161207443) (lf 1080966175351767064) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 1053954475205165110) (lf 16040452267) (lf 16040452267)) (node (lf 62127843385361) (lf 5534689829625983565832) (lf 62127843385361) (lf 62127843385361)) (lf 3522861)) (node (node (lf 88520954912905) (lf 8486313007608072929308) (lf 88520954912905) (lf 88520954912905)) (node (lf 855784546461073558) (lf 131953878564976) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122060489244826) (lf 7453250294686092181516) (lf 122060489244826) (lf 122060489244826)) (lf 3473785)) (node (node (lf 53330676293661) (lf 1053941280394346540) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412128323) (lf 1080973869785677896) (lf 46734412128323) (lf 46734412128323)) (node (lf 127008828350631) (lf 1071957877122252832) (lf 127008828350631) (lf 127008828350631)) (lf 128654941151284))) (node (node (node (lf 95118293049477) (lf 131957099724811) (lf 95118293049477) (lf 95118293049477)) (node (lf 828759099600830600) (lf 8855301945472603127860) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129207314768067) (lf 9127657480) (lf 129207314768067) (lf 129207314768067)) (lf 15973728446)) (node (node (lf 117108525670547) (lf 8265060162915189489688) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607919) (lf 918839889582719040) (lf 132504104607919) (lf 132504104607919)) (node (lf 8265082710607389065360) (lf 747672310840082440) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3440961)) (node (node (lf 102815008776339) (lf 8412580074508629049372) (lf 102815008776339) (lf 102815008776339)) (node (lf 104466155389082) (lf 954868682172563520) (lf 104466155389082) (lf 104466155389082)) (node (lf 14967070879) (lf 828750302298767380) (lf 14967070879) (lf 14967070879)) (lf 119856969080856)) (node (node (lf 123708011454621) (lf 7822284272944942678060) (lf 123708011454621) (lf 123708011454621)) (node (lf 112713432342661) (lf 8855464088253328293964) (lf 112713432342661) (lf 112713432342661)) (node (lf 66528037642313) (lf 8191120070829955956772) (lf 66528037642313) (lf 66528037642313)) (lf 12483354744)))) (node (node (node (node (lf 2483134469) (lf 128656551280647) (lf 2483134469) (lf 2483134469)) (node (lf 15235080355) (lf 8412670155297269645356) (lf 15235080355) (lf 15235080355)) (node (lf 13893181639) (lf 1026937271326900308) (lf 13893181639) (lf 13893181639)) (node (lf 1080992568731861164) (lf 107764488405060) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 927837191354318982) (lf 981879286967664664) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064422562) (lf 1008926175378800692) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13758931085) (lf 12349341728) (lf 13758931085) (lf 13758931085)) (lf 3260687)) (node (node (lf 30238650343447) (lf 8855446045267516456984) (lf 30238650343447) (lf 30238650343447)) (node (lf 1482805) (lf 128656552181836) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 936823496263729160) (lf 117112149942421) (lf 117112149942421)) (lf 3539285)) (node (node (lf 86322065875085) (lf 8855392004271011168284) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 8265060189303468556360) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 909828289865531414) (lf 15772475619) (lf 15772475619)) (lf 918828887084204043))) (node (node (node (lf 581639) (lf 125358956118027) (lf 581639) (lf 581639)) (node (lf 11611185285) (lf 1053967668673806380) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964745) (lf 1080990369036763238) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911055) (lf 936857580050448454) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027071633) (lf 1053941279052169240) (lf 14027071633) (lf 14027071633)) (node (lf 3288719403) (lf 8855473082258443518004) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 13960151120) (lf 14966972615) (lf 14966972615)) (lf 3178785)) (node (node (lf 48929945346057) (lf 981879287236100124) (lf 48929945346057) (lf 48929945346057)) (node (lf 170428463505430) (lf 128657894359136) (lf 170428463505430) (lf 170428463505430)) (node (lf 53332287332377) (lf 828747003226963980) (lf 53332287332377) (lf 53332287332377)) (lf 3342703)) (node (node (lf 10671579287) (lf 1053968767111708700) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 1053965471529566280) (lf 5033746499) (lf 5033746499)) (node (lf 15369543845) (lf 828752502127362080) (lf 15369543845) (lf 15369543845)) (lf 954862082686615559))) (node (node (node (lf 7379382255801213173892) (lf 128658162089991) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503646887) (lf 1008908583192756276) (lf 15503646887) (lf 15503646887)) (node (lf 114362699792580) (lf 8855473108646722584676) (lf 114362699792580) (lf 114362699792580)) (lf 1859763)) (node (node (lf 1220629) (lf 8265006119719660945432) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 1026940574022533174) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 666607518621007880) (lf 123709085573321) (lf 123709085573321)) (lf 3375413)) (node (node (lf 720660063086346376) (lf 7822239228152575868956) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953526455) (lf 7822338327135587500096) (lf 12953526455) (lf 12953526455)) (node (lf 15101321435) (lf 792710506137124876) (lf 15101321435) (lf 15101321435)) (lf 3219847)) (node (node (lf 87046201075363972919820312) (lf 8264961094718503436332) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 55530505183301) (lf 8855392030659290234956) (lf 55530505183301) (lf 55530505183301)) (node (lf 127008761233574) (lf 891800693055733792) (lf 127008761233574) (lf 127008761233574)) (lf 98964099989515))) (node (node (node (lf 918820095555379332) (lf 6641530511643681980440) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101166882275464) (lf 1053952276047659060) (lf 101166882275464) (lf 101166882275464)) (node (lf 1053962173398212802) (lf 90169349013516) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 3260675)) (node (node (lf 117108525703317) (lf 918817894920978456) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751766673) (lf 1026926280639807552) (lf 106114751766673) (lf 106114751766673)) (node (lf 8855446076609772716176) (lf 891813890416492552) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3547567)) (node (node (lf 981871590655615122) (lf 864776898415689756) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35738356211743) (lf 1080983770222166080) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332689952801) (lf 7453367392674450538516) (lf 53332689952801) (lf 53332689952801)) (lf 1080947482513244184)) (node (node (lf 123708011454609) (lf 1053947877464211500) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377247941) (lf 1035940072535146572) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772246187) (lf 882806693040783396) (lf 15772246187) (lf 15772246187)) (lf 1026926274868150283))))))
set_option maxRecDepth 524288 in
private def p28790 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15be2b78f438a1215527a0c1bf01a605f279fc5511ca13cf60df8f3b82a204c279cc5090abe155206dc17d0302036c2aa46db8b4e1b6a2e9c5d30cc53cde2d486629e6b159c2c643cb879a0f2c331470b8e161052799c4b308553cc62808520893b0ae424e4f2f8c6619ba796c047013d3cae185832e9e53010c0e2809e9e4f162c1044f258ace19ca791c151021d3c860e381309e3f18ec33743ad838a0b3c1d6834707393c762c582069e3707241ce4f19870e027a78bc2cf03923c1a78ac1c91ced3c4e28086ee8d27071402186929e130f14206404b8036062c0254f018696198a73bc2dd1ced3bfe19086e10dea0e8a27bc4b309ed3bce00b840a8d7f1c3435f44db8e1a136a73ec0f5046e00623b1c219049d1d861ce82dd0cdd1d361a3874c893b1274040475f838a032c098475d83660324090475580260354198824e8d930f04206421180ca0a8c10886c8878b0f1c1e286628e9b1b1406a83790e8f0e7416e873f8ace19ba39ec0bf09ed1b0636082528dbb1b7420b46c9857e1b2239dc0471e111cc62288e7c809f00e4027405180720142026c0390099094e01e825280e30184038428780ca0a1a0b4c06302d105ae031816a882f00fc20b4415807e1052090c03b024111ae033846a80df0184037428980ca0a22376c7550dd91cb63aa87308e1f1d8438746cf8ec21b3a35ac7610d6919f63a6867c8e1b1d7478046798eba19e237fc75d0e191bf637f86fc8dd31bfc37446d78dfe1b5a35ec6ff0d791ab637f86ac8e571cb4395471d8e5a1c7238ac72d0e291aee39686ba8e731d1c39d47138e8e1c4a399c7470e651c863b187388de71bcc39f46c38de61c82342c73d0d8519ee3af867a80071a1400146818d02000a33fc67f000519f633e80028cf719ec00146798cf2000a025c0a50072012a22dc0bb08b539c605f8e7084c70114131442b808e10aa098c0430261017e020805e9dab054477f4e4b808a392a349c2dd1dcd055602181b902aa04c2025c693009505360dc8043029a3b5236dc5a500311b4e3a386d28d931b2414446cb8db61b2a391c62b0ce91bc639186f08d5f1d7435746c780063bcc3634f1183863c1a787c017081d3c3609385349e17108c29a4e658052399212ac03d04a91a7e297835681131a7c0444f09818212cc04f4f0781823c1625a809e8e970bcc04f471985ea027a382c74b0dfe1bf41d5469d86c20d3a34cc2cb013d000604486990d3a1d743a6868f0e0a1054000804e89b71c6426d46a38d460222781c0890d321d74347804e9e031a6404440538072014a0eec18703b93b5e00180891dae19ea366c7230d993bfe06586c48e171bcc385469b8d36022277ecef907551a4e34981da850b01941424ee181660ad47704efb83fa165277cc7530ded3bde77a88bf1532039c4ac4ef59dea0394074899c9deb2424075888e9de71c8c340468b8d161c72778c4ff0b091d4e3aa87528d431a84044471b8ec21c6a740c4c10a711b263648e8105d53bbe1af83b49ddb179c5a34eeb83ee0ee2774c5e71cb11d1605887449dcf12dc04f4edd815e3b72362c043038a0d1c09846c18e9a1b12349c6c10e9a1a4a772c13b03b53b8e19086d99d7e199a0abc02502ad1a5e3af869685db1b641764ee1805a01f276fc0a305520bb276ec02300f93b6e34e80888dbb1b1c39187088db71d7c36d46838d061b723a2c1a10e891a963ae86a48d671cf43594ed985b20d4a358c75f0d611c063ae87009daf1d7c34d46bf8d7e0772765c0a903b6022476586be9dab032c0984ed381523b32768c6830d8d3b3e16a829a9d9b0bac36cc0890db23b2e3ae86988e8b00ac03e46898d121d12764c2451d153b1e31686708ddf0fcc290468d8d1a1bba10ec21d043e198a345c68b0eb13b160e985849d8704a41a94ec18bde199275fc7510dc31d8437046878ea61a1c37b83a29d7b0c2c1984ebb8432006275bc5011d6d3ae60ec83a49d6f042c29146eb8ec61baa75ac1d707493ace2808eb181fe148a371c6e3074a1a1c37b4eaf86ce3aaa756c05d08cd3aae186810506611aae34586aa9d5307dc2ca4ea786ea0ddc18c82989d4b3a7c3314ea38d6e3a863aa86e285ef0c1c17b809e9d3f004c00a85a89d3b01d40fa81a49d37088c16b82989d3307cc03a81a49d2f0b5414b4e9585a60a6227fc7530eaa1c9a27ac4f5012213fa749c007002a102210bc217042a0de2748c37506f20854747c2d505313a361c483749cd30f247344e8b86c60cba744c0cb021d3a167428e879d0e17942f88bfe9d0f300c2f38bfc9d0b2fe45fb85eb17e53a0e7418d1d0872345a741ce7d1a3e10f468a4e818eba1b6273fc0910136080a73ec44f086e34620abc041016e055c02f4e7b861a0cba73cc0970031086610b82190cc539de261809e9ceb19742994e73816e06e40a982028417032c0884205841602341024e718b1639be25a84fc9cdb02641034e6b817a0c22734c4b908f112c61e184b09ccf12cc0238457078210aa22dc4b308b5399602080bb08ba017a258c491096211e222dc45b09f9398e285850d0cc20cbc730c24d0476006272fc54b0cd1397616b829a9cb7086c14b4e598cce395e2d88e558ea21cbe3b0872e9ca7137c277809e9ca3036c0bf4e4f8a0a141c00c4e4d85ca1952725c21b05a6098a155c2e50555392626784d517e1) (q (ReplayFast.packedGroup 6 0x12640238041216e342c2248d18a16f0104218843d1a2542d6022804121051b6636c83229a3718dc3384cd39a36121c66950b382ea41d240bc807102e0f7c41450b1881a186420450af9a2210cc69050ad889a390a855c7570cc942a63708322a14f429c22884531c85429e71f84551c8142963458664a147197429a4dcb808209ea6cecd9d0276372a850c44d086a388a84fd05b0cd542768488772a137004400286150c26102a84ccef10cd511ae1df846aa12f1d443708320a12b08bc2db5093808e01042334d999f6216c267bc0450086010467b8d9902763702848c0470086423e2808534a11b341409e8ce4a11704d46724d779aee04ec0a08d6e9aef35dc09b8d8ca113183423d5087800a003c30c861d049d42160ba81a2a1070b7c13d4dd986763762840c047008a18b42f0478587120ee23b3c7850ecd41fe022804307260c4c1ab507d808e011483dc5970bbd3e368238f8ca0f319743308224a0ef036406781a2a0eb0c4c1ba5073841e09561638254a0e3008c057805ea0df393c292506d9cf210aa835c50b07a2198a834c46f0add419e0ec90659eca19aa831c58d1fbe394a830c1ff09d6164282fc1a5035203340c25023972a18dc5cc4601897a18041e8847a9ccf159c39f8f251f2e3fec811858d029a0d2c28085310a42174c733505d83ce16423c4c78920ba222c0748998a0bb039407589048f1322ec4aa80e715291db6021804103fa057a3b3c7670ee603ac3b64785a0ba1e140748788a0bb039c07287c0a0b73eac3a850598c5a19ba82bc5010cc5415638f83258dd20c92829c35d1d7941461c58672a09f14242aa8fb50a7141361ef85f50b5d412e39985b0a09306ec7e950478be641161f08faaa08706940d1802b0101410638a8734a07f3a84191503d862203e419a503b87d60ff400c503986ce01740b05037805e021281ac72d0e853ec67d88736a06708f415e5031847a0cda817c4230bbd40b61fc8464a05715742c3502980ba0a02813ce151aca0a9470c502586f619c26aac2a91aa936a606f85189a6b133c3274d2f9b5234d42418d2e9b5312142438da8809706ac02550238a0240862b38532a03f07f41de501d89ca165280dc55d0c4219d280cc3e30b5d405e38e8516a02b0f8c28b501380ba35d621184649a4b35dc6ba818b1a4940462a2900f81d2402a806c0eb20170c8c37490098eb619a2803c7330dc940160728322a007197c19a500186461ba438f4fff8a06156a346c33f0cd21a343ad4ffd84e20ef27bfcf7f0a313fee2b3858e9ff307bc1db4ff78d1614627face570cc9358e268806d1ac5088611082230cc53fce331822306f13fc606084fa9fdf02f47f6c1bb013d3fae05e81bd013d3fa6013805e9e5b06ec1048f2d0e7d2f3e2fa85f1179d2f262f585ef0bce2f22723c54d121138367238e0d0b96390a7f3c5f10b6e395672a86669fcb106c00c4fdf80863f7a796c1bb04121d1c16e866d0b1a12dc04f80431e59206632e85de900f3f9440383e110313f961f183dd1019349e24284831a4d3f8e3288fe18d121d5a23cc6090c1e11e2796c3950ace19bc2c68537096e3cb27efc0470a6d3f76260866e9fb7006c7ecc48500dd3f5e01881149fab17641314169836603240b44fd385aa027a7e8c0d903091b2e33d869085d700d400c42bf8b42198a142c2bf05d61b2c1424fcf895a171420b4fb589723ed27e6c06d091e1ae40cb4fcb86f60a0c1b94fc9816602027e3cea10ded3f161c1831306e53f0e7e183bc882307f42084fc39e2e16527e0c72f0b613efe07e83309f7b08f41974fbb820a0d941984119819a05f2089c119000e044a2b0c56108f53ee628185209f6f02d427d4fb5879210aa208c5950b1e0ef478b83b6880f101c00584109f6702d40404fb18dd20c827d7c5030a453eb62398f389f571cbc2d74fa98a06149a7d3c06100ca2152125c24b06693e961b2833680f701ec7d1c175034d3e8628085249f3f0fe42944f9d848a0cda7cdc05d02c93e6627685949f2f14042914f9586160cca7c9c12906a10a3e14783789f2307dc1db4f8f88e615527c6c7250b053e2e1ea85209f1304a42994f8782ea155a7c2c4ff0cd13e0e1fc85209f0301742344f7f8e3a1d643344f7d86060ef27bdc7510cd13de6392871b0a313dde0ec85889eeb04242934f738b3a166c00c4f718a0615527b7c1751edb14242ab4f6b8ace16427b4c6350c66027c0f384f389e616427a9c635013d1ebe7a987ae9ecf19a47b2cef90749079e0fa81e7013d21ae085833490ab0b94156484185ba190a3d7c7af10aa210479c87af10aa158c43585f90cdd3d86075819690e31c5c36b82ae90d719bc25e864305ba19ca42ec245065d20762b8867290030a3c1b947af8f5e3d4c43847ef842a0a623d7c7af0fa63d9440e47d380ce01847b047af8f5e2174306886a8f5f1c5c36b806100ca21ac30887af055e0ab4113822f05ca1fbc3e9880106c639ea7b2c60f10d53d8e17c83b48d6f3d6435b4f6189a2122a7afc2df03960ee27aec06300c23d6e0eb81949eb31d4c3344f57896a3d56279809e9ea7182c4354f51897a190a7a7c06300ce01840c8848b0d731c4c35c4f4d8162027a74cce99013d3d2e017807e9e3b02fc78e4f05837a02fc7824f49804601fa7a3c2d10cae12dc3214f458ad6158c04f800d02fd) (ReplayFast.packedGroup 6 0x18403285530ed232e4643874501061e6c05880b306de0ee235cc60d0c22018403287ab107e209411788710d711dd636b87168ed31e1c0ba85630f361f4c3d647458eca1e1c0c885130c1a0184033848d0fa61eb424584c70d723bec3088481022616540ff80830fb61e241f1878b01ca1dd235cc06700c21e1c24584c7091a0f543e987ad0c22018c03285950a5214840de87450a063cec6a085ff1a79144e3c387690a261ae430887830f5a183403380610f3a1ef424683d503863cfc2b1879902fe0f8c066852710491ef638b86d71f4e1ef23c1c7d30e2e1af436b8f5d1f4e1e0a35cc5130ed21e1c3c888470ac61ae2289c5130f871844031806100ca211c3f98175192a0acc63d45138ed21e1c28987b31f4e1b5438a88470e5b1f4c2fd45138ed21cb47d3860d0f3a1eac0ba85128e5b18343c386d10daa1cb438a87d30f5a158c3d5883f045e16c42f8884e8f3b018c0338065192e17fc64a47698f0e200c308860d0ed21b5438a87d30ffa17ee2b187ac83231d940c885fb0f861e1c03380610f361f4c245879d0f591e6e38b86d70f351e76263858c8bf71f3c03380650cde17e42fd8cb88ed30184032879d0ed21ffa3e7c7870f22200c3e786b98f5a1f4c35c8f5c8f9f1e1c031806700c216342c784c70396122c35c81948f873dbc3c384810f861eb4423806300ce018403287cf098e164433785f90bf6355c0ce8db68f9f19bc308806300ce018403285f90bf618f431d8e171aae36dc7d980b502da001404f47c38c8a1e1c240857d09a2211c33785fb00ce018403285f90c76385c7db8d5683231d943c381910f5a1f4c38b86d70f1e1e6e3cd86110fe51e6e3f9860d0a251e3e1c486728a27018403287ed0ed21e6a258c2df077106463b2878700c6019c030858d0b1e131c0e580bf03d607dc0fe848b0e2e1af428987c3032206543c8419180ce01843c384c709161c5c36b86bd0902018c03286110c1a020c25880df03221e3c3c18769845e0aba258c06300ce018429185291f5e39442588d408a2712043b2851302261f3c30880830fb603a407587688fb7019c03080651a4617fc69447cf8f223bd47a747c38f0e018c033806100ca20c4308860d0f4a20ac11782af0daa1aec38a848b098e16440e581f7032a1e2a3d6c78700ce018403288590c2218343d68853045e0abc36886d51d421c5424683d507c6209c3e187c78a4e037c19347c38a0620ea3dec5630f551eee3a986668f7307dc2c8479f82ea43aa3ccc79910a51e1e3c3860d0c3220823c3c7871036183c43047998ac620fa3c3c7990f0e184430e88208f330194030822f055e1b4475083208f0f1e7c30787b28edf0c4c1a747658ede1d943dd90fd0fb644043e783df00ce0184267848b0e221cb42f985ae8ecb1d943b7d1030f791d9687f91010f9e1f1c031806700c2122c38887530fb218443cc87650f961ee43ef854b0a7a1dbc3e185091f2e03fc29080df0f0e0f547e647b9a1fa1f6c3ef85f10cd51d9687d90fd0fb644043e790ff0fb218443cc82e50f721f1c03187650f860f8c2b1858f03fa07dc3b7878701ce3f323b2d0fb21fa1f6c308879905ca1ee424087c705be1d9403185031f5e148406f803307aa0fa47e6878701ee07dc77580190b2a163c0e485a709de137c8218e771fa6154c30450ffa1fa1f6c88187bd09a243fc3e551038c1e1f6287fc4c721fe1f1a880c60d0fb143fe2af858ca1fb182c3ec50fb8fb2018403286110f320ab430787bd0c1a1f3c03380610daa1c5424683d507c61f0c29085030f8d43e632f85de9fc319547f0866aa1ef0c341ba50f5816a020a302c4bd05ae181432150f38a1215c429850f18ae23db2877c5f10bd62d1285ec5f10bd63172853c5f30bda17dc6304e83a14e3a0a398d0a71a3e1cc469050a7a17a429a5e8c52f06a52f2661283e317fd2f162f285f30be22f42162cbcb17922f12129c20f058a094a7a4c0af1e9143b601280cb029e0442875c5030aad43a60e18118a1cf198c1e290e58b460062871c53d1fe93a5610d8e949e77066c72846c581a61b1276bc0cb06863cea0d9c21304c5032603180c903663b5a870c5e721bf416c33342558b96095286ed0d10eb1436e3458668a1b31c6c28b50d781be3e5a86ac55302fd434e04a808b06d20c22868c72b0b11433e02380430a6e157c4264819903214d2866c3ab0b121cac37d50ab8e6642aa357c2e50755162e2c58fde82d31abc0b450cb808e01142ef4817885a205a038c2a900e13cb61d78f2ca193198429c468b8d16145a863c1d70b1143162ae8fdea17f10f42248d0aa15b42b471a84551c6d42b622590aca17310d4220843f1c79346668c90bf2171430e1179007864e401c2db50bfa17a10fc2208435085a42dc71e50bd887e110421d8e44a173346402390a71a3210b402390b91c86113485b8e34a173346422a844b085a011c71b90b7812e022c24c90be8ff31fe41728832900b21ec17288049a33011c02090b71d06346402380411d06348402380411d0610dc68f50b7885a025c0458047008242dc27c90b9217a10f4224909b1a15430635881689b9701146e550bda17242f4216808b012e42fe84d84f8a17b011c02090bb9a3210c468950b9811610b404b84f90082011c68b842d1a42426c2198d10a16f011c0208499216e42be8578d16a16f))) (q (q (ReplayFast.packedGroup 6 0x165c2e0519b8846176a8ccc55d0ce5465e1b48164a32b07641d551938aba1e3a7bdcf7b188946460d181a7016202028c6c009002e10227bdc619230e30bc29e8f7b0e36463428b518f805209ea8c6cbe507ba2eda8c5c5711edd4626172910ca30f45bc6045183a30623ca8c2c53d0a82151447651838a7e150c5e1468b8d1619aa8c0c14d0a6523ce49088f30a7624328bfcd190ee145f68b58372a2f705c474851798a8e22c28bbcf850b0545d61db826f077145ce8b283750376068a8b8d16b06e945be798840507e214048ad909122d600648b6c1711d1d45ae18c831b003145a61c483b6900b20143db516789aa39328b2c1a3034e02c4104516386f619ca8b0c2e507453a9e1c48ea706ee457e16b8670a2bb0dcc0328662a2b70c642ce8662a2b313442668bb8a2af13342a38582a2ab152c2a38eb311e1454e07f8528a2a307cc1dc510981fe44228a7c25f0b2e1772800c0df20151b4636886f707460eac1bd81cb06e606a4141806905591b8e37183209f8b0e0c8008fc4a29b0c4c1c98374a2970c4c1c98372a29303ac191514785ca13542fb8fe0a28b17ec0cc51438bd61b62245c4d100da122a40dc2e51035450684a90351c9931fe0368c7ea27f006418c90e6a27b0ffc290513ba27617c42fb8bc6a277318c2fa8bd2a2730b941178efe9d473a8c1935137845e3f9a89ac19b02fd44ce0988538a263075c2c2512f83a6064a896c22f145544ae036911ca25309ac2f051278b46198a892c02b016601f2891ce9506e50e461898391019a0de2747c3791d1e0dd2401c1d7100510f62278449087a38ca890cef10cd1447e1899056a23b03942fd8196a237037c191511980da3d6a88bc3d501be149a88ac0df1f5d444e2819111806a443e0188526a21b1a1c333510b8cb617841358466a1fb185487e5017a02e1cd287ed0fd1e5e11f2884c1ef0351441e1f183e11745441629d83e10a2d3eae1f18faaa207097c3b7510180da066287fc01305310e461898379072205fa87ec61521f712e487943cf8a260f3c25e866e8e3b1c7439a50d5872e19ca390c7210e9d42e61178ee8a15b14f4556509786060ed27a2c5971e8922160748884a0cf08bc82ad0970cd1414e182809ea0033a541af876e8e330c1438c4fef884614c27eac5090a613f4e1178fb10b693f3601680849f6f07f42c74fa7845e0c827cec0df1efd0c9619287369e9f14f47bf4f4584be177a38ec71d0a393cfe1e885a89e7b3de42c44f3b8a2205ec2ab4efd87c63bf278ec5e70ccd3bf607588538646214c3734efb872619ca25cc3c9097211ea77cc45f0052119a1c8c31307220dca75fc1d703a22462751cebf0cd53a862f885f515011ece3d989769d3723bc5de854d123123be2a3854b11dd3a0e0eb888e9cfb17c42f98bd49cef0d7c1aa4e5b819a043a70bcd19102937de06f82d29be7004c0c24db78a7a19aa6dac50b0031355e77e86689a8304a429b4d3d8be2199a0f1c1e3013d348e12f85e099730e4c33b451b8a361c7439a4cb18a1a006264cc53d0a822efa64bc5eb0cc92f0629e85411781325632e8530990f0d44640c1bf01a605fa63dc0bf09f92f3e2f8865090ef1d44333447fa0d611fa438c0eb10b3075c0cc48538e3a146a427d0550a31212e3a0864e907f006418d883b8a1a198a398ce830e6120ae07589a6904f14340968538904b0f8482d481b86463f1c1d5481181d626e2401c3ab0fff3be433347fd884643ca3fac53d0a391fce2c484ff89fe19aa3f6c53d20191f7e2f78c488fb703a407588888f9f14ec29e8bca8f8f14ec29e8bd48f870f847f347bd89aa3f823dac7510cc91ece0e988e08f5b0b5c32d47ab884617823cecd1910211e6e68c880885a7075c0c9421b84360b4c14f479981d61e4e800851c8f2317946cc478b8a96419a3c3c2431cf91d5606587548f0714247c4477583863d12038c65f06e9007e00f80708ed342e485647658bce2f3a167c2cf1fdd1d160e190d48e2b17942d846d585b63f522bfc0d31e79154e0de8f1c893b0d8c7ce448d816a12720cac30d06e5064607e905280cf070c79f40658c063a6a031c2d31cb501860338061032a321c0ca848d0c16064430688670eca1e1c03380650c221ed411787f50902018c2a98db71be600b404281751095154e0ca848d0c16064430688670eca019c30887b5045e1fd414a82af19610656246806100ca17fc640848d0bfe182c0c8860d10ce1d9403286110f6a08bc3fa8063032a212c2a98db5042e0abe016824e832b019c030878700ca1ed415786d50e2a122c26387f50d7612042c687ad032a144c425419580c601840328793010a0654016857f1bed1ca623e847b0a060f0c29343cf88fa11ec00b83cf1f0e0a7238bc2750cb51af60ba85588a2705d42ab866106f112360c887650f0e019c030806510ee144c3098861045e0abc36886d51d421c54246884707aa0f8c41885030f8d1ae626182d7013d17ee75183228a2721dc30b87b283231d940c885130d721c4c38b86bd108e1d143c885fb0e5215743c3848100c60184268858703961f0c3b48c7b208602d464c474580c601840cb80df01d63ebc418472d89a2160a35cc8470e5a1e1a289c1910eca1e1c033806100ca184430685130f5620fc35c822f07c60abc3ba848c8a271d940c8879d0c22144c3c3848100ce) (ReplayFast.packedGroup 6 0x460e2029182a46706dc0c25231835206940668fd6a11700cc08a4e799cf2006278cc01902e245c2730c50b07a538461268e609c1f152c5ec4dfb8abe3db26bbcd7719de422c66d4df38a02439a6f8c0ff1f5d35567078d551be10a5e6f982969beb06140d24d5f83920dd26accd591c22357c1538dfa9ab337d415182a91ab137d66a882a51be905ce0b98f18a4430c3419841bf837e034c0984d93838206126bcc3c3003135c66b88b0d0a822c9a6b8c53d244133766738d7919ba04ec6b84cf18a7a232a673ccf119ce05046c94cf1826a04dc678522f833a067c0b2522d9f6a31dc298522b897e10aa914c185034539e628881731cf231dc2ad4e798aaa155c23d81731cf105be0b78556a0fb41f48b55225899a123a730ce6124364892913cba70cc5489607a8330a4470f0490d52218a8e2c2206bc35301ae198a90fc43908a633fa90ec0f50031486e18783110031460e1f89182974f0c5418b801891d3486c474854b174d486e2a2853d11d9460e085921a975f0764266858891e7460c4798baf182d486e81e8335061e006290cc10b066d485e28683170cc54856727801901ee148a909c12906a9484607e8336a41f04bc29c41ed819e034433141e383da078a039c073034948360f3809f00e6417a78cc5110aad2e7626a915917390e161c28f18a41700140088041008e103c2324e479c8e15042a288f09c8f391c5d551f381c6159c7928fdf072e0e548f952098836119a790c5351e4214c2903d0ab209940068008f96a40b179c2f88abea407095c83c456181c6140c0ba8e8f002e1e7c2b0855aa3fb291c1178ac0a3e712542c685950ad6079a1e7c0e31cce0f3a7aac4e31ea9476613f8fe904f1473e2f48c6ca0a713b42334f7d83ee1b421e7c0e3237a0f3a368c3631ef90f3e8e783cf061a47cc82943cf8da20f3c8e75053a3fa2a921e7c3cf0c8a47641e78c089eaf41647639053072a3d5a829d0590c5a3b1c2b5865b072a414a368d1f3188647cc8e7920318121b445165203a3e62df2900d1e7065d1b4617286690ea21d4c6d486d0a3ff0f5487046878d0e19a28fdc3931e4947de310873ea3e73dbc07151d78ace41628e7c0e31ede31128dec3891e493dbe2af8f6ea2bf292c1178ac69e5b07c47964da98e3636a20b6c39702da0dd28aac3951d3b18d433848798ad619d242bcf690cdd13ae1ca915f06e5125627584dd013d0f3e07181750ac60dd474790d50d7a0e5400783cf1d3a46f404f40e381c612548e791f3186d21168ae8676892b2114330831906360c3424a8aaf18b228dc11783210dd21d6c8e788570cce17d4291852123ee2efa24ac84506360c6433091cf092a148c29080ff021221e48aa854b07d21df48b5487990f224cc00c854907d22f5224ac845239e475c8fd849523fb40243748321045e28b224ac66102ea3e1c2ad84bb200212528fdd1d7188a292411791cf108a0c4c18683190cc2038c0ba8f870ab63a9c2ba849501fe04241b5824f1959475e422830d23ad47e617b83bca3ef04241f48018892b149c0d384950e5121168e7884523e630ba8fac66321cb168487251f38ae21e7a33dc5a30cf547c60ba8374a3df438455651ed8aba19d28f5c3ed0a4d47767598a98a2db0d7c84b4845a39e21148c5850122d946d611783210dca1ccc7c585b4a2db14841ea91b4908b473c8b688451d66462c4e888b70a9647728b6d1cf0a0245b47f951e987261dba8b6c175188921168e7810b066a3a440ba916d108a090c11b91e71c9e0f1429351e7846e090c00c51e584be168420e85dea3c70da47be51e18a160afa8e7c0e3236e462c8e78c2ea31317c48c451cfa316473c51651d7a3162a928e7d1cf23a614f48eb918b23b9477e32f85daa3bb419c55251db80ba11928ebd1d30a7a462c8eb91d9988619a430a875117ca1c6c80a51d78be2438c113853d061a0cd406f8ff79fee19aa8eac5790cdd474e8c58c44a3a3090c19a51cfa31630228e6c0ad0c960b0c17651cb860a13c432d5123a2a2027a5cfc3e307c22e7a3b7c31322461dba8b6c01322d9472603c81a8a38f03a419151c5845e1e427c6c53b1f1946561729194a3871bd435751c187aa16d277fc2e51dfd3fce7f98e8e8daf1b5c39b47058e0a19527e3d0350ca93e3626a8f8c909713542f9904710953ae675c8fc7064546fe1f99152a37b15d42378558a37715e420f8536a373107c32151b7a31630da8dacfd3145946ce75988be9fff05d47ff51b183b2228a8b9c17522e546be0d181a5005604528d6c0e90f2546ae7f8846681c7462c071516f89a23dda071c61901c52ebe2a48bae8e4f1a2437c40e38c26038c3938aa49eb33fc4060809d06111c9e617830d1d9231148b78c43181214f45f28b7d09a23d6439382450b1239ec0ec8367122546a668c88129f7f0d9c7df51a786ca3efa23ec4bb08f9469612285c0a347142c33140e3863e038a3a4c72b0e9146868c8802f805e069a8cfc2e50ca1461e1fe85c09ef714243314c77897611ea071d18b01c5211e2fb8e4c81c72a940718c449087108c233467b84b2177a1ebc3611d85038e30c8f7b185e461c29e80e281db099c23240e3885a28b45f28843108e402c804866901d2038c07686e90ea2244c190871b044e08a428b83d507ae01742e0867b0b2e184c3488c3d188601442f58c76a33b)) (q (ReplayFast.packedGroup 6 0x4c963018662a647129c1648eda9dcf0b44773532184420a7a260c4c10c851b0e02080b9013d0bae1e282ea8a9f1b0c2a7531f872619c4315876ea30b4614688843b1c71461621784351a3923ce47988e991d246142a685471205222644388890a7a224a98ec32f1d7a00c408852998a8a152c6075273970614f45b74d25985e14f460447219e3a1c8494c418983123492772c1b3050136366e98cef027e36326b6c13f028605146b64d85814a3b926c0d27124e534ae5d383509a5304bc29949379a5234ac49e80e9126d34ae07280e7139d34a644e887d01d62252693cd271b01121e6948d85090e34aa694c489090634a298dcc590a7e30a298cc613081d4c5e01a840ea62b00cc08b417982f243da937c62924dd266e1bc81c106e52236446899b01d2255a6eccd951bb2370a989c0d902f94c462228e3ea61f07c47cc530d84be3b0a985c25f04fd4c260369144a60f089c82a4f4589a216226aec06d01d606626aac4231e8932b66aa8cad05460a9c6ae530587aa3cc2981c3f91e614c061c58f24a5ff089c15e52fd80da123a829d053040d4bee32f85c0a5f3097c2ef92f78cbe0d3a95fc59f257d0c7600b801506394bd611e9210a5e703cc0928160a5e3005428792a98ab64aa42aa52efa5de0a348be52ef803205ec8b852ed8ae219ba975c0e106451b5e15886d70b694ba605b8fe8a247179c4965041a40a2ad42f58ab89d033a043374fb1891e41042db4f4b9f6216da178c2f12245246e476891a9b3307dc2c7449b845e3662057c46508ce02bc24d8f4aa5cf3d4c39f52e58af23cba3e7cc1f0f9e313a971c54125c52ea65de87cf17514b8e2a38c0ea5c3248c96fc5eb124d3046608854b120d4b76461822f12514b6e29e854512354b664d080e912b94b5e29e8545123d4b5660f8c2b0bca3092969c1ef232d492e1b0924aa5a317ac2f8929ea59f17ac2f88c18a59b30742f38c22a597270c2f289c8a5930bd412d827e815f02d405784669c3738246d2833b1c354b1e1b19096a58b06f43c752c386e2019c8ae52c183da006295dc38b1ec54ade1c483b4a26f156c8748554a04b0e8c3109024a1cf08bc72c48ed91da183c48e48eda576247c95b891911ee439c48183e3258223b427a84070be644da960c91d257b167c21192bea26f133c71d50e78a024aec48f92b712321b2c290892125820fa41fd91371172486c87380f90a4544de1ea913725794b0695b85210a4600cc20583c121e6243a95fc6370bb54af695e88a09de7002477952bd8c22247295dc60b12394ae61138e58a56f183448e523fa47e0062929c4c324a53f1e7e385b6a56b15ec33952b384f209ec02e836a9abf070c6af52b18c6e1772957c5f1136d4ab6280923d825214d2011c023247912a62808f970a4200cc2544f898a023e220c6cf97006614820c4d2ad031a06222abc0cd01a2155a795c35b1e554ab60c78188a11b190c26186729b5f097c13c4da3a4a219ca6a1c3df0b5d34fe2c680bf0b1d06266a181891a7d06360c68dae9b371eec32a4cf9a11a051409d8da299c7338c0a2813b1b35338e671813d19f13c8e0f6810e8953032c7914417877e12a420b52ab80da22aa953c007254d4aa60e1817ca54f005420552a5802e005418e83c49d13009474452a3804a0452950c0b704114a7e6248c190a7a31821e8c3d10ab6155c2e083c318ed4a7625784a70b054a6e2f585d0868300ec01e8340a533179c2e8529788e6156a94ac5630aad1a661c281950d320ed2949c1fd1ff54a460948162a51f041419b4f0f806a3c3c127528d83de478a945c035049d458e2b89162a51318c41ce52878bc2097404f5285a43600640788330a507017442152818b42109c2ef527f8be23fd293ec1050a4949ee0858ebca4f306fc29c43d18cba155c2ad83d118ed49de3308532a4eb042c7d75271a4e2228429e889ca4e7289451d853f115549c62a58545143940d681a85aea4df167c2ee526d9c9e1482935c4770aa949a62868534a4cf0d6475e526586b23caa7a1c5711e850a4e149828b01c53c0e01c8f02882b12a41df8414a2430dec8cc4ef1808e01142f0420f8396057a026c4ad041e0132760c54b24b120e61ea84c708c11d362a38ef11d811bce29e91208dbb0da40b146cb90721b1e02380430a1215c429c4135826e04d4679404f8d96013a129c20f0d8e094a00fc0a3003d09560e2874c809b172c36e8254803b111c00e804c85ff009c75d42f185fe0bc404f46a380663a4c08846278d461bcc31352638c8219c292ad2551ff53d1e7a386748f771eec3a152618066102292ec3110661495692e925512c549762b386730cde0b743f2926103cd49562b38673037619bc16e92550fca497446381fb013e498625b858ca4bb061c099925d040149562b392550ce5497e33882d709d60ddc06c817ea4bb02fc2c6525b83fe49427b2cf650ccd4966072900a9ea718cc7a9525788de155292ac3891595494e1688feaa4a30e3c1c6809ea49f07fc1dc524d8ac61642925c05d0252058264ccc991756151c6094d7d9afa341409b8da2a15f1da48575249825a428a923c12d0a6a48ac2995245825a0d4a921c35104ca0d5a920c12306a518c617a86310cb548fe5d3883aa47b02bc040523b8b3a08e412b8315044948e60fb81a8a46f15542ad856f0386027a91ac12702c5) (ReplayFast.packedGroup 6 0x23940eb88909e5b3db47a085329e4f26ec55c8c1d201a319a75dc5090ae24bb48788f711e8214e4827863709713a3631592ec9d1329845948b3d12da1fb45a54e838cc24c8265fcb9d197d38fe2bc8fdc8693197c2ee83490ce1040e0798103003138ce2cf935c9b0b02fc9b24d17848a499a68ac0cb266511c623892f09a1706b46c241bd837a3c9a63ac4ef03f52b161b392f49587053c7444abd86be4aea0d0c59f256101fe0d0807e836f066c0db4ab78a020632557c39524bd0bfe02082fe9533142491b40d7862e035a064c4a7239900ee01d80c884ab1b1412a41f583ea3cb23aac0070ea915de2bb90d495170c548934a7f9dca09fa53ac0311d75275e087811300663ee24acc959230a10fc21b84311a1d25664ac89d70896110c68a49d79c66114468549599a2e38d245fc10901ee43923ecd0591e363b1a3ebc7d703a607644bd47d79d06238a3eac3e30a7a427a230c1051f2d0b762a584ff1d890b1e004824300ae3cac9aa827a85531f5c562801d15860aa49728613156e17d42f38a7f157a108c82c862d0af6472c94342a985522b149b38aaf26fa29d4163837b05ba29fc2a3906485bb2b149b38aaf05ba2a6429e82c706f60aa49be936885bb3c4c9c142c785ba19ca154c2c7156e4df453a9367155e075c4ac801d15862b143ea8a7f0552179c55e90590c5a3b1c30b80e320c6108c9a242a9a6ce2abc2308a99058e2adc154937d14ea075c4ac8ac5213e0f8c7468a8a8fab118454c82c7156e0aa456285f526f511869be8a7526ce2abc0eb895903b246ca1d3c72f20990b762b88aa4858f00743098ac285534df453a9367155e075c4ac81d9117e2b1429e91dc803b275c5629367155e4dd454c853d154a298c7fb80df1c7e329c9be8a7526ce2abc4eb8ac526ea2a6429e866526d62af47fb8a630eb21cac55280df1c7e3d1454587510e36145c2c482dd12b2039c45f84d514fe13642c287d50fb200720adc2e30c4a194200ec4c707aa19943ad86fd0eae1ce40ad846118ea104c00e929b0b9a1a3c163864b05520e9a9b5cac513ae4d9c5579375153214f47fb8a630cca1d643958aa501be38fc7a28a8b0ea21c6c28b858905ba256407388bf0b864de46548c7502b7056c6604e3fa6fa29d49b38aaf0396075c842895893af2b149b38aaf26ea2a6429e864526fa29d471f936b13ae2a2c17284d114c6038c4ac90cd83ae43329bad37527072a949c0c57121e612e47b853758a022b149b38aaf1e26148453f854726e93a3616e8a628aa319843c785511d194dfe1af8ed6a37319cc7f78531071a46e29becaa5269a298a797c5751e5d4dee82287b4a6f3111c53f8049157a131c1ea842308c54dde0738518a6eb0f541ff8ab70bea427a9b5cac30be24daa9b9c10307f614929b8c21d04f53f0e7e18f90990f45341898393190d4d9e2b393669fc73f8c3334e3f958617c471f4e7784be39da9b7c4230a0214c29b6c0e71fed4dae30c8ab6a6d3419453a53678ce61f5c69f858f0b1a19bc9b2c4b7054d38fe30d8ab69a2f345c71f53639a7e13e42c65361a6aa392c1b9535f81d6064a2b9c573013e15dc6d145738aea3c7a0b7c57302dd4d7631b86090c22018a8c0d1810b1d4d6e29a80cb1e414d6614a8224a6af09dc9aac2d904c53b5e9118672878f14047cb85210066102c1e383c10a6214d40e38ed720ad4d4e07e8f9aa6a30e24911878ea69f07e49a4534d8ae21e3a3c1c5710f0540ae310864b20553e3e2b885091f1d40ae8158676a69708bc7e04149807600e40a447bb8f76193a9a4c30107794d1e6ad85a91d3e002408753459e3617829a1d251256a3d4a9a0c56b267f18fc3374fe58a6614c40968fe4a4470edc1da92530ce1060e023922282fb05f40c181c30aa9343668784851a19369e6978da6a67b002400981109e370b6478d533b802e463430c840ca673041c07a90e4a66f00cc7844907865a3f5a446c88d120e039c07588bc920f241c0728a96a66b02c404147618ec219ca999c1511daa4ad4098402d806200b40d353318376081c047839ca39f095c7614db581a236d28acc5650b2612cc29b50ab843a0062853c0cd02fd06de06681b702fd01fe058802b00fd2e765ce915917cd0b1616290a7215617d42f78c5ea157429c63385ab214e473a2dbc5b70bea42aa997c36724214cb67b985c0a65713443274249820e092297dc10726514b6e3158670a4cf4bec7645003a0061702907c4010a4d461e2cb9186a27b4994018926686bb0c2c1ae8101066544d617d827aa0c7108c6914fed8b42109c2ed4e13884641ea6bec23d1e550926124932883f707ec2c94d6f9e4a0e6c2b390629ac315ec9074d5b802a002c0874d539aa6039c074895a9aa7267c0728a9a99cb33944ca80e51521339607380e912a1304696d8c10854b0a946b08d530546356a66dc9c901ca2b1a0a1cd7d19b635bc0a18ce499b704fc09c8cda91ef23d447b853d11fd345e8c284471a2d37f60608e6e9b1b33e46c64df98a0244f25e2c3f30a510f4630683d08b6f17d42db4765821a444c994470d8c1e0b7630e80e2852f06dc14b9221019a44d2154c4a5036a1c32153c2dd1fd90a961528e13054e37f2152c2a9054a37e2162c2c50eca2f145eb5329861a0cd2000c03900013f3e2208fce9dcf030477353278bae198a2eac5d50cc5)))) (q (q (q (ReplayFast.packedGroup 6 0x1fae3ee887b10d21e4443947e9800a06f41b3820f001e36a43d48617049d1ea60de8367044e1f1430987a88f8b011c020902c8f53011c0228833106a1f0477185eb20f620b2107c1bd008a01043d4820f0ff209ea107c7e90f52083c0de80430082003400283670f8a045c0af47c5837a0d9c021804102be037c3f587c50fba21a419186e50e6616bc42683d51f711f1633387510e5e1b8419187cd0b5e0f547dc87c48fd7037c0238045008209ec23382df098e1fac432887b0bce21bc98888748fd7011c02287eb06461b9434486530c4217846e58869213b17ac42d4dcb8be2179443947eb8fba17c43e647e98f52083c0de81cb02b21fa47d785231f3e14a41ea8661012600340bf882f109a1fec02280410fd609ec16f83ab0dee1d4c6e5886f0be2216a6e5c5eb1e3a21923f5c7fb1eca199c1bd87510e5e1fac6e55053a1c221923f5d0e106ea1faa6e5c5af10b520be32e90ca8fd3072c3d48da9037a01140208833106a1fa42f8827b10521fe630d90d28fd320d43fd86670eb61bf41d587f90c2220ba3d4c20f212206f4006800506ce045c829420f9d66083c3d482fd1b951ea61078da9106a4c3c0de87a906ce1f04840882d0fd2038c30690b91051083e9c790b51b52025c0458047008601049c8909d041e03fc8df815f03e213ec233420f8f8220cc10786670be2186c414420f8ff6010c02087510eb61b8437e83230756037c1075391837a434c6e547a98f4637c43d447f98ff21e8a9c7cda9106a37c4426531983e23fea273c04700820044002846708ca139c98c4da99b524e2241cc5eb008e010487088391b3536a602380430a6e157402180410ace1b2c29e86f30cd2072c3a88da902bd414e049808b008e010c020905302bd42761b381bc8eef13b4849472386f61c8a363c24504f906f60de86c7213a4e3c9c886cb0d8e4e0c049808b008e010c02085370eee10442ae81cb040e037c07e87c106461b9c3958467098e161a9c8c0930116010c020841102c603fc103538f8082010c9c1816303e2011c02180410a6e154c233538d86f63c929c5c5bf081d1dde021804102c51b1e0de804300824e2c06f81610d8e1dda9c5d389270f3f7c7a785670d9506f60de9386a7131b1c42641bd811604cc9c1804700823f7c0de8466a70f010c0208d8ca70b042c293866106614e0e68c88178d8e202a403c807102e2022706c047008a3832862c53d218a45da9a7c5671fbd4c46023804523d7167c31b85e29f77148c0ac858e8ff71b1c3fd4e838bca16ba039c1f300e500be019802e9ca3140c7284da786060b12598cbc30be6316a3b6d2511dad14961b4934e882301049c142d585aa3a0a17fc10506ca0bfc3b6841085ff3eec330810505fe14922dbc5b7160e134458945b7899a135459042ff86ca041481881051f4a00d41b28fbb0622198498885b705fe3eec188866106ca3aac1e183f11d664aa459945b7820a3e9401a83d516620d947558fbb044e0c4433093110b6e27d43fb8da700322c548f58eb3164625c4266806d1f62428c3058b548b6f04147d2803506ca3aac7dd83110cc24c442db82ff07d23ebc58542ff80320bfc9c1c04302c116de1ea82270a8e16da598c3651d5604147d78b30a68719842924da7a6e64a141f48da6a6230c3c7dd515ba2b620fa93ed2f10a6948fe1cd92b4a2774d0c9288670a1630e4c96d50ab857a184410d50a396ae17cc58a4e7da276319473e8c6e9c87428c22c802900820f0485885011c8603cc85550a388b200a41e0805f012210ac2eb82592582390e7cb90b0886710cc988442f9c7a390c2178e449b8714d485186611b57468c91f4da79c9e49f2699c6630a2314446994cb19e16142c6584d338a1e0062697cd2f1b4e34cc2448daa8b9737bc6f085cb1b854df60e989709bdb04fc6f65313827e37021b6c1c106da4c4a27ec08d013613f29bdc38906e543f687e8f70a39b473473a52c18082009496053798a1214ca9bac2c51c5d4dae2d284770c1108460518210a6d3354c44880eb11814d9e5238a4b0bca290a9b2c1c50261494e33892530ce5488e06084fc86b341441c5835924454d7e1ad8ebca6bb1984282850723ce21aa38ec3e30e3a40626a1c5e91a854d162b18672a667141c08753218b4e089297ac1c303014ac628092b0a5e30f0471f842aa563148495692b11f114b662688654a57704a41b08350a5630f04915529b8a023e5c956810307821482353c6730e561574898421f8a023e5c798937307d21a9c0818ba7043e3b0a943c1bb2569499e5d380190b4e415a852c5f5214a44123f9c5f70fe5220652d924b1101497e2b386731ff648de0dd876099af04f466b51dd9e920af2353d21720ae043c3538ba6a39b48ac85146a787824ab22a7c54f0d4d3b665d38ed8846b08d411f80189db33b646954ce599ca240407588b69b9319cc79a8d851ff5371607585fb26bd35ee6bd92d901ce039454e4d7b921a224c07588c28f7717ac3dd4cdb99b624d2326c65f0bb919266bd81351b29191e3238dc50c9237a2323c64d0c8e3722707c5451c1d46ce555895503ae29c2440d1b312d203a444051b381d603944655185855225bc0758b2a9e5b14242b88f2ca1ab2ca48a4896ca09b15c4878867303821d827eec1d71ec90bee17782fb013d3d063eb8b851362074448e491f923e) (ReplayFast.packedGroup 6 0x183c306861116262c3c4f285f105ca366c26385b7249a2c32045c5630b1d01c60828fae808f16243a48e4c808b00142898f87051a1442021c6370cdd010691981a880230fb4290400f800a041c90e400d9a1a333a002d091000a1dec9c1400580e200141079091001a003c08a8363008a0104363400f80e2024c15d82f9011600140078011010206a2008c00f0272024c24f81a8801f04e484880710576011c0228043002200141d983b106aa003c24e83370662488420790f90c1e1fdc04b87e4801f01c415d8045076604e4020800f0b7e09f2007c07105760ecc17c804500820014007873482731dd49c140978576011402184e71c35024e038820f0086010409c8363012e024c3c0409780e204e415d8303041e025c023804102861c543b3934f0d96104411382450ef2438c3b98f1323551d9e10780710272050c15d83030efe011c02087710822089c12287790f861dcc79890b70e611046107807102720d8c0238043001a001419b908f0221050e038813906c6010c02080939b1a083c049808b269e080a09cc76b000a0034107810f01160aec03882f900fa04e43c087950fba039463c806d1046385c0a183b3203a1b2c0e98c8c8287010c02081428273424409c820f0ee61d9c9c34139800a0034107810f1f2e0aec0388005001a083c087804300821d9c0a18411076604e23b5c005001a083c08782bb00e20be43db876b082215147cb87a28e3b17c48734715841e0aec03883030efe0d8c02280410be209f41228778882301c4021804102860ecc66e420fa71201c4023804100220014208877706ca0bfc10786cb0ef61c7420690af0e291dee023804108ce119424c920a8eef104415d8071008a0104002800f05f20da439ac24f04f9104615d873500e2011c022804300820034002830306d21b7420883b103de045c1aa87c520f634648d487e1101e17ac70d473580e2011402083650d8d139e122807106061cd4273909d0e6b179c2f8886e8e2b0aec038804500820c0c13e8813044e091493f880c8d1b0d940fe83b689cf01c4181824510c90aee15d8071008a01041b4827e85774e0c38a868d0082011413d82bb2122025c045908709ce13ea15dc04700821194022827b00220014272938b008e0104232804504f60034002800f07f24a2c15d873500e2024c0fb8d990ac61e1482f4735821e3e5a38ec5470a7a202238ac071008a01041b1827e8d1b424c9c146578e5a4cac2e5c55d0c4219ba2c5c10b268621aa17ec11f036a1a320f0c60b01c5077e2a280e70e39021e0f0808703bd0ac603682b0841f01c4021804103fa058a09ccd6d19ae04e2104c30d26f506f60858526812b08f44354071808e011402188190b96083c038877b10e602542a282fc812b082404a81cb1ff502561048d19101e010402384670b16011c02081bd1a32203c232886f00e21dec04a808b008a010c0068deb19ba372c42d83f9120e09ec30d8308841321cc02080471a32203c233846510de01c43bd87fb012e024c04586cb041213ec0ec854b07ea37ac6e5885a8b97083c0388d190ff6024c045804700860104840880f0ef621cc2338777098e1b2c10481d90a96339c2c48f7905fb4244416420f8e2a083c0388d190ff602540458043008220543c0886905fa172c0ec86cb0eee0c244028ce285fb010402381bd1a32205423384c708ca0f542e18071008a0bf413d823d06d641fc3fb42fd85be0bf443d8dcb206a19522e5c041008e346440a846700e20254049808b008a1cd413d83090cae1ddc10485cb19561714651473590d21edc0208047037a346440a8467098e11941ea80710f021fec049808b001e089c945832d0b6a1cd439b872b0dfa1abc43d87770d9608242c48139808601046b68ce10272336238ac20f012e022c02380410e2a119423383f50efa433c27d477d8e2a011c020846507f2083c3bb809300e2022c10486cb0ff6011c0228781106a076429f87c08e2b385c107cd190e2a1df4107880c8efb1fec38a87a90f3617ac33387570d121d4438d80970116011c020846508ce131c726877d0f2e1e741f984fb23ee193a3cec047008211941ea84671052482c272879c8f2f1c543d4879b0ff617ac33387570d1201040238467098e39343be8047008211941fc87fb0bd6199c3ab868908ce131c72680950116011430d83090f4609ec2a28227048a41543cb477d80e21dac308877c8f531c5468c87a90eea184c40647a98e2a01c402380410f5245fc3bc84670eee0fe426386cb218a1dca3d4c0710ff6024c045804721361ddc36582090a9607643d48cf68f8337043d4cddf0b9237aa3cec54500e2024c045804300821b2c1048ce70fe91e6e68c80970116011c020881310ca119423383f509f621242af8fde8e2b346402380410e2a47fc3cd846510251e6e2d587750f36438430a88068f3734647dc880a8eeb011c02084648e2b3c743a8872f008a010438a822721063c743ab86890bce01c45e788390c4245fc706854521221e6a107c60d0f3901c668c8817041e089c6d481bd06ce1ea43f48071105220d43e088330be23b8a038c7e9008e083c0de804108ca0fcc045809708ce13ec11383671b521ea41ea87cd105e3ac4778804521f202549888fbb0cc619b43ba80710fe11f363f587f920a63f9c2f58ee30f991fe64378fe710b5)) (q (ReplayFast.packedGroup 6 0x42c9af46c384f21b0c13e43078ada0c1c92788688f9b1f344424cb18712185c75392c302fe0c6c9bd4879a67a0cd2183c30710f132ae1c49151141b4b94506487985ee21a443c4ca387120d94589429786d22c420bcc38906c60a5c95b916902f20c04101474b86021d2a64bc06702fe0c6c8ae4bd5852e2f4e2b1878e852f0e2487b8209061a0d8c95b91691f7a0bcc14b4835a0b215b441a40b38166020a002c00520dd1ae600286b8979f00146e1476d800a1db25e6c0051a6514460028510978f00146e44bb9800a36aa5dac00519612ece002915a9763001494d421f800a087a5d3c00524cd29d60028a74974700149ae4ba1800a494a11ac00504690bee00282fa820700140814b5d800a3b6245fc005117d2d660028d84962b00147e14573800a15ca589c0051dad2c4600293508e33001438c4b0f800a4cb2585c0051b692c26002905c960f00148724af5800a47d254cc0052671295e0028fe4941b001489d42eb800a0baa505c0051dcd0a9e00282a693cb001469542f1800a0bc24c3c00525dd26060029226920f00147b9483f800a20fa3a5c0050e9523ae0028da291630014936487b800a45f243ac00525cd21ce002925090df001492d4699800a1a62435c005250921a60028f5290cb001473c485b800a3c620f1c00503c5215e0028a98909b00146f94849800a35e2422c0051c210e1600283849073001490a4835800a3d5a419c005243520be0029182892b001424a482d800a3d52414c005174d208e002920c903300148fc4817800a479a40ac00522d5204e002913e901f001481d480d800a4122405c0051fd50b3e00282ce901300147a641e7800a079a403c0051d3120160028f688ff700147824787800a1e1a3fcc0051e291fde0028f168feb001478847f1800a3c1a17bc00505ed1fae0028e62813f001404f47e9800a394a00cc00500311f960028e4e8fc3089c2db41fb800a4b942b38f2522aa0e5c7aa81fb013d1f760eb86ae8f9b03ac07388b08f8b16948d145138ac6144a3e0c31307263e4a3dbc30d06ce3ef23d4c73f0ace3cd425b93628f4718743cec60f23e51e6e1f189808f2f0014339839b10ad036e06d85588f2b059c8784781800a4d046d1477f8ae241423bec22701be3e523bdc5450e691de61c5905106be4be42978e768eef00141c5937e8eeb0d8c3b3c2f9047a1d9a3b9c56b0f711dc6113932e8ed7097c0d04359800a0d623b3d03105021d260ab83bc8e6b3eac3da4715a57e068437cce691c651bde03681968ddb47dc8cf46db800a05d47ff847722e11b2e04290370056149a303c0eb1fed16de1b38e7a8823395480c424b80da322a124c1f1210904e67fb8227022b037c9944093882204e42db8bd5012616fc64c4093812616dc5ea8411175619a43a8871b0a2e04543098bc6822b18548834093827216dc2088bab0d9604542cb8093231614243318987061a0aa40758606822b16dc5e98bd508222eac08a8b5b0272024c5e68c970bd61d647fb872b01be09242ae8563177e44c42c2898703964212124c5b717aa10445d58bd3179a17ac7fb80df02721b2c049918b0a12261c07582a9061a092c12488448d972f540498bc71cfa3fd43328ff7044e1d4406f93291f560aa45d1906701d6282c03d89868b6f04e4284857121e616dc2aa46bd800a144493580188a271af42ff85128d8f1944331441188223ebc09c4651800a1b6a208c1390822024a303c2a920162f52208c0050ae23cec7b885030a4243cc01983c3082116fe00285631b9212c22dbc0431f69104689f8fb484930454208824916b9139e078835488231044124c24901260c3409c84e71cf60cd476a83b289cf0014049830d0272089c12282370486083c6998511002a05ec2cf929706f24a54162840b0c0e13d46658e59198a331c2418ba0882309245eb841105ca18445064411812609245eb830d06f60e8c37c86890822188431b86510c1a0b12208cbd7027212c45e18f7b0b32167c162865509a2183c5d243b38ae24de2124cbd307662f541bd811516b6024c1c98ad5027212c420888f10ae20922258c5630cdd10465df8093061a3efc1b389871d56075c64c8f6687672f4c049839315aa04545ad830d06f604e4336824911e20d9c19782451cfa330a124c09307660e8c1d282e503a2282c4c3824900890ece37b86ed067e046c9bc4355800a4802107c005046e479c2d28d3282732edc1078bbb02722edc5dd85f10c1a2eca15dc3950c7a19c2107c60b1771050e2b38042827304545ac8bb70cce1d6c37e81430c4219c41bd83a305ca04e20a1c6670eae1a2408a8b59176e467c09cc611140d045600280930712045409c85630ada15ac5db8bbb0ce24b6c31086370c7a2ee45da809f0bd63f8c0ff84b08273001409c8bbb176e2ec408a855d01260e2433892db0c4218dc261863d17722ed42f58fe30cce0b7c3ac83b90e56072c9438585013e152c0fc88ea827315c408ac78f0125025e7b681bf209d024e58a8b1116163a345858b131e5a2c44049860d161d024e0498a57162217c4873861113c9024e585809315ea2c443068b0f0be2025c33292751ae2158c6cc409796221834587860f160e1d443978fc10b5e406411383d50b162c22049cb11162a024c305860d0c222c4c58789e50be21ffc357409383962c2c58a8b110c16) (ReplayFast.packedGroup 6 0x8dc3c380e31ee316945dc4f699232241629e89049eaf0fa441c4f55871645b40c84f538a0214e27a6d0eb09763c62791d3471e4505be284816e9e33140c89b4f05813e07fc2c84e519d22038c7284ef98a06198a6e9c7e513012f461fd8469004a14a2270c4e109e2027a474c10d1e09193632685230a420fb4081464d8a0a1f9408184010a5100d612f8191069200d493782a88693097c185835b0c5a41645e885e0806b06448eb8349063e3be40c88dd304be23a478c864d0bc200d45e88615078d3c663168190869306446e98ef9063e097c31690591d8e0e6c1cc92e501260d242f08bd10c2a1c6404f85f5078e196c05a80bb017e09ec80592310f1134a655b840b1e6100d612f85e10852177432e92810a6634a40968719160e00d47d0810914ea2b0c13d4f178cb6399413d4f1194ea149a01ac035231d3be60c8862d20c5374e12f83d70c5a19320f3c1e71f31348e31784210bc11a1e28186868323064469182c51ba6179c2f88ef91cce308a77cc5e70be239b44968545202248141ad8cc09cdb04a41b0805d1e4a159c39f91bb252231d41534dd39a46064416287770bce17c46298b951cda308c405892d0a96076477c89c1040a49646e9835b24093be67cb80df0216402c902480b8a020d8402e92ad1d663e2497993732522107c20d801919a6202c12b827e9cdb17c42f38b9518a63be44e081d70fda48141ad8eb11cd30d6c094805d06ba39b4734841b179d3be62f885e7187e462c5a74d6187d20062691cd23032217d40494d239cba197412f842321f2418c9248d230c82358457a809f00ae3be423280c11e213c563308829192b0fec7ba4191992a064479283931691325664a81910bd616fc61a4bc78ace2f1a64ac5f7012606442118f250ace325429b834d0bbd3c4601a827a9e0f157c7ea4e6d86c20174734835d1cda006407890389e0b03e400c4ee787d2040a5dec3172481087e8088c1c8323087c0c88c4d177a17ac624825f1dce2aac72e8e990cbe303c1eb901112313aae1c990b28323087c0c88eab06164d7c795878718723bc68358f4284c309842ef4ee7a6be3cac12f92810f0d3b5e26182f09d57064455c8eab058a3b5c493854b201e400460e4ed78322087c76b853d1d66307276bc1911dae087a76cc05d01fe4b4a76bceb324963e7460e4eab83221dac63142938c8218fc04f4191843e0a4c0c885eb26be35f47958787021623bc51e8c1106b2248c5c581d914170b946ab48ef84be4a02149c77705251a1e889876285270a4c87782931d562bfc10f85f711de024c691876b04be0a4c505837b07360e6404f8a6300b64154113827b05be1a1a505c21f0bee23bc3b5829314c617dc0498d2304be397421190630cba197c3208d6106ae027c096805b160e4c1c13d8a0b1df13aae2fb80931a46097c1b0805d2616484c16792908527087c2f58293072642cc61a4293843e0c4c2fb825f01261dac691914b229a05b48f2829291df14f4477854b120a3a667298e5c8527038c1498171046a027c73cc05b2269394e45f8f96997707647b3421f9ca6087c6268bbd0bd6312473c8aab0bd6312474c8361123232ec94c8501084612a429a4cbb935a496448c421f9976394c10f835b1afa39ec121823706b226ec5c781d71d563ac61028c9e9d570c4c7558c1d0de6157465c914b190e01945e6421f997626ec55c8ed71ca632ec4dd8ed9058a2ae44dd8eb1043e393a76cced9157239e61ad8e789db33a6476bc3611d633b04493476f87261dbc6434cbb997617ac4db876b137132ee72985eb1d620d6c6be8e7906b228f45c581d705ca327c65d8cd31cd53ac672985eb1d622ad476c83611dad3b663e08ed79d82248a758ceb106c21dac1548ec112493ac67298e998726440a73cce7b048635f4189825f06a61d541aa8b070796177a73bcc4d0bd63122729ce53168d348e210863f1a4539b602e835d1cd2048c00c4e6984ae08dc13e435d84860d72731c82917712ef65de85f7189938467088c189cbb097c8174e5584be167c8174e5396921dac8774e4f937630743f68ab89c232ad43f689b69b970d8c910830d1d1608dc1218dcb161638cc57a8a990b3e03e40788e109c672c2c3314e1b8a162bd270bc1ff269138461868e8b06c6090c74892211c1b03340884df383a63d126efc369203d372e18683631f7937262a2936c9b870c8c1544dc18b3e415a6dad11b1f2d36ae181865b0c2a1cf26d4c50123023e5a6d1c1bf0a65361607586d8962b07dc58a8d9883c3185c0f047298216182c30b80e30c2a1ca42808527254e339c8d04d7986d23d8a6b8c80905792f56846867082f32f540bc4d6d8a4a1db2699c50115e92f2e3f28522978f2f1c33748ef979623bc5de4d2b8aae275a3b7c20f0edd334e0478e6c99a318dc33b42018122026c100419b871207cc0f28f9703361e3c1bb86b90ce10ae62bc809e85670e2415c82b30f0a06741bb4ba187622e82241c0c310e500360068cd3090612246684d198c8619d2686cd93030a33de2b68672834f15e499f40418082069a2fccf430bf24bb2673cd93256a0612671cd9307711ca60858f4325da12f439448238ad615b41c6882299c3194440a866299bb042c9104095861a025266cd2a50815335e3008676999f096483c4cc79cba3b3c33b4cc584fa09e405c805e910b))) (q (q (ReplayFast.packedGroup 6 0x15c464b41fb83f617dc5a9495783f617d42fb8c628883487c68184411c41190e0818f9683f7185c30991d70c8607ec124803501c618b43ec8e530bb9190e8eb86428e534964492464383f617d4763837b09c6151c62544e3a0121bf45c68c4b1d6a26e20fdc1fb09c63df427182490e5207ea271c1fb04920bfc4ab83030da20d8c0f581ff0c86027c31784e30cb5255e12482ff0da239fc3168daa83f717d44ab854d173a2d1c0fd8924973b151c2fa8c4a92af17d412482a920161eb606f8faf186d09263d6861b04922eac12489570bee309a124c249012527960738c78849309243d682450f5a15045ce42498126255c2fb89e5055215042fb8957201e3dfc06f8c4316a624c412480e2975b089c5d649e5855215044f24bad87aa46725ced19d07aa436a587c2a913cb402c07589c492af184c3d6490796261db4437934890c335e429281a710e51eb673e80930bea18b49768c368c87023c12e91d88b730d9c1868e7b244208dc12180f1160e38ca296cb070bb913062138832881308042c940ed81da41ea1cdc1ed022104be00c8907234500d601a8cf7025e00d41a6c60d0551078e2968356825f00d40979303025e0c7c01a840910c218340f187ad11de0e6c1fe83eb1052190c98384c1025a0d344ab845e8983190c1c98399006a04bc20488610c1a1eb41cd83fd07d620a44f2861b0b72130476792031771279601a86430c1a0e4c5454643806a04bc3d6839b07fa0fac4148643025a241c331852d0ce5190e01a812f0812218430687ad07360ff41f588290c85117e18f8ef720150e6e0978035063e21840f1840911de4c1c22f839b025a0d1c1a68b0f00ae09f2477cc110bd62d121cdc45f07360e6430685c10c3219742608579013e016c42f8ff108d1217e140834504f5130633784c10a71117e306885f0c3219cc5ea852f110a117a42fc60d10be091c921865f1052186420d86731cc221d62b8847c90bf170432f864283c70d84094805d2496058c8dd887507fa0fac4f28b5d059e078c42f9315111b16f490b4875825246ec02e836102c639b423480bf0c3213ea3d6cf25073235ba204c7ad025f00d443a812f0a021024413c40507e220a482b9247120d190e1ab825b17a9102601a8d55025d100e2b8904e87df3d0c30092ec825f00d43068875063e04bc1f78f250e7e4c042b392f107320e4c4138d412116184c32184b7097a3ce46868d410c32186c2c891a104010fbe097887510c20fbc47980350c1a186497890f309ea30bc5ce8cc887df04bc01a812907de091c11c85bd177220a41e08bce87df04a41b08861025e00d4306840908060fbc3c189e507262cda204c129006a183430d85b90eee10248d183c306263d0c59b440986c21024930802902ba09f4140825b1cd51f7e1898b36825f21d409787cd802a1434923412f978e1ddc01a861b0c3221d4309860d11de29cc44685c111e6197491687df1e8604bc3e6900a91df21d401a860d0c26166c8d1850b062623bc545c571166d23be33985310cde0e64260488d806a29cc47747cd81be1f348b280e319cd1f3618f888d0bde17ac3e68bac91df00d42e0887502521f7a43ac0350b2e485c7348501151621d48ce88ef1e2121d61f888749cd300d42cb92170c1a097c8a7861b20f64a043208a730c3246748c684b905323d0c6e9d14b166d2416122890490cb3dec2ce88649aab14844bc85050a0e29ca67bc2451e552dc679c84b91e0d2d1696b8c150a96242a580c7ed138129ce1238239003125e62e0865d0a41255e1fe860d101e241c30d822501c63b3a482c5c12006166c2ce88e8910b023c04e84fa90eb165c2028dd290c3184c01a485f80ba0d84140480b801e4d7a3d6cd5500690b2e14c82cb0f591f7e2cd91cc83230e6c67b4035806a064491f88750ace34fa3e8c88b11f201b445144dba06e008c23440358322182c26d8c4b0322182c26d80350bce31423c3c5f50fbd136e26d81911eaa1f443c38617110a48fc972850110163cc438c818d07d21d8c41c825704f63c5c02d88688f0f1e1c3e884db0322182c972885f120a306c492900f05520d6c43047878bce1f4426d81910c1600d4972885f18223084495900f05521e1c5a6485f86c2017496481e325211f4601a80930bea29cc0c844db8fa2255c3e884db0322182c4dc44db8fa23d544bc8b010126136c0c8860b0c8a202c42f4b01832200d4539c5ef0c16317226dc4db0fa2255e0c8860b1895136e3e881910c16136c4dc4861968e0aa46be931e89b725e40c889570bde024c30587d10c8a136c42fc92510be218406349798322182c3e88f551719255e3e88191006a38441ad8d7d263e2d123e8c0350322179c3058c510fa200d42fa80931e26064491f860b27022c040bf914d166d1f460c880351eaa179c7348c1112f217d4322860b14e61f441ad830b16024c723e8c7af117a1f44063895696033a7c90b4a73863e2234805497996e225e43f68a7306b635f498f8b009cd317d404984db03211ac689891211d69136e1b0805d259248fc97284e10e323e0430b82810c2a39a478742ed9f5e3b9c7dc40c78a9619a43ad86fd0eb21cac3a886b503b23b142c48d57074a129405681b505820bb426d869b00da44643588199018e05aa6fbd0f72442059c6fb4905a53224123c3c31306b639ec9108d7d0486) (ReplayFast.packedGroup 6 0x1622278c5f108e906ce05d81b30bd617c42788f3910c24a7a278c1b30be202ec263847509e22aaa2a9c4b5096e19ba278d1770aba1e3c5304475a016204460d4469a32645da0d9c0c3110a02ec0fd803506362d141b4805d05f20a0413f886103650bd60e98f3c82ef089c27140bb82ee399c0bb80bb1e2607ea05dc61b02ee02ec0c4d38108e902ee061817703f600d417a85f108ba1404211938126de14d42a984b5190213ec05a80bb08ca0fec1f484f1024a032c234836b0a9606244d644f1909a006412c90f888d30494065836b0312222a22ec5f10cd21d646258b8d13722fd439581d71e890bd60bb84c703f611742808423270214d464081fb26de154c21185010a6a030c01a82f50cf6119405783fb07d2006409280cb06d606244d9854b1121117606186690eb22e6462b89c50e56431a1fbc42323b619ec1f383f7003204945da4307984e14f462b41778c36030c0fd830702ee137c1cacf2510821cfa0bbc0c302ee0e52183c1fb060e0eb627784231e4a159c39f86930a6d0c1e0fd842321e60c1c0618c42872b0c6c183c5f1060d0c6e0618304860f31e400e4305961e309a0bbc17725a22c042f382d885eb016c22d845d09f63e8425a8ac30a6d0b667278c4c859705940658162858f0a3466741e78af619ba0bbca970bce0566555853d1529030e30b80c28257119c234841d081d037618d850d025605dc06e40c3a5ca07ec16380c30c260564278830500b614047988f9717a20fa4085876326e220e20acc0c303f60b1c3098eb3006a14045068307072a06340ac836b0ec60bd416c827881870b1c73386130185056640c830681874b942d682cb03f6079c1638f13006a056410283ad09e20c1402d84db01850eb601a81fb03ce0b1c16585ad02b20e56280830710320e542808f311f2e0fa407c88e926b6205c10e845904f609f438c83ad0c6905667578159037116b616581fb03ce0b1c789803519624b942d6808f011a13c4182805b0daa3ab45e8841b0a024e047cb8815214e3fca69fc9b103a22e12658c2cb058e079c0fd803525ca16b4047830500b6056436ac36b14fd0566278830500b63c4c26d80c31f2e056436a45ad85960b1c0f381fb0b5a0c1c280803526e61d8c40c82f505b24aca40cc09f1e5218d62bd85328597184c0fd803503ce0b2c78b8f2f058e16b62808f97031a3c8a262d2e5141a02340f9881888eb30dc2f38c3c858f184c1634307a56a21a433842c783f60c1c163445f8a7a2ca2163c1e7058e038c658416f82de15c43b042c783f60b1c183c4ed0ace4b9439f8f251a7e0a9c2c942cb89da0c0c32d86350c660c1a163c5ad03ce117c0fd80351d3a11d4102861525ca3a248aa871909c2027c165805b01860654163808488eb0c341b3805d244239ec0788e91046e0d549b0827f05ea0c1466483970e3221a485384e10aea11d420c84c49d3b079c658ceed16991b5602e92e50daa1c643b0827f1e363a7477246d5a50e48d22d6c1e708be07ec2d68f551962185402e803525ca455474484e10e32196c7c08ead24123c3c20792b300121b52744c397256916b60f382a920aa16b463ccc1b18961fb44dc45ad8bce16b463c4cb183ce3a242f38b4c88bf079c0fd80351e5e0c0c78b8f050cb6117c1c483b9258a1e3c2b88cb088bf3d5422f4f0583f613c4506445f88be298a183c3071e0a07ac2c842cb8596085443c43078cda0c1a7b4c6690ea21c6c28b8c08946b22942a58a349eab30442f38f3883730d9c0dc4a97a15a2a5a79cd2991ed13cbe02e83691e213c5e3688363258e06ec788805d00b6080a788c303050209fc0d982d907693c361b681c102320cc2773ceb30dbf108c280935b1f2d18be6b78243046e358219ec16f0a1205cc89941e7867a1b7c0fd84ed0c62079c317842122151eae40a91f08dbf0cf40fd803501c61b7c3d54e7d8a163c82736c36726a539ae585935a9cd319841888f209adf0cbc19b8107106535860078833066135560e481c50a6d348e2118f0c867b0cf40fd80350dbe35546b090591d8e072431691cb22aa138404f865b04d2348a6b0c0350f5607ea6aad0591d8e072431691cb0f560c348aa8e7b2442027c7488f2f214d1eae31687d90f553436211867b1d1e06fc29a80670a6d06e602e810502ca05840dc820699930c3473d87ef06e51b7e36f81fa90f30c3c43c433d8c260cf41544c9780ba140421192f326e6476c33d8d60867b0cf482c8501192e46d42b88c36992f15c451648358dca1ccc8e08fb88dbf18b4763838f192d0cf6154833d133a0cf40fd80350c5a3b1c82c837b0392325c41a8cc906421b7c60d4cc98dc21bd45b98eb518251b7e1178a20867b0cf415444e386d240a219ec1fb006a0cf43168ec720b20dec0e48c97106a1b7c27190548dbf14f44d844e389c608bc4a3433d83f633248a486df0dd618b4763837b067a09443d54cc983f600d43168ec720b2072464b8835201a14f457448359d8e41640e484ed106a4a2264bc303071a138432d44dba1ea136a4f2c06d13c931e633487510e36145c6104c5d8a9a49620fdc0930bde17dc0fd8c690c2617bc2fa81fb18b9308e3098b529603308c5808c5292af40f4699423b84761f92124cf191f5d07ee04981fb0492255c2cb8501156e3cc41f88bb28387070c64b4bcf848a4cba5cec6710386)) (q (ReplayFast.packedGroup 6 0xeb40498e670c821a4c733864100e227c4581896f11aa2cfc0e884d5008d1a4e280810b0d26149a444c30f11d2483c41948858a02415c89383330b4223a2320c5470a9a23b21d6c3ad06160d6c12f835323ca1026096835481772c4c2ed838f071a19b431f809f03e602ea1d6c3ad0812137c7df865f0cc2108c9418e6d0bb63fbc32087fa8813102407144df89be2cda0c4c4230cf606221d6c3ad1112221226fc4230a12137a444c30d06ce139c00b80150016168420e830d1cf63a445e685db02fe19041cb8cc8910b0c346864861872e357c339484180e218d21d6c3ad1022210242ec36710662212420c07112de2cac6e488d490230d9c38cc07119851a4e1ea845c8a0f0d8c33085070a0a0d5231ac2051e8232a21d6c461075a1b7a2c9c3fb07d223a45e5451793e2322c4b7806d163d1176038866b0ea21cbc2d78b46875b0c2c12f835b069e418c336936e85e319c42bc8872856b07dc91c80cd034907ee5a785e7169106e621181b882cb096422e4045a10a3e8c0e580770b0a157402241158f0a0e2494381a724c60bc2061c1cb0f0902ee3378b13077a18fc180887280e304542f880c302ca30dc0fd8df100e202ea0fdc115018642f44208165818604542f88c37168e42f460d8165189614f40fd89250d26038c562801d201619a406f8759210a01ec39581cb1e8a2fd20fdcc4b0a7a19a440887510e36146406f80e7265226e411e80e283734d6c32e850b16164b0438c41899cd20d8c7458331048639aa0bbc6af1285030e0fd9303018607ec0b2818902ee0aa40dc87fd1a4906e682a8669044e1d448ce861b0e360f540718517165506260fd80c302a70ad412283350312165c70982591c65030e08a85eb02ca030c0bb81531699030e0fd80c3022a17ac0b2824d056a217430c8ec911de19a43ac8c5112562fec5c9872b22dd0596061840903f50456430811482a7186c0714115822a164c05d8153022a07ec01a805d06ce0eb408282ff0372059404780bd14fd0eb605d8115075a030c1b381fb00ba03b40a986d5006a4b3429e863502f2075c6ab82df14fe334c64f4635818602ec31a8114910b21ac0098354875b07ec08a824d0175054e08a8153263202ea0a9c11503f6054c0f88e6c82a70454349811503f6030c1ca83ad083e46ec23381531ed5093612282b506ce0cba11dc10b0b16149c126823a822b0454430c0c3109b310c8c58b52902340441544409875a3cd215ac65f061e0c4440791a482930ad47e44115909a030c0a481fb0176217408a88110ace0e541d68408822b07ec05d8149022a21761fc8904822b030c0a480bb048a2d1408a80ba902312747648d17267a0c4440746b186c61ca20a4c8110292399c3584179971e179c5ca414982f2030c42686d51032152c0a4484d8d6221060fd80350dbd052633487590d561d4435a81fb085a030c0e9814917323d740634819a246249a0bcc0bb018605e45a94729a682241a358c0c30e52030c40886b1184d204606189c48e531ca42a28c268e53030c4984719806635d208ac0c3022a309a358c0c30cd21d4438d851901ce24c208ac6690ea21c6c5a981150a31139e1b384e724411a4e05d81fb0d26165c1b38189234a21741f588328d2702ec2c985f10b722d1a31acca316a5164e05d85b901862d4a277c24302023e9223ac5671e4a0ebc2c940ed81da17ac957445d851a089217ac6410bb906261239186817705dc05d8f3482ef0aa423a81890bd607ec0bb82f502ee42f40c4417782ee07ec981847482ef07ec23a8f13031217c4625817703f606242f880bb0a964a0c4924177831217c44dc845d02ee1ca45a38369174245a20bbc5f103f641540bb872888eb0aa40c485eb0c6a13bc30c847489df06242f584ef0c6b30844df87ed18a113be2778189017607ec31a86931826384c941884302261f6c1368c8e8d27186c26d853d0a96384c94188431b02222447a826d1ac518d62cb81fb20aa402c3349009044e1d443ac86fd233a461c8c2871b0e560f541f5907d0a2e3da43318c13133a15443588b7289df062485e8475831217c405d81fb08ea4a0c79c41898c6a07ec27783f90186062231ac6350d251b5662685e718a51a4e06186930bce31a2349c0c318c518d606181fb0ffa310a26fc57124f23db205dc0bb1cce137a076c9c10bce26ea05dc0bb09be07ec07685eb217a0bd61fc8fb9187903b626f80c303f603b41fc81899f72310a076c0bb09be07ec78981888177137c0fd8f13018602ec0fd84df05ea17c427883f9233a3e0c7dc80ed0cc2108427d808d1ca22cda278d381186d0bd606182f509bf030c0fd83ad0552137c2f581fb09e230243fe8c2089e3137c2f581fb09e214f461787fd18a113c626f900d09e217ac33487510e3626fc82a8bad0a2d13c627884df818607ec27783ad89be0eb41ca44ef81860c1e183830487ef07f48cb41b39e8e0ee205dc1fb0366137c27780bb10e63c9218dc4df09de21cc3c0856d24c61fa216cc2f91bbd06ce30d81fb03663c4c18d82d901750c6e06181fb03663c4c17ad38118850b662f880c3168e22141c4878f0ff612d47f883b8836707ec0d982f505b217ac2f88f3907ee4a7a16cc0c303f60b645a285e707ee2c0490242f58366131c18d85eb0be211d40fd8aab156a2a544aa83f70f120bd445d45ad83a6) (ReplayFast.packedGroup 6 0x1cac35587570d121ce43a8873511f6207c6008bfb10422fb40ad90470002037c28f40959212309c5ee916f1825013e22e8047009e025222ec50100e219943a886e105520c8c06f852707aa186c03886650ea21cbc2d791b708b90ea627480710cca1d4438786e10e5e238c5cc87b312f64014154804717261d844ff936d16e63cc41ea8e83171a18641fc8b6516b601b41d447618c3601c433287510e5e2e342d783d51e621d823d9c4e911c61ecc3ec8b8d104a011c122811f0fe1209603886650ea21b8415483232022037c408cf9716e51fc60718b028fb30f3c58147b389d22e643d987d90c362e323ecc047172601c433287510e5e3a0c1ea81bd0ec32dcc39a87608f670aa447180710cca1d4437087b3238e2dca3d9c0710cca1d443708db48ec318745b244e98c2e1c643d987d910221fc4309882509d21d845a344e989d23c942b392371ed5209603886650ea21c6c35a8615025620941138e5918364db44924825861a21e49948e8f01be059c28c819303a22422408ce670fe31f643d980710cca1d6c37e87590e563d041d2837b0fe225bc59f919922611fc603886650eb61bf43d986170fb23d041d2837b040a1c640ca90f71d2a06fc6ec47d98c26185c38c8eb70fe21f645a38f6f186d1f661e787d88fe3038c5a380e30fb318543b0c0710ec22caa3d9c0710cca1d4438d88e30f6625ec3ec937716e51f6603886650ea2184c3978071171a1f5e98285ae8f671c643d98b730c2601c45c687350c2a2d923d9c0471726013c0de91ff17191ea646a91c716551dd67d38b468e330dac38c412b825626e23b0c735163d1d1e0388c2f186e1f545f24095837a02541ea8b4721c22d322e8c4d51425173639f8395096e08047b5448fa6d2354c485411f9e4a1cfc2b383950136047a1d4c4cf091d047e25b87611ed607d473d40c9a1e63ed47a1400183b2051c0a585890b0a047c05384a5000217442e6833b01920ea231fce69083620ca31ac4d517d50ae62bd82b88c630f3c56542cd859a098a2f0c61d15ad06f65d181bc809f0914027458ba4aa2ba228fd329163d139e4be81d91365097612e8ebf0f662e0a129c661111108ee18684e6809f20bc11d403d807a094a01cc039009d13de185931c88f70264557434980124cea16ac8451add0b1e0388aeb21ce278a12ec977111607644d641b9951a1abc4e6412b80e2263c39a899c808f011c30e804703720d9c7de90310f6e04ac17c8b13077a0b5403f90328257011c0dc861b06ce3ef4330903102021edc11e928f1afa0b1c412805d2052108c691812b04ba1fc429842c79e4a159c3a381c524ed06e6023861d0371079e28485711b4643c20dcc047047a079c994830d03724bec07a8a99058d089612c8224858f38cc1638af4837311ec023823d069221e40f393291afa06e223dc349008e08f40f386172652037c18691e1034e11ec7a184df0f5223ca26fc0711fee30221a4c047047a079c994810d061a255a177cf1908f6026c08c8f4c84bb0974177827883cf011c0f38d7d09bd079e0f380711c8e33320f3c04703ce1dd4023823d0692162c0388e670c690d26023861b03ce0f540498e670c8211720f3c047047a35f481e80bb88461404790404780e2011c2cb8245234a186405d8367179e39ec81b851682a718fc3b640bb808e165c8d2815306c6127476481ed006620cc0c183f1017604420a9c047048a18642cb91a502a6079c18693290cc60f1428f926083cf011c67b904d166d054e0a9804783ce0d24023439d86061b441b3839c83cf204402381e706c60c0c368839da12e0d3e3169059071a1fec32d41e7808e475c0f34335a66e474478441e7808e079c071884083cf18b40f38ec70fb20e742f0808f0c62108c30a84f6859f15e46b64047859e011c2dc8b52859f011c167830b06b6097c1a7839316a50b3e16783631622011c5a942cf866a1f5c0238e67059e2d4a3ebc3350126011c320884d0fad0cd60238335110a39ec5a94885808e1b7c54b842315862d1428685671e4a14dc6aa8130866b22140238265066a0c345a9433588460cd42848c42952f089c54b4ac3968a159c7f748858846177c32e90f9110a0cd69ad8334910b108c2ef8047044e221454bc0711fea318a442c65d1fde159c36f8b448d270c2c1ad825f06a604b48f088168bab03e41aa43ad83062bd2023c04706160d6c12f83ad1d861a4c7338e471cce0c2c1ad825f069e0e4c2ea80928d27011c18591e106b6097c7618353025a0d3c1c983ad012619043498817110926fe1218033066d24ae5be916114591f5e1028ca70fae34fc47648618eb61bf43ab868905ca40948cf4047808e16e44304905834e35b2430cbc7075a011c2308825812632642eac071168e19944128b2a808f011c1b18b13034e2c444398301077a07cc786847fa1e22cda0e0c8e9102e0cda023c3ad008e070448282cf92564d04186886109d6027c79285670e7e187c24a859110120b3c05b84a108fe41ac28490f102f6175440b827a92570c34784933704864ca2263c0710cca1d5c344864f098e16440e58f6512f6238c6e48b72920b23cc071820500e2329c3eb88ed1362372460941c1808e0eb44828f250e8e0704483cdfb166d241604988f30d2523d600a84271cf91a4e5a38b2b214a2cfa023c0711cce011c0718634808f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18640108ae900023acc56d853d05362bc457582a30ee249fa151c021008a2b5c01082a90c3a0b1a022c02105362bc45748ad3000201c42688eb315b614f43ea8aeb179e0aa43358fe120161d6417280df0e56278c570804515950a6e010829b0c2a2b5a14dc02115d200047598adb00e21f543098aea82df462c0b741f185b619c200fc66b0ea21ad4751801f033100865e380208257251c0758a2080a3435c36c402180420a6c02882a3025601c40f842a3960604ae09580510b6e000214dc12b0d5601420f8c96f13e22cfc40182e5184504ae01080710cce04ac0288b030eae1a244f88b3f0c262d4c72684d10c322c7a095c02101c607c40108051055201c433387510db2037c387812b0a2a186403886670ea21b8415487570d121f6414d91491826200c1728613060d0a6e03889b1133a14f4309830509a239320f8c0710cce1d44154802100a21b6406f80e30e1e04ac28a81f1185e269c40182e50c26310a0f8c2a900e2445436c412b93fe2e144bd87ed16e618645b2806d16fa3ea47cf83d5244a2d6a028cbc70256014403886670eb61bf43a886b5004200040f8829b1372312c0eb83a506f62d1c1b38df6853715dc03886670eb61bf43a88fc113e225bc59f81d707560d9c1518c9f196e334c14d457780e2199c3a8828b80e21f847e041f18042038c5a38001025601c433387510ee23f02095c0710cce1d44370802100020aa436c80df0aee04ac2c680710db2037c33387510dc2439c4a39149051504ae09580710db2037c0f89085186e01c433cd0e7145915de01082a9025601c436c80df0cce1d4437080e30aee16364dc91491f2e306a2bbc07121ce145651b89470fda0a2e7cb8a20850f439c4f8412b80e2199c3a886e10eea27c2028cbc7171a04ac0388b85050e2dcc29e86650ea201445814287971a04ac230800082734ae4994412b804227fc03890e70551014629e81391f81008630e861b00e2199c3a88021000204ac5fa8b1f17ca3f04113932900a239ea095c0710cce1d4401080010e321cbc3db8b2b20322d1a028c1510765008600087470fae1fc430d80710cce1d4437082a90fb20c8c77180210e9e1bac1a0872f054204cc09592eb229220c460d822d0b5e461460483d907be158c2bb86790d022eac34786cd00ba0144143858d18e20a2c3f4412b80e204ac4dc899d0a2a16ba3f8c0710cce1d443708db505511f5e30d87d68fb3263c8a48bdc8faf1d1c3eb80710cce1d4437082a90646037c3ad86fd0fb21fc48a48811982630248b18eb48fe304ac4d8853d13391f6603886670ea21cbc7d78fa107aa16bc61b47d78c362d940008b8d0fae11845b983e300e2437a3ebc74712f60aa403886d901be03ac40847b381be1d823a3c61d0e8e4c6400047478c361ecc5f680011d662f7429e80710cce1d4437087d70e8d1ece0008eb300e2199c3a8872f0f66312c80c8c128f67000475987b30a7a1f623d9c00100e2199c3a886e10fae1d6439587f10faa1eca3f8ceb30fb330248c58b2a8faf037c07e8dc28e8f2fb403886670eb21cac3a38045163d1ece5a38045186d1956268932b1e8a1cb432a929d058606c476546f7a1f63d0a2dbc2450b6d03fe07f86f702051d861ea8fa88e3304141b390308def0c6414686ed86f2266c85346ab979e0002274c2530661000600084e90d56242429e891d0b7e244a355c4e90002399c48e854711e23c4c9c0891289d3000403885450a9613a43558b73133a304c0e8938d1ec91aae000854b0a9a399c5df8f13270230ba274c0010a9615142748c1316563dbc60444e980e2140475b852309d20aa233bc53d119d18c67d789108bc3237429e88de8b17060c734451f916a14f445c44e981be1b62273c28d10f5131e0e989fa88bb074427343cf884e3c821d4cbdb09a2303a100cb1709a22c9a073c97713fa1bdc5b1404f95261cd454340018002013c578807115a6231c335875b0dfa039c4f186af03b2162a073c001118e013c5698af100e219ac3ac872b0b1607647a285e0809f184c0388001118e2bac30b82c70552011c57790e107aa18c44b1936d1e622b6a000c0710cca1d443ad86e10dfa13a41d4804f00020f3c154804701ce1cfc1ca8f25096e08041bd924d1256310a073c45d00e219943ad86fd0ea21c6c7a086ed0a32039c35788a71b92251a073c93101ce271222ec5011cce01c4332875b0dfa1d643958f41074a0dec26386af0a3e251c22e8a36898f315c5a989c508bb44c418681950aba198c03286768003013c1d484e908ba011c11e86ab00021c6439f8f250ace18841bd84c68e3301c4613893126da2712000c61b00011aae733861b0752013c22e8f41040a011c03886650ea21cbc35587d7168d1aae03886650eb61bf41d2837b21ee06540df8e4b1bb1117602780710cca1d4437082a9079f0c8c06f8f971de9047e49890051389013e1d484e9009e117402383cf048a047c03886650eb61bf435546ed92122884613919518250f3e03886650eb61bf43ab86890d560f3c51f86ed18c50f3e03886650eae1a241e78b530dda27c2355c0e316a6147e4f888d5232a2cfa22ec07106d638ba04acb2b20222352027c61b0e3208f4023804f075213a408f823d008e0006150861d00e219943ac872b012a00044928c63189645bc5fa400180e219943ad86fd0eb2) (ReplayFast.packedGroup 6 0xcbc90c9211066e03d4060c661012623cc79085cb03060d92025c04b260206ea025c3630376030421483bd03fe012c80f869923b10306181804b84a606ec1b1804b203e0ef40f5845501820cc43308311061e14d41b18817084e16da060c1bb0096094c0188363203e0ef40f58455046e2c2c1c285b68097012c0dd83f706c606ec1988e1705e6094c188881701820ec41228f97044e3dac206860f092a07146bb87188183198434683b703d6027c22a84250a69012e129832b03760d8c122814d0762030419a8253029a0ec417981bb06c6385c11b8031009621ac36e8f29084a1da4049404b86c606ec129814d07620304179824500620cac7708227073e082c08880cd058e372c1c382c5012610d413b87470f2e012c66a8cf3031633aa163c1bb06c6094c0a683b1018200c408880cd1bf6385c32c8093058e103627c84b70e7d053617981bb06c6385c12280310d1a0edc0a681eb013e15946d48111002a10340498537086b1cec163425386c6094c214c32f0cc20cdc1de8731029a0e161c2853484a706ec214843503760d8c73d8f0d120d030612980c0886b0ec430780c088530bcc1b18337065e06ec70b8661076e05340f58535013e10a42c641c19196074c4b441bb86b206ec30a81c1086a111a230c4b308c1111e1b18447077510d621a8363084e11c419b83310622205a238c43503820d8c1c2c28100620cac11b84870bae09fa0e0c43503760d8c2e581c1066e0cc47708311030612841e48816838306ec0e0843508e23ed417982f9224a0e1412282430d92128427e873a88e310d42149223038206ec30c809308e24cdc2244471812610d41b18183089110d60dd861506c606ec0e0843508e20cbc19880311d9208dc58593370a6216dc6fe877488e30c3418886611e4213bc42e84710cb3183c59b443586c610d411b82430cb20cc43308311120a3c8232cc32b16162bd4078935a886b0d8c197866106223c841678530870b0d8c197830f0b6e0bcc2c64277886a341a0e0c1bb06c6094a0ddc1bb06c61a8c18583cb227a499467b8d7d046e0704836922b0a1a1d5429941c18d2649920ddc1bb09ea09dc17981c1070a196435543858d460d8c39e8237048615dc1e081bb09ea0e1239ec1c104ee0bcc355c3630b191a8e1b181bb09ea1eda2c6c32f04fa0c3c13141c1837613d41b186a3084e070432c8363066e498432441c18b1a415c188830f03811a8e13b8301037613d41b186a30d560914197815323bd1aae20387748d470d8c2c6905705fe39a213bc1bb04ee13d41dd8659848a101c324c44901250eee1b1828084ef0d8c13b8337046e0eec2db458b9cfe0ef21ddc33704860cc4419842706220bfc7f683b50cda4d947a9427785fe0d8c2c5830f065609dc32493550776098a324c58b021a20cc07c850105fe0f3a2c5c0f9021a0d8c1978d33088f08dc2db41bb860606ea1d6c14d0a6d060e4df818283770d8c0dd83bd03f228320ddc35906c60ed41de81bb08aa111c4df83ad0b160cc21d6c6a30a0203e49ad83ad24f9111e1b183bd1cfe1cf479888f3088d11560a6925d0261112e355840c818316542c780c10cb212d427c41418c92050409d8d728893112c1b284550892113c6874769a15e1da485f84408faf1cfc25b83948ee3167c243c83b1c360062228c4871a4e35fa225c36508a2112c2218d1e88a3344c2288e3a889b0054206444786ca024a222d2e90ee10fb608583ec832b038c14a819486cb0d942268445088e3482226cd1d089a3912394cbd7174a13445e14135826a33a20d9c87303651a6696382370e524d5214ec299053a023c04c809d0d311f0e49a85f3125101fe03f82bc877717841dd47b78876024a2bbc8330aed0e161638092854f0e1474b8609054e0ef22e4c7b70b8e172471247b79c0a17147054435a1423672025c44d086a37846de804b1ad51e5e448888b11261f0c443477592b2024a3b8c157066d114e6f58d21027636b21b2ce3d1c72114c68841e986ca09c480f83bd076a01640f4877110d2196a3b8cb591b5612d433747479bb636e46b3804b1a251cc6197830f09d11c66499893111e224243e189248d570f04398469b802a002c08845e1811e026410145cb8966488a2dbc27f26aa0ed2274d357076911063b490ba858f0b1c2208453088a33f2220cd07088e387a21dc44108750fb61f684e884a7141c290852307da03e412983548b430ffc27a443b9a0e38ac21d8e228b1b197c2d085a30aef23a41984515899a300a230d22318f60ef2183c0bf09f5082e19783310062082a182c4cf07ba4bf2163ce2b1a06113470e42a39096172c7c6429b8ace1e5a145c82920ad041615f8b07130100865b083e316d9007e2f0854b0a8a2db2000c29b020a18640108ae900022bac00f846115b614f4038866b0ea20a2c565401f820a12040108ae9008a258c56982a90fda2b6c00f85471e262b5200fc7ed15b6075c3f187e700e219ac83287590eb61cac37e858922620eac25280ad036a0b0434d869721ae007a082c02115a601144b18ae900022b5c16382a30c36278c0828adb0a7a075c03886b720ca44641bd816721ee2b2a151c021008a258c57482a90fda0a8a082c1051f5e2b8216dc76120b50b1e010807115ae2ba457587d505472b6c9c08ae0808b011414dc02124a90116010804515ae)) (q (ReplayFast.packedGroup 6 0x4ee186819701be059c79c86b72012064c37e817680770d9c0128205007623941158f8f16fd00ee0128367037e00ec10285f102764ca41138273026a0b9a09dc167007604ec18681978f8a23a209dc5f1003e49fc35b866b044e1d44994871b01be146446e8b6d225e25ca01dc8e10c1e065a010c025061a008409d803b05c30c3419f403b87ce183c758803b05c211721f3c25d1d6104ee0108025061a04ec19fc7c5047504ee73d9221061a012c11382e7040a324c64f813d027609747fa927f18e605e413381a085cf239447083ed0be2395a010c025061a0d9c010860f00760b9c170845d1ece152c0f38c3085cf09747b3854b03ce30b201dc2e70076247c7b38f65168a370440c42e7840a249c12e88a30fa20b9463e80b319390b862f8878b1eca4624118c1d1128100ee2f8918911423f7443e4021804a0d9c102860f00760f9c0cb8021045725f45008b8716ce074c2a5806d0d6e066463e80df1f9a4ca2010c5f10cce396482d8759044e1cac99480df0462008400f8ff7045508c61868765207a194477c422b96be37cc4b94197971e09745c18b630a96397c26890dc8077239446f88991106238446288db07da17c4268806d1cb21d443ab874f20b6366c113823104561ad438786890dd60f6417382e12652122c995833f01be12ac01d819687db239469e88e087cf2dfc5bc897516f6074c2f88ca887a72dec5b585f11fed099613281a0879f07640e889b48777182c00041bd87aa0f8c0de8b268763009457b439d8c5204da129c253073a07644da42238dda088c1d6ce8f0736429a1cec8e704a625fa1cdc0990532266a1c3c3d51d050e161f1851b2031055e0ab8c3f0bce30e21b2c66911de199a1b1c2e519390d6613a91dc82cb168c0b241378b3e466a006c451001a04dc6974141801e167c0a0433585f609ea0a0c25926b1049e0938892826b050409a8cde8657260c3cd8984861f0434458417d8e8a05f2184c1750a1e11dc2ad42d185a20c2217fcba925c61f3a167c2ff087a0b3c71d84371c6d0bfe21784331c7210e471a42cf888610c472042cda59a30aa163c281059a09f214ece490e5109de308800084a7074c0e88b88849b179449a42098be220620c4c86d018d049e49081d711cd03f63e185f70bea249a060c7330b69023604c808d0611012e0df875f06e900961ac802506c6012c70b80fd2526030207ecf91071a0e3c43987e90ee503061b1804b1c2e1ac407e82450486030440b823704ee20cc198876d073615ac78f8e9e81fb03041b183371d16197c1878b1325820e340c440c186c6009400b8015001609dc088863f066101f62f28a4680970094060804b03de39b2025c0c1058e13bc42e8025049a149402e804b06c603f411e807d024e0f9c3b6855308da1282093c02500ba149412684ef10ba03f411e861e81fb00941b18e8b0776198432f82f90eda106409340c186c62c4c060823d009608dc14e82090486091407e80191ac220cc2868f0d0cc63a7c02390f1167503f61b18b13071e030411e804b046e0a741048025002a106c2858131151614e2025c36301fa012a105c63b23a903f61678f1f1ad9012e1b18025018203f4025805b04e2162c3b640fd847a0d8c5888b13046e3a5c121838f004a18bc00a87c50836142c098832b0a7219b4129404b86c60094060823704860bfc589804b0662082c3b88b0b01fa4d54180827e8097012c06042ff8aee18fc3e242d597de14f45ef42c7804a01741b1839d1e210a9e23b92a884ef00942c985070a4106267958363004a06242c6404b8486012a129c60f26d6364c8c841e98bfe0de20e2c5a50c1106ee60890e11e71060e79c8ee91821055e2f881538bd630d20a4c4210b3e11e2093c61f07ce11b41e940c186c6009409380570181049e1b1828106020bcc1b1832f24ca00942c6876d02a610848ef40fd8eda107c2bc853881830cbc932804b8c7e0096060804b06c6385c01282ff203e07f4138826b05e62c5419b832f21da49dc8ac85690d8500967f4805f004a0cda060c363024e030402580fd03de3ff490840fd8c5e002c025844501f9049e368804b02ae11140f48336818303040258ec9048a12743f5865f024e053c29a81830b81049e0ab802501fb4d2402f40c18ece012c060826704e2009c11b80fd24420cc4330865f10664a040938059162605240c184251f6a0a9c1628edd08b63ed4250851682930ef47398534824f012c1388445077903f602580c104e21d22060c04b066e055c1de832f00960cdc01280b900be053c167927680970d640258363162a012c1b180c105aa005c3f580fd03de049c0a4824509d105260258363018207bc0f2845503e60bcc764809f24ee12fc73440fd86c60ef4025836301820b5400587eb0c3206ec07e9211029206a20ddc363024e0bcc122858c824f00541e740c180960d8c262804b06c6049c198810702160304049818b077a31ec73884b30759062e2258448824f03040258363024e05360f783bc824f0c4433083631e42024c0c1846108910306181814d0316030402583630662041c07a91a70c5e386c4799374818305340c5832b061a0c44025836305e60c0412180c103de057409381a9013e052483492288317012c1b1810b270a337419889bf07da102c1e182f306020c440a488570081053618183630096) (ReplayFast.packedGroup 6 0x14ca100c39b01c63a440fd817e82df07b41ad802502de03420fdc50d1d4905860b088e683e317a462a41ed803e3cb459d410d821a31042f28c3a838b133c7d8419584c64d540f84183905a16420bdc935115623fc4978929112617941254161940625fc5b489e516ed020e7e680b31dba020c042827b011e002413141239e4a159c3eb81f50b2104365f48c3b070a303206bc3fb1f51034659d801f804a007c6be8276818f07b400c404780322c2c0658532803f007c67b801f004a00863068000803f008400f860b008d007e063801f01a24c7c01040d181ae08dc06880c7061605ec59b4107879a14c207cc3dd07c2263206bcf2b018d03463058020818f008401283ba8043008400f80c706163af4795823701f2043400c83c5061d031e010830b003e031c12f80470b3e035c8f08354818f031c010801f23d20084185801f01a2001c005835481a3041c06380d100420c2c00f832f046e065459b41078042007c18591cf0042007c068810706ba0c2c01a8019078a0f2c09181611d85048e010830b003e041c1ae801907963e54585923c820f0c2c07881230665031e010830b003e031c73d9221046e090c0838bb90b4a18bc2fe8390820f041c00f80d1018e39ec9108243044e07ec0e2818283f70c2431741c59c1a37ea083c01f00420c2c0638e7b046e090c7b8823a81b70a9c40b40c780420c2c06381070f8a009401080d1046e090c0ca830b1772205c32e812d0a66159c06d41958b7e23cc2b8850914ad036e01a80db06c90586133844108ca024a091c123177a099c0b0410b83b208c2068c0d100420c2c00f810b244206442ea410b8216008400f80d124f63cb2083cf2b00410346010830b003e0cbc34980210616007c068832f046e041c40581918f8a47a2083c10702170084185801f065e089c01a8ff51665041e010830b003e0344197823726be041c07a810b02f73dec79f8f428217083c19740d1803e0084068810b190e45340bd84f68217008400f8191006a042c3da419181a2008400f85711d7a155c27b40d180420d74068801f244203c409ace7b06161dba085c72f0e362ccc2d8877d02150346010830b003e4c340108035004a0344088c66b01b72ce457d886113d5034601080c701a24d140c8856309620e647a880da81a3008401a866b0eb61bf40128b5313e22c0c4b787dd167d031e010835d06161f1442e4021803e00940008195061a031c0108e67032a0c3400f8e7b046e00940008021048604d491086ed038a044406893250e7d0716012819505c200020cac025004200040a18194832f009431b859f037a18bc2f180170792071474b8d1a8043065c01280010c6e167c01085dd037b18dc0218f1b0ce1065e01280010042065600f8189198505e60bc85f10bd62e2a0c4d0ef03f505de2a58c5282af0f5486f401f803e399c1ad8025003e055c000802102ee1c54000803b1f420f5459990e1166900ee280832901f200ea0bbceb71e59042e28c8b24803f00941ad83bb06b60094000810b24be007c0abc35b004a04ee3078000803f00941ad800102160d9c09d801f1e722d1493885f105ca366c10085450ced04ee012835b0002042c1b390090dfa04ec4688aff16922cf48ca89ee827700941ad83670002042c09d86690ea21c6c0ab8b21202a2cb20abc6690eb21cac80486fd004a17c482d815715fa2be43ea83b082af0d9c0ab81bd07c63d140ec88ca82af279c58d9195119104ee79680010c1e1c545928b3912d623348778dc8827318ac39f41358ac63cec35e410b978e0082063c7c50c5d00863058020807704343634021804200ec063862e8077008401d93290216090c11b830d0f8a20e2085c03b265209941218237044e009418680211f7e45cc0858b45027204d47748c3e826b249c62681d9026a3d9a09ccb8f1dd22e52085d173021604e47748c1124fd04e68b98f39027204d61bd813a8217007c93f8b7a80770c343e28021004a0c347df813501be042c0bb803b033e05d408380f50ca20cb400c814126b20a540ca826906f606240ab82a50f1628e20c4c8a910320a920bbcb451efe2dd209ac021020e042c06f830d1f7e009409a803b02ea06240cb81772311065e2f88d811fee286a0c4c03b02ea04d4186810702163ce409c817786f6065409dc7c510b504e64888cbb185904d608580df003e00ec0ba83d280770c341bc82950f8a003a010c30d007600841bd8375244203341aa80c7861a1f1201dc30d00420dec1ba8367037e00941028373052a00ec09c80c702764ca4113827304ca05dc09a85e70bea03b436a87af031105de774892c82770c341bd8375037e08141b9829502ce037c09d845d02ee065c5a2417786f6402435b86ad0326051c4b2833b1936392c4d4857119a104ee1d98914818f0c341ba8367037e0094102816704ba249c4318c4d1376219c72f80c70a961d443ac842d0d6a1cac0c9858501be15749948cd104e60b1409a4139861a00841bd837506e60a5401d8367027617c409c830d06f60dd40df8373052a059c06f819702ee08ac2a5854507663012115c5f10d6e40247fb86fd0456265c0e8819284570b4c0ec86af127905de0bb83b3121e14f448041778be240247fb86fd113a221c3ee8902827700ec1b381bf004a081412e813b265209cc137826506c6228c51e85eb0269))) (q (q (ReplayFast.packedGroup 6 0xf8c82d424384862a32134c26918990ad62a086068537274c4e687d5139d09a64dd87ed1839098e549877b1171090e55887d5153508ee1f18a5a81730f7c0494095863a41aa00fc61b003e025405c81118b2e08ec8ce40b9803e02542cb8e5d0172007c04a86130b2e090c012860d1c8e097c8ce834905ea177c14c84b922963d0c08841ff8a820f7434540b9803e090c04a83610c2636bc12f914f04fa02e416840958c360a6c04a860d04d2038c59b83ef0b81025614d82690c1a038c59b801f04d2025430681fe812b186c04a8f31012a098c00f40958c1a0a6c134800f003e038c59b8a630f06025214dc01f0c1a0a6c8fd83950e7e12f42b78b368537007c14d8268854f3cb42b88f43223e180465c426984d24c0c134801f001e4ac4122423b880a08ea145c25726b109a6134860d001e009415482739dea1b62134c60d001e007c3c1861304e634941344273872a159c71f8d4084d309a42b882a91df64614805426989be2a944158c0884cf0c4c95d41ff87fa0fac41481fe84c71404413424984923ebc7dc83c305dd01060038109008109560fb9042845708ac7d4424b87163bba122cf97156e14046ad9247021d090e00f860d04862cdc3bf801e8487186c7e2423d83ee0ad46fa423b87e20a2a022ceb322f222e200fc61b008a2f1c306801f01c62cda022c01f008a1834759816e808b00940078bc70c1a007c07180450cce1d443708a6319860da43d441b185964c52054c2c3015206c4766423787124b6a118c6d901be3ebc513422b9ab60bba00fc61b003d048e1c483b91cfe4b14404401f803e1834010800f004a048c154417d87122e743c741238db2330c1b48ef4803f184c00f40d987aa4bf200fc01f02461834733817d01b1088e543854714f505f60108123041d03666178547176d007e06c80210c1a007c62140d981b200843068be5003f007c10740d984460364115401f81b2140c00f40d98a06165c8ce83d11df20fc4202836d01b220540be86728457088c28180210c1a083c00fc3f90b820f447d4865f0b3a007c275829926f5088e012866b0c1a269c3ac872b0eae1a243a886e11cce1834010800f004a08ac1fc85c10cba197c29382230cae037c1918a5e845713d41548c2f24b232fc1b48912844b0aa44c7900511f5083e9a68eba8403226c07289cc83ff3dec2cd886483eb0f140e041ed88ca024c3b48f330c91079e25b84b50ce9070610c8f36837b00b48c841978c7a18ec04f416f9e8615c40b741918a9633c20c1cc1309a22f720b2c38d24c505862a288ce8293075c26a85470b1105064c48657132d04d618d8563249a07fc3c04119883a0522086cb17165a2c9c0e08f448203233458c896b1be62ce207ac1cb075e47b42c240db989e26f40eb8b90803f0464874801e81a744c40eb855d0e460e92068c6670ea22ccc3978b2520322c6204cc483077100963068070803f026404d838f1a31003e01280d301a20c3401291e101b6007c07a823d02ca003c99440f5804a034418691e101b6007c317816d01ea4ca497d81411532003c071822505223c942b3934103ea0dbc58481a5092a3eca07ac0d10c5e0c34012881704ca45ea06dd0f101b6034418685090cc615c40df8e74803f007c07a8101020f1844622410181a20c3401280db02c2167c31b86630bb614ac02140f5804a0344994801f2442099462240db804a16e4068c0d1004a034e185835b04be0d4c8f0840881a3009406980d10a1215c406d810101e214c42608af481b700940698367003e40c406d819716a9036e00f80d101a60d9c28480db16a9034e0f380d0807706f40d0402581ea0c340128d7d06b600ec0c8862e807703d40128f2b04860d6c6be830d0726453409a80d306a1009601d86150076187401d80250f3a03d2012c03b0c3a03d4186802506ce08ec19887c5234641ac7a18222804b060c07a81ed041e0c3401281fb0b9a041c11b88171de20802083c30d265221e434d81070219083e307803a83db060c07a830d00763c4c28086630c1e07ec7f981bf0806088c0bf9329046e0e6a0c1c6190075041e2848f3681eb00ec00f8b3b1f1e2d5201dc1070076060c91080f51cf6090c11b830d1f7e3ef4317816d032204c458587c50796038c2b385388307007c5aa803b020e03447a184770c5d05ee2678634820f00ec0f68e7b048608dc0bd8511048a0c3433185710306041c2d441838ae2090c1868f3b041d05ee01d81ed1cf608dc910824316160c347de83ad0dda17f4331412387f225e206dc331066e0c4406d40dd9c960a92025c2b91d0100ee1ad812306ce00ec186823d2652012c1d980dd003e31120b7c4b90679048e00f8b5501bb184401dc35b06ce05bc186803b0ae2142406e8ff3037e14e425c8f4281bb05bc186835b00760d9c2b880dd00964de206ec30d0f8a15c49948f3b102d00ee0b7830d06b60d9c06e803b02c205b407181230e7e159c40241618446415c08641238246038a086d33d075900ee305801f01ba00ec30680df021a311a06ec16f061a0d6c9948237048a03741cd8e9103f608040bf8f250ace048c0fa84eb030503767cb816f2652090c1228237061a0d6c1b3801f004a182c3e2883f102e0374115816102e245920b0c40f010608140bd8161079e32845f48c3b07c63032115c65d0e7e3c942b3860304aa) (ReplayFast.packedGroup 6 0x2cca057c3691981020e00f809700b6003c0418f39067e02bc08092e10a9639da080cf390cce1b643a880df0dc23ebc1a4854b122102be30584f08107003c057833d01064104076925925c1020e06e83890cd21d5c34490090dd20c741ae8101010609b2080c98d24b223e206eca6111a249644b640af801e0c0c18d8665015e1d441c492db0dc20ee415483490396426436c855d0f1243f461b40af8c162d1a041cf5f25b1016e04b810100b6020c1af825f0716484c1c5835f04be4bdc3208e5d0125020e02d816501060be410f805b0106040404b8641012602bc17c816507121e3c33883b9258a1fec10180b71cf2176423340af85f205943fe8423026a1c5433d829f057a0d64057408380b6020c0d3830c8107025c080805b0106190404980dd00e217c405dc0bb1689037604b810100b6190404980dd07121e3c33886371d4e06fc0338f0a81bb040402d80970c82024c26d87fd0e2a145a041c165060618b4763830b071e196c32084e10125016e02d833b012e040402d82f90c2e0ca404180dd023e152c79688cc823f1b6406f835b0fb643841ea8fa1164d037602d81010c2e0ca417c800f012e047c2a588ad01070e2430883b90bc22f5202dc00f00b601c401a85f10bce020c3058a45157e2ff419b89c080b7016c14b80dd21ce3cb44f540dd80b60da4588800f1e5a297202dc0970202016c00780dd0a96048c0a090e7113505062a5817d0281077e15c878e82fb0e2487388a9114a19c426886210f75050687388968247003c06e854b118221fc459889509a201b4154820b115a0e243c782bb256a0ae43a583890772048c05f8c8881bb037408fcaad03be43841ea810d9f722a7a02dc05b25ca0c3202dc3030496040402d85470126136c305851702fa3a9a02dc05b0202025c06ed0e70462360202dc101001e016c2a58547112a21fc459809300da136c645405b812e003c18189d311721534506809300b6136c06e410185b60cec16d82f90202059410f82db001e047c33587510dc2043208fc22505b6185c0a082f90f6a1b84332811f0eae1d64344872b0cae18445a9422585b604040b282f906aa087e1b485251af20ef41c781a704e5040616d800f065219ac3a886e1020204363088224820305043ea82db06c60ca410f82f9001e025c39786e10b5e19941ea87590e56047c08681010c2208aa08fc3890c220ee408f81cb04d9087e19982da82830b6c17c809706ca170c16381411316496448d8369256e2c6a0a0c2db06ca185c16382f9012e0504271821e828323b433587511f5619ac3ac872b0eae1a2492c905b201626cc0a087b313450d9616d8097058e0d94194c36906510d968058611123a03944d843638c2e0b6a1adc9af01ca246a163c2db012e003c30b82c715610b6e007801f05b601c42fa860b01264af4196c5e70be241048338a4486170c0c18542db86220b6a185c30b23c50b6e007835506c60d6c1b282db1fea08bc49d82010db10b6e3ea8ff5045e0b6c92c88a909a211a444b42db9fea08bc49e86d90cd20cb406f82da86cb0c0c3168ec70c16196c1c490f50a2d0d8e1aa835b06ca0d8c7fa9011045e226a1b2c7d506c73fd4117836324b2227445286d921c2037c1ea8fa9113d0d8e49e89450db2438406f83d51f5224fa1adc355012e3fd4117894124b222821aac00f012e0d541ad835d8cca1d5c3ac86890e560d74459894d14b2464c762435d86ba0d8c46088ad26561cb41c4901a86c73b140e9855d1e8a1e3c532435d92b6252c8c9872c86b72a7c9a68a5e86ab003c1a7c60b0551077e54389531526077c45c40d989a203621a4c919200a26b219fc8bb0a962aaa19ec919135a4964555433b8c2201c205dc5011e1602ec06a8dc0866f08bc63f4333801e0cc630882a886530be4308828104f20ed47a482bd1c960e0c10d42c385863b4a188c36919850b46873893a84db13fc7a2421f8172427a104ce0f0a96098a0fec2d114b507ae117806d1a9900a60148fa8826b09e41408f492155025e980800f1cce025a08bcd1b257e068409a83890df1025e94981170622007c04b807102261e240fe82090b3e087c2fb81eb0125087e10f892684134b8410485eb20223062104c21f25c107f68208ab90bee024c55084231e0d045e04b85f5012608241b481fd022e06c602e8f9b0362404a104c311003e025c2fa80930be201c4089848f065208242cf81eb826e108c31c85df191e09b442187e903d615a42c742098be23a140768209059a0f8c2a28798865317c424781130652324204bce67012d0cb649f9259113d025e949809684e720346b84097865a025c0078272865f1e2436c8a95117615147fb40978286025a196c01f0622003c196848f0db10cb655c8a9b12b62a340ef88c084e709cc00e432995361514460431d924e26ec8028ab8858f184400e4117801e07f402e811680b301641808280812f025c661411787ee0b2c08b8009058d025e733809681bb037413d4097812e3c9423a838d071e1fa204bc3690ace007c04b91bd01a10c6e305807086231cfc31985671e4a21cc43784f2861f148c0c68521254e043a008c50500210c361b48d6c86170d3c76342f5801e1d8a177ce991dcd0b9e29e90a485c3061c67242559a563eba05ac0b51f6609540038d9285a7312462f932b17e50b4652c87d5150e)) (q (ReplayFast.packedGroup 6 0x415495e80710daa152c04b8818820301642fa80930636179c2f88071022e2d3c5e98c3e81cf016401fc5f500e20c6c01f809281c34dcc17a409784160c3202cd2b90007003c04b801f00062a2402c898d01c22fac3f68bdb054e2f8a02cc059003e000c04b80e70002182c5fb81011d09039e04b801f000601645b1898d01c22fac00087ed17b6075c36c80df0c22056450a40e1801e007c001809715122634073803501c21b62073c097003e000c5448059131a000409c80e102863a1436c40e181be03ac7cb8bda812f003c001801f01c2025c03880e70f5a1b62073c2a9012f0384073810d0c22025a080c5f701b903668cd8092812f025c001801f026a040406c81410c1629042fb85eb01264af451e41418db2037c7d78a28820304d4001801f03ae05043058c4d0bee17ac080809282831b6406f8faf18590366036914501be056430581410bee17ac35780930dea04047d0870f01b105663ff83a50d5e0dec96d81419f5e30e209ac003003e04d436c80df1f5e269209ac01f0006182c4dd80ed0bee167c31b919b1309043607380970006016400f91b30c222754086860b20822ae42cf86370bee466c53e410d9eca1ffc1bd86af25b62ae2073ce6701c3039c0708003003e03e663c82a881cf0384001801f16e230da070c0e1003e0164001809701ce03e430582690bee17ac0498101257a3842080d2bd189103e655591b302b2040455c8f851e89039e07c80e1003e0164001809701ce043436c826901d60ea46cd82e50c22287a086caab236605641368ab881f3038400f8003135a266429e86690ea243644d280f90656142474685711fde03b466640e1803e000c070810d026a050409c8165183a17ac0a18c1882cb40342a080931e4a1cfc2b3814318ea06241cb8196828304e40a19040826b04e40a180ec821b04342df86670ea21b845509149180d04362df89a482032aac54a91b302b21bcc7b3855d0e45039e0738d85181e075c7b2837b25b5039e55581590cd61d643ad872b0dfa034a070c003003e01643c4811301c200d41b58c8e81c3007c001832e812f003c02c801f00062e34308801f00060164538809701c217ec073816721e22dea070c0df1f5e2dea04bc00f00b2007c0018a7112ee025c0388d8516dd025e00f8059000625dc5b78a7101d63dfc939861100b2007c00185fb01ce059c6fd8b7a8007003c070809700060404086803521be1b641ea80df1f522f92086c003006a025c08090e7026a0c4c0708611021a1b6410083930281040609a8059012e0404001803514d2253454381d707261ffc154861125b606e20a0cdc1255a1a7450b841304a21c8209ac09701c2000c01a8a591632437c3d986d88203399c070c00f012e040407082a9131e2f743f68bec81c3040404b8003006a016407083130726200496d810d026a29a45418a87139a2a3429e81d7141503860808097000600d44b380e115062a1c0fe8db68203025c00191fb020104d687386d901d6283a086c2d11299040601a896714b2038636c80eb162d025e0078003006a437c1ea8f31012e000c01a90e702020e4c18986d921be02e407088010219038601a80e10db1025e0808003006a016486f83e314d60aa44a78393006a4b6c54d8135012e47ec549413585ca18444e7410d81be492c77a4101821a000c01a90df07c60f7c09a8035020104d60498003006a1b6406f8880821b000c01a810d006a437c1ea8fb914b9043611d90de81c3037c9258936812f075c26887048107188469a400380b2000404b8003010617d474380dda57a024a041c003178e025c00780dd00b2439c00086d901be437c1ea80e1026a1fb40918fa90c22020a070c0df13162f840758fa917b1037602c800114d22a1c546894d03ae199c3ad86fd0d5e18444e6400380b2025c0078001000617c42f385f5012601ac06e8611257a291206ec01f01ba4af407640dd8542136c19b406b800200fe95e9204807b15741bd8cd0800701645e38097001e000486f8e5907aa0f941f183d90006199c3a786eb068200f487386d9045a037c01f80dd00d603847d48611127d01ae333875b0dfa1d6439587570d121d4437086b525d6200c0eb8f5d1d6a1a0433f867d06fe0df434186b302d63d6c0358edf09123b6c99584af0b0d0386308893c81bb439c06e8fa90c22289a06ec611143900fe0b28fa90c2227e201ec0590cce1d6c37e800101ba00f401f81d70c2203847dc8aa70d5e2742070c2430d5e0a6a01fc9511f72253a01ec10d1525000e02c8bc721be0f7c0498e5907b20f8c1f283d5001e00040a082030db2037c00192bd1f422b62001c0df045a439c02c80011e3a1d443ab875b0d6a1ce437e821f044a03847ae8eb5007a1c842e7803f095a1c2c001422592be3ea44b0421f8c22277a101c00f149e3ee45284141949a0504566417d8eb2151c86841658c2227da080c6d901be04020abc1430001050636c80df0a5104d6308893a82471844507411f9f7230fa080c1570a5103765368fb914d5025e02c83ba8107439c508405b8a8e481a02cc08300b60c441b48b1102ca01c402c85730e29016e00f805b012e020c080800f01ba3a6c3fe8423257e30da06ec33d20121ba418e80dd0cd20e243c787590ce2157439586370e5a2fd2080cec70c160e245a34083803e016c04182971e5a) (ReplayFast.packedGroup 6 0x2f1c022833b008a01c4305804500e2179c2fa85f10b56024c0688083017605dc40c4083808a01c42fa8093257a020a068c045012e01c2041c5ab0659013e281804e80971404025404f8aea495a022c0450c3a01ac0228083009e1264754404f9e62013a041c0450c1e01ac0718082813304248e440798fca1b1a027c0450c3a013a03ac38902da13ac3c78ed70ce1013e027806b008a183c3868075151619ca03ac06b00ea07cc43980450c1e0e340f781e50b560ae471f85370262035408a407580f20e241c7838d00d601142d5807506021d2c307809901de127c24b80d103460ae40d38e3f0a62142c29b814f03d903be1c4838f03520694077906903090266307838f0e960e2404c849702b203467a181a719ce3f440fd409987120e3c0d481a5019a422c068818480eb01e41c4838f00d60114054860f013201d424b887301ea01ac2d5814d02b346bc83b8114829b16ac6c98fd1022b069c0fd40f580ea0e3442b4099871202a41c781a9034a0334951908b030a034404c84931e8503462378553094101e6027806b008a16ac1dc83b70c1e0c0c179827501c6034403c849f091a03d4231842317a903d60c5809281a30edc1dc836903520694066908b256a1d2c0c281e708de1282041c2870551013e022861d00d6183c8f9804f0ac615ac2b6874b047a3bac03a8872809f07dc3dc90610f0213740d9404582d6013c022806b05f202a404180d1022a03d458d854b1191045670788f681a301ac17c80a90106034430880f5167e152c2a3809310ee01ac39788d704164c1474140f583361e12068c06b05f202a404180d10187064406140d180d60be405480830cce1d5c3448b450b560e2433881150c4218440dd864f07c6060a061c161164d01162d5804500d6013c04190e701863acc2808f970a4206349ad83d5078243842058ee71469030e0418d8106d2025c58880b58dee0342022c06b009e020c0228a87044614f42a58a831db222ca041c08305f2030a022c04f00d602d417c80a9018603d410085010a96148402291ff03d103d6104851e818707dc6cc8eeb01161e1441140b58cce1d44035804f0106199c3ab868902d61cbc05a8eb30402152c2808045118207a41c38520816b01ac041824302b20e240718671012e188499581b8810707dc6cc8ea9011615ac2b6874b1dd61e1405a823c809f01ac041804f0c22030c58f40a986d20532027c083009e05ac03580a901870be43c281e507124544159878f0ce21ae497f8ff4815301ac308866b0ea21d5c344874f0dd62f1c9a587590e561c3c1cf818715960d045a98b3f0e5a4b649958f450fa6087a041c16b0cd61d44027934b0eb21cac0358083143202a49a58a130462279a054d1bd13cd020e0b585ab0cd61d44027934b0eb21cac3ab868900d602a430f80f503be030c1c48203010619c2061c0c31471077e335875126961d6439587570d1227cc32b89ec81eb05ac0278e67015319ac3a88fab26961d6439587570d120e7c0358187144627743d087a50152089450e40a99f564d2c8de89e8809f0cc4035804f02d619ac3ac872b0b56187c0548e67150e030c2fc8a5c815301ac027816b0b56187c33587590e561d5c34480a903be08ac1c481fd153e4b6416f80f4845705ac33580a90eae1a243ac872b0b56187c0ef865714bd077e0358ab114ca030e07a830105e6077a054ce67009f19ac3ac872b00d6030c17c8bc7009e02a407a82a8815305ac33587510eae1a240618bc7009e090c1cf87590e560a8452c870f1f561cb43e992d926563d143df84af0151020e0418092818705ac33587590e561d5c344875100d608ac121804f01862964118c38901c603d416f8fe30c4219c207ac38922a21e1495b81e5032e03d2061cfab25b23d1452d82df018508ae11591bd14b108ae33587511f5646f452d42258e5a3d1496c932b043f195425782fd0585082e77388d2840301ac10081331db20112101c5011e6206341f481398272216a100c8b90a02153429080930dbe0f548f741fd82ea1b6c084802f1f5107a636f88bc8373098c54341b19daa1b140d141799f5e05d41848fff021220540f4416b80d6182c1818cab251a05bc59b4165a1ce27a20acca5f0a7a296a0a0c2271dc504e614a887a823f4114049406b823e01ac09bc0710bea024c30a8139257a04da09ccf8f00e104de2f385f1187d04d67898092823f003c035861d026e047c09a90e70db2037c86f8761145904de035811f21ce183c09586d8826b183c035411f80d6045e30782a8821b439c4f54101845e27aa035c5ab001e01aa073c01502fd01ae001822701ce01ac0868101000201642f885f520aa045c743809305aa02ec1328c96822f0eec080c10d00d6039c02c80710be217d418d8e8717de26440498ec111fa0da4080410d81ce0164038831b02863a1a073c0e700d6045c0868003044e39642fa839f01ba0002086c003044e39642fa85f11dd24154049810d13821b543f6854b259a2064280821905da30fa08bc00301ce01ac0868227022e0e7c0ab41179cb217c477489c106423bf437292cd0e66470408f406b81ce0e7c02c83bb00d63a82086c39f0775040602e81371086325c25b84fb017e06c2073c05900e217d42f385f101ce024c18d8179204604da073c0e700b217d42f8809302020c6c0388003044e)))) (q (q (q (ReplayFast.packedGroup 6 0xe7c01041ab833e0e7c1dd8c16833f305c01a8c13001e2a4c87381858c1a303a0b1d31319d90576178866e824338bc7158da51baa16040d6854f024103062278092815f02bc96f8928815f179c12640a784b23b8a052c03521cd026e120801e81170e8c3938652805f03040078ac1148e00bc04d8c2503d2029c5cb802f138631042fd83230dc21bd405281cb03ae022c62a40a5805e270c0538b971aba1abc5ff861518d9026e52380a7172e026c172819f18d9026e0078ac1014a00bc4e18a4717fe01b46208c6b0a061b2c6418c8504de0cdc057402f81362d440c280c101c6310418481750356291c0b18c61033e31b4117815d06f607f43d58bc9005a00bc65741ab96a2061406081a58c1e038a0cfc60b18d506166208b510a2631aa0aec31f014e2e5c52391fd1dfd029e05380c18c2231aa053c0a716a208dc63540a7948e029c4e18c6d014a2ffc0078ac102c631840608c5509a20574620823f16a105a607281d32289058e3068c6a82bb026c63580af014e0c7c8fe815d014a2ffa0aec48103d22f2419285b4818331040078ac1014e270c5238c6b1bf6157c7d681671f6e2ffc895892e814f31ac05380af8c1a3182053c0a7148e003c56080a523fa2f247d380c10dc9029e6358b5118820e240fe40a58c1e31aa04dc00f1581021e075900681031abc4ea406f94de2ac417289d280a7068c55d404d8a9609b2024c00f0551006e1b480a505e6006c181830106d210b4024804d00de098c17c80530136020458a82cf014e008c8848e93080e18340718086814f0134181801b085a01bc89480a70c320b12053c01b06060da421680491c560da400d806f1c4610dc057408790ae0612040c1ef059e410c24f81a480a70da4029406f86d2021a026c08106d20c0c00d842d0876012625a87f71f22488a00dc1ef06d20c04179830300361fd425a87f71f2239bc27d805d00de201a00dc04d003607bc1b4804919dd013600d8369009a01240408cfe810f12fc029cff903921d2a026c05300360da418083bf014e021c209815d04d609c42e48e031c120134718415d9a121714683408786020da402980a7003604cc0c3839f082e1c1c38486851da2021c0ae8581009234120aecd031c5a09ac1388e0720e63802053c7f91ff102963368ff8810307bc1b484bf0e9601be0e3816280a7006c13183691a02012602e80928037098c0f783690266061c1cf826900a61a54342806f010e006c71385811c51006e099836903de09a402986950d0a0e7c0c3806f010e076c0d586910d2e1a3c380801b082a0da42978e210092061c7ed85811ad248bc6dd406f86d207bc1318dcf04e601bc04084c30e9502060f783691bad01be1b481ef04e609a40378dcd097e1d2a037c13300a61a3c38081ef06d20efc7e78dd4803709cc024826303de0da40c3815d0036029405080a704ca378c6a3819f0e9636cc25f84c31bba37a41df806f21821c0a037cfcf1bcd006e0f783690092057413982630266061c18080530d1e1a443808697050e006c037819f0e961fe414584bf1b9e02047ed8dd0810335141df8fcf1a9101be00d813300a61a4434b868f04c607bc0c3806f01020a5c0b48294852f36cc7ed8d3a810307bc1b48dce80df006c09980530d1e1a940f7827304c61d2c25184bf00de36c43ae8d8e80df0be41b4804903de057407d8301010204cc029868f0dfe3734240846a803704cc02986950d0a0da40c3839f03b6342c0d58d890266014c34a8685030e0e7c68582870d221a5c347870103de0da4024815d04e6098c180819f0e961fe425f8d9f003634e469883bf1f9e34da00dc01b00de12146d042959b223f6c696428b9bca352c00d8fd91bd10a1e1b48ff884e70da40e48ff884d302940538dd084cb02940538d9084c707bc25d874b06d207241db4159860205620fbc1f722e90966113820284a3182c121825f1ca618b42ee424b844e04fa121c0bb000104fe01a8e58827b04f409f8cf2842b0854007824e847f15441c4806d0542061c3c786cb0aea0cdc644830722e905ce28083f1080a2eca079cf9701be03cc39b86e9001e0c8c55940f3802214040c680f30032003c559852107aa37e46278f130c3a28ec84a8b3102e6096462c86290a5903ce0078ab30a0214841ea8f971bf2313c0c68f13002603cc07b80cf124226d480286e50e66090c117823f1475090e62c877102e616ca11fcf97019a033c62c828f168508f6003844c847708ec26684cf147108ee2e88a18846327f48d88a3284574b7445542258c8e379c6f7864b1b8d088e29e826c843f4ab420d8102841708d415e42099dba02cc7e682808407186400f420194e2076445d41f1849e4a2c88741ed938e03ac61441e9984a03ac4e141e7944a03ac4a440f58cc20c5418b818d0a4603d408741df92920394455407d80fa292a0ddc317248906e664a80f48367042401785268053042401441a7862a095c10c82212641035e08480d682d70c5c065816a83472b1c2f28ac08337133c7e34191862620020c5d0170b69060e14e8c5b0a2a2f5a0bbc313072620020b9c1f1178505ae12f835282c300c41274159857241420a6c315239d04ee189828a822b142c00c404180ee010202bc077047e015c1fd8109006d03d67ab88b081df1bbc9998bc481a304ec05dc00f0089020e0b986bc808b) (ReplayFast.packedGroup 6 0x217c01782df05f619b4078834501e6030c0b185c7047903ce49481ab04561b5c45540f19b7e363411540c7800643c483a8b3a811f094c093402b8056023c09683172485023e007802b013e044c00380150026011c336808f000e00543e6914f0815023e00983ff0c3a4a2a015c09f0a1a04b418b80070026003c0899269048a37040b5835f02224a9c2e980f11cca09d4015805f016e1c5c30e808f02260a642ca80f3018e0a940858225115103ce04980f31ab2042c65340f38a92153407940f1862e003c0898245025a49a42868015000e004c02384bf04be0d5c0e48dc1019a09ec17d8ff308fd031e07e80928187114c09e8144813f027c4468013013e005408180f12516187498b409f86c20c5c0968351037600540038b5d002649a402384bf1c860724165809f017a0a02018c1e30062183410186190b820fbc62240318c2608e43068031001e4c0c063838b03c6492c061821b0c3204ba10dc5090ae23dec7a18f012192186425c412fa42e091c0978e630cc20d2c20d8e6108fa14e2018c0311616086c91e841b105216ec331421ba606031c1c5800f0186485c7eb40c783c6184c798821b018e003c3bb80c38b32089c30d80c304b700740fe40c38186038c102811304b635ec7a08c8c84b700d477b86d881872d5406190548437031c32f81292485031e0f180c708363984306861910ea19ca0f1c2c3057a078c1fe83eb1052203c096850d06ae14cc12d82b883c7098430d83fd07d620a42ce8663057a183491d821b03c6331a130c261057a184c306914b05222f52161c261057a184c306808f17a909861fe83eb1052108c2cb8261090d0af61fe83eb10520e4c15e8bb92476186c3068ece857b0e4c1fa85990b7a007c5aa42bb86024542048c09111d6057431e82b8856b30349a68b2e822b107c93481150a69077e0ef89da80cf019c0c68e5b0a45051667481451b290ace0368168854f152426a85ac853f004c0038e9f107d03be07792a6853b17a4049429b815e003c02980e921ae0a5214bd2cb13790a5616692cf25a902be057892d12460a2e2f8802e84e714049ad416382c6362a11eccf51bda365a085c10b10fa22640eb88a08217042c263893882a336b471781511b0d03be009864d04790246048863b02b900ae7a4802b022603bc8384271801e0daa11fc8d9001e050c11f88d104e2439c44b861d119209cc335875105163eac465428b84e20a1e98290de84e72f1c02880c284e301c42f385f50be2234c049839d11ad09be01a8666847f186446c802511b2007c113823e84db1d4c01286668493140c3778248833717cc1ef819a834b150484f407b8a063ffc7c3817500f60f0c63b8611234101ee03d81a48277169c09d426b8a922eba130c5a304c105361b0814c83fb03d456341c383864bd20add1b90cdd031e90b8a7280df0ad40c2402d86622acc15480c71556274c0378aad0bce00b4558826b0cce2184537402d805a031c555806b21620992063c2a90c1e0aa4016895313a62a1c00f8fcd00da322c0378aad0bd6182c558402d805a0d3c558402d830e01bc55689d30f921f2c2f586670eae1d6c34486fd003a00b455581ef14de09940ad919f23123934357862306f6072c0d780ab153e421435f817523e207f40678133235d00b600e85990c1e007c54f8265061205d40de8217005a031a037c34d155609b4121860b069a2aac13680bb14de03445438a5313a6170c3e487cb156201bc2f891891b363f8c1be837f0992134c313426d8552097c132863723d60e4c189869f197109ae0f78ab2837314040dc4265967e09b45a18265168209ac0078a5f0be20142135cb4304d609b63068b3c84d709945a0826b030a17c40688411163509ae5a1803504da003c52f90d701be061480888cf249609aa136c00f0db2297a135c26b0c1a2cfa135cb43161a003c59e85f504d6297c873861d13d909ae5a18b0d16362cf4134c3df0bea437a132c60b167d098e17c8784849b03944da423f801e3b8c0a141fb8c1a00720a1c34d1176230c15481ef116e050c30588c08287050c7c788b28287230c0a188bd21c20f541f18f311169050e46185f103f622d43ea88b902860aa20fdc8c30be222bc73388b909a200746cd861105ca22520f7c777017507a648b8c0d0a862eea0d5c8ff2556224a04dc619013503d615480458c1a01145e38ab0808b03d455c82a9008a2a6c90287d5151a3e3c55340f5957203d403892bd1d4103d60228a9b0a7a2ae433587510e364414154804515362ae43ea8a8d01a23954049404583560114001822701ea07a472c8ab883d306ac0228003048201144ad81ab151a276403680031f9a322c07ac045006a01ac0128ab8808b299473380f5008a2ae40edc60d01c5071e2cc911e81eb011455c81ab013501160e38045006a399c55881ab151a3acc460854b0cd61d6439580f51502455c2ae905081eb3acc2808f97192a03d407b86c70551071e0d58a8d1cce2ac453b8eb3118207642a581c70cd61d643958baf0b0a024c2ae8f3126de0f548708abe838f16ac75082ef208106b6378838083572a9c7c782a8833f075c832866b06f61a9c3ac4131826203540fd4053a082014a0c2c185143a18446094185833e2db43bb8c13033e2db460b80bb0309067e60b800f152606ac60a819f0e3a303a0cfc19f182e)) (q (ReplayFast.packedGroup 6 0x2a8207dc00f03f503ce0078aa901e603c653680f105ca274404d8aa101f603f65e3802a81f7003c07d82a881e7003c03885f10c1a2a82078c00f0552003c5548d9b1fc618843068aa101e627440788a8501a203ee0bb8a5c81e3134407840f38c421cfc01f40f1801e1cfc01640e784b2009477140e186c2330a06ec0e9215103560a68bb0819f0d0c06a8154819306fc1a18f7a80cf00ac035857d03b9001e0c0817f000e039a020c93300ce08fc02088e70b56032449a800f02860e24308822b0f22346c01740c9847e010411b88e68083245c499804100cf18344944041801e050c2d580c911fe019c48683e310a6037c6bd8041073e003c4998eab02ea1844138822b037a46846ff406780ce462c11f4067912603245e38921001e050c4998faf04aa019c06f89d70bf6216406781ab051e08fa064cf8f126502be547895d00da276a030c00f00c100ae062800b005600fc04e80af04d22822057c0af005700fc03580c501a200ac4f380c90aba1e7c50840c9807e0344121802b013a2814509854722ee182c11d402b818a02ec01540c581a203140c2809d173e024c2fa81a4818b027404982e701a2090c01f8123015f02bc2fa805a815f027404940a58c22090a04ec03f048618442fc92bd01a2284451590e107aa0f8c7988a1a80ff003c08b40778496000a025c07b1f5100fe2d58073007e08bc87380710bea024c30590550a7a012c95e8294809701cc01f822f20aa152c8738071006a182c2d585f5012601ac2f88eb31dce206201fc00f007e012a02fc64f2036160a025c073009619ac02f81ef001e437c1ea82a900ee2974536807f150a0344858886103f901fe335875b0dfa003c39a8a9122a6182c0a1919503f901de007804b0552437c1ea866b0ea2017c0f78f8f00ee295453483090e6a0e9c53580930a063ea406b80f719c101de039804b0cd61d5c344805f001e0aa47c7875b0dfa01dc30580f480ef462472686af06f613440e581d914b242140a1830901f604e202fc00f00d604fc113805e80eb183c001404b80e6003c02582a10b5614f42a3854b0126050c03a894f1e261404070800280eb003c039854b028614f47598a5b23162a42039c00f005a01cc05280ba80e7003c016807321ce42e403885f10bea037462940738776003c052802c8097061c035803521ce012c113800f030e017e08b80028097061c09f806a808323640748b2e8057005413b401393262da40eb8bf080171844004c04d002a0024000861d0016083c004861d0016000c12080150012090c61b400b802a0024000861d0a023acc0b7801300960be4003800b036601dc020820b06e201d2009c0150012000430d86170c3a3acc0b7804d056e00ac7598001039607cc0f282431cce3a6c038866b0eae1a24049800102ba188414982d30262004c475855d0e9a31340bd864e8097012c759804d002a0be401581f303ca057402f8293032a09ea025c61b0c3a0134280821904423bcc29382f900fe00aa004c01500123acc622861d02dd00ae75983b9077a06c430e861b001e013400a85010f0a0ee40208cd90a4e03dc057807310e6004e04e804a801303145aa80090c9a00aa004c04d0012004c00b83191f2e03fc69980c881cf21ec0738376818b1874007804d0a02186c187404d802a031436f804d001e3cc41fd83f9018a3e5c3088f22809b013430b85010c22056c2bd8f31018a0054291935b08b2107c07b83e9037229d410e8334815f48cc671404d9cce185c00a8277009a00bc00780c5015e2aa4533918b0ae20952057cf3107aa140407883230dca1ccc741861118dd01360628f3107f2003c1fd83e91e260054280804d15762e444948c4f169603c475c837b130e30ea026c04d015e313462485eb0db203c606f8522815f09c4660854b015e1b6406f8630809b050c01681fd00a608040268a88819b02ec59940c5818a3cc2063c0011889031630880c507d214049b980c709ce3acc1248b36818f0fa432140c5818a0fe4280821900ba399c1f48eb3002a08d4081812525e63c2c0af8369053e4cc2062ceb31e26000c015d3811889005606286110056186c00a8f310a0208640fa8f0b025a0baa062c0150c361404888802b0432184406281f51161030e01580c701864ab4280932707ad030e7c492ad097e0f2c215401581863cc400a80c79f2e053410f4015802a030c30d8ef31761005606181290a023c4c798852308020052061c6110a02030c7898f97013e03dc64a8f3107d200649c082211ba5027e7cb85010a42063404f40c39f2e186c01586110a02415c061821d018e16a41e28f30818f097c061c0c3018b187430d850100560afc69440c38c22186c01590570c3a003c9a38109078e331200ac02b0a0214d429983c12456140482b8105117e005204fc00f011f0054087402b9e620c5c55b831510923d0c30887de802b04b400a850d20410056015809f001e044c1fc8317025a14340158f0b011e003c0098015251618440e0408f801e030c015812d24d2116422b8007002604542868f0b0a6610b404f811307e60fe4001808f00060d7c0e5812d062e03141a88cf90242072442f82f7015d030e015812d24d21164003850d0a66027c066801507aa003c08983f307f2030c1af8b5d02b20a02061c12d000e004c08a850d1e16081406381c90006) (ReplayFast.packedGroup 6 0x2fc86f411b8c3a0332086c54102510406822818501f7135402f40b58c3a00d405a40cd978e038c06689f1007e2d1a066cbc701c603340078a62819f183405240cd8c3204b2058c035016102fe1f18be4816302c452e8101166502ee30780a4816f17dc02b40b19dc62972054c611014b025400040a3804645a2048c05714622e044d584d505ca4332031c00b000d008e04a8389001a2074622400d801a18dc3388389012a4bb459d400d804602541b48041075e072c007809125b619c440e8f250ce602dc0f980b1017e18842ae8b3b0c2200340318be9012a029405189c90566292a052c9b5261228ea051c4d1215203ea031c1fd014600b2006c095001e0ebc792881d0ce619c4020802f19b635ec0ef8501038645741bb865f019e1814031800d01472a3c05784d11911003606f80e5238a264c4de81730019018e126802c804f2d2c1178a66804718340118abd05f23d8c1c68a7f016e0242011c095005e182c007839f014a02a495b8e190176018c13f8023004e359412782150146083470a90270509018e113821300c60abc81389db14861e4452540bb9c320a0413c8e030046018c6b282111c29029605280a986020242052c0950c164d9c95b80a5050209e401180631959029630580a50536003c04a93671d0a014c0e58227064e1b9c35d80cd22020a5a052c1f901210256054861b012a18640544095812a18340544095814a025459b40a58152007c05281db01520e24338878f012a02ea052c3890ce21e3c0548095014a02ee0e1860d1d4d02a63bb80bb012a02a461b40cd83e60242054c0950eee02ec59980a907120aec04840a9812a02a42168056815302a48de80950eee0332054c1370272369c09b8777017604340078095012604e408d86690eb21cac16f814106221ef40544141860604e208dc0bb185904360498e9b05fe151c28087870a423e5c978927d01be046c68a814f021904e609c80950eee02ec5998369256d04f63058c36815302ec05489bb24b2249a09cc777017604dc74d8ccd00e2182c1624137812a1de405d813707122cca09bc779017602543388637186d02a607a895502860a9c01640958ae2025200dc01b015102562fc80948263117c1324095a69a025482880bb168d02563bf934d25da3d0c30c800f012a12f4844412f8a8e14ec606410f82ce3712056c0ad094a043a07ecb77025e2dbc12c80fd006a003c7718a6a825f003c535812f16ea03f45bb871d13ee2dcc0bb8af881fb2ddc0108b7701fa2dba097c60b16e504b601a8141003d04a62a38184815706bc25380ab024f0e04092c6f1021d048e594816514b5048610c81f08233089c08ac0351dc504460888b2f23163032088c2b5178e06145bb89a103ae30a4088800f056a2ddc54e86e3045e183460f411186f6207460640078f1e3a9c1c4934d01c611ec2bd817f21fe001a030c061264500e60308038821f0184350410d9c46341c21f81508217042c01f825c820744b455140f38a8646b202bc00500ae311c305800500ae311202cc06d10e1015e02c80570c26182c3bb80bb186d016602c8056814b0e240fb40598eee02ec61c861900b1015e02b8b39014a040c59940a58636003c52e90e70c2e27aa039ca1b007e301a034cc2d00e6289a02bc0690c3a015a034c057001e01a430a8089987204dc02e40698c261834621405780ae01a400f80a50726022433840a58002182c0348059803e089c007805880d301a41dd8a2f187202765e3803e80d3003c01a805d216230dc858800f154a42c401a867880bb2a9c51790e71871015e049805700ba01a401a8617187230c45f387d50016302a034c02b0002182c61c405d80ae47ec000860b014a30e202bc05d02ee015c018405d803e089c00780010c1601660128ee3154d001602e80690136001202bd1fb0001001602e8069178e00143088c36800b024c079809d021a184459b809d0be2187402c83930db2437c06f83d5000a015c29e854b04ce240202bc5f117ca1cd46044005a2960a3402b800480b317c402c410d84ca05dc61740fb8e4a1d042c381cb0ca60b7c3c24069820e017607d805d020a28c45c080f3187644e48e2837b005e19c431b8c4480bb03ec08680f300ba1c7404980690c42043c5bd82e5022200d47f141118e3a2dec0008adf0c6e054c033410f84060084044d14b05ae18343f7406980d20e4c33840698e3a00040108b7b15be019c2f592bd1869019e03082e50e3a20f4771910d0db2199c7f18d9b04520b241bf80df0ea21d6c25386cf0dfa1abc0e580ab0d421b34144885500d2063c0d489a480bb03cc02e80e71451017607980fb13f2043403380fd178e01841c985f1140e199c3ac872b0eae1a2417182e901e639641198a27011228ac516810f0c4640ac1d081cf03b23c0c44f805d06c233ea087d32b0c1e2842044c76b1459019e2f890df0ffe1b641ea83ab0746037c03081af0be21e9c7f18d9b0592129c05586a101121bc434283810672019c29490111435043659d80f3020627ac38e8b3281f703cc04980fb01ce04163068c448207183459b40fb81f630ec081810512220da45888b32820701c42f58103186904168088051180d03ee07d80bb146208bc3c8802f188a040e31b81a1257e19c408c838900c503ee1af8b11167617c408640f3801e2aa407980fb03de))) (q (q (ReplayFast.packedGroup 6 0x89c19c8001063e3b8c2f585f71716024c5bd805f0c221a1a028c615067201ac0028977171e014407e800f14e240443f680eb201623845c186d90a8217ac0498b8b09ca4a0a028cb8f1e26024c2fb8051008b003c5384005867201ac002800f003a011402986670eb61bf40058e670c2a01440404053803a17bc09a4045803a002c00182270672000400e800f000a170c035803d017601142f585ef00a63a14520832100da1b9c35d8057178e3ebc62680df10b101160018227001e0ce403586671dc61d444ea8a89008a1b3c17282b0807b0ce41dd40058672000401e8005001e00740d0860f0c22000c109850103e10016305833900d6003c55a801d136e317c16285f71e262fcc001822706421b943898005178e3ee462483d509a24bf40058a3c807b00f419c800101123b8a01ec339001e01ac4aa8ab5000218dc2cf8157005a00f42a380d880e717b42fb802e80e31794145406f87c6062a02dc0bd040d0156733801c8073015401c809307c2003c154801d18b2271c0f687c70a3a1c7c3749148807300c401c801d06d22c445aa4039801e0aa400e81ed138e316421680550062010498d80dd03a61aa40a3814b109e08bc116823314922af45798169023a1e6405083db007100c60188055803a30a2018c00f0552007462c8b9b138e075c6e2879518890076007805b00e200c400e8d85055100765e3801f0062007401f805b014a09bc3a8872f00e240644a3861d131d00c602d801f133a02545e3805b014a09bc3ad86fd102203f200ec05b003e2f1c00780f900b60294137875b0dfa007c5e380950c2600740c280fd184e26740eb86af0136288200ec61300b6007c01889c500b6184c007801f00620074808888f00b602941b0826f0ea21b8400f800f0f820152018cbc700b6003c018807300de00b2039c05b00e23612018c0a500e2003c07a860700622f02037c7ed0039016e02d8073003e022409f405b80e609bc3ad86fd0eae1a240378177216200d419c8095003e183402d8bc7001e020405489b7135a25dc3c689bb128602d48cf91610d5e13642658625035e049a040c08103f902a605487ed01fa30743ee8a1e815336140c24073803e183402d8bc7001e01cc30580a8817701ac0768ee312a901ce3078072810346cc0408a70816b25dc726894280e7003c04a860d003e016c5e3860b00d601cc54a805303fa2a248d9822280e7000c11380b51dc501be00f860d00b62f1c007806f0c1601cc054c06b005a061462689ad189203ac8a1407380e602a405ac0ed0fda0a52054c07300d602a4333407380d62982037c01f0c1a003c3078003044e01ca02dc05b0c1a01ba01ec1d720ca00f484c406f80b6003c309825b178e016c052803101262f1c0868095014a016c309826f0eb21cac038801f016a01bc3f680fd03ae162426a8c26816b27144d8897b133a3d3c13787570d1201c48b3861b0255016e00f8bc700be024c08680b500e2016c05d89b9012a2f1c086806f0fda067c07e40bb812a003c038802d12aa067c538405b816a02940388bc700be024c08680950176061407e80bf00b6067c00f899f0c2a262205dc0b5014a09bc3a8807100be047a05ac05f012602d401a826f0ea202ec8228bc7007e02fc3058a2302ee2cb205fc095178e03f40c2826f0eb21cac3ab86890ea200d4086801f09aa04042c4839303ae25a205dc0b504de1d6c37e87590e562f1c02f8093021a007c04a800f018a02ec01691b312aa02fc53840c5812a2f1c086801f001e061407e899903ae02fe069858909aa3c9a05dcbc7016a007c02f8093021a3dfc07580bb128605dc4b640bb803e02544bb8bc7135a09bc3ab8689006a043400791670c163c9a05ac0b5003e2f1c02f8093021a022482a40b5801e025400f806b178e017c049810d005a46cc54a8a711ece00f437940a98ea21b8486a4089844e01d202fd2bd00bd01ce09f812880bf007c02f8003044e003c0528069822a0aa202fc42d003e003c95e80a504de1d44370805500ae0e4c189861d0a124574831405594c64614191401f80e60154052860d016a01a400f821700aa02a400782af02c23e8c02f401f80d2007c8c5805f80aa2f1c02f8088816b01a40ba8055178e017c052860d00e602260448057018a17dc61c408980aa2f1c0628057180e07fc5f1407380aa02ea034c08900aa2f1c062807300d2025402f80a5016a19a43ab8265163a1a245a480cd25b200ec0c440b5978e015406280730261022602a80a880d301540348f8f014901ce02a80ce80d30154052860d00aa2f1c0628b3280bf015430580a480ab02d430580bf02363aac05a8177178e01cc05a80bf072605dc755811b00aa2f1c13787590e561d5c3448035001e01a404480570a7a03ea02acbc704de1d6439587570d121d4401a800f00d201cc02e80570a7a41140bd805e806f06740db803700aa4a8208dc60d016902fe05a860f178e003c05f811b044e099429e812d20aa2962096c0bf001e2f1c08d822704ca02d401a87d50c1a04a601a8ee314c1046e05f8bc7016a007c04a861104ca09bc3ab8689006a046c091cb1d1692033496c411b84de1d443978035007e40644f340cd93de2d241728afe817f02d413787510dc200d40078a5b0642089c00f8611024502d605a809b019902d606680b51d56046c61b8c09006a) (ReplayFast.packedGroup 6 0x28a011cb4b0c3a008c131406180822d2c5fc800f15760e2401183b905be0be45218061009226f2030d00500da1b9488e86d302ce0ab4141838906ed017e8c58b4a80370da47fc801b0a4a0e3c0cb866e80bb01444de4057a1e2007a028c0491695012e30791bd000d01268c5801e808b4df41324037855231bc524881b1735009601b860d006e003c01280a7055100de00e8037012617d41434037812a024c00e800f006e2b44538800500aa2e0c2a3900b01be007c0258afe806f00747338037012a00740498ae70016278401e8aed008a2b2201ec547228d00de01b8055012a001400e8093007a002c7598a33148208c4050403d8c2e07844f74037812a001400e8eb300aa007404a8005001e3a6c01b81432016037c7d0823f00f6007a01bc09500aa3a6c33480010126183c30587570d1200dc5f58c4d099e211a01bc75b0dfa1d64395826b232a2fda010d11105e9007e01b8613027a015c028801f0bde00dc00786670ea21cbc6a180210c2a2a12010c01f00ae01442f780370c2e439c3058a2c803f008401b8051003e185c0078057009200f401b861315be30d47638393166501262fa825102063b8c551403d806e0144030803c806f017c01b805d0092019451680510e3a30da032c05d006e01940288061000209bc3ad86fd0ea21b3c5be8a2d166e458415583131f95019612c8050809300dc024405d988600de028800f0c1a00dc61c861100ba17d402b403780e601440078061006e03c202fc02100ce014201bc05100be01cc87380570042007c032806100ce27ac03b802b04de0c4c09d914d0ea205b40b883a700f228442008037013101de01080511cce007a033c00b003d017e039860d001e2a840308b7b00a21844514806715be2f1c02f4073816e0142032c051016e089c032822700a21834007807f00e609bc03b875680ff01840078a6d0c1a2a8403f8a8500ae066c172800b13a101fe00e805080ef412c550407380a203447718aa080cb3b8c0284061812a014608380510c163112028c00f1552041461d8a31045e01445f48c4700ae0f7c2f98f4a80a32cec3d1802180c20084028860d1875014603080510042311c02b860f01020242030c0211889014e0a6864c80a300840078aa900ca475c30980211876015c01785e90936185c5184021803a00840358077004201ac1378751006a014c03f934b00a2002c44f4051804201ac01a826f0ea201fc9a58e59044e193402889eb027628b2028c0890c222cda010c00f00420d345504021804226941018227004a199c3a886e121ae0c9a010c0611bf2000c113811500a20082030c05100a600140398b7b107a244413780350eae1d6c34486fd010e1934106809b1452185461c86af1c9a467c8b0836104ae07540e6806105921b0465a409b80e6014c06189108113004407f8f96810f01cc08c800280a7015c043800b014a026c61d805300a22e040e8808901ca28c411783270dce1b8435d86f50d5e311c30a910117d1026e02880a500a62e040e8808901ca18645f485fb033201b404d40a580a63174044c00f00a6014453681d115521534028800f14da0194334875b0dfa4e341d24087801e021c00e8aa8810f014c62e808707aa04cc029800f05c210b40f487931819021e0298051003a2e0460681d101ba1bd40448c3b0c26021c623409b8c3628c2044c053003a003c09982e1085a07a4606811307c2360a029c0531356003c2a686690ea21b846da895080a726ac007854d12a2014c7bf899480cb0224619805100ca0114132408981123114305806481130144032808901360114039896b16661fb401f8b25002a27aa04dc61300c902260078aa5001e297403280890c2601ca044d0b100c901ce028800500d62b7a032c065167201940288afb00e601944b581d700ae028459d407384ca0196039805100ca031a039c051001e01cc032808915c6311c04d80f481130144007808914da2e04567809b81ce0012044c05701362b740448ae4814313542a387f28137015c028860d000a30ec61985f303ae135438282e50123184451840898bee199c0eb84d502f9021e30d86af146101ce032805112ea25844d189a91356001413687430c3624fc02b85f722cd01960328c4700ca30cc032808700ae13541c9831300a226ac0eb8c45032228c404882e5025e1c146e08072810f01445c04065803a005402b839300a200d40328b7f186226a42a3819e80cb015c13787590e56014403289f9144e052449f406580ae09bc3ac872b0eae1a2401a805f16f2151c07d405f80ae09bc3ad86fd0eae1a2401a83391c9a467c357916122ce129c26b82c9035e0e0441b812480a70394074899480a31ddc04a8053187601440078aa900be01945184081801e2aa411785f313562fa41ef806d038901968e2802f188a18dc33883891675017e0058051012a014c61d800f155226ac606805707c217cc043822f14620a8c61982d901e60102029c09500a618645f44053812a186c51889ab001e2aa4240806d00a630cc0b4804106d2028c59d4053812a186c518809500a6399c606405380ae02544d5800f155201440758305207e1c42028c05100a6311c0358c3880a7025462282371675014604a8613188d011600e83bb072619c488f800b00ca452a002c3390002182c19c806b000a01440018045171e)) (q (ReplayFast.packedGroup 6 0x3c00690f50c1a3f340138cb2801b0024017801d005a000c0068bc718fa011404b8040801300bc004400b87c64c140144005800a00a2004c0490046005c004804300aa002c00940178012002c5e38005002e014c035803d0072075c0274017802a00240058bc70026016402e84d1004a0b9401a805a80272f1c002807b01d60c7c2fd807d006a015c01f800302ce01fc7b0806d0025004630680008013003c004800b806a1e3a004c051006a0022002c5011f16000c307800f0a02007c0058021008e0484008800101020014104801703fa017c037804300aa07ac03680191a9e03046a84017803e008402380170c523fb40194005803e00840238017000a3acc47a80328023008400f80470a0201340c68011002e000430a80031b822054033404d8042007c1e340478042011c0118e67002a01a2023c0150042332c733802309e900ce00f8d2900434c0c28085211f2e0134280802107d200cc002850100ae00d42998531008e15fc0394005803e003c00280158c1e000a002c0611f2e042407b8063002a3cc41f48004802b01847cb81090a02005400b88bf04be4a044c04015802a018c0008f9701be00dc05c804b218600c2030c0611f2d00165d3800480c73e5c02480619e620354030405b8cde19cc310837b011500be3088002805b00c403680368033399c01a8023003213d42808491007d006601683fb07d2115c28085351f2e032c5838019043a40ba016c02d07aa008c01783f90b4100b61ea802d09da0fe4017c001001e01d47e9800b00ed00b600b801f8c1a000a00bc02f053a0002004cbc7003e045c004802d03ae0cc400b806322321aec37d80230105007e016839f0662005c0b382a9004607f4172801f00c601e4268805b197a43d4641401f80fe007a041c6af03f902062f98092803f156400f407f88e6007a03ec509003d0186019808e80b7008c046800f001201e402881d70166016c7ac8d468027018c03080130646008c37091c300bd008e305800280030004011404580020112013c001004d01ee000811080f30004057404180020102009c001002500be000802e80ef000403e40758002068a037c00122bd01ae00081e680d300040c140678002428a032c0011609018e0008a8e80c300045b4405f8002300a02ec0011325016600089b480ab00044e4405380022522028c00114f1012e0008a6680870004525403d800228ea01cc001140500de0008b22806300044fa402b80022d5a014c001165d0096000897e803b00044b840178002276a004c00112b9001e29f806e800700040048b9b178e2d54003861b178e000401180091736000c01c806316a900260008009178e3162004c00300120e7c2be8030801300047338c590012000400782a91492005c0008003138e075c007839f0c26311488a8036802f0004011822f1f4e20d4622400580022d52001c00116aa474c000c005002e0074000800300a60162002c0170002000c00e806500b1000600086130009000601280cf000200740e380250c32009406780170051009601280950056183c0218b8d004a183c015803d18c5010e012802b0c1e017c51f403d803a009402c8f13012600ac01e805d178e2142012c0170006001602f801d001e1a1c00f4001802e02540158025000218340028ac8804b009430c8043005600947c78b468087017c0304025978e005c001822700be003c13280250c1a01a2014c003044e012a00bc05500ce00ac01480170086187451f404380ce00ac01482a101c62d1a01ac571003d00a6307801780a2183400b402584de1d5c3448035012a00ac09140178092014400e8017004a14040d38eb30016399c049860b09ea01842b890f11e86010c0418fb5209e00a421d834719ae0322033c60d00a3014400f8017004a00ac7558b4680a3080c0078227002e01a40124017803a013400b802b00ce01ac599401780a2007400b81b880a300746f8850300ce02540288f15004209c47988f97037209cc039c21d00e5014600e80d70a0601447cb801d01ee1b1a039c45904f901ae00e805102f2007a028c095003a3c4c00080510626158400f405180a2019e00780950c1a0004101822700d1019604f801c80c3003c058405f803a017c026802480bf005400e405d867200d413787570eb61a2437e919f1c9a1abc8b082c901550166789802480a32d1c015c01d001600aa025c00f00d100fe2aa801e8057025404e8055001e00fc015803504de1d4439786e1003a272c00f85030b5e445c191403f807e2f1c01580351cb2089c00f8eab00e900fe5e3802b04de1d6c37e87590e5600d419c85ab007e0144071810b128e229c4ff87b1146e0e941d5854b05ba3ddc16081b500950146028806b006a0382028ceb30039012e0d680ac8047012c020800f157601444de80e500462e440e8804f8bf6064c0b380568097013c7598c650096182c633404b80462f1c06d89bd009e313c0258bf90c8a134402c84f50016290c652806d266a322202cc04f137a012c5fc800f00161404521937300da021400f8c8509520eca027cc1f009e1844632404f80ba003c55d80eb00962fe45e38c4f00462e4452185fb00b1012e5e3801f00be012c7898503009e3ee4008818d01de3cb487988130855012e60f802300be036c4de800f1576043c87840239696008c025806106d2) (ReplayFast.packedGroup 2 0x2a0024000802f006e000c0088065004600ac5e3826509a200c4007804b00164504038876b007500065e3800904ca00bc018800f006e000c006801b0c1a01040008027000e0012006c023001200ac01b8bc704ca134401780310006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28790 : (runProg 6 (evenMask 217) (s28790,get4 s28790 0) p28790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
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
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h69 h84 h107 h108 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u63 := (R u127 Z3211 127)
  have u124 := (R (R (R (R (R Z3118 u108 108) u116 116) u122 122) u123 123) u128 128)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s28790 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4451,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z805,Z5244,Z805,Z805⟩,⟨Z1756,(R Z5747 u53 53),Z1756,Z1756⟩,⟨Z2757,(R Z7526 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R Z296 u69 69),(R Z4737 u29 29),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5360,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1924,(R u61 Z6055 61),Z1924,Z1924⟩,Z3325⟩,⟨⟨Z480,(R Z4860 u45 45),Z480,Z480⟩,⟨(R u84 Z1225 84),(R Z5516 u29 29),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6842 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3642⟩,⟨⟨(R Z649 u69 69),Z4991,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5630 u45 45) u124 124),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2472,Z7147,Z2472,Z2472⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4539 u53 53),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),(R Z5273 u53 53),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1797,(R Z5779 u53 53),Z1797,Z1797⟩,⟨Z2825,(R Z7749 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),Z4777,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,(R Z5391 u45 45),Z1076,Z1076⟩,⟨(R Z1972 u110 110),(R u61 Z6319 61),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3388⟩,⟨⟨(R Z515 u43 43),(R Z4887 u124 124),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5539 u29 29),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R Z6879 u108 108) u116 116),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3732⟩,⟨⟨Z689,(R Z5019 u124 124),Z689,Z689⟩,⟨Z1614,Z5657,Z1614,Z1614⟩,⟨(R u121 Z2547 121),(R Z7252 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4213⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4631 u45 45),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z903 84),Z5300,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1828,(R (R Z5830 u45 45) u124 124),Z1828,Z1828⟩,⟨(R u127 Z2869 127),(R Z7825 u116 116),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4796,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),(R Z5410 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),(R (R u61 (R Z6555 u28 28) 61) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3471⟩,⟨⟨Z557,Z4930,Z557,Z557⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5569 u29 29),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2256,Z6926,Z2256,Z2256⟩,Z3827⟩,⟨⟨(R u71 Z745 71),Z5048,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),Z5690,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7419 u108 108),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z4274⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4679 u53 53),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z958,(R Z5334 u29 29),Z958,Z958⟩,⟨(R Z1866 u108 108),(R Z5855 u124 124),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u121 Z2963 121)⟩,⟨⟨Z446,Z4832,Z446,Z446⟩,⟨Z1186,(R (R Z5484 u45 45) u53 53),Z1186,Z1186⟩,⟨Z2062,Z6749,Z2062,Z2062⟩,Z3564⟩,⟨⟨(R Z596 u108 108),(R Z4958 u45 45),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1428 84),Z5601,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2429,(R Z6990 u116 116),Z2429,Z2429⟩,Z3875⟩,⟨⟨Z784,Z5216,Z784,Z784⟩,⟨Z1726,(R Z5725 u45 45),Z1726,Z1726⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7472 u116 116),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4474,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z809,Z5251,Z809,Z809⟩,⟨Z1760,(R (R Z5764 u45 45) u53 53),Z1760,Z1760⟩,⟨(R Z2771 u125 125),(R (R Z7595 u28 28) u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4744,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1049 u29 29) u53 53),Z5367,(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1937,(R u61 Z6083 61),Z1937,Z1937⟩,Z3335⟩,⟨⟨Z484,(R Z4864 u53 53),Z484,Z484⟩,⟨Z1232,(R Z5522 u29 29),Z1232,Z1232⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6847 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3649⟩,⟨⟨Z653,Z5002,Z653,Z653⟩,⟨(R u127 Z1583 127),(R Z5636 u124 124),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7178 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4566,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z869,(R Z5286 u45 45),Z869,Z869⟩,⟨(R u107 Z1808 107),(R (R Z5784 u53 53) u124 124),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2852,(R (R Z7755 u28 28) u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z342 7),Z4781,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1088,(R (R Z5395 u45 45) u124 124),Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R (R u61 Z6343 61) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3433⟩,⟨⟨(R u107 Z529 107),(R Z4892 u124 124),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1317,(R Z5545 u29 29),Z1317,Z1317⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6895,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3761⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5033 u45 45),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5666,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2556,Z7267,Z2556,Z2556⟩,(R Z4222 u45 45)⟩⟩,⟨⟨⟨Z141,(R Z4638 u45 45),Z141,Z141⟩,⟨Z907,(R (R Z5308 u53 53) u124 124),Z907,Z907⟩,⟨Z1832,Z5838,Z1832,Z1832⟩,Z2885⟩,⟨⟨(R u1 Z398 1),(R Z4815 u29 29),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),(R Z5425 u29 29),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2033,(R (R u61 Z6675 61) u108 108),Z2033,Z2033⟩,Z3517⟩,⟨⟨(R Z571 u28 28),(R Z4935 u124 124),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1378,(R Z5574 u29 29),Z1378,Z1378⟩,⟨Z2260,(R Z6944 u116 116),Z2260,Z2260⟩,Z3831⟩,⟨⟨(R u71 Z751 71),(R Z5054 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),Z5695,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z7443,Z2623,Z2623⟩,Z4285⟩⟩,⟨⟨⟨Z247,(R Z4686 u124 124),Z247,Z247⟩,⟨(R u84 Z1001 84),Z5341,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5863 u53 53),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z456,Z4839,Z456,Z456⟩,⟨Z1202,(R Z5490 u53 53),Z1202,Z1202⟩,⟨Z2070,(R Z6762 u116 116),Z2070,Z2070⟩,Z3570⟩,⟨⟨(R Z621 u45 45),(R Z4969 u29 29),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u84 Z1437 84),(R Z5606 u124 124),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u107 Z2434 107),(R Z7018 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3975⟩,⟨⟨Z790,(R Z5225 u29 29),Z790,Z790⟩,⟨Z1740,(R (R Z5730 u45 45) u124 124),Z1740,Z1740⟩,⟨Z2669,Z7482,Z2669,Z2669⟩,(R Z4382 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4498 u53 53),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R Z5260 u45 45),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1764,Z5769,Z1764,Z1764⟩,⟨(R u126 (R u118 Z2807 118) 126),(R Z7639 u108 108),(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4748,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1060,(R Z5374 u45 45),Z1060,Z1060⟩,⟨Z1951,(R (R u61 Z6155 61) u108 108),Z1951,Z1951⟩,Z3352⟩,⟨⟨Z488,(R Z4877 u45 45),Z488,Z488⟩,⟨(R u121 Z1271 121),(R (R Z5528 u29 29) u53 53),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),(R Z6859 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3674⟩,⟨⟨(R Z674 u46 46),Z5009,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1591,(R Z5641 u124 124),Z1591,Z1591⟩,⟨(R (R Z2504 u110 110) u128 128),Z7197,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,(R Z4107 u53 53)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4575 u53 53),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,(R (R Z5290 u45 45) u124 124),Z883,Z883⟩,⟨Z1820,(R Z5820 u45 45),Z1820,Z1820⟩,⟨Z2858,(R (R Z7768 u28 28) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z362 71),Z4787,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5400,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R u61 Z6379 61),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3443⟩,⟨⟨Z540,(R Z4898 u53 53),Z540,Z540⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5559 u29 29) u45 45),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6910,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3778⟩,⟨⟨(R u7 Z714 7),(R Z5038 u53 53),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,(R Z5680 u45 45),Z1640,Z1640⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),Z7301,(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩,(R Z4237 u53 53)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4649,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z917,(R Z5319 u45 45),Z917,Z917⟩,⟨Z1836,(R Z5843 u53 53),Z1836,Z1836⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z4820 u29 29),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),Z5437,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2044,Z6725,Z2044,Z2044⟩,Z3530⟩,⟨⟨Z575,(R Z4944 u45 45),Z575,Z575⟩,⟨(R Z1390 u123 123),(R (R Z5579 u29 29) u124 124),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2334,(R Z6955 u108 108),Z2334,Z2334⟩,Z3859⟩,⟨⟨Z770,(R Z5200 u45 45),Z770,Z770⟩,⟨(R u65 Z1704 65),(R Z5700 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2637 u49 49) u59 59),(R Z7448 u28 28),(R (R Z2637 u49 49) u59 59),(R (R Z2637 u49 49) u59 59)⟩,Z4293⟩⟩,⟨⟨⟨Z270,Z4699,Z270,Z270⟩,⟨(R u84 Z1008 84),Z5346,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1902,(R u61 Z5983 61),Z1902,Z1902⟩,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z469,(R Z4845 u53 53),Z469,Z469⟩,⟨Z1210,(R Z5503 u53 53),Z1210,Z1210⟩,⟨Z2075,(R Z6789 u108 108),Z2075,Z2075⟩,Z3611⟩,⟨⟨Z631,(R (R Z4977 u29 29) u124 124),Z631,Z631⟩,⟨Z1490,Z5612,Z1490,Z1490⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z7049 u108 108),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z4002⟩,⟨⟨Z797,(R (R Z5231 u29 29) u53 53),Z797,Z797⟩,⟨Z1746,(R Z5736 u124 124),Z1746,Z1746⟩,⟨Z2677,(R Z7502 u28 28),Z2677,Z2677⟩,(R (R Z4406 u29 29) u53 53)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4530,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z847 65),Z5265,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1792,Z5774,Z1792,Z1792⟩,⟨(R u126 (R u118 Z2815 118) 126),(R (R Z7695 u28 28) u116 116),(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4771,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1072 u69 69),(R Z5378 u53 53),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u118 Z1962 118),(R u61 Z6275 61),(R u118 Z1962 118),(R u118 Z1962 118)⟩,Z3382⟩,⟨⟨Z492,Z4883,Z492,Z492⟩,⟨(R u121 Z1279 121),(R (R Z5534 u29 29) u45 45),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R Z6867 u116 116),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,Z3689⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5015,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u127 Z1597 127),(R Z5647 u53 53),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2538 121),(R Z7223 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4191⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4622 u45 45),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z894 84),Z5295,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1824,(R Z5825 u45 45),Z1824,Z1824⟩,⟨Z2864,(R Z7808 u108 108),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z366 71),Z4792,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u118 Z1118 118),Z5405,(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R u71 Z2016 71),(R u61 Z6471 61),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3455⟩,⟨⟨Z550,Z4924,Z550,Z550⟩,⟨Z1341,(R (R Z5563 u29 29) u45 45),Z1341,Z1341⟩,⟨(R (R u107 Z2241 107) u123 123),Z6916,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3784⟩,⟨⟨(R u71 Z736 71),(R Z5043 u53 53),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5684 u45 45),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u118 Z2592 118),(R Z7375 u116 116),(R u118 Z2592 118),(R u118 Z2592 118)⟩,Z4263⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4659 u53 53),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z947 84),(R Z5329 u29 29),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1848,(R (R Z5848 u53 53) u124 124),Z1848,Z1848⟩,(R u118 Z2920 118)⟩,⟨⟨(R u65 Z430 65),(R (R Z4824 u29 29) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),Z5468,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2050,Z6733,Z2050,Z2050⟩,Z3545⟩,⟨⟨Z584,(R Z4948 u53 53),Z584,Z584⟩,⟨Z1421,(R Z5590 u45 45),Z1421,Z1421⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6978 u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3863⟩,⟨⟨Z777,Z5205,Z777,Z777⟩,⟨Z1718,Z5710,Z1718,Z1718⟩,⟨Z2658,(R Z7459 u116 116),Z2658,Z2658⟩,(R Z4299 u53 53)⟩⟩,⟨⟨⟨Z291,(R (R Z4714 u53 53) u124 124),Z291,Z291⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5350 u124 124),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1919 u69 69),(R u61 Z6031 61),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3317⟩,⟨⟨Z476,Z4853,Z476,Z476⟩,⟨(R u84 Z1219 84),(R Z5511 u29 29),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2079,(R Z6835 u108 108),Z2079,Z2079⟩,Z3617⟩,⟨⟨Z641,Z4986,Z641,Z641⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5625 u45 45),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z7078 u108 108),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z4026⟩,⟨⟨Z801,(R Z5239 u45 45),Z801,Z801⟩,⟨Z1752,(R Z5741 u124 124),Z1752,Z1752⟩,⟨(R u118 Z2748 118),(R Z7510 u116 116),(R u118 Z2748 118),(R u118 Z2748 118)⟩,Z4430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4455 u53 53),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z806,(R Z5245 u124 124),Z806,Z806⟩,⟨Z1757,(R Z5750 u124 124),Z1757,Z1757⟩,⟨Z2758,(R (R Z7529 u28 28) u116 116),Z2758,Z2758⟩⟩,⟨⟨(R Z297 u69 69),Z4738,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1023,Z5363,Z1023,Z1023⟩,⟨Z1925,(R u61 Z6059 61),Z1925,Z1925⟩,Z3326⟩,⟨⟨Z481,Z4861,Z481,Z481⟩,⟨(R u84 Z1226 84),(R (R Z5517 u29 29) u53 53),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2115 121),(R Z6843 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3644⟩,⟨⟨(R Z650 u69 69),Z4992,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1580,Z5632,Z1580,Z1580⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7148 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4546 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),Z5274,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1799 107),Z5780,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2831,(R (R Z7752 u28 28) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z337 7),Z4778,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1077,(R Z5392 u45 45),Z1077,Z1077⟩,⟨Z1977,(R u61 Z6323 61),Z1977,Z1977⟩,Z3390⟩,⟨⟨Z522,Z4889,Z522,Z522⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z5540 u29 29) u124 124),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6889,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3756⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5029 u45 45),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5659 u53 53),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R (R Z7253 u28 28) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4214⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4633 u45 45) u53 53),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z904 84),(R Z5301 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1829,(R (R Z5832 u45 45) u53 53),Z1829,Z1829⟩,⟨Z2874,(R (R Z7828 u108 108) u116 116),Z2874,Z2874⟩⟩,⟨⟨Z386,(R Z4797 u124 124),Z386,Z386⟩,⟨(R u7 Z1139 7),(R Z5412 u53 53),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),(R (R u61 (R Z6563 u28 28) 61) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3472⟩,⟨⟨Z561,Z4931,Z561,Z561⟩,⟨Z1370,(R (R Z5570 u29 29) u124 124),Z1370,Z1370⟩,⟨Z2257,(R Z6936 u28 28),Z2257,Z2257⟩,Z3828⟩,⟨⟨(R u71 Z746 71),(R Z5049 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R Z5691 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R Z7421 u116 116),Z2613,Z2613⟩,Z4275⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4681,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z969,(R (R Z5336 u29 29) u53 53),Z969,Z969⟩,⟨(R Z1867 u116 116),(R Z5857 u53 53),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z450,(R Z4834 u53 53),Z450,Z450⟩,⟨Z1191,(R Z5485 u45 45),Z1191,Z1191⟩,⟨Z2064,Z6753,Z2064,Z2064⟩,Z3566⟩,⟨⟨(R Z597 u108 108),(R Z4962 u53 53),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1431 84),Z5602,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u127 Z2430 127),(R Z6996 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3881⟩,⟨⟨Z785,(R Z5218 u53 53),Z785,Z785⟩,⟨Z1729,(R Z5726 u45 45),Z1729,Z1729⟩,⟨(R Z2665 u123 123),Z7474,(R Z2665 u123 123),(R Z2665 u123 123)⟩,(R Z4353 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4482 u45 45),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z810,(R Z5254 u53 53),Z810,Z810⟩,⟨Z1761,(R Z5765 u45 45),Z1761,Z1761⟩,⟨(R u126 (R u118 Z2800 118) 126),(R Z7596 u28 28),(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4745,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1051,(R Z5369 u53 53),Z1051,Z1051⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R u61 Z6095 61) u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3337⟩,⟨⟨Z485,Z4865,Z485,Z485⟩,⟨(R u121 Z1265 121),(R (R Z5524 u29 29) u45 45),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6856,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3651⟩,⟨⟨Z654,Z5005,Z654,Z654⟩,⟨(R u127 Z1586 127),Z5638,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2489,Z7189,Z2489,Z2489⟩,Z4083⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4567,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z871,(R Z5287 u45 45),Z871,Z871⟩,⟨Z1814,(R Z5786 u124 124),Z1814,Z1814⟩,⟨(R u127 Z2853 127),(R (R Z7761 u28 28) u116 116),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4782 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5397,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R u61 Z6347 61),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3437⟩,⟨⟨(R u107 Z532 107),(R Z4894 u53 53),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1322,(R (R Z5547 u29 29) u53 53),Z1322,Z1322⟩,⟨(R u107 Z2226 107),Z6896,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3762⟩,⟨⟨(R u7 Z707 7),(R (R Z5034 u45 45) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5668 u53 53),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z7278,Z2560,Z2560⟩,(R Z4223 u45 45)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4639 u45 45),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z908,(R Z5310 u124 124),Z908,Z908⟩,⟨Z1833,(R Z5839 u53 53),Z1833,Z1833⟩,Z2888⟩,⟨⟨(R u65 Z415 65),(R Z4816 u29 29),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),(R (R Z5427 u29 29) u53 53),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2038,(R (R u61 Z6683 61) u116 116),Z2038,Z2038⟩,Z3519⟩,⟨⟨(R Z572 u28 28),(R Z4938 u29 29),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1379,(R (R Z5575 u29 29) u124 124),Z1379,Z1379⟩,⟨Z2261,Z6945,Z2261,Z2261⟩,Z3832⟩,⟨⟨Z758,(R Z5194 u29 29),Z758,Z758⟩,⟨(R u65 Z1700 65),(R Z5696 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R Z7445 u28 28),Z2632,Z2632⟩,Z4287⟩⟩,⟨⟨⟨Z262,(R Z4695 u53 53),Z262,Z262⟩,⟨(R u84 Z1002 84),Z5342,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1893 u45 45),(R (R Z5864 u53 53) u124 124),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z459,(R Z4841 u45 45),Z459,Z459⟩,⟨(R Z1203 u20 20),(R Z5495 u53 53),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2071,(R Z6777 u116 116),Z2071,Z2071⟩,Z3572⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z4971 u29 29) u45 45),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R Z1443 u124 124),(R Z5609 u45 45),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R u127 Z2435 127),(R Z7020 u116 116),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3982⟩,⟨⟨Z794,(R (R Z5227 u29 29) u45 45),Z794,Z794⟩,⟨Z1741,Z5732,Z1741,Z1741⟩,⟨Z2671,(R (R Z7484 u108 108) u116 116),Z2671,Z2671⟩,(R Z4398 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4502,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z5261,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z5770 u53 53),Z1765,Z1765⟩,⟨(R u126 (R u118 Z2809 118) 126),(R Z7641 u116 116),(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4749 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1064,Z5375,Z1064,Z1064⟩,⟨(R u118 Z1953 118),(R u61 (R Z6195 u28 28) 61),(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z3353⟩,⟨⟨Z489,(R (R Z4879 u45 45) u53 53),Z489,Z489⟩,⟨(R u121 Z1274 121),(R Z5529 u29 29),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,(R Z6861 u116 116),Z2136,Z2136⟩,Z3675⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5010 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 Z1592 127),(R Z5643 u53 53),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z7198 u108 108),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z4111⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4578,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z884,Z5292,Z884,Z884⟩,⟨Z1821,(R (R Z5821 u45 45) u124 124),Z1821,Z1821⟩,⟨(R u127 Z2859 127),Z7798,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4788,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u118 Z1112 118),(R Z5401 u124 124),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R u71 Z2010 71),(R u61 Z6383 61),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3446⟩,⟨⟨Z546,(R (R Z4899 u53 53) u124 124),Z546,Z546⟩,⟨(R Z1338 u122 122),(R (R Z5560 u29 29) u45 45),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6911,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3780⟩,⟨⟨(R u7 Z716 7),Z5039,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,(R Z5681 u45 45),Z1649,Z1649⟩,⟨(R (R Z2584 u49 49) u58 58),Z7302,(R (R Z2584 u49 49) u58 58),(R (R Z2584 u49 49) u58 58)⟩,(R Z4239 u53 53)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4651,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z938 u20 20),Z5320,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1837,Z5844,Z1837,Z1837⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4821 u29 29),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),(R Z5439 u53 53),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2046,Z6726,Z2046,Z2046⟩,Z3531⟩,⟨⟨Z577,Z4945,Z577,Z577⟩,⟨(R Z1391 u123 123),(R (R Z5581 u29 29) u53 53),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2336,(R Z6957 u116 116),Z2336,Z2336⟩,Z3860⟩,⟨⟨Z771,Z5201,Z771,Z771⟩,⟨Z1706,(R Z5702 u53 53),Z1706,Z1706⟩,⟨Z2651,(R (R Z7449 u28 28) u108 108),Z2651,Z2651⟩,Z4295⟩⟩,⟨⟨⟨Z287,(R Z4702 u124 124),Z287,Z287⟩,⟨(R u84 Z1010 84),Z5347,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1905,(R u61 (R Z5991 u28 28) 61),Z1905,Z1905⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z470,(R Z4847 u124 124),Z470,Z470⟩,⟨(R u84 Z1213 84),(R (R Z5504 u53 53) u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2076,(R Z6791 u116 116),Z2076,Z2076⟩,Z3613⟩,⟨⟨Z632,Z4981,Z632,Z632⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5613 u53 53),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u107 Z2440 107),(R Z7051 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z4010⟩,⟨⟨Z798,(R Z5232 u29 29),Z798,Z798⟩,⟨Z1749,Z5738,Z1749,Z1749⟩,⟨Z2678,Z7506,Z2678,Z2678⟩,(R (R Z4407 u29 29) u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4531,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),(R Z5269 u45 45),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1793 107),(R Z5775 u53 53),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u126 (R u118 Z2816 118) 126),(R (R Z7739 u28 28) u116 116),(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4773,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1073 u69 69),Z5379,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1963,(R u61 Z6299 61),Z1963,Z1963⟩,Z3384⟩,⟨⟨Z493,Z4884,Z493,Z493⟩,⟨(R u121 Z1280 121),(R Z5535 u29 29),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6869,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,Z3708⟩,⟨⟨Z679,Z5016,Z679,Z679⟩,⟨(R u127 Z1598 127),(R (R Z5648 u53 53) u124 124),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2541 121),(R Z7244 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4199 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4623 u45 45),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,(R Z5296 u124 124),Z899,Z899⟩,⟨Z1825,(R (R Z5826 u45 45) u124 124),Z1825,Z1825⟩,⟨(R u127 Z2865 127),(R Z7810 u116 116),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4793,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u118 Z1121 118),(R Z5406 u124 124),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u71 Z2018 71),(R u61 (R Z6495 u28 28) 61),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3456⟩,⟨⟨Z551,Z4926,Z551,Z551⟩,⟨Z1358,(R (R (R Z5564 u29 29) u45 45) u124 124),Z1358,Z1358⟩,⟨Z2253,Z6917,Z2253,Z2253⟩,Z3789⟩,⟨⟨(R u71 Z739 71),Z5044,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1657 u128 128),(R (R Z5685 u45 45) u124 124),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u118 Z2593 118),(R Z7379 u108 108),(R u118 Z2593 118),(R u118 Z2593 118)⟩,Z4267⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4674,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z948 84),(R Z5330 u29 29),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1851,(R Z5850 u124 124),Z1851,Z1851⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R u65 Z431 65),Z4827,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),(R Z5469 u53 53),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2053,(R Z6738 u28 28),Z2053,Z2053⟩,Z3546⟩,⟨⟨Z589,Z4949,Z589,Z589⟩,⟨(R u84 Z1422 84),(R Z5594 u53 53),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6980 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3864⟩,⟨⟨Z779,(R Z5206 u124 124),Z779,Z779⟩,⟨Z1720,Z5711,Z1720,Z1720⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7466 u116 116),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z4303⟩⟩,⟨⟨⟨Z293,(R Z4722 u124 124),Z293,Z293⟩,⟨(R (R u84 Z1019 84) u116 116),Z5352,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1920 u69 69),(R u61 Z6039 61),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z3319⟩,⟨⟨Z477,(R Z4855 u53 53),Z477,Z477⟩,⟨(R u84 Z1220 84),(R (R Z5513 u29 29) u45 45),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2080,(R Z6839 u28 28),Z2080,Z2080⟩,Z3618⟩,⟨⟨Z644,(R Z4987 u53 53),Z644,Z644⟩,⟨Z1553,(R Z5626 u45 45),Z1553,Z1553⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z7080 u116 116),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z4030⟩,⟨⟨Z802,Z5240,Z802,Z802⟩,⟨Z1753,(R Z5743 u53 53),Z1753,Z1753⟩,⟨(R u118 Z2749 118),(R Z7518 u108 108),(R u118 Z2749 118),(R u118 Z2749 118)⟩,(R Z4438 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4462 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z807,Z5247,Z807,Z807⟩,⟨Z1758,(R Z5761 u45 45),Z1758,Z1758⟩,⟨Z2761,(R Z7590 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R Z298 u69 69),Z4739,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1044 u29 29),(R Z5365 u45 45),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1928,(R u61 (R Z6063 u28 28) 61),Z1928,Z1928⟩,Z3327⟩,⟨⟨Z482,Z4862,Z482,Z482⟩,⟨(R u84 Z1227 84),(R (R Z5519 u29 29) u124 124),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2117 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3645⟩,⟨⟨(R Z651 u69 69),Z4996,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1581,(R Z5634 u53 53),Z1581,Z1581⟩,⟨(R (R Z2477 u46 46) u64 64),Z7158,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4559 u45 45),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z859,(R Z5275 u124 124),Z859,Z859⟩,⟨(R u107 Z1802 107),(R Z5781 u124 124),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2832,(R Z7753 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z339 7),Z4779,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1079,(R (R Z5393 u45 45) u53 53),Z1079,Z1079⟩,⟨(R u7 Z1986 7),(R u61 Z6331 61),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3422⟩,⟨⟨(R u107 Z523 107),(R Z4890 u53 53),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z5543 u29 29) u45 45),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6891 u28 28),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3759⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5030 u45 45),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5661 u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4215⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4634 u45 45) u53 53),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z905 84),Z5304,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1830,(R (R (R Z5833 u45 45) u53 53) u124 124),Z1830,Z1830⟩,⟨Z2878,(R (R Z7844 u108 108) u116 116),Z2878,Z2878⟩⟩,⟨⟨Z387,Z4800,Z387,Z387⟩,⟨(R u7 Z1146 7),(R (R Z5413 u53 53) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2024,(R (R u61 Z6623 61) u116 116),Z2024,Z2024⟩,Z3501⟩,⟨⟨Z564,Z4932,Z564,Z564⟩,⟨Z1372,(R Z5572 u29 29),Z1372,Z1372⟩,⟨Z2258,Z6939,Z2258,Z2258⟩,Z3829⟩,⟨⟨(R u71 Z748 71),(R Z5051 u53 53),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),Z5693,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,Z7439,Z2619,Z2619⟩,(R Z4282 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4682,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z998 84),(R Z5337 u29 29),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z5858 u53 53) u124 124),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R (R (R Z3092 u58 58) u59 59) u64 64)⟩,⟨⟨Z452,Z4835,Z452,Z452⟩,⟨Z1197,(R (R Z5486 u45 45) u124 124),Z1197,Z1197⟩,⟨Z2067,(R Z6754 u28 28),Z2067,Z2067⟩,Z3568⟩,⟨⟨(R Z598 u108 108),Z4963,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1432,(R Z5604 u53 53),Z1432,Z1432⟩,⟨(R u107 Z2432 107),(R (R Z6999 u28 28) u116 116),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3911⟩,⟨⟨Z787,(R Z5223 u29 29),Z787,Z787⟩,⟨Z1731,(R (R Z5728 u45 45) u53 53),Z1731,Z1731⟩,⟨Z2667,Z7478,Z2667,Z2667⟩,(R Z4354 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4490,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,(R Z5256 u124 124),Z811,Z811⟩,⟨Z1762,(R (R Z5766 u45 45) u124 124),Z1762,Z1762⟩,⟨(R u126 (R u118 Z2803 118) 126),(R (R Z7628 u108 108) u116 116),(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4746,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1054,Z5370,Z1054,Z1054⟩,⟨(R (R Z1949 u46 46) u54 54),(R u61 Z6111 61),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3339⟩,⟨⟨Z486,(R Z4866 u124 124),Z486,Z486⟩,⟨(R u121 Z1268 121),(R Z5525 u29 29),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6857,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3661⟩,⟨⟨Z657,Z5006,Z657,Z657⟩,⟨(R u127 Z1588 127),(R Z5639 u53 53),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z7192 u28 28),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z4097⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4570,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z873,(R (R Z5288 u45 45) u53 53),Z873,Z873⟩,⟨Z1818,(R Z5817 u45 45),Z1818,Z1818⟩,⟨(R u127 Z2856 127),(R Z7762 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4785 u29 29),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5398,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R u61 (R Z6363 u28 28) 61),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3439⟩,⟨⟨(R u107 Z535 107),Z4895,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1328,(R Z5548 u29 29),Z1328,Z1328⟩,⟨(R u107 Z2228 107),Z6902,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3763⟩,⟨⟨(R u7 Z710 7),Z5036,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1637,Z5669,Z1637,Z1637⟩,⟨Z2576,(R (R Z7288 u108 108) u116 116),Z2576,Z2576⟩,Z4227⟩⟩,⟨⟨⟨Z163,(R (R Z4642 u45 45) u124 124),Z163,Z163⟩,⟨Z910,Z5314,Z910,Z910⟩,⟨Z1834,Z5840,Z1834,Z1834⟩,Z2897⟩,⟨⟨(R u65 Z418 65),(R (R Z4818 u29 29) u45 45),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),Z5433,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,(R (R (R u61 Z6695 61) u108 108) u116 116),Z2041,Z2041⟩,Z3524⟩,⟨⟨Z573,Z4941,Z573,Z573⟩,⟨Z1384,(R (R Z5577 u29 29) u53 53),Z1384,Z1384⟩,⟨Z2262,Z6951,Z2262,Z2262⟩,Z3854⟩,⟨⟨Z761,Z5197,Z761,Z761⟩,⟨(R u65 Z1701 65),(R Z5698 u53 53),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2634 u49 49) u59 59),(R Z7446 u28 28),(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩,Z4290⟩⟩,⟨⟨⟨Z267,Z4697,Z267,Z267⟩,⟨(R u84 Z1004 84),(R Z5344 u45 45),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1898,(R Z5866 u124 124),Z1898,Z1898⟩,(R u127 Z3257 127)⟩,⟨⟨Z460,Z4842,Z460,Z460⟩,⟨(R Z1205 u20 20),Z5496,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2073,Z6780,Z2073,Z2073⟩,Z3575⟩,⟨⟨Z628,(R Z4973 u29 29),Z628,Z628⟩,⟨Z1485,Z5610,Z1485,Z1485⟩,⟨(R u127 Z2437 127),Z7038,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3986⟩,⟨⟨Z795,(R Z5228 u29 29),Z795,Z795⟩,⟨Z1743,(R Z5734 u53 53),Z1743,Z1743⟩,⟨Z2672,(R Z7485 u108 108),Z2672,Z2672⟩,(R Z4399 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4506 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),Z5262,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1787 u43 43),Z5771,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u126 (R u118 Z2812 118) 126),(R (R Z7650 u28 28) u116 116),(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4768,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1067,Z5376,Z1067,Z1067⟩,⟨Z1957,(R u61 Z6247 61),Z1957,Z1957⟩,Z3355⟩,⟨⟨Z490,(R Z4880 u45 45),Z490,Z490⟩,⟨(R u121 Z1276 121),(R (R Z5530 u29 29) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,Z6864,Z2151,Z2151⟩,Z3677⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5013 u45 45),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 Z1594 127),Z5644,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z7200 u116 116),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4582 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z891 84),Z5293,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1822,(R Z5823 u45 45),Z1822,Z1822⟩,⟨(R u127 Z2860 127),(R Z7799 u108 108),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4789,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1114,Z5403,Z1114,Z1114⟩,⟨(R u71 Z2012 71),(R u61 (R Z6411 u28 28) 61),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3452⟩,⟨⟨Z547,(R Z4901 u124 124),Z547,Z547⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5561 u29 29) u45 45),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6912,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3782⟩,⟨⟨(R u7 Z725 7),(R Z5040 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5682 u45 45),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z7308,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,Z4243⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4655,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z940 u20 20),(R Z5327 u29 29),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1838,(R Z5845 u124 124),Z1838,Z1838⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z4822 u29 29) u53 53),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),(R Z5450 u53 53),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2047,(R Z6729 u116 116),Z2047,Z2047⟩,Z3533⟩,⟨⟨Z578,Z4946,Z578,Z578⟩,⟨(R Z1392 u123 123),(R (R (R Z5582 u29 29) u53 53) u124 124),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6972 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3861⟩,⟨⟨Z772,Z5202,Z772,Z772⟩,⟨Z1712,(R (R Z5703 u53 53) u124 124),Z1712,Z1712⟩,⟨Z2652,(R (R Z7451 u28 28) u116 116),Z2652,Z2652⟩,(R Z4297 u53 53)⟩⟩,⟨⟨⟨Z288,(R Z4710 u53 53),Z288,Z288⟩,⟨(R u84 Z1013 84),(R Z5348 u53 53),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1908,(R (R u61 Z6015 61) u108 108),Z1908,Z1908⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z472,Z4849,Z472,Z472⟩,⟨(R u84 Z1215 84),(R Z5509 u29 29),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2077,Z6792,Z2077,Z2077⟩,Z3615⟩,⟨⟨Z635,(R Z4983 u45 45),Z635,Z635⟩,⟨(R (R Z1496 u94 94) u125 125),Z5614,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u127 Z2441 127),(R Z7058 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z4011⟩,⟨⟨Z799,(R (R Z5233 u29 29) u124 124),Z799,Z799⟩,⟨Z1750,(R Z5739 u53 53),Z1750,Z1750⟩,⟨Z2680,(R Z7508 u108 108),Z2680,Z2680⟩,(R Z4411 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4535,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),Z5270,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,Z5776,Z1794,Z1794⟩,⟨(R u126 (R u118 Z2818 118) 126),(R Z7743 u28 28),(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4774,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1074 u69 69),(R Z5380 u124 124),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u118 Z1966 118),(R u61 Z6307 61),(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z3385⟩,⟨⟨Z496,(R Z4885 u53 53),Z496,Z496⟩,⟨Z1282,(R Z5536 u29 29),Z1282,Z1282⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6874 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3713⟩,⟨⟨Z680,(R Z5017 u53 53),Z680,Z680⟩,⟨Z1600,(R Z5655 u45 45),Z1600,Z1600⟩,⟨(R u121 Z2542 121),(R Z7249 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4203⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4625 u45 45),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),Z5298,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1826,(R (R Z5828 u45 45) u53 53),Z1826,Z1826⟩,⟨(R u127 Z2866 127),(R (R Z7813 u108 108) u116 116),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4794,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1123 u94 94),(R Z5408 u53 53),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2019 71),(R u61 Z6515 61),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3458⟩,⟨⟨Z553,Z4927,Z553,Z553⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5566 u29 29),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2254,Z6920,Z2254,Z2254⟩,Z3823⟩,⟨⟨(R u71 Z740 71),(R Z5045 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5687,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2596,(R Z7381 u116 116),Z2596,Z2596⟩,Z4271⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4675,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z950 84),(R (R Z5332 u29 29) u45 45),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1857,(R Z5853 u53 53),Z1857,Z1857⟩,(R u121 Z2961 121)⟩,⟨⟨Z436,Z4828,Z436,Z436⟩,⟨(R u71 Z1175 71),(R Z5481 u45 45),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,(R Z6744 u108 108),Z2058,Z2058⟩,Z3550⟩,⟨⟨Z593,(R Z4950 u124 124),Z593,Z593⟩,⟨Z1423,(R Z5596 u124 124),Z1423,Z1423⟩,⟨Z2401,(R Z6982 u28 28),Z2401,Z2401⟩,Z3866⟩,⟨⟨Z780,Z5212,Z780,Z780⟩,⟨Z1723,(R Z5713 u53 53),Z1723,Z1723⟩,⟨(R (R Z2661 u116 116) u123 123),Z7469,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4734,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5357,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1921 u69 69),(R u61 Z6043 61),(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z3321⟩,⟨⟨Z478,Z4856,Z478,Z478⟩,⟨(R u84 Z1221 84),(R Z5514 u29 29),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2081,(R Z6840 u28 28),Z2081,Z2081⟩,Z3619⟩,⟨⟨(R Z646 u69 69),Z4988,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1558,(R (R Z5628 u45 45) u53 53),Z1558,Z1558⟩,⟨Z2454,(R (R Z7133 u28 28) u108 108),Z2454,Z2454⟩,(R Z4034 u53 53)⟩,⟨⟨Z803,Z5241,Z803,Z803⟩,⟨Z1754,Z5744,Z1754,Z1754⟩,⟨(R u118 Z2752 118),(R Z7520 u116 116),(R u118 Z2752 118),(R u118 Z2752 118)⟩,(R Z4439 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4470,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z808,(R Z5250 u45 45),Z808,Z808⟩,⟨Z1759,(R Z5762 u45 45),Z1759,Z1759⟩,⟨Z2764,(R Z7592 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z304 7),Z4741,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1048 u29 29) u53 53),Z5366,(R (R Z1048 u29 29) u53 53),(R (R Z1048 u29 29) u53 53)⟩,⟨Z1931,(R u61 Z6079 61),Z1931,Z1931⟩,Z3333⟩,⟨⟨Z483,Z4863,Z483,Z483⟩,⟨Z1228,(R Z5521 u29 29),Z1228,Z1228⟩,⟨(R u121 Z2119 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3647⟩,⟨⟨Z652,(R Z4998 u53 53),Z652,Z652⟩,⟨Z1582,Z5635,Z1582,Z1582⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7168 u108 108) u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z4059⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4563,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z864,(R Z5285 u45 45),Z864,Z864⟩,⟨(R u107 Z1805 107),(R Z5783 u53 53),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z7754 u28 28),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4780 u53 53),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1082,(R Z5394 u45 45),Z1082,Z1082⟩,⟨(R u7 Z1987 7),(R (R u61 Z6335 61) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3430⟩,⟨⟨(R u107 Z526 107),Z4891,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5544 u29 29),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6893,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3760⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5032 u45 45) u53 53),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5665,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2551 121),Z7266,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z4221 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4635 u45 45) u53 53),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z906 84),(R Z5305 u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1831,(R (R Z5835 u45 45) u124 124),Z1831,Z1831⟩,⟨Z2884,(R (R Z7851 u108 108) u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u1 Z392 1),(R Z4809 u53 53),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),(R Z5415 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,(R (R u61 Z6667 61) u116 116),Z2030,Z2030⟩,Z3505⟩,⟨⟨(R Z569 u28 28),(R Z4933 u53 53),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1373,(R (R Z5573 u29 29) u53 53),Z1373,Z1373⟩,⟨Z2259,Z6941,Z2259,Z2259⟩,Z3830⟩,⟨⟨(R u71 Z749 71),(R (R Z5052 u53 53) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),(R Z5694 u53 53),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,(R Z7442 u116 116),Z2620,Z2620⟩,(R Z4283 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4683,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z5338 u29 29) u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5860 u124 124),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z453,(R Z4836 u124 124),Z453,Z453⟩,⟨Z1198,Z5488,Z1198,Z1198⟩,⟨Z2068,(R Z6760 u108 108),Z2068,Z2068⟩,Z3569⟩,⟨⟨Z599,(R Z4968 u29 29),Z599,Z599⟩,⟨(R u84 Z1434 84),Z5605,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z7014 u116 116),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3974⟩,⟨⟨Z788,(R Z5224 u29 29),Z788,Z788⟩,⟨Z1739,(R Z5729 u45 45),Z1739,Z1739⟩,⟨Z2668,(R Z7481 u116 116),Z2668,Z2668⟩,(R Z4355 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4494,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z5258,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,Z5768,Z1763,Z1763⟩,⟨(R u126 (R u118 Z2806 118) 126),(R Z7633 u28 28),(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4747 u53 53),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1058,(R Z5371 u124 124),Z1058,Z1058⟩,⟨(R (R Z1950 u46 46) u54 54),(R u61 (R Z6131 u28 28) 61),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3351⟩,⟨⟨Z487,(R Z4876 u45 45),Z487,Z487⟩,⟨(R u121 Z1270 121),(R Z5526 u29 29),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),Z6858,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3672⟩,⟨⟨Z663,(R Z5008 u53 53),Z663,Z663⟩,⟨(R u127 Z1589 127),Z5640,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z7196,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4574 u53 53),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z882,(R Z5289 u45 45),Z882,Z882⟩,⟨Z1819,(R (R Z5819 u45 45) u53 53),Z1819,Z1819⟩,⟨Z2857,(R (R (R Z7764 u28 28) u108 108) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z361 71),Z4786,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5399 u53 53),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R u61 Z6371 61),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3441⟩,⟨⟨(R u107 Z538 107),(R Z4896 u124 124),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5549 u29 29) u124 124),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u107 Z2233 107),Z6909,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3776⟩,⟨⟨(R u7 Z713 7),Z5037,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1638,(R Z5670 u124 124),Z1638,Z1638⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),(R Z7297 u28 28),(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩,Z4235⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4643 u45 45) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z915,Z5317,Z915,Z915⟩,⟨Z1835,(R Z5841 u124 124),Z1835,Z1835⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z4819 u29 29),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),(R Z5435 u45 45),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2042,Z6723,Z2042,Z2042⟩,Z3528⟩,⟨⟨Z574,Z4942,Z574,Z574⟩,⟨(R Z1389 u123 123),(R Z5578 u29 29),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2267 u43 43),Z6954,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3858⟩,⟨⟨Z768,Z5198,Z768,Z768⟩,⟨(R u65 Z1703 65),Z5699,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2635 u49 49) u59 59),(R Z7447 u28 28),(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩,Z4291⟩⟩,⟨⟨⟨Z269,Z4698,Z269,Z269⟩,⟨(R u84 Z1007 84),Z5345,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1899,(R (R Z5869 u53 53) u124 124),Z1899,Z1899⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z467,Z4843,Z467,Z467⟩,⟨(R u84 Z1209 84),(R Z5499 u53 53),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2074,(R Z6783 u28 28),Z2074,Z2074⟩,Z3579⟩,⟨⟨Z629,(R (R Z4975 u29 29) u53 53),Z629,Z629⟩,⟨Z1487,Z5611,Z1487,Z1487⟩,⟨(R u107 Z2438 107),(R Z7043 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3987⟩,⟨⟨Z796,(R Z5229 u29 29),Z796,Z796⟩,⟨Z1744,Z5735,Z1744,Z1744⟩,⟨Z2674,(R Z7488 u116 116),Z2674,Z2674⟩,(R Z4403 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4514,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),Z5263,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R Z5772 u124 124),Z1788,Z1788⟩,⟨(R u126 (R u118 Z2813 118) 126),Z7673,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4770 u29 29),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1070 u69 69),Z5377,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u118 Z1960 118),(R u61 Z6271 61),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3373⟩,⟨⟨Z491,(R (R Z4881 u45 45) u124 124),Z491,Z491⟩,⟨(R u121 Z1277 121),(R Z5532 u29 29),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R Z6865 u108 108),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,Z3679⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5014,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 Z1595 127),(R Z5645 u124 124),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2535 121),Z7201,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4190⟩⟩,⟨⟨⟨Z87,(R Z4621 u45 45),Z87,Z87⟩,⟨(R u84 Z892 84),(R Z5294 u53 53),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1823,(R (R Z5824 u45 45) u53 53),Z1823,Z1823⟩,⟨(R u127 Z2862 127),(R Z7801 u116 116),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4791 u45 45),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u118 Z1115 118),(R Z5404 u53 53),(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨(R u71 Z2013 71),(R u61 (R Z6455 u28 28) 61),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3454⟩,⟨⟨Z548,Z4921,Z548,Z548⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R (R Z5562 u29 29) u45 45) u53 53),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z6915 u116 116),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3783⟩,⟨⟨(R u71 Z733 71),Z5042,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5683 u45 45) u53 53),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7337,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4658 u53 53),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z945 84),(R Z5328 u29 29),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1845,(R Z5847 u53 53),Z1845,Z1845⟩,Z2914⟩,⟨⟨(R u65 Z428 65),(R Z4823 u29 29),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),(R Z5460 u53 53),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2049,Z6731,Z2049,Z2049⟩,Z3534⟩,⟨⟨Z583,Z4947,Z583,Z583⟩,⟨(R Z1393 u123 123),(R (R Z5584 u29 29) u124 124),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6976,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3862⟩,⟨⟨Z774,(R Z5204 u53 53),Z774,Z774⟩,⟨Z1717,(R Z5705 u124 124),Z1717,Z1717⟩,⟨Z2655,(R Z7452 u28 28),Z2655,Z2655⟩,(R Z4298 u53 53)⟩⟩,⟨⟨⟨Z290,(R Z4711 u53 53),Z290,Z290⟩,⟨(R u84 Z1017 84),Z5349,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1914,(R (R u61 Z6023 61) u116 116),Z1914,Z1914⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z473,Z4852,Z473,Z473⟩,⟨Z1217,(R Z5510 u29 29),Z1217,Z1217⟩,⟨Z2078,(R Z6814 u108 108),Z2078,Z2078⟩,Z3616⟩,⟨⟨Z637,Z4985,Z637,Z637⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5615 u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u127 Z2443 127),(R Z7072 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,(R Z4018 u45 45)⟩,⟨⟨Z800,Z5237,Z800,Z800⟩,⟨Z1751,Z5740,Z1751,Z1751⟩,⟨Z2683,Z7509,Z2683,Z2683⟩,(R (R Z4414 u29 29) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4537 u53 53),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),Z5271,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1796 107),(R Z5777 u124 124),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u118 Z2821 118),(R (R Z7746 u28 28) u116 116),(R u118 Z2821 118),(R u118 Z2821 118)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4776 u45 45),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1075 u69 69),(R Z5390 u45 45),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u118 Z1969 118),(R u61 (R Z6311 u28 28) 61),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3386⟩,⟨⟨Z499,Z4886,Z499,Z499⟩,⟨Z1288,(R (R Z5538 u29 29) u53 53),Z1288,Z1288⟩,⟨Z2171,(R Z6876 u116 116),Z2171,Z2171⟩,Z3715⟩,⟨⟨Z683,Z5018,Z683,Z683⟩,⟨Z1606,Z5656,Z1606,Z1606⟩,⟨(R u121 Z2544 121),(R Z7251 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4211⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4627 u45 45),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z902 84),(R Z5299 u53 53),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1827,(R Z5829 u45 45),Z1827,Z1827⟩,⟨(R u127 Z2868 127),(R Z7823 u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4795 u53 53),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1132 7),Z5409,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),(R u61 (R Z6551 u28 28) 61),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3469⟩,⟨⟨Z555,(R Z4929 u45 45),Z555,Z555⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z5568 u29 29) u53 53),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2255,(R Z6922 u28 28),Z2255,Z2255⟩,Z3825⟩,⟨⟨(R u71 Z742 71),(R Z5047 u53 53),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),(R Z5689 u53 53),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u118 Z2605 118),(R Z7401 u28 28),(R u118 Z2605 118),(R u118 Z2605 118)⟩,Z4273⟩⟩,⟨⟨⟨Z189,(R Z4677 u53 53),Z189,Z189⟩,⟨(R u84 Z952 84),(R Z5333 u29 29),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5854,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u121 Z2962 121)⟩,⟨⟨Z440,Z4831,Z440,Z440⟩,⟨Z1182,(R Z5482 u45 45),Z1182,Z1182⟩,⟨Z2061,(R Z6746 u116 116),Z2061,Z2061⟩,Z3563⟩,⟨⟨(R Z594 u108 108),Z4956,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1425 84),Z5598,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u107 Z2428 107),(R Z6988 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3868⟩,⟨⟨Z781,Z5215,Z781,Z781⟩,⟨Z1724,Z5714,Z1724,Z1724⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7470 u108 108),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,(R Z4307 u124 124)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4735,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5359 u53 53),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1923 u69 69),(R u61 Z6047 61),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z3323⟩,⟨⟨Z479,(R Z4857 u124 124),Z479,Z479⟩,⟨Z1222,(R Z5515 u29 29),Z1222,Z1222⟩,⟨Z2082,(R Z6841 u28 28),Z2082,Z2082⟩,Z3620⟩,⟨⟨(R Z647 u69 69),(R Z4989 u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1559,(R Z5629 u45 45),Z1559,Z1559⟩,⟨Z2463,Z7146,Z2463,Z2463⟩,Z4038⟩,⟨⟨Z804,(R Z5243 u53 53),Z804,Z804⟩,⟨Z1755,(R Z5745 u124 124),Z1755,Z1755⟩,⟨(R u118 Z2755 118),(R Z7523 u28 28),(R u118 Z2755 118),(R u118 Z2755 118)⟩,Z4447⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28790 ok28790)
