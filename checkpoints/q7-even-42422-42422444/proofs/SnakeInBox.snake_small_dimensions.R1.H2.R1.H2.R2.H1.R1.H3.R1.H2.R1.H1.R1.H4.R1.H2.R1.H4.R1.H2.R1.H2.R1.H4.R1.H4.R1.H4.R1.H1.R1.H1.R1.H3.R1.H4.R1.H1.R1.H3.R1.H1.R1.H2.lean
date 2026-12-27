import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s29273 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 87046201075363972919820304) (lf 864776895999770652) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 113812943986883) (lf 1035945568885276758) (lf 113812943986883) (lf 113812943986883)) (node (lf 7449927719) (lf 8191102054232423186464) (lf 7449927719) (lf 7449927719))) (node (node (lf 352267) (lf 85770967351324) (lf 352267) (lf 352267)) (node (lf 11879620745) (lf 1035922479140995116) (lf 11879620745) (lf 11879620745)) (node (lf 129756332376260) (lf 1103500667102363686) (lf 129756332376260) (lf 129756332376260)) (node (lf 140203773485287) (lf 7453376426261984362564) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14161207443) (lf 136348502523988) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607889) (lf 981884780365381686) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641470487) (lf 882806691161735176) (lf 52232641470487) (lf 52232641470487)) (lf 16577781975)) (node (node (lf 101715631349909) (lf 864774697781821464) (lf 101715631349909) (lf 101715631349909)) (node (lf 9150449853405433594008) (lf 8855401035659521736776) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 999919527894007962) (lf 7305658332095684329492) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277079))) (node (node (node (lf 1335435) (lf 3506539) (lf 1335435) (lf 1335435)) (node (lf 3422871587) (lf 9150485866255372320796) (lf 3422871587) (lf 3422871587)) (node (lf 40136939708425) (lf 8855473103149164445786) (lf 40136939708425) (lf 40136939708425)) (node (lf 6913040457) (lf 7969930276531855818784) (lf 6913040457) (lf 6913040457))) (node (node (lf 6346382602072256233604) (lf 1026919677798285319) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15772016811) (lf 8855473077860397006892) (lf 15772016811) (lf 15772016811)) (node (lf 14966989007) (lf 7969624018563054534664) (lf 14966989007) (lf 14966989007)) (lf 141303419363505)) (node (node (lf 86321931657349) (lf 125351037239307) (lf 86321931657349) (lf 86321931657349)) (node (lf 169328347856916) (lf 1035927976699232310) (lf 169328347856916) (lf 169328347856916)) (node (lf 9076798002144061571270) (lf 7969885227341442498568) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2007277)) (node (node (lf 120407194837147) (lf 1080947480969510936) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926223028272) (lf 8855464086054305038408) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610245099727) (lf 6051252714582900473878) (lf 122610245099727) (lf 122610245099727)) (lf 3326247))) (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565667) (lf 1026906483659112476) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286921) (lf 8855473108646722584676) (lf 5973286921) (lf 5973286921)) (node (lf 1071986469458690250) (lf 7969885243834116915238) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1695919) (lf 900825487650652224) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 98962489638964) (lf 7449485359) (lf 7449485359)) (node (lf 132505178595529) (lf 828744803935240200) (lf 132505178595529) (lf 132505178595529)) (lf 2023669)) (node (node (lf 118207768879251) (lf 1144040758250029158) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437512784544503578646) (lf 8633977051981774651456) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882073) (lf 7969687071156861091852) (lf 66526426882073) (lf 66526426882073)) (lf 17249018097)) (node (node (lf 88521223397517) (lf 8855464059666025971736) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 1080981565829988436) (lf 13356277955) (lf 13356277955)) (node (lf 6510288929) (lf 101165136592918) (lf 6510288929) (lf 6510288929)) (lf 3408183))) (node (node (node (lf 1237127) (lf 9060483083) (lf 1237127) (lf 1237127)) (node (lf 10847144912192639614982) (lf 7379517379178834346028) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698504387) (lf 1103489669972656136) (lf 14698504387) (lf 14698504387)) (node (lf 69826572574827) (lf 936856486981271620) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14026940557) (lf 1053952273028038728) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795126800) (lf 1080962874132398132) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 981902380672499858) (lf 7969714090555602108424) (lf 981902380672499858) (lf 981902380672499858)) (lf 8121147495)) (node (node (lf 48929945346069) (lf 774702704428941336) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526455) (lf 8486529200181396406336) (lf 12953526455) (lf 12953526455)) (node (lf 119311374549144) (lf 6124994653782087483412) (lf 119311374549144) (lf 119311374549144)) (lf 3211529)) (node (node (lf 10805829787) (lf 810733701276532764) (lf 10805829787) (lf 10805829787)) (node (lf 125907571876035) (lf 1053967664244621396) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 7969903249436533407766) (lf 15504007331) (lf 15504007331)) (lf 3293511)))) (node (node (node (node (lf 548875) (lf 3490145) (lf 548875) (lf 548875)) (node (lf 88521223381137) (lf 8412580074508629049372) (lf 88521223381137) (lf 88521223381137)) (node (lf 127008023060679) (lf 1144031961552781398) (lf 127008023060679) (lf 127008023060679)) (node (lf 127008828350631) (lf 936849888300892192) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1400971) (lf 1026906483658555403) (lf 1400971) (lf 1400971)) (node (lf 101166882275492) (lf 1144008871808499756) (lf 101166882275492) (lf 101166882275492)) (node (lf 129756332327052) (lf 1103490773510832196) (lf 129756332327052) (lf 129756332327052)) (node (lf 140203773452463) (lf 7969930296323065118788) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29138736029715) (lf 1035945571099918422) (lf 29138736029715) (lf 29138736029715)) (node (lf 3691405347) (lf 1053942375477051446) (lf 3691405347) (lf 3691405347)) (node (lf 103367511432038939215151126) (lf 999900281473581064) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2039929)) (node (node (lf 119309428007061) (lf 900803493995544600) (lf 119309428007061) (lf 119309428007061)) (node (lf 1392794) (lf 8412697192288196706376) (lf 1392794) (lf 1392794)) (node (lf 794709) (lf 7305703368091958116372) (lf 794709) (lf 794709)) (lf 3490073))) (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 85768350105628) (lf 12013838499) (lf 12013838499)) (node (lf 5973286983) (lf 1053967664244621408) (lf 5973286983) (lf 5973286983)) (node (lf 8121098341) (lf 7969885242734605287460) (lf 8121098341) (lf 8121098341))) (node (node (lf 1187979) (lf 1116991672695062580) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 7379562419573154644020) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 5903624711100845686792) (lf 16040714443) (lf 16040714443)) (lf 1153054011731837136)) (node (node (lf 6641530511650192507012) (lf 131950455947360) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 1144014369366736950) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 7969903241739952013320) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1720444884563640414)) (node (node (lf 10671579283) (lf 963853889584152600) (lf 10671579283) (lf 10671579283)) (node (lf 106115288670369) (lf 9150620998433449492552) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202699612319) (lf 720658407912374294) (lf 140202699612319) (lf 140202699612319)) (lf 3457325))) (node (node (node (lf 10000375941) (lf 3506553) (lf 10000375941) (lf 10000375941)) (node (lf 15369347237) (lf 1116978477548699676) (lf 15369347237) (lf 15369347237)) (node (lf 114912455598217) (lf 9150639028225121796196) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175177963) (lf 8191327237512327004198) (lf 16175177963) (lf 16175177963))) (node (node (lf 2214731789) (lf 1035933476472012864) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 1080962874132299828) (lf 7449600047) (lf 7449600047)) (node (lf 132505178546321) (lf 7674521149379438624776) (lf 132505178546321) (lf 132505178546321)) (lf 2023651)) (node (node (lf 100615985488019) (lf 6346382606463792283672) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 981890277923520576) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865737) (lf 828753600296828940) (lf 66526426865737) (lf 66526426865737)) (lf 3162371)) (node (node (lf 87971467575444) (lf 6641602571436743295004) (lf 87971467575444) (lf 87971467575444)) (node (lf 13624729795) (lf 1035947767908483156) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 972878684648833046) (lf 6913040483) (lf 6913040483)) (lf 3350935))) (node (node (node (lf 9739988966106397196292) (lf 810731504870522904) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 8855256905078282829868) (lf 12282355879) (lf 12282355879)) (node (lf 129207314800843) (lf 1103464382010146836) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826438324303) (lf 972888582535184458) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14027071633) (lf 117656804573268) (lf 14027071633) (lf 14027071633)) (node (lf 12953460911) (lf 8634103146174271488052) (lf 12953460911) (lf 12953460911)) (node (lf 5704933397) (lf 7969732104954111623176) (lf 5704933397) (lf 5704933397)) (lf 8523800663)) (node (node (lf 18143619751945) (lf 7379508360984463310872) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622839) (lf 963880277192114248) (lf 16711622839) (lf 16711622839)) (node (lf 136354006106264) (lf 7453160227091591118868) (lf 136354006106264) (lf 136354006106264)) (lf 3195149)) (node (node (lf 14966579355) (lf 8855247889082935050268) (lf 14966579355) (lf 14966579355)) (node (lf 125907571875973) (lf 1053968763756265556) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 8191327228716233981974) (lf 1876069) (lf 1876069)) (lf 3260753)))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 1106053) (lf 1106053)) (node (lf 725166411895472272) (lf 900805693018800156) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 7896134315035445444742) (lf 9372026971011221946454) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108016365720846534) (lf 972865486348337184) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 9887580933094851559428) (lf 1116987274648551468) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101166882259080) (lf 981879283209945132) (lf 101166882259080) (lf 101166882259080)) (node (lf 5302214727) (lf 5534653800828964536328) (lf 5302214727) (lf 5302214727)) (node (lf 9372026984762365821102) (lf 7969930297422576746566) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 46732801155093) (lf 119853210615815) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 8043744286519220420662) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 999873890375680008) (lf 135804653084887) (lf 135804653084887)) (lf 141303956054201)) (node (node (lf 6789122479188201341064) (lf 9150485864056349065240) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738356211743) (lf 1026930672914923592) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690034775) (lf 7305793440084505690132) (lf 53332690034775) (lf 53332690034775)) (lf 3277089))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 1080949679992766492) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 1053968763756265568) (lf 5436416069) (lf 5436416069)) (node (lf 1925227) (lf 909828290939273254) (lf 1925227) (lf 1925227))) (node (node (lf 1695889) (lf 100064618512438) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 900818887158333492) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 7231790284410349322248) (lf 1712209) (lf 1712209)) (lf 1153054011731607728)) (node (node (lf 810733704834072708) (lf 1053967666190827620) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1098977826827436180) (lf 9371999931821271629878) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106603593) (lf 8781623031379431981064) (lf 48934106603593) (lf 48934106603593)) (lf 141304358953183)) (node (node (lf 8043492070650799079562) (lf 981868288093667352) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115221553312) (lf 9371999941716876279880) (lf 106115221553312) (lf 106115221553312)) (node (lf 1004422578034032798) (lf 7969732112650693017622) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3244337))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499013) (lf 8855464061865049227292) (lf 99517413499013) (lf 99517413499013)) (node (lf 972888033719779464) (lf 9372026979807314968678) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175177957) (lf 7674737344151785357360) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473609) (lf 981894678989979720) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 963869282746941492) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 6125039683181291503624) (lf 6107603027) (lf 6107603027)) (lf 1859763)) (node (node (lf 6715326495144419672198) (lf 8043483061248158040088) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1107986675685277846) (lf 1080969471202066496) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 53332287234073) (lf 972854491232059404) (lf 53332287234073) (lf 53332287234073)) (lf 3260675)) (node (node (lf 1302559) (lf 8043555121041219354652) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 1144034160575987796) (lf 15235375299) (lf 15235375299)) (node (lf 7181459523) (lf 999881586957074454) (lf 7181459523) (lf 7181459523)) (lf 3473729))) (node (node (node (lf 9731907717) (lf 83571944095768) (lf 9731907717) (lf 9731907717)) (node (lf 8486322024707295297670) (lf 900814489917128748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906513099) (lf 1103473178237517846) (lf 15906513099) (lf 15906513099)) (node (lf 140203907735787) (lf 972885277557686334) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1812127763) (lf 125351037140999) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 900819986669961270) (lf 11879686289) (lf 11879686289)) (node (lf 5704818709) (lf 7674593206973476683784) (lf 5704818709) (lf 5704818709)) (lf 7986667575)) (node (node (lf 10330573011789929414664) (lf 8855247886883911794712) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 136902151184565) (lf 1035937872303784008) (lf 136902151184565) (lf 136902151184565)) (node (lf 52232909840411) (lf 7969687075554907602964) (lf 52232909840411) (lf 52232909840411)) (lf 3244303)) (node (node (lf 35736342732825) (lf 8043600157037493141532) (lf 35736342732825) (lf 35736342732825)) (node (lf 47833655337027) (lf 1117021358502264916) (lf 47833655337027) (lf 47833655337027)) (node (lf 125909316706469) (lf 828752502127362080) (lf 125909316706469) (lf 125909316706469)) (lf 3473749)))) (node (node (node (node (lf 1138823) (lf 3359083) (lf 1138823) (lf 1138823)) (node (lf 864779649611399312) (lf 8412616103305648078876) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1646665) (lf 1080983764853325914) (lf 1646665) (lf 1646665)) (node (lf 1108016365720617126) (lf 7674737335355692335136) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11611021453) (lf 98965106884660) (lf 11611021453) (lf 11611021453)) (node (lf 129204361732267) (lf 1053936877919010860) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 7231754255613330292744) (lf 7449731143) (lf 7449731143)) (node (lf 7584210993) (lf 8191327257303536304202) (lf 7584210993) (lf 7584210993))) (node (node (lf 83418980840616371454885892) (lf 1035947770123173978) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466531) (lf 981884780768084022) (lf 1466531) (lf 1466531)) (node (lf 118211661586583) (lf 7969876220142187741192) (lf 118211661586583) (lf 118211661586583)) (lf 1121531563521802424)) (node (node (lf 7969822190145161576584) (lf 83569326850072) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 69823216672815) (lf 1117002666804510792) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364418639) (lf 8191246162823429537812) (lf 69825364418639) (lf 69825364418639)) (lf 3211559))) (node (node (node (lf 2483134469) (lf 3506547) (lf 2483134469) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 8412679153700431380508) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4899512329) (lf 1117021358502264928) (lf 4899512329) (lf 4899512329)) (node (lf 1630361895557480490) (lf 999890383050096678) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433735) (lf 1035927978913873974) (lf 1433735) (lf 1433735)) (node (lf 1062946280693907596) (lf 8855337974269622157364) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750363153) (lf 7969660047360073564168) (lf 53331750363153) (lf 53331750363153)) (lf 811091)) (node (node (lf 84022336846697872777953286) (lf 1117018060974129252) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307680279) (lf 8043681241621995257920) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769431) (lf 7969660049559096819724) (lf 66526963769431) (lf 66526963769431)) (lf 140754603065566)) (node (node (lf 15944730714125) (lf 1080947480969609240) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027619828400288) (lf 981902372551442516) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6510338137) (lf 7969741119849947774998) (lf 6510338137) (lf 6510338137)) (lf 3424565))) (node (node (node (lf 188423) (lf 3441023) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 9371981903129110954012) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 1103464381204840456) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906676909) (lf 108863999754302) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436219409) (lf 1026930672914726919) (lf 5436219409) (lf 5436219409)) (node (lf 35737416622125) (lf 9371927873127721943092) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134467) (lf 7231844327605877866504) (lf 14430134467) (lf 14430134467)) (lf 2007269)) (node (node (lf 7896026205551422750854) (lf 8855139800492854706200) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719541) (lf 8412697187890150195264) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441666201) (lf 8781541968785162420236) (lf 119311441666201) (lf 119311441666201)) (lf 3514795)) (node (node (lf 4228112411) (lf 8855211860285916020764) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 131948912312404) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 7674737329858134196246) (lf 15369789635) (lf 15369789635)) (lf 3227973))) (node (node (node (lf 13490135177) (lf 1035911486239457304) (lf 13490135177) (lf 13490135177)) (node (lf 12416589991) (lf 963864884029325356) (lf 12416589991) (lf 12416589991)) (node (lf 15906513093) (lf 1103473178908606496) (lf 15906513093) (lf 15906513093)) (node (lf 132507192058063) (lf 1071965570347876414) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013707411) (lf 126452897726548) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833297) (lf 8633977046484216512566) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 7231916385199915925512) (lf 52232775721031) (lf 52232775721031)) (lf 16712130743)) (node (node (lf 101715094462613) (lf 8855256894083166552088) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526425) (lf 1144024264971288648) (lf 12953526425) (lf 12953526425)) (node (lf 122060489244874) (lf 7305631310497920057364) (lf 122060489244874) (lf 122060489244874)) (lf 3227925)) (node (node (lf 53328528744465) (lf 8633895967397272535068) (lf 53328528744465) (lf 53328528744465)) (node (lf 98530627489893313900199942) (lf 981902372954128470) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074083391570215076) (lf 7231871362397781671968) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391835))))) (node (node (node (node (node (lf 286725) (lf 3375457) (lf 286725) (lf 286725)) (node (lf 88521357631641) (lf 7896071240443822080028) (lf 88521357631641) (lf 88521357631641)) (node (lf 118210990497987) (lf 1053959967663194198) (lf 118210990497987) (lf 118210990497987)) (node (lf 6912794663) (lf 7969786161343779700768) (lf 6912794663) (lf 6912794663))) (node (node (lf 614411) (lf 85767544340491) (lf 614411) (lf 614411)) (node (lf 12416491657) (lf 1053936877918912556) (lf 12416491657) (lf 12416491657)) (node (lf 114362766885004) (lf 134703463465030) (lf 114362766885004) (lf 114362766885004)) (node (lf 131407411994831) (lf 7674737355146901635140) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161240211) (lf 139647037456468) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827497320592) (lf 100062001266742) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 47834326425623) (lf 891813890416492552) (lf 47834326425623) (lf 47834326425623)) (lf 16577781943)) (node (node (lf 119307817394325) (lf 8412580072309605793816) (lf 119307817394325) (lf 119307817394325)) (node (lf 12013887643) (lf 9150548940839411433544) (lf 12013887643) (lf 12013887643)) (node (lf 794715) (lf 7969741118750436147220) (lf 794715) (lf 794715)) (lf 3293463))) (node (node (node (lf 1597579) (lf 3539307) (lf 1597579) (lf 1597579)) (node (lf 6644097059) (lf 9371846795140289593372) (lf 6644097059) (lf 6644097059)) (node (lf 48933703852103) (lf 9371981937213971415130) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121098343) (lf 8191327234213792120864) (lf 8121098343) (lf 8121098343))) (node (node (lf 647185) (lf 1026919677798285323) (lf 647185) (lf 647185)) (node (lf 15771984035) (lf 7379517383576880857140) (lf 15771984035) (lf 15771984035)) (node (lf 16040730831) (lf 8190984947447971807240) (lf 16040730831) (lf 16040730831)) (lf 132507191877809)) (node (node (lf 99516339658901) (lf 125353654517856) (lf 99516339658901) (lf 99516339658901)) (node (lf 1387137825643986964) (lf 1053942375477149750) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8191327264458147414166) (lf 8191246156226359771144) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17181868268)) (node (node (lf 10537361555) (lf 1116976278525345816) (lf 10537361555) (lf 10537361555)) (node (lf 175926223028256) (lf 9150611991234194735176) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202699612375) (lf 6125039690877872898070) (lf 140202699612375) (lf 140202699612375)) (lf 3195179))) (node (node (node (lf 10000343173) (lf 3424633) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436579) (lf 1035913683048071196) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912455614661) (lf 9150621013826612281444) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071986469458690218) (lf 8191246172719034187814) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7600842271574581133446) (lf 105562176651328) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 1026919677798547508) (lf 3154468903) (lf 3154468903)) (node (lf 16174948553) (lf 675614715057192968) (lf 16174948553) (lf 16174948553)) (lf 2007267)) (node (node (lf 100615985504407) (lf 1080992562489983082) (lf 100615985504407) (lf 100615985504407)) (node (lf 11437512780695877238806) (lf 8855337980866691924032) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287332425) (lf 6125039685380314759180) (lf 53332287332425) (lf 53332287332425)) (lf 17249018049)) (node (node (lf 86322065875085) (lf 9371972893730832941080) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 1117010363385823316) (lf 13624713411) (lf 13624713411)) (node (lf 6510223393) (lf 882806692101259286) (lf 6510223393) (lf 6510223393)) (lf 3424567))) (node (node (node (lf 1368199) (lf 131950455947275) (lf 1368199) (lf 1368199)) (node (lf 10847144912193109417990) (lf 819749695819005996) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15772246211) (lf 1103490769484300296) (lf 15772246211) (lf 15772246211)) (node (lf 69826572574823) (lf 936857586492899398) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10805715081) (lf 1080973870792310856) (lf 10805715081) (lf 10805715081)) (node (lf 11879702701) (lf 1116991671688233012) (lf 11879702701) (lf 11879702701)) (node (lf 5973385299) (lf 8191075019440519381000) (lf 5973385299) (lf 5973385299)) (lf 8121147479)) (node (node (lf 18143619768329) (lf 774702705234247704) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719513) (lf 8855464081656258527296) (lf 106115288719513) (lf 106115288719513)) (node (lf 136354006220952) (lf 828744804740546580) (lf 136354006220952) (lf 136354006220952)) (lf 3227913)) (node (node (lf 10805829783) (lf 8412526031313100505116) (lf 10805829783) (lf 10805829783)) (node (lf 15369543875) (lf 1080989262411497556) (lf 15369543875) (lf 15369543875)) (node (lf 15772442819) (lf 8191264178321450680342) (lf 15772442819) (lf 15772442819)) (lf 3342663)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 106113677893785) (lf 8486367050803601473564) (lf 106113677893785) (lf 106113677893785)) (node (lf 127007486173379) (lf 9371972927815693402198) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805726941383) (lf 972878685319921696) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1663115) (lf 1035913685262712860) (lf 1663115) (lf 1663115)) (node (lf 96768164659336) (lf 8043744281021662281772) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465227) (lf 1103500669249847366) (lf 5436465227) (lf 5436465227)) (node (lf 9372026984762366017742) (lf 8191327254005001420868) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46732801122323) (lf 1080981567373705302) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282405043) (lf 1080963973643927606) (lf 12282405043) (lf 12282405043)) (node (lf 103367511405016791359471638) (lf 882780298319216648) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8121147481)) (node (node (lf 101715631349897) (lf 7896107267041817853976) (lf 101715631349897) (lf 101715631349897)) (node (lf 11946770586) (lf 8486484168583169130568) (lf 11946770586) (lf 11946770586)) (node (lf 794653) (lf 972878684514615316) (lf 794653) (lf 794653)) (lf 3178785))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 1026906483659014172) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964745) (lf 1080989262411497568) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584129097) (lf 101166210334758) (lf 7584129097) (lf 7584129097))) (node (node (lf 1187975) (lf 1144013270459334708) (lf 1187975) (lf 1187975)) (node (lf 1351106279510458404) (lf 864790090139303988) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966972615) (lf 6124985639985762959368) (lf 14966972615) (lf 14966972615)) (lf 1153054011731837104)) (node (node (lf 702645114753925252) (lf 136348502524000) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1098979476296319140) (lf 8855464076158700388406) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798001593970114710) (lf 7969930263337716285448) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1720444884563640382)) (node (node (lf 120407194820755) (lf 8486466127796380549144) (lf 120407194820755) (lf 120407194820755)) (node (lf 141300197695665) (lf 9371981927318366765128) (lf 141300197695665) (lf 141300197695665)) (node (lf 140202699579599) (lf 7305631311597431685142) (lf 140202699579599) (lf 140202699579599)) (lf 3522861))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (node (lf 12148056197) (lf 1144000075715575836) (lf 12148056197) (lf 12148056197)) (node (lf 119310502109321) (lf 9150666049822886068324) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726117) (lf 8781650069469870669862) (lf 15906726117) (lf 15906726117))) (node (node (lf 3288473613) (lf 1116998269764829248) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 1116991671688134708) (lf 11879702699) (lf 11879702699)) (node (lf 1080978823360086160) (lf 7969669054559328321544) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2023635)) (node (node (lf 118208171532435) (lf 7379400274593406222360) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669463) (lf 105559559405632) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972287513) (lf 7305658327697637818380) (lf 48933972287513) (lf 48933972287513)) (lf 3187075)) (node (node (lf 87971467575436) (lf 6715389547731715719196) (lf 87971467575436) (lf 87971467575436)) (node (lf 14161600707) (lf 1053962166686400596) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 999900282413105174) (lf 7181475939) (lf 7181475939)) (lf 3375425))) (node (node (node (lf 79791760533807327459983364) (lf 819738704125280280) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503581351) (lf 9371765739143089799212) (lf 15503581351) (lf 15503581351)) (node (lf 129207314768067) (lf 1103469879568367636) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438324271) (lf 972891881070067792) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14027202705) (lf 119855827861588) (lf 14027202705) (lf 14027202705)) (node (lf 16174686383) (lf 8855464075059188760628) (lf 16174686383) (lf 16174686383)) (node (lf 5973385285) (lf 828753600028393480) (lf 5973385285) (lf 5973385285)) (lf 8523800631)) (node (node (lf 48929945329673) (lf 810731502253277208) (lf 48929945329673) (lf 48929945329673)) (node (lf 136901614297241) (lf 981894675970031688) (lf 136901614297241) (lf 136901614297241)) (node (lf 1794139) (lf 7674521155976508391444) (lf 1794139) (lf 1794139)) (lf 3244301)) (node (node (lf 14966579351) (lf 9371756723147742019612) (lf 14966579351) (lf 14966579351)) (node (lf 15369543813) (lf 1080990361923141716) (lf 15369543813) (lf 15369543813)) (node (lf 6778806309) (lf 7969714100451206758426) (lf 6778806309) (lf 6778806309)) (lf 3293521)))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 1204357) (lf 1204357)) (node (lf 864779649745649816) (lf 7896107269240841109532) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8486430125394151096454) (lf 1026940568519573594) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720846502) (lf 7305793446681575456800) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9731940485) (lf 819754097288069172) (lf 9731940485) (lf 9731940485)) (node (lf 1400875) (lf 8855419034664868462636) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 5903588682303826657288) (lf 6375989323) (lf 6375989323)) (node (lf 9372026984762097385646) (lf 8191291226307494019142) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 46732801187861) (lf 119855827910746) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499315) (lf 963870382258569270) (lf 1499315) (lf 1499315)) (node (lf 122610110881943) (lf 7305793433487435923464) (lf 122610110881943) (lf 122610110881943)) (lf 1153058410315284696)) (node (node (lf 7969714099905612644488) (lf 9371846792941266337816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823350956087) (lf 1035937872303882312) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701915) (lf 7453376399873705295892) (lf 69825498701915) (lf 69825498701915)) (lf 3178789))) (node (node (node (lf 2483101701) (lf 3359091) (lf 2483101701) (lf 2483101701)) (node (lf 29140078338083) (lf 1116978477548601372) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535120437257) (lf 1080990361923141728) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545429098570) (lf 972878685722574886) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302667) (lf 963870384875814966) (lf 1302667) (lf 1302667)) (node (lf 95119232770189) (lf 900818887963639860) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 7305577260705321746440) (lf 53331750412361) (lf 53331750412361)) (lf 1153054011597390000)) (node (node (lf 810733705035423876) (lf 1080989262411497479) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1098979476296204436) (lf 9372026953419035902006) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526426882133) (lf 8781650052977196253192) (lf 66526426882133) (lf 66526426882133)) (lf 1153061708850118878)) (node (node (lf 1286173) (lf 8855419023669752184856) (lf 1286173) (lf 1286173)) (node (lf 140750441873584) (lf 9150666034429723279432) (lf 140750441873584) (lf 140750441873584)) (node (lf 1144036915530088606) (lf 828753600967917590) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3309873))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565637) (lf 9371972895929856196636) (lf 125905692565637) (lf 125905692565637)) (node (lf 972891882211819656) (lf 9372063008604333998182) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1974509) (lf 7969885249331675054128) (lf 1974509) (lf 1974509))) (node (node (lf 5435957257) (lf 109957605818375) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 9371909858729212428340) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 6493974564656153624584) (lf 6107619411) (lf 6107619411)) (lf 1728691)) (node (node (lf 7895918115861830975622) (lf 702645111196188696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076626847213796245654) (lf 1116998268757901376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769369) (lf 7305793435686459179020) (lf 66526963769369) (lf 66526963769369)) (lf 3318163)) (node (node (lf 2214846487) (lf 774704904257503260) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 125351037239380) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181459491) (lf 1071939182068744214) (lf 7181459491) (lf 7181459491)) (lf 3522881))) (node (node (node (lf 13490004101) (lf 963853892201398296) (lf 13490004101) (lf 13490004101)) (node (lf 11879637157) (lf 8486403088396713525292) (lf 11879637157) (lf 11879637157)) (node (lf 14027415693) (lf 134700241240086) (lf 14027415693) (lf 14027415693)) (node (lf 132507192090831) (lf 936857579513495614) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5570224147) (lf 125353386082388) (lf 5570224147) (lf 5570224147)) (node (lf 16174686381) (lf 900819987475267638) (lf 16174686381) (lf 16174686381)) (node (lf 12544182333624451366932) (lf 7969741112153366380552) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 17114800375)) (node (node (lf 10330573015638421454856) (lf 9371756720948718764056) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12416622745) (lf 1053952271081701448) (lf 12416622745) (lf 12416622745)) (node (lf 12765570287405265141786) (lf 6125039689778361270292) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3260687)) (node (node (lf 53328528777241) (lf 819740900531290140) (lf 53328528777241) (lf 53328528777241)) (node (lf 47834058006599) (lf 1117024657037197396) (lf 47834058006599) (lf 47834058006599)) (node (lf 1099008066820260036) (lf 7969732118148251156512) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3539285)))) (node (node (node (node (lf 1204359) (lf 3391851) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 8486403079600620503068) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453701) (lf 1117012562409160794) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870067985174806694) (lf 7969885240535582031904) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10537246853) (lf 963869285364187188) (lf 10537246853) (lf 10537246853)) (node (lf 11611234467) (lf 1080958476085887020) (lf 11611234467) (lf 11611234467)) (node (lf 7449862223) (lf 7305541231908302716936) (lf 7449862223) (lf 7449862223)) (lf 7583965233)) (node (node (lf 86321931657363) (lf 1117012563415990362) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466515) (lf 8412697182392592056374) (lf 1466515) (lf 1466515)) (node (lf 135804653068487) (lf 8781532959386884407304) (lf 135804653068487) (lf 135804653068487)) (lf 1153058410180837560)) (node (node (lf 7969822190145161560200) (lf 1026904284635758616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11732696719070564040734) (lf 1144024264971386952) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825364418591) (lf 8781541973183208931348) (lf 69825364418591) (lf 69825364418591)) (lf 3227943))) (node (node (node (lf 4630618117) (lf 3539315) (lf 4630618117) (lf 4630618117)) (node (lf 11611185315) (lf 981870487116922908) (lf 11611185315) (lf 11611185315)) (node (lf 5973352521) (lf 1144042956669141088) (lf 5973352521) (lf 5973352521)) (node (lf 131407411962027) (lf 1071947978161766438) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695879) (lf 1080963975187660854) (lf 1695879) (lf 1695879)) (node (lf 1062944631225090188) (lf 9150485879449511854132) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396716465226540187664) (lf 8191020976244990836744) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 811059)) (node (node (lf 84023517438318590189256710) (lf 1144039658738401380) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 900825485033406528) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348761) (lf 828744804203675660) (lf 53332287348761) (lf 53332287348761)) (lf 17249067257)) (node (node (lf 18143888187405) (lf 1116976278525444120) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 117654187327572) (lf 4765294659) (lf 4765294659)) (node (lf 6510338081) (lf 8191102048734865047574) (lf 6510338081) (lf 6510338081)) (lf 3473717))) (node (node (node (lf 319495) (lf 3473791) (lf 319495) (lf 319495)) (node (lf 30239724199971) (lf 9372026939125384740892) (lf 30239724199971) (lf 30239724199971)) (node (lf 13893198019) (lf 1103473177297993736) (lf 13893198019) (lf 13893198019)) (node (lf 1941677) (lf 118759604551742) (lf 1941677) (lf 1941677))) (node (node (lf 9731940489) (lf 1026930675263766600) (lf 9731940489) (lf 9731940489)) (node (lf 35737416605713) (lf 1026919677798645812) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134419) (lf 7305631303900850290696) (lf 14430134419) (lf 14430134419)) (lf 2007221)) (node (node (lf 1253401) (lf 9150287705672744402968) (lf 1253401) (lf 1253401)) (node (lf 12416639157) (lf 1026926274868412480) (lf 12416639157) (lf 12416639157)) (node (lf 136903762043033) (lf 8191327223218675843084) (lf 136903762043033) (lf 136903762043033)) (lf 3547567)) (node (node (lf 4228112407) (lf 7379508363183486566428) (lf 4228112407) (lf 4228112407)) (node (lf 11953868501719538221060) (lf 136347495694420) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15369789603) (lf 7969885235038023893014) (lf 15369789603) (lf 15369789603)) (lf 3162439))) (node (node (node (lf 7379382255801213173892) (lf 1080947482513244184) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879637129) (lf 981879282807242796) (lf 11879637129) (lf 11879637129)) (node (lf 14027366541) (lf 134700912328736) (lf 14027366541) (lf 14027366541)) (node (lf 132507192058031) (lf 972891874627551294) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161191059) (lf 128651921014868) (lf 14161191059) (lf 14161191059)) (node (lf 12953460881) (lf 8855337975369133785142) (lf 12953460881) (lf 12953460881)) (node (lf 52232775720983) (lf 7305703361494888349704) (lf 52232775720983) (lf 52232775720983)) (lf 17114783975)) (node (node (lf 119307280507029) (lf 9150404799263056248856) (lf 119307280507029) (lf 119307280507029)) (node (lf 16711688377) (lf 8043744296414825070664) (lf 16711688377) (lf 16711688377)) (node (lf 122060489244826) (lf 7969714097152671875092) (lf 122060489244826) (lf 122060489244826)) (lf 3162391)) (node (node (lf 53330676293657) (lf 8855256896282189807644) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217785703672605851654) (lf 8486484176279750525014) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099008066820014244) (lf 7305658338692754096160) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3490139))))) (node (node (node (node (node (lf 548869) (lf 3408225) (lf 548869) (lf 548869)) (node (lf 106113677910173) (lf 8043645193033766928412) (lf 106113677910173) (lf 106113677910173)) (node (lf 127007083520195) (lf 1080981565830070358) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029808136231) (lf 101165807681568) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155211) (lf 85770967449628) (lf 1155211) (lf 1155211)) (node (lf 12416589961) (lf 1080958476085788716) (lf 12416589961) (lf 12416589961)) (node (lf 129756332376204) (lf 134704671424600) (lf 129756332376204) (lf 129756332376204)) (node (lf 131407411994799) (lf 7969885260326791331908) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7748434236364146507923) (lf 117656804655190) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 1026920777310175286) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 936849886690279432) (lf 52232641372183) (lf 52232641372183)) (lf 16577650871)) (node (node (lf 101715094446217) (lf 9150449835259330035736) (lf 101715094446217) (lf 101715094446217)) (node (lf 1458346) (lf 9371909869724328706120) (lf 1458346) (lf 1458346)) (node (lf 745557) (lf 8191102047635353419796) (lf 745557) (lf 745557)) (lf 3326231))) (node (node (node (lf 1335443) (lf 3162479) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 963856087936303132) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 9372026973210245202010) (lf 5436416071) (lf 5436416071)) (node (lf 7584145481) (lf 8781623044573571514400) (lf 7584145481) (lf 7584145481))) (node (node (lf 647215) (lf 1035926879402246196) (lf 647215) (lf 647215)) (node (lf 8633859947400709554314) (lf 819754094670823476) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893198023) (lf 5534689829625983565832) (lf 13893198023) (lf 13893198023)) (lf 132507057660081)) (node (node (lf 99516071190661) (lf 126452897726560) (lf 99516071190661) (lf 99516071190661)) (node (lf 169328347742228) (lf 1080963973644025910) (lf 169328347742228) (lf 169328347742228)) (node (lf 9076798002144061571222) (lf 8781541966586139164680) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2089087)) (node (node (lf 120407060603027) (lf 1143997876692221976) (lf 120407060603027) (lf 120407060603027)) (node (lf 1441187619047604256) (lf 9371972920119112007752) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610245099679) (lf 6493974572352735019030) (lf 122610245099679) (lf 122610245099679)) (lf 3375405))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 12148121765) (lf 1053928081825988636) (lf 12148121765) (lf 12148121765)) (node (lf 119310502125765) (lf 9371981942711529554020) (lf 119310502125765) (lf 119310502125765)) (node (lf 1071986469458493610) (lf 7969930279830390702118) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187857) (lf 963875882433953856) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 1035926877187506228) (lf 4228243495) (lf 4228243495)) (node (lf 14027399313) (lf 7231799291609604079624) (lf 14027399313) (lf 14027399313)) (lf 2007251)) (node (node (lf 118208171548823) (lf 1144046255808168048) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437512784544503480342) (lf 9150485886046581620800) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526963769429) (lf 7305631306099873546252) (lf 66526963769429) (lf 66526963769429)) (lf 17248952513)) (node (node (lf 88521223348365) (lf 9372026936926361485336) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 119853210615892) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738332016672) (lf 891813891356016662) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3522871))) (node (node (node (lf 1630343) (lf 136348502523915) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 8043600165833586163756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772377291) (lf 1103500665089097736) (lf 15772377291) (lf 15772377291)) (node (lf 69826572574767) (lf 972886383511928902) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14026940553) (lf 1117002667811340360) (lf 14026940553) (lf 14026940553)) (node (lf 106114751783085) (lf 1144013269855109172) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972369477) (lf 7231862342004387381256) (lf 48933972369477) (lf 48933972369477)) (lf 8121147447)) (node (node (lf 48930482233367) (lf 8855211858086892765208) (lf 48930482233367) (lf 48930482233367)) (node (lf 136902151184567) (lf 9371972915721065496640) (lf 136902151184567) (lf 136902151184567)) (node (lf 1117012018962432152) (lf 7231799298206673846292) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3293449)) (node (node (lf 14966595743) (lf 8486313007608072929308) (lf 14966595743) (lf 14966595743)) (node (lf 15369576645) (lf 1117018059967332436) (lf 15369576645) (lf 15369576645)) (node (lf 15772442787) (lf 7969930271034297679894) (lf 15772442787) (lf 15772442787)) (lf 3195211)))) (node (node (node (node (lf 548899) (lf 3539297) (lf 548899) (lf 548899)) (node (lf 106113677893777) (lf 8855301932278463594524) (lf 106113677893777) (lf 106113677893777)) (node (lf 127008023044291) (lf 8855473100950141190230) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 999900283084193824) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 1080949679992307723) (lf 1155085) (lf 1155085)) (node (lf 101166211170440) (lf 963864884700430380) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436465223) (lf 1103500669518282826) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762366017710) (lf 8781623064364780814404) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 29139004497941) (lf 1117010364392734806) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482931) (lf 1116992771199762486) (lf 1482931) (lf 1482931)) (node (lf 119311441748167) (lf 891787497708175368) (lf 119311441748167) (lf 119311441748167)) (lf 206716307161176)) (node (node (lf 119309428072601) (lf 900803494800850968) (lf 119309428072601) (lf 119309428072601)) (node (lf 11946770586) (lf 8855419050058031251528) (lf 11946770586) (lf 11946770586)) (node (lf 696349) (lf 891794094777942036) (lf 696349) (lf 696349)) (lf 3211553))) (node (node (node (lf 1089541) (lf 3408241) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 1035913683047972892) (lf 11476983971) (lf 11476983971)) (node (lf 4899528713) (lf 1117018059967332448) (lf 4899528713) (lf 4899528713)) (node (lf 8121000009) (lf 882806693175001126) (lf 8121000009) (lf 8121000009))) (node (node (lf 1302673) (lf 864791193073483830) (lf 1302673) (lf 1302673)) (node (lf 1351104630041640972) (lf 8412580087702768582708) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714439) (lf 828743704423596040) (lf 16040714439) (lf 16040714439)) (lf 1085498367919390896)) (node (node (lf 810733705035423890) (lf 139647037456480) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1098979476296319124) (lf 9371972910223507357750) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777753) (lf 8191291192222633558024) (lf 1777753) (lf 1777753)) (lf 1720444884563509310)) (node (node (lf 14698143899) (lf 8855401009271242670104) (lf 14698143899) (lf 14698143899)) (node (lf 141300197695649) (lf 8855491107652069310536) (lf 141300197695649) (lf 141300197695649)) (node (lf 140202699579551) (lf 7969714098252183502870) (lf 140202699579551) (lf 140202699579551)) (lf 3178801))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 15369412773) (lf 8486529180390187106332) (lf 15369412773) (lf 15369412773)) (node (lf 972891882211819716) (lf 9372026978707803340900) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1941739) (lf 972878686393663536) (lf 1941739) (lf 1941739))) (node (node (lf 5435957261) (lf 109960223162440) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 1144013269855010868) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 8191029983444245594120) (lf 1728595) (lf 1728595)) (lf 2023603)) (node (node (lf 118209782145171) (lf 702645110390882328) (lf 118209782145171) (lf 118209782145171)) (node (lf 828762948696850582) (lf 1026926274868314176) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 66526426865689) (lf 7305703363693911605260) (lf 66526426865689) (lf 66526426865689)) (lf 3195139)) (node (node (lf 86321998758028) (lf 7379472334386467536924) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235342531) (lf 1080983764853276756) (lf 15235342531) (lf 15235342531)) (node (lf 6778806307) (lf 891795194289569814) (lf 6778806307) (lf 6778806307)) (lf 3408193))) (node (node (node (lf 9740205138888510980100) (lf 864774700399067160) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503646887) (lf 7379562415175108132908) (lf 15503646887) (lf 15503646887)) (node (lf 8634058124478159274122) (lf 134700107022356) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110620845065368920025317422) (lf 999917876880851032) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7674638256168252833928) (lf 9060483156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132504104607919) (lf 9371972909123995729972) (lf 132504104607919) (lf 132504104607919)) (node (lf 5973385237) (lf 7231871349203642138632) (lf 5973385237) (lf 5973385237)) (lf 7986798679)) (node (node (lf 48930482233353) (lf 8412526029114077249560) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953526453) (lf 109957605916744) (lf 12953526453) (lf 12953526453)) (node (lf 6376087635) (lf 7969669061156398088212) (lf 6376087635) (lf 6376087635)) (lf 3162383)) (node (node (lf 1318945) (lf 7379517370382741323804) (lf 1318945) (lf 1318945)) (node (lf 1026930679425286276) (lf 1144040757645852756) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 8191327230915257237530) (lf 6778560549) (lf 6778560549)) (lf 3375445)))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 1335429) (lf 1335429)) (node (lf 864779649745649808) (lf 8043681221830785957916) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8486466154191170060422) (lf 1035947767908532314) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1071983720075411622) (lf 7674728328156437577760) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 95118293082253) (lf 864790093561856052) (lf 95118293082253) (lf 95118293082253)) (node (lf 10994466657705893576714) (lf 1026915279752134700) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731147) (lf 6124949611188743929864) (lf 7449731147) (lf 7449731147)) (node (lf 9372022478413690945710) (lf 8191327255104513048646) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 83417800140907063963435012) (lf 119853210615819) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388643) (lf 8855401025763917086774) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415303) (lf 7453367386077380771848) (lf 135804250415303) (lf 135804250415303)) (lf 1153058410315284664)) (node (node (lf 7969822190145161576596) (lf 963853888913047576) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823350956079) (lf 1053952271081799752) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701911) (lf 7674737328758622568468) (lf 69825498701911) (lf 69825498701911)) (lf 3195173))) (node (node (node (lf 4630585349) (lf 3391859) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 1144000075715477532) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286981) (lf 1144040757645852768) (lf 5973286981) (lf 5973286981)) (node (lf 1630363545429098538) (lf 999900283486847014) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695883) (lf 100064618610742) (lf 1695883) (lf 1695883)) (node (lf 97318390243469) (lf 8412616116499787612212) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434569) (lf 7453151213295266594824) (lf 62127843434569) (lf 62127843434569)) (lf 974947)) (node (node (lf 1237015) (lf 1080989263955099748) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 900825484228100160) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 5534689831825006821388) (lf 48934106603545) (lf 48934106603545)) (lf 140754603131118)) (node (node (lf 18143888236565) (lf 1026904284635856920) (lf 18143888236565) (lf 18143888236565)) (node (lf 140750441873568) (lf 9372026963314640552008) (lf 140750441873568) (lf 140750441873568)) (node (lf 1144036915530023070) (lf 747680005676646422) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3375413))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 125906229436549) (lf 8634112140179386712092) (lf 125906229436549) (lf 125906229436549)) (node (lf 972891882211803272) (lf 9150666053121420951658) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16175177901) (lf 8191327243009885143088) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288604689) (lf 109960223260744) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 981883681256456244) (lf 16040452263) (lf 16040452263)) (node (lf 5839151171) (lf 828750301493461000) (lf 5839151171) (lf 5839151171)) (lf 1108019663920054450)) (node (node (lf 7896026202252887867526) (lf 8412417942723020161048) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1107986675685179542) (lf 8412679173491640680512) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 66526426767385) (lf 7453376395475658784780) (lf 66526426767385) (lf 66526426767385)) (lf 3449251)) (node (node (lf 4228128799) (lf 8412490002516081475612) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 126450683084884) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 7305793441184017317910) (lf 15504023779) (lf 15504023779)) (lf 3547567))) (node (node (node (lf 10268844169) (lf 83571944194072) (lf 10268844169) (lf 10268844169)) (node (lf 12416508069) (lf 9150485875051465343020) (lf 12416508069) (lf 12416508069)) (node (lf 13624713357) (lf 1103490770423824406) (lf 13624713357) (lf 13624713357)) (node (lf 132507192090799) (lf 972886377069330494) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10134659219) (lf 125351037141003) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 8412616117599299239990) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761367) (lf 8191102041038283653128) (lf 1761367) (lf 1761367)) (lf 16712130791)) (node (node (lf 88520954929301) (lf 819738701508034584) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622837) (lf 1080973869248577608) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 828750302298767380) (lf 122610245001371) (lf 122610245001371)) (lf 3293455)) (node (node (lf 53330676293661) (lf 8412535038512355262492) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687899719) (lf 1144046255204073556) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008066820260004) (lf 6494001599448057430048) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3359063)))) (node (node (node (node (lf 1335431) (lf 3441003) (lf 1335431) (lf 1335431)) (node (lf 3422855203) (lf 8633977032190565351452) (lf 3422855203) (lf 3422855203)) (node (lf 48933166964805) (lf 1144034160576036954) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584145509) (lf 8191246169420499304480) (lf 7584145509) (lf 7584145509))) (node (node (lf 11610988677) (lf 98965106982964) (lf 11610988677) (lf 11610988677)) (node (lf 15772000427) (lf 1116987273641721900) (lf 15772000427) (lf 15772000427)) (node (lf 14027448523) (lf 7453115184498247565320) (lf 14027448523) (lf 14027448523)) (lf 1657386792661942320)) (node (node (lf 99516071190675) (lf 125351037239303) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 8855419040162426601526) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 7453376393276635529224) (lf 122609976533143) (lf 122609976533143)) (lf 2105589)) (node (node (lf 1269787) (lf 1035911484024717336) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 8486529204579442917448) (lf 1581121) (lf 1581121)) (node (lf 105784551419033653416149022) (lf 7969930269934786052116) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260711))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (node (lf 12148056227) (lf 8855419025868775440412) (lf 12148056227) (lf 12148056227)) (node (lf 48933703852041) (lf 1144046255204073568) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411765419) (lf 7305793449980110340134) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433759) (lf 1116992772206690358) (lf 1433759) (lf 1433759)) (node (lf 1062946280693858444) (lf 9371846808334429126708) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448521) (lf 5903633718300100444168) (lf 14027448521) (lf 14027448521)) (lf 679987)) (node (node (lf 84023517546408279781031942) (lf 1080990363466727526) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437260579116744491030) (lf 8412616123096857378880) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426882121) (lf 7305586270103599759372) (lf 66526426882121) (lf 66526426882121)) (lf 17249067249)) (node (node (lf 2214830101) (lf 1143997876692320280) (lf 2214830101) (lf 2214830101)) (node (lf 5033730115) (lf 1026938369496236116) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 828755799991205910) (lf 53332690018337) (lf 53332690018337)) (lf 3522869))) (node (node (node (lf 581639) (lf 3506559) (lf 581639) (lf 581639)) (node (lf 10846928735012479320070) (lf 810742496564248620) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698537163) (lf 134702523547656) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 122058139484222) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 1026930672914726923) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446957) (lf 1035926877187604532) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569923) (lf 7453205256490795139080) (lf 14698569923) (lf 14698569923)) (lf 2023543)) (node (node (lf 18143619768341) (lf 9371648634557661675544) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107974297) (lf 1116998268757999680) (lf 101717107974297) (lf 101717107974297)) (node (lf 136903761928345) (lf 5682272796012252938260) (lf 136903761928345) (lf 136903761928345)) (lf 3383707)) (node (node (lf 6375596055) (lf 810733700471226396) (lf 6375596055) (lf 6375596055)) (node (lf 11953940559313576148996) (lf 139646433230932) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15772475619) (lf 8191246163922941165590) (lf 15772475619) (lf 15772475619)) (lf 3211591))) (node (node (node (lf 106507) (lf 1116976279532273688) (lf 106507) (lf 106507)) (node (lf 12416508041) (lf 94564443127852) (lf 12416508041) (lf 12416508041)) (node (lf 15906513037) (lf 1103473179177041956) (lf 15906513037) (lf 15906513037)) (node (lf 140203907735759) (lf 999917870841004094) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10403111059) (lf 128652189450324) (lf 10403111059) (lf 10403111059)) (node (lf 16174817457) (lf 9150485880549023481910) (lf 16174817457) (lf 16174817457)) (node (lf 48934106488855) (lf 7969786148149640167432) (lf 48934106488855) (lf 48934106488855)) (lf 17114783959)) (node (node (lf 119309428007063) (lf 7379562404179991855128) (lf 119309428007063) (lf 119309428007063)) (node (lf 136902151184537) (lf 963880277863219272) (lf 136902151184537) (lf 136902151184537)) (node (lf 122060489179290) (lf 8191075026037589147668) (lf 122060489179290) (lf 122060489179290)) (lf 3211543)) (node (node (lf 87045020344130017658339344) (lf 9371765730346996776988) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98531217821735768226848774) (lf 8855419057754612645974) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 7674593220167616217120) (lf 1892455) (lf 1892455)) (lf 3162463))))) (node (node (node (node (node (lf 286731) (lf 3440993) (lf 286731) (lf 286731)) (node (lf 106113677910169) (lf 864776896805077020) (lf 106113677910169) (lf 106113677910169)) (node (lf 127007486189767) (lf 1117010363385905238) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526599) (lf 882806692772347936) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1269899) (lf 1026906486007955484) (lf 1269899) (lf 1269899)) (node (lf 828759099600830600) (lf 1116987273641623596) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129755929673868) (lf 134705074077790) (lf 129755929673868) (lf 129755929673868)) (node (lf 140203773452495) (lf 8781541999571487998020) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1220629) (lf 1026938371845161046) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 1035927976699134006) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 972878683709308936) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9372063017957162926262)) (node (node (lf 119307280490633) (lf 9371810764144247308312) (lf 119307280490633) (lf 119307280490633)) (node (lf 1458330) (lf 981894676372734024) (lf 1458330) (lf 1458330)) (node (lf 745501) (lf 7969759133148945661972) (lf 745501) (lf 745501)) (lf 3408153))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 981870486714220572) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453641) (lf 1035953265466703968) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121016393) (lf 999900283352629284) (lf 8121016393) (lf 8121016393))) (node (node (lf 81605370723245044590002182) (lf 1080962875676033076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 8412535051706494795828) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 5682263782215928414216) (lf 14966972619) (lf 14966972619)) (lf 141303419117745)) (node (node (lf 99516339626117) (lf 128651921014880) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 1116992771199860790) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 7674755336560062316552) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 69826438225983)) (node (node (lf 14698127515) (lf 8043744270026546003992) (lf 14698127515) (lf 14698127515)) (node (lf 175926222913568) (lf 8855473093253559795784) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202699612367) (lf 828750302432985110) (lf 140202699612367) (lf 140202699612367)) (lf 3391789))) (node (node (node (lf 13221568645) (lf 3473785) (lf 13221568645) (lf 13221568645)) (node (lf 11611185285) (lf 1080949679992864796) (lf 11611185285) (lf 11611185285)) (node (lf 119311039013061) (lf 8855491123045232099428) (lf 119311039013061) (lf 119311039013061)) (node (lf 1062978719843958954) (lf 8191291208715307974694) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1140957193) (lf 105562176749632) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 1053941275965423668) (lf 7449468967) (lf 7449468967)) (node (lf 16174948497) (lf 7305586267904576503816) (lf 16174948497) (lf 16174948497)) (lf 2007219)) (node (node (lf 118209782161559) (lf 1144050653854679160) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957911) (lf 9371846814931498893376) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332377) (lf 7969714092754625363980) (lf 53332287332377) (lf 53332287332377)) (lf 1157564758855909568)) (node (node (lf 720662262378037388) (lf 9372062965723380514840) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 1026940568519524436) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 936849887629803542) (lf 1859683) (lf 1859683)) (lf 3244351))) (node (node (node (lf 1122313) (lf 702645113813434392) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 819749696624312364) (lf 15503515811) (lf 15503515811)) (node (lf 129206509461699) (lf 1103490769752735756) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826438324327) (lf 999907981276201030) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879587985) (lf 1144024265575612488) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849709) (lf 8486529193584326639668) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933445) (lf 7305649318299359805448) (lf 5704933445) (lf 5704933445)) (lf 8523800679)) (node (node (lf 48929945346057) (lf 9371720692151699734552) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639129) (lf 8855473088855513284672) (lf 12416639129) (lf 12416639129)) (node (lf 1117012018962432152) (lf 7305586274501646270484) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3178765)) (node (node (lf 10671579287) (lf 8633886960198017777692) (lf 10671579287) (lf 10671579287)) (node (lf 13490495621) (lf 1144039658134208596) (lf 13490495621) (lf 13490495621)) (node (lf 8634112179769926238370) (lf 8191291199919214952470) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244363)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677861009) (lf 9371810766343270563868) (lf 106113677861009) (lf 106113677861009)) (node (lf 127008023109831) (lf 9371981935014948159574) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805189808295) (lf 891800691847708704) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 80999653353768227677749252) (lf 94567060373548) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101166882275464) (lf 9371909854331165917228) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449747535) (lf 1103503968992739416) (lf 7449747535) (lf 7449747535)) (node (lf 8855513644349823500462) (lf 7969903275824812474438) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46731190542357) (lf 1144031962157006934) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170915) (lf 1144014369366638646) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 972852292208803848) (lf 122610110881991) (lf 122610110881991)) (lf 136905775325369)) (node (node (lf 119309428007049) (lf 8486403077401597247512) (lf 119309428007049) (lf 119309428007049)) (node (lf 35738356211759) (lf 9371927884122838220872) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826911) (lf 972858889278570516) (lf 1826911) (lf 1826911)) (lf 3244321))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 1053928081825890332) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 1144039658134208608) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121098313) (lf 891813892429758502) (lf 8121098313) (lf 8121098313))) (node (node (lf 1433745) (lf 900819990092513334) (lf 1433745) (lf 1433745)) (node (lf 1351106279510409228) (lf 8486367063997741006900) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040845519) (lf 666607515802435592) (lf 16040845519) (lf 16040845519)) (lf 9445818464107209818288)) (node (node (lf 810731505810817156) (lf 1035953267681312868) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 8855473083357955145782) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348821) (lf 8191327221019652587528) (lf 53332287348821) (lf 53332287348821)) (lf 1720444884026638398)) (node (node (lf 14698111123) (lf 9150548914451132366872) (lf 14698111123) (lf 14698111123)) (node (lf 141300197630113) (lf 9150639012831959007304) (lf 141300197630113) (lf 141300197630113)) (node (lf 1144036915530088654) (lf 8191075027137100775446) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3211569))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 15369281669) (lf 8634103132980131954716) (lf 15369281669) (lf 15369281669)) (node (lf 936859236700815496) (lf 9150666050922397696102) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726061) (lf 972874282441359408) (lf 15906726061) (lf 15906726061))) (node (node (lf 2214731785) (lf 963880280480464968) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 8043744285419708792884) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 7305604282303086018568) (lf 5839167571) (lf 5839167571)) (lf 1859795)) (node (node (lf 118209782210711) (lf 7895909108658213191704) (lf 118209782210711) (lf 118209782210711)) (node (lf 1107986675685277862) (lf 1035933474257272896) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 66526963769417) (lf 891813890684928012) (lf 66526963769417) (lf 66526963769417)) (lf 3227907)) (node (node (lf 87971467526284) (lf 774704903452196892) (lf 87971467526284) (lf 87971467526284)) (node (lf 14161633475) (lf 1117012562409111636) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 972859988790198294) (lf 7181492323) (lf 7181492323)) (lf 3440961))) (node (node (node (lf 9740205143286557491204) (lf 900803497418096664) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 127005875298467) (lf 900814489111822380) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027415749) (lf 1103469879702585366) (lf 14027415749) (lf 14027415749)) (node (lf 132507192090855) (lf 1071975470918910040) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1543675923) (lf 9328918612) (lf 1543675923) (lf 1543675923)) (node (lf 12953460909) (lf 8855473082258443518004) (lf 12953460909) (lf 12953460909)) (node (lf 48933972254741) (lf 7305658325498614562824) (lf 48933972254741) (lf 48933972254741)) (lf 7986798647)) (node (node (lf 10330573015638421454868) (lf 8486313005409049673752) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115288703129) (lf 1026930672914825288) (lf 106115288703129) (lf 106115288703129)) (node (lf 6107586635) (lf 8191029990041315360788) (lf 6107586635) (lf 6107586635)) (lf 3211535)) (node (node (lf 35736342749209) (lf 819740899725983772) (lf 35736342749209) (lf 35736342749209)) (node (lf 1630279) (lf 1080992560946430036) (lf 1630279) (lf 1630279)) (node (lf 1603336999258325028) (lf 6125057710773940551712) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 1597573) (lf 1597573)) (node (lf 864779649745617040) (lf 900805693824106524) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8486466157489704943750) (lf 1053962166686449754) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108012517094375590) (lf 7969876233336327274528) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10537279629) (lf 900818890580885556) (lf 10537279629) (lf 10537279629)) (node (lf 11745468587) (lf 1035922479141093420) (lf 11745468587) (lf 11745468587)) (node (lf 6375989319) (lf 6493884492663606050824) (lf 6375989319) (lf 6375989319)) (node (lf 1974385) (lf 8781650087062056714310) (lf 1974385) (lf 1974385))) (node (node (lf 83418980732527781374738436) (lf 119856096346202) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 9371909859828724056118) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631447) (lf 7674728314962298044424) (lf 122609976631447) (lf 122609976631447)) (lf 9445854497302812229816)) (node (node (lf 7969822186296669536392) (lf 981868287690965016) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 69823350956063) (lf 1080973869248675912) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364451415) (lf 7969885233938512265236) (lf 69825364451415) (lf 69825364451415)) (lf 3162407))) (node (node (node (lf 1409392645) (lf 3424627) (lf 1409392645) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 963856088607408156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166948361) (lf 1080992560946430048) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545428901930) (lf 972868784883220518) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1302663) (lf 1026920779659116598) (lf 1302663) (lf 1302663)) (node (lf 1062946280693907620) (lf 8486403092794760036404) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192777) (lf 7674512142180183867400) (lf 62128917192777) (lf 62128917192777)) (lf 974899)) (node (node (lf 47832447000599) (lf 1080989262411497483) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307680295) (lf 7896107289032050409536) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348809) (lf 7305577262904345001996) (lf 53332287348809) (lf 53332287348809)) (lf 140754603131102)) (node (node (lf 18143888236557) (lf 1035911484024815640) (lf 18143888236557) (lf 18143888236557)) (node (lf 140750441808032) (lf 9372062992111659581512) (lf 140750441808032) (lf 140750441808032)) (node (lf 1144036915261587614) (lf 7305658333195195957270) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3391797))) (node (node (node (lf 73735) (lf 3408255) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 8855473069064303984668) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 1103463281693196296) (lf 1663051) (lf 1663051)) (node (lf 1941733) (lf 8781623053369664536624) (lf 1941733) (lf 1941733))) (node (node (lf 5436088337) (lf 109960491696200) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 8855419039062914973748) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 720650711330979848) (lf 14698602707) (lf 14698602707)) (lf 2040053)) (node (node (lf 7896026205551489900678) (lf 8486204919017992585240) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1107986125593821334) (lf 981890278326222912) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136903762043081) (lf 7969885229540465754124) (lf 136903762043081) (lf 136903762043081)) (lf 3482023)) (node (node (lf 6375612447) (lf 8633850931400998748188) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021443) (lf 128649974775892) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772459235) (lf 8191237156723686408214) (lf 15772459235) (lf 15772459235)) (lf 3195205))) (node (node (node (lf 13490069641) (lf 1026904286984699928) (lf 13490069641) (lf 13490069641)) (node (lf 11208532105) (lf 9371846803936382615596) (lf 11208532105) (lf 11208532105)) (node (lf 15906463885) (lf 1103492969447112726) (lf 15906463885) (lf 15906463885)) (node (lf 140203907735783) (lf 999907975236206654) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403094675) (lf 125353654517844) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607917) (lf 8486403093894271664182) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232775721043) (lf 7305676339897124077576) (lf 52232775721043) (lf 52232775721043)) (lf 16712130775)) (node (node (lf 84122774184073) (lf 8412535036313332006936) (lf 84122774184073) (lf 84122774184073)) (node (lf 136901614280857) (lf 1117002666804412488) (lf 136901614280857) (lf 136901614280857)) (node (lf 120410684874907) (lf 720657308400746516) (lf 120410684874907) (lf 120410684874907)) (lf 3195157)) (node (node (lf 35736342700049) (lf 8486322014807327686684) (lf 35736342700049) (lf 35736342700049)) (node (lf 56630687948871) (lf 1144050653250650196) (lf 56630687948871) (lf 56630687948871)) (node (lf 1099004218327990436) (lf 828753601639006240) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3457387) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 8855337961075482624028) (lf 2886000675) (lf 2886000675)) (node (lf 4899528773) (lf 8855464095949909688410) (lf 4899528773) (lf 4899528773)) (node (lf 8121016421) (lf 7969903254934091546656) (lf 8121016421) (lf 8121016421))) (node (node (lf 11611119757) (lf 98965375418420) (lf 11611119757) (lf 11611119757)) (node (lf 11745452195) (lf 1144008871808598060) (lf 11745452195) (lf 11745452195)) (node (lf 14027448519) (lf 7674476113383164837896) (lf 14027448519) (lf 14027448519)) (lf 141303419363537)) (node (node (lf 99516339626131) (lf 125353386082400) (lf 99516339626131) (lf 99516339626131)) (node (lf 169328347856932) (lf 1026920777310273590) (lf 169328347856932) (lf 169328347856932)) (node (lf 135804653068439) (lf 7674737322161552801800) (lf 135804653068439) (lf 135804653068439)) (lf 2105581)) (node (node (lf 10671595675) (lf 1053925882802634776) (lf 10671595675) (lf 10671595675)) (node (lf 35738356162593) (lf 8634103157169387765832) (lf 35738356162593) (lf 35738356162593)) (node (lf 105785658228184424664121374) (lf 8191327227616722354196) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309863))) (node (node (node (lf 4630683653) (lf 3375481) (lf 4630683653) (lf 4630683653)) (node (lf 15369281699) (lf 9371927859933582409756) (lf 15369281699) (lf 15369281699)) (node (lf 5436416009) (lf 1144050653250650208) (lf 5436416009) (lf 5436416009)) (node (lf 129207851638955) (lf 7674737338654227218470) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695903) (lf 1144014369970962486) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 981883680853753908) (lf 3288719399) (lf 3288719399)) (node (lf 16174948559) (lf 6124994647185017716744) (lf 16174948559) (lf 16174948559)) (lf 1666396739890462770)) (node (node (lf 100615582834835) (lf 1117019160485757030) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512784544503578662) (lf 8486403099391829803072) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106505241) (lf 7969669056758351577100) (lf 48934106505241) (lf 48934106505241)) (lf 17249067201)) (node (node (lf 88521223397525) (lf 8486529178191163850776) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 1035945568885194836) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 7969786155846221561878) (lf 53332689952801) (lf 53332689952801)) (lf 3359031))) (node (node (node (lf 1122439) (lf 3539327) (lf 1122439) (lf 1122439)) (node (lf 10847144907794593103878) (lf 810742497369554988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15772278987) (lf 134699301715976) (lf 15772278987) (lf 15772278987)) (node (lf 62129856929895) (lf 891820490707484740) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456909) (lf 1035937874518523976) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 1053941275965521972) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 7674566185375712411656) (lf 14698569875) (lf 14698569875)) (lf 8523817079)) (node (node (lf 13745439023113) (lf 6641602569237720039448) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297269) (lf 1144019866924875840) (lf 136901614297269) (lf 136901614297269)) (node (lf 136354006221000) (lf 5903633724897170210836) (lf 136354006221000) (lf 136354006221000)) (lf 3178761)) (node (node (lf 6375858207) (lf 8043591149838238384156) (lf 6375858207) (lf 6375858207)) (node (lf 13490495683) (lf 1035953265466703956) (lf 13490495683) (lf 13490495683)) (node (lf 15504007363) (lf 8781541974282720559126) (lf 15504007363) (lf 15504007363)) (lf 3227975))) (node (node (node (lf 221195) (lf 1143997877296545816) (lf 221195) (lf 221195)) (node (lf 12416589989) (lf 1026915279752036396) (lf 12416589989) (lf 12416589989)) (node (lf 15906414733) (lf 1103490771497566246) (lf 15906414733) (lf 15906414733)) (node (lf 140203907735727) (lf 1071975465952673854) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12013723795) (lf 131950455947348) (lf 12013723795) (lf 12013723795)) (node (lf 16174686353) (lf 9371846809433940754486) (lf 16174686353) (lf 16174686353)) (node (lf 52232641470535) (lf 101164197068808) (lf 52232641470535) (lf 52232641470535)) (lf 17114783927)) (node (node (lf 88520954912905) (lf 7896071238244798824472) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622809) (lf 8412679177889687191624) (lf 16711622809) (lf 16711622809)) (node (lf 120410617757850) (lf 828753600833699860) (lf 120410617757850) (lf 120410617757850)) (lf 3227927)) (node (node (lf 87046200935750735069642768) (lf 7379562406379015110684) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217821735768159698950) (lf 1026938369496318038) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927751) (lf 7969741125347505913888) (lf 7449927751) (lf 7449927751)) (lf 3277151))))))
set_option maxRecDepth 524288 in
private def p29273 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aa1fdc05d07f50fe602e83f887ff01741ff43fd80ba0ff2130c05b04c1099602d826484c7016c131413b80b204ea09cc059027111660418458812301f404847138dae1c4a412c845106d1f0e42287c29027211440947a790a21e9a3a7c83d0e9d1de641e87789017213441a4749909a1d223eac84d10491f4e3ea87d28f7b1f543de47ab8faa1eaa404c80b10111fee40587fa8fef202c3fb481f9062207a40ac83110291d4642a87509033215440c4801900220a23ffc8270ffd1e4641387908e9b213c3a647d7909e1f5a3cac84f0f291afe41d86be906720e435f475190661afa007c751001d1d3e3a7800e8e9b1d3400747498e92003a0fec0cf00ae07f27afc05b1ebd3bc60448ef09dcf02247734ee38dae3b8a75fc6d71d7d1c6e36b871a8beb1b642fa432f8db60cba198c6db066109c60318270854b0224152441380ca104a0a8c06102a1055e030815682b301840ac407b80be01ea050c08501410556030815482a701840a945f38db217ca2fdc6d90bf517de36c85f68bf31b642fc432d8db60cb2199c6db06650cae36d832a8e2b1b5c38a47198dae1c6238bc6d70e2d06c604381b0882b019420a441180ca10427bbc6f51e213b3636d8ecc9d8f0f247634e9d80c63a727bac6570e4507f60fe80688f3b078c03081750f393ca62f1802a8f5320c43d447c78cb60ada389c5570dee1c4a20bc065082d1e6e2da85b70737135c2bf41d9858a0764794839b0f3620f43e34f7387be3dc626184809edf03bc0ae81389edb078c0614f6b8812149a224c04708911dce169869484bf016c12f40a78ee6029a7b4c0eb1ecf12840614f6585d6030a7b1c7db0ebd3d861b3834e9e7b3cf40534f5f85863ca27aec7dd0fcb213c3f24f5b81120b2c061476d80ae029c3b6884d0ebe01b4001879e9e7f0be40614f35814e3cfc09d446d811611b2078c1d900fe03c212ec33b04b903c6078833b02793cae02b8163027520d63b680a68f3f3cac12f476590a220d435f42df8ec61ec212ec05705be20043cf825d0016000c79a42df80ae1d943c182de9e7b3cf413147e3859e1a523ecc83d0fb11f263e487e28edf1dbc0534f59859e1aa27abcf55074d3d2e1f08eb083fb3d2c0fe429581020a527a2c08501be0ad47a24f5590861f3a3fcc8510ff13d4e32e86129087211442147758eea029a3f7c8510fdd3c5e78b831e8e5b1ba42ca872c9e3b0ee4417c0dd105d214e42a88531e393d4625180c29e9f12bc2da474b81b61d2a7a6c83d0f353d2e3c78763907a1d8a09ec059014e3cfc09e4f4981d2085a768c0431da11da642787689e4f3c9c1704f45809602823d1c84f0f453cf679e879a8f2f016c7a24753814e02443b6884d0ecd1d2e0428041014100163cb879f0e961d4c3af87e100091dc63b880a6800b001403647df907a1f7a7a3c79f10021f827a2c21f04bd1ebe1df850507fd0b7e03480010271023e04782df0ed2213c3d74f4381163d0624e80c29e773cec053477f907a1dfa79fc77f1e7b20f43b84f3b8ee63b3c09c47b38ea61eca002c00507f520be04281c5105d1dee426877a9e4b01a40538f250ebd3ce63ed878a9e633cc43cb4f37909a1e5a3edc84d0fb51e7607a81508f031e04413879c9e6b04e40348f338ef63cc6426875e8eef213c3bb4f2f8ea61e7a796c8571037214440d4f2b8f3e029c3a987749e53087c12e4f27814e1eb4792c84d0ed920be02480a08eaf1d5c4174f23849a3b6a3e2c73d0cee1cd23adc75b0f893be677c8a948ebb1d744294f21828e0d4a78fc09709113c7636f872c9e371c3478cc3211e2f21043dbc8510f6d3c5636d8f148ebb1d7441f870c9e2b0c2c1964f138dae1d0438a4f118dae1d043894f0f8dbe1c32786c6d706d61c62785c22b00553c26375872c9e0f048c3dc4f0583f60e8a781c7cb0f7f21543df47b98dae0c341bb832c8eab1ee41d187550f9d3c0642988550f693bfe18383209dfb01e42294efb826e0d0277cc58914fd20de41b86be8f131bcc39a47598eb21e2277bc6d70e251fd642a87f49deb0e1c1c4831905490c0642287b885db0c0417680c29de7009401385e69de308bc16982a49ddf083404b81ca9ddb1bc429d8eeb826e1422774c6c30e453b9e16882a49dcb193423284809dc71cec38a4ee18dd60e4c19f4edf8452089c1c54edd811612941e4846c9db71b6c1b6832a9c433b6c70d84251c413b6e21d84291c313b6676c8d2b084a348276cc43b0852347a76bc2e10f2e21343d64ed58e7e1c8a769c0b1017e0842768c05f01c605fc03d4ecf904e1e02766c30d06553b2e044838a9d9302d405d802a845708a411586d49d8f019425284109d8b0ca40944ec38d921b3c2924ec19b3e35bc27e8d988e371d0c38d4ebf8dea1c6275ec027078a0f1c09883270da91ff642687fc9d7703d40954219815602dc10a4213843202b41094eb98dae1c6a75bc6d70de61c5a75ac4a109953ace05e82148a530b3c34945238a521b2c29145b38db609342fd4443893e019422183c1082516be2d980bf0b5d112602f80e5089201ea758c255048600aa757c6e50aa61c32756c6c50e4520464288810820703ec08181c89d571cac754c83f1d4f21544294ea58dc615043864ea39d462f642998c049d4714e42a28bc09d431b943864e9f8d6e0c7a74ec22d05a209c274dc2dd0555) (ReplayFast.packedGroup 6 0xc841808806a19324140fd88c4a18f019403186770c31431640485c4a187018c030831306ad430643888ed03f6230a85fc06300c20c2c1a94e09919a162446a4dc780c2017c6e38d0502c6382285ec8752177162443850b98de60dfc77150b7916a42d62c488b0a167019403190b18baa185a857c6f31dc5200e3fa8802a15b018c030834ca1570afc00350a9857e1e7a3f3c00504bd1f6618983868917086c06dc2c704bd010602080db00f50f6e245845907b61f643f350a7895a104a852cdfb084e37f27cdc73d1f35428e34185dd0c21428637f87348ee30b040658770a13f1364358c3d10da905d60ba81528d5b1ab438f86b0a13b11747d747758eea19b284dc04f0bf1426604b8484a12f425c84c8955022228aa84cc10d0226266a84bc96d13c6043c5614fff90ce21c408988689dd319dc3f9c6fb0e651fc62288ee908a91ae61ec87f109e61ae435e85ef20ca0c823f8c7f10fe620543de8ffea0d7051c382906b212d0d761ae8f14a12f135c2bc90050a5542563198f2d0e51424e1bd9074a1231194243508f8baa17ca846c7050a41422e38f845f0909422632f85cf0c650fa632d809f05710f861f083e90055421e1c983a29f13022c0448f88a10b1bd483a4ff99ff2205a841c7b706454206180831ea0ff0914199507d80f20a423f6c7ed0fea14223e2c6fb0f8941ee2ab904aa0f3022c043857ca0ef04dc6e550758e861c52839c6510e4541c617e86b2a0df1974395506d849a17d2835c5590a4941a62a6906782223c6a832c8150f75418e183810d06414186042808703991dd64008774a0bf417c0b3833b1b0535766ae8d35036e357a82fccaf02ce363a77dc6f11df5417639f8736a0b70214044905a9f6f12447db505b85de0ae282cc2450575415e37283410e1a1d6c425505585020ee2829c4cb0909414604580870735413e36d8722a09b021404381caa0971bdc38b50498dee156c3a18716837306e46a350478e3a0c6436a822f0715411604184931015077e16281df0ee1410e06580d5192541060928332a07f1b9c395503d81ce40ee0f280c2a073011403d4ba78c5a18a45d34ba18c46189c30f8ba090a7214c41f43cd89b2146c1e686d49bbf01846ef503789ae3f2a81ac5cb0bdd3d567aa8ea09bbf019429146b7895a1cca1fecddf0c0236da1a2c48d084e3d8c1fe433d867a1adc1a25033815e085a818c6570be540be3268642a05b0c6c0154f3580b23cd214ac21f052940ae029802aa053177c38186d4a04f079c07e8158a00b129480250259ada35bc2878d66a0471be41af8716a04318d480fc29307091f3e18087cea03b0c4c1c2501b813e073a1bbc377065940661ba832ca02f0dec38d501582460cb2809c245065540463a18722a01f1be4789413389ae15ea096c133002604b2806c35f06a1402e40f8636a0131b5c3a08f8ca00f192439150058792104a409c8131039400e04f82bca0031d043914fff86461aec2f74ffd8ca21aca7fdcef70d9217d27fcc7bd063d3fde186838a8ae7165c2b94ff586de0cca7f9c09f034e07327f8c54f0e193fbe0a38fed8e0a14aa7f5c74505fa1aaa7f4c24d06653f9e03c819a9fcb0c1c1c983409fc708fc01547a590321e927f0c1a71fbf11942bf4fdd8e0a051c1a846378cc218da7edc5d70c813f6623285789faf176c0154fd580f211527e9c74505fa0ee27e8c8410e193f3e36c8f749f9b1d143914f3f8bb6176401542e785ce3cfa7e5c1a70af53f2633f80c29eab3d541d14fc7849a0caa7e2c29d0c853f0e0c481c89f830a741c24fbf844e0a927dec083010218e23f0c84310391f7e421870c8c73172c31c400780b61f843ef8f2f0ee2001c12f4fbb810612544054445878211142084fb981d208527dbc3bf085a3ed61fd8f639ec6015a7b3c1e501d23d9a7d9c03501a210e402b4fb18bba19027d7c5a11f5b135c2bc4fab8cb6121a7d4c5dd0d213e9e38d821482f3079c0bc81509f4b1b54115802b0bb2095a7d1c1db067604e27c0c64b1f013df604f81ca9e531a4c7be86908bcb179479446078c0e182c36a42b5875220bc0e28049056a3e2a798c3cd07961b52037c42d0c0601bc798825e9f430ebc3914f9f881226727cec49f08253e6e33e87329eff3dfc1304f9986160caa7cbc1eb02a13e5632686469f27175c2f94f6d80c23db27c8c6a70d4a1c8a7c7c73f0e693e3632987229f1704ac09980f906553e262ee86469f0f19cc0614f8581ea05623c6c1ff01221da43c64f83908a0fb27c0c5d70c8d3dfe7a383fc8ef31de43b54f7d8bba185a427c7630ef21dfc427806a9ef7133c7954ed7863e1edc3e683a084cb1e041324699857e180434c8ed704bd3de608f823d00553dbe1e084169e7b12b41e084129e571d443da4ee9893e105a765c4c30d653af632687229d6f009407f832d04ad21561f286571dd217ca428c64f0571213e08b8531027521363e983a2908b0f1c1e286d4907b1cec75b483b8f7e1ed2047c7411d7100e606580390552023a1aac35502a520e61948837809e04ba1aac705069d0d361a686cd06a920d61318f4707f5023e03e808e8f3f016c3cf483180b63cf202ec0511d79001602e800483b3016c0ec40f1858a03c23d7c4930f5d20a60438eca904f074c7b7406d83a63caa02bc05700d901a602b806880df015c037406b80ae)) (q (ReplayFast.packedGroup 6 0x151c46a4daf91da15444664d6f817602dc37b8d6e9a23391c1bd83f500c636bc72480611bd2344471c8e47016e02ac74b82171c46058c1b4886b067639f27dbc6f31d2536be1fa8d111c8e412c83b837f1c72018405b80ab042e36bc0b68fb6a0ef0dec723504b9a220fd471c81671d2e3ede43a852f10e13a5e1bf8e469c730194030805f1a5e333427e8d229a2301841fa80650a46391c4828e971c723edc82588c520ee21cc1b58d10a0ef02dc055805f02b607ec10b8ce2a0970d94688cd1111653ede723837b1f6d3ea630b8fa90c313ede03083f500ca148c74b890f120a391c4628fb7209621cc1b588b307263742825c0b7015601840ad81fb042e36ba7dbc06107ea019429188c51c8e241405b80ab06fe085c43981fb02ce388a71cc06100ca148c487806300be392467a8dbb02ce21cc1be836b118a22cc1c98e389d2f1bcc1fa8e938e763bda723c3f51aee0184032852300c639b47338dcb1c6a13f438c86f50c0624226bbc0bb016e01940308d770e7616dc2da86f71bcf135c2934d77817602dc6bb4d2d817602dc055806102b634b4723816702da372c6f38da69c8f34b40ad80bb016e02ac0308e6d1b92058c7058de7842e1d0c6bbc717209635be37985b69a5b056c05d80b70156017c69682170e861c5c82586f30b6e3422696cde700c2017c401cd0702ca33021fac80307ea35bc6bb8d2c9c1b378c7068cad00c2017c721c15d198138360308de31bcf017c66a4de39bc6058c0b48d629bc735d40af8da69aef02ec05b85b70a221b5c6bb871106f61c8c05c86530156196c181806300be0dd4402828a9baf35f43914dc782c638326bec0bb0156194c2654d2d9ade0fd40ad85610dee34b46bbc15b017602dc055871520ea1d0410b84cb1b8d34b66b783f500be1b5c05d80ab0e2235dc6be8d2d1f1a132a6bec37b02b6006c0088dd71d2635f26ebc06500c237746d7842d1ffd35f60af81631af935de0ad80b70156378a6b7c3f502b6200c05d80b70156155c2db8d771ade375c6f1c37b042d35be05b80bb0b6e056c00d80111ade04bc1b8835f1bc535be030805f1ade33340ae8cba9adf018474b81691add378e05b80bb0b6e392c0ad8061003600444068d111d2e05a47498d6e9a23018402f8ccd067634426ebc06100be338c74b8dae9aef375c1fa80b7100602ec2ab85b71c960194031805f1a6a42946f18d771c8e1a8c1474de3816e02ec2db80611bc5375e1fa80b7100602ec2ab85b700c2390c6eb8d35214a378e45c90771211375e40180b70176155c2db83f51c86017c0ad86d7015601940308711219633346ee8de7088e375c01a837b042e36bc0678fb71bc611c439150cb900602dc05d85570b6e0fd40ad805f0036004474b90cb06ca0dc485b812f026e32ec47481111135432e05b80bb0b6e056c055805f0036004410b8ce302ba3a4c65d4e9782b602dc055801b0022057c0b1837b042e35f4749c375025d392e0ad80b70156018c030805f0036004467a8dbb02be058c71a8d851c0204bc1b882169c8702ec05c806500c617f43498e471c8617fc7254e478c06180474b4d7780ca018c74986031c8d0fd685e837f1a6a42dc40190a5016e02ec2ad85b70aba35a46bb8e5d219643341fa8d6aa19b239c1c988c0a19723241c98940a14b02ec05c806500c61bd438a86170c321d047d44d77816e200c05d855b0b6e35a483a86f51ad635dc1fa9093924a38562c488f89aef15747044d6b920a16244744d6980ca399a69ac06300c21be41898352995f0e4c78488ad874222563e9885e900742e440190bc900b004400e86570cb6095a401c803100a42bc1b486f321260dd485c880d112a07ec456889c912b42bc1ba86f3212622541b48803101a201485c88ad80c6017c00d8011025e43040888cab00c2017c00d8011025e43040888ca5067632ba406c8b503f622b2401c805016e42e405586f3215e424c10b836906ea1cec29680bb00ca018c02f8cd119be336c3018d351ad222e486384cb0e26200c4064d698de642e405b80ab2126085c402805f00c633440308807197934d602f806319a2018465e886b100f0cec66b4805a15e0da4379909306ea42e4296806300be34d4403887510da21ac4028868900f14b485783750de6424c1b48d35101a385485c88030aae23544578807112d35963db8320901b018c02f889911da22c446188058b8a0c1c402880d0f6e1f4c18f83a704620b5c14548038036004409780b70156085c4018d5d82223572401c89b113a224c26785c510063bb26aec06300c2357c6b98d770676162445a4d359c2a006c85c8011215e0dd409780b701561bcc84982170e7602ec0328061019e43047ff8713219642940b181691ad6359c6b784470b62359401a8fb700ae35a43b0857508e61da469a8d5d0121432e852806500c601840b181691ac240963018d669fff235443781fb1181385600d90b9002242bc1ba812f016e02ac3799093042e0da429680610832158470a90cb1ffe430481290a58b1221d2812c16302d210b48124fffa14a006c008812f00ca018421684391b5635e4709815f1ffe11ec0e750a580ca018c85286031c31385620c80bb0156018400f80112166431c1f684cb217a38546b5c16302d235aa70ac4391c29432e49288791192229445c88f903f6201e18381110b8a) (ReplayFast.packedGroup 6 0x18c2ff861510f207ec7f588c89b3712546cd90e521ce1064002856921d143ae20f8d169a37107c68d50e980be006c41c8ce8a1cf439400284950832017c2b48d06a1cb439424a807f083202ec055806300be06246958d2f19e6132c20f86031a3211bc69486191c29439620c805f092a341c0318ceb000a007c008841f0c0634042af83ed1cba3852870c4cb1afa35e26cdc4951b3543762ea85f49b3710646cd8d7d017602ac265823100c6017c86e86a7051a10640028d5d21c1438e313862d125d438602f87230852319286fc6cf0d92149a86ec0630462436e02f828aa1b3006c008904f025d366e03f800500be366c25c8d2a9b37017c03f8d9b1a0943067dd875e91970b1412e4495892a430403f90d91195366e20c8d9aa1b310640028441085a35746c6c0bb016e02ac0328e951d22132c49c85b70e02379a465c495218201fc20c80bb016e02ac032842d088236346cd8c8b1d22386c2658d7d1195366e0028d5c9b1b10640028d5d019e10e4220800500ca01846ed8e851d22058c23d8d57005e01a43b08769012206cc6c6887d0c4e21e26c6c01b00220dcc0984d799f9a2242465c18110db3f3410b4495885a12523a9c7b7064918661df8491017602dc2fe89390b6e16d427a856b10da0ffa24ad0c100fe106400280bb016e02ac032801f002236546cc84cb1afa110421c8d971b2211bc23d8d931a6e00bc06384951b361a8c6c486191c2a24e42db8e5d07d9186620c80650c4e15a40c683791af2232c1cf8d8c892b020c03280611ace018c6c080550cba0b1c30084950c2a3fac44888c91af207d40e987528c2b18643648614912302dc0558890a1ab019486a50d7800a12e286ac441085a3992869c419219300142af50c7887210b472f50c180fe1064216909380ca398c05d80ab099601940318c8300be3ed67c8828e80ff019402f842500fe3d7621f8d02822f06ec08b4ee380ca01846d58e9382be35e272ec7012165382636f872890c71194320407f887e001403f84b98a9e150c480407f896e109402f80651a4601fc25984b9083200146908e5d02b606240c68cb319b6218c27a855e90c7017c0328061198e074c077806319de3cd41628d0c80ff017c0328c63017602dc041807f10c6347466786530aea382272ec065084a017c690806319de018466384b30972106400280b70156159c27a85c319b6084468681db06760b140788ccf038206fc64d8cb300fa03bc09e4e4b8cb6027c2444e098b6a35a639e87229abb06242b44d2d8832157a49cc6fb218d22460c6821690db3d7422c480d912222a411a89388ef30cec79d43f5816e02ac0ad82171c19045e0488779022d00166b48d2d07ea21b400285571c1202dc055815b042e006c008843f118236bc0ae880d025e0dd4419c06500be1094681480d80ca017c2128cb28fdb0da469a4005800a21b46b58137016e35a4055815b042e006c00887ed0b123a4c45847ed82b6006c0088e93116900164198e5d016e35a4055886d02b6085c696852d07ea12c4032805f101a00147ff8169089e43041ea90c90de2133c3f684f2800b034c032806300c236ac6d1848d0c0600146b78d5d04bd35be00680031f6920361fa883301a6397405b8d69015621b40ad821700ca018c030880d1b56368c2468603000a098c6aec2c51b51203605b80ab101920ce05b8d69015621b40ad82171a5a14b405d806100be35746668cbd1ade16dc8648ee32182133c725806100be01946638063197e180c37890930a12185c3fb85c710660cdc6614d5d816e35a4055886d02b6085c031805f1aba04dc864880719a1357605b8d69015621b40ad82170176017c00d801121a6338c6b785b71dc60dd41b48893116204bc6ae50d3816e35a4055886d101b056c10b801b00222034749d077025e0da47064e5d816e35a4055886d02b6085c1fa80bb1d2635bc2db8ee3087e23048648daf026e392e1b4880c9b5f0194030805f084a331a460c06500be109466d486d9c960fd44368e931a5a02ec05b8daf215e1d042db855b214921b66b48d2d017602dc72590af1a6a21b447390d7118221bc1c9855b0b6e3972436c0b71ad234b405d85570aba21b42db887f10d60e4c72e4e4b86fe42f26b4c37b1c961d0c69683f50e2a1bd46b78e9321a643546b450d790d6157445750d580c6180c71a50d391be157443c50d18ca217ca867c8ff0b1224a2706c06100be3832866c58911991f6e3af87db07f1392e3a1837b0e2a1bd46b78d691c96432e30190929d27019402f8425087e348a6d7c3f50e2a35bc2128d689a5b36bc1fa8d2d1d26019402f8d2f084e3a52749cd6f1d25429643a84b710f534b61fa84b1214a35dc6d780b70156018402f801b002221bc696837b06ea085c7ff8dad19c2057c0978d7a9aef36bc1bf8d771cd936be1fa84b11b5e0194030837f214a35dc291904b219638e421e88cca197233c2118d689b5f36bc852c06500be114a83bc6f906be42fa76bc3071dad412e825852f0a86233a825c8d50a62241274bcf2b063d3446032805f1a62181469042df85be0b821facd111ade0fd4749ce931bcd36be6d7887510de150c4384de7817602dc03280610b6e379c2da4e4780c6018402f8cf31b72058c6ff453f9c8e14fc4828551119d14fe29d853f11a9391e43a886f0a6e21ca6d7cdaf0a96))) (q (q (ReplayFast.packedGroup 6 0x11cc08a8d1d19ee0ef410f41158156004405082a700c6019402f8cef056233ec15f80d505c103c60dd80f0801f1ddc3b4805f00ca01846638cdb02ba03bc0318cef020e02e402a8011003a06cc80d813d193611ec2398d131a3a00fc1de8115043e020c007831d19ee086c1528ce71f26095a10fc081043e1d3209ec03701e3032404840d980ca017c21d8d2100c2331c0778c63083222441d680d91bae347a06cc89100be01940308cc71a1a076c0318cef075233ec15f833b0bfe0364259813d01e201f466781c1193512ce02f806518c612cc25a89290ca635e230cc6530be917fe0c680b701560842277c70506ad10ee02f8065083217fc2a184ef1a2610ec30c805f00ca018466381610a5a041c0c988748c3312e402f806518c6186221dc4190bfe019402f84ef1a2612e42a4854308761e3408381ce8f1b14b402f806518c61c8c1d6878d0b1e377c825478d816e02ac10b8d77125510ee032805f08f610ec68f46198e460eb410c45ff8a5a019403088e90a46163c00285bd91da153c480449583761e32004c37f0abd001e02f80651a06001c1bf805f00ca018466380091a4213d4696400989f614dc29e80051255001e20c84f500ca017c29f85611a41000620c80bb0156019402f84950b7a00043ee8d95099635f430c8cb7000e32cc02f80651af2336c0c4806319de00246c6869f1a4a180403280630c2a1aac49288790e8a366a004c1890d4e4362003ccb7083235f405d80ab09960194031806100be125c20f8cb119da33140c48d7903ba14143018cd9000e33e435186151a3617fc49240078c060afc06a800707fe002400690a88c331f74000806500be18626cac0010fba364e032805f1b02344c2188d1e8c3318646814d918e3e12226c4c06500c61c0430b4d81884a43aa65bc05f0036004436d8c57031204ba65ac41f19891f7621c87dc8927124c3cf47dd885a000403287dd195710fc74147dd80ca00042168e5f0b7a36440308dd51912106405d80ab099635f43ee81631af2384a3eec065031232243ee887d194f1c4439147dd8c4e18bc316887910f621dc3d7c651211d000671485bd092a163c20c801f003600446c080008ae31fbc27940019b1212540008e29083216f4216857087570eac391457180be125c86b80bb016e02ac031806100aa006c65b8ca5195611e4237847b099632d41df86030f5e1f743f284590ad615c465381b11af2073a6c4c4250003019402f80011b12365421f8cb29b1338a42de84950b1e106400f801b0022360625c818907da434c0978711065215946aec5f51a6f019403086cf0d9214aa000c41900ca38a42de849500c211bc6ae8d671b26077424980651aba11ec69b807d08f2435c391806500c2359c0318d8100be32cc05d80ab0996015438886a70ad2157c6c4815b09ea00026aec1891aba1c448694e298832435c05d80ab00c6017c7148e539f6a132a714c05f1c52394c2168d049ca738a421388329c53017c0328d03087e398a6abc6e30e1916f62de90e69a5311046ed4c618882394a2dec49518c216f46ab8d288003034415f880b1e6a1d7c00080689aaf10b42208419017602ac265869700ca018c0308055003600446cb8e531bb6390464580d103ba0afc237847b1d1e355c0418493208a00bc79387670ebe02441548069036638a40ad8ec49a5343542dec06500be43d487b8c61092a163c6ef84191a5214fc0c0842900ca018402f85bc9a530194031806100be015467e8d21199633cc24b81dd083e180c68c846f08f634a465087af019642aa21ac429086a344a87bc06500be32cc2148cb88b7b331c66d84fb0b7a241287acd030852341a630cc6121cd43ce032805f085a3b62630cc610e3a43c620c90ef817602ac7c884ca991710e42208e8498c3106403290ef21ae31842168c8b086e3222877c4190e4635f4873d0ef085a439a877c06500be3b62876c21f0f3d1e5e1618796a1d3230c16e88fea1cf0194654425d83b60972872ce151a413186032805f18ca318c20e8c60a1af007c00886d907d9434e25c90d8a187006c00886db025d424e0d387d89b1b062486c45678dfe430a25cc01f0022195c1f644958972125400285668c33107c6804567925610642b3855e897312e424a80051256017c47685491b1a186470ac41f1a31186624a8005125623b42a4805f1b1a34bc25c841900ca3b6402f80bb0156132c2378d2900c6017c67986190c0624926c6c42d0971159e31385668973125425c8d8d09620014495806500be23b42a48e151952348270ac41900ca017c6ae8f5c9b1b1254002892b0972106447685491b1a35748494d8d883200144958d8d0c4e249265dc8410f6e3bfa654c43f08823a4225cc4b900ca017c6598ca9087e3652654c495097201946cc8419017602dc05580051256132c313862d124a247c49c8e5d0b6d12e621680050972017c0318cab092a24ac30185678c5a249472e891e8973017c20c84b9000a14fc2b38cb88447088c11087508973017c0308ca5195a125425c8ca9031a32e427e89048973017c03081ed21a6064a24ac41900be125400290d7097232e42af805f1972018c6558cbb00ca32cc20c801f0022144420f860319620fb48598e148973435c00284950832019402f84b91a0635746904d9b83f6232225cc0050972366a2ffc65d00ca) (ReplayFast.packedGroup 6 0x1c0048001085a018402f842919950006030805f001204540038419000210b462c8cbd087601a2000c007085a0004004806100be024464881bb03da001c0838419017602ac0e780d9199235f4265805f00c2018c65f8c5900ca1c8c34f86150c06222a048c05f00120184003806900be018423d8cb480d336bc6644009800e10b403480090122045400384190ad2106402f86d70e22375c6c0407f8eba1ca2034c0090122045420c90d7097210646538568806f12e42424009800e000408a8091001206d403f8425031a056c031805f00aa033401b8cf100d2337a01bc0cd031a056c032806301e2086435186152196018c01b80ef00be0322078c03701de018c02f80f1019333440e980c9092a162408b40f1811a017c02a806919a6337482182bf092203c40ed8cd681e30154034807d01de017c4038f3a80d300dc03e80ef03a6032403480f0819b06340ad80ef017602dc031805f00aa033423d8c9d192632540418491077e074c09e8c9701aa0afc259825d09ea14143f28ca308b215ac2d8413d8832435c87840cd883206340ad80ef00c6017c6938cf119be12441df81d3088204ec3c287c90c060ffa03fc091036a11bc0048115031a056c00080ef000e018c02f805508ea0a5412d807f19e2337c0e981bb019204f4034c76b0ed21dfc12e813b014a0fc4034407f800200dc0048091022a06340ad80cd1182074c03f849484b70024003805f04b50a5602f807d04b7109464f41b58012024408a818d02b60004077800700c6017c02a825b052a0ac41f981b503a611cc20f8ced19f2326415f80d5037604f43b4825c87e7001c0488009052a0ac412d8115031a056c00080ef00c6017c02a83f30922107c6768cd919f2342c15f81d301aa1de21f9c05f07e512ce0e980d51e69110627a850521910ac6158808300be11cc1f9c41f1a290ac603e805f083e326212ec77d04ba1dba14ac0091b2509761f9813a84b7002408a80071b260864351806300ca1854352837f05e609fc1b985fb00be107c871880d19c9086620c80bb0156132a0ffc0b901560de418141b580be107c66c40cb837606d46a04091800e10b4000809102c2001c27e8115019607fc482854f06fe24320ffc06500c2148c2c780050b7a150c2a4892a8197019403088730a46163c43a80050a9e21f2048c1ff00be000408380610122064c67080070196107c68c847b194206ec0e788668197017c000810700c2064c6708d2b00fe21d2048c00721e6017c6328419017602ac26580910e8a375a048c419017602ac000800703fe132c031805f19e603bc08a80b7042a06cc10c8ca1006e096c3be87830ed23cbc04880cb19fa1a8c6988d1104fe122c674425b80be018c6798fa31a1d086602f847b1c2907fe02f8c65022a001c0008419016e02ac0ad815d19c207fc68c841b1a56085c1d68dd683ff106402f800102b6057467090e700be319423c80bb016e02ac43684ca822b017c0048115106634120fec33b1165045602f800900c6317420c80bb0156394a034c03700fa03bc0e980f101921dac3b3877f0e9e202c12d8138801310b4003c065000e045486380070002018403281151b8a057c64180090062106405d80ab087e398c23c84cb08f6353c06380690ec21da404881b31f9a086208ac009000e01940ff811518c20454000800703fa11040af82b083fb01940308d28822b106408a90d70002001c004843b03fe07f40af81fd00ca018c21f8e3f1ca239cc15f80d104b907f6032806103f90456004800700ca106408a8c8b052a10ee05d80ab21c10ac6068806500c601846ed8e411cea0afc12e41ff822a07fa14ac439195507fe032841903fe43bc65441ff8752224208ac41900ca435c08a4009800e000400481ff00ca351406380611b56018c6fd81071dc6383c10fc1db119507fe032843f0872386423d8e1283fb10fc6ec4009801210fc003406d82d200c401fc1d303f9002601f800700020194731806100ca37640778169019e00c420c90e700d21d7c3bd806d09ea00242b040d980fe221201fc03f03a6001c000806100ca05a4067803108723754034847b0ec234f43b480f0807f001c0008169019e00c420c80bb015635f426580d9007e07fc0b480cf0062019402a87231f221a7c21c80690ebe1d843b480f11a9a35646a982bf08de3eec6aa41ff820e106403280610db2435c63a8c8918ce073c07781bb022e0f64443403f817602ac20c84cb1afa019423d8473007e045621c8c88807f05a4067803100ca0154391869f007e0b1c21c8e81218201a206cc419000e019400080631c5e03646a5847b087238f206cc06100ca018c6db80ef18fe35f40b480cf006206ec078876b0efe213c0368e4109ea329c2af403f88723a1a007c06321b5001e02f806500c2331c0008d03000e036466d81d301de057409d877f0f1e1e0c3d98ecf0efa10640078d1f01ae01fc0ff81b3037600fc64d407f8b7e01fa01fc0d700be01940308cc703a603bc0ae813b0f061ecc767806319de02ac02a801101420a9c01f8cf7022a0ac425b84b519f6218415f80a6807f017c0328061198e074c077815d02761df43d1806319de0b0c14a400f80be019466d80bb015635f42658697001e087c01b803f193611ec689421f8ed2017c0328061198e03bc0318cef00aa03c464d847b1a26)) (q (ReplayFast.packedGroup 6 0x8d47b285891492292c27389f30df231742968ef689cf172c18386eb0d621eec3da88150ea2139c81a4c5d846a1be438a836b18ba0c9435c87bb142e205426187a49ef304444a54f658e823cee2c48a489e6733142c48c2c89cb16342728ca71e653cd611a8d959b2a3a82799c58914893c6611a8f17860e3c5c3864ed98b12274a3f0c589140d13963f0858d05ce3c6465385cb1e6614b4299854d0a8a28dc4a98a4b13a6135c76c89f30dbe08d418386b10f761ed440a875109ca40d2799c5891496274c36f82351e5f1c3442088110f6e40d427883249e33329c2c48a408fc31f842c48ade9dd314d431c47e18b1a115c7748f190b12278455290370eba2b4414985330c721f847504f198b122b6a3d2c5cb206a0f5424486a90d66023432e82d70c661e941574ef18b122782774c3130b122784773c1a7070d3b8e3a08e869d9f04f47674ed98e0a051c2924ecf86c21a32765c1ed074d3b1617f8f649d6f1c0420485209d1f130c3544e878df20da438a4e818de61cca739c65d0c65397e16b86ac84f709ec2274e53846a1ac6183831e879f0f3c3584e518e821aa271fd0dd0c2a09cc3564e2984624372651c5330a8a2ffa631c5cf0cce18ca413c1a70e461b142bd474f8e061a32173c45d08c2383c04588270e9e06b40d38c631946162c44082e69947022c47682e698c716242c6808b110a0b9e17383190709209e22e84611c1e022c14d8ca718c6328c714858b1102209a714cca30116383c230829b18c638a271ec2f70d6538a622e808b11da209a651c58d0b12022c70784610536318c22e8ca7110a209e4138ca29c332f741c98b029c2b41941914e1384da185a6d7c2f31b5d33c61c98cf08d5f127425486ae9c1f137c0d7857a9bd71bfc39b4dd98e0218426ebc31320513756226804708a52136426885e9b5f092415b4d9d96020e4c5e84d9b800223526cac3071e2d0b9e173802b0573027415c4d938dfa1b526c6c6f50c351d4e3a9870c9b03068c0e64d7d88da12742444baf8c5218ac5d747df8dbe1f7a6bcc361069935de39d88c09adf00044724d5987263d526aac945125216544854d53828a148a6a7c027002e04ba6a6cb490b062d2a693c4c50185007e00f8d269a9713640154d4585ae0e9a6a0cf570e1932d665982f7196a06d400f846c9a7b0bcc15e4d3187aa12c47254d2d8dd60e4c3954d298406030a659c08b095211b400f83c31c96131c34f80c30e46067c6594d27817611b2692c3d108d9217642e8728996b022c17b8c67036a131c65a819f0185347637d861a9a370f441e185f2845f08bc11385f499db33b455f4d1589b600aa686c5450a922e52685c5450a922e5a681c6cf0d92148267ec3e5211d33ee1a88cf983ce03f40d84cf781d2132a678c7551dfd33a62ea8ce899df1b9c331872899db160c5604ce98dea1842673c6610cce30ca672c6610cce2faa66fc5930b2a2ee266ec1130222257266cc5390a9e2da23a9c7531081335e015831b19a7136c36a4ccf8b2e3002664c4db029a3fb2663c5851825331636b900099771cf439b8cb78d821c8a658c74505ee06d42368027196232d67e68cb38d8e0e1a658c1b103c20eda0dac4bf095206d20abc157033132ae36b90109953162444e4ca7834e328e2bd8ca18da60e1a429c8530e19327e11385f8993b0bbc15e4c9b817200aa64cc0530911325e2628c9587ce1222649ccbb1d41324678c8ea09917207c42d872a9913130c1f2844e98c702ac04c8c630055320e331903e98ff07840614c6785ee06d2632c3eb0911318e26382f90912014c15e4c618c4e309a62ec1110226254a629c001112d2ea612485fa974f2f9c8058be2974728843148a1e9743150c2a28ba2973b09242fa4b8385a61ab24cac001119923063798736910f03dc098486d8a8615142978b8290cf14e44ca484f83c20852419c2f10579209e14b81ad018520366bd8d9d0b7e367a403c5430a8a2aea3f3c24b1ef10f6e07a8eb6877b0ef41ed477189ae41aa03ec07d0ee1077e02d81de868b034c1a241b98dc606e206cc64f01b11f962168c8a8fbb187c5d3457389a615ca3d9c6531d95045e0f4811682eb078c0ba47a381a2410a3c6c3931e1105e607e81788f1307947dc478586da3fa202cc059104d1e0e18683848efb192c7ed435d82460d723bdc73d1dd11de61be90488c7718ec778476f8e761e223b5c2850d591da630284288ecf069c2be475d834e1d3e2bd87118da60e2a376c4af05a6030a352c6cd07090ab611a82ac8d1b0c4c1a7468b86fe3ae22ffc5590a4516f637e8f8e8a6b1f84386450b8e060d4c25ac6d10c2d12562eb864b0be91166068842888831b4c1a9406b9e6601aa21dc30d070d055e0ab8f85033510a66b787e6883f1bf426b85a30a410ffe2d1813287e7013c09841b98a66133c28540cb819606e46f543f19bc6341a158c6ed0dc61ba462942958c5618943178c4284e33b642168ca884bb187431586291751096e5d18ba1173908b636a88450433178401541b58e8a1aba09ec22d1dcd045e25385750b69045632685e308c61902078c22504e1036e34580c10d19036614e82b6819b082c064c73f0769013602680a0812314d429d854117b501a603488ed0a7223a2034c5450a662412004c87500ca0184297854510e621f4291858f0009001e30280da8003) (ReplayFast.packedGroup 6 0x19ec319846d196620740148a7d06020a9411a86b1203a2c0a7acc6ad0c2a0b5c179826d14fa3d4e5818f33846a116e1c98ed684f72f142c58a2704f6130c3168b6a84f7172c76e845708b611b401483c31c9609ec53d865d0cf608d431982a5103a407418086b11601116e00f8edd0116030422d84a904f618b4356861516d60bcc13383e70056068c77a427b8c5a1ab430a827b16d53ba676c861f0b062f5276cc61f17913ade0dd896719d93a7e16b8eca9ca32f3c2c18bda9a4b160c5ee4ced978e160c5e94cbb8376259c6764a4f98c63cb45274cb78b1a28224b3ccb512cd28ee2c68a3a996b194c65d49678ca6259a64fc6cd0c212a3e2ed8c9e95130f9422649678376259c535c5850b12305a4b3ccc512cd28ee2c285891475295602983ec92cf06ec4b38edd1a3611b425484bf1c7e115c4b985850b12305460d86e718c62074421870d0c4e15345c389b100f23222527c6670dce1ca2512c3070eca3f423a7c26d0e9d259e4b381bb12e6279c2c28edd0b12306c5488c13046a139c30f8b19182a09b438186150c2e12a46924a1d86023a7a4ebc3e9052e32d24b3c58d0376275c4b389f38b12161460d496783763b7422b86df0b12161451d8c1312ce0a4c31c881d10861c34316852d0a9a2e1c4d884c31df9279e2c2858915a9275e0dd89738b0a162460e496785e60fa240cca6b151e04dc4b34817854a0e1240ac0dd0141204e37b86d48f4b043c4b941bb8ca606ea35cc54b0d711396267875085cf0bf4356422b8626407437c8365027a0d3a0ddc1bb0e7a2054115426f945a162c5ea422b83761cf4442881709ca09bc33f845d05ce022c3d288fb04551e9639e8885104e09bc33f865d0ef61174662808b08ae20643d284c3098e265406147a58f4a204c5154885835a15ec365873690271e945ef888517c91e962e582350c66204c3d248858c3e162c5e9481994fe2a1c30f8a80902f13940dd8e0f08c2022c44c881715863e8c7bb48178e7a1dec562861f11822b2a272c1bb0e7a139440ac6d90e451cce1838f7a8d7716244f945c98b12290a2bbc2311eed13960dd873d104e37ac3bd82e70b1a13944f389d7149e29544fc82350b921ac43dd88150f5217bc31083d51db22872272c26f0cba1cf44138deb08ae3bc43bd84e50b9618cc40e83010b12274c11a86b113e5139652689f50b9e1bbc1838633103a0c0441284e906410c9618386ef0ea109be39e8cb70e6508ae06184c705fe1aca112c54515b906ee707846105ce022c13781bb064a3ccc6538a11146a28bc4ee8225146615dc514422591021b6422e8461011613947bb8f8f1eee1d0436c8e510d6622147a286950912175437a83eb00560894115861709ae11122bbc8810116115c36f854f0e1a21043db881b18c628b42ea90dd0be608c41f586b1063e00ac4f786bb044a3d4a192ccc504de06ec1928ca7145d0c9622b82e704de06ec1928577194e28a451a8a2b14661b7c30f862d145a284440b88410e1a14b429c8eb71449205e11a84570f6e206c18f8639060a407a2bbca7f15122a0c54389cf14fa1b7c81b875d14f20a4c29c8ee8864b329c4ee41bb84de205c36c8fcd01160b9c7078f330aee0c9422e8ef71eb229240458461132a3ddc36c858b1f1e26547bb82310e821b640d98e510d66221432e82d71e8a1a540dd84890dea217c1f58d2d00562c0c40c822a9ce739cc355481989ae3ee22bbc81704de206452485771faf162c5ed45778aee162c5eb457781160b9c7078f33132a11847bb82310aed3e3e23785f30d9e1b44364824f1f4906ee3e987ab0f7a0e9c0dd82ae9eef17ec2fa83eb1fad15de2308f771f1e207418086b10b162c0c5b685770c4e2f527c7c4570db2022c631858b11da2db45ea853d0baa43745dd85f300a6135c3808f0a9eef1b7c22b870d0b1621043db881b0d62318c581857717a93d662c58a7c902f331440b43258b162d2a0ddc1bb0649205e22b82e704de292422e808b102e162c5ed8b4b11da3f34362857b035a0bb480087450f65351617e83b2903309bc77b481783663bdc7ac852d0b162f5c5e98bdb14fa08d42e5900109863ddc40b903507aa3e3a40bc80f102e20643e98d450c65403e32e8e5e9eef162c8008bd3046a06f47bb900ba0ca0c92800cbd31fb718b45b64f7783e207d44cc8bd3046a40d41ea8fd49eb3162c5eb8bd317b629f411a85cb0dbe1c34420884b0c5a1edc40d87d316da0c9431984c3037a351632e8d450d593bde2c58ac09d6f135c75b4a498b162f72442cf590d6509be662826e8fc722b469644e58e823ddc77b86c90be611bc72887e30d6509be7ed82e709ca329c0458e0f1e66163423084571fc616244428a17149229142a486df0e1a21043db881b18c6290c2ea90dd0be608c41f586b1063e00ac4f986bb04de3d4e3818f530c653fa62a28a169fc716245254fdb8b1a329c7784f3387ca3ccc2f981a71f771b441c34fb98e82403c37c836b0ac23bda7dac6f71e213e8e1278fe29e670f9426184890be61d2c3688c8900ca3cca7c7c4890e9611522bbc3130db215da7c2c4d721193d963818e128aef175438183870aee1b52799c6d907ca12242f985fb0d9e1b240258fa498bb16245ae44e589ca3174662858918713b6626187b309120b5c04682ae98bb13942c682e71e66329c22b8ef11db2)))) (q (q (q (ReplayFast.packedGroup 6 0x2db229fc5330a922df21f8c82107ca157c1f5880d22120e04889801b00be018405580b70a7e0004097821707e221ba889d04d2225443681690db045e0e12884c80d10420f9487c802187d60f8c884910d0042436a886c08721c5008608d83e30cae008418c910ca213195c36c9061205a436c01285db09c21b54383823f21b920362d7882107ca157c1f59109222a006c05580b71b3614fc0978217039e11ec4068995000204444375115862620a4889c82107d60f8c86d8657004a0f8c888c23f1eed443e5b68585170d442641083e521f24424189882907c6195c08d910d9eee0fac1f18387010e442e11f90daa2130fac1f1906121b6176c32b8cb0a20303a478f50fd93ce2b02410c657104235a488087ab220643f48828589220f160c4755101904235a432b849d220114c65cc8531180d1276055849ca203440c87ec6571afa4404042809b0d9a0a7c1c248219f9e195c2d790fd0f563dc43a391031afa021404d829f104240742b187072202017c3f848218cae440c6be87ab04162084383910100be01841bc8191038633f2882c92b1252188c49251018cae35f48828085013641ac86d4f71836a3dc229bcbc30a6e2dda87ec5af21fa440224ec0bb003e132c240429f893a02e414f90daa20b1b4c86c84e0a203195c88091038bb217ca880c6571afa021404d80972206120426580bb2201440e32b8d7d0136021400f9101a1b643fe2ed85f28207040c27050fd8cae06d42438085013617cc2ed85d921f7436c87ccd9b21ef16244ca489f913e227486d50f58e763f3a869c6f320ba1dbc25785b10166434a56cc24d06612b4e30b861104d61a42567cacf15b216445694acf8b2a164c56750f38b6a34da878c4050c2943be05c82a4a1d70ed413f83b6a1cf18bc55b482186c62082871c3870712022481650e1810e02241c4498b8aa614e42a7898aa09b02a405982172099436e816802b21b3068c1c350d58fb2068c86a50d7a1ae15042aa8b7ca1af263429e89a8a1ab1f64863819f02a540b618c902ca1930e241c380890d9a432206ec1c9039a037410b4d7d9afa121a869c1e90a69432e12785f6a1931cfc77a8389208f0b4c39a4c9b8dc61b945894731834e3f3c2308731208e326c77a50c786261bfc68d8356a1830e1431d86d49ad31b643288d68a1573c0419050898dbe3c6a838c6611c1141ae36c83190bb61b52825c5cf0cce4082824c20d076d407e381826d0baa184a74dc651198922b6456872a9b3b0c4c1ab868d06c6054a67ecfbb0be520863ec901d0382127416583b08ae7165c70444118c2e184c25684108a6b02f477a419d994e318c80f81b5033a14d441081b50b062f3433085730aee2d24411c7431f9d15de58082dd1b3a1f8a2b9c1b5179a3b7411586f9169215dc2b98bc88a6b06d480f819d0a6a20862c18bd08a6b06d480f819d08ae160c5e68bcf0a6a18bc5b587ab8cae33f20cec457178a2f745ec86610cae06746558d4d05ba1eac58187fb9a5a0e4c45647ab8cae32ac6a68bd91dba1be42b98bd50aef175482445738df20c4c32b801f1dba1b6404584572112208c3d5836b070a332484f82930aee3a6a0cecbdd17b61b7c5ec86d90cae1c8c3a3819d16060c1c8258bd519fa18bc5b6419d8fb240740ce82930c6e20843fd85731d9e2eea832c2930711412e84485cf149e20742b68824a09333a430b84a905aa1a421b5c6f906260e141c3813d033e068c1b550458cc21ba43954ecfa03a1c14767504399423f2a81fc55d1d7d29168218a44a03f407c81f90438b12162c517503fa03e29165eb858d1489407e653900b9f7240062c4858317953ee65358bd6845b1bec1164fa380560c641164f8f986e18a46144e818e763a02623cc470c5218bc5cf4c47988e18b45d64b318dbe1b945984f7b846a3b5a7acc1bf03613ba60a8852a9db306742b9436b86ae1a341b581529d6f0e4c3964cf1821a07c46784e3f8e06178436a4d258092037c0504d1b827a0e1264fcc9f070d32ee56c858315c9277e4ef89e10b0e2b524efc5830b16277a503c3071e3528165028583140d32d636883849967176c658c23f0be92a3e38086d494530d9c3a749d7a01640d24b3c4a90d5916ee1c982e70b8216e41d188951e110b9e1c98ea11ab220fc2dd8ea71e1106ee381822c836b259c0da81bb1796160c5eb41b58ca633140da427b8dae0c4c37c86d4836b06ec13d82e70ca2346c23682fd0369127654782a485cf09ec4b381bb1ca206ec329874513ae0b9c254846d0052127440b86c71f99127616983850d8e1c8a1e8c74520e10b9e0dd865313ae259c76e82e7093a11b47e683d10d8e1b041c2813d0c3628a42c18bd30c3e2f52633cb010b062c0a631ca7b0b0629f24ebc65319620bdc32989d695130a5c1f44a299db22f1a513c65518cd09ee65a827a9087210c2c185871451210e5e2858b144d09ee0dd827b1086194424e8d1b08d9210e0dd896704f62a244218e509513194476e85d51c7e17cc25483e308d9210e65986df12ce06ec76e84570a6a160c5ea8c63103a210c38686270a5a2a245b645358dbe2f145e48a4f18c616e429a4cb392ce06ec6928bd084f7259c65d81bb1d6e09ec5a5896703760c062c18b4884f73944774827b0602130c2c190008603115c76e8ee90b96194c2c3858314522f747ac865d0952) (ReplayFast.packedGroup 6 0x841868f230e8d306e26c840307a52aee186889f86e640520e0c19d113e070456a8f4b1835070644f849d033a0f9487d86570382008448d84b6913f12740ce858321f6195c1f28cfd0be6021c2ed85d921de227a555c36f2029007e2618481003e2aaa0e0ccfd0be617ec04385d9157607048638acf00093d2e1868f4a95570c3441490210382194488f90d1155617d27a5c3751f8d2aae0d18f4a905b09342fb482389b21b5224ec49d004220b4555849d004216144118b869557162424e8021105b265425b4823800212de1868657070e068c8108829038217cc2fa83e31d6112760ce90fb0cae3a6c054849d07c643bc87e882321f6195c74d80a9093a0f8c877819d0b1229745638ab115922b3455f8899155612dc33082dd0b2640b4416869ca1df195c8848782a18f090c186882921de1e0a810c12704aa0cc275cc7151d721bdc2b0419d863a06721bec55d06fa1c6a7e1c1a7194135f64cb8d7d1d932f3416e8a7a922f163c295419d804206740d38ca71d3640822bbcbcd14f62d24330857690570f842f9419d833a43ec7648087105523be2c1858917a1127687d8657093920ae2c190fb0cae162447581c1105506760ce90f5004118ee0c68fc28a2f1cec18990c7203a37ac3b7836b0c76145c6c9419d8042208c0ce465f8cbe30d20cec0210cae33140ce88ef122e329c810c58f000a394632b8cfd07ca0fac0548e50922f161448b90fb12263942477c0210cae33140ce88ed11de29f45a58bdd17b20b748108ca70b1e0e1c1898caf1605408687d8e50833b0084411819d0b0a021c0d390fb1226070432b882b8be617d41f1910a833b008432b8cc5034e29f45eb8b4b17b22f740ce82dd0cc240844158ea71a5a319c18991231059408647681a721f6195c0d180870d3a12c424083e3222120b6416882b10363a9c39486b52041448e32b8bdd11da069c5e290fb0346021c2cb8bbb157609ec26c9111a222436a890c6610dd61ca2765c70d1e36212c08387d31d96072288fc651070e33f418c831b07c1447633e84c10d51446613386169e430d9c79051178baa17da886c4091bb13eee3818fbaa207194486e4fbb8812185a76fc379033535f60fd83a699630de40664047808e0a2a14fc24f0bf507062ed85d921b5008601081c1053e1a962d19036853f195c35283e5220643ec6be8085053e32d42f946a59dbe07040108cb107fe43ec7dd86571ad202a42f983e30d493b7e0e0802119620ffc32b8d69015243ec4ca8e519f76195c2f985f507c63b7c86d4cb18cae07046b480a9034e43ec72883e3221a32c4352c5f5047e1a9486d511580022342658c1c11ad2069c32b80a921f639441f1910d132a32c486d454b8a962082889c5450a9215344c6510d8da2176c8778384a1ff16142c48b189ca3069c87d8657038235a4054849d893a43fc88190da8e6327cc72841c18cae07047dd8731220b0f942f947318e62070477786d90cae3f340109105213a132c6328ec8a20b070487d8ec99f76195c2f983e31ab9319632b809b18c9070636c86570e623f340108087034e067c0d190fb157617d42f983e307ca08fc76490db08da16d403080ab1bbe132c2b4848506f2070287dc657002e026c1f58d7ca1e7160c5b5454b8a8e152c5cc509b97ba153c5bc5053964e150c57e419d822e067255dc1a3033e069c04385db0bb23b2487990da8e6300847e787470e620f8c1f58abb1ab93e967d28b4a9abb0e1c1c48019063243ba55dc0211f9e1d1c39883eb07ca0f8c04381a7033e068c55d8d5d047e43ea6aec6571aba3dda55dc0870cae16d405d91111d91201e4038abb15c6150c5654807a0a6201c2a78ab0a0a72acc2a48ac09f4b153c59a4cd9960615245794ca98b1216145ab41c1810e070c0e0819100be442a410c9bb1322150c4d147318cae33f432b81a7033e1cc42da811709421202398c1a3010e195c36c81b5090e026c2f985fb0d9e1b443648d371f49008632b8021034e329c410838707121b4c368831b011215fc398809b07d6426c0e648218cae008465381a710da16dc41083eb08ba15fc26f80bb016a0f8c01586d3045e0e2a436c0b30a692086250845d0901203625385b68043195c41083e307ca0fac0108d69101a02a6042808b015202d4829480da1f24432352c5891b3514de87e83f193ce160c55f41038b062f2201bc00110dd008641086570db200847e6810307d60f941f18657003244241c2838906320c6c81681c31d9202ac00f84cb006d040e32b882107ca0fac1f190610206442429b402190420fac1f18657222a0fc441086a50042444a352cca9113114de6298fa28033021c00c90e28a6314c44368cd90a6d186e2c18bcc8207445c1f8882107d60f941f18fcf0cae41848848103075a1a9440641038cae20841f183eb20c2442436c83f11f9a0f940e4810303460e1436686d1205a186c4ca8589220920362af911920c21b6432b8fcd223a436c877801b015602ec00f90b309c2132c40684851c1a07041c4511d804a13848354fa3a05a0e1230dc6d920d63e8c764806300ca02e4348861a901b1c1c83590db1ade21ec317886e8a7f14c4436898b134602445e14531901a14fc298511b8b062f3a88cc20b0392409c0ca51178cae20841f583e3222b0c4c80e8829221308bc877d0ef21b520365dd8bdb0a7a)) (q (ReplayFast.packedGroup 6 0x84804835f101e08ac3f1872f09e215be3fd8c1889e31de43a185cb0d7213c411a89730b0a319c33086eb060e420418f881d0f6a18cc2b787508d731c4c56a89b1170e2f1411a81110d71203e2d080210e5e008480485a1101e2f6480485851831203e3f1835f06461684010885b0dee203c87782dd12e616147a98ac090b71bdc5ab82dd1942203e1b4868d8626346c34647e38042402419185a10e761f8c3fd873b0b0a18ac3898b6c8fc7203c60c435f86461684010830d10b620a474d872f20121f8c1af87fb8b0a2f621afc7e3061a1b5c3fd907706be0cac19685850fce13646eb861d17a91fee4b985850cc22d2c58182dd0ff51f8e18690090dae2d5c4898c1d18320b7433087e306be0cac19687e709b2375c30e8c148fc7307458c911f0fc5203e3158713170d11de11a836b860e3a5a191c02106d640241918c050c3a0ef46004323804216841b5822b201235f42e590d31e560c8c37484d30b2e203c23b872910b23bbc592861d077a2c8223bc3bd08ed203e01085cb0b420dac11590d31afa3cac19184f18b0a2b02191cad515222fe458c82350dd20c1c5e285cb099e1d4440787b5206a13c41914f2b983a3cac54f4d7d9afa0daa4b9c97317b93cae5948c091e562b92650cad51632447c7bd43a597f230648228c1c86d70e942d0802106d6172c6504e19977644445ee43a586d60e92397ca910a2f161453e43a58042168428b8f072012442c397878305260e9488f85851c31447e58c839318390e961d28bf9163226c409b83751b810e962c28bbb17ba165c1d251118b2e1e32885cb5721df16145a54f2b846a0c1c2698ce78de23cac35845178042172c2d086d70a2e3a6c650cae90e662f2e2c28a908e67279c2c2823517f22c6435886f10e652ba65e28ac117762c0c57484d30de20c1c7954bc78136073a574ca7d1ca62c0a2d0c1a7063240dc2c785a10b4a00145d3874315d12e9e81b858f000a069c1c3831b061a168435285a50f36414477a80af033a069c1c390510cbf069c2308f49205918de8648ca088ef339c32f8c3c874b2f645ee866107490c660d383191941008600f8bcb004200ee2c48be080432f2c00f8e81003e1b5c01d874317962f1c42d822b0042069c81b84d7070e1c8c2c7857f060a115c8048477039a041c1c482930c6e0c842c48ba70f7518de31b8aec97972f1c01d8bcb0b0616243a19009179a18ac3898ec8a033394c5424f0d860e04441904bcb80762f2c5e3c01f1e1a2f1c7404f0d80762f1c2c1858920121f3c1de91109ddf0c1c37888249afb1d0c186837108760cb40df83b497971d0c0d390370b1e16842d2800515d33bbc1c48f5b06f60eca31bcae9154e2bac31b8f2d2241216e37b837120e91cbe81381550aef0c6c1c343bd86f642121d2d0331e5a1cba180c10704620cc201dc03b003e4064740403ba01240643e78583203243d48779009074a1bdc01090190076156c2c48bcb1e1a15da01dc30110b643bc80c85891796402433085cb05ba2afc11a8d7d0f9a1f4440887a710361d5c81a82af0c6618ac34e803b0779216e1d290190b06162437b862b10b62daa180d0190601217e2ab871890b7155c1ba8718874b402480c90ef06021f3c728858305ba162466f9001074a1ba45dc45c387aa204481a43a58cc21ca442d885f0eae1f4c34e85c3074a0e4c1b590fca213164c2ca8bfca1fb162463350f58b1229ea879c78d1e021ac2877c021203223ba4d3c5930b2a269a0cec2170339322e64590338b9618d280cc1a7178e414481b84d70b4a163c2bf800508c20e1c816809b1dea3d2481981ca9e93048404d81cc978f00845e34ca1994221b25e3cfc310db069c2bf8fcb08ba21b42db40218dae007c39d87230ca6008486481a721a644245e387ce9d93162487940218e761b5c391865306321f3c00f802106322f1e5e38e818b1243f2728c58918c52f1e2c485830c562daa180c58906011f3e2c4861a8633069c1c3838906323942010d0ef00421cec36b87230a2e194c00f8e810b120c042c18c6718c6265c5e38ec903f608d41d387cf0d613a0618e8ac7a09a069c7e183871f960c6c2d48e810339230678287cf064108b62c48ac6804308b401081a707e114d639d876f095e2302010c021045a41341c3831b203214d40ce80dd042e3d2409781c50162005c1f3846d090540661c3831b033a1b4c8268fcb0b523a0610b80af1de908b639d86d70e46194c00f830d105243d42c485830876069c0d1819f2216442487e85830b121b5c740901907be0f9c4758bcd09c208b4888c61d1791442e4758d269d031bcc36b8e80a1fb160c5e34e81a1fa3a0425385b0a2131cec38950fd89520f3c2364d27897a349a80cc4830386406287ac76f05a61e0a877c55d1f6d3a6e1ba90ae9ca31dbc16982a4833b07240e58049025d00867db863b215d007e87a801f034e0674877802111323a6c72850f5a1de06742c4801f00423a6c44e81a71ca143be00f8fc7834e10ea755c0b10b6d12de755870c803f007c7e7873b00423f1c877858311d612da877c01f1f9e1cec0108fc711da12da2a8c55116ed431e3ab87d09f8f16142c4801f1f9e1cec0108913096d33f63c182a501820b4c24e45bd895e16c224ec73f0b7a16c439c41c189b2364a00fc1c10e12008424e83e50cae007c7e781c10e12) (ReplayFast.packedGroup 6 0x20fc753835b21de161463383931a5a0e8432e866105ae2f6435684c31fb504f61d2847710a63b9c36f82ab1052244c3868841107e206c753862d20962e1c60a84090b3a2d5c392911f0e560e1432e813d0c290e9623b88531dce1b7c39282ab132e0e94196499790a61c9423b8ee70b5e0aac86c88290042048c2b18997070e0ca40cf861f0c5a054c5348abf0b2e39b255fc585177529a64898bf9136230545c38a7f1b9213c409b8b18932f1b7c392832b074b1c3441f8ea7074a0d6c87785851c32319a1d2c6df0e1a212c3e9883f1d4e1c945ab862d170e0d6c88f83a50e560e84261900e90a7214c2b582ab045625ca429c2ab04563b9c60e42ab8b060aaa394ca9914d1170e36f885285572afc77384770556154c2a2899704162a643148bcc85572afc2e18ecf08ee1ca436f82ab16923b9c87a8be5846a3c5c87e4bcf86c22e9a545c5891791299653d8a651516133c40743d18ca6130c1e84ba78e8a35123efc72d0fbe216255fc5c3157e11dc77387050b1218b430f8ec91792102413686150c2e1b3c36190c08b8711dc39486df0e4a2e9c1558ee70b5e43d45dc823520021624314862d179a3b2438686531082170c7b84bb98a7215145dc4a798a72151453c4ba785562d2677383f0957f11dc3948abf1dce27ce87a82350b1227cc6338b490b7243ca55fc2ab1dce279c55f4b119ff240d2155c58905552b1e37186e5162129fe11e824b005516761ad84f106561f9c19644f18e0609b42ef84050c2d0aae1558ee708ee0db41c3832d037e3f4c27842ab9dce400477384770e521b7c2ce835d0b06265c2a9870d1082206c8258bc90e060aaa2cec9f30aa6160c2ce49f38b0643f41738b488e5308ac77388ee88ef008400f8323004208ac23b8a7f0e5230fc61c8a9d15c62b1c4f94b4f8cba327a563c2350626139c59349f3804211dc77389f2904b0c1c375882495330de47e94a95881211320cec1a704561b4c18d886d1f9615fc82885a51dea02e4057865f03392a363828f2094ff008423b8fc713e5216e261865309111f8e26c85df151d1ca62c484768c370d6c7664477804208ac5ed84770e522c3430d87d88e532fc45fb911b0b96069c1c383890da61b1c1498fcb0b1e1ca43788bf28e5319848908f2d0c691bc63a28f8c88ef00845ed911b004208ac5fb8bdb08ee2b2c5a98bf10b962a1c0d386f10fb22c32378c2351ca60c1c37590f30f6a1d442c784cd1f9511de7e3911a8457007c115872917a6216c115801f0e522f4c663847704561ca400f8bd30fc62b6c5ad8a95034e1a943ec8ca319362c7c1838ecb05ba1bc4615485ba192069c66347e3803e3f1c66347298456007c39490c9034e3a02394c4770456007c2c48b4d14fe3a040d386a50fb22ef458286e30a7210ec56186f1060e3b2c16e8be288ef08ac010801f064730b42c48be484571f8c11586a508ee2f2c23b83230fc6216c11586a514d616144f382350e661b8460a87c50e51297e44f89b08fc711dc3f1885a944b18a45ec485b84561a9423b802113e62f6a3ffc4d1101d11de2c484768ef301e4228447784561a943bc84768b3b227c4cb447784561a94010911a85570d6c346422b88ee08ac86481a70556167431bc58517f1167611587ff055643240d384770c6e14cc267859d10b6275e2c28b1890b7203c40fc5cb14d5167623b822b2192069c2ce89e688ef08ac86481a705561ffc0108bd717b629f45dd8bc51606172c64d84d30b3a11dc56042ab8b120aaa407c6e514490aae11590c9034e1de415547ff8dfe43541b1868c8ef3160c30f862917921f145e6459d845643240cf81a7061a1e0c67e82271db50aae86480210c3508ae19182ab00421ffc115859d0ef2203c54c8c03164608d42998d94901f326c2e58733046a2a345338533099e2892399cf2f09d613b44eb459d86460aac01087ff0b3a1f640d389e68b3b008419182ab0ffe2b44267822b0a661b8c56f85cb14be2a9475088410e6616743b2422b804230e454e8c0715c608d41158779164d1ffe5ed87e38c52187c5ec87c517a91de637f90d506ce1a3235cc2ff09921ab22cec3051dcd0aae2c483230042167415586b90de21de42c183f118c643f45dc82350dca14e478b47798e7a1bfc3ec8deb0e6a067c2d8c67d0b611bc639e8f8d0d8e3b9a35cc0210646167415586b90c521f3a35cc323034e3b9c369857f08c22b1c7a48d5c85572f0c5438bf11596172c11a861b0fb20aac58682d705ba0c1c37886b117e61eec3da873d103e1d4426684d3179e15fc32984571ce5186e0d3911a85571f6458686b10f760e243d48293055516765a9861f0c522d3c3e28b5086471b6c1918fc70b3a186c35c85850e5318a460c47138a9a14cc4d446b98c363f1c31bc02113e5186e2ce86db0c360c8c5ec461b804216743148bda8b3b1b6c191859c8b431fd441f459d8b123f1c010911b09e318a430d43238e7a3e3218cd049018508ae18385cb099e339a010c3230042007c5e9822b0646008400f8cc68457008400f8323201230ac18c822b163e30a40d390c9087630bc56d86eb0cc20c1c27890370ef2163c4da8729022242aa278c1a70c6d0c66010801f06460c641afcc130b0a2f4a191c35f00420c8c8048c370c3a0ef4618435f80420c8c7dc8319974e0c62053c0a70ffe1672191c3230b42))) (q (q (ReplayFast.packedGroup 6 0x29d454e8543150d2aa605780b10d2926a618b802a904320844c4855316d920862a68545131912de36f84b680ff1b7c03f455199be26a22a5c54b104215445ed4a5f8e0a136c18b86d4949f297c527909a89df16d42d781eb09dd2a0e04f848494f3051c1a64a6b82460cca534c5691fde157a532d0531619298e5318b4516a6150c5ae4a639f4a15242a28b3a94bf2edc5fb8543187d293e2a48545173526a65dd85971789269e4d389b10b2e26a24ebc14f1fd91f0e3e18858934b03e407d86d4933f02c405f8216932f1bd430b496b841234a24b1c5d70c9e2e7204ac0950395248e26f857a91fb1b8460748f795961624571486d8b0a2e3242dc7010c25214e20184528fff3efc3c147338a4e3e5c29047298dbe1b8c60846f18dbe1b9459946bfa04e072231cc61f0c522bba310c1a70afd0a1e11882868c230f0420a45e18b9618ca2cec28f20720a222b6c621189d145e374861088ef165c23b44ed94fe0caa275c393074111de2698eea867b1e7c19e43f1846a1bac72990f3060e1ef42b686be84570e4c4268d2c837744542c28994833b067c1c3403b8cfe1cd2010d0470709007e0ce813d003e00ec48f8923004230b45e98ca30a9a16144da8c13034e135c2bf865f1dcd067609e801f0076247c4918021185a08ac5e98c2f0b0a1b7c60981a7033a1b4c182830d0afe2b6c32f90671369067609e803b003e2f4c2c28ee7182500ee09e801f007604f400f8477033a06ec2a985890da63a0447b88f312c6266a0ddc3f10b12067436381bb08ee04f400f822b1d022f9c81b86df0de2163c3868be3107e3a9c83843f1833a1b4c0dd813d003e167474041bb827a007c0ce885b1d01067609e801f1dce3a020bcc539177904f61f8813d061a05e40108c390d8e007c5eb8f8f14d61bc40ce41798e5211dc11583f1027a0c4c0bc89730dbe23ec0dd8853046a145a0ddc6df0b960dac39988530ada43cc2f08b4a82f31ca40dd847704560fc409e83130da20c1436981a71f9621b42bf858f08ae05e411a87ff160613ac27686388fff172c37287330c3e18b45ee8bd516da42542048b4e82f304f436981a70afe08ac43690510d9a06ec2968fcb1bce11dc1f8865f02f11ca61f8813d061a2b044f383f1027a0c3423b81bb158215344b58313154a1b941158ae50b961b4c0d3819d1f9615fc105858f08ae2a6484a866115c106ee23b83f1027a0c4c39481bb0b961ffc11a8d9511f7275c58147ff94fa299c3ff8a9083771ca423b83f1027a0c4c18686c70da6069c0ce857f08ae23ec11a8d950c5206ea47dca670dca2992394c3f1027a0c3456089e708ee0fc409e830d0d8e067431486f115c10fc61f8813d0da611dc39485530a8a267c47e88fb2002258e0d3865f0afd1ca609e831308ee0fc41158b3114be16245848f19150518e611a8e1520690fc61f8896308ee04f436386390a8a160c31486f1179918e631c83f108ee04f41898e51046a365487e4639932e0fc60d3813d0da615fc22b83f1206e16942c790510d4a258c23b831306361b3452f86390a5a153c2a985451bce197c0a88989134a149c5278f9e8c73069c369857f08ae0c4c1828639041607240838a63192218a43944a63834e1b4c2bf8313046a36542c488b10cbd18e6534858914c6258431c8eae94d308d42c48d95161e1b7c532c6390e19297e09e830d08ee1b1c52f89628c73210440d90650c71297e2c486f10c522b224f9c62d15510fc61f8813d12c61b4c2ce84770b960c4c4f98a790b0629924f9c583158e2ee45f243f1827a1b4c4b1859d07e1258e4b18477027a0c4c1158a5f11de160c4f94a5f92c6265e09e83f1861a0fc24b1c13d10b70c340ce459d834e432443642ab8e021b5410cc5df043104f6155813d0b391786316862917b20f445b641bb8de22c9209ec2ab027a08ac23b8ee712e61b7c0dd858510a506ee155813d08ee00841158ee710b643640dd852d105223b4314861f0c5a2f645ea8b6d0e0210242618dd5074a11341ef90da874b178488c41bb92e616bc29881bb0a6618da0ddc5cb00d20e9418e882914fa2eec5e28ae9046a165c1b386291c4e321c30f8bd917aa194c2788f7109c2014c0dd485b855604f423b822b1dce25cc36f870d10822044429858514fa08d481a862d07aa04f41558ee7045611dc18e83870c522f64887865309863dc408b848090a72f1454887fb846a1cca3f1ce3f005518463fa84d30b2e142409a8356827b0aac09e859d97ae3b9c535413d827a0aac5608ee713cd15ae2c289b082f329f42a68962827b04f423b82ab21b220a40bc832b202a0e9429686db0c3e16742a680090ad626da2cec6db11da2f542b5c7e314fd05e644f847710a60aac09e87fb02f20cc4316861f21b220a42ce83a482f314b409183a506b615ac392861f0c5a16145ea8b6d0e02102421d819f02f2437c2918f4f0c211fee09e847705561fec0ad8387034e297a3fdcee7178a15344d843a58e262eec2a08998827b11dc155813d074a0db41968387037e18a47e987fa874b11dc77382ab06da0cb41c381bf0c523f4c60c413d827a11dc42986df05560e94195832d04620e1c0e186290c5a1c344208811206a0f542c28b6d10b62f621d2c13d08ee214c77382ab074916762c288ed17aa2db43808a7f04ea10242ef8616874b1b7c386884b0fa6) (ReplayFast.packedGroup 6 0x187c311891f191224a2037c0030a5a0df449586e30e1a20fc3fa87bf09fe23b426781b90a12180c2c7892500de22d4094837906e6231c44e8fe5125a1dec37d8929216618a448f412989fe000c296837d12561b8c386883f0fea000447681b90c06249403788b500c6019430a865d099e142424b858f1d4e02ac030805f0022330414781290d961bec4968d2d096e165c46382c512260bbc2148fcb0142031c69d412980c6019430a865d1d4e0df449590b30c2e247c2e386290ea224a419b89390e5624b2037c06500c601841b3850a807313d42b1400781a6035c0b9400386fa24ac03280610006376c27a806880070df449584f500d21d6c0018373113a0d9c45a830706f2231c1be815b09fe24ac371806100be332c78b9057043600cc1c7806e80071d6c00084ff06fa24ac371806100be21d42a08ccb007236b45f980cf00060db41ad8329118e22d46d88ea503de086c019883f00ae3a9c3fa875f11da3cdc3fe84cf0b0a001c2848d2d092e167a001c06100be0df449588750a82332c27f875b007236b40678bf100021b8c430889d00060e047528f1b0ea620fc35e821d00661fd402b85090ace1d7c3b18497125a3cdc0ef8007096d000e1be892b10ea150402f806109fe1d6c01c8bf30022006c09481b3113a332c6d680cf0002218402a839d06c222d43b681d5058a08043c7878b0ec63d34405805707ee000a3b6c30706fa415c495403980c221d405b80ab042e08441ce836d06c20ea46e7889d116a36fc19b82c5007235b408888ec807306cc0f68107038a05bc69f87870072420a3adc37d125613d403080691b9113fe03180611b6613fc1be892b0dc613d41b38373116a227418383430eb6212c034870c89ff0184031837d125613d443a85410ac636e21bec06500c6018400d8011000a163c1be8d9b09fe24143b68db709f236e42ae887511da249c1ba889d025e04446b049278eda018c030837d1b651db66cd87ed116a00142c784ff120a0df403280630a0a13ec09b8e410aba21d21bec37d0fda22d21bec37d000a163c032800111aa13fc482850509f604dc43a837f0aba399227fc5571bbd0df6002858f00ca018427f88750fda42e445a892d0eda366c2ae85ff06fa241446384f90726373a3b6c4ff10ea0dfc03280611b8913fe031805f09fe22741ba828d048a018c02f828f017202ac03280611b8a180c49286f51f1e0ef438a86a1060513fe18e889d02b6006c00888ed025e04440ad80050b1e218405b80ab00ca018c030805f194a359c2168603092e249437a89970c2e3e3c1de891f0b8e177469b865d118e085c1fa8927120a357c1b484ff03ae07dc45a876d1dde0b0c40e90329f4b1cf48504f9f8caa1d1417b86aa9f2f019403180610e0629943688356932f17540328063132d3e3e03280630c293dee3278fc49ee30194030852d21be01a27aec06500c6185449c865d00fe24b27a9c4f500d22404297892a9937192464d403b8e7a00ea7a8c09f1f5528ee328829e908728ec4214f498c9a4242120c659048105d607a81749e5f057c82f40038006097a796c4090ab2114a795c2f3048a0a4217ac2f505ca030a790c04300f53c6637d86890e693bae2f98cb307c105660ac8ecf86220cb2765c6e31fa13ac60748f509d2f196c3914e8d821a3c6a745c67d1f9139f61d98e73859e40f2738c5d520d9395618b83150e0642cc2ea84f107c2432c4d44d0d9a1a2dcc2a78bd69c87362c683815f1b9138fe2c98f089c4f02bc05886909a7b02f405f86908033194400c809f049234f270cc0850116121a70ac7e521c9269e4d388ee9bc7053486f4dd7829a149c25585249afb201c5318a4f21e6176a6aec14d06a5351674a842d1a5d34a61a8827506ad2b1e4d48ac68167021c04580b30f3641e268dc13f06a533f620786791bb12d3e175867b0d590e6e32883eb053d06ee17586750d5900663288cb3003e175c2f983eb07c600640dd8465034e1d9c310839b0d96137c2af8b4e8377007c32885d70be60fac1f18019196606ec1f183eb21b5339e381826d0821071e0e390270321337e1a6827319b317d4669c6d10d920d425f2c5790afe3ebc0f480c294cb1c0c30b40ed80ea03b22edcbe514c909062ed82410be932e60e781cb01ee20da584c051025d23f626c83d290471c1441142b1856223f212ac255161132861859028993f378c66a8e431959326e337864299231c046694c3f987e39c2643caa90d592fde0458bf698c711b44b3c4bf12cd31761cd857d189f12842db4c3f9d161c9c7464c398c2a216c7634923834a248a534ca69211930c616582cf0c85079e0f38152985b0c341964c0383ce03f40a84c01861a2aaa5fbc3c300552fce5f88d7b1972058c6b6413b81de04ea5f8cbf1199605a46d64bf182ba057c6704be599b2153c59847558eaa0c7a5edc123032d2ee66f38dde895712ac2094b9d8dd63f921aac35d06160d525aec46109010d561aa834c96a7388c73e839f1ca92d3e6f3802a96933e7485386ac90771ac441d8fe4966706842bd4b3195e22bcc2a28afc96133ac453a811f06592ba662e8b5293170f0453a49739316435a477c8ef12e52b8e1a98acb82021b52212c4251eb92b1e3828cd2957f17d436885d90bb60cc454ec11f00552a1e538854514dd29d61878311005526a618a89a88a87)) (q (ReplayFast.packedGroup 6 0x1b34292478f8db632823c5c64d19551abe2ee86128ce71abc33986408f0f11ac2bc476389b6149a396c389076e0784758472b8e860eca302c3591e29140e1ac8f9888b30bdc3a283b687f3014c5fb43f58b463eb21ccc6eb10750afe15f845886fb2d6c2c48b4c86cb0e1c363838901121c8c326865b1de909961508297003d088e0f0808701d23d020fcc491077e0fe20edc5d70c8501ae33886aa80b335ac003806b1f6e000400190cd000607e402c81db026e42ea0fece330676396a0fcc5390a7621f20edc00700b20cd4030806b1b920e0439f88eb0e6e019402f806b08a612c402c806103b6000c00d80110b1e04bc3c390bb17e63a940f690c51091076e0358059066a001c475800300c221a429d81371b923edc45483811d4a20fc3fa905d0b1e3bb4267889880d7001c2b1873b11d600142c7873680b3000c05b80ab00d6163c00281db042e158c85d806100be006c008853b00b1076e00190b502730d84856406b800e42f403580071aee158a077c21703f60022035c8eb20ba000c29d80b70156018402f801b0022085c02cc12f17e5002603280611b5a141470d400780060df46b580ef001214b405d80b70b6e000c0ed800700d604e40ad8189031a0d9c2cf8059117d04e6004813901dd01ae2968003017602dc2db806b06c20d9c44881f91f2e25020fcc0010dc60194031805f0b2a01fc32e8f8f1192247c43c406b8b3e22fc45c807f0cba3e3a02cc78f0002018c030805f0b2a01fc0358dbb1c0233d402c8d8480d701940308605113a38746ee8d9900b3033c02c803100d5001e00480ef1ad6076c29680031aae20fc75383070ffa3adc00383791185001e004852d01de000c6b5859500fe197419a8d57107e3a9c0008709017602dc2db806500c2017c1c080071f1e21e4677876310f5001e6ab883f1d4e1cb41cc859500fe212440487590f7e1b8c09b8343199a377430184990852001c0fc85c483b714b40018d57107e3a9c05d80b70b6e07f40ed87fc83fb14b400180bb016e16dc3fe806500c601842ca807f1cce38d432e8603069a185445c41db80c616543c5872c830317747bd41398e12158a077c009000603bc486800502721db400d80110aba04ba09cc0ef121a00140018009030204e4439418181de226c3e180ef121a226c48788eb000606040ed9075000603bc487889b11d624340c0837b03b722cc18388c5124e23020c0c369016e018c00d8d9d07e903be00180ef115222ac2ca800481df000c0c080ef02b61caa0c0c80b000903be077800309fe00240018005027315743b640ef83fa000a004c0bb016e16dc475800300c2017c0c08009032e03bc09c81db03fb21f43bd800483b714ec721413980c2017c0cb890d10e61c5c3a183f481df018402f819701de21cc2a98e4281df018402f81970a72390c3bd8e6c8013060405d80b70b6e000c032806300c21ff400486df03fa3c3c41f8ea71ad616543968e391d2a39246f48ec111da0b14281860301de076c0af8139044609920fec0690013000c3fe81fd001216542978005120100260fe8003121a23a42a3837f001107f63fe818100c2017c465889b121a23a41bf8873022235b45f980b70156018c439821702220d946c781fd1b05232e0018595000a13fa0c0c7fd017602dc2db800300c6018400d8011025e056c6b585951c7200147a98e491bd239b40c08e23019e074c46585950b8613fa3c5c78b1c6924b60b18e2292571b3477349299186000a475c0030b12000c2c586cd1102160c77388ea918716244614927918a0e4c45949259b96371c684491f8b8601fc16481fb1c0238746718d410932180c22c49138e8a401a482c001119d23b603180611c920cec6f448d59e720fea463c589116b162c440489d80ca017c69186051a6521d60898efe90c306c41c3480b8b2a1ff6001858912051f0e08888e88f1f197403f478b80c20cec6e54787921a3d4c48080610036004443e812f0ac604dc0888d6c8e57000c39580bb016e16dc4868f531202006c008887d025e158c0888d9e8edb00043b6477b90fe1654439476d919e1654473476380be0bf4031828b002200747f58f9f0ca2095a3adc06500c601846e98db50c0a37321fbc06300be0fda395c9470b2a24322cfc8b30b2a22fa285c00309ff162448044fd86f206621bec589113104a62c4800386fa24ac001812912490cde37e806500c2135c19b41ef8e0a07ba1fbc2fd051d0cde2d1852a83bf019402f806f8986114a001c003120a1c041be892b00ca01846c490b31a6e437c48f858f0a5a3d7427e400386fa24ac031805f0006077c492806f113a0fdc45a813710ea0dcc146824d123e0cdc27ec62912510cde031805f03be2494037889d00060fdc45a813710ea0dcc147893905fa24b419b8393118d0fde38181ef86b642fa037c1df124a01bc7cb88b480df077c492800309ea02ec05b806500c60c1c30a865d03de24b42db8337067601ba0f7c06303be2494032837d12561bec30b85c71ee207bc407433780c6077c49280650c2a197400184f506fa24ac05d80b7125a16dc25b84fb09fa39da037c003066e01bc4638d2d0f863b8219bc06500c638bc2828e34843b175c325910483df133c47641df86fa04a4495406f80060de41b08875026e22d2001c37d000613d403785628253000446a806500be) (ReplayFast.packedGroup 6 0x4f63db88fb06021c0437d86cd0d96394c09e8ac1101a2eec3668bc5034215040b841a18dba1b34787883f0fea11dc0b8c89f133104f647d87b71ca604f44f382a70d7d04f63f78a9f0b0a0c042998f0f10961f4c41f8ea7054e23ec38087030df61b3436585fd027a18c44068915122205c488f8d2d0f1a0e842cc859b05ba0b6416d877482e3133c29988fb060206cc36e86cd0bfa068427983d907ae05c45ab8aab136105c62998f0f10921d6441f87f5099e04dc0b8816f0372142406784970b36235410041a18d9a041c19682a7027a3b7c0d0836d16ad2a7e15387010b0a1afc5fc4a0b9e1e0e4c42584b70fa6197472f83a08d7f1afc00f48fb8e061c045898301160614cc5058b1f0c5218b45928653153e068447d4a9f95e6130c3298f0f10822044591801f013e392c17982bd07aa08c481a4a0b8e061bec37a87ab15e600643178b248d7f19340d0c7010df61b2c7ef8fd90342282a18fc6bf03210c0637d831f15ca0c043808c091e421c0c59486dd0d9a1c34420883f10921fbc3fa875915b2041c09189bd17ba04dc26781b902e213cc21087ab17350c7e18086570df61c043818b29060e1b746048f2106021c3442087b71c520c7a406cfcb101a1882180c6fb0e0230247908ecb0df61c0c5948701181230bc1808ae51e723c8479a8a9f18763d026b5c5cb101d282e50585b698772f746178f3b0caa35ac61d4891860e22444208ea486031bec3808c091e421c0c5948ea10df630bc79c870118123c8442083011e8318a461e43018fde1c0437d8c0917ba133c61786cd1e7613cc1808c3a9e7730bc1ea83d91736130c7728e4b003d30ee40890351876194c23288ec901b280c4064f398df623ba790c53317b93c5e327829d0c8d3bbe2328f949ddb028405780e11dca0a92519ca330b1a3f5a76fc64d0cb6007a76cc71f0902121c760c0e101413a3e0f08c2d01ee3d6273ec6470716115c76c4bb98cb62a0a5d9c6d10d920d3a3eec6590492437212ec8eb1771096e12d87dd04ba2eca06dc0db0d2612a43234e77861a0cc266ed0df1b11109e2138cdc885310b42144e738bae17e2307c6090c1e1b52738c64d1f61399e18b80fd070d396e35184ca906b0cec301842d0a0a20d40068f7e882f183425684169cb3039c7b64acb8e1215a207fc0ff159512ce0b284b29b0b21148154d6580663376069805681030204876441b883634642138e888837106c2108d2a8a97152c410c821222615546b2494d929a254c2a2895a99ab02842444a5d8a9a154c5e945158caa0bcc6c2450d8a2a143436a40f181e20a42525ce0b19aa059c6d349c989ae3f624b0c14f12bf1c1429249499292257c4e781111391257e086810f14b925264b089490226257a0f5c73d149507a60f581e902092a960d6843a8d5f19bc35749eb92ae28b408889e48f4b33743d289ea94cf2a945338235163d39062c48c2e9b1b17746c64e398b6a02cc0614e3583ca085a715c0e51e413876537858d139938665b8858517150dae372836a9c2709b41474e0582464182700c6571ce1230e042808920b1032e06588c29bbb09348814895912a1e326ecc73d0ca63a3a6e0ce0502c63702054c65701520f9470c45f78da217da6e9c6570be912d632b90dc816b1b3425a40b3816a02ca6e5c745209d1c460458089010e1c442bf4dc784da185c368834e9b7f02240438ff69b77195c7bb4db7a00a3e742424a6b848a29aa6dacb4b0b162802519cf3b1465367e2c5858914552816502858b0b0e2d5a6cecd9b05363e8a6cdc02b035e438a6ccc08901163e026c2c245056d2b9e2ac8fe681c7038c81c46c38d861b042048e128c7318e4573862315d5224e36d88b110d6044444942218436088418f4a27944e007a18cc2f5063135b617987b29ad70bcc11890029acf0ba41d94d658a9e26626b0c1b50af134fe2d58f9a9a6715246994d3b97222e845b74d398a9218b4699c54f17a5348e2c68a1a9a132dbc3148b7499eb2f542a9899c99df15142a689b699c715142a689b8999b082c76f46ab8cfe1aaa652cbe30c3e2faa650c6c10d8a0184032852699370bac134828e974f1c0c1ab476f8c9e1774321453586da2e9a064c5351aee1dbc39f8e7d0191310e34085dd0df6184a5f8c4090d0237625afc2490cb217d2563cac700552a662578e728ecf11943b34a4b8dfa16b439b4a0f85120a2c03c8380941712bc2538fb0940707a41c349878c5229324bfc705028e149a4aec5931c11253e2ee8c9a923f195c2fd48ed8cde3ec2465ce590c0638aa464c46107a520d630182c510691da638083a5078e00aa24cc4990ed1231606380568d1f036c34784af0e6d225644a9086918734e46b881b71af5200e401816d02c637221dfc3bf09220fea460ca4312ae07ec50541e39446285c2c98a1481bb03740f181c883cf03f40f348bf984e2f7c2a28c42879312941e4841683e716540f981fb03ea253a0f9c97f03e6280a455c8ab16be261c0f98a0e915722ac52581f1137922ae0fd81f512b922a63288fea83b7192c0ed489d86f22e9a44dc0f502a922460888d6485bf1e0c7ad83b281a3034416f805690bf082c54c483b8dee217a197c373065d1f7e29c87de901729d4015811d0659103603c8f2c878f177c2068616865f19441268cb30b6617d419783c700a2047401547c38da6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16145ba4ac78e0a149c86f86d302cd208e3718b1682cf208c56340918122059a68ac6d509bf137c69f456d8ada136468a4d3f89ba00aa690c36f07610fce07d83f29a3f16345fa4d178566283a428c29d10a1344e0d78cfb89be041267acec310b51bb604486ec99df031c24c4ae5815a02fc2654ad195ca165c5684cad8b2616445c24c979d423aa469644ab89563b0a641c5490a8a29c2631c4d70a492d761ef8b5c909b03ac265406b8e7a01aa27dc84d190513e627c84fb1b99312e36686d10c250136242804d09010c06124830095af11947384a9995320e8a2d5c58715ad104e37e83c10b56104a60eca430b0e30525e8c6811f6125462c1895096b325144a386291275288e2c68a22947f2d6460e8a3e96b316345e84b39967218b45ac44ab8956437a620c23b048e00aa61dca230c5a294a60ec58514692f462c38bd0982f163477849dd9dee2772524ca491fc628d2524c58d149130462c6899c8fc336d42c687e09813162461e482b8da20c5c4154c0780023ffa5fccbe70b1a294a35bc8eb1bcd16ae2d586b6962f1b9436f8b169787438477a4b8f9d7a2fe22b6c7010ad916b612685ac8ce719243394b7b887e3592599c0eb166529ae32d8bc28e271cf438948c586e629aa017c02f11890f1e38083c685631c241584825837e2092571c64b1f2523b637e8d3e910b1924476465f862e2b8a277c4af09dd16a6045865e80cf019c79743db80260f6a158c6df0561110639e911c887b16a444244378cb236ba049c093192d10be5bd8b8f0b2a2e1a078c0f1051d10ae0278f0a88470b3481e441d840e0ec20c2c1851c550b4e169863d1f7d106e365844085870b0c20d842b0846107468b42c3858610f421b842f1a3d10f6741843d1a250b0e1618e8497f73e9c0ab4bf99d2e007a1c1c36113310ae632d8383057240b25f2c6d920e52b7e22a8f6f08a508b61168ade97971bfc3ec831319f52f16257869097870f945d4485d85ae35023fbc2d5051d141e37484cf0a0e1fdc42e42c385863a425abce9d07092d2e6e08cfe9667128c72d446997ca11a40618b298b4a2cca591c5d700322c661f290d08c8f191c32082d30d252c4e02883ec95b30d9c1ad812c8e67149c07a8732958309647704aab826e373a54fcdf71b66058c6754a999e060cfa548c58b139d26664cc905c9507192c73947718b461dc24e4c5a313911ad62e386b520de190a53cc5531e1d292e29c8d56944b144c0f349eb8c5618a45db49e785f60ee201fc163007d0c563688317062a0f8486849b18bae3bbc32b8e731e92089c02582b31dd926be0f58e8a93470f9448f49998e7e0ed41d98a990e69262e032898a922b01446a783ec802b0054012812a9223049c08f821891f701447c147db93d61f6c087811312dd1f6e4ce810d15891236330903283f310840fc4427884e12343ed41cb839601240e448d5809e012c0e641f99ec607e2433c0fb1a95200e1b3880290c71dcc1c247e386ea404a3c7c30b0f1e1f8a42cc0f70361209607b81e10361207e45582131c15200e1368a788adb15647b542958dfa1cf439a425b84b60a542b6862d0c4e31022b6c2950ada312a3fcc64d10c515b62f482950ad91a2e3a0868a8ef3193c14e82ba8eeb15643bc4251824e0942389c6710e691aae39e82eb0d550a7e7758cb31e7e0f8414f46dd8d623c0469646bf8cde060231bc7450caa38f22fcc6751f0d17de53a83308b5b17dc79145038a06013c302452f8b5a1b9458c86e1182a14bc3e28c19203e18a460945ad8dbe30722d0c4090b3309b430a452f8dbe14bc60e456b848a186a2a8c65b057909461288e768a5f1b842978c190cee3052297c6e30dc21b9436e86290c5e30545c38bf91632304c204826d2161134e2c68a1487b316b44eb409181220f642a685531775129e6778cf488ef022c253903a88671c7c1d943d98122301c048854717850f5e2c88c1086bf2fec2ca8c1482d730648848c2482cf0d7c4dd89a30a5e26ba0b0ce4302c2358c0b58cc082c3059c0b08cac86bf0d7c389899886bf151443342c3883610cc6904081858602021a0c80314950ce61838e8c860319642fc41a186e63caa09ec7010df61b34365880d027a0d7c38086f503421eac29841a186023c3c41f87f51d4e068447d80030dba1f7419c84d30b2e3824283865d07de185413386c90d9a007c1c384950c9619040d1824f17ee17ca19cc8410f6e007c24a8231049a1ac456a41a18e022eec37d86cd0d960ce209ec8fb06021c0437d86dd0d9a1b2c09e87c11082215c38686291d4606845dd8339901a18da0dcc0d51e4d068636e870d0d9a14cc7528999113e2b0418381710726217c5a54171868213ec784413d8df61c0418088fb027a06840dc81710c6e05c45e584cf0a6623ec18086cd1f820ce42cb8c170b96203c44f8ad4867314cc787883f0fea133c36e85c30a120ce440f876483731bec380830111f604f40d081b902e31bec380817083731c0431b83010e021c4c78788fb0d9a06e42cb8a910cb63f043168b870c5230642618e4b15060bcc1ef8c628373133c41f87f50dba142409b856a83431fe436e8bbb14fa05c45e28551034226642a08ea50b4211da0d0c1a107262d2c10584591449068626986c90d9a3c2442c862917b2227c32a8ac1104a172c5eb829d1cf905c636686cb1019) (ReplayFast.packedGroup 6 0x2ac0778002838b14ec001416d80c6019430a800f125202ec05c80ab00c2017c7948daf0e061c040e2887d128e22f44868393026e373c66184f902da374471a8da8838b003c0348daf01720194031861501763ca438183810e021a440ff894510f6242c2a081c483ff1c0400781ff064a34d44394325801e1504299887083ff1c0438181c50c5224ec0efc24d0929071603180650c2a1974494807f192e167c001406780de01ac0ef806b00de24f4032805f00d200040ff8325128202e405d8693001e21e4494806300c20dd43f688a5117233c41c9888b1cfe38dc6e78e751a1e19940b1806719de38440e28d50864b003c43c88f90a8e000a0ffcfb703bf017c032800111be114449e83e501a624ba037c06b0002019402f81df127201bc46f41df80d6003c000806500be173c0ef88e7128221fc22884531f1e1a8c23781fe83bf01ac0078001016e02ac032806300c2017c001821703be35bc01b8c0711be154c30a8e471b5a338470d865d00fe12dc24b883483ff02dc00780ab042e000c0358001125207ec0ff85530a8e24020ffc06500be391c6708e1b1c3e380c0b2c491057d01ae19285cf064a3edc0ff85fd001e24a405d80b90d26059443b893b126a1fb445b839309f601ac3ad4165864a05941b4806882cb05941928fb700d20dd405c85fd01761a4c49480650c3a251445388bb0dce0c1c1c98a990c02104a0b2c3251f6e02e42fe80bb0d260194031806100be059403586b707fa05b43018cbe82cb003c30e887a80d705940b1806a864b0c941bf453d83f6000a0ffc06500be07fc29e46b780ca018c0308db90c06376a1bfc0b7001e02ac10b800312520194031887d120207ec2a3837e8b9f23ac788453d864a003c0348001125235bc01b8fb706ea1fb44738c53115e0e4c29e88e30e823ed43288ffb119e08c44d7453d91ce17f405d80b900ca018c34b877b0d2638ec209c6031cf104a609488f2864b003c85e800f125202dc05580650006085c2a981fb064a391a1bfcdff064b180c70d41ff87ca11420c8c06500be1142035c06300be3444679400f80d20d9c0348001001e01ac1bf88e480d701a4007819103fe003c00088af0d6e194418389290dca018c02f8715051608c43588d950f6a14b475387bf064a238403588e707261e340b8858f1bbe233a192c9290d6e017c031828b04621ac43da8d950a5a000403280610a7a377c86f8e5d0b1e434446f90f30b9e0c9447384cd0e7a104a38ac069001e000445781ff0d6e0194030827f0c321c544208ea10a5a437c4664715801e000445781ff0d6e18642e383070dca1edc3b28eff09d2265235bc00111b624a4032806300c2187c46f89390c2a239c32e8c970a5a337429e45c585e614120ffc001001e238c0ff85678c52236a0ffc00f0002238c457892900ca018c31188df0baa42c46c486150df614f432e8c9711cd06461b98c52801f003c09490b700d20dfc0c881ff11e6240431488fe83ff01a41b9800f216e04a40c8837f050e24e447989010c3e23e20c8c06906e60dfc118806500be0924644892900ca018c47f89011132159c22d8623120623e437d90b08263188c49740d38c52187449f400f83fe04a485b80d3120224a444086e5000607d44948069003600441b9800f02620b5c0c8852d1a8107fe0ff85c505e6003a2e2c1ff01a604a4480806906e60a1c49c88f9003e125430f88f283ff01a41bf8129120204a40ff88ff0c52188c47987dd11f107fe03481ff001d159e874888e8aa30b5c282c09f0aa10a1e475806500c2001c2ac8de70bfd087e31490b3120d064e03180611bfe0cec6d64191816e02ac030805f042a064a069c37f00d31c540948871025224a46b280030d6e034c45a800311d2292c42087b700c2017c0348191020e048c44c80071dfe159c458406983da060c0348c2d113101a600188e91496212c3e9806900c6017c1d382d7215a22c41438d9481a7359400181290d6e23a4525884b0fa62124404806912521c54032806300c2017c0cc8e651b92341c71981ed0a0a1714069821f07451ade001812921f2019403085590bfe1adc19b910697b7048c0c8499780c6018419d834d10d507f60fe8dc88e2b1c54494806100be2f6c0948d8d120642b44cb88b09b1b018402f834102b6158c19b91070005359638a850a97b7056c5ed4d358a9a15044744bdb816e02ac10b499787262d2a29ec8cd0a9214f447448cd919e14cc46648cb8aba155c02c47159a6a1c523bdc06500c61974331866111be36344704715925202dc055806300c2017c85787151076000c002859f11961dec10b81fb153e2d2c19d8da6919720ec6b280b70156018402f855d17b62fea38ac92900021c54857806500c622bc47388db0726265c4654715a15e01940318db5000222bc47388e307261d0438a86f51197232c46f4db5a15e1a5c6d780010c3a237a6d7c0bb0172019403186f51f51245e48b80049acb20ec85780069ac7018c02f828c9a9f19548274d1d80ca018c2ee86811a39352e2a08f0e812b083404a4c7f8da6137c151838a933343844cc4c558dc61b944594c49897e131c71c4c479d8e1df25d7c231134526be09b83988a4f1b648358cd688271bf42098526852b26bc14a4ad5988e31245d78c5495a3021c63f4acf959e2b4456a4d3f982a16145ea4b17971a)) (q (ReplayFast.packedGroup 6 0x31e7c7806500c6001c00482fd007202ec05c80ab9e521c042b14059800e016449f400b819a00242d680ab018e002c08c40c780be018c675833b19fd02ae032802f00be001c06680ef089e00242d686db0072018c030815f0156046409b8139153e38bc7168d7f075e0ad401a87231a9211c406381f91c6104e60778009019a16b402f80070156046436d812900c20cec5a58131875e2e3a08cc00700120bf445e88b70c5222ea077c0a5019b03bc29680110072006c097802f000e0024177806300be0074146823104ae033470683af10a9033601c887d10d2365406640ef832200ba069c059000d029601c80a510f900be6b7800700120bf401c80bb00ca018402f802f000621342b480d3068205841d790c30e4612e416190cc81a700e42b48d6f1042001c05d800905fa2134017806300c221bc8528e451bca265c73d40cd90d602ae09c8008814b00e4003800905fa21ec1b6806300be18a4146824d10ed01be12b828c80b3093400482fd00de0164098806f8c3e18a449e4039801200e41b7800c80b3002417e824d126900e687c8009050e0de400480cd0251001e003800900c6017c1bc828e800f018c02f828f0a16017c031828b0072001c296823100120d84001858911323654458400780be018c145805919422014003400d801a04a2035c7451ff901a66c883b8800f002476a825d000d019e118850480730024031805f06da0a3a01bc64d209d00be0048001132a0de41b0836d006e22bc44b88910b0a233c46883370ad20972007c16302ba315a006c00900c2017c1058bda801700241ac90ac8013003c85e800d001624a4033800f00d202dc055801b0006085c0fd802f107201bc03380090a5a24a4031805f0b1223e4370806a805f00bc2c4860311f100be032805f1d26336a006c00b00de1c24004800f000224a405b80ab00ca018c02f8003042e07ec6fd8cd102be35cc0178dfd001a37e401a83bb0072109a006c0b7001e02ac10b806300be33440328dfb00de1c2400480690002006c584856310720c7427a8def00662dec1a284270ec2187c0068795047100be05b800f0156085c031805f19a201946fd806f01de019c0048001088e37e401a83bb005e1d843eb84c30e120f7430f80d3127900be05b800f0156085c03180ef0012111c6fc805f19a231e40948001017200bc7d98d431bea3e442398f510605002e03180610016003c05b80ab0326085c6d1400b925214f40e280a3014a05b4033816500de1c2409481b3001214b40078069000207bc42088490f6e1d640b7803100ae1d7c3b08f370eee098c12f83350016086c1c086b1061a04647738585123107be033806f001214b400780b70156018400d80111aae3a8448488b903de23e410b812f114a04446af41c582da059403780090a5a003c0348001016e02ac03280610326000c10b8dab057e369413f8da1043607146ab8eaf1efd07167ab8928832714f4494416d925214f400780b70156018402f821719790596494853d001e02dc055806500c2180c10b8daa80df000c077800900de155c27f4129918e000a077c00900d203bc1ba812881df019c00088df001203bc094c00f0ad103be0348c53001e00dc000806500c2006c008870f0fda22bc4ca812f060e3c3408887b50f7e161446880ef026e233c26b891681df1bbc0328061204a0d0a033d0f900ce01be004800f00d201641ba856280cf019c00485570a15019e03380090a5a019403186150cba01bc49c80ef1b1234dc2c7807f0ff903be03180650c2a197448784b71f2e249a037c52d125203bc37d90b300de04a2077c06300ca185432e80bb01723ca438187011166325c487406f8c52433a035c85d0515019e0048709001e00e2004c06f0002019402f806702da1bec85980ef0012114c2b388e2801303bc032806100c6019c037816d0df6185c86f90b300d6002431481288013003c05b80ab10f6242c0e28541042e0022035c19301de0194030806300ce01ac037816d0df6185c86f85c71a3a42cc30a865d001e000402f832502ca238c485894308a23a942a0846f108237a47248e951d32206c09b83bf0c6a3d1c7af416580de019c0b686fb00ca0184031861721be03bc10f800f00de019c035816d0df642cc03280630c2e03bc0c983250962171c68e86150cba000402f8ea50a8218a442088471a5e392474a893110361d5c31981650d390c9643d81ff8c5221da0e2c00f125214f443d4193896203bc032806700de05b437d800f000202ac02f8e3503260714471845108de07fa0c9c06300c2019405a8ba70c2e437c859800f06fe064c192821e832738443148193116d0dfe030887b1176242c2a081371b5907fe032806100c6019c035806f02da1bec30b90df01de02d45d3800f1252017c0e2887b1176242c0fb8541026e391c6e78de11996376c1c7849108510716032806100c6185c86f80b5174e315485986150cba087c494800f00c20c9438688470eae1a74314839f10ee2aac45b40ef80ca0184031806700d601bc0b686fb0c2e437c7db80b5001e01a400089290156017c472887d10ca2434228845308de071407781ff1c6a2fcc7238ba7070222f419481371b62373c6f08ddb1b5a086c1c8838f092207dc3cf41ff9f6e003c43e80b70156018402f8de91a5e085c49640ef9f6e003c43e8929016e) (ReplayFast.packedGroup 6 0x43e0878f78819f054c01d816916da32c4067416982a600ec5b68169019d0706050848282a700ec0a981910261064e00a833083230bf4870873f20920a54870873f076e41240c8820512560d1439a4191a1c21cfc1db9049040a0d140c8849d0e721b242508673144d064639f905d0b7a1cd20b4c73f171e3b7c36d86c70d820e140ce905d0e6a125c106904901d6025c78f8915039d03b65108533142500ee0c8852d1f6e0644076816916da14c401d80ce832303b40b4873d03221b5c5b68b8f019d06460768b6d019e03b45b78b7702d2064c558873d171e00ec363819d03222bc479a8d9514de08c42e240ed81da05a436b81c089731cf48034001800231fa24bc0010dd912460008ad088ff0004563447d8002345223bc00109bd11d6000899882cf00040b34471800215b2234c0010a4d10ae000842a88470004211444780023102214c0011055032600080c8884f000423442b980020ae220cc0011d890c560008314882700042fb43fd800211da1fdc00110cd086600082188557000415543f9800224421fbc0010f1d0f8600085f8852b000414a43dd80023d0a1dfc0011b090eee00083f88633000418c43af800236721d5c0011b350ea60008f3e873b000471c43918002335a1c7c0010ed10e0e0008fa285eb000417a437f80023ac2111c00104450cbe000832e85bf000416f43598002202a1a2c0011d150a7e000829e867700043964337800225aa192c001157d0be60008bf684ab000412a42ed800229d215fc00113510ad600085a8850f00046934263800229fa12ec0012059094600090e2847300046dd421f80020f820ffc0011eb507e60008f6683df00043f341d580023da20e2c00105d9030e00080c28057000401540ed82d203b4098803b8002194c37e803b11da1cf45c786a50d8e20a40ce80c3098e025c78f848507861c4c23641c18e7a2e3c09840ed800205a439e85310abe194c0c985850b1204c45c388d7171e24ac0d388270b4e10f4362803b0fb23f7c06181c1003e0824263809705f203b20e0c3811909064e0b486530e7a413a0c8c73d0dfe37ac84985b10e6906060da848482d305a45b680cf02ca2dd45b7862916ed05b618686f3201905a60b48130821f044c087896882d3054c0b2c73b0dae2e3a0b1c5e30381057e18683732025054e0668589173218a45cb4139819e2db2098c58d0b12285a094c589167504662c68a1281ff16344ff40ef8cb63b5206fc001013e406c7258f5104460732069c589172d01be37f806e819f162c50840cd8b122e42063ca110b0e2daa05dcba1172102e639e8d4e816f163450f40ab8cb632aa052c58509a5028e314886c80df00041c1406186da0bbc122806080db196c04f82ba80cb2bec3148afc80c72d0c3148b4480c341fc1488ed10771017e00085d708ca3e54151805f09be0fac571405f800211942eb8f950546017c1f583e31b35017e0008fdf035a3f6423286491dca131c62485f90542191202cc29d196a3c5a02bcaff1e6a29da02acfc30c4100fe61880df060500e6257879a806b000426f8787005500ce0fa898c806300042f2402f823a006a00ec6810301002e128800a803700042764011800208f453f85e31a29003e3268484801b000486d400b80021d747e5829b09bd00264c68b9314522bca003c98916e228a457840058002049c54e400381fe054a000c009000e0dec006800b000e019403089050dee000c002858f0a56135c0008ec8801b002c003800d11960024003874320f6421448483f71e96242c30e89068017001c004800b001e232c80b400f800e000c002859509ea3a6c0038005001242144a083f71e96355430e893a801b001c80b80088017003427a80070ac220f4005400d8012001c3a18003001a23ac38b88cb21ed002e00380050eda000a003c0110072006c005812f02523f1c00480110072006c005812f06da001c0078061014a007402f800321d61cfc0188f8f005e0bf405d80b70b6a24945ac859301a6246a018c01d000e003c00480110072006c005812f06da0bf405d80b900ca018c030805f21d6029439f8341015614a200ec0070072002c8618009026204a2007c011001200e400d800b025e0db46b1400b80620074007800b001204a400381cf08fe0eaa018c01d0012001c17e80391c1a21f443d81ff005f002c1f2802e803b002400383a9185a002c01783e50012001c1d482ef00c6017c008801d00dd003e003800905de018c02f8011003a1b6c36c8257001e0ea4146400f800e00240058129039e11d436c82fd0072018c030805f1af200c40198035001e0c9443e403598d631ec19d88928067004436d800700120bbc00e86d904ae04a40d9839d00c6017c019400b805e002409481b3000e00e41ce806500c6017c00d801100160db41d4836104fe04bc227891f039e046423e8473075600c401a833b006731e462d8c7d006600fa01ac009000e002c1d480110072006c1b6812f005e017c032844f0252073c239847d075600c40d9839d18f631b40368c5e80630194031806100be015463b8c6f18d231d462c8c7301061244067803102d2075479282c518e1002e0178419000e002417780b900ca018c030805f003a03347668451001637146d98cc11b860eec301803500b2031c68e82a51b7a1e5c3d08f370f921d7c1fd80a300ad))) (q (q (ReplayFast.packedGroup 6 0x1e00386a3000e1802081c9b50a8a266a003c61f000e040c5ea861f000e161460a858d2126290a0b7c4770b01040e0b780070c3e1624849810282f32b742c48ac482e7290c2c68bd482df187c003858b0b1228b20a1c3671fb904362c48b7081470bf41b180a281d7199461340d1974a03163138c44816b135c59440a38e8a0eca040c7450cf219ec0e29049018501f684b8235129101c60568eaa801305e45e9400781d62f3c05a8353000e1af42c486b6800f001c05a814310062082003c0eb0f8a0c740038008805b2cd43168b4c801302d4297870304da050c07580b5005a312c30a800910b618cc357858316721b3c6b0405b930618b44be402d816a18cc075814310063c3c41f8ea70e12197403f895d0b1e2ce42b484d70cf209b41e3867b0e06438429289610832030c27782bf068e01c2003c143016a1c0c13680c5189618541c78007001314741ab400781d643840a1826d0c2a103c42d86cf10061c242b4896108321c0c292814d0432011c01681351e1e212c3e988490eb221043db87a70dbe1abc2fe8697066a30fc003810d001238dc72785c3096e3c141d1805b058e088413080d50936075c34c8f4d010220c403e82ad1241002678788490eb21b7c1ca83971a8205bc0b98111087203440518a10800f00242c4899b0c5a001a004c0090c5a26d21cbc1ed073e2d4c3938e56829f1ab4224828a818b03ac0a18803016a09b438490e10cba19e433d838f096e01fc7878397072a21043db8407174e053c06184190a3203142c78679078e1c0c35785fd0ad2144c277846d09251466367851914c9144e3038a688927320464682210106124a277c4d71f0a181c390871d08a7131c359440781d6050c40180b50cba01fc2c7826d078e1c2487086d3057e01c41a3856912bd0e3e05a85b50b121662023c053008d01c633d867904da43841a6814f018610640388e12816b03ac0a1870304da10242d08407016a19dc33d838f08a61694277445381d6438406180770992114c2898356871f168433d85f90d9e09b4203840921c233244eb838f0186106403984c90516014c22746c393e62ab2203c679080e185235ecab30c5a2b6a35bcab10c5a2b0a344cabd0c5a2bb2343cb550c5a2cda319cb5b0c5a2cea2dacc2f0c5a2e6a2cccb790c5a2f9a182c9c30c5a264a086c10d1d1a07c40b783050c6514be5a3862d16c9050e0a186b689e3130c356414381d60d9c136870321c23d846e3834d189612b40a1867b0186106403a8e1281d71b84075861f0c521d7a1ecc589186503ae07586e10c520f641ffcbd90b1628c21fac58d13d10f6631482ab8b12163452340eb8dc218a431680eb172e16d437040eb8e721a1c370862901d614b41fa874081d717e4367826d081202d42d086c321c213c46f185990d120f6415580c300e6375422880eb0e2d0fd6370862904da1ce420480b5151a16842fc85dd0d9e1b0c870852f13422f645f787cf213a0fd453c8bf50d120f641ff80c3050e069403b844f07ce0aaa1fac5a10cba09b420480b51082206c2f0845707ea3eb45d3851309e114be37086290e721af436f8c090b121614352852e8d7b18a435e876d8b1226e23b4c58d17d51d862c38c208d7b04442b8c70d0ea63c6c42085ed0d7a15c23aec75d18651ce6370861f0c521ce43afcc330c52187c3aec58917d516d6314862d0b691d6e2c68ac88e831cb4564473994521ade13687030d6d1cb62c48ae089e3102438290e104da13c42fc85a1074a17746f18d0300562f1403982cf08a21c5e029828a8e2b01e41b390e10dda0a341df802b1e621142389c3df09011c3e2c689e28ddb0c5c68d46e78e8e2e3a370c6010d471a8c5e946b786261f640f383568d4718042fb85852126304a347d09f07e91a360d28cfa8d0f1c0c185868586b609b41a74319895e0c62339c58917c50d4e1ad83528ccb16245ef4635850e113a319c135174d18062fb90931d01004637f801117950d4e766824b0ad61b6c18990e10e0609b41a983db003608647988a648b33101c34385988bf309b47dd4595972218bc61545398b2a14e403f45cf8b9e2f7a2fbcd9f148216345e945e58b1a29022e7c58d1499170601d8ba507263adc71f81f516fe2e2481b8a18819b033431485568b7b0db4616830d1db608f412586db07f616c415583f9023a167a2dac58916e916c61fd8a8e8b53136415545a788ca01522cfc30d1db60db42b6c24b070e30b42b3c0f70255155e0698b74827304c409c44df861a0db48094331853a1e0a051c2a7003d018e0318331174616346844063819a137c03280a31a1218a403185511a163c3a2a8c83f1d4e1e342c78ca68147028c6844547848a1412066c0cd16dd01960328af48a7b2e642c48b7689a7134c510453b8ca63faa294c66f1fd5149e7f48a108a1727b42c68af089ff2bc42c48af289f711ac32044f9885e164c2cb8b7c89db170444a40c783ae126c33581f70b0a029a052c0a5018d137e01d8ba513d62ed2269c58d16ed03b60768a10894b1a0c34280c2893b1a0c85184a51f6105b66f5902302da289421d44978b06285a23ac6710d510dee1bd8474868b1a3c39a401180221a32198ca190b162e4214ac0af05aa01ec1454169815e3aca0a9cd950dca08c42a88d40819f406c74f850481930b3c3fb403b80764384067837b0191) (ReplayFast.packedGroup 6 0xd9c18a438f88862ae218ac24d1f310ac60238007062a188c317841b071e12545718231088a0ac422984b6888b001c22a838f8836056c18a862f0c46011c00390e1059e0ac41c7870d107e3a9c2228be917da2efc5b8866120e215cc2c78bc91c1e195c14f444582b60e3c15881110b0a1d4c11889a3171616348498a1a8837106c18a862f0c46011c00384a915c6111425bc3e516e111162eb844515c512a620d83150c460b3c5f68be90cc2011c3118bbf0a722f5220dc3150836124c0038ae3092a093c3258cb307ca18bc31190e10b0a16345c58a1b08ca11dc3104493800e11562eb8ae3008e1116381826d21620f043d58ce688370c541678445000e106c1f284548837188c20d4455862a0b3c222800706ce438432b9031053e04fe09f8cd2888b188c317800721c2263c2c2858d1716286c32b845519660fac1f182bf088a00aa22ac00721c2247c818824f0da216142c683a91716286c222c13f081f046c346438d8e0609b48708e551ec20e3218ac0470146001c36c90e10e520c542eb864b092a2b8c6598231049e103c2298bf5178215046a5883f06261114381826d08fa145c5e64453822215343a9440f800e0c5457180a307de103c222cbeb0c4e0f945ba440f800e0c5457183ef08aa189c05183e501a50fbe0038ae3092a093c3258cb30bae011c05186d921c21c0c136901f093a42c432e83ef088a0f0415f8ce708fa1c544d989ad134227142cb85330a0d0c5620780a3062a011c229440f862a124c02380a30e52001c088854d081e12a45d78752881f1534088872918a230346a584cf0ea6103c42043158926056c02380a3000e1b642ea826d062a407a254c627014616142c68b8d2126287a249c2cf0146011c23f845397b22fd45f78ce508a511fe0518c090eda011c167845508fe001c870865713460f946598429053e40c409f86c91a510f2622783c9090111fe31380a3172e2e045d686670a711156051875c859f011c05180070db2438438185d504da407c8588e271a7a12b406182cf08aa0c56189831488ab1c0c13690b10baa43841b386ed05120a541e0903088a714e45e0444d8c5e188c0038ab708870d6c1268ecc881f08c43f784f307aa247a023c007081e08fc023870521c2195c214829f029b0534694441b933a16244db4417937216244d0440f808e268c00343f399c62f642a989a087670c4c1df410d8766188c3178e18808f028c003804707e6188c317810d17250fce3ae86270aad0ece58b86270eb9011e38286d921c21754136901f0bf242c41e3840f14be200c1cb82950c96011c3484295849e08fc0154047859e445c0238294872f438486e8cb3049e00aa1c6c5d50e061b6418a861286c71b44364836307510d2e1a5814900050d8e07a8356862b1c0c69e8003174d078e07b83868147028c003870903c506de6ad8ded036e388a175c2a505962e0a0f1d0e1062a19441f287ab1632268c26186c9053e12040f18455089a0a0c13b8d5d0791078e1f2865109861eac4d18ae307362ea40f8814f0902438414f81e3062a158c1758cc9022f045c1c342eb9dba143c49141f18ca212220f1cb190bb21b2426189a307ca01e41b38fd519121bb42ac8273082e1ab20a7c0a11e8a321a0a3c42d19c1050e3828dd6820b23040f881f5136d032e1b18bec81470e5c38480070032194436c80a30286051c4b98cb307360ecc10981c5004e0c5c20a810506b62b64203814f17e6079c0a4810106920d2c36a85d705d60a2c12485f11c2a032c3568aa919a9032e26384bf014216dc0658d6113fe078c5a942eb85d60bcc152838c829f1944141807b04fa0a142fd84951552053a082c105000e1944659839b1cce0712082c0070e12006405183970766084c082824d025a101c1f98c9e880f101c3138c1112ad101e4a5858d1311071687081c4820b3b3400386510bea028c36886cf032a1c2400c812d020a06bc42143b387360d8417e88a900d6128c263807b19360ec424887d8828f050c1cb8709000e006432890e119660e6c0a3814d038b00ac1d483e321a1051e1cd865119661b64870814708fe43441e0804c832b43842fd83e30471050e56580a38e12001c00c865121c2050c2af83b307c60fac15f8cb306ce00ac09f8443014607140cb819500ea09dc427841b02090716003865108860ecc1f583e321c232cc015813f06ce07141f9c27706990716384800700320ecc1f5865121c20f8c0a1855f08860924659802b027e0d9c1cb8c9b033220bc1f984070d5a12142548695038a210a203c65119bd0fce00384430e120ecc1f583e321c2006415f832f110e0fcc2034443800e0ecc1f583e321c21944659802b027e0d9c66c440788de15fc42143b3800e194487085f30da21b2451d836707520e8e09f8350828f17642554143800e43840a383e307d60afc0a1404da00a110c5a482ff05e601320a3c1470e0a001c328891f0be61b44694439f898e12fc0614397873e0e5c0034215816202fc10a439f800e1ebc881805321c20f8c15f80530baa1b64870823f02cd0e5e3d785d507c6339a1cacef313490e3e1c78bbf0a8226721c7c54d0a6626aa1b1c58d14b10d4e2c689e4868f2d843138b3c855b18b463042618b062a2a0f5c6530d561cf487081eb11da106422980c28443106414541c588ee3f6423280710099)) (q (ReplayFast.packedGroup 6 0xb0417087b10efe04ec45188a11e4d04ee77f813b1739086602b82f3028607740f38b4d0d8607ee78788410f6e21d450481e980ce36520f3c003160a043e001810e83bb029c06685950c5e19ca0a1c057054e17f400186290c5a03340538f0f108220fc425881b1d4e1f4c27f8143192e1e3424d8d5909d6035416082e10f5a1f543368fbd03b33c3c41f8ea70f1a325c24d884b0fa6356427581d701aa0b9c4698f26828718b478788410f6e1b7c01686c3168221d418385cb13fe1d9426684d11672188415a8ee6814f43847cf863705ee1d1433d83b7040e0dfa02bc0570b323904316801f1445015e0538821014e015c87080c70b7a000c08e8143133600b46ac81fb17a5050e0a1858d05ce052600f8a408287007c65b411d821e2c12053c05721c2029a087c589163d04062c48c2a814f0dcc36d830d1d9a30b411e824b023a08642d84057814e166434480570e1615245d28bb10ff629da02bc6891c82000c316805681eb34cc69d40c78c5a0372053c709014e152c06380cd014e17f40808ab5021e03d2080c0031e1e21043db801f02021adc086c58d13b504062858e5314de21d44e640c7814e13d42fe80030c5a05247878143107e3a9c07a86b712da08b455388a311422ab464b8d590f1a0b9c06340f580061b7c07a83071e3604040868d590726057482b41498aaa15244cd4143800618b431786df021e01be5758b2b17c601bc4e0410f821e1adc00f870e821f000c07a83070e8a0bf436f90e11e36425c1db8205010214ea07ac6df12ee2c14088858914ce1d4a053c709014e34e4066889d1a76000c38486df01ea201c296810f027e007c70e413f860e08d472986dd21e60e643da865d0b1e04d43df8ac119e9043e36f802d14da1fec5a040f595462bc457c87fb14c1029e05380dd803e04e2053c15b09ea17f4001862d0c5e3c3c420883f10961edc75387d301ba03d408686b7045a228c4508aad1ab234b43c684eb03ae0b9c2c286690cd60354053410d9e1e20fc3df8ea710821edc27a83071b2a0c840808d2d0f1a2e7477081dd02761e0424541019e1e21043db8b4d10ea007c50440f5960a163400f89f481bb22745758b2b17c621d400f8a5081470c1c844406f860e419a023c18303120ed2003c5d9071d000e02386ff000e1b6487080030bae192c24a8ae3196601bc18b86d5020234a2037c6d90765000e0038443021a03d414181430e1204fc2b182b1000e438432b800307ca0a7c01387f08007011c37f810d000e093c11f8d290cae438409f80f504ea07a415881490492050c36c80a300de02bc05e80c10996000c2f88489003e0282037c14303ce001c02382b100de092438480910ac61c9419a8fbf01ba043c6c78d871b0607646b8423fa1c21b4413440f5800e043411f81430e1204fc2b182b1008e1bfc870865701ea10a41f2829f069e009c13b87f081eb001c36c80470dfe04fc08680f502920ac412481430e1202442b1801f073d09a61c782be8293001c0238149021907a636c883706c6269207ac837134a03d466941499f4a19f4167873d047e093c37f81eb038a0c5c0a48d2880df4384037419581620c0a086c0070cae09a41b080070bf60e5c0f481430e1204fc04885630562268c0518611021a0d240f380dd0426043c6cb8d7b1b06180c082831516cd04360038195134607a413483610bea1b441cb813f0562050c02386ff06ae09f41a2868d02190d1638480910ac6084c5f9840684d3001c2fa839703d2050c384813f0122158c15880470dfe334c5d981e704d20d1439f80dd13460e7e051810f1b150e5e0038657000e04fc2fa85fb0da2078c58441e9808e1cf437f8737000e19447d2867d0c321b443678cb3059e0e6c0e2839703d207ae870841903d50e5e003839b0ca232cc0e286190da2078a1b3ce510e5d04fe023813f062e1bfc1b383a2827f001c09f824f21c20ea414a838f87c640c209fc0071ba60d9c09f81948563011c00386ff04da050c1c787ab05610e3e00385d520610e364d2812a869704041a8431d8096013c0e742b18baa42c41e0841083d70e7c7fe414d982e27720a1c143000e0f940a64167894e188c1f94143829a001c15880470db21c2487081eb063a15a40a1824f047e17c40b382bf07820d2a0a1c7090ad2050c003434b883e04320a1c3e3032a136c0a1431d83d60ac402387710219065632b819483d707ac023414d829a195c003410f863a1f6c3138623021e2dd20a6c0070bf617cc36885d921c20a5402386ff02990c56311862f167d0b3e33f8fa48563001c36c85d514be09b41e38657072d028e051862321cd028e55c862715dd011e00380a315c60ac41c7804707ca1132023c3150146056c0238007092a093c571864b0bae1b64870870304da0fbc85883c1072e0afc1a58ba681470ac402380a3000e0e3c311862f059e110c562838d15610b3e0038443071e188c15882cf08890e3e003844301460ac43a04315862a124c1c7862f0c46001c18a8ae305620f9420d43ef95c6192c2eb86d90e0609b4858865f07820e5a1c7c007062a2b8c24a824d01460ac41f78aef0c4e0f941c743158562028c00382cf08a611543118ac5062a267222acac9062a2682229c2cf000e0ac423f862308a6110c4b74453800e0c5415882cf08fe188c222c58915b9106e4c78ab7062b) (ReplayFast.packedGroup 6 0x3fc45ec4081810200b412680a2810300b404081010e12000c07a85d521c2163405280ed20620e3c1f584d7018d03d6086858d01ea27b2040c057005a000c3178081020200b207ac0f51b2904062ea90e10cae0e3c86e8295034615da040c3f50a92020207fc5891649020604080f5846212d2063c70108d1028e25a802c810336542c689fa80af00b4881824d01021c242988081005a440c02b82310e121f1400c80030e0214b438485db1afa298c52788070732163c09a8c63108502060169103049a00b488180810e121f1411880190006028a053cacd1b2a2c3a051c0831b2a2772041cb030b1627ba040c02d1bba00b438487c500320204384802d0f8a006488182310006020c411870d10821edc60b86b100c5020e3288cb321c2440c3d780530baa1b64380838f072102062a4813880cf02f43ff4057805a1ebc3a282fd1ffa11bc3e287090032210c3a288a90cf619e488187af00a6194465990e1038a015c0f540638b1a1aea02bc477035615fa016c02d007618b431780570f8a00b2030c393192e018c2e1402d805a0334316862f00af04045f1402d80ae1c2429880c70106015c001806100ce2c142cc8bbd005a0e4c3ef8bd280cf015c04180c701020bcc03380a30a8e2fe2033c06702be1a22040c0570106031c030810f054e1a5c00188230e1a20fc753858916b6325c3c68c2912422474031406181fe03d4053874500062c14030808081ff1d1444e8061014503d631b8f9f0cf6438422c837f0b1208142f240c78c5a015c00180c709fe03d42cc8b69166a0e4c3ef8b6c81eb000c02b80830c5a13fc07a8b8517620bcc26785cb101e1a242c682450a0a30ea07ac00300ae18b406384ff104603d4386883f1d4e03fc7e384f90f1a04a207fc62d0e1a20fc75380ff02323adc2c68a16823318b408c40f5800618b427f88230e1a20fc75380f5023a1e342a884f8823b18b434386c31682133c6b540f58c5a04c2063c0030c5a020c02b882321c20bdc7cf86370e8a197433d870d1082206c063811d01ea2dca08ec62d02b62e145d884df099e172c4078abc818f18b40018aff02b62bc2041c0c700ae17f408e808303ce04ec00f8bf8827704ec47a899b17c22ef401681371d4235641c98c9720ae170c41f81d703ee126c33583090f7e0cf209dc01f196e0e4c7aa85c303e61792041c0c701062aec2fb411d8a6a020e063813b00ae17f40018823023a1c3442087b7010616643448875003e294a041c01f01061c3442587d3107e1efc75388410f6e365450380d510ea00b40de8d5881ab0c1c51c89d5111228241198c971ab21e342758ee1093603542cd90a88277031c00180571046227408e801f212e281c04140a38006302c2cc8689060a224459640838e1e1ada02dc62d0271015e02b803b0c5e18b402d8be30b1a161452886a5183d016e3e2805780ae016c041870902be152a041c05b0db6015c38080030e12438404180a30b3209140a18ba50c5e313432a813a8287091436d90e10c5218b45da865505e614541868e77057a0a6c02485b107f2288a051c05b000605740a18af501c2028a0a1c15d00b6015c15380030e1218bc0a18ad5165624dc4998ea1107e3a9c26f8b63192e1e34031c66b00c5050e041805b0db6015c38080030e1243840a1413b85e60af4020828b04ce0c3473b804907f6183c09d415d8106016c36d80570e02000c38490e10c5a03340a1c655061a091417985151cee0af414d804900820fec2d8828b0c1204ee2b4873281c343842de40a3967a3c3c1c9883f0b863a9c2c78d590b822e42041c05702be016a031cea110961f4c64b849b1ab213ac0eb81b880b7018c02d85990d120c14041800300de2cb2041c0030c5a2bfc037c6e5060e41a202dc06310421b7c03180570006016c04180cd0c5e01ba041c0a301c2020678788410f6e20fc3df86df13362b0c19c8a2b0102020c01640e181460bcc34b80e102762ab417386bc82773c3c42587d3107e1efc75388410f6e0a9c27a81fb0f1a3c3409d40e18e021c248708f9f0c6e197433c867b00fe11642c2858f01d23db42c4856918c6304a051c00305e6195436f87010e1243845538977160a04442c28753163608c426b82b7057a0a5c020829105160e047cf863708b219e430680e11eda07e4295405b80c6015c31680cd1e1e210441f87b70f7e050c02d86b71312418c5088081166a020e77f8b9d02ba3562040d0e11f3e0204102845880b7000c3168f0f028620fc7538709019a0bcc31482a702b60e0402d8c970f1a163c0da85691c9a39a4160808303b1016e02d86c30222028a0adcf0f1082206c179862d21c23e7c31b87450cba19ec19d82930b1240cc5ca4143800618b427f40f5a0660a4c19d406380ae1c2403185990d12293c033c00300ce2cb45d2862f189a0bcc2c681e914a5019e001862d17622bfc2e586e50ae213a4407406380ae018c033870901e9019e0ad87090c5a03340a182f3100e18b40338b6d0b7213b2033c62d1a1a163427380670a4d056e384862d019a227453141438c5a000c3848b3080c7056c02b82a709ea000c384814303ba079c7878841107e212c3db8ea70f7e1f4c10c80630c5e08b45b142198286015c0f38f0f10961f4c41f87bf1d4e21043db815b054e13d434b8219045b1e3409dcc970936356427581d701aa)))) (q (q (q (ReplayFast.packedGroup 6 0x306426781370a12163c00540d382e6004c1f9815b0032000c06989a3046205f44bc8d9512e105f600980030b122c940378ae082e7004c1f9801900062c2c0b78ac9175e3652069c01921c205cc81080d30cb2007a0b9c6d1061e0c4410f882c82df006412689a282bb161c58e415b802604120a7ca0d0b1a2d42017c373005e30b20a5c4a109461fca092c24b024a3fd20a3c75b13d104d609a8623130d05163d5801882871634016413b9856187c619413594ae187c528412d8026006409681050f560462098c0031656187c597412d820a04a6311811d84de16242c68a4282271c0408941198c5217da089c40921c21dd41d283df07ce00ac0a08470820b0aac1ff407f8dc61b9458a402d80062c2c3148b0480133a8c31480088027006403f802d0986392c1ef90e105e6141411d8013088d029e21d8783033e09940614013804e004c006407f805a195400c90e100fe02c426480930132122424283df075e11b203fc00300fe00b432a801909820bcc4b386ad0902121433c83df07ce029c17990e10a2a091420982ed1d3a0a24081c3730203078c09540a78032130401682f30d5a19e400186370e1243841c18e9d1a2d01fe016801914d601fc39e8d6c80ff006438490e10206130c03f852d016e024454a8b4f0e0210241ef83e701860e94015814b0ec501fe01682f302061954870807f048a0af404e8e77020204aa03fc02d05e6006426186ad0caa43840828103025a000c00c802d07a21c241c082f309861ab432e821321c2044c118823b048e01fc0534113820604b40018019005a0f44384838105e6130c356865d042619548708a0f057a0a44133809d00fe22ac40f8d751be2112c84b85ed1c0d01fe261865500fe163c08081b50e2600aa053c0a711561e946ba410f835a05ba086c1ad021a15f43698a02821b06b42bf4103805a0bcc32a801921c2130c3568103020b1a543b98101017a0e241c281b116ba0ae2081c02d0032130c03c81a10caa438403e8b4f0186040c123825d070a280c159818082070064261807900fa00b417986ad0caa438483e828b057a099c306809d1dfa0974015818902fa344c421407d898601f2080c02700260e0c12882970352030a076c145140617fa016c01f005900266518008805b00b439e801921c2210c32987b3088210f420c40d3a1c2093419240cb86be164c667402d803e00b205bc4a70c3e0342025c55910a500b6065802d0032012c05b80d30c3e2f9c2a28c2e81a72fb42a28c34816f0064016804b016e000c03187e10b7603b42fb40cb805a0064069804b0196187c5fc40f5844a2b12079c31b1a2503b630f817281a7006426180b70006034a025c4c313460f9402581f081a7018c50587e08097012c0a740d194ba040a016c01f0059020e051824b047a020a05dc09b192902d605a84d712463ba205bc3d10031028e1958333024e0bb2041c00505da0cb203ec3df080a113a02bc1e1087500b600c84c3169e00b402b837300f9018e031808280fb43841868ecd185a01ac1c380f70cf609ac878826280d70c3476680619f7e0e1202bc78305d63efc026c30f032500b600c87ab005a277400180190f8a0f44016804d110627bc51a8a2b145e273c50083070726172c11a8f3521e61d5476b836b0dba0e6416c84f70cd203cc259404d800600643e283d1005a162c58186e5060e01343588d950f6a14b43df85f70fc22f5c53e8bdd21e6172c09f8b9d0ea214045dd404d8b1617dc11a8a7c805b00643e284c307a216342c4802d13c20064001804d00ae3652016c4c30e1215340164057860e1b942c685fd140e1c34274807d108220fc425876500f23cb475387bf0fa617ac02b404d8b1a27d44fc89fd13961b7c3fd402d805a10344a6402d8a66151451b4019805a013400c870904b60934035804d00c200b405b4061805a013400c870904b60934030806ba1c2195c48f83eb06490186317804d0c4e00b452b862f0c4e1da2026c019005a018400f8139003200b4030801f0099018600186550a2a09141798e9d057a0a2c144837300810136313862d003200b438490e10ca6372c3f085cf073616cc65981c507c60134188832f0a9615a410981051c42386c2248146803300b400c806101da01ac31180d280d700b4086406180320404016870900d601845b8861f01ea2dba030c70901ea1a5c153802d00061c2401d82f30146043430f8b9f11ba236457a80bb01a201841a3410d8b122e4a035c139003300b431786270eba0404016806b0032189c3168bdf01ab0bcc052c2490a09006638480a50db2006439e8e96814b00b406a40a39f3e18dc0c884a30ee60fa2035c1010caa189c01680030e12028c05289e515ba2d7c1798ba9049210dc2ec82bd1d3a2d2423d8289051601ac1c0818f03162abc0fa8e20814b00b4313826f005a189c0018549021a0292080c01f020102de05b80ec820304e40168627020215242a78bd48203189c0168101158a007c1a941018c4e00b4001801f04de007c080810d8dca281c08985c88203007c05240b79a46188c05b40f59ad20062076cb710c462dd206ecb070b122c8206ac5890559031e58380a58b1a27da051c6270c5a173a040c4251a0a10b4731405781aa294a016c02d0fba03740168e0100ae02043178ac900062c2c372802d096a08c435887bd1096) (ReplayFast.packedGroup 6 0x2bc05e80c105bd015e7a28f1c808b0db40228ecc808f3f7c421404580ae0db40228281049a09143a580472072038c0a580e500d1011e02b8065008d00660458463003101960bf824d03b2096c140836d00ea01146df8019022a10742524057808e1b6c489805706da019414840cf8b5e0682032c047049a01943c5825a80cb015c1b6829100ca0ef4075836d0496052c06780cd09a5052e1f68027025630b2067c0cf048a092c03283bd0aca0b0c763836d09063b640c88c2c819f09141258065077a14fc2b280470bba03ac02b836d03721b6c0c5814b07720d040f48c2d071a04ac365802701ee0fb47ef8ed908e616bc0cd405786da3b3417e824d02ea096c03282fb019e015c10840cf808e01940ba82e905f60bf41b681b9049a15941a081ab0302033a0d5c0cd1321033e2b28f4504e23b1c067419b934e06da067c24d1ce2120c30580ce83032b9459983dd1ce105d61b681dd00cb0194040c36d1d99019602386db122604941b6804700ca0a3c0408d211b7e083c1038019004e10cc0ac80f11d3a0b540f34159894a09ac7d88467018502061b6872b049a384c12d4065849a04941b68273010206040cd82070a6205641938175035607f46df801900ca0bec0da825a83370604040827306da13f40cd83270356409c21d41ab849a06ac12d41818abe020609c8047024a36fc00c81eb06da0ef40c08611010107ae599811481b7036c32141a1834239b20f4c95912aa18a44ad41e78c861914045803083c73a2421f8d1882ff0dbc3a2817f185907861b783b482b33c540ac41dd8e863ae20ecc36f0e3641d40c386cd06ed065e1b8871a82b305640cb41d78c0a140c2b387d8838b009c00b812a837b1b6c6df830d08f9011e005804683730374185804e836b0ba413980c308161854599827083571c0c7b041a987760f0c12183ec834313e42178cad1735064e40d85e08303060421f84311a01064641789e7014105ae0c8816a808f167c0238a3282971cfc0a58192808f0dbc38d8743008e1ee20c9c84d19ee0ee20b5cc05187a165c0b54191a2120f5c0b5404f86560cb40278eba82ff05fc82a418f80a22c4c013812a83173b4c67b41819a0a10e473040898b1a274a042c089010a0aea0becca91a9905e66768e81198d05ce2d589e882e3392c17c8bb882df09142e2416d9de6364a0b3c3950255056e16b82310f8d0556126865120420c92017c30d005d054e39d816c8293001c11c414580762e920a0c6e902e104f636d83f6826f135c213412d8e220eaa085c2c7093103d607a8542821343841c140a384aa028a07aca871906153c53e40eb86da1754126882d0f0a01447c540dd91363b3c0aa40d38346098a04cc65b013220ca05ac07901690346068858d0b0a27c2068cb010b0e27ba067c30d00ff1b6c7c188fb049639da037c7030d09012e251844e807b43fc633401b8ada3b3200cc37305da006a009c4df003d002e02586230016000c06e81450006012c314800b00262c7c2c4802c801701fc02586230c52004c00c87090016034445f400b801604b40d9807f0dca012c31186290032000c0378079007a2b0c5ef8d9519261c3411881070226212c3e980b506fa033c00f40b586f2082c18f403d8b122b6c48e892118523654649803d09d2042c40785d30ba21d243c98237054e0522037c00b025a01fc372804b0c4618a400980190006034c386883f1d4e01bc47a8ac317a6266c4788be1060e36546498e81007a04240758bbd08121c0405a858f0b4641c45f3406f8b122b6c03789b481d71efc09b8efb0686086c162825f0f321d342e884d50ea1034e31c8bdf00de26fa005c07f009618a4009801901d6002c068c18b01a1002e06980eb00fe012c314812d00162f4c7e38e8080171b943148019000643842c28589182630a44da813d1d4220fc3fa813b01060db45ad80f5185e002c0be8bfe8017133c09b85090b1e002c00f413b8bbe10141ef84dd119103d63308c9681d701fc02586230c5203aa03fc0190f56006409d80790096188c0b7812d21c201fc1f289a30cae40c429680f504620a7c2e386d10bb20dac3f884e302822f542078260827705bc00c80130096188c0b3807f934608c46ca81788097004c001804b00db2c942c48b0a80130024089813b0a8a3292025c019002601b4025807f0316004c0ad818f003201b4096804b00fe1b943868181108220fc0f681130f6e05cc2c48ac916a22f8c0a99018831f01b4096820b0032004c025807f0302062e089800883030064009806d025a012c0ad807f0dca1c34420883f02261edc0b9858915922f8c5038e53020e406c5424173986e30ac5ec8ae1180a172c18384e482b701b4069c12d118a007a03fc13b0b123292025c019025a29ac00f40258ab20dcc03c8fd51dfa012c4c5801b86b2009400d406d82b6004c06983f300fe00b45f18bd90f9e3f1c5648c931b2a3cd40838231150a141404f806d20360bbc16582f1039a267c248407f8026000c0b9815b01a601fc36d80130e1206043738013003243841b68083080616242c2813b027a30642ef909d15a506060ad80d300fe004c00c80030dfa16242c2813b183205f620485a3016901fe009800300fe05ce07f841700de1cb203fc0030026105c07f801302b60fcc750883f0fea000c009807f21c216242c28c05003e)) (q (ReplayFast.packedGroup 6 0x185413e8450811f09fc278408b802601143378029001e0dcc10985dd221a208c1ba86bf110a0c3403d85630122022c4558df31b5a20643f08d4105ae0aa435684731a8d022e2ee80450cde00a48868823001e0dd41b980910e1a212c3e9808b09e20b5c27580628117004c3f04029801e0dcc022866f110a177461c827904ea39dc0ef8029022a0012014c18f0d5a11cc01440819f8e1cc2002c30d1b7e0014151838480f7300c1c340519dca0144080407380e60a2a03bca9b0b122a12034c0c1102d0116007837500261d1c36d8ebd0e8e2e3c03340299e92210a007c00f1b7e0c340419013003e00a408a4043834e1374235857e806f13644094029801e0c34809801f006e00a43248cc48053003c6df830d2026007c61686db011600a401b800f1b7e020c1869013003e178c76686db0d061bd420288450c2e09dc22784c5014d00de014800f061a404c00f8dbf01063b3401b80810c9219d402183e1033e0e2c1698f72808701dc17f80f0806f003c00986db0dcd00a60078dbf01060c34809801f0bc63b34125823d202a004c36d807b006e011403480430051011675f80450ac1022e0348387014e070c251908b171d01ee186800f202a404c00f8dbf0106004c36d86e7010219245ab8b8f08c61a7c3508485012e167201bc08f1e2600dc366901480d738148264069815e02c4349402981921a4c0ca80f0803726044de8975192e26ea007c30d0db636fc00d802f001e3cc41e580a1004e057c014811500d602f4430807b0a3615e2014c00f1b7e006c017830d0db612b40148a03079a16da014cdbf003600bc00783cb014215e4421402597562edc30f8144801f02846df801b005e00a40af830d00d2003c012807b804e0c3443084dd0af216dc06084af022a01aa03ac0cb00f5009650180a2801f02846df801b005e00a4616815f00d2004c1fd800f004a0f7c1e985e300cd003e6df801b00d230b40178027061a057c04586c90dee003c0c3807502ee02fc2918861213a0e7403382a101c9003e009801b00d2057c6df802f011630b401483fb0142009c18680ad017e21842bc851f033205a440a8789001e01aa05fca031aa502b60508dbf003600bc034815f011630b401483fb004e0c3428880ad0af22182056cdbf003600bc01480a100d2028e0878842814336fc00d802f004e057c18680690032118403580bd10c1022e6df8c2d00520fec18686db079e211404586d51db2178c03580af0e4602843298eb501450206337867b00d5019603c907d00ca0a32034c24b2081009603c903f0aba20ec345802502ae2fec10a80e915bd019e0058a3280cb0b34181405787b60542012c0bd004a03c200dc30d003500ce019897c806f15842b486f71e25009605e80ad0605004e01280130e7e0db4040823d048a01943c1402580261cfc01b40238b0e2a4a009c06900460094009815f024a0db46df802f1d9a30b40338027061a0e1c0d8846107be015c76c8d66804b01a4092802300f20db436d8dbf02be30040178ecd185a244c012901d0fb20a8405f80dd08d62a9402b40dd9d1e33e40cc40bf830605ec06e83b0804b36fc034802f0bc600a40928023017e405c01280eb037a04ec383402580d20094075405787be015a012c30d004636fc017840301da03845ab8023024a00a4013807906da0a3c012803481d701a46008842817f0db461680690306348401180690aba0db42ac8ecd1b7e00bc600812505f609cc32680230bc6009c014830d0db60e1c0758707037a0f3c0d880bf0c8d03ae18683871b7e101430a84a5035a210a071c5e301c90096092802305d2075401240dd84e60d32034c36d185a0374040836d01d6047c84980e300d209cc1aa40eb83ae0372072c4631f2903760408dbf064e092c11e80e501d6037423b880c81bb0db406e806881d702041228dbf047a0394002824b07f6007c075846b0c4103ae0728081048a36fc06e8327047a001400f811f01c605440758b570046100c1b681230a463d3c08a4123803e178c201812308c623f2091c44b051d03ae6df808101ca07bc01180dd048a0db4202801f076210cc102820d094a056430a40579db20a1c02b848281cb0204125812b01ee0c9c1c3406980d20ec206ecdbf0102008c14082e905f6167c0f780dd01c7067c21d40dd818610041ef86348197032c6118591181d01ee0658c34808740e403d80430665028e84f848280470db401180a30dee41d2051c53501460c34791825a81470384011408b8a5605ec29040539c2a1f9421a4045992216a4015404192a2254a011c36d004601140298123023e049c7688e2b008201ec17d83b90e3e122424281a91d99014e1b68023008a0ccc14083b10416038a011c0450046014c3a1808b0ac1014e2af8023832e14d402280e506da008c1f180a90145008e072808100a614d41f68023004e0f1406e813d04b503761b6804502ea0374075817f02c103ae072808100a601141f683c307820f140ba853f0a6a06ac138847915ca413c39f80ea82ff01141b6817501ba0d040df843a81d7313c6a28579134d03962d6853101d6039429a818081d7011407585310a6a1c7c0bf8e150303033429e417f9d8e127c2438097099505d60918ccc82972c342c48b2681d7011436d8b8e81cb078c21884391a55022e10581e080d3209421d4065854a) (ReplayFast.packedGroup 6 0x4e01d80150c52002c232804b009a051c0098d1f14b5004e31480531ce2197469686dd10ae08d43db801280a7187c31485e90ed204d2026c5e9002a18a40a189fa80770054314804d029d0056316800b0bd20054014c0530075005600580150cde177444286bf0ff20184261801b0d5a0b5c03380d100d228fc22d8235005101a65678caf1975019e026800b002a19bc2ee87f914090186026800b0bba1fe43168c3904b2281406886e513be018451f830707263b8454c87c103ea1edc7298a7080c3125c50a40158c3e4384026800b0fc2018400a80c700ce30d42c18c2280cf16ec30f8c1c802b130c3268b5d1dca0f9c12e80150709018602687e10c3e18b45d58af70b762e4a02fc58718490176071810880b70a743bc80e3013a042202cc2a30211013e314861f009d015e00585e90c5a00ec029864d0c5227242328ea317a200d2029c6711bb1013e610858714ad0136314810507a2016a025c46500b1012654d858b13b100de75387bf028100d630f86290c7204c479a8aa08067192429440258e12009431680c4805f366402f4019a0f200d200ac2a30259004e542887513b100463808390800b117c061400180020c34037804c8003004c36d800106ea0044002806b01060c3401b87e300ad001600080110dee0dd436d8dbf061a3b34616823d04960fec0028015005e156c02440158002001436d80110dee0c346df83751d9a08f4616824b07f61b543f18f4b02ce159c1c58e87107618fc0c78ed8800b1b6c0008011061a0dd43f18f4b000a20f439d855b1d7a0052008c00106ea1b6c6df830d1d9a1f8c02686f9002200647838083108a3cc41e7804a8033000402680110df20dd4766824b047a0c343f18c2d1b7e1b6c00c83870142029c07b805308ee11841df80330af10066000804d0df20dd4766824b061a1f8c6168dbf0db61934027802f0032017476c8722809f000402686f906ea0c3402783508023054c1ae801080a700047a586db047a092c23b85e705da1b52026c00106ea42bc002403380e2313c0e040118c36092c1ad856b061a1bfc3ec801101fa0d4200ac6fd061a36fc36d8033002a08f4131868f00a5005618686db1cee01340e28061002900060008081000228ca030c4d70bce364a02bc5e3003d012e37c8ee3069e007c13b85e31d0e1c6438f85610c8e012c3204015802a029a029c0a1003e0e1c0d8803389b605b2000c0010ad60014005801d00020914766805700a600ca02bc0010ad602e400240538002002c1228047813e1de2019c0010ad6002c00280330002002c32783730e12014c4618245009a158c02b828500c239dc0e287f107ce00ac2b380fb008d0186384825a80af0004005824501b100060008053849a014624a800a80933cc44bf400180060002008cecd1b7e0c2c36d8010805300a42c6858714f5010e0ae89fa80672724421400180161c240004029939e16144e84001800a1b6c25c830d1b7e001436d8033033a227c0008ecd0106015c0b180910ac6010c01e81150d022d5c0fe4001800a000473b8029061a00cc77381790c3e01061308d3e800300cc36d8dbf061a049c08f803100020104022c7cf0add010636d8dbf061a049c08f8031000218a40bc40019256069c00086d480670464082402984ea310a00dc66f0bba4432007c465213204da002c00f06ea0014198800b010200141228e77008a195417982bd00920c34081800e800b0c346df80450036055400d801f00360c340148005070a0a8c31e80450c9236fc261848107ce0f7c0064029803600141868045070a18f4007837506e61b6c3248569005201ec6df8f8d0d3e1204242807f1e7a025c38383e11406148a002c01b061a36fc08a80051cee034c1c3401b8052003c1b980330082077c00d4041861a218c060806900c2013200dc00f008a006c0208e7704fe092c019830d070a18f415187b31db20f7c09688428083003c1948045003600cc18683850c7a00a474e86490db6130c020828b0e961212020c6a11d79006e009830d00661974007837300f60dd4109854b0ad2010473b828317e6006c028895b138e25ec4c281f50455014602d85f68083003c1b98033061a0e1431e80291d3a0ca40c7804105162ccc692848280831d2c0c284828067003c0208033008a01440478e7680a300cc014830d008a003c1b98329002a2d5c03480728083003c1b9830d00f601143248051065201044214051808a00cc0078373061a39dc2618051108500ce014830d1b7e011400780530066093432884951966022a019c00f06ea00cc033408b96ae01a405082208067003c022803300a70a0c3b581851ced00ce02286490052004c0078373061a01ec1ba808b0652092c13f82750d5a3b04020821300f6152c2b48bf3006501061258dbf01e6098c01884fa806715a42a582130c92010408a8db707da014c01980a2811739dc0078375008a1924014830d06e6063c0e28569011610540298138814f0e1c0508858814733847018e251bfe386c70b87a30842042a045c07b038a15a42558641200a045c2914029808a022c0b7808b0052007a039ce77061a36fc02683870142159c20c8072814302f440b408b801e0dd40338029801e01143378029011e02840458375146502860078045110a19bc014808f1cee1774886837306ea00142b184050786))) (q (q (ReplayFast.packedGroup 6 0x175c77782a307d6006201ac04d00c6215c3db8001029a1ac41188050805f015c42180591466002c2328035027218bc017810480b31f8402680630002053402b8a492012041402c811d0cc61b7411889a30c4a04e202cc65700ae292402680630fba4374004823105ba116a02bc057020a210c02c85f70db2195c391873b1466002c011868102510166026801314661bcc02c837b0fc10166000814d009a004c51986d710861cec391865b001208d475e8a4500c60c1c02b81051ca60b7430e8b110f764384315811d07aa1ea46bb81391e320abc21e8287178602342ba8482800f001c14a814880af1cf402b8be50bed015e0268013201228ca026c04d2012015a026c04d00af000c519404d809a17dc082803f00a7187408e404d81520134368801b2061013642186571966001c1c3812d035e093c0a4402b80020532013c36702f205f429b803d1e6623ba00bc0171efa021c80d80f70492052200bc963002e009c04f865904920214015811b1b01009e1f185d90601005e06a8031013e02a44cf804d0002005c236802b034a073407c8386802f00c432c8027002e0f8c8808217017a04bc06f404d977203a45dc8f5107ca132a024c65b050e02ec0b84047800e013414a404387d62a0c87d403f86d21d3a01dcc4719d100e618e88d504ca088a01bc29d0c9e0b8c65a80da806b0f942eb8b190f56195c32380490ef900c617780a48057090401582530291009636b802480530d2c36a40258e763a5a011c5d70ff100760be82dd06cd006e1f183eb057d0026004808914f9003e39890931465003630e862b172500262c48a90800b004c002809f0012002c1798850800b002400784c70986004c027800b0e1217a400090e10c5a187c01480231c3217744a7866f110a006c0028265054604542398381033e0734715800d06ca23543538290803717744a7866f110a014c132845f066d003e004800b0e1217a4007801b0bd2013c00580090c5a00a40dd861f21c2003c01c899f0e1200041c08013006215a401280230bba19bc067885b0d5a108c17f8e590f860072018c04f0e1217a400580090c5a00a430f90e1001e00041c0864d002602ec0188563006a19bc01b4039801e002400587090bd200e400dc0910a96006c05b40398bd2013c00580090c5a00a430f90e10e1200040078381002600e42b48c850046033c01285dd129e19bc67e87010546045435684190722067c0e54025804a2bdc5058b3e8073013c38485e90016002431680290c3e000400783810d2e18c400981b30062158c4118e6b1c161c3406b884b0fa600d42ee894f0cde221435c86ad1cde1fe422f82d703fe123c2d784bb1cda1fac3f485bf10021e4433681d104020b241d04035804616bc03a8e6c8063004c005864d0176010c8708014801f00c429680010012013c005864d00261c242f490e10c5a187c0dd8029006a03d429888070bb6298c527800f027e3862018c0090016193400980310406082487081bb07c20cdc08a86a92116026c00a4037822a0052018c0090026013c00585e9006a00c4326873d08e900c6870862d0c3e013401b803100721974337802515ee325c59f4035802600d47ea90e107be002c32680bb002900d6004800b0ab2004c32680bb00f2438401d90e1006900ee03e8014806b193405d83c907be0052016c09b193100260058009005a091c02e402d8026002c02380098c5200241f98001005a00262f4862d019a18a400480130016000401a8057004500d63848013009e002c00085e90c5a033401a81130bba18a4870803b00b21d1c2d7816b171e016c647403b809e004c00580010bd218b406680350226438401d864d0bba00fc12b80370126080c002403f8452089c1c2403b8bba01e4326828d20fa0194133803f01ce1314049803b038e121408d82f880bb0a7402e405b831218ec0c6819f039e025c00240239fc21b3c01140598c9a3e242ee86fb0d02310c24e826b066e014e01b804d0071013e00080328087118c1ef85e3183500ee2628f1e8067010c00590e1002617a4019809f0c9a327401d8cb88067010c027800b0c5a187c1e88033104229cc57b8f35156d013e021862907e6010c016c6290e8218a42f4804f01fe00b2027c6291e6a324c542811112c9010e009885f0c3e18b431485e9019a010c751811307b23292021c379002618a42f4862d019a082c021810700da324c3a0404d8346046c0e440498c9a117c251848080872b9c05a40218e7e0674010905d06321cd201dc20d040a196c04f82ef193a0fa414c80c308be3d445dc84bd06fe045452a4039822a40bc151802a800b1294002403782422f1a002c64d205e19041328004804711943fc8767034e043401c401d89220e1a00ac0590019004e00085e9002a18a430f800b0026008c01b801d00c100de01b804d0016005431685e9019a004c0118629009e17745f880491d463cd201bc00b002a004c011862902e5008e02580568027005431490e100161bc401d80130086014c011829d00b6038c223831b1f81008e314804f0046017c52d40238c3e18a4033802307260c1c7298f350f6a14b42c38037027e2ff2033c393060e223451e89d91ca608d41f887b508b60e6436e90f30eaa17343df82db03a6126c854833e80c31d8409a4053802618a400a81728087004c00a86290085) (ReplayFast.packedGroup 5 0x1be438c86d70c3a010413685dd0056197c189827b0a1a3cc4270400f801e3b8c00b40138dde0e4c33188ac801f002400682a70049002e006800b054e0094004400b80123b7c000800b19561cc40098041096a003a009ccab0e62002c00480132016187c0bc80431b322a0c1f180148027003415380090c62007a005c00b19561cc2005c0010016003e0bc80030065002e3848231000214dc00490e10016000c571803d07ca36542a5820b008d0036006800f0026005e00187308027008c006c009001a169c009400d801a002400c8031001e1cc402781788027006432d800d0012004c077905b0d8e1b040104013801a005c02780b30032003c004800d034e3df404a801304160814048909d05ea2a240614013801e052c05980090032027c0068f7d012a0734105879d002600b41728a88805b0ff40fc8bb8802f003400480190062003c0058322802700340048205041a006432d800f0af615f409986c51d5a11742b18fa1075a030c0fe82d107d1003e007800d0dae1d0c7c68077002e004c7ba861d1df1005e1de800c801f02ac006c00d0032005c00780170e622ba487080090296069c7f98f7d020e07b400088f71dfe1edc3e683a705ae3b9c02a85050da61b1c366831b08c210aa00bc003001200b400b800502f100b600585a700110066004802506cd0036004800d003200962d3801e80330034012802f0012069c8218009052e0a6c0d380b30cb63df40f2838703f2006418d802d02e100be00481a7071100ae2ee8f648047424c00440198a0a02640ff845d18ba2ee2006d00900120d9c0be8017004a05e447790e1008a00641c9803d06261f641c2819f03460a6c14b8049007e1874130800c80330114477801920161984004801702f2000429b802300560b5c1d090c70d3900ae330850507d208c4149848d1916287440e402389621a6c5dc83a108ae064c3e64019808a23bc004801702f2027c32d8779053a214411882d707421f343e887cb10221d5c75386b50bde34c4004809f10a20b5c14e869d0cba1dbc01b4013952e16245404009809a00642fb80131466002480481048013002432e80571492210c3318661023a2b5c5224009809a00642fb8013146600243f08cab0ca604141de80528013015c524804d00c634b401180090dd600642fb802b148a0e4c64582930002053436e815b115900ae02680190bee004c51980571492210c031864d0096002465587e11a5a008e42b87b7003217dc02680631ca600aa00cc6d90cae00bc00c90111465006601786570db2015c52488431f9a041400c865d0cc2008c522401980ae292401a88431c12163c0058e0f1362)) (q (ReplayFast.packedGroup 3 0xa9c00f800d054e0024012800100060cd400481650e6200140bc800b000e076a005c0090002000c19a81650e6200140bc8d69008a1a043118040800f175c6cc864d022a190400a804300723192000c003066a002c00682a7001200940038179000a1cc48048045003a000401340078006002400682a7004a23bc375800b02fa0e4c870864d0db2175c7e78007008a1d1c00e8013043a22b4020865d211e04540ed803b045e0fac0084007a0122c8a001c0030012003415380250079000e00682a70012003c012800d054e002400f804500061cc41b486f90dae438400b81790bae2b8c003801b0051005e001873106d2) (ReplayFast.packedGroup 0 0x9001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29273 : (runProg 6 (evenMask 217) (s29273,get4 s29273 0) p29273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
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
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h84 h93 h94 h95 h102 h106 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29273 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z782,(R Z4981 u106 106),Z782,Z782⟩,⟨Z1792,(R Z5797 u112 112),Z1792,Z1792⟩,⟨(R u52 Z2620 52),Z7420,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4082 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5272 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6434,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2862,Z7797,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z428 65),(R Z4582 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1228,(R Z5465 u106 106),Z1228,Z1228⟩,⟨Z2202,(R Z6840 u28 28),Z2202,Z2202⟩,(R u121 Z3058 121)⟩,⟨⟨Z584,(R Z4831 u112 112),Z584,Z584⟩,⟨Z1443,Z5677,Z1443,Z1443⟩,⟨(R Z2347 u125 125),Z7100,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3808,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z825 1),Z5000,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1822,Z5829,Z1822,Z1822⟩,⟨(R u52 Z2669 52),Z7479,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z294,Z4289,Z294,Z294⟩,⟨(R u93 Z1064 93),Z5304,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2012 71),Z6727,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2913⟩,⟨⟨Z477,(R Z4651 u112 112),Z477,Z477⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5489 u112 112),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2236,Z6865,Z2236,Z2236⟩,(R u126 Z3204 126)⟩,⟨⟨Z629,(R Z4865 u106 106),Z629,Z629⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5695,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2438,Z7188,Z2438,Z2438⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z897,(R Z5036 u112 112),Z897,Z897⟩,⟨(R u52 Z1838 52),Z5854,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R Z2766 u125 125),Z7614,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4422,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R (R Z5375 u106 106) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2062,(R Z6754 u28 28),Z2062,Z2062⟩,(R u121 Z2949 121)⟩,⟨⟨Z523,Z4706,Z523,Z523⟩,⟨(R Z1364 u28 28),Z5594,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2252,Z6928,Z2252,Z2252⟩,(R u126 Z3301 126)⟩,⟨⟨Z680,Z4891,Z680,Z680⟩,⟨(R u65 Z1689 65),(R Z5758 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u46 Z2467 46),(R (R Z7248 u28 28) u95 95),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3947 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z941 u20 20),Z5210,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1902 102),Z5998,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2827,(R Z7743 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z364 71),Z4498,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1205 u20 20),(R Z5400 u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2131 u106 106),Z6789,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z3020 57)⟩,⟨⟨Z550,(R Z4774 u106 106),Z550,Z550⟩,⟨(R u84 Z1425 84),Z5638,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2290 u106 106) u112 112),Z7040,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3352⟩,⟨⟨(R u71 Z733 71),(R Z4945 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1741,(R Z5775 u106 106),Z1741,Z1741⟩,⟨(R u121 Z2548 121),Z7279,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z795,Z4985,Z795,Z795⟩,⟨Z1799,(R Z5801 u112 112),Z1799,Z1799⟩,⟨Z2655,(R Z7448 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4099,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5276 u106 106),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6602,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2869,Z7808,Z2869,Z2869⟩⟩,⟨⟨Z443,Z4602,Z443,Z443⟩,⟨(R u57 Z1250 57),(R Z5469 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2212,(R Z6845 u28 28),Z2212,Z2212⟩,Z3071⟩,⟨⟨Z588,(R Z4839 u106 106),Z588,Z588⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z5681,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7121,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R (R Z5014 u106 106) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 Z1826 52),(R Z5839 u112 112),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2677 52),Z7548,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u71 Z318 71),Z4306,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,Z5340,Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z6733,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z2925 u116 116)⟩,⟨⟨Z487,(R Z4662 u112 112),Z487,Z487⟩,⟨Z1328,(R Z5493 u112 112),Z1328,Z1328⟩,⟨Z2240,Z6870,Z2240,Z2240⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u93 Z637 93),(R Z4869 u112 112),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1649,Z5700,Z1649,Z1649⟩,⟨Z2443,(R Z7193 u95 95),Z2443,Z2443⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z903 84),(R Z5040 u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1857,Z5858,Z1857,Z1857⟩,⟨(R u126 Z2800 126),Z7627,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4450,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R Z5379 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2075,Z6759,Z2075,Z2075⟩,(R u121 Z2955 121)⟩,⟨⟨Z531,Z4734,Z531,Z531⟩,⟨Z1375,(R Z5609 u106 106),Z1375,Z1375⟩,⟨Z2256,(R Z6961 u28 28),Z2256,Z2256⟩,Z3317⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4921,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1698 65),(R Z5763 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),(R Z7253 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3986,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z948 84),Z5219,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1911,Z6102,Z1911,Z1911⟩,⟨Z2839,(R Z7755 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z369 71),(R Z4554 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1213 84),Z5404,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u46 Z2143 46),Z6802,(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R u57 Z3030 57)⟩,⟨⟨Z557,Z4787,Z557,Z557⟩,⟨(R u84 Z1429 84),(R Z5663 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2294 u106 106) u112 112),Z7047,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,Z3373⟩,⟨⟨(R u71 Z746 71),Z4949,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1754,(R Z5779 u106 106),Z1754,Z1754⟩,⟨Z2560,Z7287,Z2560,Z2560⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z806 u112 112),(R Z4992 u106 106),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1813,Z5815,Z1813,Z1813⟩,⟨(R Z2660 u116 116),(R Z7457 u95 95),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z269 u38 38),Z4246,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5285 u112 112),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1990 7),Z6714,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2875,Z7823,Z2875,Z2875⟩⟩,⟨⟨Z456,(R Z4621 u112 112),Z456,Z456⟩,⟨(R u121 Z1271 121),Z5473,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,(R Z6853 u95 95),Z2221,Z2221⟩,Z3116⟩,⟨⟨Z593,Z4847,Z593,Z593⟩,⟨Z1559,(R Z5687 u112 112),Z1559,Z1559⟩,⟨Z2402,Z7145,Z2402,Z2402⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,(R Z5018 u106 106),Z864,Z864⟩,⟨(R u52 Z1830 52),(R Z5843 u112 112),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2719,(R Z7591 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z322 71),(R Z4330 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,(R Z5353 u106 106),Z1105,Z1105⟩,⟨Z2030,Z6740,Z2030,Z2030⟩,(R Z2929 u116 116)⟩,⟨⟨(R Z491 u106 106),Z4678,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1339 u94 94),Z5505,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2244,Z6880,Z2244,Z2244⟩,Z3243⟩,⟨⟨Z647,(R Z4876 u112 112),Z647,Z647⟩,⟨(R (R Z1653 u94 94) u95 95),Z5704,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R Z2449 u112 112),Z7211,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z907,Z5044,Z907,Z907⟩,⟨(R Z1868 u116 116),Z5867,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 Z2809 126),Z7713,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4482,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R Z5383 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z6780,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2962 121)⟩,⟨⟨Z540,Z4743,Z540,Z540⟩,⟨(R Z1390 u95 95),(R Z5614 u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2260,(R Z7005 u95 95),Z2260,Z2260⟩,Z3323⟩,⟨⟨Z705,Z4929,Z705,Z705⟩,⟨(R u65 Z1704 65),(R Z5767 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2524 57),(R Z7262 u95 95),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3617⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4010 u106 106),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z969,(R Z5251 u112 112),Z969,Z969⟩,⟨(R u102 Z1953 102),Z6182,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2853,(R Z7772 u95 95),Z2853,Z2853⟩⟩,⟨⟨(R u1 Z398 1),(R Z4565 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),(R Z5444 u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u46 Z2154 46),Z6813,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z570 u28 28),Z4796,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1433,(R Z5667 u106 106),Z1433,Z1433⟩,⟨Z2310,Z7064,Z2310,Z2310⟩,Z3385⟩,⟨⟨Z770,Z4958,Z770,Z770⟩,⟨Z1767,(R Z5784 u106 106),Z1767,Z1767⟩,⟨Z2596,(R Z7401 u28 28),Z2596,Z2596⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3801,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z810 u112 112),Z4996,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1818,(R Z5820 u112 112),Z1818,Z1818⟩,⟨(R Z2664 u116 116),Z7469,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4274 u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1053,(R Z5294 u112 112),Z1053,Z1053⟩,⟨(R u7 Z1996 7),Z6723,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u52 Z2885 52),Z7837,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z465,Z4630,Z465,Z465⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5481 u112 112),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2230,Z6859,Z2230,Z2230⟩,(R Z3121 u116 116)⟩,⟨⟨Z597,(R (R Z4861 u106 106) u112 112),Z597,Z597⟩,⟨Z1571,(R Z5691 u112 112),Z1571,Z1571⟩,⟨Z2418,Z7155,Z2418,Z2418⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3840,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z888 u20 20),Z5023,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u52 Z1834 52),(R Z5848 u112 112),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7602 u95 95),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4350,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1126 u94 94),Z5360,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2048,Z6744,Z2048,Z2048⟩,(R u57 Z2945 57)⟩,⟨⟨Z514,Z4686,Z514,Z514⟩,⟨Z1353,Z5590,Z1353,Z1353⟩,⟨Z2248,Z6897,Z2248,Z2248⟩,(R (R Z3261 u95 95) u125 125)⟩,⟨⟨Z657,(R Z4886 u112 112),Z657,Z657⟩,⟨(R Z1658 u94 94),(R Z5753 u106 106),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u46 Z2455 46),Z7223,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3883,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,Z5050,Z917,Z917⟩,⟨(R Z1893 u38 38),Z5962,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 Z2816 126),(R (R Z7734 u28 28) u95 95),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4489,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1184,Z5396,Z1184,Z1184⟩,⟨(R u121 Z2123 121),Z6785,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z545,Z4748,Z545,Z545⟩,⟨Z1421,Z5626,Z1421,Z1421⟩,⟨Z2277,Z7021,Z2277,Z2277⟩,Z3337⟩,⟨⟨(R u7 Z719 7),Z4934,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,(R (R Z5771 u106 106) u112 112),Z1726,Z1726⟩,⟨(R u121 Z2541 121),Z7273,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4030,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1001 84),(R Z5268 u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1962 102),Z6298,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2857,(R Z7781 u95 95),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z421 65),(R Z4570 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1224,Z5450,Z1224,Z1224⟩,⟨Z2194,Z6831,Z2194,Z2194⟩,(R u121 Z3048 121)⟩,⟨⟨Z575,Z4810,Z575,Z575⟩,⟨(R u84 Z1437 84),(R Z5671 u106 106),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7075,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3415⟩,⟨⟨Z776,Z4962,Z776,Z776⟩,⟨Z1787,(R Z5789 u112 112),Z1787,Z1787⟩,⟨Z2611,Z7415,Z2611,Z2611⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z785,Z4982,Z785,Z785⟩,⟨Z1793,(R Z5798 u112 112),Z1793,Z1793⟩,⟨(R u52 Z2623 52),Z7440,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4083 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1010 84),(R Z5273 u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6542 u28 28),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2863,Z7798,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z431 65),(R Z4586 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1232,(R (R Z5466 u106 106) u112 112),Z1232,Z1232⟩,⟨Z2204,(R Z6841 u28 28),Z2204,Z2204⟩,(R u121 Z3059 121)⟩,⟨⟨Z585,Z4832,Z585,Z585⟩,⟨(R u93 Z1490 93),Z5678,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7103,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3809,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z827 1),Z5001,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1823,Z5831,Z1823,Z1823⟩,⟨(R u52 Z2671 52),Z7483,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 Z306 7),Z4291,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u93 Z1067 93),Z5315,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2013 71),Z6728,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2914⟩,⟨⟨Z478,(R Z4652 u112 112),Z478,Z478⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5490 u112 112),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2237,Z6866,Z2237,Z2237⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u93 Z631 93),(R Z4866 u106 106),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5696,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2439,Z7189,Z2439,Z2439⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z899,(R Z5037 u112 112),Z899,Z899⟩,⟨Z1845,Z5855,Z1845,Z1845⟩,⟨(R Z2767 u125 125),Z7615,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4430 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R Z5376 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z2068 102),(R Z6755 u95 95),(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u121 Z2951 121)⟩,⟨⟨Z525,Z4710,Z525,Z525⟩,⟨(R Z1365 u28 28),Z5595,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2253,Z6933,Z2253,Z2253⟩,(R u126 Z3303 126)⟩,⟨⟨Z683,Z4893,Z683,Z683⟩,⟨(R u65 Z1692 65),(R Z5759 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u46 Z2469 46),(R Z7249 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3963,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z942 u20 20),(R Z5212 u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1903 102),Z6002,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2830,(R Z7749 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z365 71),Z4502,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1209 84),(R Z5401 u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u46 Z2137 46),Z6790,(R u46 Z2137 46),(R u46 Z2137 46)⟩,(R u57 Z3021 57)⟩,⟨⟨Z551,(R Z4777 u112 112),Z551,Z551⟩,⟨Z1426,Z5640,Z1426,Z1426⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z7043 u28 28),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,Z3353⟩,⟨⟨(R u71 Z736 71),Z4946,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1744 102),(R Z5776 u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2550 121),Z7280,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z796,Z4986,Z796,Z796⟩,⟨Z1803,Z5806,Z1803,Z1803⟩,⟨Z2656,(R Z7449 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4102,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5277,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1981 7),Z6638,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2872,Z7812,Z2872,Z2872⟩⟩,⟨⟨Z450,Z4610,Z450,Z450⟩,⟨(R u121 Z1265 121),(R Z5470 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2213,(R Z6848 u95 95),Z2213,Z2213⟩,(R u52 Z3079 52)⟩,⟨⟨Z589,Z4840,Z589,Z589⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5682,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7133 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z847 65),(R Z5015 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1827,(R Z5840 u112 112),Z1827,Z1827⟩,⟨(R u52 Z2678 52),(R (R Z7588 u28 28) u95 95),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u71 Z319 71),Z4310,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5342 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),Z6735,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z2926 u116 116)⟩,⟨⟨(R Z488 u106 106),(R Z4666 u112 112),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R Z1336 u94 94),Z5496,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2241,Z6874,Z2241,Z2241⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z638,Z4871,Z638,Z638⟩,⟨Z1650,Z5701,Z1650,Z1650⟩,⟨Z2444,Z7195,Z2444,Z2444⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z904 84),(R Z5041 u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1859,Z5860,Z1859,Z1859⟩,⟨(R u126 Z2803 126),Z7631,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4462,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R Z5380 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2081 u112 112),Z6760,(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u121 Z2956 121)⟩,⟨⟨Z532,Z4739,Z532,Z532⟩,⟨Z1377,(R (R Z5610 u106 106) u112 112),Z1377,Z1377⟩,⟨Z2257,Z6964,Z2257,Z2257⟩,Z3318⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4922,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1700 65),(R Z5764 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),(R Z7254 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3614⟩⟩,⟨⟨⟨Z163,Z3990,Z163,Z163⟩,⟨(R u84 Z950 84),Z5221,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1914,Z6110,Z1914,Z1914⟩,⟨Z2840,(R Z7759 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z370 71),(R Z4558 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1215 84),Z5405,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u46 Z2147 46),(R Z6808 u28 28),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u57 Z3031 57)⟩,⟨⟨Z561,(R Z4792 u112 112),Z561,Z561⟩,⟨Z1430,(R Z5664 u106 106),Z1430,Z1430⟩,⟨Z2295,Z7048,Z2295,Z2295⟩,Z3375⟩,⟨⟨(R u71 Z749 71),Z4951,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1757 102),(R Z5780 u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u52 Z2564 52),Z7303,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z807 u112 112),Z4993,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1814,(R Z5817 u112 112),Z1814,Z1814⟩,⟨(R Z2661 u116 116),Z7461,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u102 Z286 102),Z4254,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1023,Z5289,Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z6716,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2876,Z7824,Z2876,Z2876⟩⟩,⟨⟨Z459,(R Z4622 u112 112),Z459,Z459⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5474 u112 112),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2222,Z6856,Z2222,Z2222⟩,(R Z3118 u116 116)⟩,⟨⟨Z594,Z4848,Z594,Z594⟩,⟨Z1560,(R Z5688 u112 112),Z1560,Z1560⟩,⟨Z2404,Z7152,Z2404,Z2404⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3833,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z869,(R Z5019 u106 106),Z869,Z869⟩,⟨Z1831,(R Z5844 u112 112),Z1831,Z1831⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7593 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4334,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1108,(R Z5356 u112 112),Z1108,Z1108⟩,⟨Z2035,Z6741,Z2035,Z2035⟩,(R Z2930 u116 116)⟩,⟨⟨(R Z492 u106 106),Z4681,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R Z1340 u94 94),Z5507,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2245,Z6882,Z2245,Z2245⟩,(R Z3258 u125 125)⟩,⟨⟨Z652,Z4880,Z652,Z652⟩,⟨(R (R Z1654 u94 94) u95 95),Z5705,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R Z2450 u112 112),(R Z7217 u28 28),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z909,Z5046,Z909,Z909⟩,⟨(R Z1869 u116 116),Z5868,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7714,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4485 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),Z5389,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),Z6782,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2963 121)⟩,⟨⟨Z541,(R Z4744 u112 112),Z541,Z541⟩,⟨Z1391,(R Z5615 u106 106),Z1391,Z1391⟩,⟨Z2261,Z7009,Z2261,Z2261⟩,Z3326⟩,⟨⟨(R u7 Z710 7),(R Z4930 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,(R (R Z5768 u106 106) u112 112),Z1706,Z1706⟩,⟨(R u57 Z2525 57),(R Z7264 u95 95),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3619⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4014,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z997 84),Z5253,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1954 102),(R Z6198 u95 95),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2854,(R Z7777 u95 95),Z2854,Z2854⟩⟩,⟨⟨(R u1 Z402 1),(R Z4566 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1221 84),(R Z5447 u112 112),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2160 u58 58),Z6814,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u121 Z3045 121)⟩,⟨⟨(R Z571 u28 28),Z4798,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u84 Z1434 84),(R Z5668 u106 106),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2321 u61 61),Z7069,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3386⟩,⟨⟨Z771,(R Z4959 u112 112),Z771,Z771⟩,⟨Z1770,(R Z5786 u106 106),Z1770,Z1770⟩,⟨(R Z2607 u116 116),Z7407,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3803,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z4997,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1819,(R Z5821 u112 112),Z1819,Z1819⟩,⟨Z2665,Z7470,Z2665,Z2665⟩⟩,⟨⟨(R u102 Z291 102),Z4278,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1054 93),(R Z5295 u112 112),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1997 7),Z6724,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u52 Z2897 52)⟩,⟨⟨Z467,Z4642,Z467,Z467⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5482,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2232,Z6862,Z2232,Z2232⟩,(R Z3123 u116 116)⟩,⟨⟨Z598,(R Z4862 u106 106),Z598,Z598⟩,⟨(R Z1579 u29 29),(R Z5692 u112 112),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2420,Z7157,Z2420,Z2420⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3841,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z891 84),(R Z5029 u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u52 Z1835 52),(R Z5849 u112 112),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2758,(R Z7604 u95 95),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z329 71),Z4358,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1127 u94 94),Z5361,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2053 u38 38),Z6745,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u57 Z2946 57)⟩,⟨⟨Z515,Z4690,Z515,Z515⟩,⟨Z1358,(R Z5591 u112 112),Z1358,Z1358⟩,⟨Z2249,(R Z6907 u28 28),Z2249,Z2249⟩,(R u126 Z3291 126)⟩,⟨⟨Z663,(R Z4887 u112 112),Z663,Z663⟩,⟨(R u1 Z1663 1),(R (R Z5754 u106 106) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2458 46),Z7224,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3884,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z5055,Z928,Z928⟩,⟨(R u102 Z1898 102),Z5978,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z7737 u28 28) u95 95),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4490,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1196,(R Z5397 u112 112),Z1196,Z1196⟩,⟨(R u121 Z2125 121),Z6786,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z546,Z4749,Z546,Z546⟩,⟨(R u84 Z1422 84),(R Z5632 u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2278,Z7031,Z2278,Z2278⟩,Z3339⟩,⟨⟨(R u7 Z722 7),Z4940,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1734 u38 38),(R (R Z5772 u106 106) u112 112),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2542 121),Z7274,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3642⟩⟩,⟨⟨⟨Z189,Z4038,Z189,Z189⟩,⟨(R u84 Z1002 84),(R Z5269 u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1963 102),(R Z6314 u95 95),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2858,(R Z7787 u95 95),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z422 65),(R Z4574 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1225 84),Z5451,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2196,Z6832,Z2196,Z2196⟩,(R u121 Z3055 121)⟩,⟨⟨Z576,Z4811,Z576,Z576⟩,⟨(R u84 Z1438 84),Z5672,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7078,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3422⟩,⟨⟨Z777,Z4963,Z777,Z777⟩,⟨Z1788,Z5791,Z1788,Z1788⟩,⟨(R Z2612 u116 116),Z7416,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3759,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z787,Z4983,Z787,Z787⟩,⟨Z1794,(R Z5799 u112 112),Z1794,Z1794⟩,⟨Z2632,(R (R Z7444 u28 28) u95 95),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4094 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1013 84),(R Z5274 u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6554 u28 28),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2864,Z7799,Z2864,Z2864⟩⟩,⟨⟨Z436,(R Z4594 u112 112),Z436,Z436⟩,⟨Z1235,(R Z5467 u106 106),Z1235,Z1235⟩,⟨Z2207,(R Z6843 u28 28),Z2207,Z2207⟩,(R u121 Z3060 121)⟩,⟨⟨Z586,Z4836,Z586,Z586⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z5679,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7104,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3818,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R Z5012 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 Z1824 52),Z5836,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2672 52),Z7485,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u7 Z316 7),Z4294,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1072,(R Z5320 u112 112),Z1072,Z1072⟩,⟨(R u71 Z2016 71),Z6731,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2920⟩,⟨⟨Z480,(R Z4654 u112 112),Z480,Z480⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5491 u112 112),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2238,Z6868,Z2238,Z2238⟩,Z3211⟩,⟨⟨Z632,(R Z4867 u106 106),Z632,Z632⟩,⟨(R (R Z1630 u30 30) u64 64),Z5697,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2440,Z7191,Z2440,Z2440⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z901 84),(R Z5038 u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1846,Z5856,Z1846,Z1846⟩,⟨(R Z2769 u125 125),Z7623,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z334,Z4434,Z334,Z334⟩,⟨(R u7 Z1146 7),(R Z5377 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z2069 102),Z6756,(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u121 Z2952 121)⟩,⟨⟨Z526,Z4726,Z526,Z526⟩,⟨(R Z1366 u28 28),Z5596,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2254,Z6939,Z2254,Z2254⟩,(R u126 Z3305 126)⟩,⟨⟨Z689,Z4902,Z689,Z689⟩,⟨(R u65 Z1694 65),(R (R Z5761 u106 106) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2479 u64 64),(R Z7250 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3967,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,Z5214,Z943,Z943⟩,⟨(R u102 Z1905 102),Z6014,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2834,(R Z7750 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z367 71),Z4506,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1210,(R Z5402 u112 112),Z1210,Z1210⟩,⟨Z2138,Z6798,Z2138,Z2138⟩,(R u57 Z3022 57)⟩,⟨⟨Z553,Z4781,Z553,Z553⟩,⟨Z1427,Z5642,Z1427,Z1427⟩,⟨(R Z2292 u106 106),Z7045,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3357⟩,⟨⟨(R u71 Z740 71),Z4947,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1750 102),(R Z5777 u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u121 Z2551 121),Z7283,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3764,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z798,Z4988,Z798,Z798⟩,⟨Z1805,Z5808,Z1805,Z1805⟩,⟨Z2658,(R Z7450 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z247,Z4111,Z247,Z247⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5278 u112 112),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1984 7),Z6658,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2873,Z7814,Z2873,Z2873⟩⟩,⟨⟨Z452,Z4614,Z452,Z452⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5471 u106 106),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2217,(R Z6849 u95 95),Z2217,Z2217⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z591,(R Z4842 u112 112),Z591,Z591⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),Z5684,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z7138 u95 95),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3470⟩⟩,⟨⟨⟨Z35,Z3827,Z35,Z35⟩,⟨(R u65 Z849 65),(R Z5016 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 Z1828 52),(R Z5841 u112 112),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2680 52),(R Z7589 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 Z320 71),Z4318,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5346,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R Z6738 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z2927 u116 116)⟩,⟨⟨(R Z489 u106 106),(R Z4670 u112 112),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R Z1337 u94 94),Z5498,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2242,Z6875,Z2242,Z2242⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u93 Z641 93),Z4873,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1651,Z5702,Z1651,Z1651⟩,⟨Z2446,Z7198,Z2446,Z2446⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z905 84),Z5042,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1865 u116 116),Z5861,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7693 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4474 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R Z5381 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z6761,Z2083,Z2083⟩,(R u121 Z2957 121)⟩,⟨⟨Z535,(R Z4741 u106 106),Z535,Z535⟩,⟨(R Z1388 u95 95),(R Z5611 u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2258,Z6985,Z2258,Z2258⟩,Z3319⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4925,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1701 65),(R Z5765 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2516 57),(R Z7258 u95 95),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3615⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3998,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z952 84),Z5235,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1923,(R Z6134 u95 95),Z1923,Z1923⟩,⟨Z2848,(R Z7763 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z386,(R (R Z4562 u106 106) u112 112),Z386,Z386⟩,⟨Z1217,Z5407,Z1217,Z1217⟩,⟨(R u46 Z2149 46),Z6810,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u57 Z3032 57)⟩,⟨⟨Z564,Z4793,Z564,Z564⟩,⟨(R u84 Z1431 84),(R (R Z5665 u106 106) u112 112),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 Z2296 46),Z7049,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3382⟩,⟨⟨Z758,Z4954,Z758,Z758⟩,⟨(R Z1762 u106 106),(R Z5782 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 Z2576 52),Z7392,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z808 u112 112),Z4994,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1815,(R Z5818 u112 112),Z1815,Z1815⟩,⟨(R Z2662 u116 116),Z7463,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z287,Z4262,Z287,Z287⟩,⟨(R Z1044 u29 29),(R Z5292 u112 112),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1993 7),Z6718,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2877,Z7827,Z2877,Z2877⟩⟩,⟨⟨Z461,(R Z4623 u112 112),Z461,Z461⟩,⟨(R u121 Z1276 121),Z5478,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2223,Z6857,Z2223,Z2223⟩,(R Z3119 u116 116)⟩,⟨⟨Z595,(R Z4859 u106 106),Z595,Z595⟩,⟨Z1562,(R Z5689 u112 112),Z1562,Z1562⟩,⟨Z2407,Z7153,Z2407,Z2407⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3835,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z882,(R Z5020 u106 106),Z882,Z882⟩,⟨(R u52 Z1832 52),(R Z5846 u112 112),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7594 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4342 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1114,Z5357,Z1114,Z1114⟩,⟨Z2036,Z6742,Z2036,Z2036⟩,(R u57 Z2939 57)⟩,⟨⟨Z493,Z4682,Z493,Z493⟩,⟨Z1341,(R Z5588 u106 106),Z1341,Z1341⟩,⟨Z2246,Z6884,Z2246,Z2246⟩,(R (R Z3259 u95 95) u125 125)⟩,⟨⟨Z653,(R Z4883 u112 112),Z653,Z653⟩,⟨(R (R Z1655 u94 94) u95 95),Z5706,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R Z2451 u112 112),(R Z7218 u95 95),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3563⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨Z910,Z5047,Z910,Z910⟩,⟨(R Z1870 u116 116),Z5869,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u126 Z2813 126),Z7727,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4486 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),(R Z5390 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2097 57),(R Z6783 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z543,Z4745,Z543,Z543⟩,⟨(R Z1392 u95 95),Z5619,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2262,Z7016,Z2262,Z2262⟩,Z3333⟩,⟨⟨(R u7 Z713 7),Z4931,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,(R (R Z5769 u106 106) u112 112),Z1712,Z1712⟩,⟨(R u121 Z2535 121),Z7265,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4022 u112 112),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z998 84),Z5256,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1957 102),Z6206,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2855,(R Z7778 u95 95),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z415 65),(R Z4567 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1222,Z5448,Z1222,Z1222⟩,⟨Z2189,Z6815,Z2189,Z2189⟩,(R u121 Z3046 121)⟩,⟨⟨Z573,(R Z4806 u112 112),Z573,Z573⟩,⟨(R u84 Z1435 84),(R Z5669 u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2336,(R Z7072 u28 28),Z2336,Z2336⟩,Z3388⟩,⟨⟨Z774,Z4960,Z774,Z774⟩,⟨Z1773,(R Z5787 u106 106),Z1773,Z1773⟩,⟨(R Z2608 u116 116),Z7412,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3805,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z819 1),Z4998,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1820,(R Z5822 u112 112),Z1820,Z1820⟩,⟨(R u52 Z2667 52),Z7471,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4286 u112 112),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1058 93),(R Z5296 u112 112),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2007 71),Z6725,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z469,(R Z4649 u112 112),Z469,Z469⟩,⟨Z1288,Z5485,Z1288,Z1288⟩,⟨Z2233,Z6863,Z2233,Z2233⟩,(R u126 Z3200 126)⟩,⟨⟨Z599,(R Z4863 u106 106),Z599,Z599⟩,⟨Z1606,Z5693,Z1606,Z1606⟩,⟨Z2423,Z7163,Z2423,Z2423⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z892 84),Z5033,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1836,(R Z5851 u112 112),Z1836,Z1836⟩,⟨Z2761,Z7605,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z330 71),Z4362,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1128 u94 94),Z5362,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u102 Z2057 102),Z6749,(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R u57 Z2947 57)⟩,⟨⟨Z519,Z4698,Z519,Z519⟩,⟨(R Z1362 u28 28),Z5592,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2250,Z6910,Z2250,Z2250⟩,(R u126 Z3292 126)⟩,⟨⟨(R u46 Z665 46),(R Z4888 u112 112),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u1 Z1666 1),(R Z5755 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,(R Z7228 u28 28),Z2461,Z2461⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3885,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z938 u20 20),(R Z5198 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1899 102),(R Z5990 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2825,(R (R Z7738 u28 28) u95 95),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z362 71),Z4491,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1197,(R Z5398 u112 112),Z1197,Z1197⟩,⟨(R u121 Z2126 121),Z6787,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3018⟩,⟨⟨Z547,Z4750,Z547,Z547⟩,⟨Z1423,(R Z5636 u112 112),Z1423,Z1423⟩,⟨Z2288,Z7037,Z2288,Z2288⟩,Z3341⟩,⟨⟨(R u7 Z723 7),(R Z4942 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1735 u38 38),(R (R Z5773 u106 106) u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2544 121),Z7275,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4042,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1004 84),(R (R Z5270 u106 106) u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1966 102),Z6350,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2859,(R Z7791 u95 95),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z424 65),(R Z4576 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1226 84),Z5452,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2198,Z6835,Z2198,Z2198⟩,(R u121 Z3056 121)⟩,⟨⟨Z582,Z4826,Z582,Z582⟩,⟨Z1439,(R Z5673 u112 112),Z1439,Z1439⟩,⟨(R (R Z2345 u110 110) u125 125),Z7079,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3424⟩,⟨⟨Z779,Z4965,Z779,Z779⟩,⟨Z1790,Z5793,Z1790,Z1790⟩,⟨Z2613,Z7418,Z2613,Z2613⟩,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z790,(R Z4984 u112 112),Z790,Z790⟩,⟨Z1797,(R Z5800 u112 112),Z1797,Z1797⟩,⟨Z2651,(R Z7445 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4098,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1017 84),(R Z5275 u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6558 u28 28),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2868,Z7802,Z2868,Z2868⟩⟩,⟨⟨Z440,Z4598,Z440,Z440⟩,⟨(R u57 Z1239 57),(R Z5468 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,(R Z6844 u28 28),Z2210,Z2210⟩,Z3069⟩,⟨⟨Z587,Z4837,Z587,Z587⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R Z5680 u112 112),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7114,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R Z5013 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1825,(R Z5838 u112 112),Z1825,Z1825⟩,⟨(R u52 Z2674 52),(R Z7528 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u7 Z317 7),Z4302,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,Z5321,Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z6732,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2924⟩,⟨⟨Z483,(R Z4658 u112 112),Z483,Z483⟩,⟨Z1322,(R Z5492 u112 112),Z1322,Z1322⟩,⟨Z2239,Z6869,Z2239,Z2239⟩,Z3231⟩,⟨⟨(R u93 Z635 93),Z4868,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5699,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2441,(R Z7192 u28 28),Z2441,Z2441⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z902 84),(R Z5039 u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1855,Z5857,Z1855,Z1855⟩,⟨(R Z2770 u125 125),Z7624,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4442 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5378 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z2072 102),Z6757,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u121 Z2953 121)⟩,⟨⟨Z529,Z4730,Z529,Z529⟩,⟨Z1370,Z5597,Z1370,Z1370⟩,⟨Z2255,Z6942,Z2255,Z2255⟩,(R Z3315 u112 112)⟩,⟨⟨(R Z700 u110 110),Z4903,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1695 65),(R Z5762 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,(R Z7252 u28 28),Z2507,Z2507⟩,Z3609⟩⟩,⟨⟨⟨Z141,Z3974,Z141,Z141⟩,⟨(R u84 Z947 84),(R Z5215 u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1909,Z6074,Z1909,Z1909⟩,⟨Z2836,(R Z7751 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z368 71),Z4510,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1212,Z5403,Z1212,Z1212⟩,⟨(R u46 Z2141 46),Z6799,(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u57 Z3029 57)⟩,⟨⟨Z555,Z4783,Z555,Z555⟩,⟨(R u84 Z1428 84),Z5644,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2293 u112 112),Z7046,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3372⟩,⟨⟨(R u71 Z742 71),Z4948,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1751 102),(R Z5778 u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2556,Z7284,Z2556,Z2556⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z801,Z4990,Z801,Z801⟩,⟨Z1808,Z5810,Z1808,Z1808⟩,⟨Z2659,(R Z7454 u95 95),Z2659,Z2659⟩⟩,⟨⟨Z268,(R Z4214 u106 106),Z268,Z268⟩,⟨(R (R u84 Z1021 84) u116 116),Z5284,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1987 7),Z6690,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2874,Z7819,Z2874,Z2874⟩⟩,⟨⟨Z453,Z4618,Z453,Z453⟩,⟨(R u121 Z1270 121),(R Z5472 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,(R Z6852 u95 95),Z2220,Z2220⟩,Z3107⟩,⟨⟨Z592,Z4844,Z592,Z592⟩,⟨Z1558,Z5686,Z1558,Z1558⟩,⟨Z2401,(R Z7141 u95 95),Z2401,Z2401⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R Z5017 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,(R Z5842 u112 112),Z1829,Z1829⟩,⟨(R u52 Z2683 52),(R Z7590 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u71 Z321 71),Z4322,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5347,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R Z6739 u95 95),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2928⟩,⟨⟨(R Z490 u106 106),Z4674,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1338,Z5500,Z1338,Z1338⟩,⟨Z2243,Z6878,Z2243,Z2243⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u93 Z644 93),Z4874,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1652,Z5703,Z1652,Z1652⟩,⟨(R Z2448 u112 112),Z7199,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z906 84),Z5043,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1867 u116 116),Z5866,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u126 Z2807 126),(R Z7701 u95 95),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4478,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),Z5382,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),Z6772,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2961 121)⟩,⟨⟨Z538,Z4742,Z538,Z538⟩,⟨(R Z1389 u95 95),(R Z5612 u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2259,(R Z6994 u28 28),Z2259,Z2259⟩,Z3321⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4927 u106 106),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),(R Z5766 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),(R Z7261 u95 95),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3616⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4002,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z958,(R Z5248 u106 106),Z958,Z958⟩,⟨(R u102 Z1951 102),Z6174,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2852,(R Z7765 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4564 u106 106) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1219 84),Z5409,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2151,Z6811,Z2151,Z2151⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z569 u28 28),Z4794,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1432,(R Z5666 u106 106),Z1432,Z1432⟩,⟨(R u46 Z2300 46),Z7050,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3384⟩,⟨⟨Z764,(R Z4956 u106 106),Z764,Z764⟩,⟨Z1765,(R Z5783 u106 106),Z1765,Z1765⟩,⟨(R (R Z2585 u54 54) u58 58),Z7398,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z809 u112 112),(R Z4995 u112 112),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1817,(R Z5819 u112 112),Z1817,Z1817⟩,⟨(R Z2663 u116 116),Z7464,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u102 Z288 102),Z4266,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u93 Z1051 93),(R Z5293 u112 112),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1995 7),Z6720,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2878,Z7831,Z2878,Z2878⟩⟩,⟨⟨Z462,(R Z4624 u112 112),Z462,Z462⟩,⟨(R u121 Z1277 121),Z5480,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2228,Z6858,Z2228,Z2228⟩,Z3120⟩,⟨⟨Z596,(R Z4860 u106 106),Z596,Z596⟩,⟨Z1563,(R Z5690 u112 112),Z1563,Z1563⟩,⟨Z2413,Z7154,Z2413,Z2413⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3837,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z887 u20 20),(R Z5022 u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1833,(R Z5847 u112 112),Z1833,Z1833⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7601 u95 95),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4346,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1124 u94 94),Z5358,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2047,Z6743,Z2047,Z2047⟩,(R u57 Z2941 57)⟩,⟨⟨Z503,Z4683,Z503,Z503⟩,⟨Z1352,Z5589,Z1352,Z1352⟩,⟨Z2247,Z6894,Z2247,Z2247⟩,(R (R Z3260 u95 95) u125 125)⟩,⟨⟨Z654,(R Z4884 u112 112),Z654,Z654⟩,⟨(R (R Z1656 u94 94) u95 95),Z5707,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R Z2452 u112 112),Z7220,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3882,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z915,Z5048,Z915,Z915⟩,⟨Z1871,Z5958,Z1871,Z1871⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7729,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4488 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,Z5394,Z1182,Z1182⟩,⟨(R u121 Z2121 121),(R Z6784 u95 95),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z544,Z4746,Z544,Z544⟩,⟨(R Z1393 u95 95),(R Z5625 u112 112),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2276,Z7018,Z2276,Z2276⟩,Z3335⟩,⟨⟨(R u7 Z714 7),Z4933,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1720,(R (R Z5770 u106 106) u112 112),Z1720,Z1720⟩,⟨(R u121 Z2538 121),Z7269,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4026,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z999 84),Z5257,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1960 102),Z6210,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2856,(R Z7779 u95 95),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z418 65),(R Z4568 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1223,Z5449,Z1223,Z1223⟩,⟨Z2190,Z6822,Z2190,Z2190⟩,(R u121 Z3047 121)⟩,⟨⟨Z574,Z4807,Z574,Z574⟩,⟨Z1436,(R Z5670 u106 106),Z1436,Z1436⟩,⟨Z2339,(R Z7073 u95 95),Z2339,Z2339⟩,Z3413⟩,⟨⟨Z775,Z4961,Z775,Z775⟩,⟨Z1782,(R Z5788 u106 106),Z1782,Z1782⟩,⟨(R Z2610 u116 116),(R Z7413 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3806,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),Z4999,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1821 52),Z5825,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2668 52),Z7475,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4288 u112 112),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u93 Z1060 93),(R Z5297 u112 112),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2010 71),Z6726,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2912⟩,⟨⟨Z472,(R Z4650 u112 112),Z472,Z472⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5488 u112 112),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2234,Z6864,Z2234,Z2234⟩,(R u126 Z3201 126)⟩,⟨⟨(R u93 Z628 93),(R Z4864 u106 106),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1614,Z5694,Z1614,Z1614⟩,⟨Z2425,Z7167,Z2425,Z2425⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z894 84),Z5035,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u52 Z1837 52),(R Z5852 u112 112),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2764,Z7613,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z331 71),Z4366,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R Z5374 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z2059 102),Z6751,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z522,Z4702,Z522,Z522⟩,⟨(R Z1363 u28 28),Z5593,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2251,Z6913,Z2251,Z2251⟩,(R u126 Z3294 126)⟩,⟨⟨Z679,Z4889,Z679,Z679⟩,⟨(R u1 Z1672 1),(R Z5756 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,Z7244,Z2463,Z2463⟩,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3886,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z940 u20 20),(R Z5201 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1900 102),(R Z5994 u95 95),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2826,(R Z7741 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z363 71),Z4494,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),(R Z5399 u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2128 121),Z6788,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3019 57)⟩,⟨⟨Z548,Z4768,Z548,Z548⟩,⟨Z1424,(R Z5637 u112 112),Z1424,Z1424⟩,⟨(R (R Z2289 u106 106) u112 112),Z7038,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,Z3351⟩,⟨⟨(R u7 Z725 7),Z4944,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u102 Z1739 102),(R Z5774 u106 106),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2547 121),Z7277,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4046,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5271 u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1969 102),Z6422,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2860,(R Z7793 u95 95),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z427 65),(R Z4578 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1227 84),Z5453,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2200,(R (R Z6839 u28 28) u95 95),Z2200,Z2200⟩,(R u121 Z3057 121)⟩,⟨⟨Z583,Z4829,Z583,Z583⟩,⟨(R u84 Z1440 84),Z5674,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7097 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3425⟩,⟨⟨Z780,Z4979,Z780,Z780⟩,⟨Z1791,(R Z5796 u112 112),Z1791,Z1791⟩,⟨(R u52 Z2619 52),Z7419,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29273 ok29273)
