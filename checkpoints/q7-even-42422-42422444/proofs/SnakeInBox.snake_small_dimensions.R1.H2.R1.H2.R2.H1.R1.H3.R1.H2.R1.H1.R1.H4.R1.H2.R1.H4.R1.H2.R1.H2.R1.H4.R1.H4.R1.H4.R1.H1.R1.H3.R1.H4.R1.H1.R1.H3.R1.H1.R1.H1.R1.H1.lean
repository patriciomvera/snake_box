import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s36815 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440973) (lf 57349) (lf 57349)) (node (lf 12013854883) (lf 119858847760436) (lf 12013854883) (lf 12013854883)) (node (lf 97926090784102505085681668) (lf 1103486373450989606) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608643239) (lf 7453277330577507614758) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 352267) (lf 112159246352395) (lf 352267) (lf 352267)) (node (lf 129205167038635) (lf 112163071557696) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 666607515399782408) (lf 1679437) (lf 1679437)) (node (lf 62129856929839) (lf 7969885260326791331908) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 46732801187861) (lf 14228217940) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080969475564880044) (lf 131955623329876) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5839167571) (lf 6493920523659648335884) (lf 5839167571) (lf 5839167571)) (lf 7986798647)) (node (node (lf 8043618172539944263818) (lf 10469802012) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911211163) (lf 1103478675124649996) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 8560027923010472411158) (lf 52232909840411) (lf 52232909840411)) (lf 3375389))) (node (node (node (lf 1597573) (lf 3211609) (lf 1597573) (lf 1597573)) (node (lf 98967590576290) (lf 12214403126) (lf 98967590576290) (lf 98967590576290)) (node (lf 98531217821732469624815622) (lf 1103496269726875696) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498697) (lf 7969885243834116915238) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 774704907278172292) (lf 98965106786356) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1351106279510409228) (lf 12885884992) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121510062301381) (lf 7231871349203642138632) (lf 121510062301381) (lf 121510062301381)) (lf 16175194287)) (node (node (lf 117110136348821) (lf 15436144742) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824083) (lf 1080981566367072342) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369477) (lf 7231844329804901122060) (lf 48933972369477) (lf 48933972369477)) (lf 15973728446)) (node (node (lf 88521223348365) (lf 864785694508711980) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405471) (lf 1103486372243030036) (lf 106115691405471) (lf 106115691405471)) (node (lf 999919527894007962) (lf 738675005042491418) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195179))) (node (node (node (lf 4630585349) (lf 3424613) (lf 4630585349) (lf 4630585349)) (node (lf 3825524773) (lf 12214796342) (lf 3825524773) (lf 3825524773)) (node (lf 48933703852103) (lf 1103492972534120516) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121032777) (lf 936845484885475376) (lf 8121032777) (lf 8121032777))) (node (node (lf 1302663) (lf 12214951990) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 819272) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 8781442887394336833544) (lf 6376005711) (lf 6376005711)) (lf 132507192074449)) (node (node (lf 7896026205551422750854) (lf 131948912345099) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772698647) (lf 1080990361923141732) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 7969876222341210996748) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227913)) (node (node (lf 4228112407) (lf 119858310889516) (lf 4228112407) (lf 4228112407)) (node (lf 35738356228129) (lf 1103490770423824406) (lf 35738356228129) (lf 35738356228129)) (node (lf 14967070927) (lf 8560081971703559094304) (lf 14967070927) (lf 14967070927)) (lf 3408183))) (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (node (lf 7046897713) (lf 119859250413626) (lf 7046897713) (lf 7046897713)) (node (lf 1663051) (lf 1103500669920936016) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 1044942872669356088) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436219409) (lf 12885426187) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 8855401037858544992332) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 7674737322161552801800) (lf 16040714439) (lf 16040714439)) (lf 811059)) (node (node (lf 118757994430600) (lf 100066027552796) (lf 118757994430600) (lf 118757994430600)) (node (lf 3825655861) (lf 134699301666824) (lf 3825655861) (lf 3825655861)) (node (lf 999917878962176198) (lf 8560036929110215540756) (lf 999917878962176198) (lf 999917878962176198)) (lf 3195157)) (node (node (lf 10625612834976808796176) (lf 918833285130944564) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161584323) (lf 1103509462792863776) (lf 14161584323) (lf 14161584323)) (node (lf 1053968771877191842) (lf 891802890870915108) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3178821)))) (node (node (node (node (lf 155655) (lf 3211601) (lf 155655) (lf 155655)) (node (lf 8338730055520019054755) (lf 131953475846196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115943860034904068) (lf 1103500667102363686) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143526599) (lf 855775192826708006) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1400971) (lf 10470121500) (lf 1400971) (lf 1400971)) (node (lf 6862972516324592599178) (lf 116561118134336) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 7969669054559328321544) (lf 44535388872717) (lf 44535388872717)) (node (lf 110620845065368920025317422) (lf 8560226106682844512324) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10537312403) (lf 14362435670) (lf 10537312403) (lf 10537312403)) (node (lf 3691421747) (lf 1053958869091172436) (lf 3691421747) (lf 3691421747)) (node (lf 6107586579) (lf 7305577262904345001996) (lf 6107586579) (lf 6107586579)) (lf 8121032761)) (node (node (lf 18143888236565) (lf 10469965852) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155389082) (lf 1103492968776024076) (lf 104466155389082) (lf 104466155389082)) (node (lf 1558295504352788506) (lf 8560081966206000955414) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211553))) (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 98967590576260) (lf 7896161326730020814902) (lf 98967590576260) (lf 98967590576260)) (node (lf 127007486173379) (lf 134703328297016) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500755017) (lf 8560262118987189125158) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 139275) (lf 12080701492) (lf 139275) (lf 139275)) (node (lf 95119232770189) (lf 1053947873974894656) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 8560036922513145774088) (lf 130306155323533) (lf 130306155323533)) (lf 16040943823)) (node (node (lf 10256632915856606773254) (lf 15704342539) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387139475112869924) (lf 131956025983066) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531272257522515988) (lf 738667308461096972) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 925761)) (node (node (lf 990879889489084564) (lf 7896125292435443646508) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953575607) (lf 1103496267847827476) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 765696602806763546) (lf 14832804045) (lf 14832804045)) (lf 3326251))) (node (node (node (lf 2483200005) (lf 3359079) (lf 2483200005) (lf 2483200005)) (node (lf 3288653833) (lf 1080963974181027894) (lf 3288653833) (lf 3288653833)) (node (lf 48933166964745) (lf 1103509465208782916) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908966) (lf 7969876242132420296752) (lf 1908966) (lf 1908966))) (node (node (lf 1695903) (lf 1080963975456096310) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 983112) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 909801896486043656) (lf 7449731147) (lf 7449731147)) (lf 132507057856689)) (node (node (lf 10805764233) (lf 1080990363735162982) (lf 10805764233) (lf 10805764233)) (node (lf 93696104730989123407855638) (lf 131949449314404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232775720983) (lf 7231817312605183361044) (lf 52232775720983) (lf 52232775720983)) (lf 3195149)) (node (node (lf 10805829783) (lf 131952938975276) (lf 10805829783) (lf 10805829783)) (node (lf 106115691323553) (lf 1103509462121775126) (lf 106115691323553) (lf 106115691323553)) (node (lf 1004422578034032798) (lf 8560172043696106668064) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3391803))) (node (node (node (lf 581639) (lf 3539315) (lf 581639) (lf 581639)) (node (lf 10920940896786177097736) (lf 126456320278586) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 99740291233317385788735498) (lf 1103503968992739416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071986469458493610) (lf 1044943972181000248) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1812127763) (lf 105562176946240) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 131955086458956) (lf 1450033) (lf 1450033)) (node (lf 12396576851988690042896) (lf 7969930263337716285448) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2007251)) (node (node (lf 85232590831888008332066826) (lf 864776898415689756) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639543) (lf 1103492968507588616) (lf 8120639543) (lf 8120639543)) (node (lf 999917328870719638) (lf 855765297222058004) (lf 999917328870719638) (lf 999917328870719638)) (lf 3162391)) (node (node (lf 12953329823) (lf 98962757976116) (lf 12953329823) (lf 12953329823)) (node (lf 15235342531) (lf 134701180715044) (lf 15235342531) (lf 15235342531)) (node (lf 1603338648727339044) (lf 1071946878650089508) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3342661)))) (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 1053941276905127988) (lf 29140078338083) (lf 29140078338083)) (node (lf 954875284410613892) (lf 1103489672254357546) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1071984270166999238) (lf 936839987327336486) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 80999653353768227677749252) (lf 11543863340) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633913991695749628042) (lf 8486466149786613104704) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724082885) (lf 6125057697579801018376) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192090855) (lf 7969930297422576746566) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10537312389) (lf 14630871130) (lf 10537312389) (lf 10537312389)) (node (lf 12282405043) (lf 14362116182) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 8191020978444014092300) (lf 14295916691) (lf 14295916691)) (lf 2007277)) (node (node (lf 10477894764999764770828) (lf 98967589650476) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 35738356244535) (lf 1103509461450686476) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066955) (lf 1044917583901818902) (lf 122610245066955) (lf 122610245066955)) (lf 3211559))) (node (node (node (lf 1335443) (lf 3162463) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 963870382527004726) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035941177349128326) (lf 134704670638136) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454227529) (lf 8560081977201117233194) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 647185) (lf 1080962874132037643) (lf 647185) (lf 647185)) (node (lf 130304007577741) (lf 116554944118856) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 7969759126551875895304) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8855513644349823500462)) (node (node (lf 84023517546408279781031942) (lf 16107044875) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 99517816152213) (lf 16107044964) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 8560054939110678544396) (lf 117112149942421) (lf 117112149942421)) (lf 3260675)) (node (node (lf 1302559) (lf 7896161321232462676012) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 1103512760522489876) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826911) (lf 909811792090693658) (lf 1826911) (lf 1826911)) (lf 3309873))) (node (node (node (lf 11074084997) (lf 3391851) (lf 11074084997) (lf 11074084997)) (node (lf 7046750217) (lf 963872580610621498) (lf 7046750217) (lf 7046750217)) (node (lf 44535120437257) (lf 1103500669249847366) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076604459) (lf 8560262124484747264048) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731789) (lf 102261292744715) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 8053882952) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 1044909887320424456) (lf 14027448523) (lf 14027448523)) (lf 1085498367919587504)) (node (node (lf 14563942549) (lf 6641602571436743295004) (lf 14563942549) (lf 14563942549)) (node (lf 100617327796375) (lf 1103463281693196296) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 7231844334202947633172) (lf 65426780905495) (lf 65426780905495)) (lf 3326221)) (node (node (lf 12819095707) (lf 100067638165556) (lf 12819095707) (lf 12819095707)) (node (lf 106115624206496) (lf 1103489671180615706) (lf 106115624206496) (lf 106115624206496)) (node (lf 7181492323) (lf 765702100364902436) (lf 7181492323) (lf 7181492323)) (lf 3162431))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 102262635266106) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206375243971) (lf 1103512766159634536) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726093) (lf 1044946171204288568) (lf 15906726093) (lf 15906726093))) (node (node (lf 14161191059) (lf 1138760) (lf 14161191059) (lf 14161191059)) (node (lf 7583703085) (lf 1080976068808933452) (lf 7583703085) (lf 7583703085)) (node (lf 12396716465226405969936) (lf 8560289124092278980616) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1728691)) (node (node (lf 102814874558611) (lf 1035913683047874588) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120705081) (lf 1103509461182251016) (lf 8120705081) (lf 8120705081)) (node (lf 66526426882121) (lf 1044916484390191124) (lf 66526426882121) (lf 66526426882121)) (lf 3293463)) (node (node (lf 2617548835) (lf 918833288083767348) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 1103492970386636836) (lf 1613893) (lf 1613893)) (node (lf 65428391796839) (lf 8560226089090658467876) (lf 65428391796839) (lf 65428391796839)) (lf 3260743)))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 837769594302578742) (lf 55528894341157) (lf 55528894341157)) (node (lf 116561924366468) (lf 1103509463463952426) (lf 116561924366468) (lf 116561924366468)) (node (lf 1071983720075411622) (lf 1071947978161717286) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 95118293049477) (lf 819754097288069172) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 12885721152) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849541) (lf 8560027915313891016712) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194343) (lf 8781695123058330501190) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295408773) (lf 119856096542810) (lf 14295408773) (lf 14295408773)) (node (lf 12550856883) (lf 14362280022) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 7231817308207136849932) (lf 14698569923) (lf 14698569923)) (lf 16040845503)) (node (node (lf 88521223397525) (lf 819749698234925100) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732417495893667069982) (lf 1103472078591655956) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 999920078253867210) (lf 7231844337501482516506) (lf 999920078253867210) (lf 999920078253867210)) (lf 3408169))) (node (node (node (lf 1089541) (lf 3342687) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 12214632502) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 1103490773108179006) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258185) (lf 8560181056392919564330) (lf 7047258185) (lf 7047258185))) (node (node (lf 81605370723245044590002182) (lf 864791193341919286) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907596) (lf 117654455763016) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898083468) (lf 7305703361494888349704) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856716849)) (node (node (lf 12282224791) (lf 1138808) (lf 12282224791) (lf 12282224791)) (node (lf 134152566636692) (lf 15436021862) (lf 134152566636692) (lf 134152566636692)) (node (lf 121510330671253) (lf 909804095509299212) (lf 121510330671253) (lf 121510330671253)) (lf 3547567)) (node (node (lf 6375612447) (lf 8486457131592242069548) (lf 6375612447) (lf 6375612447)) (node (lf 12819292335) (lf 1103478675795738646) (lf 12819292335) (lf 12819292335)) (node (lf 12913148743045081579550) (lf 8560262112390119358490) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3473717))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 3825508361) (lf 116560715481146) (lf 3825508361) (lf 3825508361)) (node (lf 57730333810761) (lf 1103496271471706186) (lf 57730333810761) (lf 57730333810761)) (node (lf 13355938164155175485482) (lf 891820483057057848) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 3288473609) (lf 105562176553024) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 128650914381896) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 7674728314962298044424) (lf 13893198023) (lf 13893198023)) (lf 974947)) (node (node (lf 972865490509791368) (lf 98966515908636) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 100617260679318) (lf 1103472077786349576) (lf 100617260679318) (lf 100617260679318)) (node (lf 122610110881943) (lf 8560027921910960783380) (lf 122610110881943) (lf 122610110881943)) (lf 3260687)) (node (node (lf 14966841503) (lf 7527136372163099492404) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 134700912279584) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 792723698129174564) (lf 15504007363) (lf 15504007363)) (lf 3326271))) (node (node (node (lf 9195012228) (lf 3219847) (lf 9195012228) (lf 9195012228)) (node (lf 102816082665643) (lf 954868679756546112) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634004080183119200394) (lf 630578718380752904) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906480301) (lf 1071975465952673848) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013756563) (lf 9329115208) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607919) (lf 981901275053113428) (lf 132504104607919) (lf 132504104607919)) (node (lf 131955422773452) (lf 5903624713299868942348) (lf 131955422773452) (lf 131955422773452)) (lf 8121147495)) (node (node (lf 120409073901723) (lf 954848890963263516) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414164371814629402) (lf 1103469879031496716) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1549304248486494280) (lf 8560226080294565445652) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3244315)) (node (node (lf 11476967587) (lf 117659824472116) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 1103509463061299236) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 765703199876530214) (lf 61029808136231) (lf 61029808136231)) (lf 3195211))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 12080414772) (lf 15235080355) (lf 15235080355)) (node (lf 97926681079912863791333380) (lf 1103489671985922086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777095) (lf 7969786164642314584102) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 614411) (lf 117656804573195) (lf 614411) (lf 614411)) (node (lf 102816082649251) (lf 8855355995265201438784) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388921925) (lf 8559955857719852957704) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076833871) (lf 8560181070686570725444) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10182836931262867980292) (lf 116557293224020) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 131954281685166) (lf 14228062292) (lf 131954281685166) (lf 131954281685166)) (node (lf 6107603027) (lf 666609714423037964) (lf 6107603027) (lf 6107603027)) (lf 7986667575)) (node (node (lf 8043618171440365453450) (lf 126454307012636) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 134699570102284) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224275530) (lf 747680005273993238) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3440925))) (node (node (node (lf 1138823) (lf 3227993) (lf 1138823) (lf 1138823)) (node (lf 94569074278532) (lf 100063611781174) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217821735768226848774) (lf 1103500667773452336) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7047274597) (lf 8560181054193896308774) (lf 7047274597) (lf 7047274597))) (node (node (lf 918820095354028164) (lf 963869285364187188) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 97318390292645) (lf 105561170149440) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 7305658325498614562824) (lf 130306155323589) (lf 130306155323589)) (lf 16040943847)) (node (node (lf 117110136283269) (lf 15435874315) (lf 117110136283269) (lf 117110136283269)) (node (lf 6863008549520194945170) (lf 14630551642) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 46734814781461) (lf 7305631306099873546252) (lf 46734814781461) (lf 46734814781461)) (lf 15973728446)) (node (node (lf 121506840682637) (lf 11543314476) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575611) (lf 1103489670777962516) (lf 12953575611) (lf 12953575611)) (node (lf 14832853205) (lf 6272640667264605274138) (lf 14832853205) (lf 14832853205)) (lf 3244331))) (node (node (node (lf 1409392645) (lf 3457381) (lf 1409392645) (lf 1409392645)) (node (lf 2617548809) (lf 1035927976699265078) (lf 2617548809) (lf 2617548809)) (node (lf 57729796874311) (lf 1103496271069052996) (lf 57729796874311) (lf 57729796874311)) (node (lf 16108036326) (lf 972874282441310256) (lf 16108036326) (lf 16108036326))) (node (node (lf 1433735) (lf 100062269456395) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 15435874376) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 855758700152291336) (lf 7449747535) (lf 7449747535)) (lf 132507192074417)) (node (node (lf 10805764245) (lf 131950724382820) (lf 10805764245) (lf 10805764245)) (node (lf 34638307581975) (lf 126451891093604) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834291348) (lf 8560172032700990390284) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3260681)) (node (node (lf 6375596055) (lf 11543543852) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 1103496267982045206) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070879) (lf 855771894291824672) (lf 14967070879) (lf 14967070879)) (lf 3424567))) (node (node (node (lf 73735) (lf 3391859) (lf 73735) (lf 73735)) (node (lf 7046832137) (lf 8634058113476532584506) (lf 7046832137) (lf 7046832137)) (node (lf 58829979623499) (lf 1103503968455868496) (lf 58829979623499) (lf 58829979623499)) (node (lf 129207851638955) (lf 1071964470836232248) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1204243) (lf 12886040640) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 13691027532) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 7969885227341442498568) (lf 16040845519) (lf 16040845519)) (lf 679987)) (node (node (lf 1269787) (lf 819740902141902876) (lf 1269787) (lf 1269787)) (node (lf 66524279136309) (lf 1103486371437723656) (lf 66524279136309) (lf 66524279136309)) (node (lf 999917878962176150) (lf 792714902036152340) (lf 999917878962176150) (lf 999917878962176150)) (lf 3227925)) (node (node (lf 1297071879269629968) (lf 954862082686779444) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 15235326147) (lf 1103473179177041956) (lf 15235326147) (lf 15235326147)) (node (lf 57731139264581) (lf 909817289648832548) (lf 57731139264581) (lf 57731139264581)) (lf 3195205)))) (node (node (node (node (lf 155659) (lf 3244369) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 12080578612) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 1103509463195516966) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 882796790993584166) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1663115) (lf 85771236081692) (lf 1663115) (lf 1663115)) (node (lf 8633859947400709554314) (lf 954868680830386240) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495239061920104516) (lf 5903651732698609958920) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 13503521126143666798638) (lf 8560262135479863541828) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 12147925139) (lf 117656804851798) (lf 12147925139) (lf 12147925139)) (node (lf 3959857203) (lf 1080980466855444564) (lf 3959857203) (lf 3959857203)) (node (lf 14430150867) (lf 7453151215494289850380) (lf 14430150867) (lf 14430150867)) (lf 8120901689)) (node (node (lf 18143888236557) (lf 1035913683048103964) (lf 18143888236557) (lf 18143888236557)) (node (lf 102816283967642) (lf 1103496267310956556) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610379350219) (lf 882787994900561942) (lf 122610379350219) (lf 122610379350219)) (lf 3244321))) (node (node (node (lf 1204363) (lf 3440987) (lf 1204363) (lf 1204363)) (node (lf 3691372583) (lf 116560447045686) (lf 3691372583) (lf 3691372583)) (node (lf 127008023044291) (lf 134703462531128) (lf 127008023044291) (lf 127008023044291)) (node (lf 8121032807) (lf 8560289140584953397286) (lf 8121032807) (lf 8121032807))) (node (node (lf 139271) (lf 12080734260) (lf 139271) (lf 139271)) (node (lf 130303739125901) (lf 13690830920) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793800333) (lf 8781397851398063046664) (lf 121509793800333) (lf 121509793800333)) (lf 16040943791)) (node (node (lf 10256777031044682629126) (lf 15704612970) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1387139475112869908) (lf 14630715482) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531270608053633044) (lf 8560027917512914272268) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162371)) (node (node (lf 990879889489084556) (lf 918828888695078956) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953575599) (lf 1103500665894404116) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 7969759136447480545306) (lf 14832803997) (lf 14832803997)) (lf 3391789))) (node (node (node (lf 4630683653) (lf 3408231) (lf 4630683653) (lf 4630683653)) (node (lf 7046832167) (lf 7527136375461634375738) (lf 7046832167) (lf 7046832167)) (node (lf 57729259986953) (lf 1103512763743715396) (lf 57729259986953) (lf 57729259986953)) (node (lf 16108036326) (lf 8560172052492199690288) (lf 16108036326) (lf 16108036326))) (node (node (lf 1695919) (lf 100064618807350) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 126450683117640) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 936823494652919816) (lf 6375989319) (lf 6375989319)) (lf 132507057660081)) (node (node (lf 14563942551) (lf 126453166309478) (lf 14563942551) (lf 14563942551)) (node (lf 93696104703966975552176150) (lf 1080990362460094566) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106488855) (lf 7305604288900155785236) (lf 48934106488855) (lf 48934106488855)) (lf 3244301)) (node (node (lf 12819112095) (lf 11543707692) (lf 12819112095) (lf 12819112095)) (node (lf 12953567408) (lf 1103469879971020826) (lf 12953567408) (lf 12953567408)) (node (lf 1859683) (lf 6494001601647080685604) (lf 1859683) (lf 1859683)) (lf 3440955))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (node (lf 10920940896786848186376) (lf 128655343566906) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 120410416455883) (lf 1103509466550960216) (lf 120410416455883) (lf 120410416455883)) (node (lf 1062978719843958954) (lf 1071965570347876408) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10134659219) (lf 116553870278663) (lf 10134659219) (lf 10134659219)) (node (lf 4362477615) (lf 13691191372) (lf 4362477615) (lf 4362477615)) (node (lf 101553901283135817486237712) (lf 8560226073697495678984) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2007219)) (node (node (lf 85232590957989897410068490) (lf 954848888547246108) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362543157) (lf 1103496267042521096) (lf 4362543157) (lf 4362543157)) (node (lf 1777753) (lf 891794094777892884) (lf 1777753) (lf 1777753)) (lf 3211543)) (node (node (lf 12953329821) (lf 1035926877187407924) (lf 12953329821) (lf 12953329821)) (node (lf 14161633475) (lf 1103486373316771876) (lf 14161633475) (lf 14161633475)) (node (lf 1603336999258325028) (lf 8560181053094384680996) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3162439)))) (node (node (node (node (lf 548883) (lf 3375445) (lf 548883) (lf 548883)) (node (lf 3557138469) (lf 1080962874669400116) (lf 3557138469) (lf 3557138469)) (node (lf 112163408068740) (lf 1103490771766001706) (lf 112163408068740) (lf 112163408068740)) (node (lf 1071984270166999206) (lf 972868784883171366) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 81000833945388945089052676) (lf 94567328940076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 963875881427320896) (lf 1417261) (lf 1417261)) (node (lf 121510062301387) (lf 6493992579054663139336) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175194347) (lf 8560226107782356140102) (lf 16175194347) (lf 16175194347))) (node (node (lf 12147990677) (lf 119853479051275) (lf 12147990677) (lf 12147990677)) (node (lf 12550840499) (lf 126458199326806) (lf 12550840499) (lf 12550840499)) (node (lf 14698602707) (lf 8559955859918876213260) (lf 14698602707) (lf 14698602707)) (lf 2007261)) (node (node (lf 1279039888305635348) (lf 810742498980167724) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 34638576148527) (lf 1103512759985618956) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245066907) (lf 7969849206241004863510) (lf 122610245066907) (lf 122610245066907)) (lf 3227943))) (node (node (node (lf 1597587) (lf 3211615) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 8486466144289054965814) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 134705073340472) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161893) (lf 1044928579018096682) (lf 7584161893) (lf 7584161893))) (node (node (lf 385055) (lf 98965107179572) (lf 385055) (lf 385055)) (node (lf 130303739076749) (lf 1035944469373550664) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 8560054936911655288840) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1974385)) (node (node (lf 10671546515) (lf 16107266160) (lf 10671546515) (lf 10671546515)) (node (lf 134152566751396) (lf 983140) (lf 134152566751396) (lf 134152566751396)) (node (lf 121510599237829) (lf 8560081960708442816524) (lf 121510599237829) (lf 121510599237829)) (lf 3285391)) (node (node (lf 2214846491) (lf 8043735273822407524396) (lf 2214846491) (lf 2214846491)) (node (lf 12819325111) (lf 1103466581167652886) (lf 12819325111) (lf 12819325111)) (node (lf 12913148743045081579550) (lf 972862187813404698) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3375413))) (node (node (node (lf 13221568645) (lf 3441003) (lf 13221568645) (lf 13221568645)) (node (lf 3825606693) (lf 12482838586) (lf 3825606693) (lf 3825606693)) (node (lf 57730333745221) (lf 1103503967784779846) (lf 57730333745221) (lf 57730333745221)) (node (lf 1630363545429098570) (lf 891817184522125368) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 3288473613) (lf 102263910334522) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 1080990361923141704) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 1071931485487300616) (lf 14027448519) (lf 14027448519)) (lf 1085498367919390896)) (node (node (lf 14563844233) (lf 94568469331996) (lf 14563844233) (lf 14563844233)) (node (lf 105015642742935) (lf 1103464381204840456) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110882003) (lf 7305631310497920057364) (lf 122610110882003) (lf 122610110882003)) (lf 3162383)) (node (node (lf 14966579355) (lf 819754096281436212) (lf 14966579355) (lf 14966579355)) (node (lf 12953452704) (lf 1103490770692259866) (lf 12953452704) (lf 12953452704)) (node (lf 6913024035) (lf 7453250307880231714852) (lf 6913024035) (lf 6913024035)) (lf 3244351))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 1035930176930496570) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314784459) (lf 5460866824533992112136) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726061) (lf 972891874627551288) (lf 15906726061) (lf 15906726061))) (node (node (lf 10403111059) (lf 128652189450312) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645491191824) (lf 117661971955796) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132505178595533) (lf 8781695088973470040072) (lf 132505178595533) (lf 132505178595533)) (lf 134155586912434)) (node (node (lf 120407060603027) (lf 85769960620060) (lf 120407060603027) (lf 120407060603027)) (node (lf 1531963) (lf 1103512759717183496) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 7674728321559367811092) (lf 66526426865737) (lf 66526426865737)) (lf 3326231)) (node (node (lf 2885984291) (lf 7896161325630509187124) (lf 2885984291) (lf 2885984291)) (node (lf 55530236715075) (lf 1103496268921569316) (lf 55530236715075) (lf 55530236715075)) (node (lf 61029942616135) (lf 8560262117887677497380) (lf 61029942616135) (lf 61029942616135)) (lf 3293511)))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 1138821) (lf 1138821)) (node (lf 99517413499043) (lf 7896071254737473241142) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 134701986021424) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 7969849215037097885734) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093893) (lf 819754097556504628) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055082509) (lf 126456722931776) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 6272640657369000624136) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058063) (lf 8560262142076933308496) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14295670933) (lf 1106020) (lf 14295670933) (lf 14295670933)) (node (lf 12282388643) (lf 117655798054998) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 7305604284502109274124) (lf 14698569875) (lf 14698569875)) (lf 1949918)) (node (node (lf 88521223397517) (lf 7822257251347178405932) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732412989545260630046) (lf 1103473178103300116) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 999920078253867162) (lf 7305631313796454940698) (lf 999920078253867162) (lf 999920078253867162)) (lf 3457321))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652230) (lf 126456051843126) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964805) (lf 1103496270666399806) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642313) (lf 882802288551723056) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1302667) (lf 963870384875814966) (lf 1302667) (lf 1302667)) (node (lf 1062944631225090188) (lf 1035945568885194824) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1695823) (lf 7453277314084833198088) (lf 1695823) (lf 1695823)) (lf 62129454063665)) (node (node (lf 14429708439) (lf 126453166162020) (lf 14429708439) (lf 14429708439)) (node (lf 1499191) (lf 131957099724906) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 936825693676175372) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3383707)) (node (node (lf 2080595991) (lf 954857687056285740) (lf 2080595991) (lf 2080595991)) (node (lf 12819292319) (lf 134700241190934) (lf 12819292319) (lf 12819292319)) (node (lf 122610245099727) (lf 738678303577374752) (lf 122610245099727) (lf 122610245099727)) (lf 3506485))) (node (node (node (lf 11074183301) (lf 3309935) (lf 11074183301) (lf 11074183301)) (node (lf 7046897701) (lf 954865383637680186) (lf 7046897701) (lf 7046897701)) (node (lf 48933703852041) (lf 1103503968053215306) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307900137643) (lf 909834881834975288) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 5435957257) (lf 981890281211904064) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 131949449314376) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 7969876220142187741192) (lf 14966972619) (lf 14966972619)) (lf 974931)) (node (node (lf 118757994446996) (lf 810733701544968220) (lf 118757994446996) (lf 118757994446996)) (node (lf 104465886920854) (lf 1103473177297993736) (lf 104465886920854) (lf 104465886920854)) (node (lf 119311441649815) (lf 747678905762365460) (lf 119311441649815) (lf 119311441649815)) (lf 3293455)) (node (node (lf 1318945) (lf 7896071253637961613364) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 1103489671583268896) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 7453277329477995986980) (lf 15504007331) (lf 15504007331)) (lf 3350935))) (node (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 129204361732267) (lf 12885491776) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478226456714) (lf 8559919828922833928200) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1080994218401956012) (lf 1044957166320730168) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 14161240211) (lf 13691347020) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607917) (lf 14227898452) (lf 132504104607917) (lf 132504104607917)) (node (lf 16107839694) (lf 6051198665889813790732) (lf 16107839694) (lf 16107839694)) (lf 8121147479)) (node (node (lf 120409073868947) (lf 117658213859356) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414162721943142426) (lf 1103472078054785036) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14564384981) (lf 8781695095570539806740) (lf 14564384981) (lf 14564384981)) (lf 3277083)) (node (node (lf 12013838499) (lf 963869283015376948) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 1103512761596231716) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 8560054953404329705510) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244363))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 126455917625396) (lf 12013887651) (lf 12013887651)) (node (lf 97926681115941660810297348) (lf 1103490771497566246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777063) (lf 8560081975002093977638) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155211) (lf 864776899690758172) (lf 1155211) (lf 1155211)) (node (lf 129205167055019) (lf 918839885153534016) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388921869) (lf 675614714654539784) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833839) (lf 8560199085085080240196) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10182981046450943836164) (lf 116557561659476) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 131954281685164) (lf 116556286427220) (lf 131954281685164) (lf 131954281685164)) (node (lf 6107619411) (lf 7010429357724455305228) (lf 6107619411) (lf 6107619411)) (lf 8121147481)) (node (node (lf 8043618172539877081226) (lf 128653330300956) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466155454634) (lf 1103489670241091596) (lf 104466155454634) (lf 104466155454634)) (node (lf 1558297154224275482) (lf 7969741119849947774998) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490077))) (node (node (node (lf 1204359) (lf 3277145) (lf 1204359) (lf 1204359)) (node (lf 98967120789636) (lf 112162400469046) (lf 98967120789636) (lf 98967120789636)) (node (lf 98531217821735768159698950) (lf 1103509463866605616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642343) (lf 7969930279830390702118) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 918828891447050372) (lf 963869285632622644) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390292621) (lf 1035933475465379904) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 7453232278088559411208) (lf 114912724033677) (lf 114912724033677)) (lf 131407411994831)) (node (node (lf 7822230220957683957892) (lf 15436177510) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 126458467762266) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 7674566187574735667212) (lf 48933972254741) (lf 48933972254741)) (lf 991345)) (node (node (lf 121506572181645) (lf 94566053642284) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691372719) (lf 1103490770289606676) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832853197) (lf 747682204297248794) (lf 14832853197) (lf 14832853197)) (lf 3260715))) (node (node (node (lf 2483134469) (lf 3506533) (lf 2483134469) (lf 2483134469)) (node (lf 7046750245) (lf 100063612010550) (lf 7046750245) (lf 7046750245)) (node (lf 44535120453641) (lf 1103500669115629636) (lf 44535120453641) (lf 44535120453641)) (node (lf 16108036326) (lf 1044931877552980016) (lf 16108036326) (lf 16108036326))) (node (node (lf 1695879) (lf 1035927979182309430) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 15704342600) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 882780298319167496) (lf 5302214727) (lf 5302214727)) (lf 132507191877809)) (node (node (lf 10134659209) (lf 9329115236) (lf 10134659209) (lf 10134659209)) (node (lf 65424633159703) (lf 1080992560946430052) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 8560262104693537964044) (lf 1761367) (lf 1761367)) (lf 3326217)) (node (node (lf 6375858207) (lf 126455380754476) (lf 6375858207) (lf 6375858207)) (node (lf 35737953509409) (lf 1103500666028621846) (lf 35737953509409) (lf 35737953509409)) (node (lf 14967038159) (lf 972865486348288032) (lf 14967038159) (lf 14967038159)) (lf 3522871))) (node (node (node (lf 188423) (lf 3424627) (lf 188423) (lf 188423)) (node (lf 7046897673) (lf 981886981401952314) (lf 7046897673) (lf 7046897673)) (node (lf 99739700883462732043010058) (lf 1103509466014089296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071986469458690250) (lf 936857579513495608) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1543675923) (lf 105562445217856) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 126457528238156) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 8560181037701221892104) (lf 1712209) (lf 1712209)) (lf 1666396739890462770)) (node (node (lf 50031738724379) (lf 102265050841116) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362543159) (lf 1103489669972656136) (lf 4362543159) (lf 4362543159)) (node (lf 972895731106496662) (lf 7231916391796985692180) (lf 972895731106496662) (lf 972895731106496662)) (lf 3277077)) (node (node (lf 10805829789) (lf 963869282075738164) (lf 10805829789) (lf 10805829789)) (node (lf 13624729795) (lf 1103475378200330276) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 936838887815708708) (lf 57731139018789) (lf 57731139018789)) (lf 3227973)))) (node (node (node (node (lf 286731) (lf 3260753) (lf 286731) (lf 286731)) (node (lf 3557072931) (lf 1035926877187637300) (lf 3557072931) (lf 3557072931)) (node (lf 117111747289221) (lf 1103512761730449446) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 891803990382542886) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155085) (lf 819749699509993516) (lf 1155085) (lf 1155085)) (node (lf 8633913991695816810634) (lf 954868682172563520) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495237412451287052) (lf 693629113164054536) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13503521126143398363182) (lf 8781695121958818873412) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14295408787) (lf 117657073287254) (lf 14295408787) (lf 14295408787)) (node (lf 3557187619) (lf 8855419057754612645974) (lf 3557187619) (lf 3557187619)) (node (lf 14698586323) (lf 7674512144379207122956) (lf 14698586323) (lf 14698586323)) (lf 66527500640313)) (node (node (lf 15944730714125) (lf 85769960849436) (lf 15944730714125) (lf 15944730714125)) (node (lf 855786745484361882) (lf 1103500665357533196) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610379350171) (lf 891795194289520662) (lf 122610379350171) (lf 122610379350171)) (lf 3277089))) (node (node (node (lf 1335435) (lf 3473755) (lf 1335435) (lf 1335435)) (node (lf 6912663591) (lf 954863184614424630) (lf 6912663591) (lf 6912663591)) (node (lf 127008023109831) (lf 134703730999352) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274569) (lf 792726996664057898) (lf 7047274569) (lf 7047274569))) (node (node (lf 253969) (lf 98962757812235) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 112158239719496) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 6494019600652427411464) (lf 130305886822541) (lf 130305886822541)) (lf 16040911055)) (node (node (lf 10256777044238822162438) (lf 16107044871) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1387137825643986964) (lf 15435874404) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522401300) (lf 747674507715854348) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195139)) (node (node (lf 990878240020267148) (lf 8633995055385167888428) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575583) (lf 1103503964429336596) (lf 12953575583) (lf 12953575583)) (node (lf 14832738461) (lf 8560054946807259938842) (lf 14832738461) (lf 14832738461)) (lf 3457325))) (node (node (node (lf 9463472261) (lf 3457383) (lf 9463472261) (lf 9463472261)) (node (lf 3825524745) (lf 105565599039546) (lf 3825524745) (lf 3825524745)) (node (lf 48933703852101) (lf 1103492972668338246) (lf 48933703852101) (lf 48933703852101)) (node (lf 1966313) (lf 8560181059691454447664) (lf 1966313) (lf 1966313))) (node (node (lf 927837191354269830) (lf 100064887242806) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 7449468971) (lf 128649974808648) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 972852292208754696) (lf 7449731143) (lf 7449731143)) (lf 132506789224625)) (node (node (lf 14563860617) (lf 128652189565034) (lf 14563860617) (lf 14563860617)) (node (lf 105015642841255) (lf 1080992561483350122) (lf 105015642841255) (lf 105015642841255)) (node (lf 47834326425623) (lf 7674539170375017906196) (lf 47834326425623) (lf 47834326425623)) (lf 3260685)) (node (node (lf 14966595743) (lf 94566053871660) (lf 14966595743) (lf 14966595743)) (node (lf 12953567392) (lf 1103472078994309146) (lf 12953567392) (lf 12953567392)) (node (lf 6913040483) (lf 747687701855387684) (lf 6913040483) (lf 6913040483)) (lf 3473723))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 131953878499386) (lf 1400875) (lf 1400875)) (node (lf 129206509478091) (lf 1103512765085892696) (lf 129206509478091) (lf 129206509478091)) (node (lf 1071985919098699946) (lf 936859778536783928) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10403094675) (lf 117656804573256) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446959) (lf 112158239916108) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716465226540220432) (lf 8191327221019652587528) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1859795)) (node (node (lf 102815008792731) (lf 10469572636) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524816023605) (lf 1103500665089097736) (lf 66524816023605) (lf 66524816023605)) (node (lf 48934106603593) (lf 936830091722686484) (lf 48934106603593) (lf 48934106603593)) (lf 3227927)) (node (node (lf 105563922088092) (lf 98964100153396) (lf 105563922088092) (lf 105563922088092)) (node (lf 15235375299) (lf 1103489671851704356) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727093284) (lf 7969903257133114802212) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3211591)))) (node (node (node (node (lf 548899) (lf 3391829) (lf 548899) (lf 548899)) (node (lf 6778363941) (lf 7527109351664846848054) (lf 6778363941) (lf 6778363941)) (node (lf 116561454579844) (lf 1103496269324222506) (lf 116561454579844) (lf 116561454579844)) (node (lf 1044962122311188646) (lf 999890383050047526) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 81000834017446539126980612) (lf 1080958476085461003) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 119859653066816) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323595) (lf 738665109437841416) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507192090831) (lf 8560262136579375169606) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14295474325) (lf 1035947770391609434) (lf 14295474325) (lf 14295474325)) (node (lf 12148170915) (lf 128657222615126) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 8781316788803793485836) (lf 14430134467) (lf 14430134467)) (lf 1941725)) (node (node (lf 1279039888305635340) (lf 100067101294636) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 96111964126363120197550110) (lf 1103466581033435156) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245001371) (lf 8560145016600784257046) (lf 122610245001371) (lf 122610245001371)) (lf 3260711))) (node (node (node (lf 1597603) (lf 3277151) (lf 1597603) (lf 1597603)) (node (lf 819750800901554310) (lf 963870383869182006) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035945575865442438) (lf 134705744511032) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66527500738633) (lf 7969876238833885413418) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647199) (lf 98965375615028) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 116556286296136) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898132620) (lf 792708304966385672) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129856913457)) (node (node (lf 12282159251) (lf 1106040) (lf 12282159251) (lf 12282159251)) (node (lf 134152566751380) (lf 128658296356966) (lf 134152566751380) (lf 134152566751380)) (node (lf 121510599237781) (lf 855760899175546892) (lf 121510599237781) (lf 121510599237781)) (lf 3318163)) (node (node (lf 2214846487) (lf 116559775957036) (lf 2214846487) (lf 2214846487)) (node (lf 12819325103) (lf 1103472078725873686) (lf 12819325103) (lf 12819325103)) (node (lf 1576312102422429726) (lf 1044919782925074458) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3391797))) (node (node (node (lf 10000375941) (lf 3457387) (lf 10000375941) (lf 10000375941)) (node (lf 3288637449) (lf 112162668904506) (lf 3288637449) (lf 3288637449)) (node (lf 48933166948361) (lf 1103509465343000646) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545429098538) (lf 972881979022753848) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5435957261) (lf 1053944574500093963) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 126451891093576) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 7969849198544423469064) (lf 14966989007) (lf 14966989007)) (lf 1085498367650955440)) (node (node (lf 14563942537) (lf 774704904525938716) (lf 14563942537) (lf 14563942537)) (node (lf 104465887019174) (lf 1103466580228128776) (lf 104465887019174) (lf 104465887019174)) (node (lf 119311441748167) (lf 7674566191972782178324) (lf 119311441748167) (lf 119311441748167)) (lf 3211535)) (node (node (lf 12819095703) (lf 102266661453876) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 1103496268250480666) (lf 1597507) (lf 1597507)) (node (lf 7181459491) (lf 7969759141945038684196) (lf 7181459491) (lf 7181459491)) (lf 3277119))) (node (node (node (lf 4899086345) (lf 3539321) (lf 4899086345) (lf 4899086345)) (node (lf 90068884532267570048622602) (lf 1053944575440011322) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129207314768067) (lf 5682227753418909384712) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177933) (lf 1044949469739221048) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013723795) (lf 131950724382792) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783085) (lf 963886875201421396) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027440332) (lf 5534689831825006821388) (lf 14027440332) (lf 14027440332)) (lf 2007253)) (node (node (lf 120409073885339) (lf 116558702215196) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576050203) (lf 1103463281961631756) (lf 34638576050203) (lf 34638576050203)) (node (lf 1549287205854937160) (lf 7674755343157132083220) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3162395)) (node (node (lf 2886000675) (lf 116560312827956) (lf 2886000675) (lf 2886000675)) (node (lf 46734412128323) (lf 1103500666968145956) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029942616103) (lf 8781623046772594769956) (lf 61029942616103) (lf 61029942616103)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 105565330604086) (lf 99517413499013) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 1103489672657010736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 8560145025396877279270) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112711552835717) (lf 864790093561856052) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351106279510458404) (lf 128655746220096) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121509793849485) (lf 6494001586253917896712) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192058031) (lf 8560289163674697580624) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339626117) (lf 819211) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388627) (lf 8855473100950141190230) (lf 12282388627) (lf 12282388627)) (node (lf 8043744303020015894674) (lf 7674539165976971395084) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1949886)) (node (node (lf 86322065875085) (lf 102266124582956) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405495) (lf 1103478675661520916) (lf 106115691405495) (lf 106115691405495)) (node (lf 999920078253801626) (lf 7674566195271317061658) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522857))) (node (node (node (lf 1409359877) (lf 3375461) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 128655075131446) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 1103509464806129726) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121098345) (lf 891809487940681776) (lf 8121098345) (lf 8121098345))) (node (node (lf 1433739) (lf 981884783653765174) (lf 1433739) (lf 1433739)) (node (lf 1062946280693858444) (lf 117655797940296) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465227) (lf 7969786148149640167432) (lf 5436465227) (lf 5436465227)) (lf 132507192107241)) (node (node (lf 14429905047) (lf 128649974808587) (lf 14429905047) (lf 14429905047)) (node (lf 34638441930791) (lf 15704457322) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834406036) (lf 972854491232010252) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3178761)) (node (node (lf 4228112411) (lf 117659287601196) (lf 4228112411) (lf 4228112411)) (node (lf 7084410014100092207262) (lf 1103486372377247766) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967070935) (lf 8560027928508030550048) (lf 14967070935) (lf 14967070935)) (lf 3522869))) (node (node (node (lf 13221666949) (lf 3342703) (lf 13221666949) (lf 13221666949)) (node (lf 7046733833) (lf 117660227125306) (lf 7046733833) (lf 7046733833)) (node (lf 57729796874249) (lf 1103509465611436106) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411962059) (lf 936856480001851448) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288604689) (lf 12885426183) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 116561923440716) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 8191237149027105013768) (lf 16040714443) (lf 16040714443)) (lf 974899)) (node (node (lf 118757323341960) (lf 810733702887145500) (lf 118757323341960) (lf 118757323341960)) (node (lf 855784546461073558) (lf 1103475376321282056) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122609976631495) (lf 7231871355800711905300) (lf 122609976631495) (lf 122609976631495)) (lf 3326223)) (node (node (lf 10625612834976808796176) (lf 105565196386356) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13356277955) (lf 1103496268653133856) (lf 13356277955) (lf 13356277955)) (node (lf 15772442819) (lf 8560081973902582349860) (lf 15772442819) (lf 15772442819)) (lf 3408193))) (node (node (node (lf 106507) (lf 3383707) (lf 106507) (lf 106507)) (node (lf 102815948431523) (lf 105559827742784) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058123378647646346) (lf 5682263782215928414216) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 1071984262045827128) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 963886877550231636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995961004) (lf 126458065109076) (lf 105564995961004) (lf 105564995961004)) (node (lf 16107839692) (lf 6124985642184786214924) (lf 16107839692) (lf 16107839692)) (lf 8121147447)) (node (node (lf 6862900449933387776138) (lf 963856088875843612) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276715) (lf 1103473177566429196) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564376788) (lf 8560009908611962896406) (lf 14564376788) (lf 14564376788)) (lf 3293467)) (node (node (lf 15235063971) (lf 8855401024664405458996) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 1103478676869480486) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214755541699262988326) (lf 792724797640802342) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3293515))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 128654940913716) (lf 15235113123) (lf 15235113123)) (node (lf 97926681115943859833552900) (lf 1103496269055787046) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108608413863) (lf 8781442903887011250214) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1269899) (lf 963856091224653852) (lf 1269899) (lf 1269899)) (node (lf 129205167022243) (lf 7896161332227578953792) (lf 129205167022243) (lf 129205167022243)) (node (lf 42336231399437) (lf 7305586267904576503816) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503521126143666995278) (lf 7969930296323065118788) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10182981059645083369476) (lf 14362402902) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466419) (lf 8855473099850629562452) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 7231790286609372577804) (lf 6107586627) (lf 6107586627)) (lf 8121032793)) (node (node (lf 1286173) (lf 131951865233436) (lf 1286173) (lf 1286173)) (node (lf 104466155454618) (lf 1103490769752735756) (lf 104466155454618) (lf 104466155454618)) (node (lf 1558297154224209946) (lf 8560036930209727168534) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178785))) (node (node (node (lf 1335431) (lf 3342681) (lf 1335431) (lf 1335431)) (node (lf 810742502000967812) (lf 918834387595395126) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 118211393151171) (lf 134702925594680) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584161895) (lf 8560226090190170095654) (lf 7584161895) (lf 7584161895))) (node (node (lf 918828892453707914) (lf 981883680853491723) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 130304007577771) (lf 8855491103254022799424) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510062301325) (lf 7969741112153366380552) (lf 121510062301325) (lf 121510062301325)) (lf 131407411994799)) (node (node (lf 1237015) (lf 15704580202) (lf 1237015) (lf 1237015)) (node (lf 31339638464533) (lf 128657491050586) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531272257522516036) (lf 6125057699778824273932) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 991297)) (node (node (lf 720662262378037388) (lf 7822338316140471222316) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691372703) (lf 1103492969312894996) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832853149) (lf 8560036932408750424090) (lf 14832853149) (lf 14832853149)) (lf 3309867))) (node (node (node (lf 4630618117) (lf 3539301) (lf 4630618117) (lf 4630618117)) (node (lf 3825606695) (lf 1035927977907241014) (lf 3825606695) (lf 3825606695)) (node (lf 57730333745223) (lf 1103503967650562116) (lf 57730333745223) (lf 57730333745223)) (node (lf 16108036326) (lf 1071953475719856176) (lf 16108036326) (lf 16108036326))) (node (node (lf 1433759) (lf 1053942377691824182) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 16107044936) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 891787497708126216) (lf 6375989323) (lf 6375989323)) (lf 132507057856721)) (node (node (lf 14563860629) (lf 1053968765970890854) (lf 14563860629) (lf 14563860629)) (node (lf 93696104730989123407855654) (lf 128650914381924) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775721031) (lf 693635710233821204) (lf 52232775721031) (lf 52232775721031)) (lf 3178765)) (node (node (lf 10805829787) (lf 128654404042796) (lf 10805829787) (lf 10805829787)) (node (lf 11806208975238511067168) (lf 1103503964563554326) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 14967038111) (lf 1044923081459957792) (lf 14967038111) (lf 14967038111)) (lf 3359035))) (node (node (node (lf 319495) (lf 3506547) (lf 319495) (lf 319495)) (node (lf 10920940896786848202788) (lf 12483067962) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 99740291179273090748661770) (lf 1103512764549021776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071986469458690218) (lf 972886377069330488) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1812111379) (lf 1053947875249963072) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 128656551526476) (lf 16040583343) (lf 16040583343)) (node (lf 62127843418185) (lf 8560199052099731406856) (lf 62127843418185) (lf 62127843418185)) (lf 2007267)) (node (node (lf 85231410240267290920763402) (lf 105563585773596) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 66524816023607) (lf 1103490769484300296) (lf 66524816023607) (lf 66524816023607)) (node (lf 999917878962077846) (lf 8560081965106489327636) (lf 999917878962077846) (lf 999917878962077846)) (lf 3326229)) (node (node (lf 106113677910173) (lf 12080185396) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161600707) (lf 1103478676735262756) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727339076) (lf 1044925280483213348) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3260741)))) (node (node (node (node (lf 548875) (lf 3293521) (lf 548875) (lf 548875)) (node (lf 6778298403) (lf 98964100382772) (lf 6778298403) (lf 6778298403)) (node (lf 116561924366530) (lf 134701583368234) (lf 116561924366530) (lf 116561924366530)) (node (lf 131407143297191) (lf 909818389160460326) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42334217805837) (lf 94567328710700) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633913990596238000266) (lf 117660629778496) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495239061920055308) (lf 8559982879317617229832) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 13503516619794991923246) (lf 8560199086184591867974) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117110136283283) (lf 14630838362) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 981902374564741206) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 7969660049559096819724) (lf 14295916739) (lf 14295916739)) (lf 13872496543862660726840)) (node (node (lf 18143888187405) (lf 1035913684256079900) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 1103503963892465676) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 972859988790149142) (lf 121510733373595) (lf 121510733373595)) (lf 3326241))) (node (node (node (lf 1597579) (lf 3490139) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 117659958689846) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 963883583311200390) (lf 134704133701688) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642341) (lf 7453277332776530870314) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 385041) (lf 98965375451188) (lf 385041) (lf 385041)) (node (lf 130304007577765) (lf 14227767368) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 765686707202113544) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040911023)) (node (node (lf 10256777044239291965446) (lf 16107233392) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1387139475112755220) (lf 15704342628) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 119311307530437) (lf 7231889365801174908940) (lf 119311307530437) (lf 119311307530437)) (lf 3227907)) (node (node (lf 990879889489035404) (lf 918828890037256236) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 105015911309487) (lf 1103509461987557396) (lf 105015911309487) (lf 105015911309487)) (node (lf 995415378645057692) (lf 855768595756941338) (lf 995415378645057692) (lf 995415378645057692)) (lf 3522861))) (node (node (node (lf 10000343173) (lf 3359083) (lf 10000343173) (lf 10000343173)) (node (lf 7046897703) (lf 864793391090106426) (lf 7046897703) (lf 7046897703)) (node (lf 57729796874309) (lf 1103496271203270726) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 7674755358550294872112) (lf 1925227) (lf 1925227))) (node (node (lf 1140957193) (lf 12483387450) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 131948912345160) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 999873890375630856) (lf 7449862223) (lf 7449862223)) (lf 1085498367919587536)) (node (node (lf 10805747849) (lf 131950724448368) (lf 10805747849) (lf 10805747849)) (node (lf 105015642841239) (lf 1103458883646619656) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641372183) (lf 720657307998093332) (lf 52232641372183) (lf 52232641372183)) (lf 3293453)) (node (node (lf 10671579287) (lf 7896026217641687826484) (lf 10671579287) (lf 10671579287)) (node (lf 106115624206496) (lf 134700509626394) (lf 106115624206496) (lf 106115624206496)) (node (lf 7181475939) (lf 8560036937906308562980) (lf 7181475939) (lf 7181475939)) (lf 3506491))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 12483231802) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410282221763) (lf 1103509466953613406) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177963) (lf 972888576092618808) (lf 16175177963) (lf 16175177963))) (node (node (lf 12013707411) (lf 1105992) (lf 12013707411) (lf 12013707411)) (node (lf 4362477613) (lf 8855473095452583051340) (lf 4362477613) (lf 4362477613)) (node (lf 12396716465226540187664) (lf 8560262102494514708488) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1859763)) (node (node (lf 120407194837147) (lf 85768618442780) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639541) (lf 1103503963624030216) (lf 8120639541) (lf 8120639541)) (node (lf 66526426882133) (lf 972858889278521364) (lf 66526426882133) (lf 66526426882133)) (lf 3277079)) (node (node (lf 1335331) (lf 112162266251316) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 1103490771363348516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 8560199067492894195748) (lf 1892455) (lf 1892455)) (lf 3227975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6778429477) (lf 102266795671606) (lf 6778429477) (lf 6778429477)) (node (lf 954875284410613892) (lf 1103500667370799146) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1071984270166769830) (lf 1044926379994841126) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 81000834017453136196747268) (lf 94567329103916) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941055131661) (lf 981890279936835648) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 7969732104954111623176) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192090799) (lf 8560289158177139441734) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12147925125) (lf 1080983766665396314) (lf 12147925125) (lf 12147925125)) (node (lf 12148170899) (lf 131955757547606) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 693631312187310092) (lf 14430134419) (lf 14430134419)) (lf 16376496348)) (node (node (lf 1279038238836817932) (lf 819749696892747820) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732417495893935505438) (lf 1103469879568367636) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 120410684874907) (lf 720660606532976666) (lf 120410684874907) (lf 120410684874907)) (lf 3309863))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 119858981978166) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466157489704943750) (lf 134706147213368) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121032805) (lf 8560172049193664806954) (lf 8121032805) (lf 8121032805))) (node (node (lf 647215) (lf 864791193073483830) (lf 647215) (lf 647215)) (node (lf 1062946280693907620) (lf 14362001480) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854107422429315212) (lf 7231916385199915925512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584211025)) (node (node (lf 14429642899) (lf 983051) (lf 14429642899) (lf 14429642899)) (node (lf 1098977826827436180) (lf 131956831289446) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311307415701) (lf 882782497342423052) (lf 119311307415701) (lf 119311307415701)) (lf 3350935)) (node (node (lf 4228128799) (lf 954857685714108460) (lf 4228128799) (lf 4228128799)) (node (lf 12819325087) (lf 1103473178237517846) (lf 12819325087) (lf 12819325087)) (node (lf 1576312102153994270) (lf 8560172040397571784730) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3424565))) (node (node (node (lf 11074117765) (lf 3162479) (lf 11074117765) (lf 11074117765)) (node (lf 7046832165) (lf 918836586618650682) (lf 7046832165) (lf 7046832165)) (node (lf 57729259970569) (lf 1103512763877933126) (lf 57729259970569) (lf 57729259970569)) (node (lf 1630361895557480490) (lf 1044939574134423608) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731785) (lf 1080966172666970123) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 1080992560946430024) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 7305793433487435923464) (lf 16040730831) (lf 16040730831)) (lf 1085497268139327664)) (node (node (lf 87970997764232) (lf 6715425576528734748700) (lf 87970997764232) (lf 87970997764232)) (node (lf 104465887019158) (lf 1103469878763061256) (lf 104465887019158) (lf 104465887019158)) (node (lf 122610110881991) (lf 7674584206371291693076) (lf 122610110881991) (lf 122610110881991)) (lf 3244303)) (node (node (lf 14966579351) (lf 837768494790950964) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 1103472079396962336) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 8560054952304818077732) (lf 15772475619) (lf 15772475619)) (lf 3309887))) (node (node (node (lf 9740205138888510980100) (lf 3187075) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884532267569981440010) (lf 1080966173204283450) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8043708269824413548682) (lf 5903588682303826657288) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177901) (lf 1044953867785797688) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161207443) (lf 9060679752) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 963886876543598676) (lf 132503030849709) (lf 132503030849709)) (node (lf 131955422773452) (lf 5682263784414951669772) (lf 131955422773452) (lf 131955422773452)) (lf 2007221)) (node (node (lf 102815008776339) (lf 954848889621086236) (lf 102815008776339) (lf 102815008776339)) (node (lf 1414164371814629418) (lf 1103466580496564236) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12691900403601495457864) (lf 7969930269934786052116) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3195163)) (node (node (lf 11208532131) (lf 954862085102796852) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 1103503965503078436) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273252903) (lf 6494019617145101828134) (lf 57731273252903) (lf 57731273252903)) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 1335429) (lf 1335429)) (node (lf 810742502000967812) (lf 864791192066850870) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217785703672605851654) (lf 1103490772168654896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 7969876236634862157862) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552966797) (lf 864790093830291508) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351104630041640972) (lf 131954281152576) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130305886871693) (lf 747672308692598792) (lf 130305886871693) (lf 130305886871693)) (lf 16175194319)) (node (node (lf 117108525670533) (lf 1138788) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824099) (lf 1035945570093285462) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 720652909951582220) (lf 1744981) (lf 1744981)) (lf 1818814)) (node (node (lf 121506572230797) (lf 105564659515436) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691405487) (lf 134700106973204) (lf 106115691405487) (lf 106115691405487)) (node (lf 990912328639266970) (lf 6272631660065350516762) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162411))) (node (node (node (lf 2483101701) (lf 3391845) (lf 2483101701) (lf 2483101701)) (node (lf 3288653861) (lf 131953610063926) (lf 3288653861) (lf 3288653861)) (node (lf 40136939708425) (lf 1103490773510832196) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161865) (lf 909823886718599216) (lf 7584161865) (lf 7584161865))) (node (node (lf 1695883) (lf 12214919222) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 14630469704) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 8560081958509419560968) (lf 5436465223) (lf 5436465223)) (lf 132507192107185)) (node (node (lf 100615985488019) (lf 128652189450340) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638441930775) (lf 16107110512) (lf 34638441930775) (lf 34638441930775)) (node (lf 9002984002601856041108) (lf 1044912086343680012) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211529)) (node (node (lf 6375596059) (lf 963864886311043116) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 1103489670912180246) (lf 1581121) (lf 1581121)) (node (lf 122610245099679) (lf 747685502832132128) (lf 122610245099679) (lf 122610245099679)) (lf 3359031))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 3825606665) (lf 963872582892437562) (lf 3825606665) (lf 3825606665)) (node (lf 57730333745161) (lf 1103512764146368586) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407411962027) (lf 972885277557686328) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5436088337) (lf 12886007872) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 954875279242330188) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 8560172030501967134728) (lf 14966972615) (lf 14966972615)) (lf 811091)) (node (node (lf 118757994446984) (lf 7896026204447548293148) (lf 118757994446984) (lf 118757994446984)) (node (lf 35737953558581) (lf 1103478674856214536) (lf 35737953558581) (lf 35737953558581)) (node (lf 122609976533143) (lf 7674593213570546450452) (lf 122609976533143) (lf 122609976533143)) (lf 3178773)) (node (node (lf 1297054836638056464) (lf 864790092555223092) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 13624713411) (lf 1103500666699710496) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 882795691481956388) (lf 15772442787) (lf 15772442787)) (lf 3547567))) (node (node (node (lf 221195) (lf 85771235328007) (lf 221195) (lf 221195)) (node (lf 129204227498147) (lf 105561169920064) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478159274122) (lf 5903624711100845686792) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929895) (lf 7674737355146901635140) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1220629) (lf 14228185172) (lf 1220629) (lf 1220629)) (node (lf 131953275027628) (lf 128657088397396) (lf 131953275027628) (lf 131953275027628)) (node (lf 1728595) (lf 6272559594774731063308) (lf 1728595) (lf 1728595)) (lf 7986798679)) (node (node (lf 8043492070650799079562) (lf 963856090218020892) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911276699) (lf 1103475376589717516) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 738672806019235862) (lf 1794139) (lf 1794139)) (lf 3326235)) (node (node (lf 11476983971) (lf 963869284357554228) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021381) (lf 134701314932774) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108608643271) (lf 7305703377987562766374) (lf 128108608643271) (lf 128108608643271)) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p36815 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14fa29dc6f50a75150637a8540866b1bdc19a43398dee0ce2199c6f706653aae0438eaa82ff021c0bf417d810e05f20c1c087030510ce0388432886b01c421a442f80e210ba776c6f71dd93b9e1f28ee69d4701bc751500985ce3e3a803c07f01ce06240b350058bba00da801c6710e2d400614f8fff8f721eb642f87ac9ffb19e42574ffb809a3b0a21bc071086d1e9634987208ef71e943bd47d7906e1f5a65dc24719751e4e3c9886b0fa532ee1268cba8fff1f6c3ff4ff98e8e1dd643b8774825303940944ff7810e074c7f34ff58e52078a7f9c0ed006d3fc60e480cc9fdf00d420b4fed83ee088a75ac7a104ed1d660448eb481731d6405c4feb804e007c03c4fe989a603327f3c4d501993f960a685609eeb3dd404a476590b21d927f1c6b909d53f861e181dc9fbf02047c14fc58fd61cf27b8c06301063dc47e44fbf80de181c21a4fa390c6212a3f7cfa303c51d5e1ed8fbe8ea702e43ab886b0fde1d4c43b873d088a3f147e54fdd8fda1fe643c87f89fb7022416a80cc88f7022c23d4fd980c63f6239ac0b90e6a04aa7ecc077000e107223fc08b08fd3b3e76784ee9faf01bc16b80cc9fab11442744fcf837a01fc7e74fd380c63f127e8c3bf07313f3e07483431f053f3601d80949f9312f403183db1f913f2e0318fc9888a107a7e3c80709d53f1600380768ebb1d7405c4fc380c604aa7e0c13906ad3efe32884689f7b0e440ee4fbb8e82202a7dcc7530171298e1ba86510b02298a431c87b10c61b927dbc6cd06053ed6031804108ae01da3eac8590fa93ece36682fe9f631db43bc4f5b802e02e47ad872c8f4f20dc3d347e590d61f927d7c1f905711fd63ed87f49f5b1b0c1814f399e723e427bacf7501711d563aa80b89ebb0dd405c8f5d02cd3eae16d86ce9f5300f403180d7031201dc3b081029f4f018c067809100ee3e963a0874a84e30dd41384f4780de3d1a3e4c87b0f913e8e3b6878a8f4b21643d24fa190221f6c3a8474f8f4e20dc3a74f9f855a0bf27bec085055a3df239bc73710213e7616b82348f371ee442f879a9f3715a40a585609f33050c1e64f4785ae3d1a7cbc14306ad1d6e3ad80b8902b21ec40a4f9586160caa7c9c30b06f13e4618583288ec31d8443c873e9f1f135c0664f8d82ca3e061858f808f4302e47ad87a08f3f21dc3cf4f8b83b203327c4c1f50bf208ba7c3c86b0f253e163c5874190d61d027c1c06501721cd40984f8186523cbc1bc47c790fa1f1a3a4c8790e913dfe2f48f4f8dca3d3c41e4f7d80ae02827bdc8790f413de60d9818b1eef02e40498f758ea621dc3a34f73810a01340504f718fea1cde05c87370eb93dbe3ab80b89edb21ac3f747978f2e20dc3f94f6b87b6153c212473380ca1cca7b4c0511d850bce17980b89ecf01940944f6581163d8e26880cc8f631cd405c47338e6602e23b6c86b0ed91cd63b6886b0ead1cce399875885e71d6c17987350f611da643b87689e9702e47a5873c9ec321643bd476f83d60f4a399c7330ede04a27afc1bb02511dde43c87768fd721dc3f54f5d8eee3d6e43c87549eb31e1c0ef4f5781723d2c3c34181810e06023cac76f10b21e527aac76910ee1cf27a9c7891ea321e43b04f4f90fa2182114c08904513b960458ee49e9b1cd43cb485190f62142114c2df05190886110801f0451061604380f303093d2e43b87529e9301bc1718f4783ee08d27a2c06f05c607dc11b4f4380a63b0a7a0c2470bf53cfe04381849e7b1a6438e47c5827a0c6c1ab47398e721f12797cf2f0f8d080610082030de53cee09e83589e7321bc3dac87b0f693cde37b831106693cd677480369e67015c11147bf90fa1efa798c6f50a1615ec2d581150a793cbe43e87b29e5b1bd4189811b06692196281852890532194372481790e2205a3c0c82910fa1e0239dc73b1052160a795c58506f23ca6417883b0f9d3c9e4098f2590fa20a2791c5851e431b94415887110c93c7e1c38389063e0a2a78ecf150de53c6e3c187b790e21eda78cc3cf1e2f0be40664f15806200cc2f04f13840e0b841454f118dce3ada787c2df05113c3616e828a8a13140c2848401002e1f8443b872a9e1715b4784c5010a4d3c1e00e8033082107ee0fd81f907153c161c3838b1e0702240fc82df05153c061d183869dff157c2ae80fc9d970f947654efd811613641f2847e9df73bec674844319c53bee77b8ceb088e338277cc4df03ae157c2e447d190ee1f4277bc4590882339277ac5651db100060038005000212fc220854b083a04ac779c7f11de321643b74eef886217fe2ff86f29ddb0c4c1994eeb817e031401b4ee983f607f43794ee780e213642174ee589b611fa771c6cf0dae0b6c770c4e301993b7e078851c9dbb1bb42b14edb89aa3b660e685c89daf12f4276483190ee20c276ac6790e2d3b4e26a84fa9da3031c0f64ecf8fd621dc4034ecd8216086c01b4ecb8116136423b4ebf81160f7c75f4ec989a63b1e03883dd08613b1626984fa9d8701ac03c4ec180d6134c2184ebf8922134423b4ebd89a610ba75dc6791d731ba475bc5ad0e2d3ad6170828c9d6707fc1444eb190de20fe43d883e9d5f1bc40e781d106ad3ab623185889d5703ec0bf4ea9960215bc58b4ea78a1e144401b4ea5861e0e441bb4ea383fe0b7411e4ea18a0a160a74fca8f0ae229ea273c4e715d5) (ReplayFast.packedGroup 6 0x6d43d8812ea27307441c082df077944de1c08f0ea26b0ac40525133873a0c641c251318b5a027c0d74d859c260cfc6c2512f8b9a17a2896c83f0bd13dfe2e68f7ea257044c19a512982360cd2893c5130b354496076817ca247143429d51218cde1c5a88fc3e5086144762f384199082214a207c40f0042106288dc0592233126c1ef8410a22f1ef419451158b46143429e511386260e2a888c815107e179c36f8526a21f14342a0510d827a15a2885c50b0a7d4426285853ca20f0c4419b51059e5e3e52881c13d06ad4406140838aa1ff16942398598a1fb04f42bd8562a1f705d42cd50f98a1a166287bc2f7019943d635080cca1e7048419b50f1822a14f2877c101032d43b617d83cea1d70a0433350e985020e12873c2fb0da54396185837aa1c707e414550e18106020486fc5cf0cad437633b8716a1b7140c2c450d98106132441d50d7810a033286ac5ad019a02140d550d38b4a167a868c3dd085d3e8e7d185faa09f07748278090a19f016405150cd839a3f9a865c0650a9e21c47798130a193010c03280d1218a04a4863c7690e8d43160c78090a1871bdc11250c18bae199285fc041087e107c85ecfc500ed392621f84491c9142ee02680a2a17316ec85bc5130b3142d60e780f302f942ce2c98eaaa1630b6482c82fea15f024482781dea15b07041a18f66a15708841118315066942a61ee855f207d1d3e16481f50e9d429e06a804709120252852c17d030203ec2cc50a3819613da802c5df200917862f086f2a14316ac38b48e791ce1c9c4a643e987d20f9c3794f5d81020b2c7ae4eb581020b2c1ba8eb4a13f20d42db509d89a610c27e7c2b11f9d426e34f871aa1330b6417e509786220cca826c0e720994256260883aa1270f742ad8ebca12301b40ea80cca11f00ec228848900ee42367d28092a11719c433550898d521c6a7acc7691eb1421e00d8ec2a10b19bc841c6930cd142060278ec2a0ff1f5c1cc507b85b641ea83ec375072d3fc60368ff0a0f71b0c17f50798d961c5a83bc2af0e2d41d61668f6ea0e7032c27a507185b61c72837c6cd09f541b60ec83bca0d70dd40de8166a0d319dc15d43a187420332833c2d920cb07647f350638cea3ada830c1d92091417e2eb866aa0bb0f5c20e505b8d2a033282cc6750e2d415e33982baa0ab03ac0a0505380be1042804c1d500da4022828c1df0126413e3a48788a09b01241938102a0970f8c20a504985ce3b82823c7630e954116337866aa0873eec274504187ba155c81fc4df085d40f63ba8168a077120427a4f898e821d8c3b68f8900ed40e61858376a06f1acc32350358912024a819c5a90a7940c60958795045d40be0958ef1002d40b636384faa0571294814c4d309e91b1e3638716a04f069425380a2a04b0f742085023806a104a810cee90445407e7c08102a03b1da43af501b8a9e04c280cc83b1eb13f1e41d8fc6a02f1494082501589be3b1a809c48109d540462a285c8a01f16a438b500d9dd2089a805c4e11d8d3fa639887b29fab0ef4173871a9f9f12a40524fcd894e1c5a7e5c0e903661d2c3a3874d0eda1dd43c68f6702ce077419d8373077e0ef27e1c3dd08253ee625280a49f530f7420a4fa78ce60ae23a7c0910e9e09ca7c4c1050ada04aa7bcc1a30e2d0f8e1f183e10de50ace02b82b3095a02927bac2b30e2d3dc60e581ec9ed71efc3d947978f2e107a77dc07d1ee914260688f788a0f141c2844eef80e23bba77bc4c51ee13b3608b8ecc84e30204138487d81b63f5243dc4c109dd1d5e041875690f30b3c7e7487780d23e22438c4c71ed521ae0738fa890d301f47d348678c363bea094c1b5025101e6038807890bf01c47f4485d836a3f0a42dc4bf1f95216603e8fcc90af116c77b407780c601da0b3c07f02cd025603e8094812f01f404b4273810209ca0b4c07f02d105ae03f816a884301a4210441f80d2107a048c07d0121119e0418466883b01a420e442580d21092211c069084508be033822e82630194098412b80ca04aa096c065025904be032812e88cb020c232409380fa024a13bc08104ed11a6041846884eb020413a482990e220a23e1c8710f85210643888408f5721ec3d5472f90d61cba411c86b10451d8e4358762907721dc7dc472b90ee1caa3fbc87710ad1f7e43b87f68f7b1f7c3de47af8fbe1eba3cec7df0f3920be41d882e903720ec40d4805907620123c2c83b0f09215642f8854909b217c426480390be200a421c85f10851cc643e8730909f21f4427484990fa21223edc7db10b920e63ed8838904f1f6c41348118fb620423f4c7db0fd120de41b885a906b216441a482590b220923c6c8590f191cb643c872c8fc721e43f146e590d21b92430c8670dc91cc643086e4802f1cc400b472f8e5e005a396c72d002d1cae3958016872b0dd40de82cb07293d7e07480651ebd401e0d990069f7f134c7df4f9d80de3e72789c0891e253c360448f0c9e1f02247874ebd80e23af223bc08b08ed029604280a4866f1bdc19b423580de08d223cc08b08f111f6045847c847b01bc11e423980de08e211bc06f046d08ee037823a85230224148428981120a22145c08905150a36044828c9d670224759428f81120a3a29ec6f50a7910c60388430828301b40a040a3810a028a050c0850141029e04280a68a871bd42a1453f8dea)) (q (ReplayFast.packedGroup 6 0x381a011c0231271368e1c78f3c9a5f0e3c38e4911916a040444548fb90821f2a460c2150bd90d2604580870b4e167210fc6c109f5008e4608891043e008c44488db069246cc69a892a869324440b28348843f2244011808b010e087c4448901236634d4495826f06920594488859f0dd21c5c042802f0036022433a891f082e23ec1fe808f1a5d34d63378d34843f224401187151112087c2d2891102ca0d246d5892a869302240438348843f0da444488fb011e2404042802f0036247c20b83fd1a6d008e05f80bd0176008c042801b005a021c0f581ab034e435438a85a7022623ec455821f1b45471e43091c59036149a8e1c81b10c1353e2d684b49a8f353c6a3818b1a05470637a8716a37f19f438e51bd8bd246ee42187b8a373021404482fb0f9946de184832aa36b1a3441b875a927718ac31b893aa3631ed47c851af8426085445751ab842a469e2e785e89b47022c04491b3122234d41098da31255420e31985e89ba7173c13786549b8b118c2c148db8116021c2d188da9b5307ac0d34da384de34f62318dd2928f173c137892588c6195a48bc529065624563de881c91b714342cf48c78a0a3ab2462cf69067122f62c285b10e3d049e09389389173021400d8089005a1c5c44dd0c305751f3633b82b88f8709bc1bd865510aa1f32093c12723651f0642185e6824f1f0446791a7124a049c444838f0e2a226c3e183ca911b085489747c3871e02ec01581410112021c6e1871d1e7a34d436187c3111a231446388bd0c5609bc0b28dac8f8700b405e80bb005605041c78f3d047a370c04488b906ea05943e18914917300b405e838f1e7a08f469a88b9128e021c315822d1b4d22e601680bd071e3cf411e8089010e22441378da3067a36a23e0c92523661f0444dc8cf1b8a049e8d3812711111f0e315822d1bf51f0638a808501120bec15c41278f862494467802b01760504093814307a61c548d98dc30112021c69a82fb11822444448892b02ca0d2613783691b51049e05d802b0282233c49287c311721c54093889b06920f2448b8293210634d469e87c111b62302841c0bd05fd245e6e190830e4a245a841c2fb1121245e46491ab122d0d2601580bb0282370c38a83491b5734d48d94349810a1c5404482b91182049c18786fd1a7a1f041a483d302962244044808712220594385892b04de36aa6e1c08b010e36ba69ec7c906ee2244137892a9a6b022c044908291733e6445c91b1010a021c69a48b9879a0f2c0a1833911720bec8d948db8dfa370a45cc01b110b00b411147c39172469c44280bb119e00ac0a0808b010e1f0c6d788da8f871bf4187812702ca0de43e587c306920d9c4714925817600ac0a08d3d124a02f41de85590e3d24968d38889119e00ac05d8d3d235e05040a5857b0ab20f341c7871b124a46ca44dc307061e0c2c19a889aa3671c94499492582ca1a4c34c88c1061e1bf41bc87cb120224ac49285030ba220a28d8c36906de226a8d7c02b017605048d4891091b71c9c46d4d6f8f921f0269ecd3d234e230401580bb0282442444489011ade15cc4784d6f810a021c1b48d6ea35705941b48085010e365c68b818f1a8d370e1b483489b731bdc38b4d3d817600ac0a091a9234e233c09380bd0286370c1c783bd122246ac1e987171a7a230418786fd111205941bc87cb0f861c2c1a44d3d9112021c0b28d3d0e121c946dc86c9126546b627d84b49b87050c1e68143234e370c45cc7271171370e6e188858e4e22126e1cdc311c546ae015801b0dee1bd409251a98116021c289859e9f4b00ec03b8fa510b1469e49c91a7127202ec4678127017a0214043838f077a07ac0d380ff0226230445586fd061e0d8c1958f6b0691469e8d191a583d60f328d1c72711c537164718391118134760c781891a3934f604280871b6634f40c58dc4a3431a4c3694daf8a2616f42d04d69817607b269acdaf1a6a06346b44dc3810a0d9c8d191a11a6a062c6e151a3810e36bc8d0c391119d35be6b78db3031a34f28cfc2dd03fe08da8cecfb51eaa3d9a7cbc1f71f3a0b5c17e821f07920c447cb8334a3370b5c8c6519980b202928cbc13d0a1614ec80ac563202a15928cac7c706ed464e10282070de5464637982070715463e04082c10eb546360fb8236a317019c0f8872aa31317e4211518781d21cd28c2c47908fe460e2d29126a303020c263883aa2ff0a94052517d83a20e040be517b839603328bcc1cd0199397e72f84511ce545de2708434a2eb0b54151917383f20a228b8c1cb05b20f241de516fa2de32fc1268e04a2df0984123825f19512b4e31a862f15a5189631286290c3e2b3a8b2c06d22c943ee28990faa2db173c2f5516ba2a60334043838aa2d312142418d06a17b42f420e51678cda19c423b516580e2159a8b1c4e10e35458601d84850125457e2c08464a2bb183c11e515b8ca2119a8acc2d90779455e06d84bd0e69405e0259016a2ab1944345515381120b7c06651519dfa3b2c8a7c6710ccd1d8622a85250ec201da8a6c0e501d233da3b0c7610209452e25480a50cee13e239ac0650e693ec60dd81671f6204aa8a4c05f006d451e2ec86f28f270b2c0fa8343045e1e4c1cc5145858207cc14a8272a28713342f9841ea283032c89fcfeb046d44f60e780f3028144ee2ab84df0869447e26c911e8f63) (q (ReplayFast.packedGroup 6 0x1ac9108537190235ac2228d6ca4771dcc41c85b6a2cb24cc3875047a2ca48ec03790471c26390e1248e42a08f01c40378449208d459629a85b122ca01c40358cc7199a151c4835247888e114c66b523b9c760314038923b018a01c40358cc7199a111c8378cd0a47741bc91d4e3b80e238ec9238449088a39ca923ce6708b63992920d2411d02117c741524188aa115c74a5231887e112c2248e8aa44b1124222844b1d35486e10c832f240746ec2f64e49818a128c91884f69c7701c40358cc7199a11046654d7799ca10ec66f4d638d461c726b0c0290032355e37a8414925f030c1814535925e355c0148019248e355c6bb892f1ac63584062806b198a2d8421c8ccb09f6246c1fd88ff0a6a1b1a6b1cd611ac535e6668843d1989358e49a806b1af233426b0c071005200646b09247247135860148019248e10fc22280c500e2358427d92369ac301c403792371c1633763668e3a925f35dc49a807100de480c66e844b089239246b089212436241c37d870f10de20fc92786190d3224ba66ed203126a01ac66e9225124218a46b18ceea44b24d4062807100d6486c483857119de484c27d886699bb480c6bb89351aae01b4035861b1ac6322466e85311ac2248490d89070a9a1544387861b0dea01c4037886f107e493c30c86f30d460c1c49388630b9e246a6b0c41b1ac13376062806b19ba336c2d4843909ea33a2901c93500d623fc2b992032442336c1fd891aa40724d447f85731aee4884724c44b087e1114062806f1d163a1c70f84fb0d9a09247244d779af635dc062807100de489491b92391c1a13ec36692029af701c40358cc69af318d448d4d779aae01c491085371cce358e6b189349ae71ed48db4d6580e239926b1c5711ac3486c4834d5d9aba116c22e8e949abb3a4422f8e92925f1c944974d579aae01c46b54d57818a01bc92884450896355c6bc8d6109f6484c49085f9248235ea6abd251087e355c6b28d5c9abf09246b14d57887e359422484451ae635dc0148019004e357c6ab9221044614cc76a8412a4a71c3c398886ca4a301ac640524f87e2172c2f3891aa49b1fc47b68ef11ede002c095524b887a3362924c8370d19491e29b8414a48b1bb42b24cbf997e32a2676c6f71d6d337606280c100d614ec285850d0b9233b421d8cdc8a1301fc28452438ff21e42920c6c50492359a91fc5a92211357e03782431abd359601480190dea10545d14d5d818a13d427d86cd00de48f46ae82491ac948f625086c6a47748ec22f84491cd148ee733844b1ced48e691c8457087e39a291cce590896398291bce65087e397271dc2491c754816038806f1c1a094490286cd1cd1411e9028e0c9b370ab41114d23831e411a68dcd1b1b3606346914d1b831e062468d523589561c5a63bc5a518ed461e2398664991719e404f84b898ff0f6c2324c7d8376461a63bc0c1004a3adc0bf4c7598ea31fc639818b18f931d663a8c77031a322a63ac18f031231d2919c2190bd948c601480190cea104a823c093208e0412440c06b00fa020c4408c7909363322441c7350af6220a917c2d10586334c3618cb4a45b120420b522b8b9a179a914c2fb07a5489e3518618a44b11142288e58a44716946dc52218052006420a4cf1888a110c67850bf87ae42fa90fcfe90651381e703912ea43b1c047a7521b80e201b42858564a4331f8c2005217818a13ec33a84f4997f08fc65f52158b4e05d40d4521380e201bc34c8616a423128438b520f87460f3a906c5a70e2d482e48a8f94a41309241218dd8a40f0c441ac520580e201ac6639203849238f210fc0c5043d4806037806d07520d6a8ffc01f04693f663a187f1088a3f62104c6ed0de208228e8d1d105213fe606a81bf031a160481a8ff923d947f62d381aea3f70f5c21d841ca3f30084014802f006a3a9c29f51f79dd610c28fac4e1086147ce303918ca3e3126c8f7c3df08ed47b6073818d02d147ae2c98f3ea3d3080411a51e788ce1a2441b87fca3cb16040b5439b838a0b4c1cd51e3837603a409851e180ca070c3ad51df8a2a47761f686f2a3b70b2411751d9838204c285cc5a508d642e28ebc4dd0cba0fb423c51d590aa20b28e9c84f0f6524ce37c86fb0dfa1c943938932a3a30c641c34933926624bc59b8a3f162e2a7c82f83a90b8e171438e86af0199178e3d987bd0e6221d42f1870ea39f01bc11b802d01991e0618781651e4506563c08194a39b1a6438d51cb8a161bca88ec3fb122f173c2f346db8db61b7448b505f87521c7a7d1c5130b32447c2b44e6387f218d42f34e2b8396454a6fdc1ab035201540524da98916369e4028844929f173c88e8652929b173c41e884f0ca5252e33c809f05712526045808920bd24667318cd3087e39aa466cc9f1c1610fc706488b804646e4322888a919337e470786511c31222e8e480bd005a08d401191b9111623244a488cd129d222e392888a919b0da41168e169117472405e802d046a233c01181270112021c4a588cd0e0208b41878e171bf6369c6c3836106ea22d470e89450b9a25346e1891902ca222c0898da8929b252c05f808b005e022421b890d1c46153c2a68e2b1f461c6433f894d0ce619a28e4c023237223d68e4894f0c8223d28e4c7250c7e23e288bc5cf0bd2381e88b88469b5302140438da88047008c4674dab8ca2) (ReplayFast.packedGroup 6 0x1943d852b78e4a2cea95ac3fb22d935b678d832e8a5b35b429652b383fe0b7414852b181da0492957c1c703d94ab61b18060a5570094066461d8c3a381a8f3c4c923cd4aa602f8412a15f03448574f5d837a3d7275ac1bd1d6949f6025927c9af303746bc4c8181a2320244dc71111353f6606d8fd8a54f035c0ef479383821e4a8cbc57b232d432e0e190ca9def036c77b52518dde0e1a6aec4e51ab9412604290489acb039c6b2524b808a4942904c24d241148e60339238a483019c9254e5988963962918d231248147960df91e4a3971bd48e55189899a4622569c61f15a540d606a9034a54b0b648bd4fb181d23ec2862c0432189423e06a908e84e30b2c138487b81be21ea3abc4c50ead21de166887690e301a44384869807621a294bc5a7252d4a2e2d1928aa4d7017c9355221897a4882642c1d319093fe60218ff8991716b464552a38c3a44ba8aec2e522b943ee2d390faa54307340f6412980ca04a242cc0cf10b14a7e1898384a3d7074c8f54f5b8c023d6a94ec1131e6d42ce0e990b2a04f01548134f138cbe3c4a759c2dd1d654a6e23d84790a1a0f7c2a05299a52a234294bc1750b394a5603f808121c94a4e271929185c20332947c5f90c32248a946c219053d4a2e0ba9256a51307dc11a528786320d52841c21721054a161d4871c911b188c446528385ae08ea940c269225e49fe41f8798a4fb1494083527b80620074112527983ee08e28b3d1670ccd3d567aa8076a4ef0c4c1c3442187ae108282ad05502c149d626e82e10cc21ac28edc1f523b549ce28985bd0ac149c62de9126a4df016c092526d9ce239f43288e32a44b0ff48b64d5d888a4982433cd5d10cd215e6ae8ceb10ae33ba4b7c9e9156204044b74d5da44a357231fc63f0c7a2b428f5c0fb23d541260359048a4d70a8c931c1f90445495e286859aa24b074c892524f81aa130c77d523b8de60f8c91bc5db006d48be1ee8ebca4430f642418464a42f180c8fa4f0d83fe3c32908c4a109f9256e07d85971e7d255633885dd08e219924a8c95b12a2085c4aa495b842608544ad507785fa19dc181504f951215bc550502d83ee08f27adc6e70dda0804729c2d7046d39261528e3b80b202826cdc07f01d206ec7ad490791fe15bc4834d7b8b5a06ba6bcc18f24c535ae2d4854099bb1ba42b44ccf8336028a662c19b02fd330e28185269903010c6404c8d8afe1722642c59502fd31e62b4857c98ef1a4c38d48bb831e220e068904e91033bcc21243458afa151442e421f8a9e48ec6c640619af6087c036806b0032009c66e8c8501ca018471d8ccb087212fc66283450386153c4408cb51106010c0248c791b363252441c06b19ba087c0368c8501ca018471d8ccb1af612fc21c8cc5068a070c2a78881196a31dc3b58f5124ae4884035806d190a03940378c9f0182147c082818703da0f242bd835b19860d0c45d488180d601b4642806f193e00a400c82c301c21cd4441922d11010d1666e806b1af601846658439198a110c71d856b00de327c038806d199e0d1445f835b0e32334c1ac85f90dde18644904345926a01ac667806d190a01bc64f807106860d14661870f10de1c6441f8cd30bf22484927861898ef33740358d7b00c2332c21c8cc5088638ec2b5821f00da3214072806f193e01c48568cc31b1a333c49a871919a617e449086190dde493c1ac8843117e21cc1a2870e80c3031427a8d7b00d635ac66e8d79018a13ec5b08c7718f2018424986c698ef129c062902c80c335ec0358cdd199213140418481043e35ac662804b07ae35e40368c8501ca01bc64f8b61018a0184729921709f648bc3668c77196a323406981bb0ea935ae0358cdd00de327c5b080c51c92128427d86c720f235ac6684e5380fa01bc0358c9f0186018401387f90e921cb4925846703e232bc3278c9505160a4c151809501a632d2724c0c509e9390625284f499bb35ec222807100de00640138cdd1c7648dc6178e11048609246f28e41244214cc83b822299bb35ec21f80c500e201bc66e8029003235847249211082538f6036815c9b1b070c2a7812a9af701c492b806d1b1a01bc70689351af638f41c7834306b622fa71ec0711c7a394c1e4872711bd35ee6bd807100de092470652698492388a933c4911d7e499688a8410a4c70a6c0485261a4c2114422b8e92a4c339fc22e8e82a4bf115c61f525d8a3e104292dc51f020949662d284b4a4af087c07f806d00d6055a63bcc770d8d49560388019004e430c5f74ff9831e3fe2925c08103ea1cb27fcc0d101253596021818d0209357e3b187789a47012c7fc4c81831e414248cc04301a2348a29ac6c50e35087e062924b09f635946af853500e201bc036806b00c200645b08c81198e327c6428cc5099635e40e1854f07ae087c3668919196a17e421287f5247231e481386c6a49735946af807100d6331c6628439199548e603e82c301a61d72902c07100de185272cc443249535960628d6509f648e49024d659cb2114491c8d64a4a30a6c04a4e59a472357c0388e58a473111421f8d5f018a01c4037923719bb48e47058cdd09f5427e2d988390ee5411e84f87f08e6f1cdc2764ea584de3a926b6c81d0f7a0cba6b5c24b1969357e9108d6d00d6411c062807100de14dc6408d6b1ab6112c6b884fb0d9a357a6b6d04700e2)))) (q (q (ReplayFast.packedGroup 6 0xd8c90f504fa75a413c9818a9f257a4ba42e793fb26d6500c393937b133e2a3c50e82190a024d22a01cb190a024f2a9fdd34702ea4ea29e5ca4127f64c4a9d4c3b3268e4bfc38e816d0d3e1722827c6f706264f2c9818a9f20c64f5495e904f0e4e272c0898337042a3c149128163107a3c949d4504f953a2a3c8278526a7ef20fc40a91a727ee14a2295c9150a554f769ee916ca7674ecc3d95401a37645b29ffc3fd07f62aaa9fec4d50b911cee39d883ca79b1c0c9e651c3a38614aa9f2c46327c94fee38183091fd1149e54a85271501026e04d8d7aa7f3137c38d53f781fe082c19b53f587e217aa9f9c5cf0ca94fc614f93ef234d46468c89360a7df1ebc423432b8656218a98ad3152376469a9f6c219222d09ae93f826a8bf708b42fd53eb8e3a4fa6271871ea7cf136c2e453e5a1b64f8e8ea8652a7c300d428e52db8a564b6c48b53318c4244ba661c219264d149e23183fd1986149c40c816310aa4cc41c553df87c6104a9eecf2510794f6e1f48436a7b30ff48e253d7862644aa9eacaeb27a71c9c54053d18b8a1c6a9e7c2e523d14f3628091c6a7970c4c0ba8f052793044c19b53c7819213d29e2c3a3253e4df414553c38cfa4eba9e0c16d277f138c2e453bd8cfa34ba9ddc4db08f54ee628a86f2a76f134423d53b59ea21fb29d9cf250b094c5e1848213262d4e1e2d89386a6ff0e8c9bf53b189b611e29b1c13d26c54ebe2d8871a9e3307ac0b68f18a75b0e8c8d253ab8e1e21bc3da936e9e33171478c53a995d64e845958ead16794e9e09e835c9fdf007c7f753a5827a15b287dc5bd21f54e8e4ee836713a14e86595850316054e7e2958b02a73b282c4f3857313e94e6e5158573144146b6042808b017e46b29b5d36b2709228603088a0a7334e3c1c2456da7364e642b6539b95e62c0c2b88aaea73315bc2b98ab68adb2b242b68b189c87384c7218ccca7274e4c2c1539785aa0bfa9cac387071202249c753938b624b4a9c8c08701120e229c7c31f064200da9c6c087010a06b28abc08322ad4dfe1c4808926fd4e2e06582fea7130e8c1e65387871e1c7a979d2f3096d4e16520835f15414e0e16a828aa7031414517537f87463c7c1c4937d85c21c729bdc6fb0dfa28ba9b1c31907664d8c1ae53798b92138c38e5377819617229bac3851e261bca9b9c1051ea6077a99fc115267d0cae27f86e3065615029b8c39d250d4dbe1098328a6db058c756536b86c60db450e53698c2a184c9b3c4e1085d4d1e18c83b3070d2d161368ad786320ecc1c24acd87be11f231dcad70c5e18ec5664ad7968a18d456b51d7a586475c8e09346a3af4b0c37a85a320b2475a989d3131541403e37a900ea6cb176c37953639e1a0e129adc6ed26b54d861c5838705be0a2a9afc5ab022a15029aec31923954d6e1188618a38316a433a91c0a6b3116422984471cfd4d5e3778384a6ab15c45884eb19d621c3a9a9d32522d94d468de832ea69f168c8e0534d81fe44529a5c5a30a1a017c02d8540936314144d850e78cee439a1c6c31907194d26184921ea38b471448b52dd8a0244761fd911d238b47144224b0f8a022c3a961d2c325b94d1e84d847aa68b1c9c9a1c56f151d4d063938a98a633067c15d480390062154912931909194cfe0f581aea67b08d430c533b80be1052888c3fd22214ce613682baa66f032c17e53358dce1842999c727133d4b0e96187150e2219d48ebc71f21361c6c23c91d707d6166c1bf86f2a66309b486f532f8a021cc2984c101261245b2996c31922660e747868354a657007c7ce532990a62104446532786120ca2992d1bb065d3eae7d586d6a64715cc4b6532186320d62989ca412626272a98fc13d0ac51c2638485e8a63b1bc41c6531b8c6a447298cc29921bd4c5e1b08328a62b0c241af8328a6270c241af8219065147761f591dca62306d439a53078ade2c42982c319073a0e1a963c05701454b0e9839305258e118438f92ff25a60e3c97492c3261f2624986c72712cd4b0e8e6810125864c3450f8aa506121c041168361068e3dac8db530d82022ce452085d106be4c348db52c382021c9c50e8a9b25861744986c7b910aa194c985c67d0e354c2642288470f7a206c19686e30a554c1e96992bca60b4b4c981d2b916794b3626892cca603134423c52ff87661c7a97ec3fd1e114bee18c9146a5f30f9426c8478a58f169c0ba92c6a5bb4b7438f808b076a0edc84d80cca5ef15bc4bd52f58ade2c52979c47f09a212e27f9c08b0a7614f41ef8ff2a5e318bc3188ad8a5df214c4208916a55b15c458a48d991ee232c1af8060916f23a445b92ad11b14bb658092eb8e4a2c0a54fca9f0e521c9c59f4a9f95421c9454f52e994164b9e39389dca5cb0b5414852e380420892195c0ff06552a9e3938aa6a5bb00a496e52e18a2a00da96fc1e501994b76062847ea5b7206c42252d986ae4b5e0e780f302fd4b5643787b5102a0cac3718528a5a70e8c38f4f27a3be11fa433c5170de5215e43388568a4f140c86d8f270a4d4b4672f8ccca59f0fec62252cd89ba1b4a061c0c31fb5415682a815e8187009c0618290a1cb016c15e4f2fa1ca3cbc7c852cba1ee0af2785c3fb1e154b2627286d2a58f166c962c6e90e2d4b0e1b191b6a58320a442952bf838e033295ecb030e4e2a2295dc62916594ae63938a9c8f63) (q (ReplayFast.packedGroup 6 0x4d0e1889146853b09bc14e4a79a68629e2a20cde71a7e0a6471951d3a3a61952a1fc7bd10ea1c3aa1ec6910ccd50ee0438089071550960459424a65f07641c3417382e64cbaa1cc2d5051950de9d08560a86b0b5416d8666a8670b54144543184de0ddaa17c0c705f940d60239034a85b07e4147542b86260cd2a14c4f50da5509e0e88f3ea84b0f7c01b542394a615cc52c5421845a2bf23ecc7db0fb1507e072812aa83b0bec15e5381a70228daa0dc4e10ad1506627986d2a82f0b7c1484a119422264aa0ac65104e5504e1f58476a6271bc43779312a82304f479d8357281f0b8c11b540d833606740b0540b89be10c2a03c3110de52c3e21e8ce295f342748fa86d4921f243c5878af8a80305bc2cd53fb8bf242fa9face730de54fbe01e8076a3cf19448f3536381ca4c4291bc3dd1ded32d665a92369f730dac5494e9d8426099a74bc2131f2128464eb826f142133c674b8cf11d39331e221845d198d3bde18a8317006d39ce18d8e729cf301647dc4cb5a7de32d2739c31d006d39be26a84f49b6736cc36b4e6785ca08da6d9c4f509ae1b42666ce731cde384c72a8e67199a39e46d982d10bf206f477b5349a6c64d229f7c255047e327a9f2c12106714f2e6688e450492385a9e2c1af035a079479f53c1a73a0dac9cf49f793ee2a326a7c09f1a9d4eb609e835aa753044c19c53a38de20d529d0d10d0af94e7e5509209951215cc53d4a518ae6294265acdfd241232d24fbc36b13ed45be8b7826504c2093c64e538f81de03c437953858ce61c5a9bec31d06a94ca69948dfd04a232d29b6c5a70b314dae1858309142d4d8e1b5836f15414d26505837113b94cbe28d859aa65b0b6c18153298496098c64f49df9cc64e144e9836513bd4c563cf87869cc70dbc9d143a1873e0e82543c7251d5129e653c8571150d125624a8716954f480c19448a1a776475a44ec5cf1cc522663928aa686cf22644508367113937d60ba859e9bdb1ae439b4dd59baa37b43288df4a6270fbc9c752a39ba237a43288de2a5170f7421946538b9e194a91bcc951b9a09246ec522590de1c3a586c5030a022c328c8c30927d93c661fe8f1891b3236445950dba7de0a82827c3fb0c624712799cf4f254505b61db816d070d3c661fd8aac91830fe431c88c093630ed4493c6a10e3923a62828fe891b32364474491b8a0626c2487c5030a0a2bda383c3b526fa0e12141c2831236247c599872526821c1c59848ffa3aa3ab2454c1f91e650a0e1418b3d124e24ac392930316761c1e1d1937f0e3a05b44014283850623fc86d8706905750041944707a09e1c9c41588ff0506173c383482b91fe413c4158313115622a439292e914120e8c9bf92d31e32243a827c28311fe413c86dcf31121d413e47f882b0626282c827828291ff23fc1414587a3aa161a487c3a326fe4b4c9e0871c91ff20ac37885ab251605d42cf85c1022a16ac2a081ad09364a6a415d3ad26060a0c47f882b0b9e436c3938707933e08647988727152a243c54785050e0d436e14188ff1056413e7988b2b0b9e2c64487850527953c8e3798f018bb248da2f1c6fd0bc52d164098528917b4d9401b482b850622f45039303024220ac19b48bd85061bd45a28725117a26449748a0907463c0483183851e7a05d44f7826d140a2804231932921bd3c7e2058540968b2d145054f0d806a088a5a2c28302420cdc78281751656058c10586f5167a20ac7988b190a0a2d1441e8f251d5a2a7c8318aea968b469c31c8ac89383037c7e3492190821edc197832901fe1b849fa8540921f4ea454f48ff82ea1bd42869190917b048419a482ba78a0e8c0fc8384902f4cbc41e45278a2a451a141c2830a4e2cbc57d93d71406205c9bf816302ea2c8c415932d147120ae28183a30dfa0c243928b311e7a2cb42e88829105622f240bc2832682149a401c69f21e9149e5998283a09e43ec40188170a4e4dfc1d192d30e3a021c0b1816d0b6217141419363121e271c4c889c1132a173c28186fd11fd243e487892721ea4ada487c5cf168a43d479e88a9121e22fc49082190a061bf4184861f1e9e44ba5a2c725165224cc5048a3f0a0623fe1848f2285074dfc04393c5004e0a0a293c8032666149c40b8803209e43ec981872725d2173c54a82190a064d8c383ca1d26d61bf49a44527902e200c82790fb06261bdc9818a9f0e4e173c8318a9527aa149c28183fd0e0e4b6c2f380ff107a0cdc792936d1e09205e82788ff12024fec95e428387461c749bf816d25a6171487a86f706264f1494f9375040e0a0c786855d280d200e82790fb16062cac9d08803234a2cf42e78939102e282c54f871d0e3e19f435085b11e3e058c2c2882b105a1edc42a9313168a195240bc6f724ee058c54f871d20c619f49f293d490072cf42e78b03209e43ec9d089cb127224d41d183b3154229044018a0b04324c4c18493150f721ecc398861b10861c049128a9f16722bac33a940890070e8c59e85cf1606413c87d8b2b13961bdc54f906327aa118c1fe881702c6436c415882d1082200a40bc31327422cf41c58f0504da0cdc32b80ff10a6205c9cf54098d32473436890670d9d501e35894058c9a1852a01c7df0e8d4bbe97793f2a7f74dfc1d192d302da1c742e290f525d9178e18483630e62471c2f1886d06521794387521f8612) (ReplayFast.packedGroup 6 0x1bd45828b0b0c622ad257ac6e9039a07242b149118dd204ec2b181cd02b1241607f87130dea1bdc9c6891112092ac63758ab095731ba403680710ac92ac6a1d8126921b1a74558861b0e222ae44868b1b1216188c3198b1f28f22c8255cc5730c6e2ae2558c6f515ea2bda34ec56b2aa2186c55886230c6e18e4319869caaa71b4447bc2d90e391a7607f86e70e221bdc47b89ed11f22b5456d810112e6554c0f295550d3a18443688613085a3f5a34ec69d1f1d55563888fab0d9e1a6c96f55538e2606bc7fd8160aaa32ac4560857316652ac637a9551160a190455855518dea18dc31c8ab495eb1bd431b8af4a93b012ca4e48fd8dea1bdc4bd89f902022bca443c6f50dee23f444381011145553e185954d84de0deaa35c64d0c2517ee38085fa9d3b385c6c883431cad1e6e3cd8e9ca7d70734969537587464fac38f946b0e390e0e1c190b326e951aea359388aa97175c3518666aa933b9c30c50a18dea4282aa3c21706c20c2488b55458c3255041a686f2aa87155c773554185c647a2a9fc3a3079554f63518610a047007c811553b806a08d2a9cc6a325095176a2e8036a8d3138ca3455378d461c6a94bc473252d54d62e3871eaa67138c26d90c0a65f074c99755318d46184a91dce73247554be28994129c0b08b41878346997f381465f8c989c0b381412482431bb938166e782551c09321e031806500d2321aa96c715035554aea6083a910061c72a94c50b027a1592a93c71b20ce1c729b9c0e5036a4dcaa92c71505710c1602680a4854f0a9c18250fd8a1643f239dc5030b9e0ff42f384630e75546e02e853a9b8b14146e2543d8ce60a041c483850dde03e4642866a9b2f175ca1e4d17aa36345c0c68d96a4eb1b0c93a55238b561502a90c6912181547e04482e11f1d547638981a8aa37063c68b5519810201fc6d6551785c608d2a8ac1b701be1d729f4d3e90d61544e1708290a91f1c04116948eaa23134c21a426184c2544ca888e45047e385aa89d51304ae09146fe55139bb2092c6e64261aa26098412d824f1b95544ea88824104a63812a88cddd1b9e091c6f3550fa8ce1c7a6ccc5a90a8534861fc85e6979734845e5818f16ed34860c6818916f1346668c818d0312348268ccd19031e366268fcd1f1a11543675e8d4b80423b0a68fcd530316352a68bcd1f0312345a5a5c43b0a4a25aa31ec63d1695542e00e8ec29683084c10a8a0e8c7b18ac31b863d16812d2e5a58b490c4e2d0a5a5c6230c662d2aa84c639169123ce32888f2aa0f00fc03b5505840208daa81c02f0825540601d8090a9ff03a409554fd89b616548f750a583a20e0485253ab8ae21bec320836f275553ee26d91eea9f3464c78754f7859e20eaa7ac3db098a107aa79c03b00ed53c607b8140a9df05f4a75c01d29d50de61878378a9db074c0be54eb8066104aa74c03500660c8c1f147ef836a1fbc7b354e78fd21d42a72c0df03bd51ce0a0947324f5538e0ff82dd0469538616b8302a9bf08847f694dd8622016c19a54db888213a2a6cc3df2761535e33b82b6a9ab11cc86954d385ca08eaa68c101236d533e2d19270a99b1a6430854cb897a13aaa64cef7006e042c19a54438622510ca0854c786223cdc1d48f9906ad0fb6376859b0b3e0fb49d854c58b7a530e26d8476a6871bdc9a152cda59a1a5433254c183d20e9c1e854bf87120f3c0e38f8ea97b07ac1e8548d8b9e210c42a948d0bd152ee02f94249e533ca42c254b98b023692a5bd0cd09a615827b1c1c7010e3d8aa5ac1c702f952ce0708fe2a963080411c54af8c0e3b1aa56c03d01ce062406b945b82d2516c03b54ab83861524a0f54a9899647eaa53c4bf0a9647eaa52c76b1ea2041a832c06b20c9528e26283db0839528607381b302d1081e1468289040e1992953c1b9254d527e0798c848ec300f43b0501b8386406aa4ec3d70876149420041299ff2431c094549b8d261b42a4cc6930ccd495e2d192569cab0d0c72a5497842e20aaa4ac2170c39524e2eb90ea920f15ac48390f18b5643c2a48d0dd050524d621f8e8891df38342a78e14917f24d445f88eea91f0c3c1c88346a91b4fcc105826d056d480633b82fb0da1237e30a86ef06b922fe1b8836911be480445f50eb8ce643aaa45c74100ed23be03088eea3a30b848c991d0a913183c73354879e6e08926bcc0431af13f6625f8fd8a87b19bca1e4df58b4e37d2824c1d92091492e069924aa18b034486241738b4e05ca891c5a32245493618f83848967019492644b189661c542585485836a507aa41c451008201da85ecfd9088a3bc442e8013000a42f263ec07f18f952060288f34a8ff0bd4066547d8bb210baa3dc6af0e3951e6a048f3ca8ef04047ca547580ba1042a39c14528e3050418b8334a8df1c741708707071203e40bf546da8ce1c7438f83cd28d70f2ca34c2db22f1519e1d683ab0199519626b871aa8c7199c7598618a86b50d417f5461810a022c25b545f810e022c2cf4b0fa462336c5878ceea8bb39cc43348d9a63e22de378835686cf23641b3836d116d516e3bb873ea8b3134427a539ba7362902a2bc50d0a223cfaa2ac5ab022a4e32a29d2b30c265146348869d0521513e0e38f3ea89b0c7479f544ba2ea0a4406582e109ea1b52a24c03702e24e52a23c51507dd511615d82bd05ee0a42a21c1f71e75))) (q (ReplayFast.packedGroup 6 0x1b4c48289f703d2200a4fbc6250dea1bdc4fb4a2d86ce189448287110da604044c488bf03ca200a443c62516310d7e31283670e221b5c1af8887153d0d7e1b3862500c228b41938ab118d631945fc815502962dc4ac68a4506be55840f58a7e95631c4436b8a2d064e1ba45858ab102aa05246308c230aca2fd435d805115b62d24aa892ce95631c4436b832704ca2ac2569c45708ba112c6219579189d2ac65858b6b16be2d6435d8adb16920fec2218b652af22d9a522c44508a255ea516c6f7141518961b7862514531bdc97449fd8dd61c4437b89df0c92193479d86050da5242e2228bee8c5f11b433246298ac6137c2b2462586ce0f2c1d4862f06ce0f2c030871113fa1894485867d0da619346358c2502aa097c5b846258e22186c36b8a290c520d8c3124a2983961b9c9028a29019a10b45168a0c94531b9c17182e70c2518963128ad3148528363748f9a93fb1bac3888089010a50ec15c8022921718bc1b383cb00c2242a4b1c0c50dd24184a0d490b83961ba41d183ab12c6052c4fd890b0dce1c44374806f00e215a438c86d318e2186432149fb8e261c4445c802292c71ba463687190ac6158455884e11fe118be1b383cb03961c44317864d0da622fc40188ed87460ea4465d1b9004518be318836700c21c4436b862f18d518c637a857c8c5f28a437b89fb0c5e27f21b3c06106da2ee45de8a0d064e18c40a5833b06ce23b47a38bb5067e2faa318cfb9120a01841b68bb9177a283419386eb02960554ac68963148a0d644658630948b1b9c37586f50dd201bc7a3959d2336440ca1b8a2da0c218424b1c26516b118c648286f51446291451686210c6204045238a492aaa258aacec07123363d1c21692a5220556366328bf917922dc4072812d01b63bc43a18fd9290655eeabd8c54a71b111462a4fb986de2ef2506c32718d62fd47b4826516d918a637b862913d2187c4f546298dee18d43148a0c977b0db45de8bb8980303940e1812a977b1bdc50580ff0e261bac38886f70dd22ef44ef91031e76072c16c81ed05fa0c0c367806f271a43dc77184e122192ef637583c922060da437b89d097730db403086eb0dee28a44fd89ff06e218dc1b489db18d6273c1e4814b06ad28a6514836f110f07acaae436d910e0db41e489f393e628a61b78fb893e71bdc4ff837113b50db644380610dd61bdc1b6814b029207246308b6d01b628a41938bf513e649ec110810102820a4c1568355171a0b5c43491f3088a3142514c6eb0dee229451489cf06aa0b5c7eb84bb04b22fd48cd91f303ee08942f78c5100be42fc6224a298dee257e1b489fe86db1bac37b835706da27fc47ec369139d0db637583570dea0db41b08a3486db0d8c1b68a29143604040f5895e91db23f4600834117790d9e37b86e903960f2447682d906ce242e06685c528361c6a443c0ff0e261bac37b86e9110e277c8818f3b03960b64037864903da181c9c680cd0b8a4432483c6f70dd6277c79d806f120e242a443c88715ef1b0c3264ab997722f045df80db217d23f619f833d176d221e1e4871c80c32bdc4438061157223f2a8ec36f268b0da44e84ab981fe15ac483890b15721bd437b958d27394b2e375802d0112006c042943b1136008a55cc6eb0752440a485caf503d9241e38986eb0dee1ba49c681eb13be04f48818f3b263e159417184df2a39221e2b586e91572221c483890a9db31bdc4fc48fd95ee3b640f588fc9db33b649a28b189db31bd4579490d8b2a3b62030d56f15ee24342b586f50dee1ba4030856d273a2bd42b2856309be4b2aacdc0e502592ee65e186cd177156165f986cd17cd4b2e2b580ff0e22057461a8ffb1ed23b0c3268be90036014c614852525965612ac0c5250ae955be37a93a50dea15b45588af702922d844868c352b02566cace8c2f01b655baacecaf70292243461a8b612b3656042b594b7019655bc06c906f183555be57b814916c200f403b956f0e85566e5b086f50892116c22a86490c9a30ac6178c290d9a10b47d494af00be32d2ac0c6f50dee1494acd8573273a5604599559b8dea1bdc9ce8ac12b03085cac05599940608544c855978dea103a6d3c2170426270a247c48f1b4e17b2acac2ad0441564e370832895ef15ac07f8af702c1561610986f52b09564637a856cab17035c03b4af781fe5644ac549f38dea1bdc57b836f13e556462b5815b0dea1bdc2b6939d027a56361b0939aab17562c07f87131ff606bcac6558f831e2542ac6c6f50dee4e7408089890ae655caac5d5831ed22fa2ac4c7eb103d561e366864cab0b085c4db55838dea1bdc57d821713e9560637a86f718522fa402f82252aff00d420a4fc59f8a528aabec5cd1e9f3d3c2f3557b989255e602f9550aaef115422d8c42aaeb1d247fc5573955e04044b65571894a103aab7c8250ae955b63f587e0aad7129486755698e92024aab3c6f7141e04044c655658382507aab1c0db2905557637b955caac31bd437b8ab513da557e080897294f31bd437b8a7906da2792476c6eb017a50ec1de406180c22ae4476555d93fe1bd457b810112fd556e2e2909aaab326240808b02a96f2bd455c86e9296e0332979c57315f546a638986e70dea1c44044801b005e021404580bf235219ac20a92f309e9555e0298fa8aaa31bd47d4551da5be03340e9951c9617) (q (ReplayFast.packedGroup 6 0x315417d911308aa31ac17b8c3523922a2c15691aea393134c2ad8139085e00bc42f4a8ba30a115c17d86f7186a444c19d8fff18ca10fc62a82f70cee472415d889b19363af4545885ea3930a8c8d7c25917f146167ff86e70dd60bec33b918518ca2dc488986c51ed23fec34e8611057631548cf843b18d605341ac51858dee0bec21e918513be30ac34e8b60a30b114c21e8fff0dce1bac33b9185189e2d9c62886c51ed23fec0a6861106b2467c15d51858676224c7ff82f70cee01c434e8b6b0d8a217c269918502722a2ca3c8434a30b2dcc37382a5055a2d743338b590bca45bc5b486510c822d1a8b7c49725f1444e37b89df1869226e01a8021113541360d880c907ba5544217805f00ba1514a0f825d1731283e5e28bc3177e410429a452d85261dac3a4852d0dea31242079155090221645c8452d9ffe0a4c296904d055a455412e8bec8a5b117c3b587490dea1bdc067803b0122061c13286390c8209745078b052ace14b2826c0bb00e219dc5c28b8b17bf51e47644a8b8362151434e8bdf025e2a2c5c88457169d2f7e5a9845717912a2e02383f10d3a3ffc37a82fb05261dac3a48bcb17be0fdc1fc8b050e4e2a2a5efc85920522daa5e5c771106e1dac3a480c9017601c438982f70cee0a4c3598481097212dc04a88590d8a447c1f280af016203445b985ef0d122d5c32790cd038e461234ecfff0dce0bdc33b82931ed23fec761804f0576006c010805317c22f2c6218b8517461b1442f909d1d7a04ec309869d177e538c622833b02aa43245ed4bcb85260bdc7ff8ec3009e19dc7fd8f690576006c0108be1003e1bac37b82fb08a62f2c3678c61291205341ac89df185d2f2e76180210036013c7fd86e70d8a217c84e8ebd036204ec30994e306762ecc5c68bab15ea2f148648bde97673b0c0108ebd0a8a00e400e804f1ff63da438986eb02aa0d5c0d7902922fa12045d98b9904b62e7a5d9cbcb17661d2c04b8b7b04b62e0a5d9c7630eda507c5da8bbb209a2eca5f0cffb0dce31945c88baf0d8a217c84e8ebd0276184c2a28bc929c6018419d8c6b219205545f04fff8cee13943678fff089e10e42288c5516e23b0c0278c3500422ebc193854526cd3ffe7ff8ffb22264554624845d16c9455602c9550a2271394443844308ba2d9a7ffc67709ca1b3c38986eb0dea1bdc17b8fff081e3f9425a82bb0cc235841ef84dd1fb6105400f90690521443633086e70dd61bdc03884e107ba554406691f5003e514c834d32f23ad3ffe624845d16ca3da45f6825b18513f9638986f5081e017c25a8fbd87be10527dcc4e509722e1461f92f910b212146204ed9859a45526e8c17924ed373e39a84b31953004c20e4245848a379c70b824319a109166548251048a3252654cdcd04ba327a559cab31b9e09946484ab384b2096c6544971956625c408089ea997f0e2c0e8838498db45bc99493ca9453129c737494581f205f249fccbf128a28a449f8cbf128a28a46494945997e095c12e8245193924fe1258c909277059479540e981d21d2c3a3874d0eda1dd43c68f5f1f7a059a47ac4450872337a472c44f1d21126624c858b29f5234e00f957e9127251431b8892915f1bf490f489398da22bc47a894500360224016822512760dbc6cb893f11ca46e444991af1db2234c1378dd09db346e4043937e98db31b4472c8e5128931b6a638c6c9c5f24042b789089a3f1bb4a664d1b8a0215bc2944cab810a02248344c9b803600b411248e58e4e239249dc93b128931b64b191c8977b118c9f18582977319cc4a44b4984de38ba585c6791d6d2ac611a861294ff1bbc30847cd810a02243e64a458c36112c9304a2d810a006c044802d044a0ad2514c25104c609746e54a0d9d2e3ffc14e49fd9a36347a4fdc0bd0176008c1de438d8112021c1d9838c93ef326c3288caa93b7062c0ef4969a722232a4a2c9450c7223e24b1c089010e444a4abc5d72a79241628985a0864700d4019832281870aec06182bc920700cc28c90d329da166247ec1eb022a44c2452c2810c4b028c15d436b8b7a1c6a1afc725147d0c9e312836f0c4a0d7c07f87130dea0dac19383d315262a340808969035e1bdc45289de864f189419388b386c22902193c625064e0d7c03080ff0e261bdc459955d035e56543188bf491670cec07f813d02ae3da47618ffb17ae2fcc5da805316f62fb4244812886d70dac31248a5827a3fec0ab489f8dee5652312c6f714160d7c31283d314511896393835f0dee189444f8ed913ba0f3407f87130dee22cc1d381d103523fec5e588a491670f3416c806b0dd222cc96580cd0e36258c2708fe4916701ac37586e9221a3b0c00f801b282210b4066489f86be189407f86f702c2055c4fc86f70ab6227c320863713d1227e37b89e7110e2bdc38d488796e24e34632462586be03fc312888702c215640ab48878dd61bdc44383cd2206277a443c06b0dee0b640ec8887113e171406648a586d2255a443c1d901fe1c4c37b8887073a3fec76181af003a05f45e58958910f01ac44348a3854a3dca443c3a30b8a27eca33462586be1bdc4ed83cd0dee228c4529061250a23f21b3c1b903c50d7e1af864d110e189448283670e221bdc3698903116627dc1e581e905ce418406684e1141927de1b3835f13fa221a481c6250dea28b448183670e22) (ReplayFast.packedGroup 6 0x1bd437b807710d21cfc0c3818f0e9249bc8538ba8978701045eb8bdd1f3e11445bc8345868a429a3cbc6cd0d8a1b9c33b87970c26184403784d3176e02eca3c47978d9a111c36282f70f2e466c11b8bf917f600d484e8bef0be631e23cbc6290d9a111c36282f705f62f0c7cf82a3113642745e98c49222631c46058c1918aa0cec1eb84cd10ee17e43cb4bd397a631e656a8637159530361ec848723cd2f0e5fc825117c518a637a8629081d2ede37b867721ee3f6c545c08519360aea314c6cd088e19dc1498481094a3b241518fa516f50d16a45874a826718a417b80310dd604cc07582fb0dee0d144ef8359046e17bc19d80ed151649ec33b86b3176e2ae412c86f5176a2f345f98bef1ebe12fc22290bf0ee62fb440890131e0d2ede31482f700621bac09980eb05f61bdc1a289df06b208dc19d8a8b24f6038c019801d00561b9c37a86cd0d8a184442f81b1082a09645da8bf9233a2fb2314c6eb026603ac17d86f7068a277c1ab8109151649ec06b8f7104b22f5a1a2c13315160074012802b0c5243dc1a280db01ae033c6178bd9170613cc0d080a2868b04cc0758bbb15160bec37b927b17d218a45db8bd900e6038c019801d0dea057c20a8c2917861cf43b48344976f04240f64629819204cc0758bbb01da2f3c37b927b17d22a2c012802b00621c4c37482f70c5207649528c330b362f6406b8c0d18522f0c5db873d03e21da45ff8f5f06763e72606c033003a355a5dbca8b004a00ac17b8031026603ac37b927b17d203b45e78629254a2f6406b8bbb037601fc01f806301c600cc5e1873d0e861da43958bb71b1a04ac1ec818b185615146168b83086e3bf41528d969787541ca4184470d9a30ba5dbc1bb0f1a077a314c6eb06ae08d44b84133951601cc37586e90c5204cc07e81c702ad2ae6a4486070d9d18a654586f724f600c417b82fb0c5204d44ef823517d225c61218bfe8c531bdc93d8a8b0c520bdc012802b21ee321c6b08033003a1acc4b88bf309761bd4374841517da1144a418745102213ac2418bf10afa136c26c856892e31ba407186f724f62a2c31482f7004a00ac87b8c871ac200cc00e80310dea19dc5e18415157225c436784e118f12ae625d82e90d86192455c8bb70e7a541c1219483088a300c3038c3e976f192425d87690fee090c5db8c0d18af137c84d4c0d8bde1b9c359933d06763d9c059868c976f17bc6258c0d217e181c62b4ab98bde2ae43038243176d2f0e54586f724f618a417b8025005643dc6438d61006600745e18d9b0e7a12ec03186f5082a310c12e8c650d86192463385ef217e313c26c84df0c0e31646318c0703860b448c04d9b951600cc00e86f52a0e090c2238c07082a19243038c43087e313a6b0c0db185e09645f94c87804a00ac37a86e910be3f9c2be81370ad118a63148a8b00e60bec488813502b9244637b89df186118a65458073004a00ac374856b2b22244409b862921ed313606d845b09de3eec03b4c3d97d22e7c61cc061138330e437b89c12b0530e6ac1856f042e2cca5e3c54b0a8e2f1a609c6f7269230c25e9cbd30bea17dc62b4bd3981a17cc6024bcb97962d3a5aec56d16d92b4e37b89df16c12a2e17d86f7269200747618b60938315bc5054971804a00ac37586e91dc6075c0e980fc8d3b3e84275452d8cee1b3c37a86f71ac2103c7a1852d082a00d401983df2186353c09295510cee353c017803509021b3c22382f70d661a7487b84bb0d3608dc4b88a8b01b613ac40587412a0e01dc01e8b9892e31bd437b8b7116ce2d445ad85f712e11a7633b8713096a0a946a783d5006600bc01a84810d9e111c37586f50dee0bdc17d86b3197e240c0c1869d13822dc45a88ab1aac218dc4b749c19516270462a825d17dd2a2e5458c6493831acc38f83bb1382444a34ec1b120c251a40eb8c870d3a2b4c5588c651832546461e80db097e0b2c7e34ad3989e31345e08ba517a630e46098bef01b612f401e82cb03e6366a558c9c1151709745f949c181b612fc275880b1eda1d0442d85ef0bee08dca838be28d3b2dac5b38b6916ba2d8c5ab84bf01060b2c4e0452d8dea103c6b087130dd61bdc17b8677003e006c02f809d057612d426e8661019a41a4a8944479ffe2a2c296844718ca310c627844b1e862daa223c2fb151614b434e86e70dd619dc36286111562312461f8447089631145b28ffb029a2f7c1ac4ab18dce14b4362861105f62a2c34e86f50cee35842078f4309e612945ef8ec901123f6c09c86eb0dea1ba41ae906727422b4c5584ec98dea0aec44d933a97bf467c8cd82ba95a71bd437485650ada31442258b6c95632dc462a844918d5283e37586f50dd215f49d091a920ce440a34ec6f713be444c6158c2908963d0c5b0452d95161b9c37b82f705f61a74362852d13be30a4aa88ec9003e2ac234ed18511261a745458fff0e261bd417b86770d9e2dac6218ad3081e455415d910d096914b68c288930d3a01c454586770a5a2f7c5b2452d867646bc8c2845f05ee224c42f84d315163ffc84881d1141e14b48268f5f17a146be362871ca30b1a745458fff0dce1bd417b82fb0cee0a4c6248c6516e2444c207955122aa1b1403184810922007c00d803900be2e446388c5d0cca217c15d80cf09920a440d88efb07620b4c61e4a8ba30a115c7ff8c65087e))))) (q (q (q (ReplayFast.packedGroup 6 0x19dc35984470c921b3436185ef1b2e2f0c5c58c150972319c21f82cd181a313a314c02902ce009c3148b8b0d8a1b9c3668b910dee326c17b879710be18448cd8bd28f2f072c38e46298526033c7d2802902ce0a8c44d86f71936018c37382f70cee12043148b8b16fe2e1436686c5010201045c8866717264c041668b8907b201dc39e87eb1076450c0d8885f170d18a6240802902ce0a8c44d813305261acc23e852d0c52121c6218c110d8a312c01d80770e7a1fdc76c46298dea1bdc62c86cd18ba21a40c3926f15622e9a296c7130dea1bdc3748345030e21a223ec2a30dce19dc6cb866723361b0c3628c0704a231921a2c479276211f406492c302fa166a0b3c029004e018c17b82fb0cee0a4c15d8b7b011201f4067803b02ce01dc7d288690e7a061c1a28bf30d8a18a49508bfb17da2fdc24384cf17e213447f88bb5038620ec16982d117d62f8c0e5806f22a50d160148b7b02ce033c1498fa509122fb4272816700522dec06786f505261acc296840f0d8612045fd885909861a720b3c02916f6033c03e86770576018c38986f505d20a4c22386490d9a1b0cac28bfb08a211142618bed17de49542078607090212d45f1885909b20b443a38fdb036220ea014c2ad0f2e00a40b3845122aa2fb20b3c0290f2e0d1415682a517ca020401386f505ee19dc3598809030e02640cd81a1013e2f345cc81670d863ea45eb8bec82cf00f4073807109ca021403186cf09c251a403b90d71fe24a945fb873d03622ed45f584c10ed21dd441d816707263d9a404c02900e21e5c1a282ad054a2f940408085004e018c09986f50dee0bdc33b86b317b62e6401e8809003e027402c8bed17ae1384a34948921ae2fdc5f18077036213041648f4a97af2f94373866717f64be42618bf107b2298a404c02900e21e5c2728345055a0a945f2808100c61c4c37a82f70cee1acc051848110122fe43618fa917f612bc26182cd09b23f1c0d890d6901300a4038879709ca0d141568085004e04cc33b86b30c362f5c36784c128d22fda014c797055a04cc37a86f717de111440486c317f200a45588b9917b701540924ab18dea1bdc5584029855a2fbc3598133004e0d143cb880900522fb41eb8041088a12fc1528be5010a018c0c3819b03422f345cc80e700ee3d7439f8beb2482072c5f1869f1fad00a622284bf055a021437a805917b62fc45eb8417219e00a40c3819b034251a45e68b9917ee039c01e8581037e516a5ebc6f50dee120404f84eb024a202c5cc874127dd20263cb82ad17de111425f8345054a2f943598bfb17ae2f6c5f8865107b6565c240880909d52f6e02c86f522312f5e15682a517ca2fec3cb8bef088a12fc1a28085004e0bdc3598bed07ae298c5f88bd700de4fec5f14bd78e362de626d917894c7120c63c8651101320243fc84668f2f0d1415682a517ca009c37382f705d219dc5f995850d8a18a4223866717f60b345318bef099a1e5a531c2ad054a2f9404287130dd61ba45314345855a0a945f28085004e1c4c37386eb0dd20bdc1748677015e02c406d8bf32b0a1b14223866717f60d143cb8a6380e2134c42f916f219a4a940e38cbf17e216645fb8beb14c62f323cbcbed0d8a2fec5fc86b317de0f5c8a185f324921fca1a2c6f52ae1009e17b82fb004e035c0678bd71f3e2de2013c6770f2e0d1401384470d8619245ed82ad17da2fcc8aa890a97b7018c38986f505262f0c5f68bf317f6103c22d8445090212d45fa8bef2a86181c7d48bf717c60b445bd8039249e06e45eb4bc38e261b9c14982a31fca199c62184b91822312c22282cd187e3ee430392f90e8e300c620879f03ea5052013c3450f2e1bd417b82fb0526009c5f98c431f3e0a8c02f8b8b11362dde9168fa4804f0d143cb81330dea1bdc1498bc31832009c5ed8b8510d2061c0c7926f1745009e151889b0e261bd433b829300be105c24084b5004e3e945bc40278dee017c11281f703de009c37a82a31136105c240813305261acc6ab926f1f4a2dfc5be8b75059200f403b873d0e8a1e7c408827310f613ac643864f171e02d45bb8ee50afe52b26abc293030e21a45be824d1705321e359887b09d62e3c25d81d3176d306637a86f717ae2fb45bd8869030e063c5cc805d02492f0e1a286f5055a2fb402c9119068a0ab45f6805902661bd437b86b317e22f0c03b803d1732049404f840e978712f437a8745102213ac240840e868b1e5c17b82fb05261acc1f8804117860d141568bf308a201dc3a087451016306463c8bf098330ab403b873d0eea2fcc1528be502661bd437b82f70cee1acc3fa881110f62fdc26d8c19190e1204645809d09d6049464284c317322f345fd90070e320dd45f54c878dce11ec64386670d862fe260cc57f0b2a30645e64c8788ee3b2c23d803507aa2fbc6cb8237097e107c2fb8be2983306cc37a86f700ee52b43a18b990f1a0154092818729c90d1614982fb05ee1e5c5e1804107e204cc38986f50dee19dc35984b9068a2e2c5bd84510546226c03b8745102221ec5c78c1909c631e45c484770afe16545bb81ab036652b49378b7498f3120ca654c198dce2e4c33384c3276213ac2418b88868b04cc14986b3068a111c228843f0c921b0c5f98c67189e17bc1518c151b2e0b34606d2f9181a31621a2c04118320d145f94c198082) (ReplayFast.packedGroup 6 0x11404a8bd903ca055461841e5a10202545cf804517b201ac0308149008a2f643758bbb06ae152c2a481cb185630cc092c4df176d025637b82fb2691011600c82fb008a0cec569908105f6011419d86f713be076c3898b9f012a06bc09286cd088e2ac4889412585f61bdc022833b13be2e7c1498095170643143a6878d031e00645698c2f024a2eec0a689112ade30f4a728545036251ca092d0c50e9a1e340c781b529c9025617d804506760064092404583b61e843fb815705f600643fb87a116a61e5c5b58ad303ca04cc33b8045012a226c5ef409584622ae2022c6eb0f420bec00c87f715a60d5c5a9879716d60794099867711362f7c118804500b6430a022c1e505f600643fb8ad30cee2f7c5a7879716d6037c3d08b530a6a01bc17b829316b20aec022880903b22edc26d953316d24acc2428381012a2d540c58fca913706d406f86f50dee2f6c0ce818716aa3d647af47f783ca1fdc33b889b29c63fec15d489b83ca1fdc29a87a10f2e01bc37582f70cee0d5c761801f009a08dc55c82bb101207645db953307664aca404c6f50dd24e823fbc05104d51e8629a81e500320bdc17d8293029a2b4c0a3835316c22d445b183c1036e1e845ac8f9f04d62d3c01c88ba8f43096c5b886c30e391e5e29a81e500321b9c17b82fb0d9a1b143cb87f70c22466c0a687a08fef156ca8691c915a51e5e29a81e503b61e5c03784d3176e1fdc7b4880904d51fde03784d3176e06c405d86cd09ca006417b867705261fdc00f8021046a2024026815305762ecc5f0480980423af42a28039036200645a98157025e015402e8bcb20511fde76187a196e22d6412d8b608f2f1b3422386c503ca01bc00c86e70dd61ba417b86770c222f7c11b823b010a007c1ab90670ad23b0c5b88b7316a62d9c5b785f30a9e2aea29ac5350f2e1bd49d2939a8f2f0bec609453583b614d4840815a8a6b076c29a815e8ef701843a7c5452b2109ae37b81f7044907960f282fb0dee4d245ff41e580320bec0f2826b15a604f4318853585f60064569813d0dea2d72135c1e50dee0bec0a2814d04d62eac5cf89df027a5642135c1e505f605140a680190dee0bdc9a48c3103b61c4c174829318722fa47cf82a3035e2e0c60780d1031e4314021874f13021d2c7c391db0c4609ac8d3447d8a9604ba1a2c4bf088213ba0f2c1e500321bac37b82fb05260d644ef8ad317062eec8649081173d079600c86eb05f60d64092cffb15a5009e30c86488033009c12c86f70dea04cc00c812502ce0a9404280270dd60bdc17d8293181e07cc5cf8345030e066c0f2838b179e30e40738c31029611f461382710ef641aa23ecbbb179e303c37586b3077a0cec1ac8f5f00de3f5c3b888030976426c41b8c3709b63b6461643458dee1bd40998019024a059c5cf82a5181e009c17d83450d9a111c5588c34868b07cc040820b00c60a4c6178d6103da4abc0d881cd03962f3c6198c2709820b2c3d0827082cf06845ed4125824a2f6406b802700320a9460781f300c609741218c3517fe1b34361806f185e30dc26183450e7a541ca41844502ce30a21a2c2cd01020a4c3cf883b04e606c40dc8651176e30cc26d8c2c82cf4554615412584b2009a014c9c113e50066013801904b22e0a00cc01901b600a4013803f00ee1cfc3a482931f4a429c24082590dea103c6144019805219dc013820b0576022409986f50dee0bdc17d829302ce11f440481250032008402e8797019e3e9443494f30e7a0d148be87f720ce14d23fbcbdd03162f521a2c481019e01f403187130dea1bdc37491af18762f743fb81b703160d145ea8661190a319c63182d3099e20ea404c18710d21e5e5c586cd04ba2e4223ec0890dea05440a1847d1ee2061c4348b8b171a52dc2b6447d8dd61bdc1ab89df29c625c20b3c0290cee009c10582bb00c604cc17d829302ce2ea45ba86c5019e21a4a798bb1030e1cf423e8b9725421c6a23ec18700fa062c5ca917d174206dc169883b21b2133c5d38c851759059e014802705f60a4c0b386cd04b211f2314c3e51d7911f65c18c3510d2061c5584167971621a40c3818f031a2f749578bd48053009c22386cd005209646174029888e009c2228649048609645ff86071855009e33b802902ce11f42728027088e11443618bc30c91009e23e80db0052059c151889b0dee326c01382f70d6618a43cb8809170a520c3a2881109d612ec26084bf171e49548bc48098052059c151889b08fa18a43cb80db0dea1bdc359805f044a07dc5be88091726130c7d484eb170e202c2fc8f6d0e82216e7e9885a901300a40b386f700be08940fb8b7d0d8609445c847978dea1204829848101b61acc5c2848329062e243a288110f2e1b0c26e8b9108f2365c8cd825116f91e5e5c984c309dd18a623e84e50052059c151889b0dee04cc38986e70dea1ba433b82930c5212e43cb848509123104434818724de0d145d186670d862ac4624479781b63e92314c0db0dea017c5bb447d8052059c15186771d9211f2296c0cf1f4911f637b8167193600a401382f70f2e18a423e8b8b0d8a2e4c26784cd171e4954866447d8f2e18a405882fb0266009c0b380290546226c149847d1f4a21a424081870a5a1fdc36292a11012317c2678c5a901313242438c4a8fef310c2438c588f2f059c15180290e26)) (q (ReplayFast.packedGroup 6 0xf5400780130e66341c16982c7059a12446828d0119fe11e41d3806f2a892d4e0638139251208ec6818cfb0c0a2d4a5e7c547208e52a25e6c54f08452ede6398bb717411ec60d882d3099a1ec42a78d1103a633dc8a68bcb80fe1cca3d8c4b30f6202045e1c00f19fe10942f7919e976f2ed46898c7301ae031c0fb928923e6463468485ef0c0a345426690bf1a0e017ca434bb5971a31ca5d9c867085d2ec619d8234975b183c5d5c4e1086d2e460ea8140971b09946814b8785820b346808d1509ae3f5a1e0c35300520f045c68d0c87833d0c6838d03005233e41a98d0507822e1c19d8ba90c0e2e4421c8d0897530b5c89f4b918bde181c3028d091a2a12fc1eb82d3083e2e443f84ba7a3362e865aa8cfa86cf036c1b34b95897a0f642334a7985ca1384358488185c600a467c81b5210e3d0c76190651a0e007c68883d7046e153c2f7888092b72e54682802919f206d412d824104a6421c6898cfd1a023d0c171865b1d86341c53c833b003e0f5c11b85ef12b634348328d110a9e2206440812e92b73d6c5ba834d0de63d0c68383d706760b8c53c802919f2421c0da806b0d0210e4685841f0fe23bc40978f6712b6153c8a694e105fa34440e984db21ed2e560148cf9036a01a419f8b951a1a12fc1208cfd04b6094c6898d011e860b5c7618d07003e0f5c21c82370bde181420f8d150fe21fd41698ef12a2a2e5e0058f66972b27045c9c24119f92e463ea8398938300a41c78b5313822e3616b83cd1f6d2d4e12d8d129383094c6804029805211f66898d0304b62d4a014cb7d1a1200a45c68d151a0a270468082db0d86340c0aa83031a1e0efc5c88cfd059e0cf40a48cf5038211f483f877097231b0c3028644971f352c5bb4b8d805234545c689c11a012e3617383c91f59283e1f484308d6b17bc5c68d0d05ba33fc16b8d0105ca345403282bf0196463c5b688371eda1a3434786b30d6a19446898d0b0c0e342421283d7141e13da5c6c2dd19fe020416b8d0105ca345403282bf01c2130c35c91b4845f07040328343001a3dbc7c18f87002208ba006c00b001a40c25c5c2bf05ae0b6467e8d0503ea0d0c5c4c22f0f2a478a5c3c1b5036e2e1667a83531a0916de41885b68c172dd407c86f300620b8c305823696ff183437947a180a21e825becf691d8633ec0108b770f2f1e5c67e4b778c0e45042184b7380d603325b7c1b90b6d2db604082cb1edd2da617280cc96c709346814809899613344048d1096bb092467e4b5787d23af25aac2591a052d461f191488d03226c340812d1a011a0606f83db097a01ac7a1916916a2344434081b7036a06cc6828cf519ee05340438d0f20c2536c68a880b1eda528c20f85450bf244f41a98cfc8d032d446888f4322d2341c06f81db07b601a425e808316aa107c3f68f6d0ff2202c7b7846718f20afc35986810606345438c83cc96ab17bc7b48ec31a0633ec00f82411ca633f25a8cf4322d2037c25e84e910163db45a8412d825a2d4e7b48cfa913710e444d43c5878a078a5a8d4a30a9e151c67a814d1a1d29e62658a791a2127064e08ab9956233f24e0c0291a2a0b94302918d19f604b61298d02805327040a48cf516a234046818ab119fa055468784cd1e86341c21d91fb0fe23db4778880b00520cec19f8d0505c62ae2014c06b025a04bc8a681b10382070c0438d051a220b8c83280cd1a1a136c01494b296a327042668f431a0e0554687843b23f61fc43f98f6d1de23d344058d0316a233f416885f9068208bc008812c96a33d0c6838b510676196a5a8d1e3025e33dc0d880ad0382070c0438fd71a0a34441e484db09aa53846858d0d0d6631e257acfd715771fdc67e49c19382152c55d4ad3888a11046398abb82aa343a55cd1ff1d85196e9958ec280df467ca71806f05aa0d4c55c865b19e92ae63b8883729c6467c2f781ff05ba0ec40ec83032566344435994510c9e345426786868cb7196c19d895b06062aec0e88ab895773f6ca99909a92b70cec1d383c9073a33e44ad81b5229a3d9a55ccf5f19ed2ac61238d0294f3131425f8d0b1a1a022c8324a0f8922341a4f9c6750da127060a48cf492e3165477e490783b606d40d98cf519ee35eca4f48bb9a06097c639489b9e86341a404c7191a291fde7b487a199f61e5e1208d028e9f44147c9470d819a200c84d853589aa1b4a1b6c36d19b61114743436d887210fc6744327a6822cca0f2cd171a8d059e2aa86f282672fcc5f6848916f5049609d815c812b169ca004045805235d42438d0c805312242418d0a80330bec00c809515a61bac0928b6d00523cecac84029812a00640928b6d008a2d5c17b80290d9a2dc444994b72b2100a60378125008a006404a8b5705f62b4c0998677005208c455c81e480532db45b086f50dee2f7c8cd816716b2241c01441e5812a00640928b6d16d62d9c2208b61008a2d5c17d867703ca1b3c5b8869b0e1a1d3c5db8af5157907965b68b6b16ce1104374874f06da2d440a1856514f22af2092c09500322d8417d804516ae2b4c375815102962d441ac835700de072c5db812503ca0c9a223c6490d9d07962a28630824b1bac0a5835900de134c5074095808a1bdc17d809513be2f6409281551221049617d86f7012a277c0228bd902922eec8408b9f00d601842a58549185630cc0e68124812b) (q (ReplayFast.packedGroup 6 0x2dc05980af057e038c0188b7506760c741a986f319ea146c11b85ef0c220b0c3f78c72858742fc7b38d071de23afc93587431a1a33ec2229506807f08f441c8b75007e342c161860b1a290b0e019803122ba183c32e831d0585182e15f8839006208d401f8d0b09b208f41668cff0cc600cc5ba831d176500fe11e8839057e00c42308bd3063a197c6828353007e182c68a82cd19fe3c3c33990c1046d182e019860f1756145c30580fc8cbf0c7411e883900662dd416982cb1a2a33fc307865f0587219c5d5403f86e62f4c19d88390166038c1a98cf5007e31cc7b3876b0eee0b0c27084df1a2a344416691e519fe0e0467b42c380560b0a01fcbd310720d4c18e80330056001401f8d0d170e134c67f838101fa145c217403f81662f4c41c835319ea0cec0718f671de21d0ca15831d006200fca448d14807f08f441c801d00620b341638cff1a020a044978227007d2f4e41c82bf16ab00c411a423d90720afc0188235107208f468a82cd19fe4acc16983b31a0908f641c82bf01c600c45e984d709c2138c26e8d0d1a1234446858bd5047a0cec44d8b5519ea153c80d8ef329452d560188839057e2f5411e8b7501e603dc1a98d0523a22d5244dc445113631ca5eac6ad17a720e415f802b006200145b98c73046e18145c6cb8d1a252f3e1218cfa9073001401582bf255633f41688d1509ba342c2718d11059233fc1678d05016e02cc15f80e300621aa41488373070233dc2c091e50efe20e42da4b87970e0b2467e4bcd88b62b125e5c65119fd2ede18d935b26c92e26168854f0bf22e225cbc4c3099a13246868d091a16022c42f4b55859633fa497c07516ea520c68383e300ee111422e845b1a12344c6878f5b0c0e059c219487989860b4c7b7485b8e520bfa3f7cabb1d8600847b48cfb0cb62ddc1e08d0919ea256c68147d385b63e3a3a9cab11a01108e0148c7316c633f21ccc445099a01a41668081073207140e181b91a0a33d467c82d906ce1d4c2f784228ea70b6422284cd0ea6108e03a830302961acc68785471d9e108a3a9c5f919fa0d4c9414399899a0b3404087d30ea617e41cc475381020b34266806900ea1d4a3e9c06900ea1d743fa883b0e7a11142f7885a86cf0efc03a83c919f206e47ab83668f630b5c17f84bf09b601b46858fc90fe620dc3948cff059a1e5e328868e8e530a8c5d044f1859a5052036c5ef09e231cc0368399974e33f2036c5ef097e01d403480050bf2345427182db0d621c643278d0500da3f6c0668cff010e07d475a8cf680db0b3c0368cf503820d0c49783bf07321f4c3ea876d172e02e2278c005005233e484386811a16136c7eb8b7319fa0b6c2fc8d1489671354002812d1a02421c57a441f89661072161c005057e2dca037cf4d23b50016681806f19fa00143948c72800b001420f8d0d00ea21e4684806f19fa032422d845108ba343c6838d131d8e434482085ef0c0615142ad8d111a2a33d43d882d1045e31f468281d119ed00160378cfd083e343400284c11a22076468281d719ea0d0c0e68cf903a6453443c8d09097a342c1f284c31a2a01d485687ef0ee60b0c40886b309e2120497c8ecb0d2216fc5d54005800a1e5a394cf69048233ea161c0c7077e0f0c1818d00800b107c686807500de33f4002807f0006002c67b81cf03a233d46828f55215900160378cfd000a094468940458e5221ea002c41f1a1a01d443c8d0900de33f406480051a2a180c7638d0716aa0b241618cff1a0249d4a41804520852d5606488791a12001468a86031d8e341c20f8d0d00ea01bc67e806703623dbc3a09482800b107c686807510f234240378cfd00ce06c406482d11ede1d04a4180771a0e00e400283dd085e3ea42098545247e1cd45a9c55b19e901d606d80df00e927060fc82a3051521e643c8cf503aa075c38f48818872417243cc41f1a1a12fc0378cfd036221e467c80df1102153c68881d903a6341467b914d059e0d0c5e54881883e343443c8cf9097e037c85e879690f3107c68684bf00de33f455d81c7039a072c6398cf71a22341406d854f10f11ec626587b11a11107e20f879798e63da467d806f0f2d21c61a08d028f63133c2638d151a160f9490b441f80de33f420f8d13019209248378d00883f01bc1288cfc86a31b1427d425ba3260a4209fc0dd01b201d667c802918e500fe01f8cfa80df06c4063807519ea075c688806f027e08ec9448cfb029a340c6878b5304b6345468984cf1e86181c6838bcf1a1104fe03a813919e901d609f807500dd04fe0638235003e3b0c037412f83a61c7a03ac0750bde11f430286071a2a34242668f431a0e0cec0148cf9025e34347b48cfb110234144e08d02825f13341eb80df08721ec420f8d050fe207440ec8ef1229a406c6884075818e44fa037c0c718e601bc8c68ba080df2ed46898c7300c606c406385ef0c0a181c68a8d09099a01bc67a81d5039e07246828cf719f20b4c03f80d7217e1d543ad8d071ef620dc34686b300ea08d4a7181ef19fe09c414982f105fe340203ac0c101762dd41188b5506a204fc5a88cfa80df2ed468986051a2a181c68484cd0c0231cc097806f1a22073403a412f98e6031c11a81f7174101d65db8cf880df34242a78d150bde06c40648b75067604bc3b98ef10fea3f644388bcd084a34346858075087e) (ReplayFast.packedGroup 6 0x17e411785ff1a0901be0658395058633f40068d11086e34240598cf501c602b403a813f1a1a34043ca82db05aa04c468a8cff0ee217e40374343872a0b0c67e80b319ea00fc07182e705c2341467f81c106863f7a1cac2c319fa003468884371a1200142a2842300ea04fc0b58d0d1a02032c3ca82db05aa172468a8cff0bf2476c9218394884702cc67a82c319fa108c0da88388bff0b643a94423816633d41618cfd10e202cc67a803f01c6108c2ff8d1501fa1cca2ffc0b319ea00fc0718733086e34241618cfd0bf219f40068d11016e33dc01980810106248c67f8d0b09b6165423f86630c31108e1618cfd001a344405b8cf7086e342401980cb084602040418cff1a160b842ca847f1a2a198c947442381661e5c67a42c38586003468882dd19fe0b9468a8081007e0b5c680813f016633d403282e31a0a07043ae87ff072a032c071800520221cd21cac0b719ee10dc684857f0b2a1d5c68542c3858631cc05b8cf701f600cc00e8025005600c45ba8235046e4fd4300847c858702dc67b80fb01f200c45ba86f3046e18045c6427189b624320b5c0250056001403a80cd09aa3432006c031001a33f40b582e31762003467e816b05c602cc67a81c3086e34242a780b719ee03ec07c803f01c62dd41388f830102020c67f8d0b07024acc33186f284e300c413885ef046d05ae68284371a12038c0598cf502d6406c3b987f50eda003467e81c30a9e019401f82c31f062db45e142c3816e33dc07d8b75027e340416b95050bde09c20b5c00d19fa108c680813f067602cc67a81c3086e34242a7803104721ad411a400d872a2ac468084371a1205ac68a85f9058602cc67a81c30a9e00fc0718271001a3e0a1cac0b310e233d2161c4371a1202cc67a80e305aa0b6467f8d05068617fc80d416b956234040598cf5038610dc684854f007e038c16d82c30e6a03f605b8cf7006600c4040808319fe342c26e8661052205ec23f40b7816e0e5468a80250056001416d82c3019a0e5468a80b319ea06ec03f84371a12019401f84bb09ba138c26b875d1a16344468687f507b6153c44d841c816f02cc67a80fd19fa21c468080b7027e1fdc012802b000a1df205bc13f072a345407e8cfd016633d40dd84371a12038c01980cb05ce0b846828cff06860dd405b87f702d613142bf8d0b0d5611fa1cac0fd19fa1d4c1ca80cb086e342407e8cfd0bf202cc67a81bb01c6001416a82d919fe34140fa8b8b06ea0d0c5c4854510ee34443c88777191a05aa1cac4371a1203f467e85f9016633d41ca887104e10e560598cf501fa33f44388437106a3422138c4371a1202cc67a80e3004a00ac0028075019a343426a84d11a22432c68540fd806203f4138813f1ca63402138c0fd072a00c413887f6872b10dc68480250056001425d84cd16d2345207ec4371a1200c407e82e3072a08d419d88090fed0e562f784371a1202cc67a80e3004a00ac018800500ea04fc0668d0d1a0213542688f9d1a22342c19d90ca81fb02cc01880fd027e34047ce831d06ad03f62f78d0501fa344c3008605072a10dc6848d15106b13343fbc0b319ea01fc0dd879781c600fc3994395886e342468a84cd016633d40dd807f00ca00fc071803300620cec2118d01027e08d4a7187550eb6032c67f8777106e0dd40b5857f22ce11fc3cb8d0a81fb058c21b80b3004a00ac002861b01fa0b941ca877d897603321cac0b3086e058c30d80fd05ca0b0c67a81bb00fe3424032803f01c60094015800501723bc41ca901b1dc2344207eca7f0c221bb407e4437816633d421b87f72a1631cc3be8437067600c43038f9d1a26098c68047f790e233f23cac0b319ea009401580050f291df6019877d08611e568338d051fae0d0c67e477d816633d401f80e30976137c26c84d31a22342c68681c3010601d439a80330a8a10ca21bc43709be34440598cf50976070c2698d0d00ea038c01f84d91a16020c3994437803a10dc7618c72886f10dc68080330862092467e860704c6344a21bc0b319ea038c019843705ae0b6416a8cfd1a0a33fc21784310a8a17bc8ec85ff8f2a476a21bc02500560014066442385ae0e560188bb084e30cec11c40b78efa1f5c3d381f5068609c41778394816702cc05b8d1505b634041728ab8816f20d405980f319ee01fc07b80f5007e2dd44978d0105ae33f45aa80b70fee31cc1288d13084617fc684442399fa019c266875501ae108c67c40b796aa1e44059892f1a020b5c67e82d91a0a0b5467f84371a1202dc43b4437816624bc68080f305b203d433e80cb006610dc77f872296ab03cc67b80b3125e340416c8d0505aa33fc1ba82d719fa07d441a80cb007e038c0198f7b0eee09dc0b5864f0ca215fc23f8d0a925f542c45d48358166032c0798cf7004a00ac0d981bd19f2341401492a505c631cc5ae8d008b7302e441a85b8907333e40148b6318e5197e23f84790b4a166a32ecd01049231ca305c65d0de50b0e012802b000a01d406684d71a1902ce05982a799fa08f66818241049a33ec7b48c72816f0cf468140b3826a2d5201fc03f1a2a08f43518839057e00c411b403f847a20e415f80310cfa0b4c16682c71a0a33fc680803f046a08dc860866f0ce60a9c1ce8288807f20e415f8031046a08f41668cff0cc60b1c68082d31a0a19f401f8d091072)))) (q (q (ReplayFast.packedGroup 6 0x2a9a5b4d4672a6a200a5b1c6ad0e352d7630f8e0696ab0f341e594690e3901c6038923696a705f40c181d30b3104b6264812c95eb0fa42174ad385c641b255dc489090e393a4f0c9e913c20ff44f14ab980ba412a559c4b90b4a11fc2584ab18d264a12058c575103e208c3f5878b083a02d405881de94c7132c2a3841d12b756242ba492f9faa1c7a486c7ed0e7e10740588076920f134423b45b3898e16ca47bc455254e3e14ac548f3a9ca3d4c80b48bd81ce1d8245dc4c722bd06b602d8057035903c607892e091370c449a188bc90ef19dc9a7487181da05fa42dc0ed038e05fa41cc055014520d610b863726a1093e31a83f90b9e36a46904245848a093c5594809848a2acc126824119311fde33891868fe700d4144828f05c225523f7c47321091f6625386c68fab0e048f547b18062007411147a7a1b617a23d0c1d91e7917fe33982810575047608e85fe8f330ff4a4b47978d261c723cac67705f61b5a34bc69720b51e4689687988eff0ff42f3477d881a35aa3aed4dd212d1d5e3938a948ea7142c88495290a760464086842b24751cce13683768e5349fc8d346b580b601440ae468f806e042ca43468b86223cea344ce571c660dd46da4681842e445a32ec6790579182e18890971e6e0f2c1e6835500b63e5a2ffc21d004916de268849708f50a560458b78847b08f46998d2b052a34c2259c1d327cd11f618c944c886f0bec1e5442386da114467143c586160864aa7826f251a063419643c18af644221ccc76302090e562b792fc86ff18d42f643678ce60a0433542e588e6422a168c21d02460cda164c6791a9d0b0e173917a854f015c0528eb71ef900a606e8028800f130406a84850b0205a43bf8f610ffe1d342328007012508f611e8e310532377211ec29b052e375a09fc2db0d8a0c02098c0df212904b61ec915a81fb12c433c8efd0b4a12e2062c6eb0e2d01d6236806d8ce24302012c313066d00362409028800b001400688ba800b00346398d01025a344c002823d19fa181c5d34005825a001468986cd004a13ea002c025000a01d467f808900d901d613680751a1634240068c731a1a1114012812d1a26001411e8cfd1eb604c47eb866d11e6345203ac025000a022c036cfd7054d0096684806d025a344c06584bb027e009407e8fb70606343435980751a16136c38d4075801a31cc22280751f923db44058c7909d6341c240840f0a660d146874025854e0b2417d8715025a01b425d80cb018a02fc689800d18e600145ef86051a2a0b446868fe709a234446858367058608c41728cf910b60f2467f8d05059a194434787d900490d9ea718f4705750b960068c7301ae42fc9088d0685a30b240068c730f6234441cc872919fd0b260068c73047a33f45d081f5a9be3d1a09fc12d0196344c0068c73027e0bfc3648db91a0609641108cfa827f0034639813f055e2e8209fcb750e2d01b609f8cfd025a344c03680fd1a2a17e468481f51a1a1b3476241f580da04fc67e800d18e607d416a82fd05462f3a0fac075025a344c03680fd1a2a04fc67e85f91a1217bc88f8d0b0992020c168800d18e633fc0fa86510592341c1ee8ec70866502c06593371a2241dc149866909e22f343d38d0f23c22d4a164c4c908a20f6481b8a6281fb1b0c996406d827e33f42f7812d1a2601b435986c30d9a0be417d8d151a1a0b442fc8d0900ea00145cb83bf001a31cc03182e5223e137c6858d1101060d9c68281c501721d743ea87db072e1a2c76c83730c9e50e467f406d825a344c036907b11ee0bfa036c12d027e33f417a80fd1a1a0034639806306fe342425f806d1a22090c67d82a319fe020416483670e3d0dfe2f7800505ca137c98584e11a290b9603882e5019903f62f7800501fa34542fc8d0909a6217c172c02f086104fe2f7800d174e31ca096c00d176900a61638f6e801b11f47b48ec31a0633ec010800d1a122ddc5c9400d801a256c67a400d8c36003468680fd1a2a0b9468184b31a22133c0968545005233e43f78d01027e0d0e2db8786827f04fc1e2412d805233e40dc84b31a210036172802919f200340028b75025a06e40db81b31a22341467b855f1a121a0468584db120e165423b8f3f06fe477a096c005025a340484383950686344426d8af4872b00a467c8d0b0d022df46844343868601e41f28b770f4233f21a1c4c11e86341c17285451a1210e41eb904708390b960068005028204b468083c115750b0e0e181c5170908be301864282d70f7490b413185ca18148e740fd9a2602de36080b389ae13ea037c06b1c7900fe2259142804b0b5c366823506060cec7e8400d96ea00cc21b8d09016e33dc07c80fb001a12ec26684cb098a34546888d0b0b2a182c23f400d826234541618cfd001a3444012802b007e33e401494690cb900fe03781311a2a03f40068d1102d60e540598cf5007e038c9884131801a3444037816b072a02dc67b84371a1202cc67a803f01c6009401580051fee34340988cf9036a42f46398b7309b6342c0418734826301bc0068d11004a02dc67b81311a023fdc6868395016633d41618cfd02d600fc21b8d090bf208bc682802b005245e41e48ad318e6136c99b83032312090c68586b30fe633ec41b82a317961a22098c2c3157101be1ca82c319fa10dc68480b319ea00fc03783431a2a) (q (ReplayFast.packedGroup 6 0x299c4ce952307f20da44b2808f1a6d34ae18a91289a4b0c3c18589d098af16ac2a14c3982aa3d0c2a14b699ed60d2a5a6c3bb2a692aee5b494670e3927ce1d98796937b26f42b789b491b3418414a86648467121442c406ba10208cc55d8b4d239a0554035814911b2183c5c789f31cdd2d361198abb00d610b43078b8f1d86006c5a6813b1fae1b4433a9028969b08cc55d815b0aae473256dcb2f04de299a035c42d0c1e2e3c03586d505ae196c761813d0036013c8e6855722f2056a55dc23318ae10ba404cda72b3118ee31d818d0316355231dc00503123492306c6511c7d0d4e31d8b4725e22d321a6c087257d08ce3078adb04664a14a70423395b608cc0358f89069a072c761801b019a137c307871a869b420456d8f891ff63d0c5c78f691d8a0d4c0ad860f069a0cec306863f10122aec7228d3f1ae236446e3829b21912aee4048d2b04a630946e08d671b12392c61c8abb025120265fc8c39101134ae69982531a553e261e58a9e9f0f34fc0c78dc695b7183c7f5823505c61c72567c7af053918fe56d86370c7e19045674adb9f0e542456d4f878c6618fa74ac415247e104a6e7c7251591239621e88e4883f3a2c74a84391d35003e6e7800f083d16462c884db2825146e332851a9f0b021c757851910e13e0e26182c70d721a3250dc565248a1bc450d4af195e218cc5764a1ba77251721b8c37106ca0da45494371946a0dc450d4f7b9a1e14fa202c525009610127b8c08b07862f3228dd2b30571146637983eb8a36146401b43c387d64d0a179c3c305e50c061e483008a6314c476f4f678956433a7afc36709ba43aa7adc6730bbe09fc3334f5785023e9a76ecedd0c253d5604492929e733ce43874e8d87460e12742d1d710b538de7468e370ca23a12702ce051db93d4e2b989a29afb06e40e18d7c9b2b0d046ca4f4d9cde1c6a084c109034d3cd602984169e53144c2b14f1f80a242aa78dc1d503920f34a174f0b8e3a51a438f4f0783960f2416c92070779344e78381a6928b069c0d785a7284d03064a28d13018216944818ef69e133bcc60a4f07a3fa061277fc21916b93bee63f8fdd29452d5682f83a916a93b9637786129c7712d471d84ae9dc3040428083fd23853b66a9985c89d9f085c3198aa69d9315ac0ad4915922a21926b7cd9b1ade342a75bc1d303013ad61ee8d1708613a463938a4c9cff142c1e0857b19f6343c1ee853a9c9f1a8c8604e3d839654d2719c01b2a0538c626e84769c0f1c0411685cd0bfa1124134424f88c6093a53ec6370c8229f2702d40b248937c61ee8cfa83270594a3b8f1b032537be0b285031bbb3ca41bc4dd79d96504c2b24dbd80be3ea26d4d20b10c9362e0688efa8bcb36446bf85e51b15366e1c883789b030c2c3404d758616445a2dfc513255e07b42df859a9ac3144c2de9271216a158a6acd4eb1a290b3e16782cb1bf1355e48a832c9a9f3e8c2ac90b5224d351e349836a9a631bac378825a9a2f17148b14b178e4a2c5a07ac0f5172134565a9859e9a2703e40c14d118af610bc26f93670e35343e0868119006d2fae09a923a93b706cc4ed466d8bae19b25c4cb8917d534360d994ac91ef010447b434581be0d1247ac44311e9240e23789029a170d94a474d098cde4b3262fcc5f1e7931fe2628c7e972b120c5ca4881897e2202683c67924453416152939691530aa44544a798c1e29e2681c5a91e3d34062eb953099ff033ca794cfd85f6535a67dc57b2a5133e62a394a899ef0624a504cf58cde5262671c6772839216e2d190f88343068441c41998332216a64cc66f2a4106160e78184991b0ed4a374c8780d65202639c1f92895319e0728f8898c719dca2241ff83fe493262fd2132811317637b940698b70f741f3854098b3427ca0f4c419dce48bc25a4c3d8cca19ac2709290987747b46af8d649873136488f8ee70aaa2dfc7778612896716542594c2780b63cd24edc0d113b5306624d911b1e6242ea60ac1bb29fd0a9e15682a6982707a41e84bcf852e54023f9c2890fe62f3c06586130861304602c83df0936104a607c5951dc9108e2da88310f0d0db6211836d0892110421d8cd88847108c6078455089a3382607ce7f08b6335a211c4231d013036171823a8f83173430f856f0f81301e08d83c097f716f42d1927325f243e25fbc5a729212fc633b90a097d72c2c1414be58e0238125f0c69925092f7e2e0909a96ef19dc17d8b7728391f063e08f0897bb0c1c4314bdb8f823c2a5ebd34706320ecc96c45fb8b9a17ea5eac4d705851f063e088188847108c7484bd38a1a4d2c81041938202064a1a8c4d706a12366269806b05ae3b0ca86865b00364a9486688d8979f0a3c14485d7019610c25e6c75d29912f2e2e1871a976b2ed40664bc3976a03342e1950e976b17048444bb38b7e0252336c6a3218219b43398eb29763175c2ed8290975716a429d432386460fa25d3c30b06592e860ba9360972f085c992908286eb37e41ba8e08972717343bf4b8d8752182a5c5cb550e3d2e263388eb6970f044c0b047338e3a199c1c78732970b0c3c4314b7d8b7a144c87f4047808e1004a73809296f3086441f87b52b2617a25bbc221044a19dc7d748099ab236f46958d811bde37c42428128848b09144044b7587fa2a9a5b9c4bf21792db60da81de8d7f1afc38b4aa78616) (ReplayFast.packedGroup 6 0x21961d491a4905f2b249ff8ab7158a28849bd85010b9e0c3c8e3481d917e34d45ef90468b434be42d04819917e032c0648bb48f9f2ab455e8ad512e61bfc2e68ee08be3353c6b045e38b9a1bfc7994585a22248921bdc1651add0cbe5578a7b13c60cbc45f856d2ab623c455d432f957e178c2f889e314f640dc529837b103a17c44f18a7b206e294c2f1837b103225b44d1832f13cd0dee2818b8d10ca2b444d2897314460594187891515b2173c13787c306f619f43e7882f275e161248ac8bf171a008c349895511f20ccc19a8117021653247d381f919e921965c68ac112da05942818a21061e1bf44d18865158a173c137882990521f2c1bd486582ca140c47c8d8910ca204c3e3873106f6172c1368cf491f31bbc18a87971e1e33d240ecad1134a27b47d28219122920664f4896f06de36a22f1cabf0be2278c53d8675206e294c67685e311f22b444d289ed043222fc33a85ad0e2e33b41108bf51ffe15f22f1c67519da2b0445f88f11346279c10c85e316aa28822f1c8f10a061bf42f183630b9a3ce47ee8ac28e132b0c5f08a20865f086408088651032207442187bd065a0cbc3708708a06f17c44f1903714f5416e1c78f92a09b22fc8dc82fb0cea1a4c36984f3208f519c3cb5037917e46e417d8675086e0eb4a338803283140c658580190cba252c0fc8f8b20370a44a8982df0e393e2e45f8b0b00321f344a586e70d261e5c684827b1f161c6a48ac915174d404e0a883d2a0233b9ca3150058ce2393a7ffd55b15752b3e446821505de2b3c42349e585be081c4f294f88b07160c8ea89469ed742147b58cf48be317c45554ff7917e473479e81d90cde365ca999152905b3c7c7ef86ce8be3278c5298a7b158217c434c91cd1e7a4a141d58653157e2abc8e685b10d32140c8088ad908c63f442c1861b105a480442a8ff690530c3c37e88288ca719bc2eb8c992a663b2c7ff84768be32afc5609005155e140c8088ad915aa173c7e8861b0ca619f42f892852402288c4d2830f2582251a329c5cf08c62ef432985b110a6417c511830f0e0220a2808c6371fa22b12802caaf15620ff4281900515aa288c2e6830f0e0218b47a75005956218dc2818ac307fa173437c8f4f061e28827ffc03526793fde4a389a49fcb118c4a74a7b9fca29ea7f5c8bf0cde1a4c3678f1f1a6a1c6c83387969fcb1c9c5644fdf917e549a7eec61b18bd3f5e45f946c968b03fc5a24fd58a0247127e9c8bf16a93f4623183fd0e764f0c4a74fcb80624f826e7c64d13d7255c6808ecb0cd92796a0985912111278e6e78ac68eff1dfc187921c93c327b44f189eb13c227a43e089e49f931bbc38c86669f8f0a049ab83669f733ee41c094d49f7319c423987190cd10b9687f92970dda0b9230ec2190c390b962d2847305ca42942ce4fad956a3c645684fa7917e40127d2d55f15693e8e2bd91149f3f1a8ca494f8f83da41527c4c3b50d561c727b5c5dd29853c7e337949a9e0f16f42b1410982e20422746c40b1755392e11886129c7f0f5c2004e1d86162d72703c5011709370609090f30de214f21c9c23f16b50d1e890828284570c3c1158393068d2f6e1fd85cd17b5369e04782a09b2b0c4c7464d8981fe0cd26c3c6232455359e2d1910e9abb12fc20e4d338afe05a2695c83f122d197604f865c992702b403b4c3d8372077a5a1c1212a461bc419a4a7f848e324a50bc6771b710cfe19f833d1b0d24ee6ca8e1c926b175c91340c58ce6031488043c5907a211c3e387af0f7a0f1247ad0b526e244f228dc3a327224dd20c1c505127501be28d8379030601bc2bd811b22523cdc69583391e5a1bd411180211a220dfc47a462d8c5a2d0c31c8ad48c5b18b43118ad091eb3cdc19c92791e3e2e2c07a861518d9150647a8ceb126a3a4a28dc379030601bc2bd91290de2046c79b83391e5a146c7a480f50c2a35542a0871507560eb4386864c86f3060c037857b22520c5c3788d2b02360ce4796821d006e340c1bc8c5b07ca16ac28d87150dde3cdc19c8f4901ea18541e981e9258e30f469895248c2b3da478381568a37060c5c5437982363cdc19c86f522521bc4377806f03060de41bf92790af63cb47b48b8b01ea055c7838c6c86ff1bbc3788615279e29fa1bcc64d0c9248a421b851b2a89060e03791290dde1bc408d8f371e5a1bd401780bd004634448f4888b23725012037c11b1e6e0ce4796806f0306049c7b4815c8307046c19c91290de214fc29e85a91e5a43c418b911503060dfc79b8d2b06f2285c27e8d551a6619343928b29130e28fc0b283691b69355602f90aa9a630b7c6984a1780be088c91484371aaa285a1bcc33904160de26aacbd51e99285e8678a169a67186c3ca863e86f30fc479b8989159229045998b2b02ca18e42f6883d0f8e0de41c78b8a91eb357447a8ce4942f0bec33b879521ce0ae4a2886488a371a6c161437f82360ce4695837f00be088c695837f07e2046c19c820b1e5a44a43788317117e3cdc467805f006e340c5338a5314de18d42f6884310e6211c3ce883d109201c4a5d8a170dfa1bbc1b487250e1e29b42b58e0705f619dc8788a690d321864867851a86ff3cb489486f102360c5c45f8f37119e0ce450b8a6f14a634cc01b8d0314aa1bf4105853f0ad6299c31a83f906d23ac41bf4d338efa087402f805714aa))) (q (ReplayFast.packedGroup 6 0xb7c5d850db877203321d7c35506b20ebc8484ea78e221b5a53ec72714f9370e8528dc28247048c75350d9822e088a2a1c3dd26cd102e2d485430a7a14ec2058d0e8a8716a428789ed1a1e10342a150d78c2e184c26f947ca19b0adc38482b8a14b546c29e4e5d8a1a3972806c1d901993cae82f84e325093c2e18c839d25b24c1277fd0a51f293a9e08780369cdb138c06646af8d5e1ab40664e5d8dea4d2c8064da38e4a2cc209ac135006d355e28081011aae14a2676c3111e6e2796511833293471454791491584164ce2295c5030a563e52447c09f0b5a06aa429c67519d91a9e35286a701991c2602b82248d7b0c640e983868d030fa4777461f8d2619bc4f287968c1747347368f3c87071a4c3cb871b03b20ef416f8f6a865f0e8c82f832f250908f611e8ac8865f0e0c899423d94f608f44f1832f23820e8c79e860b158243341a3896d13462aac56189e7011e173430f82190f4e0ba4a9f460b93c629ec11e83a3086d08f65608a7b13c61a0419d8ab107524a1448a860b0eb208f44b68a5313461c244f38ac50b9a187c10c83c50bd11a063408ac113c60cbc35e90cd14a6268c55f8d251442279c6d182190a1a168c1b1816312423974a67859f10a640442308f0b15891af64f1832f10ee2afa340cac114f6278c529868106762ac4942867d122a1d6435e8b8d02ca268c38489e7158a173418587c28d7b278c53d8915219a25b411ec9e3250a1a8434f83a9065e1bd42d590a10d7e1af41e781e717963a9c1108893047a223a340ca531582278c86686811dfe05945108da3861e268c4f38363043239746d18f809dff25b419789e314f647042d586810afe04540f581af03520c140c281569cbb268c5618eff13cd1a0686689e314f6294c560832f0dea2fc44b68a21061e3cac72e868106c6279a72ed0dd05f619dc72e46819586279c30f86809e57278c53d82fb21ad397634c91cd1e7a3cac87383ab09fe28a472e50d79e3e43567fb8648a02319bc34985d720223262866c32f00de29ea47fc1650a0a23fa865c30916b9432682f8bdf0b862b2e55b90368c5718ac565434797e20d1a860c05f13d90d1e37a85ab068d42f68338f049e5705948e68f3d0b620e3c7954ed9a39a1e8476c49478d261b3a0cac1950b1123fe47f8946a15b16f438f49e593ca3daa852c1652765427e68b8560a1374fa438e5095907a213c9f950898a163c8a4abc6a312ad3c2e13790de9cdb07649bb83bc92af255421789569cbb096c15c4e5b8b8a033269dc3c91e1534de69d8e5b090a120c69b4e5b9cb6122469c4d3b9a7639b42438e5ca10f0ea44fd8fdaa1071ac4390507f8b8a2d8a340c681158941dea748412a00b11cc802506f8c7a190c73b432f865e146c53d45e38a02178a834c5c10e41419e0bf88710f62009255dd55b157541861d1937925a52ed61d193910626365493b83332a7e4e24a1582a303f20b540f48199176a0a2a46cd55b019922fe45f88d89eab22fc7aa434d917e0d3250dc8bf14353e1645f8f848a3322fc28c43eb917e0faa28dc8bf0a353dc645f8f709ef722fc7bd4379917e0de2037c8bf00dd39fe45f8e7e984f22fc6134f0b917e3c2a687c8bf1a1d2fae45f8bea976b22fc5da4bd5917e2f525e6c8bf17992f0e45f8bc2971722fc5c54753917e1d4a347c8bf0d1d0a5645f829481e322fc0784f01917e3c02791c8bf1e45226e45f889a8d2f22fc34b4abb917e2aea7b2c8bf1ec92d4645f8b508fa722fc3e942c3917e0b0a386c8bf0e19411e45f93f4a06f22fca954fff917e543a7f9c8bf2a3d3f9e45f93989fbb22fca3f4fdb917e519a7b1c8bf1ec53e9645f94c8900722fc4014f33917e51a278bc8bf297d3c3e45f94489def22fc96f4ee3917e4c4a770c8bf28490e8645f83a09d9b22fc77b4e73917e39ca753c8bf21e938ae45f93949b8722fc7f94db3917e38aa6d4c8bf1fb5362645f91789ac322fc8a94d4f917e45aa6a0c8bf2549305e45f90f6979722fc86b4b55917e435256cc8bf21992b5645f906095a322fc8334abd917e3f9a55bc8bf1e2d2ab645f8ee2944722fc76640cd917e033201bc8bf006d27b645f8ea6934b1a4c14089a493d31a4c87582810dde42141c584b30e35278633b8c5e934b3dac38d4861876e4cbc38f481d8bba4ee23e7c6791b7117c67d390ea865f2abc19787cf0b4a278c40e85f1065e278c3e7881d105e169433a8db914a62b044308ac8922b0ea421b4861956e2b144f385010df6173c185957310c223c640d8d1a903b22fc53d89e30f9e19d419785a51d72517c5ef8abb065e1f3c2d289e314f619d438b881d206236e4529856d0afa2b0456289a313ce09bc10c8c17285a2fd22f8c5bd239a17c2417c8bf0d2634d43f78819179609ec5da48198cea1a4c23987ef040e204e16f87968f9f2abc45f89e3065e29ec48a881911e229ec4f18a530ada204c560882f06760ea45c68f3d13c20c2c3e793ff156e1f0438448138cee0bec5608813155a2af456c850127b2186c6d9481395564ffc55b8ac50f8214041ca86fb0b9e1c24409830f0e6120664788a7b081e278c1978d351a8e20642b6857d158226940538aab27fe25b44d1808f1a81269634984f521cd25be72785d72a9123c645f8a7b13c60cbc47889158b7a370caad950e91e30cbc4f18a7b103a294c2b68ac1105e) (q (ReplayFast.packedGroup 6 0x33060af8f1b20a90996132824d1c4611147134cbb84be09641268dca929b25348d340f5866a03d40ab4cad997633043288cac8f9f103c3e784ab2a4936ae01e803b000932966fb8dab1c0127de4fb8ca4948b035c0f14541948a1502679c05d00be0ce2659cce7196619446794d77a46235da71cce991d1e194471c4cc7998e334473a84451cd10fbe37783ee9f4709bc4dd4f078ada2b245818b19167e14048278b329d6346bc27d4d7389be10bc48185c899170b6c3584bdda28e3c048234a8195020ff45444bb3a1f62eca084c10922d520a62898f0682134ae43938108865719d4195848b8112021415d432baab645ec4d880cc8213322c5ee832b0916042454586f71ae62a7c33a92bd261a4d044cf8a4d0b9e0c3c13787170b4a2a542818165105135ce54f810919162f74195848b0cea1bdc8bd87170b4a42f2645ca9f0212214c2454bdd8656122c084836915161bf432092bd2682341c54a8503273e1c3c43785cf17ba4fda545c5a9180d04260848a9e8bcf15ec2858baa8213179c545832b0916042437e8c8b1cc64c3495e92e926822a540808309236e173c2818fe899172a2c320832b0916042433a85a51cc64c3495e92e926821c5c1b58101236e006433e948d0f712a2e8e0848a8213238c04f85ad2062418caad89b122f600646558ef7221e252c8a9810903f2322a471c67710030224545448b8e4e3ac49cf848b242219041958eb10ad6259c4cf8a81011e2fec54a846311c6046c88583f1091a200442089172681238e24585e78c8235ca245c72723fa0cac75892090ad6046c6038fa322161c541f8864111c62a0454c8a950b9e179c7f28463153e211433e955b100a466c60b92c9091547f639391fca4231c9c758832b1e624822758c7271d6132ae65580cc9d6347f419586fd0c824d045408eb1236a4af2758c6fd0af6142c08d853f07e2245c1b48eb0a36b0da42c24d73a6824ba44cf89df23210cae393832a99a7544c1a7871c999315c45894caf9992334c3288cae93bb46d44fa4863822a50ec9038d0e8a47173c7a7432b86d2190437e8e9f0e1e21bc41f832b268208f498d92bc8657190437e8e9f0e1e21bc41f832b02364d0411e8523122e227427f83f11ad62a02291c5cf0dfa20fc5c291a7149a082c72c432b90c6190437e8e9f0e1e21bc29192e90c821bf474f89dd0b521c3c437883f2682173c48b83f106552776387886f107e4d0411e889d1501218e1b192e88a47277497486fd06122a6441f85cf122e218c29192bc93bb35cc4ee520b8416445a903c31f04fa48161c58cbf10e147fe2b892dc8a43148448b51fd8c822774aa38a98a3d7016c93151e9842e4c9a8f3c6f90e1d1b7619486dd0e1d479615d92e50579421e7a494e3253d322e6458ee105912d0e9f281211aaa2d0a195c7b506120caa75ad273223e42da72dc5c71cb51af606f937282471bc40914177805605da1d8c3b10d7918b61d190868c5718ac3164e4b9d6a4a2a5e7c0cf179d2dbe2608b6e83eb0bec0fa4dc181be47920f0c0df03c12dce06b8b728bb7176c7254d318b563702298c3e10a610c0616c830092071694481434f86fa34c207ac34f01e9340e2878d028fe73acc3f947538dea1d4a347c68f04493c5e9c88f16906b0dbc41a489b8dee226a074c1bd01d132360638c8c98cf00f46334bd38dea2f4a2d9c1b90b6504c60dc8130800f06fc00348a58ce622928f2c4bf29b507860dc81e09ea73d4c4e54fe7a7223f9a7a9cf531369478e1f19474a1ef032487b51e18dee0b449ef51db8d5a3f5a8ecc699239a0eac56c86d493db3c044f651d589f612c28e8c5051709048e18a81230efa3b326a7c3b7076a353a8e4c71d0b8a3f6a84dc3a321354716187954ca3870ab405240eb82be03ac5c84a2f945e28aa504c7251411261e39289869a37040468d51b58ade27e28d7c4d528c928c637d86fd146103ae0b080eb02bd38ae1898e2aa33b075438f519b8b8e1c6a521c6fd0df2290a517c56f145d463e0bc859f0b3a1bc4997459f82f2167a88cc677223233f2715cc17054632fa0bbc033003a3f9c715827902ee03328c4c21d022e00924f2c31313ca50aa1bfc6eb06fd1f0e2e887c2a30f21c47824bb3976616f44975185a60e2bea8bdc3b72a6945e657e88f1162528ce37c8a32a17b3bb418990bca2df045c766516b8e4e2872844c3a31e7928ce37d86fd1465399688c82b69cb3046c0124ce18ad643c266bc679201d332e37a9088948b291472c8cd7089e3382663ccc71996112c73251698af6142c2d48e8d1a1e0f028afc163011a06aa6abc30b1aad23c6a3b810111e21eea4f0c8930c362782320c6410479456e1e583cd03d22ada548c6fb0df21c9c5484fc187763f028a9c05700b606ba8a6c57d02bd3f7e3678fdf0da1452634f86cea2870ee449350b78b7a42da8a0d36d216944fe1f58598a25b0c4489443a7818e0bfa09cc3a702720d6a893d2f712e9446696382b897ab48043ca8bd5086d444e36b910f89e60332886c0c903d9441631a92baa207170c38f482d8cde1a4c41650f99126186c33b8c170dad37ee01a8021044529f653e862a82df079c2d3816f1bf52ece2898bb28c5718dc320862a840f081c3344a7d8c7e2f8453e50f79ace53bc92b49ed93da1bca87ac059035d43ce37a850d0de5437e85280369763) (ReplayFast.packedGroup 6 0x1054700437f86fe1a6e55d80ea86ff03ac4d1837f066a016c34d81fd03ee50124d1c33306ff19341bf469b8dee0cc4078810b1e4518564b180230cf246b2093d4c7024d11664d185688743103c700412793fa0e84037812708b21854a15888b066a01c419c864b09fa03ac50d823d043a0d4c766855b084e055c0f48fdc88b327f409383a100de116402d83310c2a042c50d86f704360fa48fb4615881e1a6a22cc64b15f1049e4fe83a108b20ce4a1583351e8e1bbc326861306fe0b6c270860902ba05840938ff08c1350ac19c80eb0ab6155c30a871e88b301bc4fe83a109fa19342078af900b60cc4587823d01d60e8427e86f708b2059c2ab86090e352c3e3268e0095f30ccc12283151f39286e9c58dfb086127f64fe83350dee0e84378864d18da55041e549fd80de0e8427e81170c9a08f41e9815108b127060a881430ac9268e0a3856087430e8417d8b8d07421a5e17d852d81d614b455d43a5874a0cd43788f9a874b050c0a8856680e333cc03843a181d61bdc1e983cb0742425c79b875d06221a2c09e83a502a21a5c3e694de874303ac1d085bb91962aea1d0c3d30796072c075896306260e84a158eed02a2050c4d185bb085a138432486d48b77159c92284e30b7634248739186934740a473785668d2f0d640fb8a1b01e247cc1f48b7f15f1001e6418ceb18f6323c63a8ce701ce001a22cc857204a0d4e34b835308be114c22c8cd8910b2c3c91892471aed219e2eb8866800b27f463a843f1a320014442818b1a91219e43389a3006d231607294a5283d22166a8843f1aa51a6e32484fd1c011a5e1a9869708aa1134675469799be116c74440f580661052075c0eb118a03d2075c11301d51a564a283ce824317dc2078e332046048469890c10a79113e0f58b8686a70d4c34a844f08a233ba34acce908ae3a6a07ac0f501d517de2d585ad081d03d60f5811301e903ae03780ea8beb18e44e645f397aa48a2170c2e1193d14b64b1802287a30db411e4341868217d42fb8e6a868338342f98e1885f339d473084891a7d03ae6fb80ea83eb365c32440eb8a5a0d0417c81f5212e0f4434d80ea83eb14b41a082f90216045c0fa866f0d2a07a45ea8969110a1a5a34ac52d06820be4085811703ea19bc91483d3079a25a434a86c50d2210d464489c11f7a3802644c089074245d24e0d0450bbe088a1a0c1f50dee14b4890866f0682425c19983391dda1bbc18b8315022e232c7d289c103d21a5c332895508ea16ba4e0c66f24520f4c36194330f250d0637b9121138207a42be8cb100b6042c64486490cde1a441a08c98991319bc17d86c312d10d061a086d2938319bc1e980f524521b0c02d810b12d3498c3c9452d8a5a193431f8df285c338342228e1085130b84144452d8c9a18fc29647938cce19a40458fa68d371e546719027142d0d4e7458e8708ba336a19ecf9d2a2e0f3a126c05d082907d66fb81f506a6093484b833d07a30ccc18a82f9022e425c77688cb1f4a1bc437b8cc10c560dfc214915b2a820b0c772433da45203ae2be80ea849b093417cc0f503d215f465840f581ea0f32126c1f506a6016c1e881e902a2050c2b68bd5192e0f2c17c8f971382093466a862b191208f2126c3cb06b625a455b82f9077e17bc34d861710be10a43678fa50f2619d47f7823d1cbe093419e4c9786a607d41e8805b0792325c7a28c6c992f2f541e48223005a47625ead1b917a90f461a992290afa0f421a0c49328b107d66fb81f4867b32f465341f58dee07d484b83330de20cf41e5856d0afa55041a0433d83ea3bb41a9909711960ce408b8333062a3e9418b86c30d9a3e746c7857d02be07a41e494b5067a15b455b8c970852192264bcdcb06da0f7c666824d0482325a510cde1088a37920fac1f507a615f40f48a2119633cdc6a24a2180b60d4c0fa857d0ada1bdc1e5834103ee3d24171940f073a0a44302822321ce19dc15c87d9223107d61a981f514423cdca158335062e32c41e6857d03d2351219ec143067928861a982fb1442051c0a183d09b0b016c8104a2186a636140fa914d067b0f240a8856d06b60cf45104d858216531c6c28d8f97223e626c2c3530d9a07d417d805b19aa0be487183bf229a0f240a8856d25a219242f78793049a32f670f84511c4932be2be836c8533373469682991bf132b61d5870c8c1b18341238249195d18366568e2d0c1a391a656c24d19590d067218341048e093465e4341994e097c701433d9b0a0cf472a8d8e867b0d0419e8d929b0b361470d4dcb994e38842228e2486a70d4c6e58f6906a53516a38815c86a73514711864d06a637ca711cd450c9a0d4c2964cd59e1a1052658cb910c2932267458cef161e1144a888e9a8f2732c46538c890f2633526fbcf691b9535166a28dcb1ed235163268d451e0e19046f94cc182a215b46604df38ada15f4660cdf31ced0f46a6380eb81d633041e84d459e0e1904326852d8afa15b46778e771c4615f42b68cef1cee3df429682ff05ae389a296c56d0afa351467786f7052608741578df70e2e105420784a107ba120442b852c996732cc71b843f1c71389e1268e289bef15b46a28cef1bee3a2c39f8749214e216474d848109f937ce6f9825919dd388e12f8e509c03150411e4df78ada15f47458d4519de558c67f8e9b1d8a48c26e5d0810671)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17345c28a4088eb23e43ab8a870eae23e431e886d1b4611d49768a330e1e21bc3928b0d11fe2e1451f48ff8b9a2cda47cc6491fd521b63928a6c8eaf0d941bc83650ce64d3c372c6e50e731ce453746e58dca23e239ccaa1165626240b289c08dcb45ac1b48a3310da3a4418787570e4e2a6c4b38a8f0b9a08b428286e50f021ce42a4834a90db0da431b870f10de21b43e487bf1d2223fc4b48a9b151e17348e849699b36342c0b2898291ff2a546858b2491f3001c1934365800e0d92381c703146a1bfc52347038e021c0c58f437b8c463f421b2c3650de223fc47c810906f61694481945f024627f21bdc8ff153e47041bd48ff86ca23e40848a9f11fe2f7c4fe83170de2168c68a811b253523fe47f8a9e91f30d9447c8a9e86cb001c1b24817a5ea2bfa23ac36906bd0d965119129153e294423a83651032286a1b2d129066a288c54f8a5108ea0d9450d44759546205c546436586ca27dc23a94750cde1a4c08b896913960c9c4c582151bbd294608488190f81288e54f912906f726341bd4a1b8212263e4c789ca86f7042495e832706f6205e40b89a086cb0d9452049fda57a272c193898f102f287c5528a93149e0c3c38085cd102e22324c7ca6f131e2cf2101c23929c6080c67a49f7902642124e0ca41167235bc537437b82120dea4c7cb39159e2cca4c6c6490f4b3c7c99b942f21321e9247fc6f70c8e042447f8b3286f726245378b2b14820dec59c49698f6225a247fc9cb163229bc5958b3d131223fc575497f9e322c0a4a4c3b71ba1221652f93cd14311a5e34b8d0090e30c4c93b887101924cbc84145e39672178c58c48138eb2204c32f43a5874a3eb2247c08f091d197e34989490f2d190e11e83a50c7a190c6a1865f1b6e062c6e48151029e22141a945a18a1a168c2d08d668cbf263c4bf897917b626322b4cd47153d145e28b8f1c874316f4289865f125e1c7c2b481d1074126ee4dd8adf011e25e24d1c5a702ea0e2c1f6827d0a31262e57583fd25792216a8888848eb31d64114871c8cd3199c33485dd08ed04be0c081d1025d25f645280550bfd2526836871a91cb006c41447c18e4e4af41938a8f15021f0454d48bf910a08f2414c02f082a51823f9c58b0e351e962e487a48f9f530c38d469b95de2c741ca8b068d2f1a8ca9b8ad30e391a3e52c856f14a1197e2de8829233a24ba30fc6931a8e187a325c6fd0b09191e349861f8c3e1c6a30ac5cd17091836338900e8c134d84438828b818e0a2c65f45a189ce35622a0d1772a221b3a296c97d0836262a273cacd29b243dc94d444f87d23bac9ed444396123e8c52d43ef8de20fba216c5012af9109e56092f31665107e20f9359084e3a242208e82883f107c4728e8708863a02213c44d08763a4a1fbc57d1f1d0e961d283f716090a26338908b051219921fbc3f707f62bb21d2c3f907f62b7a1d0c5570b410dfe2738ac886631aa49e842b59bde2caa12dce2f1271091e15a82bd0ce6096a093ce291cee091c72840079bee001a075c3e90ac9001e075929d000d03ae0758127066246e455d4331824e001c07581eb00de044c2278157226219342ad84fd0741049e093876f000d049e2968007024e44aa0b3d00b10ad049e093823d15f20cc46aa8f470dde059c32683a484cb2bec1fb8ae282cf3804323907b0c31049e9d4800680e30fe41fd8adc800f03ac00390970eba01c410d8127237217cc1328648824f001c84b80710436049c07583110eba1bdc037904b02ce510c132c3110dee149c34741fd9292219a0b3c085011602fc8ea4071971a001e00380710d36258c3e6802281fb183465288c904be27da038c697000f001c037812701d603f40fe8167223e3b141328339066a01c4258805706fe3b32132c64b084e016c7d482650479109e32581fd01d60ccc18a8071022e3e9411e842709f60996809835282cf049c07e81fd000e03ac2158167067250ac19a86f10dde0c5c18a80711d9a087402b864d047a3ac4215842d09620d4c2ad855702ae07a4a5a865f23061a9c3f9916683fb022404289630046549430a416781d6001c216806f04ca016c7d484fb0662016c21586f71446193411181fd047a059c1a9426581d610ac13240fd800e01bc0938ec50f9e03f419c83351e8e01c4326823d074b18241a940fd824e01bc0038ec50f9e03f488f83a51efa016c2a047cf8036021404585419f5212c21d2c0eb06660c5408b8fa506ff109c7eb40fd800e01bc09380eb0dee10b421584fb04ca3df402d833106fe086c433904b01f90dfe198805b1efa10b427d86f70f6233547808f230962144c77e8671286909968b78332800f01bc4d1869b00de268c1bf80eb0c96286c003805f043a08f42a08af90749001e50d806f13460dfc09380eb138250ac19a80c1000e09941d2c3d31da60e92132c06f13460dfc3258a1b1382049ca15833501820c541118679000e08f407586ef0a822e2c3e783d30756334c45f83a4800f18fc93c864b1efa27f411e80eb0a82331c7de8d3b1fae17146788265000d2be69c584fa938301bc50d833113460dfc325812701d61bdc55c89c114462be411e901311092be69c584fb1c01270655c851523be270422c83d31efa3b4c2584a1b80de268c1bf86f706661bc4a58864b048927f676983510e35268e00d802f017e258c46584fb0c9a) (ReplayFast.packedGroup 6 0x74654591e107ed0486087806f0dee048428981d11b0a3bb20e8c6f700de0c4c08781210a2616f45da836d004a37ec0e88122824301bc145812087ef15ec885436d80de0a2c5da810f0ad20482145c28b00dd0ad60378bb5153d0a2e77691eb285507ee75592d70ac506b626b84d50e41043e0378bb5021d067e55b86bf20d104763928ae8821f01bc18989630dee043c08e93c902ea169c1c581fb035a14641f58df50cc62e244d18ba0823b067c08e806f021e25247b483f683a3473454f419f9e5a01ba093c69312dd0476776806e821f01bc18986f7021e05b49e4812703a2042454f9063142e0ad40878127153e2fc433b8a170dee01bc83183132792074410d811d210e05b44b1838b02e2067c01b82b91c56200c1458f0108521862145c10905150ad65f8867705460a2c8e686990a6a1722145c62b0bee15b42be8649074a3a2a0e8c21b00de047418989630dee44040b880371f4e47741b3412780de043c54f82830cde1e9476c8648821f01bc18989630dee043c0e89205153e19d48e0828b04f2049c8e6869910c22ae488785c90da6136c15284b0824f0744037810f153e0c4c902828b29c63bb4151862b238219242b6857d024d0a2e087806f153e0744189920506da0ad4145436d80de258c349828712aa0b460858117006d0ad60fc8eec83a3043c037831312c6009484381d1153e473434c91c1136221842e484df221e186411e857d1ed2176499d836c83a301bc01283130dee2a7c0e889e9056a0e2c65f817f1d5600cc09142b58c5601bc01281d1054609e4136810f153e27a4084820b13d219d44b182d1076e443c369867d05690b464f491bf056b2cf43048b3283a301bc54f8025024207e44c6828a821f01bc15a85e103a2481c08785bb00de0ad42f086f706260744903920529c6258c0858117006e3c041f49404821f0c4c4b186f705a2043c4f64609a12a469a2f0c2b500de0c4c2f0920523d601bc189920529c6258c37b8e590216045c78086f31dbe00d41f492270c11178615a806f004a178479e91cd0d3226c409086531e0517860379087024207e414584438c9a3402145c31305164d8215ac2b503a2046c22185bb8b5e285a221c1d1056a01bc1899205050204248c482790146046c189920510e20e04321811b081d0ce665f817e856b01bc54f81d1023616bc77683130dee44840908f0503f20a2e145906683a350ac037412186260e2c65f906680df048415a8d07024201bc089844303d6074419c444380de04844298a9e82473ba42f0412180de0ad418b8bb300de0c5c15a85a70242285c54f412180de197c2dd8a9f0c163cf48e6869910262b4c2be90d70212186c091856d02420e942218e348c1704244fe45bb968601ba2c1c6ab0d52033218acb0316662cf458c897f1fa90ad603782b52256044c0f58339062e0c5404d913104450e8672d8ffe862f44ac08981eb06720c5c1e983cd128a0e0e02b91c286f72f949de85fa85df26dc4d989b91236185215ac06f153e214c177867717e20e0c084837b239a3cf430581d92ab60ef416c82b486f70dec5528a97149e287c5428aa3151a188c2e685030efd0dee1bd832715d64af459c83fd1b0e20f43df8d0b14810dee52b8a7314b62994538837b14e90e0e54f806f10a60e0a177c06f153e214c1d081090b76473479e88130b624eec0ec860b077a3cc416c832705de2a5c5278a85151a2684554850308c6160a177d30315d62cac2318a6f13960bbc5a445bb874204244c78aa0874301bc54f88530dee191a15ac6992851074604d90aa80df01bc1c885bb056a16f46a3871f125e07441d042b587221a5c32f8109239a16c40378f3d0b8e0ef416c8739071e4af43728a41056a29ba39cc6992ab62a2c603871528511b9608489888d2f197c08487388cbf0e4432f87970d2e0b7c6cb43a183aa460c1d0469b8cde468234bc3910cbe1e5c16c866d8c923c7a2f1d193203516861d5947a86cb175c351866d28d501be1b2806f0722473479e8699142e076423a8007077911d633b82f705be399415c84a70da510b633986a3066e393a1c8c007153d0de633986a31c9e54dc38e84db075a17221b8c35f25da2cc48da8ae8866f1fcc38b406f800e01bc1b28a9f239a3cf434c881315a6365c95e90d70c36048e08483270ada08f41fd9303122e173c88e883d0dc614043e38885146a26fc7528a9280df01bc1b8837906ca3cf44fd91cd03b20ef406585c917a6046c2d08d0302460cda1bcc06f153d0dc6003836506e2204c6cb437186ca193434b4365800e10b41b2810914810d961b2842d06f204241b88d070e710dc60848a6f06e20e44550437986ca0de41b28475142e168c372447586ca0de454f442d8eae11d4216882f0f2e0e3c00385e314de29041b8c703061e0c9c5818aeb07fa2ce42e68d87107a1efc5f286231e9e14041b845e3885a11d40038757105e1f02216c36508ea1d5c31e85e30e061a6c5998a411a0e0c3c9768aeb16722c641fe842c8d3729bc2f1c757150e0d7c1b4886d14660d943ab84750c7a4bb4683870f10de20543928da322221a6c57085cd1c0d11d63ab88f90c7a11d45378b330bc626245208703121e23fc4258b2b16722c642e6822d0f02151c2fe45e394de2c0c4878a410e060c3c59f8b390bc617341058731168a0ce247fc7031672)) (q (ReplayFast.packedGroup 6 0x1bc32089d1132227541bd8a04842b43547f5410b82164a1410a84290bfe15cc10b872514da0c2c5ae9117072910a608582150e4a250c7e9410b842a042c6d184290ae6085c392835f23d2551c536936b16761ecc5ae86730f8e2cdc35185d70e6515ce10a819e8853042c10a8da300de0e8c194835f1412551c95b43fd847a0ce62b98390865350f438f42158216338c10a83a920be3cac8a1842921d908560858cfd19c60ce410182150d26544c00f80a2842b33f4a718ce30406439c81486491e7a2ec430c4203874609e487693eb17961a7c0d690e6821701bc101810b250a08541948a09042e1c944e48a6d06164fb45ae8395a56e1a8c59b43298bfe042a10ac51b15622f8482f85b1250a19f40378215042e0ca41fe86e10dc60c2c52a8a6b072a2ef453043fda7da2d7459a4395919e4322194c99d1c3a271210aca0713220854304826f13a9042e101810b033e085c194838f07461c944c3835f15d229b44e48335154e3e042b583f107fa0594976912316510ca610b872506be551c18492b716ba358c59b419f80de2822085c203033e0e5410b936b222e2d7419487b90f661ef442187ad0f8e21d42f485ed0b961b6436f83f10e1e15ac32f868b239a042c2de91232022205a085d1cd0b623cf41c78ff7164e29ac51e810b13091a2e3368ae5130633d4047826d2519197e9b5899d0c861a4c3378732872b01bc101819f132208544ea89ef12b22744047837b140a47341ca85bd2022281c13793f0872b25644ea8ff7140204bc503875902ca09bc6cf437b911a20f43df884906f5067e1ca83a30f2e4dfc0b18f3d0c8e28cc10b864316f221bc387865f033e19b48d39547107a4e0451b8f251d5a2892336ca3d21962cd232fc8172a8e28ba321c9952a8e271a1cac3a30f2e01bc503937f02c6191c1ca819f132246ac41e8f2513de27e44638a00872b26448d58845103627bc4fc839513e9187e18785cd0add0f8e10c90ca8407080c6d185ff00de2ac450189c310122b8c4c08a6707c63a5a2ffc38d1fa5080e32f8da300de080c4e1880915c626042ff83e395b6190a101c06f014e270c4048ae31302023c1018b7b0c3e4042101ca3904060f8c596465f9b460e8c03787971e7a4dfc52186470cc6067c32f46639486280c5978a39165a2c8c58885ff06121744474419f8dea0e8c9c881790b46067c1e5465fa30a1c3c43787b50bfd191e1d193911575190e04790008adf15bc280925286730bec67e8ce329c642ec49f41fd850222940fe897d003a00846b386150dde0ce4880461586ce3d7c23b460b873a10da300c67d25dd17fe4048a03264e28e22f0c3fd101217b22edd1bb246517661fc823c8a4f53a4293841284cb0b1c6f6407180e209922ddc2e7079d15a6770913e8aa701bc9a44535822a315a298ca910e1d149e08890f48a3b4ab456245198a1615ec7bd44598f8a4eb445b94890ac9047e2d5801d023e4f12227c5ab267d10a60e68bca87d716f482f43e9822a07ac34a43a1a0fe0e821f1c22d1a4d0e4608086db25aa1c3a1b6c3a320350cd637e8327a87e4c5a18ac36f00de4d12168c3a30f2d0ad63928b170ae22b1a0fec8a500b217fa0bdc7271d3d048e0e980cc824305840ae81c90281043e0e18c58821705946ee406f80de4a74037810b12c60ecc9a38eed28562f5c56b928702f607dc08b82b5233d042e03794c706221bdc1c8810b225a1a2c09e955b021e473434c8527046216f40908f3713c2285c33b8ced022e0ccc7b885af03fa022404287cd1ad23da40af823d2676155c55986cd1966239a090c68b239a04f484b81231fda180435a855318b9043e037810b2886425a085c06f07220c44a63810f02423cdc4f0811b0216045c199821b1ee232641688d07056a096c8d1831485a301bc1888fc10722043c0908f370236045c1998a17239a1bdc2d785c91ae63da426a823d209632ba090c391021e1a64037914306223f0437b83e91bf604845ef842f176e088c00d80cc82471a6418885db21b20cd2090c391021e0fa46fd8699239a01bc1888fc10dee172405f84df176e2f32087c06f0722450c18886f7021e3cdc33b811b0216045c199918d04360d642278147028a04840918d0705a1048e0378311228646341ac8145028e1bdc1b6853107c6048a168d1e306d90486349866d22ea1e4a087c62b0dee0b4403783111bf6043c09184ff298e0fac5e9856d257a4c0c193911d0479043e03794c707220b448a191730dee048408742d180de0c441c883eb17be450c7e091cf00de0c4437b839107d6441c2148bdf27b60d640a282d0885301bc883811b0af90fae1c8806f298e0c4437b83e90f6237ec1f5851d131a048a1f5d12d00dd0fa684b806e85a30b441b6c649117d0b4603786f70622441c08d8ab8856b0fac44d428b9f96080213ed1a3127108762d29058821f191c087912083a30eec86d4121905e2632087c6930fe64212078c5dd0d261f3c842406f80de0c4c8958025821e01bc18989630dee048401285130b7a50ac22c83e913c90096087806f0626258c0128385197e0ed446c806f004a365454f40258242043c037831312c61bdc13e8279004a462416880f107d2396c22c402580de048413c8281021e0c4c4b186f7004a087415482b522f6556c50b8f2705160f8c0e8841485170fdc2d7910f0961) (q (ReplayFast.packedGroup 6 0x1204392835f130e4bb4499892d14da0e4408094771d521ecc3dd8b7d1e4a1efc3c28b290a06064c0b2852b1dfe08ac0dc858921de0ffc2638d8a85df049c1778a0686870e8c19442ef941241341274127824e0bbc95b860d049d0bbe12791c1024f049c177824f256e261c976867107220e54aa594e308850bbe5048127824e0bbc16889c70432422433642ef85a2281a093c34307da049c1fe8afe824f008c12784290dfa14d40938abb202226f41c8870f13360bbc437412786121bf4011867516f2330c10c886f0f722d7438788430bd2172c67a8eb31576049c8bc868e8a6b20bc127442980462aec517839114550fb60118a0713a21bf455d901113ea27544fc861f14090d0e4ac89610dfa25d44a9896504324c8c79c41e188e60d9c7e386ed03c1093e037824f27a61904127811d0686093c047820b07da0c241b18b5d15ca10a488b8ae68853365c64c8691044222a48738b770042241c1b5852687db093c51243c5878a469a1a1c9ef049f1c9c127433787e20fda127c641049e398c1278109011e082c19b8221143a2a7c184869316ba3d6c54d8225239a3264293802129890cde973824faa3a093a18ac2fb085210dc8dc86770b420eb4386424f866e023c105824f0e4a088418a835f06124c9caa38b5d0f664adc59b87c70d463e7c33985d70e6629b218ac22104160fb443b8535062a28ec2d08f3d239a0e8c1a1936b222e28f229ac5ef16ba44bc371830926d620f451b864713d23c949c984630cd90fb618a8a2b27360e42127c08f04162744504822107da21dc5008535140a1a642d091cd21ce0d0c11e84e5049e281a29ac6fd0b9a44bc1168791107a210c134884910e617f43878517889208f21f6c9d10dfa27d49ce8584866f0cdc1f1c63504790cde4ac83ed261a2564047820b12c20c2419b911713090cde047820b12b20f8c4b0830916ba1bd44c389830cde1a4c8e685a119320cdc1a143e387c60fb61b1896087c7258437e89752646161218ac5e1264d023e04783152681065e41c91e4811f01bc04783152691023e29a806f07c629f418a85ed06320ecc2f986f50e4e4bfc38e84e30bf60ec49748a9f261a3cf404785c926ba145c0bf9250811f1bd42d1850d21e616f486e83ed133e058c0478b79043221bc49085310f0615ac9a681968bf70f8c1d983150f2e2a7a2f9c5ed07c60ecc53e83150e4e4bfc2d88a9f1e7a1e5c95e93030f821cec2de8a948bdb1c9c1f18a7d062a293497482170bb22a9a1f1c3e30a6b0c549e943e38e4e0f8c31b8535042e0c4c2f0c7b9108615ce2ec85ec8a6b0c5403792e88a4f19bc6cb94e3024d0f8e18a8a1c81e303c467a431587c6030c18a909706de280a1f1c0c3062a425c1b78a0907c62f8418a43e387c60c5421483a9250a3cac1e58b8b191602240429056885319242f943e3818601bc18a836f250a19f4320880907c628144c889ef12b220f437c85cd011e21247a087a688474eb43e28236862b0c5406143e3901244bc1b78a04872b1c2c392835f13920f8c59b4317a7ae0c5a1bdc6230bf50dc695b8b3c840b0814669431386c247a2060c31301810d962878e8c86931bc47c243438d22194a19ad1d91e790cbe670856c85cb1bd45bf42b18af61d4a153c3a906a909861979304842b0df47e441e19f720b920cfc14f1871030604380c082df227c153410b887e3112061c64102162194320810b033e0dc41d1821504c245c40b786a30d5a030a0b7c6410216067c1b883a304c245c40b78215066a0ac438c83ad030e0efc322888b1cf6371c7ee87d3037212ec73a836503c215141a143358e320eac1d68187077e15fc1bd834901861f4c8ed84bb0c8a39ec6e38e750372108c0f04261842a067c0378a2d23b608540b7864529a6098210ac37107460eb40cf816f0c82042c10a842922e20ac41ca871b0a4e0cd4061c3a3075a3f6c04380852a5a030a293c673177254cc7ee43958c82042c0cf837107460854214917105620eb40b7888b1fba4f441b242b18b5642841588395035510a6320876f02150cd638d85c506690e560d780ed284d0dee2d3867311722f0a1b8c641234a042a1b2c6410669067e0b786410216067c33d90a10c8201bc1418364833f1904085819f02de1a8c35583710d560bfca5e419f82de1904085819f0e3a0e8c33d90a10c8201bc1b2ca090ae6368a0cfc16f042a1c740cf83a307560dc42eb836528d654eca61419faa6e067a1b8cc0d0c8a0bfc130419f82de1914320816f1b46067c10b8de6833f05bc0cf42158c82042c0b7871d07460dac03781eb042a0cd639289331d520dc210ac5a7085105be320810b10ca1904085816f0cee0bec8dc94bd075a32b20b7c64102160854349869902de0a0c320806f066a0dea0b7c2150d26190408582830d420a3434f806f0cbe1a4c1418699111605bc40142158c82042c037821505061c741c78527072a0cd614182170ae64dac3219117147a29ac19a8aa70ad60fc429a4573842e4dac321936f222e1ee45738aff10861782293c2150c82042c14185270e3a08a4037868b0cc647349dd85728d1701bc320810b042a0a0c293871d0452556c32fc47b0ae720244e18ae316462cbc56d8d3c8a4f190408582150e3a0a0c0118bdf1fb510a637a850d0a4e4d7a1caca0700de26448d589d5107a3494137919486f7) (ReplayFast.packedGroup 6 0x1d04098800300ed1e167738e0e8f07385c0b5871a8f0320c45b7477f831e3d64a424757836a1d4e0a68d828e770f74126473985261cce14b92631bf11cc622a845f0892382c70b816b1c191c8638c8e088e17051c6c144b78ab2360a1aecbaf0e2d05d68879258818b05d406242f18a1a12da150c30b04264dbc17882a0840b4acc8a182051e56417c80d875906ba075c0fc8bcb19c51bf606b901882cf059c1a946e58e8233fa371c36f139d1b861b0895e8dbf1654a6146db81a2077a35fd40301251ad626a900c8d5b020483a46a7a2ba00d45d6433f9d3a0cfc49d46978ada15f483746958d2a2d0410b89928d2b2d044e64691861208b45b493168c4f189c178822d0f364c5a347c26f23a63e52345c86f041646c233dc2f10cdb084c5064663888a197232fc217140d19766d580768ca7449c4c446438c86194c672824b1945194e13192688c87393465c82511bfd18ee0348083098a3dba120c241196918de02f805923c918be07681088c3f021404584b48abb157477745fba3ea42743674367a2021bbc1b345f382ea48342f6c6eb0715178631185cd0bf9171630191768b1312f4241887c8b0b3cc491f90ce86674ac406083328adf1da43f5854f099632a46c645539f963ba224ac49309290c0e065830281eb007407a4535863a3c721fece0d0996385205ec3fd017a247a20fc41f1e86215a295c63b1b3a18ec68e8d4c8a433cac56544b78b4a11cc68a44718df61be458944599dc212d205ec06f017a24e47e9934888871f1c33e8d2f207110a6757945684b3058c82d42538c0a4a12120c241197629fc648424184a6090412c8c9c85431ee43d987ad0f8e0a848af8f92884705947c944139e56110a1f1d033082614fa1e2c21907890ef65e582b886ff3b9c62084b686571774702428986fe2cfa05ec3fd017a10a422c83bd07520a242118be123650a2619583fd003600b4111909705120f8a22cc42907fa236c22c846d8af60ffa22cc3fd017e02ec221c5c920bd0f8e0439305112222ac467888912120f8c4804429a3460ff21ffc13d250a0ea422c42a78636080415343fd9fa6154a113c05b044d0f8e10c8d56877b21942a9420788da081a1cac6a7229d0d5e110808e865701bc19543558112021415c42319ff63b0c02984b8826b39cc1aa8357046204d2195c32b10ca4d22195c32b2692023c33c848b1fa50cae1519348862f332456142ef8776443a08fc099023d0abe0438089010a54b415d42a399363f4a144c36f13b9044e349869b0f2e1c6c0ec910e813f03b408480250b5a044c144809f05463d5c00c90dc85470a24089903100490a26151811301da042401284f3055e1a4c40c82ef0f4a3c7c8cd828885df204c0fa42afa0c61e5c3758d4e854703b408481130d3650bc1448f8905f90a268ac879683571a9c03a417182e20e2a089c0ed153d0446238803681db00940768317004a03b408981eb2752044489890aa82db06ac0b640ed87c603b20d5c1e70ce23c441778fd682db4e24011867127120f341e98f111d720b641d6816d065600c4144846d019905b63388f1105de2d52076d51d004a0a8c07688fd077903b601282a30b5a0ef433c8ed511721bac0b680ed20620aba076c1eb0b5a19e445c8ed50dd605b47888ebb013e44c40d580ed06560e541e7432ba84e1fdc38c90fe82db0e8c0b6870725a639b438e42af8b5a19e445c8ed5013e0cac69d913103560abc07683ff1fb60e52195c94b06561972157c5ad0cf222e476a809f226206ac0768a87055e509c61a8fd707fa19121dec02503d60ef21ffc5c52172345c0c28cdc877b0ef41e943fd8b822d8a1dec221004a0a8c2d683bd0e2e0fb64048be887d315f461843bd879a009415185ad0e2242c21cac71f0e3a074c16d8abd1e7e165425a434386be309a157d131013e0a4c1df81870c9a39dc6e38e571a7e054c0db888300763342088c1110135042e0858c5085470094061812724f60a8c1a186f50b5642847ba82af07d10d0e01280c3024e0a8c105834314121c9408e92ed16ea29b2151c3a3297a4e4417a82a30e3e0e240e98e5b02ea41821afc03525c5080e1018f0e86870094061812719360beca5e833987560eb433b82fb0e190cae0fc901a824f08840614025804a547409342ef8ce2160c3174127804a0f8c093428784da552a127c6930f2e466c89084750779049e0938109049e1834093823d25d24c3419c92bc84070a1c7f3412787c6009412782030dea16a476a8203024e093c17791c10e4a0d7c8c889c885df080c12791c11411080e09382ef06560e541a192ed1456080c184920a8687551c1a1439586560bbc09389d114121bf4101820b234e210c439939d0e1d080e67e820319c50cae0938395065628ac18493ed13690cae1a183ed06550d0e2e7834312c10e56177812713a21bf450483950c8e27721cac70f10de20fc40491a685df049c177954707290fb618486fd0b9e53441c887b90f66210c2908730872b0bbc09389611456173c1a1c10110690bbe09385cf13a21bf450488ab05dd0cae4b0830927da254a177c9f513aa34942b78abb13f1064e4048608824f093c0938679201e049c12782ef03260d0c1d192b71e7a2bfc4c2866d0722082c19588168687049c1778193256e46e457f898514d623c455d8b1483270d0c127904d0526)))) (q (q (ReplayFast.packedGroup 6 0x3042ad824d22123cd2444cee70a8a136424084910936384469680d5098222146c18f430499221603e80c11ab603940e18735283e0afc3b5834d0e923fe46df411b993e220c77385450182356c01e8da5110a1204248849b1c22093469680d51b06063408d8092910b3b2c92b840e9107550c709845b1c221244737487d8abe3b9a159c0c11ab60634073873d0e7e1dd43a482b302d121d60608d5b1b4a063464f8e0b211e516470842b38182356c0c681bf037a385470484db1b66350415948739af64b5a438c0c11ab6360c0da887109023202438cd830db6216e8148e6f11dd1b6e0da80c11ab6063ca42876d0f161b6a314c0c11ab6125c1ba8d2d0e961d343a4807d01a21db43c689db1b4a216c0a686291b061514a42485b8182356c42d81d30b2a4ff42a2855910c352146c1485b9c1a01a40608d5b1c2a0ff40dc87530eaa507c15f8d83039e3d923bcc0c11ab606240738e1310b6405c64f885d1c150dd60608d5b0902125c7fc8d2c80533d9426880c11ab61de480380291bfa36a416c8374805303046ad80e703661de40b4857f1eca0b9c70c884b1c120b7c0148e0d07ca3bf48a885d7213900a60d9807f00d2133401442e785b60b9c6fe884b1c1121761ef805324cd216e0608d5b03665394708885301ae4a9c45e8e151c1642a475f8e0d0afe112468648598afe3afa429c1db01823b22425c0dd1fc1087e072821e906333e49da9016905f360c409c0e51b191ec62c091ec8ea7151c2a787531c251e4624084850822016469647818182356c0eb81cd03a6360c6df8da503122db2385c155193d1a06963808e8b13558c7dd858880830104ac54561aa8638522aacf43193d0cce240849b0f2213a201dc0cf19fe00ec3a18e150f1a30f2159cdf9179e37f2126ce11193e116c170855b1c25091670c82c71bf9062e765856082df33fc067908c82a70afc0664151993e33fc63682451efa34b20a7c7eb0ed21074009812a8077037c01d8cff0e7e1d0c3a4878d012645844ed84810d01000e0dc80df1016203400187410f1a33fca838a451a5a0bac6e68f7d1bf9046e8638c14822f0914159816e81df120424393c720e63d9470740c1847a09340c5811b02a236fc0a38d8302a6327c06b857d0a8a053c7058bff08ae204c4668e171c22134c2ab86c10d9a40a42aa8e151c3237f407784cf058e31f46d2870b0666045c060470b8b5a1b1a199d26f048109360c5815313c6062c0a78e0b102623347628e108317053c7058e132102327c0afc4550479053e0a7811b02be15b4709414f8316053c25184a103432ffc38b414f82a6053c0c8c2e10479062e08d840e82bf053c706854502be054c64f818b02a2051c6df8d8316e6384427e955b09e9062e0af8545029e383408d8c9f032238440c581511b7d062e64f84a51a5a124470787f30896385c26283db031610942f786488317327c067803b090201743f6874910b2024c1498187031633541998da48323057c2a2814f1c1a06446df8b730e1506460a8815f8a8a053c7068e131062327c224815f0902064470884bf01b606847b6880b09d106860a78e0d023610741ea824c832312942488d2d0332383a0afc14f1c1a112408d947507be383c0cc94a31a5a1fc40d090cf033a1e346df81871b4a4a9c0d98e1529ca39bc708414f80ba3ea408dc0ff0a3e053c70887b11c2620bc70687811b06212c8408c9f01b6214c1ee811b022a057c4f3896d03b6216c2ba881f104a1da43a18c1519fe541c6b6819090b715142a4842f09be3852429d081193e053c70887b11c2620bc706884b0a3e382c3c2d5630e8a20443a188250aea16242a287849097113422d8e0b193e20c602e8ec28f031ec4709814f1c221e0422d8145193d1e063d8882f1c1a212c08a81451062327c3c08ee6909742a48918ef89063383c70a885b157e4b5ca5c47818f62384c0a78e1108b620bc706851f0a8a157c70a85750286207c3c08dbe905f1ec4709814f1c22110411e47b1905e12042bd87b0905f053c70885371c16204c28f857b02a6327c02095630e7e1f8c71f84011c1a0f643c2481388a2054c64f47b18a6e382c0a78e110a3e204c70681531dce327c70784510082558c24183d90f61204e29b8e0b029e384428f843907ae04540a98839193e34b4020956309121ec690c873e829f053c3d88e0b2052204c0a98817919a08f2409ce0d0f82384a3e7d5890aed1ec60a790290a722ffc30bc4fd09ea135c3638e170c2e0d043208b38829f1ec40a78e0d0f9e128c80747f7848a1b3412047cf97fe2eac378850b16ad053e3d883651c26053c7058bab0a161f3a0a7c7b11c26053c0a28517193d066622487f2829f053c3d88f4302bd053e3d88e13033212942488d2d1c1e053c0a18c9f1b0611242a587f39f8a33fa0ccce131c162eac891850b1db606640a18e151b4a360c2a48f0919f11ec624085371c16054c64f851f023605442bd8dbf0f62115c4668e1709a63af427d86cd06be09023e7cebd1c1a1f0621d823c8f63035c02080770e7a1cfc3b487e31c7e100470683d50026134c21785450ab621746c147a797fe1c5c02c82b3095a44d412047a585b613747f8434399360d0a34ec0d50d3a024a3cdc14b1b05011e24480468b6b20c42da4791897a383a340cda529fa383a2aac5550d01000e031880b100e) (q (ReplayFast.packedGroup 6 0xc346fc87e3104e07cc2028b5d0aed198e292895a8bab52ac7798cf8843f38340608d5b1c2200ec0c3818d1b4a05246c185d5043e38522eac59509b642cc77a421f897e070c10f451f88c214bc0608d5b0086384c06881b9031e414401d81df090221743c58e0b1eda33e41cc8e0c89cb03046ad8e130732124470585251dce144c272851e8a5f327c067824c8a3f03046ad8e131c16149491f8427263e027c58144e58afe03046ad855f0b2a360c6d281bb1875125624b839989b213d21a2c0d701a2327c181cffb1a590a6e067870a849b384c70780c11ab6327c01e824d1c22116c2608077189a1cf43f583010536382c2928cf90f0a3832180ce0f09ba1adc70c429b9c2609347088c9f08b613040608d5b007a01dc3a2881109d212048f79115081d093626884f517fe12520fcc0c11ab600f426884d31c1e3834224854703233f1403b403f811a0a646e6829b1bfa0b54149803b17fe064401f82fd000e25420c8c2931b9a0a6c6fe808d0cc5038e0a68870807f17dc83c40138aaa00ec0608d5b008605bc67f886909021cf439f87eb1ea2038c6fe805f0182356c0c88e191f86383401f83d50026496c829419189ae1b1427c40e38526017c399403b807637f42ea8c9f0732139402f80c11ab606440738da501ca360c071873910d1038e64f805f010e38445ff82e108b609341ee8dbd1c2610cc89e852f17d500ee2ea80c11ab606440728d8307320d14181829300760b8412683dd271610ba01dc5d506060a4c64f839909ca017c0608d5b0322039c6d2808701ca360c00480e3068a384406a804302de33fc24084850e82383c1ef8ee10dbe07e470a8df9098200ec6df87a50602386470481c50d5913962ea834504821a74181cc9f0182356c0c880e51b06039c6d28399068a3844046886905c2116c12683dd1c2610bc89e814b06064dc468988f483230e641a28e110182356c02181911c2613941ef853d0baa327c0b78cff10d2120439f8f51020a147c829869d852602341208663a72e0a622eacf43073116461ef92651d9515460a48dbe8a7b110408d8e0c89cb06441cc80c11ab6010c7088e131c1e12142aa845b02dd06461cc8e110182356c02184e5193e0644707848502de0b8422e90410f0506462728399001e3b9c0c844e58ad60e641f88e1101aa03046ad805302aa36fc0a68d8309ca383429e8e0f07be06d40218c8126e6120492e453d897e019406a804300fa12141ed809312321d2c3a387630eda1cbc3ef8103290a0c34233854d0aa217548e344e582aa36fc0a68d83036a38440608d5b0ea23b9c707848519010e6670880d51c16423c81a8c9f0e9a1e3411e844d1c2605540a68dbf16da360a023d0350e961d8c06a8525202e004c02343459c2203540608d5b0086139470983451c1611342929035008e1d2c0098398868b139470986b31c2203046ad8043068a383c24284bd0d3a116c2aa4345868a0f742728e130d6638440608d5b0086046c29e8e1509821a746268481193e3b2c02992648a7b0d1427280c10a7a21f40ad453d868a046c1ee855509df022c0608d5b008633fc0b784811d961b7c2bf82b31b490d162728e130d66384406a80c11ab6010c0468e0d088212fc34e8481090a383c04583df068a36fc27784990dbe1644a7d8da50a7a15fc4038c9f0566198a403c3df1e6913be7088e0d097e384c22086b31c2a31342778c9f100e15bc2b3c1491b050d1625f80c11ab6010c220869d090a383c24080d5068a20343c681df13b606e46d286df1c2913963598e1101aa03046ad804309ca159c2a287511c1a220c7058155001e36fc0a68e0f1b061214a4290c70125220e25f88828ea303540608d5b0086155c2ad8e151b061044072876b0e923d4481a8093020a382c240851f00a640922b3c6b31c2203540608d5b0086159c7068ee71c1e121425e80930ea220442764889a276137c3d085c88acf1acc70880c11ab6010c25f85671c16220e24484390d39159e7a184e58d6638440608d5b0086327c8478e0b09ca33fc0b7873d0e8a120424287751022383c045800f1dce38342b38e15096653ec6d2857f19ee0acc6df456790f615bc3cd8dbe89cb384464f908f1c160354170811b2082383c70a91610e961db4208841d87ba34442be44118182356c2a2855b1802360a007c3df0a8a03046ad800f0236550c2ad8e151b06070ca0f876b1de21d243a18cff193e014c0aa8dbf0af648b47fc400f801e3844161c49128b1003e1618c9f0af6003a161c4e500760b0c6df403b8182356c0c7803a858715141ef8e0d09ca03540608d5b008601dc3a28811097e1cf43f5841d00261e6c7ec8ef1097e022c0608d5b16e63054ab28d8d1b7e36947048e15052a1b7c56a82d9090238647f18dfc801f446c69680d509ca0f7c70684bf0a8a03046ad8053082212044418e13001e05246df8ff91f423702007c5451c1a022c0608d830ace49140ad84db052a0afc0078c7d038236947048595181e36cc1619166910703046ad8155029a36fc6c18ff9036a053c3a344e587be13942a28e0d0182356c22082e11c26014c60c81550af610446968dbf029a12047fc8d830e961db4a42411b8236220c2aa411b9c2a22247a1811a91130f7c26c8ee711123b2c2bf858f111613d4708488b8a8a03046ad84e50982222c0878d829117) (ReplayFast.packedGroup 6 0x15fc23b84971c2223cc2a8407981f634b404a804d005238540058da51c2603046ad80a3092e126c6cc8e111c16113429280790aea15142a48d830ca605240c48dbe80f303046ad80e71042207c7a88769202e52ac0c48078814f03ec6968095009a00a470a8e130182356c7068547014e028c24084970936384470588812ada5272053c0291c2a384c70680950182356c0058da501ce061c4188e0b10ba384429e823c812b00a470a80fb1a5a384c2308bff193e093408d80d901ae38446fe8dbf09a2125c24a83831c1a112404a81a320f213e204ac5470182356cab5808f1c1614943e78cf8805303046ad80fb1a5a384c04a8481092e126c7088e0b0052327cab1873f0fc65274706887d02b900a604a80fb1a5a126c70584971c22120470980c11ab600a4706949d0fc21f943f5880b294e370403cc5511b0500a604a80fb1a5a00a404e8078805303046ad80fb1a5a025424d8e0b092e384424f8481001636940738bff014e02840c380291ef236fa053c0c11ab6384c292804b089a013402b8c9f1b9a558c39f87e31ea2102410b927c812b136c0608d5b0016369407380fb1a5a384c0548e0b012a029c0528305030e008464f9017117a11dc3af80ad0afe40f204ac0c11ab602a4705804b09b6002c6d280e700fe03ec6968e1305260254010804d00ae11dc9d88c9f1b9a15fc327806308aa34346df8295057e09ec6fc81f304e61e8c3a0872f2ac60f5c70884951c1902560548e0b09b603046ad800b1b4a039c07d8d2d1c26028c0c390170ebe1dd40148dbf034602ac23d857f02d202b40dd8761012900a60608d5b1c26002c6d280e7202e1d8c0d988f31c2200a40eb885281572ffc9c240a981f634b45ff919909324e14a6c40959b0600560a48c9e801703ec696808b0182002c70a84db0b2a074c0668015030e32140c08031003a00cc07c942b0146028460790e9093e09e416c90cc802b02547088e1301f634b40058e1509b616548f88e0b089a03046ad85250096074c04580cd0152360c07290170ebe1d9c3cf87eb0fd2529c7068ecb12e21204200801501563adc0cd86bd1b7d02ae32782bf06e60a1413b8df88153002c70a80fb1a5a527ca0680fb1a5a002c70a949f033636fc2ca818501e6136c8f88e0b03a6022c06680951c22384c02680a90902127c0558c0f050a080c56a8792815711340608d5b0a4a012c1ea83e5080238343f2880b1b8102a607d8d2d009a002c70a8595030a03cc26d81d301160c1423d85830be1002e04a8e1101f634b470984610182356c08d80a90156066c6df81b90162037c0ef878b0f1e1db440894ab1b06073c079800b1c16126c29e887b0602022c06682e708f1002e06f81b903be1e3c408878b0ec61e1c04584610182356c226901710f60024005830102a604c2055c0a901f634b423080951c22046c70980c11ab642ec24d8e0b1b3214944ba40a981f634b423080951c22046c0268e130982022c0608d5b030e42ec240849b1c16012c292844d015213a44058f6d0eda1f944118cf92956100420485791c1a360c1ea802509b242d473983ae815302547088e1301f634b40c38461023642ec24d8e0b089a03046ad804b09023dcc2608163015602a406f80e11b7e37f40a482a51efa360c6fc8dcd0a9207cc08785070329046e64f80db0499025607d8d2d17fe134424b82b30b1e02540c380a3014e00849c28478812b0acc2cb80fb1a5a046c70a84971c2605cc04a81c7217655ac6df8c9f11ee382a0b9c2b30182445407d8d2d092e384c6ad8f6502e655ac9638e0b011e14944bc4173856603ec696811b1c2a125c2688e13011611840cd81731b7e06e4058847905ce327c06b824c85cf193c15f804d060a00dc149827b03de3d6c6fc8273262a0b9a058c0c11ab60f541ef83e51c163834292843b0a8e02c2159c0fb1a5a046c70a849709a2384c0608d5b23e23b2c23b8e0b1c1a0f5410fc5250876298a08dc497011616540e986df0b6e00cc01085dd1e7e02942c190ea81f7384c0608d5b011a03ec6df818f0a3e00ec70a84d1023636942ca81d31d7e3d947058525043e360c07289190902375c259421f8b2a1344439818508f60a147b590a2823703ec6df851f1c2a03046ad818f0076384c07381b310a6075c0148763202e1de470587891d7e1ddc69940298f1600a207dce13011603046ad80fb193e033c08d8e0d089233fc10f8da5031a22f4159803b10b2382a10fc0fb193e384c08d8e0d089233fc3a1882508c214bc70a80c11ab6165410f8ebf1db6382c2a29580843f118407d852f1c2a165408d81cd09b600ec0c38eab293e3bd208dc46101f614bc70a8c9f1c26030408d8da50b2a3be40ae411b87ca033c0608d5b031a22f4277811b1c1503ee70980c11ab62ffc10f83e51e86382c29283411d7a3b041cc84e5029215146c180fb1b4a359480e8c1481f73bf42eb808b038e3d8c07d8395050a513a1a0c21f0182356c5ff803b030e06346d281c702920c3677380fb190a3ca40bf40fba23e3b9c0458031003a03ec07c856310ce25c210fc0c1061a382c42e821e861b383470981491b06152c0608d5b08761754331821f1c2a0c348fd8ed31c2e13343608e18861b38341eb80c11ab61494034804300fa03942a585d51c2a073433191fb084202d41a0941f118a40bc7aa876b0ee6))) (q (ReplayFast.packedGroup 6 0x47e429288ea8153385403c81db0182037c06880dd1c2234b46fe80850fa601060eb815a807f004c70c80111c1206dc0018e0f01061d5441d87490f0e0c0c0db80c11ab6063c04a90c5109607741498dfd077e04fa009c0111c1206dc0018e0f010603046ad82d30026382c0208d2d0086034401f8555014b018c056403f8182356c0208d2d031e03440098e0b0022382416981b700f2384c70a80031c1e020c01f8c9f00c611247b78e0d18ce42a46c1403f808234b40608d5b031e03440098e0b0022382416981b700f238540ed80031c1e020c0ad90a91c1a01a43aa87491ed200fc86240418026382c03c8e1503b6010405480a4815b3d2cac540418026382c0088e0905a601e470a81db0182029c70680690082029670884d51c8101060db80031c1e020c06f9515203220440c38333219d004e0088e0905a606dc03c8e130006383c04180c11ab614940098c9f0082002405283028157000c70783d90182356c02584010fc21f9c3ef876508ca04142bf818703124b5c6d240a5890e2462020c0031c1e020c03c8e13002238240db82d30026327c0608d5b1ff634b406884872aea1d52009c06308aa035c7a58040802301e40ed80c102c203046ad80791c26004470585251c2a000c70780131c32412456a8d2d010e121c48c80e71b49004e0608d5b0022382c0258e1503b2029426a8d611bf2076c0018e0f059a004c5688087010a36940d381e51a5a21fc24385088027000c7078df90ca2382c6fe8f691b9a45143d487ff207604b2008c5551c2a076405284d51ac237e403c8e130006383c04180c11ab6035c00884490e62383470c922f21520b342a293631b05004606b80c11ab600f470a81d9014a13546b08df92b161cfc3a480111a5a063c0488bcf05260a646fe801305b23ecc70b40118e7e3d4439e879f0e82035c0608d5b007a018c0ec84d51ac237e41c780031c1e021473c956b15aa1ad45688293030e386446482bf1bfa13c43568275228a00440d9901e814b01e47098e150006383c0608d5b1c22025406f8d2d010a2b5470c80ab193e00f42c4845b2b163134705873d0e8a1ae402c879f102237f419980a522fe0e0c1498df91b9a07cc27840ab812a0c0a054ce13018211342208e0b1c1a029e854815a80f3385403c823d014e025418182e0814f08f470a80031c1e01e470684c500d2020c0608d5b09aa13d427d8481014e382c466843d0eae385c36686c11bfa386406e82c70eaa1d247fc8302814f385426a84f509f608f403c8e0d0942129469680e317fe327c22586c71c2d02560608d5b031e00ea046cffb193d01e62ab84df085e0084060800b1c2241047058ec3008b327c007c4510479002e2ab84df09ea13ec21788890b4a316c2be40038016000c02285608007000c69680791b7e03046ad818f0076003c705804b001651642408629193e23340b7404580f236fc0018d2d0182356c0c7803b09a2002c77384110ed61d241ba84f48007000c24f849d0341000e03c8dbf001e382c0608d5b28b2384406f8003019212ec26d8e15011a06e40ef8187031242ec0518da5193e0074ab1817f0e7a15fc2da4003a8b2384403c8dbf001e382c00580c11ab6000c02285450aae15647068d83097e10e482e8ef32909011604a8045193e0c1414990bb030e0134a2c8e11097e01a400180791b7e037c0608d5b096636940d4807f01ce06cc2d385c908f607647048f5d1bf219848bf8e191bfa0b4c35c82f2808b516470884bf001e382c1eb8069014e000c2d880791b7e037c0608d5b00961184ab190bf0e7a1fac3ba88810dfe12cc6d2807f01ce06cc0c4886b02d2401c3958ea10a0a0c2c2e98f20800701e46df94591c22037c0078e0b1c2a06e404681df03c6061c85d8c9f08a2000c022408d8f0e023404a800f1c161e2c3a09563193e3db470a87531101029e0078e0b0872025203cc0791a5a029c268849709e9029e70880a7012a002c3cd84bf0016029c055800f1c1602a464f95630e7a1da43a080db00c6363470a84b3052a369415f807f03763dba055c0c11ab603943cd40a982aa002a053c00f1c16002c046873d2ac61c2a046c545001e382c00587eb0ed2220470685570822385203cc00b02aa01e42a2808d00fa003c705800b0182356c64f80cf014e06346d280a909b20f942ab855b069a38546c182bf082203940e18ef10e6a1d0c2678fb51c32485c70b40a9993e15140078e0b001603046ad8e0d119a197439e87eb0ed2417405a83fd283e12da053cc9f019e03046ad800f1c16012c01d80a7119a03bc0b740a7807601e40608d5b001e382c025800b2052155c2408e150126431c2084079801e002c0aa80791dce233203cc0c10016003c6ad80791b4a06340aa8c9f1c16012c0b7848110e901e603e800b0182356c0a58d8301ca09c470a81c300f23d8c15f8ee71c1a0ff42a7829b0e6901e6005814b1b0609c470a80c11ab603940078e0b1c2201e404acee71c1901e621c84bf005336342a787730fea4172007c00b0182356c6088d2d001e3b9c70682c31c2200ec06a818f031a36fc6d28155193e0b8432e873d0296360c2b782711c29002e06080fb1a5a025402680a70016382c24d8590801701e40c380a707ca136404a800b1b4a00a470a81bf0182356c07380fb1a5a384c80b875f0ed21dd4a5581691b06) (q (ReplayFast.packedGroup 6 0x383c262808309fa39bc42d8e150fe6070c22587350082385a006cd830002384424080091b7e2ffcab581a30c2d000624080c11ab603940018e0f1c1a0f6c03480091b7e020c24284831a5a382c02c90cf2332333c0c381a31b4a06ec00680db01c2327c6fe8155054a0ab47098df91b9a152c00081f3205d00360dd80c11ab6039470680091b7e000c707800d0ed61db43bb863b02d20afc2c08e15039a2f2c2718e19058e0b346fe82a51bf100360dd80c11ab638340048dbf283e152c70981550f4d00260608d5b001206e40068e11012a037c69680111c16004c24090cf030e077c3c5876d005e383403c882e805f003404a8d2d0022382c009848100b23f0a009c00d012a34b400980630119004e004800d1c22037c0018e0f098e06e4041801302621cdc3c38ff48027003404a8d2d0022382c02c80c10026360c017807900da386416380a51bf901e60068e111c1a01e41708441014d01e60018e0f07b61d047b6800d1c22037c0608d5b1aba01e49f78c9e80db0f749b3855b1d2900be00680951a5a00447058059010a002470880df037216c40018e0f0182356c3c5880b03be078c76b818703120bb40508f671b4a37f415282ad01e64b5c2b482090b31004e00680091c22037c0dc80131bfa01b40528e19005e1db43c58ff4805f03046ad80e50022382c0178008814b003404a8d2d0022382c02c8bff059a37e48bf84ad246901b60608d5b01ca0044705800d012a34b40048e1101be000c70784c7037213b4405880f101a1db441b878d290a36340ef85451c1a061c868928b1c9213842f78e1911921a1a009c0c11ab603940088e0b0012003470880df0006383c26381b90106099470c801309da202c3b6802fa90a36342a285431c19004e0608d5b01ca00447058009001a384406f81b90d760bb470b81e302d61e2c706876d1b19004600680951a5a38440018e0f0b120232006c0111c1600240dc80031c1e03046ad800d012234b2006c00d005e004400481b90006383c0608d5b002638341a2863b01521db40364013801a00bc0018e0f0012131c0dc808317fe02942ad84111b063bc40328013017102a601780c11ab60044705804b001206e40018e0f068a18ec7b6874100ee528c03c8c9e814b3af401084d322963f348144091890e3202036c8cd029a1d4c430401381ae0232006c0031c1e0044705800903b603046ad8bff1c2614940368da5010e00342bf8013039e4b5c62b8aaf0876114c7068e1709a603348398ec50fb221ca006ce130122207c0608d5b0006383c00480111c1601b46d284c70a4a0f6400980a50b6615d4419843b0ff20032052c1cf0b62000c5ff85450a8e44f470684d31d7a10d41f3914725f6450423e40918006383c0088e0b0012131c1ec87eb0fbe33e4006c465001a3832036c0e70312160480b8d5f19ed00be017854500da327c03c950d1c1901e63a9800880db01cc01785450022382c0018bff047a115c4668e1709a610d4020860309ee38640368af505a60b34704834f1bf100be05780c11ab60044705804b0006383c03c8d830122327c052802f1c1a23340c8402f857e134c2ad8ebd086a08f401784572122385c704860305a63862052c1db01820582048c0791b060afc0088e0b0182356c04880e71b4a021c0e7885f1c1a08f421d80a6812301e46c180911bfa02946fc82cd06a23862052c0791b0602446fe82bf0022382c00480c11ab602241a88e1905a638240ea885f1c1a029441880a7829a384a052c0c11ab6061c0c788a31a59024616282c1058e38246fc8e190112402203cc0c11ab6521403c8c9f0db60c0a03ccef10e8602bc0608d5b0022382c025807300ee3ed44668e1709a613ec020c6cd0d820912008c1db018200447a18156802308f40088bff1e86327c0208da5010e073c03c8e17014a384c048857f25ae06145c484fd0bee1b1a052c0d700c6000c7078009098e06e404181f902a61bf2048c23d1e86327c03c8e170082369406b80630006383c00484c70372076c04190931c1a029420d80910eaa1d6c3fc883718fe120427e86b30d821a3470c40a5847a3d0c64f80791c2e01046d281db0122000c7078f43193e035c0318009098e06e404185b8812303cc0e7808701820afc06684d71c320b1c16982cd1bfa38246fc86cd070245f46828d1280f3117c2258e1321263832020cc9f01ae03046ad803d00c600440018e0f0012131c0dc80830b0233dc7b087750e9a02e43c382bf03ba0efc1758dfd1f6e0bf408b8293012234b2008c0c11ab6061c0c7956b1a5900260ed8e1500f2000c7078009098a383425e8e11099238640088e130182356c0538e0b0a4a004c0eb855f1d7a171401991f91c2e2ad453e8140802703040ed815a8023384c06080a71c16114c70b85c50abe056a004c0131c3201e470980090e62327c008803f9e86382a008c0131c3201e470980090e62327c70a843b08a6383470b8ffb0b8a34b42a2855f0db6360a004c0131c32004470481b71c2a000c70780830182356c0048c9f007a035cac580a50e860b3c3c687811ea900260098e190022382403c8e1503b603040548009007e0b3c0208f54801301e47098e1503b6000c70780c11ab6019400480691b0638340568e11014e382c2928483015502b60348e0d00ca360c2af8e130182356c8548ebd1c16) (ReplayFast.packedGroup 6 0x38246fc8dfd079236cc17e82c9221900560088e110002003464f823d08b610747094011800240a4000922f09a6030424080151b06424c0088dbd09f600343fb4015800240ac69684d30006383c005816b1c32132400a80291c2900560068c9f019e03046ad803d03862214a0f8da50ed60634ab4400b801a327c00080031c1e03046ad8e17002a3844269922f002e360c8158d2d019e00bc22f8e13001640a470a8481098e070c20888850ed636943bb87b0805f03046ad80e51c2e224c0068c9f19fe1cf43b4812b2aca070c7048e1515a231b200bc0011c2e224c00680091b7e072485480170e461f4c63640178002134c70b8893001a00246df8d4118d9005670b800d193e117411e400d801236fc0aa8f430019004691f84f4801b00246df85671c26382c7b48dcd060603046ad80e500ca14940018e0f07b2012c0418487001a101c00880170eca085c08340118006383c1ec84870182356c292804b001a083c203400d8182356c07280650a4a000c70783d90096020c3f087e70e561d941068106800300246df8001029200246df80011c1a327c00684490296384a006c0c11ab600f400a8011030e00340018e0f1c1a0f6c03480091b7e020c5ff87f32946243469687f51ea2066c3a28da527de039c06c872d020637f41068f791b9a015c7e74015802a00246df800102920b8200ac0091b7e3844000802f01b60052017c0031c1e003470694a30fea1d140048dbf000203046ad93ef0029004600680011c1a00246df80031c1e03046ad80111c22052464f82e1007a036c0c84011801a00246df80010006383c70683db0182356c0a48c9f029600f47098199089234b4a51890d2ad61fc43f18e0b104a527429284810d0215da006c0091b7e00040e48e0d0182151400680111c26151c70a81ed005e384476d911504b6194c7e980091b7e072400180c11ab653c40a0913d003a3694869818d014634b2017ce0d0022384c00080091b7e00340a48c9f0892000c70784c50027000c70780c11ab600f406d858900ee382c3a2881109d2120424290cf1a5900460048dbf02960002006c0091b7e00040a5800d193e061c2a28e0d0182384c22485471c2a00fc00e812100224e8c01d4011803600246df8e0d002600bc6968e1100b20044705403f9c1a384c2a38e15001a327c2a28e0d1c2611240048dbf0002072401d94f1000203dc0608d5b007a061c0048dbf0006383c70683db00d2020c9d180131a5a02140cd802f1b4a384407380db002201dc705873d07c21cac0f7803680770cbc709402f87722b62009c0091b7e000c7078e0d07b6131401d8cff09aa3b6c39e8db30afe1c643ef88c908d100360048dbf0292000670680091b7e360c00680010a9605547094001801a360c70680011c2a00246df80c11ab6055470985d5007d000670680031c1e360c00080130ed61fe463f857f0ee21f5c3a48777001236fc0e6802f1eaa37e402180790e3238240248da502fe3adc00e80331fcd012616583bf037641f2021c187008601246d24043830e00246df80c11ab6021c0cd8f331a5a37f402180d3012501260048dbf039a3d546fc80c11ab603948358720805f38340018e0f07b613146c18001005e1094009876b0ff2119c32787710fae3d443a4800d0182356c0728069001236fc0418bff1c3223243428f691b9a012439681ef00da36940dd808d00f2061c0818fb104220dcc04b828f009a34b2046c36d077e38241cb837305220b541e5407980124a846df406d80d2000c70780830182356c07283db00921cb40f780091b7e073426287f908ce193c63f857f00da38240e0807903da03046ad80491ea21d240048dbf030e066c0818d2d0422025a03cc3bf072e0dcc0f5818080db0e04a0b40138006383c7068d8300020f6c262800d0182356c0728069001236fc0418bff283e566c6c68c152aca06c419d8e151b4a38247b48dcd0092004c23387fb0e5e07bc0f98df90faa44e46d982df070244dc1e485c10302091c026c2ab1ef1004e0438ad500062ffc3278012805f03046ad80e50006383c1ed84c517fe1fb43f887f91de2119c6c68c152aca193c70a8da51c12021c56a801391921f541c085e2801b360c70680031c1e03046ad8c9f007a00340178013294500be00688170182356c64f803d0002360c07280031c1e38341ed84c500d2020c170844b1c2e02dc70c80291c2a070c6c6902f0ed61dcc0f787f90fea119c212864f11921a1439a80d9019e37f469682a5270500a65ff8e6f247a3b4a006c817193e00046c180031c1e383426280091b7e15142a78e15001a0b8420d844b1da63b6c70b86b30afe02dc0208c7f1c3249243fe400d801236fc0e680c11ab600f40018e0f1c1a0f6c26280291c22036c03b873d0e8a1fac3ef881129ea31fc233800d09d500a670680091b7e000c7078edb1cde15fc2528c7f1a5a1b943fd4011801236fc0e680031c1e1314ab180db0e7a1d1485f87df10222e549108c79001b19fc2bf93bf1c3100060608d5b1b0603940018e0f1c1a131424080011c22003470584871a5a004446680291cde3852009c7f10fea3bc43a28c93283d00460608d5b01ca000c70784c5001236fc02690bb199e05540c38da51c2606ec21d854b202e053c3af400d9b06000470884811c1a00346968555019e03046ad80e50006))))) (q (q (q (ReplayFast.packedGroup 6 0x224481b40438ad6010c09b817a808701bc2b586410e0a033c051830b014a3664819851d07e2010c09640a5814a028c0a782b502f615ac88a80bd0c82023ca16841307524a1409794c10d861a220a7c17b029e46cc7e9414f805205ea052c56b21e202940bd413f97e22a7a052c5ab014904de899839d026e0a0c22782a5297904de88a8f0a82634d1c1d98ad725fe074c7aa871c825b4d5411e412b9f2a028a092c803019a1c7416c86d28243017c810411d948203b48b5411b932e03b44cc41178e2a4c62089c0bd0dc628d205fc0bf0d520022087c5cd0626085c31191bc818b03144f441078612187203ac07512ad0036037800c820734d455d40fb817e06aa07bc5d7065503be08e8aea81d7010440c40e38cde251a070ca330e05037e5048a1280eb1a9403a40dd8dd20d2206dc51501d5035e31a91fe81a7040428181651dfe4e1c3a740cf816a282a062d55b0d261e5c8cd8475182e044a060ca21192902de05e951c816b280c97480ed0a36028c53e92850cfa02d44c88a091562281c1378192816b00a450440b1817a03b44ef40af8cee186c8a490f8809708642e7830b04de3e44797882b0f721ecc02587ad10aa1f1c946829d0caa195c81c80d3031a121c16984c9037a3dda056c26f017a3e5434784430f65015e4e58a4100ae0d843138b39015629bc33d83712a6e2a7c05580231396015c5378a41015a2a7c0558a6f00ae0c2c01180af167e272c037871d071e02c41e982e9001619b415083710b5a169c6e740b1953e1c741d6838f015629bc02b830b004616844c485b11cb6033458c85c103062caa057c5b10b4207ac0f489891cb603343578b190b821c74595838f030502b6351871906e202b417483610cd902b660986ae8157146c54f40a79ba64ef4a1840a583d610a40d440a394a6233c53380a714de029405194230ae216a452e82b1232d028e0518a6713aa29bc0528a530c6a1c9453680ab015a3a42055c99d14de1c9453680ab1d2102b605e8b7910de2f8438786f914d102ae5338a6f00520292053c0a714dd02a61fc8639042e480c18940a794ce028c05280bd0e4a1c9c5368a4d0052049a051c00701462932052c0ed1d21028e3938a6e812b0d841168000811b2dc403bcc55087e312202bc06f14150136240808e8093137c8b1404389fe148a020c0410cea16946dc82210cea010c3f780490b4a36e48eb846f181e17b438b4049808601342d2805700ee031c0bc80490d6a1672026c6750b4a013203cc69517d101de02b89b1221d01b634a8de680af010c3f7867500820a0c2d28e3a809b006c46d8828809305e498e859e808b0d9486f4043808611cc2d28675008a36e4020871726fe4d241f640458b2a1c5c37b91d6808719d42d287170dd216942cf86eb0112010c383910e80871ba46fa80410b4a19d471d40418cea16940208043231e341c38b88e30032011415b82791eaa443c3694045808619d42d287171a0e238c8c78041008a09e41548174808b006437588e30cea0e1456a86d309e6353a021c0410cea16942ca846b0e2e1bac99783871ac20e2a020c0410b4a19d496285988083078468391d6807f450c33a86d305de1c7201ec06f10023f4a008d38b002100eea97818a805f538c0004017a57a2c0c00b80ed15f5005e95e802f14b24bb400b860b136900be00b89b506e64bac580802985f619dc1d48f2b20be450c55890ed039a08141de4017a5da005c544802915622bec0768b0280532bfc581806f0c8227d4109836f00520c2c88b8afa80532c0c3208aff002e2a244808a5907463cf457e85d100523f4c51540299606005c54483a31e7a2bf437c806f13ea0dbc109931728421a4445786470f722bcc426854d0bf9005e1df92bc802b169c06240138c9a2dc45fc82551849004617f8fdb20e1003e3178da2801b146c9a4400b9166282a004d1c90e35000e0e98aac8003003464f80010006383c04180c11ab6002c705800f0a8a004470a84c70012115c22a84511c2e384c708855b09a6360c27d80e503860104366873501b237f2004c0111c2a003c0058e0b0182356c0068c9f000200246df8bff0026104477887432ac64fbc67f8e1101b234b426990291bfa12a427d8f790d9a0542009c00b1c1600040018e0f0026120424190291c21004e00780c10016356c7058e130a4a00340ae8137024a000c70780111c2a131c1ec8c9f007a00246df84010fc21fa43ef874508ca22ec67f857f1b4a33146964011801e003400080c10abe155c0ae400f847a00447088001001e10bc1f3800b1c16003464f80c108aa384c8148d6b0af900460058e0b001a0112007c00b1c16003464f800109a6003c708400b80020f740058545085e4d9c9fc8000801703046ad800d193e018c00080091b7e000c7078083001605ac70c84c90022384406d8015002641042ad8e151b06104407281c30ed61db48ab88790d5a1d2415f82c71c1237e46fe83c905fa0a4c15282331a59004e00b8015002238440018e0f0002002c0b58e1909920f740068c9f1c26116c55580131e621e4200bc015001a327c0088e1101b6000c7078001001605ac70c84c90182356c01e8481002e384c22d904300ed005e0068c9f1c22036c0018e0f099203046ad8063000200246df80832082156c70a8d83082203940e1876d22ae21e435682bf058e) (ReplayFast.packedGroup 6 0x1b0c6098124810302f44f88361144d01fe370811280fb1354091407b926e1c9c48e893700fa190403d813f125101f64708159126e037c0b980dd02b201ec470807f010201bc4568f2f05a2234203dc93711c201f4105815900f6238403f80830102425c0b98217114e4a1482f8ab10cfa16c4503858727e505ce0ac807b11c201fc041808112264a1482f8ab117c219f42d8893d124617442c3865882b305644a0806f1162085c0ac893711c22504076806f116202f403f80811e5e146c46b40dd926e0da4461407b80f60564498407b80f624dc470807d81da247203dc93714fa02f403d88e115622f841f5804323ce248a03dc8e110de20fc3d587c902b201ec437806f10a21f2449b851b00fa438406e80df956203b203ed299115901ee28d88d7252a037c49b894101da425c105807d010201ec10d817280f724dc4a080ed212e1d7403d822282eb162c8eb4173853e225206eca07252a235203dc93714fa02f403d807f010601f437b875d0622425c79b821b041644bc2f489230b961bcc0b98db11a72067406e41738dee4e3c1e1803682b31c9449b413fa34e10648704137a68e163497f412b9f16269208fc6051ccd046602580ed004a046404f411d8dda1444286850f0066185408f8036813f02b404f80ed0e4e4af49ea823d273e287431a864a823304fc99940eb8d26556c6a387972336358433440b180964cca056c06f0161012e02580ed01d601bc05880cf14fa08645bc886f021a02b45588043020315ac1ff40ad90ca261a025ca9f00de033c058804b013e047466193d50f72210c460823c809701bc0678219016203ac393930d00961e5c33789f3071e028c7c8830b0f662d743e38a9b050e0dda025c8dd11c201bc067829305062a7405185cf009602b2075c293030e009405e8a7d0e4e01bc067880904422de4047886f021a15ac08c8a9f01d62a7402185cf106a03fc080923f002d03ae03780cf017a1e5c4f980eb071e028c7c68a9482330a4c0378809019e1c940c38025017a0464095851b2a72028c70e8b3682571c940c38025023201bc0678293101202f453e8b7910de043459d80430b9e0f142a28835014601841304119830e009403780cf0526202405e8a7d16f221bc0868ab102320e3449583c5014504660c3802520be2ac402185c70a41043653e80bd0e1e1b7436c91bc811701bc067403b82e60332015c12b019d00260048175001d0026007802b00761bd4004824f153d002637a800f0ce601bc38b80090036022a01dc00f0c1a003c33990a10af61bd4285800f03fa3ba401d85a3299e370c85b403b801e0a043398331065219a41db871903f600ec1b3400f80560464084800f02b20432007c02b02322fc400741199e6224e4086857b0232102c5fd857b0a1604dc09d8c8d1cb6427c06641378af6142c09b856282b34b4c1d185bd272204de6468e5a823315ec285801f006200d418f83e310c6332c2d18eb4821b15ec037802b0a161bd466b85e3023204dc15d8159021a0d0a0acc6f500de0fdc02f9076826f15ec66b88390b0a0fda08cc06f0056142c37a8715214a41dc29d41118cee556c60b82bc81b73ebc15e409d81da368a04ad349167234dc4f88095144d00ce01a8032811700b407b40338ce6177c0194045811205e2019c27f02f100ae0158033225a011467d842b0a161bd47748c9b24f62d4428c4045a1fa33ec26f86f5141d00ae022802b0af63cc409e80330a161bd4885853b02321c54245862501b6464c6874045805643f467d84df0af604f4019850b204653ac71983dd1cfe343c01b940b0e2a0b9402c8053274e0af46a08158805715ec09e850b0cf2179c819840d091600cc28585370aca158c1ee940b0a161bd40158bdc80673cc4022831d06360c6418880330a161bd42bd85e707ee14ec1a18715032d011618e831b013a0114042808a808b027418d831d008a022e6f88036808b00cc188831906360c740458e330a1616a433c804519364792045c533013a022c29b81af06360c7477083190066142c5a9811106360c441124111a3ca318c33c8137011e044204ec08b063a0c6c18c80330a16027402e805f00b218dc6318715026e06bc273808f16a60446144852b131102762858679013a1df402d91e481170c6c045811102f6022c8508ed1221a362487e417b81163f4a088c7151cfd022e236808a81ef1c54112848a811751546b4403380660c6c18e817b01ee022c01b83e519f503de07b86f5022214e49c2411180660c7489680f70a161bd41a1867300661bbc335808902f60c6c18e80371e62511c2158665022202f4047869309fa08bc31e82891ce9044633981110cd602248b44111811604420bdc11901ef19cc9a78cfb0ce600cc377850b01ee1df4765866509c20c64010921713d610c20bcc6671c6219aa0bac673214103de019831b063a19cc07b848b006e37c41fb40f780660c6c89682248067472c09e857b01ed00ae019802b0062343c07a40bf9f22028a004c0bf1ffe00243558e5a82e7079c1e7416f973e1c5a0b4c1f70e110576a719283056d054e311928082a3019ca7b414f90ae4a2c1a94137894613f2052c1f50c99010e2b680430c5e04b2021c043022a03fc05e806f0c821c9c067851d056a3a7c9428be10752450c82f84370a360c5c14680a3224a174434480ad0d86)) (q (ReplayFast.packedGroup 6 0x27679e83a3119601bc05b8339024d020e01e80ed00de19243268f3d0746232c34c80650b42186c887815121ce41fc09691c1027d00f63248be10c9900de03780b50b86056c01b803d11b621dc06f80830d421a6472e808f0c92019a041c0b50b7a4a14076812d006e02d401e86410b7a4a140768a3110ee146c0378809010500f601b815b016a16f428d806f007a023c320820b024200a404e4121806e02d42e1812101ca200a090c15b007a023c037820b0c8202d42de851b250a02760768a31230a020e09080ce807b056c05a85bd0a3601bc01e928501da033c51c80a3002e2604588836311e100f601b80b50cea16942e188e501be1a8438c808300cd00de01b809d025219e401e4129813a056c03782a3011d00de04e815b0a3601bc05b8127120602d42de83a9250a46cc09486f50a1a0a9c0b986f51a1e1df401b81350a6905ce28686f5200a1aac178950526f904a6037812901a9057602f8e0082b702d42e185c10a3601bc0f5886501da1dbc0ac802301be368a0acc0971fb905467ed871c829b0ea404e40b5a0be03b405a8c771b4502d682f80ed016a368c48f83390e3d02d682f851b004602d40a6816301da01bc6d191cd261605420a6c5a70e36167426e8ffe816b01bc05a8356824328e409080a2816b169405a930b029902d6037905f01da190492b9271008602d44c08a39002e0d8c1c8414d829a473482f851b01da01bc0b18151965a270c59780a31a4a1f0a0a6d05f0139052679e8da2827f02d400b80b7014634941c8895312da4eac4bd412990de261c40a8b1725da346c5044125a64e3e4450a400380fa000a05fc0bf019d00fe36686c1007d048e11689d282430d8c79c4113820203344019552821b033c59e89cb141a028a082d33313950256084809482031a7c8d786ce81d30eac49340d58e4e0354074806f2286033c080955b169a2a64025899f020a04341058caa820b1c9c54c804b133e0024904410194fa02f406a8727151e1bec74f870e81d32a7c06aca7d017a03548b281010569039e05e812681ab29f405e8ab117c2035402184710e1d035606a80291e56417c2e38acb01cb2244025891e81ab17fc54f83b30e4e29f405e89f31e7a03549a08a9b00961be44cf870f00124e7a06ac0430a6102e637a8ee90242089c29f407b80f602e2068ce6919a2112473b40cba4f2057204dc0930115007600e8b9102ad025e64d82ae81270dbc19280bd0015024605e806980d202dc520406986c2033a033c675222501963d091cc809b4fac90740478d420bdc3684039a4f605fa017c07b1ff634fc7618f691e86013c6f38e611ae2011c73d802f1cd2132c034874b0f1600e473b814d02aa36446be8dc71f0e03942a780d11af243140ee87351c8a0a4c1df82bf05f900e61eb821e805f011c73d8ec3009e00e400e8f431ed23fec017804d030e0192026ce611ae239dc2928d3f186a01340a48d9129561dac3fc8f511aca36d40e3817f061a15fc738848707b2131c232404d9cc235c473b85251a7e371c7c381b9190242bc0488481009a0a4c7388ecb1ace26ea017c0471cf63b0c0278d711e863984010801f1ff634fc0a681551b2235f46e38f8700ce10bc7738ebd005e39c473a8d231b69019e06885450efd019603d80471cf63b0c0278d711e8639847b48de70072008400d8ffb1a7e025c218842f00d61514000806703e2019473b814d02aa36446be8dc701ca5214817876b0e923d447fc83f5020901966f38d3f000208fc7228e7b0ad601946e3815b037204ec8578da92881019677b814905b63b72023cec3009e3d0c7b48de70042007400d801f1ff6024c03293a9008e39a481f85570a3239dc9ce8217084d011e7fd8f431d86006c00e8021009e024c0328e61008e39d43e08e7702aa026c73740939ae2398469f81871f0e06340aa8149039a36d473b8d9102fa05fc642857f1ace16347388487012639a421d854b1df5024e0e6814909be40fca0580cd0b7e01ac990839f067e4e6a032c07b1d86013c6b88f431cc23da46f380390042006c00f80cb012639a4217855f0aae502c28c8d911cee01ac03280e50a4a405c4bb800112d61d7c0f883f30e55024e761804f1ae23d0c7308039003a006c00f8ffb1a7e0f5c0238e7501aa371c06880931b6a074c0bf8c850afe39c426284870d7e1192049c07b1ff634fc761801f00363d0c730804f1ae2011c73a80d51b8e03441eb8f691bce00e407381131cee05347378d91090204a4049833b0e8e03a48c58e572a2e0002089c52508762464026897281ab05547378e7708162d2a065c4df09aa39a40238e74812f3b0c0278d711e8639847fd8187012e36d40d380e702aa052473b8c571b22405c3af8769182a15142b64097830e032c761804f1ae23d0c7308f691bce00e400d801f1ff634fc0178e69008e39d403e84d11cf639c424380690e963fe404b924b1b8e0a4c72281eb05f901a67b6876d19f239dc0a688131b21011e03d8f431cc20f5c0348ec3009e35c47b48de700723fec69f8489206a10e43a580470fca39dc201814d0bca083c072872e805f01ec25d80cb1cc234fc26c84e109be134c7388e7d1cf639d417c83d901aa40d43a387d10fbe119c327926d05220e041b98e57038a0e6c0a8833b005d037e2e085c3156d03762e08d8881071c7c38e84e30d82) (q (ReplayFast.packedGroup 6 0x17c00586f50e221bdc110835f2186105c25280da8017002c059823d0c7e006432085f48017007c57b800b016a2dc4024865a801702d400586e7004200f49b48d4b16e100f657b801e8043007c05a800b22ee192462a8b711ff60d44029401f816a002c37b803d0c9218ac5b88c711d86007c0108e530866302c62a85f9167202dc61a403d80d602d400586e70dea1c4437b95870c9a006411080790c3225bc05f86f70442002c7a18ffb1d86027401080d7085e04cc99b803d0d2901e6035864d0032561c37b82d70172027432d82fd017a00f403c40b98dee088405a86f5017d01ae05a86e70dee184c99a806b16e218fc320801904421a545ac406b9d86008403540b58172002c05a95870dea08f491780e90afa039a05ac00b01723b9c3898711016a03441bf40b5816a002c039823d0dea103c2be8352816b002c05c8ee70e261bd438886f70c9a192400c8c99044202d41bf840f01ae020c09940d7816608f400586f5134e26bc4d589ad01ae26a205cc23d00161bd407680f1189e116c05c40f181da08f437a86f7088a112c632864d003208840418bf281db08f400586f52b0e03b462a84490afa31aa076d5870c7e18ac362933481cb30a42528b8280ef01cc072807681671bdc1498221016503a622f84551891039e622845718d5023604680e581ca497c5b340e5887a112c5b240d1a2aa12ba05fc08316b102d637b80b517e61a5405b8c2e816b08f400586f5088a114422d80b5017315f462840b580161bd48aa857d188902ce059829300161bd437b856d10122fd2059c00b0c61014e11e87130dea1c446328b710872312420780f511a6014c22c40a18dea00dc1d2409f80b609aa04bc09b0e52099a024c0bd1869002e04d8097027a002c04b86eb06b1002e005809f012e094c024409f812e30d453e8079003218fa03cc6f7044201e204ec7130e2208c204bc0492596002c04b82f50741025e37b822107d9012604b8019153d002e00580490c89002e00580490c7a30d2005c6f7017a002c37a80368093012404e92cb1575027600c80978dea1bdc110934917d2020e01b869480931bac79d8ba905ae08dc00f80350dea1c4411e862b082a19246248b710bf610fc62a4043967a00de00880432606010c024803701aa21bc41f8641002201bc8d3806d842e4ba2021c0112682022c03780112692010c01280d510de1ed40368217017d01b600889f3153d010e021809f009300449a04015802a04aa021c01100de035443787c9009201b43cb89f3071e010c818809701e209b404192e8812f1e5c1dd8d3522862f7c0664083a072028a036c011153d019e33886a9040d012e60b86770e19012606a886f107e004495e930326824c6c53d404380224ccc0259340806f004408440338b9a17445a340318d0631f2017c28b0471008e51a8b21137e041c58d401b844201b2008c01b075a00440f383cc803701bc019803d002200c4019802f00ce0a0c0118d3b0106006c074870c8063004401b803300ce0a0c2d6804303523cfc018802f0046020c788801b01d2443c40180cd046a012430c8446810719d400d4043802201bc08a80b7002200cc03382830b5a00bc011801b20b22aec02183e880cf00cc017801100ce16b480192cb02d9019e019806f007b02dc0934033802200cc03381eb00de025c01e406783d601bc0d68159079d00f68d78fda806700440f5802f01da004403780971b46200c873402f90ca0042016c809017d006e3928da300962722008c03701060044033801b07460ca4646909a8037006c94280ed00ce368a00dc08300ce00f400d808f005a01bc7b4835f23ea4aa4700402d89ae13da00dc02d0106019c31e8011007a08f4037867919ae00cc05b83510d2e006c0178e3d1a2e3f72019c0670166004433c83551fa60044041806f0066138488f91f51d8e3ff438983228067020c033863d007a00ca016c08300ce00f4050809d005a1ac4270863d006708f403780b7005d00b6019801100de1aa4016808f016a326c7ee40b580ce05341e7402d8d5200443398033013a028403780cd003700b400d80f70c3d00ce04e80110142019c041803d047a00dc06483ad0d6254d48bb803319ae15f420f403380de023c0198f6902ba0892050c2db0b75027626b84fb00cf004401e806f0cee1e5447182fb2402011c78f809d014243b41d68067011e31cc73240a1802200f45ea409d87463c5c0268ff2802301bc00880ed010600f411e80a101da290c06791050139028611e806f0ad6109c096850b019e441451c80b906c6023c5d5923f1c9640540a280d0813b270c51c8363064d00460728011013a3cac81b84fa813b3cac53e8083007a01bc073809d004202d41f28ec7014212c205ac0bd005e08f204ec23d007a020c7958a7d017a10c4017c02f198d004605e806f024e4a141a880e50752020c01e80370022007c01a809d074e1f14209409d9e5608f45588675157611fc0508ec31c7612c40a785330829004694280e51e56020c0088ab71cce04e2041c03d010602740768da30d32480204ec08301da02d41d1803d0046368c62f8675013902d604180ed0291020e1d4928517c254e404180b514f20d6a05ac037007a17fc09780832a722f841d48a7d017a237c959868910d9020e82f8f2b006e075c09e85c8807b192401e864d0106) (ReplayFast.packedGroup 6 0x1ec0bf403780162cf2008c6931a6a3f7a005c01100164d02012c163120a0062005c0ad0142002c0128a7d01aa21bc41f80370162023a01bc02501aa21bc41f8a7d001615cc10580b3016e01dc01b809f016a19dc0508045113102de01280d510de20fc005889d047902d685080368167028406140458a1a143c3768044804b00dc03b850d0a1e1bb4050809f0c5e0094022c673008a047203bc11900de00dc05080b3011e045403b80b5006e0284059808f01aa21bc41f8a7d2a460fc448b865e80ef00dc05080b3011e16ac03b809e816b002c53e80d510de20fc2b940b3801629f406a886f107e02c6105857280171c9439380370142027c037801113b22a0c5f8800b0162292a005c09f17e2002a058c0a1004a023c34580d4814300dc66b809e80bf16b402f409f802202c204ec43d089632841258cb680c30e8c1c4402f8cee0182000c001005d0236000821c810700042ae407f8002154a03dc0010a6901e6000950480ef00049c2406b800210b2031c00120b10186000920c80bf0004801405d80022fda02cc001103901560008ed480a700047bc404f8002321a024c00121b900fe0008200807b00043794023804627fa01ac0010e2d009e2d2801880430004585401f8002418a00cc019152a1c9c595401980222caa005c06f006e002c1d9871f0e3a0ec434f91c1011e00642e4935d00123c4c56b40198002168c86e8e5c802700244f4400b804a4d02000c09b047a007c0098001185610ec7a18c288003004c11e801918523da40058c1b17d2004c00f8453186a2e3c11f8000803f004c7b480131ff63b0c027809b0e22002c15e80130e261bdc6188be902de2e0c0aa8bd9035e563a00cc0130dea555a009c019047a01ac224856b00c6004c00586f50e221ba42b680210aca007c75386d302d655da00fc019047a01ac22f856b0dea15b43748063089200842b2804909aa1dec22a800b003e2e8c5ce8dbd295e014c03c401f803208f4035845f00c611240108455013615ac37a856d0dd215943bd84270dee4e7490d8f53003e554461440218ef61bd42b686f70abe2e9401e93c11855007e005871100aa439200cc06b00c6002c37a801909be007c0108c23188a0f7402f8ec680430084031401f80c6006411e8451003e0284010845718d6004c360806300421bd4388871311ca137c01f40218dea155c2be401f80c6004c00587111d4e1b4c63085570b89006611e86f5003201c437a840f0016307412f8c28803308f400c801f087e026c615401f847a01ec03b86f50e221c4c47280630026002c0308c1d187e0364360857d189615142ac82c7099a2efc63e8bd100fa09541248bed18060b740104019804e007c0058c1f04aa00645f7401f8016307c37a87110e26004c75386d3003e12d402c8415006a047c1248c04803f1bd40058c1f047a0f7c99d8255003d009e02e823d0896002c0138c2504aa00645fc40278026018c37a87110e26239411e8445089601fc2be86e70d821c7472d82e3004d01fe6308c6b00261b0403184d5007f054401f891080f7042c22a8449187d017e99d805e80f32fd43bd8b9880bf098c12a805f0c0e2fe2031c09b00f62f64619807900d60174009807f047a06e40058c1b01b2018c38986f50e2215f40a3855b027646a40b78c2b087e30a42078491090203948878c2d1ff20afc8c0874680ff08f403d809b00d61bd46188455089230a4615873b02c101ee02e806b00f2026c00586f5029630c411e84550892117c6148c2b0092134c6de94af048101e604d807900ba08f4035808308ae004c03f854500162eec60d8c3503861b0461b82c7099e018c0058c1b01b201ec77887130e220954a0f824917d205bc04f8000810701e466e806b00161bd404d8c1b18520f7499d825517d101fe04d8c3280f301e403f863118d101fe03c8c3300d6017403f8c53245e057c623407f978e01fa03cc06b00ba01e4041808d0a2e2f02046d22f02be2efa041c0790c622f1203cc06b00ba004c0058711010615242a78079017a18c46118c51049230243538fbf0da1020e37a856d010501fe37b807e81071bdc03f80798dea0fa2035c09b16c1018661f8c43088a2d9202ec01300161c4436986990016004c3248ea6807b002c0a183d28027004c01e805d04c60924030403d8016004c5fe803d0c9a309202ecb5b007a0172030c64d1815017e02f806116b209245f1406184aa0e4a02fc00b16be2f9c1218bfc8027002c37a87110dee004c322863d233e00845fc82b70105008600587110dee07dc010401f92162fca009c013003e181c04d8c348027007c009805f0c0a221c11e405f8dce1934308401f8026002c38987110dee0184610806b03ee017c0b48221183a12e45c0801f219901ae005806116be09745f3405f80be09aa030c26300262dac00587130e221bdc12b8b5903ee09ac0b4822100be12e45a790cd16ca007ea71848914fa2bc2009c63f003e002c009405d8c9a2dc2029c23f1735012626987130e2208f407490d12aa2151402e806106b9007e00c801e807b002c128824b16bd00868668220803f08f4326808d0c9a08f400586f709a618fc5b88c2501d2039c1af8431085e15142ab855b18de2f2400f860f0492302a00fc1c30016309406c80630e261b9c3888c710c260b1c267809f00f60d74778941e8033)))) (q (q (ReplayFast.packedGroup 6 0x4e00681090026188c04d9547003b3e4404f4013801a04242e6806f022a02e405f809b0c461c0418781530bd2025c7bf92e901b220f418a87bf0f8e212403d822b06960dec2f091c50a9a00c2006c06f0d32473479e8013001a00741d183a9047a008408c82211012009430d802f02060dac01b80192776173c8d3883d108a211c42788050f7a00d41fc8463124a376c2468107052e02a408d403581a20204092402f80de1a640068f3d003a0ea42d08021044220241d190110eb200dc8e683d3052a01a49514025801a3cf400e88ed066a0f4a010c315003b004c34c800d003a19dc3698e6f2399007613e806f2692088400688091bb21a646f4811900263cf48e685ef047a00740398ffb1a52008434d86d30daa379401b87150c36130c7c191a70fb6211c3ce8269247200947a1819f00e2377a012d3491ff634a46dd81b3036a36846bf80f3004a4f5464284851bc500967fd8145035d00868399064803b01bc9a488090026088400691cd0d3239bc11e86d50182181c120400d9e7a0b641748065239a1a6411e80e7001a0dac06e80df0b82305c00e901113e6149a00ec01300de04649a48809006e4f541fc916d108e1ebc3de92e9020a4d4c7c88da701fe028c90a930e801b039c03291cd001a2adc00e85c8801b004c8e6800d0cde1b2433b80e7047a16c434c806f2ab6137c86b8d1f007e009400c803700424f52012cf3d075234ec19e402182320fe406780b7018608649ee400d80323cf48e680e715a2004c2d886990d9e186c08c800d2ab654cc01b8021122e20f479280c2804301bc08c823d002601941fc80d101023604056906127a900360738119239a019455b800d0b91004e79e801305b208f433a806500de009418a802113c2403c04680190232238c06680fb002a00da012cf3d00260b6433a91cd0d3201bc8078025074618b403382292ab6136c01b857d0ada08844048dd4804b3cf484c8012803b003408c4013802619d479e8065239a1a6436984f31ac2046404682b90b9218b400640138cea3cf40328699010a3fec00986d3221e125c17182df193203f401b40138cea02147fd8f3d00ca473456882d91cb6033426f900f00c615f425583d0801f106c11e400d847a2a7c03792e904fa004c1058219020a002495e83fb003a00dc017871f239a1c6c1c7800d021219f405186212456253c41e84610f8e003c0128f92805f19dc01a955b0b8e305c08882b7145209b436980af0c01007633b80352ab61a4c63b919b182e0444514869a80272a7caad8013003a19bc008879718ee08544f980590106029432494e31269007601b8a9f002626c403792e9047a4d2431c9547222e02c418383b3274e3cf40ff8236802b01bc029401380de4ba454f80a3002600dc33780110f2e0e3c00a87cb207209b4052401580de1edc9a48f908027028c009801900de4ba454f823d0b9e00540848f3d071e003c3e587b710822e9c95a85eb01fe0cdc95e400f80de4ba4051830b084650c498781050042003a00ac06f25d20c2c11e86212692445a009c06f25d22a7c11e8d4706d616f485680370cfa1a64009838f0212028c9988621107a25343e384611f26058c6d74013806e01bc974805d00823a1408f930e801f028c9ea806f25d22a7c33b8bf1005e4af40078037023201bc9a492bd25d2028c185879927a9003e7fb8c7700221e5c08481191ed6186c1c7826d172623ec81c400d801a0c5433b80150096004c01b83b707662fc40078cd727aa00e415d8625217620e400e40398cee4d3c037831517e204641058039060e176497493491055004e009804b818a03ac33b801500960adc15d848b018a003402483b70766200c60b871b2ab62f7c9dd84df0b5e035408b8099034a05041c581571e863b8a025c06f018a0054006867700920edc1da83b311c6012c02885af17be305c73240518cee03542f9814100fe089402d805102ad012e471955b009503ae33b80eb13d103561908170818b01bc01080c4807300e41c540c5823208f447180d5006e031402440d591c6010400c8315076e0ed488780af00a74af428183fb25b6002c9744015801a0c541c08281006e014c44780410032335c03792bd0a0608f400a800b019d005608c83fb002a4b6a029c31527aa08f414080370232173c1be826d002a348441e884f1a9e24945ef8018802b18e408c400d871e072c08e8053001a01bc17481db062a19dc0f68347002a007c08c88e3006e044c30d80d5078e1f740788d2a80a70c540e5811d00de456417481db071e19dc0f6805325d20c5406a80bd0cee0f1c3ee80a30f921ed47c889152071047e0789309257904760e5831503da1f3433b805305720b7c38640c381b63714061400b8016556208cc00b1665008e00580228067002c01941158016048a086c00b0219006e005801a8217002c4c440818016020202bc00b00ad04260058b38820f002c50840f7801625fa07ac00b051103c6005898a81db002c48740e9801622d2073c00b127103960058a5e81b7002c58c40d7801627fa06ac00b1541034600589f08187002c57540bf8016275a05cc00b13a502de00589ca816b002c44b40b380162cfa058c00b148102b60058a568143002c53b409f80162862047c00b149101ee005899280ef002c4ae404587661c7c1d88f3d06320e1c02490b3026e) (q (ReplayFast.packedGroup 5 0x3b3a006c09b29290016035837880072a7c000c001001a1922000cfeb0002004c05e80370232005400180050146008408240058002004c05e8feb002a001400890368007000400980bd1fd600540028011228601bc00192e907523cac01d400380de00540008feb020e02fc3ac800300320034097807702ca18ac6d6401580de0004009802925d2000400980bd00523fac01b811900de0034084823d0c42085c00a40119fd600440008013005202f4006806f0212046401b8623014636049744015814635d4974401180de00041748013017a20240864003800619bc01b80110cee04640378001002602f47e980a3020a008497440118cee19bc0008013017a00160378037023202d4467802101d1000e0008013002202f403780031126233c01b81191b0203a2001cbdf000a000c38f40058002074400940038b86044a000c001003619dc01c86cf0dae1a7c60b83b72206006c01c80010cee1b3c34f86d7182e45ec024800d002a001400185330a823802001c001003600e433b86cf0d3e1b5c60b917b02620edc33e8fab01c600340014015803600e400086770d9e1a7c36b8c1722f604c41db867d1f56038c006802f0007009400f830700060e2401b826d002900be00d80010cee003409880cb0f2a038c03783472382228485d8f430129001600680048037003428d806f269218ac00d4025803e4cbc401401f8e361c7c1db8802800b059c11e4001801a0014000801f22860e341d98319105a4bfc1c38283076200c42c98078803f001400689b1047500060008677008e00e4002800d00223f7c02286c51d4640b415b40018cee011c0248005001a169c1a38101000245ec8c68caa800304c40004005807a001400f93c6802b042408c803301c203b496093f2800b005433b803d000a403c9e3400580de00f41db80150f2e012401a80c902ee19dc8bd80c70176003438e871f0cfa1b140e6807d0b864cbc1c485af0de209b425384a1057a08f421a83ef0416013c9378005005e00940214015807a02ec00a86cb0d8a3f7a00acf1f050600f40268037007e08f400681090232188402080192382005201fd3c7007b26c401e4025804a1822018c17f1d5603e4018403d807a443c4018f4c807b021c044806104f900e603788e2806b05d424993b680633c5401e402f8a5a190a012c09d0c85008610c8f910f721ecc42a87c70616029a00ec5bd0031004e03781190026202418a806c80270464006810900261ee4421862b225d004e08c800d021217340378013006e007408a80b9017e026c3118701061e17a47bf92e9107a040c3df884901ae0d2c2a685e0803b046404d83130039) (ReplayFast.packedGroup 3 0x46401b800d003d004e00080b28023007400c82590e3d001600080b3003e01bc0678005006e0464006c633002500160378091000601bc067801f0232006c002800901ee0042002c30b000a0034084401b803e000c045830b016e046430e81092a72006a00fc0210145002600f80250002002407a4025805e00262d483c101fe179c1f8802500120464014808b0bb602da017c1191e62002408580b7000203bc2ec808b01de08642474029823202dc0458219065a0c240584025800215ec1ff8a9e8043146c001401f800218fa00cc01f003a166c00c401f8a26006200dc6b300ad005604d8b968027026c6c040118136))) (q (ReplayFast.packedGroup 2 0x26c08481190b9a17a442387bd021e00347c8808f0bfe0282006c10902321734002800b0b5201542f488470f7a001c004809b002a3e4407f8d03086637ac00780230bfe0392005c08b003e024c00b8373001a0c94002810b001600ac06987b30f76009c3e3881b0022036c280856d0a510036009800500be) (q (ReplayFast.packedGroup 1 0x2c2d4805510120464000863f234e211c3de809b00590026002800b00020034004864d00e90036003800b000218f432280050b52015440482210116) (ReplayFast.packedGroup 0 0x180010156002401b8007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36815 : (runProg 6 (evenMask 217) (s36815,get4 s36815 0) p36815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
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
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h48 h64 h72 h76 h84 h92 h94 h100 h112 h114 h123 h124 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36815 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3674,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),(R (R Z5390 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1734,Z6414,Z1734,Z1734⟩,⟨Z2643,Z7582,Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3931,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,(R (R Z5601 u48 48) u112 112),Z1058,Z1058⟩,⟨Z1924,(R Z6738 u92 92),Z1924,Z1924⟩,⟨Z2829,Z7799,Z2829,Z2829⟩⟩,⟨⟨Z459,(R (R Z4564 u48 48) u112 112),Z459,Z459⟩,⟨(R Z1232 u72 72),(R (R Z5771 u48 48) u112 112),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R u57 Z2086 57),Z6890,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3033 57)⟩,⟨⟨Z649,(R (R (R Z5036 u48 48) u112 112) u114 114),Z649,Z649⟩,⟨Z1487,Z6058,Z1487,Z1487⟩,⟨Z2310,Z7213,Z2310,Z2310⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3726,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u114 114),(R (R (R Z5447 u48 48) u100 100) u112 112),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z1789,Z6514,Z1789,Z1789⟩,⟨Z2669,Z7614,Z2669,Z2669⟩⟩,⟨⟨(R Z294 u72 72),(R Z4266 u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5636 u48 48) u112 112) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1961,Z6810,Z1961,Z1961⟩,(R u127 Z2860 127)⟩,⟨⟨Z485,(R (R Z4654 u48 48) u112 112),Z485,Z485⟩,⟨(R u121 Z1280 121),(R Z5814 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2138,Z6938,Z2138,Z2138⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z689,(R Z5245 u124 124),Z689,Z689⟩,⟨Z1582,Z6134,Z1582,Z1582⟩,⟨(R Z2347 u125 125),(R Z7310 u92 92),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3778,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z972 20),(R (R (R Z5492 u48 48) u112 112) u124 124),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1823,Z6606,Z1823,Z1823⟩,⟨(R u20 Z2686 20),(R Z7692 u92 92),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4344 u48 48) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5687 u48 48) u100 100) u112 112) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z6838,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2910⟩,⟨⟨Z545,(R Z4683 u114 114),Z545,Z545⟩,⟨Z1349,(R Z5854 u114 114),Z1349,Z1349⟩,⟨Z2187,Z7012,Z2187,Z2187⟩,Z3353⟩,⟨⟨(R u7 Z722 7),(R (R Z5285 u48 48) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1612,Z6206,Z1612,Z1612⟩,⟨(R u127 Z2441 127),Z7442,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3574⟩⟩,⟨⟨⟨Z88,Z3833,Z88,Z88⟩,⟨(R u20 Z988 20),(R (R Z5559 u48 48) u112 112),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1871,Z6674,Z1871,Z1871⟩,⟨Z2761,(R Z7746 u92 92),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4443 u48 48) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),Z5722,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),Z6864,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z4959 u48 48) u112 112),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u20 Z1396 20),(R Z5990 u92 92),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2236 u123 123),Z7105,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3413⟩,⟨⟨(R Z782 u48 48),(R Z5352 u100 100),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u65 Z1694 65),Z6342,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2556 u114 114),(R Z7524 u92 92),(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z859,(R (R Z5400 u48 48) u112 112),Z859,Z859⟩,⟨Z1738,Z6434,Z1738,Z1738⟩,⟨Z2651,(R Z7588 u92 92),Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4096 u48 48) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,(R (R Z5610 u48 48) u112 112),Z1070,Z1070⟩,⟨Z1937,Z6760,Z1937,Z1937⟩,⟨Z2848,Z7810,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4596 u48 48) u112 112),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1239 57),(R Z5784 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2102 57),Z6894,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u64 Z3089 64)⟩,⟨⟨Z653,(R (R (R Z5040 u48 48) u112 112) u124 124),Z653,Z653⟩,⟨(R (R Z1497 u94 94) u125 125),Z6078,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7246,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z916 u84 84) u114 114),Z5464,(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨Z1803,(R Z6538 u92 92),Z1803,Z1803⟩,⟨Z2674,Z7628,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4286 u48 48) u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1108,(R Z5648 u124 124),Z1108,Z1108⟩,⟨Z1966,Z6816,Z1966,Z1966⟩,(R u127 Z2865 127)⟩,⟨⟨(R Z514 u12 12),(R (R Z4659 u48 48) u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5820 u48 48) u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6949 u92 92),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R Z701 u94 94),Z5259,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u127 Z1586 127),Z6150,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2391 126),(R Z7333 u92 92),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3784,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z976 20),(R Z5506 u124 124),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1827,Z6622,Z1827,Z1827⟩,⟨(R (R (R (R Z2716 u84 84) u100 100) u114 114) u124 124),Z7708,(R (R (R (R Z2716 u84 84) u100 100) u114 114) u124 124),(R (R (R (R Z2716 u84 84) u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u71 Z331 71),Z4360,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5691 u48 48) u100 100) u112 112) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R Z6842 u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2917⟩,⟨⟨(R u76 Z577 76),Z4700,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1364,(R (R Z5860 u114 114) u124 124),Z1364,Z1364⟩,⟨Z2196,Z7060,Z2196,Z2196⟩,Z3373⟩,⟨⟨(R u71 Z736 71),(R (R Z5295 u48 48) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1640,Z6226,Z1640,Z1640⟩,⟨(R Z2449 u112 112),Z7466,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3841,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z994 20),(R (R Z5567 u48 48) u112 112),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1897,Z6690,Z1897,Z1897⟩,⟨(R Z2769 u125 125),(R Z7752 u92 92),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4462 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R (R Z5735 u48 48) u112 112),Z1182,Z1182⟩,⟨(R Z2052 u48 48),Z6874,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u121 Z2952 121)⟩,⟨⟨Z621,(R Z4989 u124 124),Z621,Z621⟩,⟨(R u20 Z1403 20),Z6006,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2241 u123 123),(R Z7128 u92 92),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3422⟩,⟨⟨(R u76 Z790 76),(R (R Z5357 u100 100) u114 114),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1701 65),(R Z6362 u92 92),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7530 u92 92),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z869,(R Z5413 u124 124),Z869,Z869⟩,⟨(R Z1760 u100 100),Z6462,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2660 u123 123),(R Z7592 u92 92),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z268,(R (R Z4228 u48 48) u112 112),Z268,Z268⟩,⟨Z1075,Z5620,Z1075,Z1075⟩,⟨Z1951,Z6793,Z1951,Z1951⟩,⟨Z2852,Z7823,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4624 u48 48) u112 112),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1265 121),(R (R (R Z5796 u48 48) u112 112) u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2119 121),Z6898,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z673 u30 30),(R (R Z5201 u48 48) u112 112),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1554,Z6094,Z1554,Z1554⟩,⟨Z2332,(R Z7255 u92 92),Z2332,Z2332⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3750,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,(R Z5475 u114 114),Z958,Z958⟩,⟨(R Z1814 u100 100),(R Z6554 u92 92),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2678,Z7641,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z306 7),Z4303,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1118,(R (R Z5666 u100 100) u114 114),Z1118,Z1118⟩,⟨Z1972,Z6825,Z1972,Z1972⟩,Z2874⟩,⟨⟨Z519,(R (R Z4663 u48 48) u112 112),Z519,Z519⟩,⟨Z1322,(R (R (R Z5840 u48 48) u112 112) u114 114),Z1322,Z1322⟩,⟨Z2171,Z6980,Z2171,Z2171⟩,Z3323⟩,⟨⟨Z705,Z5268,Z705,Z705⟩,⟨Z1591,Z6166,Z1591,Z1591⟩,⟨Z2401,(R Z7356 u92 92),Z2401,Z2401⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3803,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z980 20),(R Z5523 u100 100),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1831,Z6638,Z1831,Z1831⟩,⟨Z2735,Z7728,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z336 7),(R Z4399 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),(R Z6846 u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z2926 u128 128)⟩,⟨⟨(R u76 Z585 76),Z4921,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1381,Z5958,Z1381,Z1381⟩,⟨Z2209,Z7074,Z2209,Z2209⟩,Z3380⟩,⟨⟨(R u71 Z745 71),(R (R Z5320 u48 48) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1657 u92 92) u128 128),Z6262,(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,⟨(R u57 Z2518 57),(R Z7502 u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,(R (R Z5575 u114 114) u124 124),Z1044,Z1044⟩,⟨Z1903,Z6710,Z1903,Z1903⟩,⟨(R u126 Z2806 126),(R Z7757 u92 92),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4488 u48 48) u100 100) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u20 Z1195 20),(R Z5750 u124 124),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R Z2056 u48 48),Z6881,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u121 Z2963 121)⟩,⟨⟨Z631,(R Z4997 u100 100),Z631,Z631⟩,⟨(R u20 Z1412 20),Z6022,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2250,(R Z7135 u92 92),Z2250,Z2250⟩,Z3428⟩,⟨⟨(R u1 Z814 1),(R Z5371 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z6378,Z1712,Z1712⟩,⟨Z2618,Z7559,Z2618,Z2618⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,(R Z5429 u124 124),Z882,Z882⟩,⟨(R (R Z1764 u100 100) u114 114),Z6486,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2665 u123 123),(R Z7596 u92 92),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z290,Z4254,Z290,Z290⟩,⟨Z1082,(R (R (R Z5632 u48 48) u112 112) u114 114),Z1082,Z1082⟩,⟨Z1955,Z6804,Z1955,Z1955⟩,⟨(R u127 Z2856 127),Z7832,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4644 u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1274 121),(R (R (R Z5800 u48 48) u112 112) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),Z6924,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u127 Z3257 127)⟩,⟨⟨Z679,(R Z5220 u124 124),Z679,Z679⟩,⟨(R Z1578 u63 63),Z6114,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2342 u125 125),Z7299,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3509⟩⟩,⟨⟨⟨Z35,Z3757,Z35,Z35⟩,⟨(R Z967 u84 84),(R (R (R Z5488 u48 48) u112 112) u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1819,Z6574,Z1819,Z1819⟩,⟨(R u20 Z2682 20),Z7671,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z317 7),Z4320,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1126 u94 94),(R (R Z5674 u100 100) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1976,Z6832,Z1976,Z1976⟩,Z2888⟩,⟨⟨(R u76 Z525 76),(R (R (R Z4668 u48 48) u112 112) u124 124),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R (R Z5845 u48 48) u112 112) u124 124),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2180,(R Z6995 u92 92),Z2180,Z2180⟩,Z3339⟩,⟨⟨(R u7 Z714 7),Z5272,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1597 127),Z6190,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2427 u63 63),Z7393,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z984 20),(R (R Z5544 u48 48) u112 112),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1835,Z6654,Z1835,Z1835⟩,⟨(R Z2745 u61 61),(R Z7741 u92 92),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4422 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R (R Z5703 u100 100) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),Z6858,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u76 Z594 76),(R (R Z4945 u48 48) u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1391 u92 92) u123 123),Z5974,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2222,Z7093,Z2222,Z2222⟩,Z3386⟩,⟨⟨(R u71 Z751 71),Z5341,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),(R Z6310 u92 92),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),(R Z7512 u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3612⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3868,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1051,(R Z5588 u100 100),Z1051,Z1051⟩,⟨Z1920,(R Z6721 u92 92),Z1920,Z1920⟩,⟨(R u126 Z2818 126),(R Z7765 u92 92),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4508 u100 100) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1217,(R Z5766 u124 124),Z1217,Z1217⟩,⟨(R (R Z2080 u72 72) u112 112),Z6886,(R (R Z2080 u72 72) u112 112),(R (R Z2080 u72 72) u112 112)⟩,(R u57 Z3020 57)⟩,⟨⟨Z641,(R Z5019 u124 124),Z641,Z641⟩,⟨(R (R Z1470 u30 30) u61 61),Z6042,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2268 u12 12) u48 48),Z7165,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,Z3445⟩,⟨⟨(R u65 Z843 65),(R (R Z5383 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,Z6394,Z1724,Z1724⟩,⟨Z2632,(R Z7568 u92 92),Z2632,Z2632⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5397 u48 48) u112 112) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1735,Z6418,Z1735,Z1735⟩,⟨Z2645,Z7584,Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3939,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1060,Z5605,Z1060,Z1060⟩,⟨Z1925,Z6746,Z1925,Z1925⟩,⟨Z2837,Z7801,Z2837,Z2837⟩⟩,⟨⟨(R Z461 u12 12),(R Z4582 u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1233 u72 72) u84 84),(R (R (R Z5772 u48 48) u112 112) u124 124),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨(R u57 Z2089 57),(R Z6891 u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3034 57)⟩,⟨⟨Z650,(R (R Z5037 u48 48) u112 112),Z650,Z650⟩,⟨Z1490,(R Z6062 u92 92),Z1490,Z1490⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7217 u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3727,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z5452 u100 100) u124 124),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1790,Z6518,Z1790,Z1790⟩,⟨(R u20 Z2670 20),Z7616,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R Z295 u72 72),Z4278,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1103,(R (R Z5641 u114 114) u124 124),Z1103,Z1103⟩,⟨Z1962,Z6811,Z1962,Z1962⟩,(R u127 Z2862 127)⟩,⟨⟨Z486,(R (R Z4655 u48 48) u112 112),Z486,Z486⟩,⟨Z1282,(R (R (R Z5817 u48 48) u112 112) u114 114),Z1282,Z1282⟩,⟨Z2145,Z6939,Z2145,Z2145⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z693,(R (R (R Z5251 u48 48) u100 100) u112 112),Z693,Z693⟩,⟨(R u127 Z1583 127),Z6138,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 Z2380 126),Z7320,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3780,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z973 20),(R Z5494 u114 114),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1824,Z6610,Z1824,Z1824⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),(R Z7693 u92 92),(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4347 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5688 u48 48) u100 100) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),(R Z6839 u92 92),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2911⟩,⟨⟨(R u76 Z573 76),(R Z4684 u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1358,(R (R Z5855 u114 114) u124 124),Z1358,Z1358⟩,⟨Z2188,Z7014,Z2188,Z2188⟩,Z3355⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5292 u48 48) u112 112) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,Z6214,Z1614,Z1614⟩,⟨(R u127 Z2443 127),(R Z7444 u92 92),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z989 20),Z5562,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1879,Z6678,Z1879,Z1879⟩,⟨Z2764,(R Z7747 u92 92),Z2764,Z2764⟩⟩,⟨⟨Z387,(R (R Z4444 u48 48) u112 112),Z387,Z387⟩,⟨(R u71 Z1172 71),(R (R (R Z5732 u48 48) u112 112) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),Z6865,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2947 57)⟩,⟨⟨Z599,(R Z4964 u124 124),Z599,Z599⟩,⟨Z1398,Z5994,Z1398,Z1398⟩,⟨(R Z2238 u123 123),(R Z7118 u92 92),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3415⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z5353 u100 100),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u65 Z1695 65),Z6350,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2563,(R Z7525 u92 92),Z2563,Z2563⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R (R (R Z5401 u48 48) u112 112) u124 124),Z864,Z864⟩,⟨Z1743,Z6442,Z1743,Z1743⟩,⟨Z2652,(R Z7589 u92 92),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4116 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1072,(R Z5611 u114 114),Z1072,Z1072⟩,⟨(R (R Z1945 u46 46) u54 54),Z6764,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2849 u63 63),Z7813,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4614 u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u57 Z1242 57),(R Z5786 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2112 121),Z6895,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u64 Z3090 64)⟩,⟨⟨Z654,(R Z5042 u114 114),Z654,Z654⟩,⟨(R (R Z1498 u94 94) u125 125),Z6082,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2323,(R Z7249 u92 92),Z2323,Z2323⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z922 20),(R (R Z5466 u48 48) u112 112),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1805,(R Z6542 u92 92),Z1805,Z1805⟩,⟨(R u20 Z2675 20),Z7630,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4288 u48 48) u112 112),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1112,(R (R (R Z5656 u48 48) u100 100) u112 112),Z1112,Z1112⟩,⟨Z1968,Z6817,Z1968,Z1968⟩,(R u127 Z2866 127)⟩,⟨⟨(R Z515 u12 12),(R (R Z4660 u48 48) u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R (R Z5821 u48 48) u112 112) u124 124),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6957,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3317⟩,⟨⟨(R Z702 u94 94),(R Z5262 u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u127 Z1588 127),Z6154,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2393 126),Z7339,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3786,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z977 20),Z5510,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1828,Z6626,Z1828,Z1828⟩,⟨(R (R (R Z2717 u84 84) u100 100) u124 124),Z7710,(R (R (R Z2717 u84 84) u100 100) u124 124),(R (R (R Z2717 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4362 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R (R Z5693 u100 100) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),(R Z6843 u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2920⟩,⟨⟨(R u76 Z579 76),(R Z4704 u124 124),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1365,(R Z5866 u124 124),Z1365,Z1365⟩,⟨Z2198,Z7061,Z2198,Z2198⟩,Z3375⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5296 u48 48) u112 112) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6234,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2507,Z7490,Z2507,Z2507⟩,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z996 20),(R (R Z5568 u48 48) u112 112),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1899,Z6694,Z1899,Z1899⟩,⟨(R Z2770 u125 125),(R Z7753 u92 92),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4473 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u20 Z1187 20),(R (R (R Z5736 u48 48) u112 112) u124 124),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2053,Z6876,Z2053,Z2053⟩,(R u121 Z2953 121)⟩,⟨⟨Z625,(R Z4992 u100 100),Z625,Z625⟩,⟨(R u20 Z1405 20),Z6010,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2242,(R Z7130 u92 92),Z2242,Z2242⟩,Z3424⟩,⟨⟨(R u76 Z796 76),(R Z5358 u100 100),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1703 65),Z6366,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7550,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z875 20),(R Z5415 u124 124),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6466,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2661 u123 123),(R Z7593 u92 92),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z269,(R Z4232 u114 114),Z269,Z269⟩,⟨Z1076,(R Z5623 u124 124),Z1076,Z1076⟩,⟨Z1952,Z6795,Z1952,Z1952⟩,⟨(R u127 Z2853 127),Z7825,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4627 u114 114),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1268 121),(R (R Z5797 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2121 121),Z6899,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3205 126)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5206 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1564,Z6098,Z1564,Z1564⟩,⟨Z2334,Z7261,Z2334,Z2334⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3752,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,Z5476,Z961,Z961⟩,⟨(R Z1815 u100 100),(R Z6558 u92 92),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u20 Z2679 20),(R Z7650 u92 92),(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4306 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1121,(R Z5667 u100 100),Z1121,Z1121⟩,⟨Z1973,Z6827,Z1973,Z1973⟩,Z2878⟩,⟨⟨(R u76 Z520 76),(R (R Z4664 u48 48) u112 112),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R (R Z5841 u48 48) u112 112) u114 114) u124 124),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2173,Z6990,Z2173,Z2173⟩,Z3324⟩,⟨⟨(R u7 Z707 7),Z5269,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1592 127),Z6170,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2423 u48 48),(R Z7358 u92 92),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3805,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z981 20),(R (R (R Z5525 u48 48) u100 100) u112 112),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1832,Z6642,Z1832,Z1832⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7734 u92 92),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4400 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R Z5699 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),(R Z6847 u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z2928 u128 128)⟩,⟨⟨(R u76 Z587 76),(R (R Z4930 u48 48) u112 112),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1384,Z5962,Z1384,Z1384⟩,⟨Z2216,Z7075,Z2216,Z2216⟩,Z3382⟩,⟨⟨(R u71 Z746 71),(R Z5325 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6266,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2522 57),Z7506,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3609⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,⟨Z1046,(R Z5579 u124 124),Z1046,Z1046⟩,⟨Z1905,Z6713,Z1905,Z1905⟩,⟨(R u126 Z2807 126),(R Z7759 u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4500 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1206,(R (R Z5754 u48 48) u112 112),Z1206,Z1206⟩,⟨Z2059,Z6883,Z2059,Z2059⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨Z632,(R (R Z5000 u100 100) u124 124),Z632,Z632⟩,⟨Z1447,Z6026,Z1447,Z1447⟩,⟨Z2256,Z7147,Z2256,Z2256⟩,Z3430⟩,⟨⟨(R u1 Z817 1),Z5373,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1715,Z6382,Z1715,Z1715⟩,⟨Z2619,Z7562,Z2619,Z2619⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z895,Z5434,Z895,Z895⟩,⟨Z1773,(R Z6494 u92 92),Z1773,Z1773⟩,⟨Z2666,Z7601,Z2666,Z2666⟩⟩,⟨⟨Z291,Z4256,Z291,Z291⟩,⟨Z1088,(R (R Z5633 u48 48) u112 112),Z1088,Z1088⟩,⟨Z1957,Z6806,Z1957,Z1957⟩,⟨Z2857,Z7844,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z482 76),(R (R (R Z4650 u48 48) u112 112) u114 114),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1276 121),(R (R Z5805 u114 114) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),Z6925,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z680,Z5225,Z680,Z680⟩,⟨(R Z1579 u63 63),Z6118,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2344 u125 125),Z7300,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z968 u84 84),(R (R Z5489 u48 48) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1820,Z6582,Z1820,Z1820⟩,⟨Z2683,(R Z7689 u92 92),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z324 71),Z4334,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1127 u94 94),(R Z5675 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1977,Z6833,Z1977,Z1977⟩,Z2897⟩,⟨⟨(R u76 Z526 76),(R Z4676 u114 114),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1341,(R (R Z5847 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2183,(R Z6996 u92 92),Z2183,Z2183⟩,Z3341⟩,⟨⟨(R u7 Z716 7),(R Z5275 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1598 127),(R Z6194 u92 92),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2438,(R Z7401 u92 92),Z2438,Z2438⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z985 20),(R Z5549 u124 124),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1836,Z6662,Z1836,Z1836⟩,⟨Z2755,(R Z7742 u92 92),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z341 7),Z4440,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),(R (R Z5705 u100 100) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),Z6859,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4946 u114 114),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R Z1392 u92 92) u123 123),Z5978,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2224,(R Z7097 u92 92),Z2224,Z2224⟩,Z3388⟩,⟨⟨Z758,Z5343,Z758,Z758⟩,⟨(R u1 Z1672 1),Z6318,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z7516,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3613⟩⟩,⟨⟨⟨Z194,Z3875,Z194,Z194⟩,⟨Z1053,(R (R (R Z5591 u48 48) u100 100) u112 112),Z1053,Z1053⟩,⟨Z1921,Z6729,Z1921,Z1921⟩,⟨(R Z2821 u114 114),(R Z7766 u92 92),(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4528 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1223,(R (R (R Z5768 u48 48) u112 112) u114 114),Z1223,Z1223⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),Z6887,(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,(R u57 Z3021 57)⟩,⟨⟨Z644,(R (R Z5022 u48 48) u112 112),Z644,Z644⟩,⟨(R (R Z1472 u30 30) u61 61),Z6046,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u76 Z2272 76),Z7172,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3446⟩,⟨⟨(R u65 Z845 65),(R Z5384 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,Z6398,Z1726,Z1726⟩,⟨Z2635,Z7576,Z2635,Z2635⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R (R Z5398 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1736,Z6422,Z1736,Z1736⟩,⟨Z2646,Z7586,Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4072,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1064,(R Z5606 u124 124),Z1064,Z1064⟩,⟨Z1928,(R Z6754 u92 92),Z1928,Z1928⟩,⟨Z2838,Z7806,Z2838,Z2838⟩⟩,⟨⟨(R Z462 u12 12),(R Z4584 u124 124),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1234 u72 72) u84 84),(R (R Z5777 u114 114) u124 124),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u57 Z2095 57),Z6892,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u64 Z3077 64)⟩,⟨⟨Z651,(R (R Z5038 u48 48) u112 112),Z651,Z651⟩,⟨(R (R Z1495 u94 94) u125 125),Z6070,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7223,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3729,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u114 114),(R (R Z5457 u48 48) u112 112),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1791,Z6526,Z1791,Z1791⟩,⟨Z2671,Z7623,Z2671,Z2671⟩⟩,⟨⟨(R Z296 u72 72),Z4280,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1105,(R Z5645 u124 124),Z1105,Z1105⟩,⟨Z1963,Z6812,Z1963,Z1963⟩,Z2863⟩,⟨⟨Z491,(R (R Z4656 u48 48) u112 112),Z491,Z491⟩,⟨Z1288,(R (R Z5818 u48 48) u112 112),Z1288,Z1288⟩,⟨Z2151,Z6941,Z2151,Z2151⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z696,(R (R Z5256 u100 100) u124 124),Z696,Z696⟩,⟨Z1584,Z6142,Z1584,Z1584⟩,⟨(R u126 Z2382 126),(R Z7322 u92 92),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3782,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z974 20),(R (R Z5497 u114 114) u124 124),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1825,Z6614,Z1825,Z1825⟩,⟨(R (R (R Z2714 u84 84) u114 114) u124 124),(R Z7695 u92 92),(R (R (R Z2714 u84 84) u114 114) u124 124),(R (R (R Z2714 u84 84) u114 114) u124 124)⟩⟩,⟨⟨(R u71 Z329 71),Z4352,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5689 u48 48) u100 100) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),(R Z6840 u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2914⟩,⟨⟨(R u76 Z574 76),(R (R Z4688 u114 114) u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1361,(R Z5857 u114 114),Z1361,Z1361⟩,⟨Z2189,Z7032,Z2189,Z2189⟩,Z3359⟩,⟨⟨(R u7 Z725 7),(R (R Z5293 u48 48) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1623,Z6218,Z1623,Z1623⟩,⟨(R u127 Z2444 127),(R Z7449 u92 92),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z990 20),(R Z5564 u124 124),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1893,Z6682,Z1893,Z1893⟩,⟨(R Z2766 u125 125),(R Z7749 u92 92),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4448 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R (R Z5733 u48 48) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,Z6867,Z2030,Z2030⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z609,(R (R Z4972 u48 48) u112 112),Z609,Z609⟩,⟨(R u20 Z1399 20),Z5998,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2239 u123 123),Z7120,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3417⟩,⟨⟨(R u76 Z785 76),(R Z5354 u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1698 65),Z6354,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,(R Z7526 u92 92),Z2576,Z2576⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3692,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z866 20),(R Z5403 u114 114),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1756,Z6446,Z1756,Z1756⟩,⟨Z2655,(R Z7590 u92 92),Z2655,Z2655⟩⟩,⟨⟨Z247,Z4196,Z247,Z247⟩,⟨Z1073,(R Z5615 u124 124),Z1073,Z1073⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6769 u92 92),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2850 u63 63),Z7817,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4616 u124 124),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1244 57),Z5793,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2115 121),Z6896,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3091⟩,⟨⟨Z657,(R (R Z5045 u114 114) u124 124),Z657,Z657⟩,⟨(R Z1499 u125 125),Z6086,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2325,(R Z7250 u92 92),Z2325,Z2325⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3738,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z926 20),(R Z5471 u124 124),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1808,(R Z6546 u92 92),Z1808,Z1808⟩,⟨(R u20 Z2676 20),(R Z7633 u92 92),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4291 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,(R (R Z5661 u100 100) u124 124),Z1114,Z1114⟩,⟨Z1969,Z6818,Z1969,Z1969⟩,(R u127 Z2868 127)⟩,⟨⟨(R Z517 u12 12),(R (R Z4661 u48 48) u112 112),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R (R Z5838 u48 48) u112 112) u114 114),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6961 u92 92),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3319⟩,⟨⟨(R Z703 u94 94),Z5264,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u127 Z1589 127),Z6158,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2394 126),Z7341,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z978 20),(R (R Z5514 u48 48) u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1829,Z6630,Z1829,Z1829⟩,⟨(R (R (R (R Z2718 u84 84) u100 100) u114 114) u124 124),Z7716,(R (R (R (R Z2718 u84 84) u100 100) u114 114) u124 124),(R (R (R (R Z2718 u84 84) u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4364 u124 124),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u7 Z1145 7),(R (R Z5694 u100 100) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),(R Z6844 u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2923⟩,⟨⟨(R u76 Z581 76),(R Z4716 u124 124),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1378,(R Z5869 u124 124),Z1378,Z1378⟩,⟨Z2204,Z7063,Z2204,Z2204⟩,Z3376⟩,⟨⟨(R u71 Z740 71),(R (R Z5301 u114 114) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6238,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2509 57),(R Z7491 u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3594⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R (R Z5569 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1900,Z6698,Z1900,Z1900⟩,⟨(R Z2771 u125 125),(R Z7754 u92 92),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4478 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1191,(R (R Z5741 u114 114) u124 124),Z1191,Z1191⟩,⟨(R Z2054 u48 48),Z6878,(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R u121 Z2961 121)⟩,⟨⟨Z628,(R (R (R Z4995 u48 48) u100 100) u112 112),Z628,Z628⟩,⟨Z1407,Z6014,Z1407,Z1407⟩,⟨Z2244,(R Z7132 u92 92),Z2244,Z2244⟩,Z3425⟩,⟨⟨(R (R Z808 u72 72) u112 112),(R (R Z5361 u100 100) u124 124),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R u65 Z1704 65),Z6370,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7553,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z877 20),Z5420,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6474,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2663 u123 123),(R Z7594 u92 92),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z270,Z4243,Z270,Z270⟩,⟨Z1077,(R (R Z5625 u48 48) u112 112),Z1077,Z1077⟩,⟨Z1953,(R Z6796 u92 92),Z1953,Z1953⟩,⟨Z2854,Z7828,Z2854,Z2854⟩⟩,⟨⟨(R u76 Z479 76),Z4632,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1270 121),(R (R Z5798 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z6900,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5215 u48 48) u112 112),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1574,Z6106,Z1574,Z1574⟩,⟨Z2336,Z7263,Z2336,Z2336⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z964 u84 84),(R Z5479 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1816 u100 100),(R Z6562 u92 92),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2680,Z7663,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z315 7),(R Z4308 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1123 u94 94),(R (R Z5670 u100 100) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1974,(R Z6829 u92 92),Z1974,Z1974⟩,Z2885⟩,⟨⟨(R u76 Z522 76),(R (R (R Z4666 u48 48) u112 112) u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5843 u48 48) u112 112),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2175,(R Z6992 u92 92),Z2175,Z2175⟩,Z3326⟩,⟨⟨(R u7 Z710 7),(R (R Z5270 u48 48) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1594 127),Z6178,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z7360 u92 92),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3806,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z982 20),(R (R Z5535 u48 48) u112 112),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1833,Z6646,Z1833,Z1833⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7737 u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4407,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),(R (R Z5700 u100 100) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),Z6852,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z2929 u128 128)⟩,⟨⟨(R u76 Z590 76),(R Z4931 u114 114),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1389 u92 92) u123 123),Z5966,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z2217,Z7077,Z2217,Z2217⟩,Z3384⟩,⟨⟨(R u71 Z748 71),(R (R Z5333 u48 48) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,Z6274,Z1659,Z1659⟩,⟨(R u57 Z2525 57),Z7508,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3610⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3864,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1047,(R Z5582 u124 124),Z1047,Z1047⟩,⟨Z1914,Z6715,Z1914,Z1914⟩,⟨(R u126 Z2812 126),(R Z7761 u92 92),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4504 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1210,(R Z5755 u114 114),Z1210,Z1210⟩,⟨(R (R (R Z2078 u72 72) u100 100) u112 112),Z6884,(R (R (R Z2078 u72 72) u100 100) u112 112),(R (R (R Z2078 u72 72) u100 100) u112 112)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z635,(R (R Z5014 u48 48) u112 112),Z635,Z635⟩,⟨Z1461,Z6030,Z1461,Z1461⟩,⟨(R (R Z2264 u12 12) u48 48),Z7158,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3441⟩,⟨⟨(R u1 Z823 1),(R (R Z5375 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1717,Z6386,Z1717,Z1717⟩,⟨Z2620,Z7563,Z2620,Z2620⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,(R (R Z5436 u48 48) u112 112),Z907,Z907⟩,⟨Z1787,Z6502,Z1787,Z1787⟩,⟨Z2667,Z7603,Z2667,Z2667⟩⟩,⟨⟨Z292,Z4262,Z292,Z292⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5634 u48 48) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1959,Z6807,Z1959,Z1959⟩,⟨Z2858,Z7846,Z2858,Z2858⟩⟩,⟨⟨Z483,(R (R (R Z4651 u48 48) u112 112) u114 114),Z483,Z483⟩,⟨(R u121 Z1277 121),Z5808,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2131,Z6927,Z2131,Z2131⟩,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z683,(R (R Z5228 u48 48) u112 112),Z683,Z683⟩,⟨Z1580,Z6126,Z1580,Z1580⟩,⟨(R Z2345 u125 125),Z7302,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3775,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,(R (R Z5490 u48 48) u112 112),Z969,Z969⟩,⟨Z1821,Z6594,Z1821,Z1821⟩,⟨(R u20 Z2684 20),(R Z7690 u92 92),(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z325 71),Z4340,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1128 u94 94),(R (R Z5678 u100 100) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1981 7),Z6835,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2905⟩,⟨⟨(R u76 Z529 76),(R Z4679 u114 114),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1346,(R (R (R Z5848 u48 48) u112 112) u124 124),Z1346,Z1346⟩,⟨Z2185,(R Z6997 u92 92),Z2185,Z2185⟩,Z3351⟩,⟨⟨(R u7 Z719 7),(R (R Z5278 u48 48) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1600,Z6198,Z1600,Z1600⟩,⟨(R u127 Z2439 127),Z7409,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z986 20),(R (R Z5552 u48 48) u112 112),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1837,Z6666,Z1837,Z1837⟩,⟨Z2757,(R Z7743 u92 92),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4441 u48 48) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R (R Z5710 u48 48) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),Z6860,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2941 57)⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4950 u124 124),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1393 u123 123),Z5982,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2226,Z7099,Z2226,Z2226⟩,Z3390⟩,⟨⟨(R Z779 u12 12),(R (R Z5345 u48 48) u112 112),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1689 65),Z6330,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2550 121),Z7520,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,(R (R Z5592 u100 100) u114 114),Z1054,Z1054⟩,⟨Z1922,Z6732,Z1922,Z1922⟩,⟨Z2825,(R Z7768 u92 92),Z2825,Z2825⟩⟩,⟨⟨Z436,Z4554,Z436,Z436⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5769 u48 48) u112 112),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u112 112),Z6888,(R (R (R Z2082 u72 72) u100 100) u112 112),(R (R (R Z2082 u72 72) u100 100) u112 112)⟩,(R u57 Z3022 57)⟩,⟨⟨Z646,(R Z5023 u114 114),Z646,Z646⟩,⟨Z1484,Z6050,Z1484,Z1484⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z7200,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3447⟩,⟨⟨(R u65 Z847 65),Z5387,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,Z6406,Z1729,Z1729⟩,⟨Z2637,(R Z7578 u92 92),Z2637,Z2637⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R Z5399 u48 48) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1737,Z6430,Z1737,Z1737⟩,⟨Z2649,Z7587,Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4086,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1067,Z5608,Z1067,Z1067⟩,⟨Z1931,Z6757,Z1931,Z1931⟩,⟨(R Z2846 u63 63),Z7808,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4594 u48 48) u112 112),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1235,Z5780,Z1235,Z1235⟩,⟨(R u57 Z2100 57),Z6893,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u64 Z3088 64)⟩,⟨⟨Z652,(R (R Z5039 u48 48) u112 112),Z652,Z652⟩,⟨(R (R Z1496 u94 94) u125 125),Z6074,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7225,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3732,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z915 u114 114),(R Z5462 u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1802,(R Z6534 u92 92),Z1802,Z1802⟩,⟨(R u20 Z2673 20),Z7625,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R Z297 u72 72),Z4283,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1106,Z5647,Z1106,Z1106⟩,⟨Z1965,Z6814,Z1965,Z1965⟩,Z2864⟩,⟨⟨Z493,(R (R Z4658 u48 48) u112 112),Z493,Z493⟩,⟨Z1302,(R (R Z5819 u48 48) u112 112),Z1302,Z1302⟩,⟨(R (R Z2157 u46 46) u58 58),Z6946,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R Z699 u94 94),Z5258,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1585,Z6146,Z1585,Z1585⟩,⟨(R u126 Z2384 126),Z7330,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3783,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z975 20),(R Z5501 u124 124),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1826,Z6618,Z1826,Z1826⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),(R Z7696 u92 92),(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u71 Z330 71),Z4356,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5690 u48 48) u100 100) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),(R Z6841 u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2916⟩,⟨⟨(R u76 Z576 76),Z4696,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1363,(R (R Z5858 u114 114) u124 124),Z1363,Z1363⟩,⟨Z2194,(R Z7058 u92 92),Z2194,Z2194⟩,Z3372⟩,⟨⟨(R u71 Z733 71),(R (R Z5294 u48 48) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1627 u30 30),Z6222,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u127 Z2446 127),(R Z7451 u92 92),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3840,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z992 20),(R (R (R Z5566 u48 48) u112 112) u114 114),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1894,Z6686,Z1894,Z1894⟩,⟨(R Z2767 u125 125),(R Z7750 u92 92),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4456,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R (R Z5734 u48 48) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2042,Z6872,Z2042,Z2042⟩,(R u121 Z2951 121)⟩,⟨⟨Z620,(R (R Z4984 u48 48) u112 112),Z620,Z620⟩,⟨Z1401,Z6002,Z1401,Z1401⟩,⟨(R Z2240 u123 123),Z7126,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3420⟩,⟨⟨Z787,(R (R (R Z5356 u48 48) u100 100) u112 112),Z787,Z787⟩,⟨(R u65 Z1700 65),Z6358,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7529 u92 92),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3694,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z868 20),(R (R Z5406 u114 114) u124 124),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6454 u92 92),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2658,(R Z7591 u92 92),Z2658,Z2658⟩⟩,⟨⟨Z267,(R Z4208 u100 100),Z267,Z267⟩,⟨Z1074,(R (R Z5618 u48 48) u112 112),Z1074,Z1074⟩,⟨(R (R Z1950 u46 46) u54 54),Z6777,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2851 u63 63),Z7821,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z476,(R (R Z4622 u48 48) u112 112),Z476,Z476⟩,⟨(R u57 Z1248 57),(R Z5794 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),Z6897,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3095 u58 58)⟩,⟨⟨Z663,(R Z5049 u124 124),Z663,Z663⟩,⟨Z1553,Z6090,Z1553,Z1553⟩,⟨Z2330,(R Z7253 u92 92),Z2330,Z2330⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R (R Z5474 u48 48) u112 112),Z943,Z943⟩,⟨(R Z1813 u100 100),(R Z6550 u92 92),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2677,Z7637,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z305 7),(R Z4292 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1115,(R (R (R Z5665 u48 48) u100 100) u112 112),Z1115,Z1115⟩,⟨Z1971,(R Z6819 u92 92),Z1971,Z1971⟩,(R u127 Z2869 127)⟩,⟨⟨(R Z518 u12 12),(R (R Z4662 u48 48) u112 112),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R (R Z5839 u48 48) u112 112) u114 114),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2164,Z6974,Z2164,Z2164⟩,Z3321⟩,⟨⟨(R Z704 u94 94),(R Z5266 u124 124),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1590,Z6162,Z1590,Z1590⟩,⟨(R Z2396 u112 112),(R Z7353 u92 92),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3801,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z979 20),(R Z5519 u124 124),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1830,Z6634,Z1830,Z1830⟩,⟨Z2719,Z7718,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4396 u48 48) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R (R Z5695 u100 100) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),(R Z6845 u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2925 u128 128)⟩,⟨⟨(R u76 Z583 76),(R Z4724 u124 124),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1379,Z5954,Z1379,Z1379⟩,⟨Z2207,(R Z7072 u92 92),Z2207,Z2207⟩,Z3378⟩,⟨⟨(R u71 Z742 71),Z5318,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6254 u92 92),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z2512 57),Z7499,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3595⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,(R (R (R Z5570 u48 48) u112 112) u124 124),Z1032,Z1032⟩,⟨Z1902,Z6702,Z1902,Z1902⟩,⟨(R u126 Z2800 126),(R Z7755 u92 92),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4486 u48 48) u100 100) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u20 Z1193 20),Z5744,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2055 u48 48),Z6879,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u121 Z2962 121)⟩,⟨⟨Z629,(R (R Z4996 u100 100) u114 114),Z629,Z629⟩,⟨(R u20 Z1409 20),Z6018,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2245,(R Z7133 u92 92),Z2245,Z2245⟩,Z3427⟩,⟨⟨Z811,(R (R Z5366 u48 48) u112 112),Z811,Z811⟩,⟨Z1706,Z6374,Z1706,Z1706⟩,⟨Z2613,Z7555,Z2613,Z2613⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z879 20),(R (R Z5424 u48 48) u112 112),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1763 u114 114),Z6478,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2664 u123 123),(R Z7595 u92 92),(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨Z272,(R Z4248 u124 124),Z272,Z272⟩,⟨Z1079,(R Z5630 u124 124),Z1079,Z1079⟩,⟨Z1954,Z6802,Z1954,Z1954⟩,⟨Z2855,Z7830,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z480 76),Z4640,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1271 121),(R (R Z5799 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),(R Z6922 u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5216 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1577 u63 63),Z6110,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2339,(R Z7297 u92 92),Z2339,Z2339⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R (R Z5481 u48 48) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1817,(R Z6566 u92 92),Z1817,Z1817⟩,⟨(R u20 Z2681 20),Z7665,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z316 7),Z4318,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1124 u94 94),(R (R (R Z5673 u48 48) u100 100) u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1975,Z6831,Z1975,Z1975⟩,(R u64 Z2886 64)⟩,⟨⟨(R u76 Z523 76),(R (R (R Z4667 u48 48) u112 112) u124 124),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1339 u94 94),(R (R Z5844 u48 48) u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2177,(R Z6993 u92 92),Z2177,Z2177⟩,Z3328⟩,⟨⟨(R u7 Z713 7),(R Z5271 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1595 127),Z6182,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2426 u48 48) u63 63),Z7375,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z983 20),(R Z5540 u124 124),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1834,Z6650,Z1834,Z1834⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7739 u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z4411,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R Z5702 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),Z6856,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z2930 u128 128)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4937,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R (R Z1390 u92 92) u123 123),Z5970,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨Z2220,Z7090,Z2220,Z2220⟩,Z3385⟩,⟨⟨(R u71 Z749 71),(R Z5338 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),Z6294,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),Z7510,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3611⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3866,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1049,(R Z5584 u124 124),Z1049,Z1049⟩,⟨Z1919,Z6716,Z1919,Z1919⟩,⟨(R u126 Z2813 126),(R Z7764 u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4506 u100 100) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,(R Z5759 u124 124),Z1212,Z1212⟩,⟨(R (R Z2079 u72 72) u100 100),Z6885,(R (R Z2079 u72 72) u100 100),(R (R Z2079 u72 72) u100 100)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z637,(R Z5015 u114 114),Z637,Z637⟩,⟨(R (R Z1469 u30 30) u61 61),Z6038,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2266 u12 12),Z7163,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3443⟩,⟨⟨(R u65 Z840 65),(R Z5380 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,Z6390,Z1723,Z1723⟩,⟨Z2623,Z7567,Z2623,Z2623⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z911 u84 84),(R Z5441 u124 124),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1788,Z6506,Z1788,Z1788⟩,⟨Z2668,Z7608,Z2668,Z2668⟩⟩,⟨⟨Z293,Z4264,Z293,Z293⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5635 u48 48) u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1960,(R Z6808 u92 92),Z1960,Z1960⟩,(R u127 Z2859 127)⟩,⟨⟨Z484,(R (R (R Z4652 u48 48) u112 112) u114 114),Z484,Z484⟩,⟨(R u121 Z1279 121),(R Z5809 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,(R Z6936 u92 92),Z2136,Z2136⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z687,(R (R Z5240 u48 48) u112 112),Z687,Z687⟩,⟨Z1581,(R Z6130 u92 92),Z1581,Z1581⟩,⟨(R Z2346 u125 125),Z7308,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z971 20),(R (R Z5491 u48 48) u112 112),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1822,Z6602,Z1822,Z1822⟩,⟨(R u20 Z2685 20),(R Z7691 u92 92),(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4342 u48 48) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,(R (R (R Z5680 u48 48) u100 100) u112 112),Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z6837,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2908⟩,⟨⟨Z531,(R Z4680 u114 114),Z531,Z531⟩,⟨Z1347,(R (R (R Z5850 u48 48) u112 112) u124 124),Z1347,Z1347⟩,⟨Z2186,(R Z6999 u92 92),Z2186,Z2186⟩,Z3352⟩,⟨⟨(R u7 Z720 7),(R Z5283 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,Z6202,Z1606,Z1606⟩,⟨Z2440,(R Z7413 u92 92),Z2440,Z2440⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z987 20),(R Z5557 u124 124),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1838,Z6670,Z1838,Z1838⟩,⟨Z2758,(R Z7744 u92 92),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4442 u48 48) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),(R Z5715 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),Z6861,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4957,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1395,Z5986,Z1395,Z1395⟩,⟨Z2233,Z7102,Z2233,Z2233⟩,Z3412⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5350 u124 124),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u65 Z1692 65),Z6334,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),(R Z7523 u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3898,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,(R (R Z5596 u100 100) u124 124),Z1056,Z1056⟩,⟨Z1923,Z6733,Z1923,Z1923⟩,⟨Z2826,Z7798,Z2826,Z2826⟩⟩,⟨⟨Z440,(R (R Z4562 u48 48) u112 112),Z440,Z440⟩,⟨(R (R Z1231 u72 72) u84 84),(R (R Z5770 u48 48) u112 112),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2083,Z6889,Z2083,Z2083⟩,(R u57 Z3032 57)⟩,⟨⟨Z647,(R Z5027 u124 124),Z647,Z647⟩,⟨Z1485,Z6054,Z1485,Z1485⟩,⟨Z2295,(R Z7205 u92 92),Z2295,Z2295⟩,Z3449⟩,⟨⟨(R u65 Z849 65),(R Z5388 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1732,(R Z6410 u92 92),Z1732,Z1732⟩,⟨Z2642,Z7581,Z2642,Z2642⟩,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36815 ok36815)
