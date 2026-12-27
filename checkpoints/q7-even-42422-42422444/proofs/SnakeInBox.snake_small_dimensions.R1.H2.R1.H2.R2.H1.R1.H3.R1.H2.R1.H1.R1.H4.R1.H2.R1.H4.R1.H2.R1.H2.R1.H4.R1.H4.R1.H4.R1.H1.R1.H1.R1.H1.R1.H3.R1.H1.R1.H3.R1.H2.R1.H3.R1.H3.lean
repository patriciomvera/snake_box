import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s34403 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391851) (lf 999900282681540634) (lf 90117)) (node (lf 123705863938193) (lf 1116987273641295896) (lf 123705863938193) (lf 123705863938193)) (node (lf 581701) (lf 8634031084182186917932) (lf 581701) (lf 581701)) (node (lf 925799) (lf 6493947543058389352456) (lf 925799) (lf 925799))) (node (node (lf 221195) (lf 85771235426332) (lf 8191246172719034187814) (lf 221195)) (node (lf 15771984035) (lf 774704900767809564) (lf 15771984035) (lf 15771984035)) (node (lf 7583965263) (lf 1008922871206674484) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762366017710) (lf 7969930263337716285448) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14027071633) (lf 116553870114827) (lf 14027071633) (lf 14027071633)) (node (lf 1080969475564880044) (lf 8855446047466539712540) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53332287332377) (lf 1116998268757835840) (lf 53332287332377) (lf 53332287332377)) (node (lf 1720444884563509310) (lf 999900281742016524) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10537361555) (lf 139646433148939) (lf 10537361555) (lf 10537361555)) (node (lf 96114251527134608588390430) (lf 123151745466408) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1144036915530023070) (lf 1080987063388209238) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195179) (lf 7969885233938512265236) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335431) (lf 3375481) (lf 936849888300892192) (lf 1335431)) (node (lf 11476967587) (lf 954863182198259736) (lf 11476967587) (lf 11476967587)) (node (lf 663561) (lf 9371927868729675431980) (lf 663561) (lf 663561)) (node (lf 1630363545428901930) (lf 6493992579054663139336) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 702640716170477700) (lf 1035913685531148316) (lf 7674728336952530599984) (lf 702640716170477700)) (node (lf 130304007577765) (lf 7822194192156302082076) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107603027) (lf 1080983764853276724) (lf 6107603027) (lf 6107603027)) (node (lf 132507124990128) (lf 7969660049559096819724) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1220629) (lf 139646432870411) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 1035922479140667432) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 8634085138372831739968) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 6124994653782087483412) (lf 3449251) (lf 3449251))) (node (node (lf 121506840682651) (lf 1053968765970890854) (lf 121506840682651) (lf 121506840682651)) (node (lf 140200551833775) (lf 1080992560946429992) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025113761) (lf 9150666044325327929434) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244351) (lf 6125057705276382412822) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630618117) (lf 9060319243) (lf 7674593222366639472676) (lf 4630618117)) (node (lf 56628540153895) (lf 123151745384472) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921925) (lf 864791188308672564) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941739) (lf 6494019600652427411464) (lf 1941739) (lf 1941739))) (node (node (lf 1302673) (lf 9060401192) (lf 972886383511928902) (lf 1302673)) (node (lf 4228243495) (lf 1080949679992504348) (lf 4228243495) (lf 4228243495)) (node (lf 121510330785989) (lf 1144046255204073524) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 8781343810401557757964) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1035933474257109003) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 139646432870440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999920078253867210) (lf 1117012562409111628) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260687) (lf 7674566191972782178324) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 819740897712504856) (lf 6375612447) (lf 6375612447)) (node (lf 106115221553312) (lf 1144008871808237612) (lf 106115221553312) (lf 106115221553312)) (node (lf 15772475619) (lf 6051162634893771505672) (lf 15772475619) (lf 15772475619)) (node (lf 3375437) (lf 891813891356016662) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1122439) (lf 116553869885451) (lf 7305703377987562766374) (lf 1122439)) (node (lf 26940786663433) (lf 136347495612440) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731147) (lf 1035933474257109044) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735787) (lf 1071957875511640072) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3288473613) (lf 954857684640038923) (lf 7969930296323065118788) (lf 3288473613)) (node (lf 62125695672361) (lf 1080949679992700956) (lf 62125695672361) (lf 62125695672361)) (node (lf 65426780905495) (lf 1080963973643943990) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 7010528436916257636364) (lf 16577781943) (lf 16577781943))) (node (node (lf 48930482233367) (lf 116554004594699) (lf 48930482233367) (lf 48930482233367)) (node (lf 12013887643) (lf 116553870311464) (lf 12013887643) (lf 12013887643)) (node (lf 69825498701855) (lf 8486511196778003169364) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293467) (lf 7969786154746709934100) (lf 3293467) (lf 3293467))) (node (node (lf 14966841503) (lf 5771690008) (lf 14966841503) (lf 14966841503)) (node (lf 5167947843) (lf 8855301941074556616748) (lf 5167947843) (lf 5167947843)) (node (lf 7449927719) (lf 7674512142180183867400) (lf 7449927719) (lf 7449927719)) (node (lf 3539287) (lf 8781587010278994346006) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 7674755346455666966554) (lf 286731)) (node (lf 1008894837821505680) (lf 5100699672) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5436399625) (lf 981879282807259180) (lf 5436399625) (lf 5436399625)) (node (lf 843817) (lf 6051252706886319079432) (lf 843817) (lf 843817))) (node (node (lf 1269899) (lf 85771235524636) (lf 8191327237512327004198) (lf 1269899)) (node (lf 26941055131661) (lf 85767007567900) (lf 26941055131661) (lf 26941055131661)) (node (lf 7584096337) (lf 1117009263874179124) (lf 7584096337) (lf 7584096337)) (node (lf 9372022478413690945710) (lf 5682263784414951669772) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1543675923) (lf 119856096297012) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475564863632) (lf 9150620974244193681436) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8120967257) (lf 8486457142587358347328) (lf 8120967257) (lf 8120967257)) (node (lf 140203773386943) (lf 7674728317161321299980) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14698111123) (lf 1080983764853276683) (lf 14698111123) (lf 14698111123)) (node (lf 12953575583) (lf 136347495612456) (lf 12953575583) (lf 12953575583)) (node (lf 53332689952801) (lf 1117019159478976598) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391789) (lf 8191264177221939052564) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597579) (lf 3473785) (lf 7305766425083811184672) (lf 1597579)) (node (lf 12013854883) (lf 1080963973643681816) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 9150593961442522431532) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407546245291) (lf 7969732104954111623176) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 139275) (lf 1116978477548142603) (lf 8191291214212866113584) (lf 139275)) (node (lf 1062946280693907620) (lf 8633850931400998748188) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916691) (lf 1053965465221333044) (lf 14295916691) (lf 14295916691)) (node (lf 974947) (lf 6051207673089068548108) (lf 974947) (lf 974947))) (node (node (lf 29138736029701) (lf 981884780365135883) (lf 29138736029701) (lf 29138736029701)) (node (lf 101717107957911) (lf 1144008871808172072) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224209946) (lf 9150620994035402981440) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3383707) (lf 7674521155976508391444) (lf 3383707) (lf 3383707))) (node (node (lf 88521223348365) (lf 1117019160754192486) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592289) (lf 1144050653250650152) (lf 4362592289) (lf 4362592289)) (node (lf 123709622460577) (lf 9371981940512506298464) (lf 123709622460577) (lf 123709622460577)) (node (lf 3506497) (lf 7969732112650693017622) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221568645) (lf 85763786211339) (lf 7305676355290286866468) (lf 13221568645)) (node (lf 88859811120685952419553286) (lf 116554004594712) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1495239061920104516) (lf 981884780365135924) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1941677) (lf 828759097586614280) (lf 1941677) (lf 1941677))) (node (node (lf 1433739) (lf 126453166161960) (lf 972888582535184458) (lf 1433739)) (node (lf 11879702695) (lf 7822239228152575868956) (lf 11879702695) (lf 11879702695)) (node (lf 119311307415701) (lf 864791189785149494) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147447) (lf 7453205258689818394636) (lf 8121147447) (lf 8121147447))) (node (node (lf 84022336846697872777953286) (lf 1116998268757737483) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 981884780365135912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999919527894007962) (lf 1080990361923141708) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162391) (lf 6272631656766815633428) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 981870486713761816) (lf 4228112407) (lf 4228112407)) (node (lf 6644392003) (lf 8264961094718503436332) (lf 6644392003) (lf 6644392003)) (node (lf 15772442787) (lf 7305541231908302716936) (lf 15772442787) (lf 15772442787)) (node (lf 3490125) (lf 1071957876451164182) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122313) (lf 119852807421963) (lf 882806693175001126) (lf 1122313)) (node (lf 3288670245) (lf 1080983764853276696) (lf 3288670245) (lf 3288670245)) (node (lf 14027448523) (lf 1144019866924613684) (lf 14027448523) (lf 14027448523)) (node (lf 132507192058063) (lf 7453367386077380771848) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5435957257) (lf 1035922479140667403) (lf 7969903275824812474438) (lf 5435957257)) (node (lf 62125695639569) (lf 8634031075386093895708) (lf 62125695639569) (lf 62125695639569)) (node (lf 53332287348821) (lf 8855446061760190873654) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712122584) (lf 7969759128750899150860) (lf 16712122584) (lf 16712122584))) (node (node (lf 48929945329673) (lf 1035944469373550603) (lf 48929945329673) (lf 48929945329673)) (node (lf 11946770586) (lf 126450682921000) (lf 11946770586) (lf 11946770586)) (node (lf 105785658223678075989245982) (lf 8855473099850629562452) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211553) (lf 936849887495585812) (lf 3211553) (lf 3211553))) (node (node (lf 53328528777241) (lf 131948911853592) (lf 53328528777241) (lf 53328528777241)) (node (lf 14295801989) (lf 94563771973676) (lf 14295801989) (lf 14295801989)) (node (lf 131407143526599) (lf 6051207670890045292552) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473755) (lf 7305631313796454940698) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 6494001599448057430048) (lf 77978150488493595035746308)) (node (lf 1008911880453062800) (lf 123151745187864) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5973352517) (lf 1080958476085805100) (lf 5973352517) (lf 5973352517)) (node (lf 991273) (lf 7231844327605877866504) (lf 991273) (lf 991273))) (node (node (lf 42334217805837) (lf 864776899690758172) (lf 999900283755282474) (lf 42334217805837)) (node (lf 11068262641749675245580) (lf 1008892084880736284) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 131956429430990) (lf 126450683002932) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129856716849) (lf 6272559594774731063308) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013707411) (lf 126450682724363) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 94561490010152) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930389) (lf 9371900858127027437632) (lf 136904298930389) (lf 136904298930389)) (node (lf 140203706269886) (lf 7674755338759085572108) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 18143888236557) (lf 1035951066443415563) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117047) (lf 1144034160575987752) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457250336) (lf 1117024657037197398) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309873) (lf 8191327227616722354196) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7674737335355692335136) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 105558888153112) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416439491) (lf 9150620983040286703660) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411765419) (lf 828753600028393480) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385035) (lf 3489988615) (lf 972881985465417790) (lf 385035)) (node (lf 1433647) (lf 864776894657495068) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 1053968763756265524) (lf 1744981) (lf 1744981)) (node (lf 1666396739890462770) (lf 7969669056758351577100) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117108525670547) (lf 1053942375476805643) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 116553870114856) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350171) (lf 9372062987713613070400) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260681) (lf 7453178241490100633620) (lf 3260681) (lf 3260681))) (node (node (lf 990879889489084564) (lf 1117021359777448042) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115691389105) (lf 954857684640104492) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976446263456) (lf 9150639029324633423974) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227975) (lf 7969741119849947774998) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 94567060045848) (lf 7969786163542802956324) (lf 11074183301)) (node (lf 819750800901554310) (lf 1053958868151468056) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1495239061920055308) (lf 1080963973643681844) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826572574823) (lf 8191147077034557440008) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695879) (lf 131950724382760) (lf 1071971072872398928) (lf 1695879)) (node (lf 12819226795) (lf 8043645193033766928412) (lf 12819226795) (lf 12819226795)) (node (lf 972894631594852500) (lf 9150449851752004452406) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7986798679) (lf 6125057699778824273932) (lf 7986798679) (lf 7986798679))) (node (node (lf 86871553228934) (lf 119852807847947) (lf 86871553228934) (lf 86871553228934)) (node (lf 136352328261814) (lf 1080963973643681832) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305045) (lf 1144046255204073548) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 7969732111551181389844) (lf 3293463) (lf 3293463))) (node (node (lf 10805829783) (lf 1080949679992307736) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 9371765739143089799212) (lf 15235326147) (lf 15235326147)) (node (lf 15839543492) (lf 5903624711100845686792) (lf 15839543492) (lf 15839543492)) (node (lf 3424597) (lf 7969876227838769135638) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79174032212100) (lf 128651921014808) (lf 999900283486847014) (lf 79174032212100)) (node (lf 10994466657705893576714) (lf 1053965465221333016) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198023) (lf 123151745384500) (lf 13893198023) (lf 13893198023)) (node (lf 140203773485287) (lf 8781532959386884407304) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 9731940489) (lf 1116987274916986924) (lf 8781587036667273412678) (lf 9731940489)) (node (lf 106114751783085) (lf 1008892084881113116) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510288983) (lf 9150639002936354357302) (lf 6510288983) (lf 6510288983)) (node (lf 16711876792) (lf 7305703363693911605260) (lf 16711876792) (lf 16711876792))) (node (node (lf 10330573011789929414664) (lf 123151745466379) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 532509) (lf 981901273039798312) (lf 532509) (lf 532509)) (node (lf 140202833862815) (lf 9371999948313946046548) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260709) (lf 7305766418486741418004) (lf 3260709) (lf 3260709))) (node (node (lf 87045020344130017658339344) (lf 864785690750451736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98531217821735768159698950) (lf 1053936877918847020) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 7231799291609604079624) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375457) (lf 7453223280784909303834) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 7305676353091263610912) (lf 1335429)) (node (lf 6644080675) (lf 136347495333912) (lf 6644080675) (lf 6644080675)) (node (lf 5973254153) (lf 8486484153190006341676) (lf 5973254153) (lf 5973254153)) (node (lf 61030076801067) (lf 7969714090555602108424) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 95117487743109) (lf 85767678558219) (lf 936849889374634032) (lf 95117487743109)) (node (lf 95119232770189) (lf 1144000075715117084) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898670224) (lf 139646433148980) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192107185) (lf 7231790286609372577804) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161207443) (lf 131948911951883) (lf 14161207443) (lf 14161207443)) (node (lf 1387137825643986964) (lf 954857684640038952) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16644776148) (lf 8855419045659984740416) (lf 16644776148) (lf 16644776148)) (node (lf 3227907) (lf 8191291194421656813580) (lf 3227907) (lf 3227907))) (node (node (lf 1946329101) (lf 1117015861950873696) (lf 1946329101) (lf 1946329101)) (node (lf 12819292319) (lf 1053968763756265512) (lf 12819292319) (lf 12819292319)) (node (lf 123710025212113) (lf 9150593986731289870426) (lf 123710025212113) (lf 123710025212113)) (node (lf 3359031) (lf 7305631311597431685142) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3441023) (lf 6494001601647080685604) (lf 2483101701)) (node (lf 11611185315) (lf 1080969471201902616) (lf 11611185315) (lf 11611185315)) (node (lf 1053955576127045770) (lf 9371999926323713490988) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1071986469458493610) (lf 7674593206973476683784) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 647215) (lf 100064618266664) (lf 972885284000301124) (lf 647215)) (node (lf 7449485359) (lf 981870486713958428) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522401300) (lf 1080992560946430004) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1859795) (lf 7305604284502109274124) (lf 1859795) (lf 1859795))) (node (node (lf 116558702747794) (lf 105562445103168) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015642841239) (lf 126450682724392) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066955) (lf 131948912230476) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 828750302298767380) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 1144050653250650123) (lf 1302559) (lf 1302559)) (node (lf 869299194036617376) (lf 1035922479140732972) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892579) (lf 9372063010803357253738) (lf 1892579) (lf 1892579)) (node (lf 3375433) (lf 7674638250666331865110) (lf 3375433) (lf 3375433)))) (node (node (node (lf 73735) (lf 105562176487448) (lf 7674728330355460833316) (lf 73735)) (node (lf 8486322024707295297670) (lf 119852807929880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6376005711) (lf 954868679756480564) (lf 6376005711) (lf 6376005711)) (node (lf 110620845065368920025317422) (lf 909828288926007304) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7600842271574581133446) (lf 94561490010123) (lf 7674737355146901635140) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 8855301932278463594524) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 954863182332723254) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130791) (lf 6494001588452941152268) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619768341) (lf 128649974611979) (lf 18143619768341) (lf 18143619768341)) (node (lf 16644571321) (lf 1035933474257109032) (lf 16644571321) (lf 16644571321)) (node (lf 1826911) (lf 1117009263874195540) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 7969741118750436147220) (lf 3162395) (lf 3162395))) (node (node (lf 12819095707) (lf 3489988632) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 8043645201829859950636) (lf 14161633475) (lf 14161633475)) (node (lf 15839297700) (lf 828743704423596040) (lf 15839297700) (lf 15839297700)) (node (lf 3359063) (lf 8191246163922941165590) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9664798854) (lf 136347495104523) (lf 7969876236634862157862) (lf 9664798854)) (node (lf 11611234467) (lf 1053968763756265496) (lf 11611234467) (lf 11611234467)) (node (lf 16040714439) (lf 136347495530548) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485231) (lf 8191246156226359771144) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10805715081) (lf 105557411659787) (lf 8191327260602071187536) (lf 10805715081)) (node (lf 132504104607917) (lf 8855419025868775440412) (lf 132504104607917) (lf 132504104607917)) (node (lf 5973401625) (lf 954868679756578880) (lf 5973401625) (lf 5973401625)) (node (lf 69826975096895) (lf 882806691430170636) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 85232590831888008332066826) (lf 131950455947350) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 1080980466318344232) (lf 1564735) (lf 1564735)) (node (lf 1008928926708908190) (lf 1035947767908483158) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260711) (lf 7674728321559367811092) (lf 3260711) (lf 3260711))) (node (node (lf 106113677910173) (lf 1008900880973791256) (lf 106113677910173) (lf 106113677910173)) (node (lf 126457663250566) (lf 954857684774584364) (lf 126457663250566) (lf 126457663250566)) (node (lf 1108012517094375590) (lf 7969669054559328321544) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3514795) (lf 8191120065332397817882) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3441003) (lf 7674701303260138422298) (lf 155653)) (node (lf 123708011454621) (lf 1144008871808172056) (lf 123708011454621) (lf 123708011454621)) (node (lf 4765294601) (lf 8855392013067104190508) (lf 4765294601) (lf 4765294601)) (node (lf 7584145449) (lf 7231817306008113594376) (lf 7584145449) (lf 7584145449))) (node (node (lf 352267) (lf 774704907143184412) (lf 8781559997477323096102) (lf 352267)) (node (lf 8633859947400709554314) (lf 85765396955164) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510223437) (lf 1035944469373550644) (lf 6510223437) (lf 6510223437)) (node (lf 8855513644349823500462) (lf 8191291192222633558024) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14027202705) (lf 116557561364532) (lf 14027202705) (lf 14027202705)) (node (lf 1080961229026328720) (lf 9150593952646429409308) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8120901717) (lf 954868679890862144) (lf 8120901717) (lf 8120901717)) (node (lf 140204310388959) (lf 7305766414088694906892) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 120407060603027) (lf 1008926169741606923) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732696719070564040734) (lf 126450683002920) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1843297) (lf 1117015860944044118) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 8191246162823429537812) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597575) (lf 3408249) (lf 972878685319921696) (lf 1597575)) (node (lf 12013838499) (lf 100061329932312) (lf 12013838499) (lf 12013838499)) (node (lf 729097) (lf 8486511174787770613804) (lf 729097) (lf 729097)) (node (lf 1630361895557480490) (lf 828752500516749320) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 774698310208405636) (lf 1053928081825431563) (lf 7674737344151785357360) (lf 774698310208405636)) (node (lf 130304007577741) (lf 8043555121041219354652) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 1117012562409111604) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919390896) (lf 8191020978444014092300) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 29138736029715) (lf 864791193073483830) (lf 29138736029715) (lf 29138736029715)) (node (lf 11437512780695877238806) (lf 1053936877918584872) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 50033349713947) (lf 8855446067257749012544) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 828744804740546580) (lf 3482023) (lf 3482023))) (node (node (lf 86322065875085) (lf 1080990363466727526) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200551833759) (lf 1117021358502264872) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709890961617) (lf 9372063002007264231514) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277119) (lf 6272631657866327261206) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 9060401163) (lf 7969741127546529169444) (lf 9463472261)) (node (lf 56628540203047) (lf 126450682920984) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921869) (lf 100060658843700) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726061) (lf 7231889363602151653384) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433745) (lf 9328836648) (lf 999907981276201030) (lf 1433745)) (node (lf 7449468967) (lf 1116978477548339228) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 1144050653250650164) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523817079) (lf 6272613637970259607564) (lf 8523817079) (lf 8523817079))) (node (node (lf 30238650343447) (lf 1053947873035026443) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 100060658843688) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999920078253867162) (lf 1035951066443415628) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293455) (lf 7969714097152671875092) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 864776894657298456) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 819749695282135084) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 6124949611188743929864) (lf 15504007363) (lf 15504007363)) (node (lf 3391821) (lf 936849887629803542) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1237127) (lf 116557561364504) (lf 7969786164642314584102) (lf 1237127)) (node (lf 3288670247) (lf 139646433148952) (lf 3288670247) (lf 3288670247)) (node (lf 6375989319) (lf 1053947873035026484) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090831) (lf 7305766411889671651336) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5435957261) (lf 981879282806915083) (lf 8191291225207982391364) (lf 5435957261)) (node (lf 62126769446957) (lf 1116978477548535836) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215151174) (lf 1116992771199778870) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 7305676342096147333132) (lf 2039929) (lf 2039929))) (node (node (lf 48929945346057) (lf 981901273039798283) (lf 48929945346057) (lf 48929945346057)) (node (lf 12752142506) (lf 5771984936) (lf 12752142506) (lf 12752142506)) (node (lf 52232909938767) (lf 9150593983432754987092) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326235) (lf 855785094202769428) (lf 3326235) (lf 3326235))) (node (node (lf 1318945) (lf 119852807553048) (lf 1318945) (lf 1318945)) (node (lf 5704818755) (lf 9150449846254446313516) (lf 5704818755) (lf 5704818755)) (node (lf 6912794663) (lf 7969660047360073564168) (lf 6912794663) (lf 6912794663)) (node (lf 3359067) (lf 8191327228716233981974) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548875) (lf 3309935) (lf 6125057710773940551712) (lf 548875)) (node (lf 1008911880453079196) (lf 116553870114840) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 729159) (lf 1008900880974135340) (lf 729159) (lf 729159)) (node (lf 991345) (lf 6125039683181291503624) (lf 991345) (lf 991345))) (node (node (lf 1400971) (lf 819740897712504843) (lf 828759099868315690) (lf 1400971)) (node (lf 24741897609229) (lf 954848888546983964) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461298487312) (lf 1144030862041055284) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1974385) (lf 5903624713299868942348) (lf 1974385) (lf 1974385))) (node (node (lf 1812127763) (lf 123154362794036) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 9150638988642703196188) (lf 1466419) (lf 1466419)) (node (lf 6510288921) (lf 8634031095177303195712) (lf 6510288921) (lf 6510288921)) (node (lf 140204243271902) (lf 7453376395475658784780) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 8043492070650799079562) (lf 1117012562409111563) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114341567) (lf 1035947767908483112) (lf 17114341567) (lf 17114341567)) (node (lf 53332287299617) (lf 1144040757645852758) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178801) (lf 8781559987581718446100) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3506553) (lf 7305793446681575456800) (lf 1335443)) (node (lf 15235080355) (lf 1116992771199516696) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 9371954890327439704108) (lf 58829979639883) (lf 58829979639883)) (node (lf 130307900137643) (lf 8781388844198808289288) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 253969) (lf 1116978478823964700) (lf 882809992917844030) (lf 253969)) (node (lf 1062946280693907596) (lf 8855211860285916020764) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569923) (lf 1080987063388209204) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 6272568601973985820684) (lf 974931) (lf 974931))) (node (node (lf 46732801155093) (lf 1008906381149601846) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 100059182432296) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558295504352788506) (lf 9150639008433912496192) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178761) (lf 7969669061156398088212) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682645) (lf 1144040757645852683) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738356162593) (lf 819749693805723692) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976714764496) (lf 9150639026026098540640) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522881) (lf 6494001593950499291158) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 85771235328024) (lf 7969759141945038684196) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 981901273039798296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12248998395249496195084) (lf 1008906378532012084) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1957999) (lf 7305703361494888349704) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 128652189450280) (lf 999910180299456586) (lf 1695883)) (node (lf 12819243183) (lf 9150404801462079504412) (lf 12819243183) (lf 12819243183)) (node (lf 121510330671253) (lf 8043645207327418089526) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800679) (lf 7674566187574735667212) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517438318590189256710) (lf 1116998270033264704) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 1008906378532012072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 1117019159478976588) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 6493992585651732906004) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 1008892084880637976) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 8633895976193365557292) (lf 13356277955) (lf 13356277955)) (node (lf 15906660549) (lf 7453115184498247565320) (lf 15906660549) (lf 15906660549)) (node (lf 3342673) (lf 7969849206241004863510) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1677860873) (lf 123154362794008) (lf 891813892429758502) (lf 1677860873)) (node (lf 2751766537) (lf 1117012562409111576) (lf 2751766537) (lf 2751766537)) (node (lf 14027448519) (lf 116553870311476) (lf 14027448519) (lf 14027448519)) (node (lf 132507192058031) (lf 7674728314962298044424) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288604689) (lf 1053936877918584843) (lf 8781560015069509140550) (lf 3288604689)) (node (lf 91880723694654925561987088) (lf 8855392004271011168284) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5973401685) (lf 9150593966940080570422) (lf 5973401685) (lf 5973401685)) (node (lf 16712122552) (lf 8191120057635816423436) (lf 16712122552) (lf 16712122552))) (node (node (lf 48930482233353) (lf 1117009263874179083) (lf 48930482233353) (lf 48930482233353)) (node (lf 104465551409306) (lf 131948912148520) (lf 104465551409306) (lf 104465551409306)) (node (lf 140202833862875) (lf 9371981933915436531796) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244321) (lf 972878684514615316) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293661) (lf 136347495235608) (lf 53330676293661) (lf 53330676293661)) (node (lf 116561454579844) (lf 981879282807177260) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407143526567) (lf 6124994647185017716744) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490139) (lf 7453205266386399789082) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 828753601639006240) (lf 1106053)) (node (lf 1335331) (lf 126450682724376) (lf 1335331) (lf 1335331)) (node (lf 663621) (lf 1116987273641639980) (lf 663621) (lf 663621)) (node (lf 1621361844068073512) (lf 7305631303900850290696) (lf 1621361844068073512) (lf 1621361844068073512))) (node (node (lf 80999653353768227677749252) (lf 85767007469579) (lf 7674737340853250474026) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 1035913683047612444) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159329751184) (lf 128649974693940) (lf 123159329751184) (lf 123159329751184)) (node (lf 7583965233) (lf 6493920523659648335884) (lf 7583965233) (lf 7583965233))) (node (node (lf 14161191059) (lf 128651921014836) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 819749693805658152) (lf 12282388627) (lf 12282388627)) (node (lf 136354476007636) (lf 1035933474257289280) (lf 136354476007636) (lf 136354476007636)) (node (lf 1148553160883421374) (lf 8191264172823892541452) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 15944730714125) (lf 1053965465221333003) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117039) (lf 1035951066443415592) (lf 140200686117039) (lf 140200686117039)) (node (lf 12986944728738332016672) (lf 1144046255204073558) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375413) (lf 7969687076654419230742) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3359103) (lf 8191246169420499304480) (lf 1089541)) (node (lf 1351717) (lf 1008911876090232856) (lf 1351717) (lf 1351717)) (node (lf 129207314800843) (lf 9371981911925203976236) (lf 129207314800843) (lf 129207314800843)) (node (lf 129207851638955) (lf 7231871349203642138632) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385031) (lf 9060122664) (lf 891820490707484740) (lf 385031)) (node (lf 3288719403) (lf 85767007666204) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522516036) (lf 1080990361923141684) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023651) (lf 6125012663782550487052) (lf 2023651) (lf 2023651))) (node (node (lf 117108525670533) (lf 1080963973643681803) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 5771788328) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 119852807929932) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293449) (lf 7674539170375017906196) (lf 3293449) (lf 3293449))) (node (node (lf 990879889489084556) (lf 1117024657037197323) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691389089) (lf 94563771777068) (lf 106115691389089) (lf 106115691389089)) (node (lf 1013430876934635680) (lf 9150666050922397696102) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3260743) (lf 8191102048734865047574) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 9060122648) (lf 855785095276511268) (lf 13221666949)) (node (lf 1035923583015338118) (lf 1080980466318344216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 1116992771199516724) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 855785093397463048) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1433759) (lf 136348770959400) (lf 999917876880851032) (lf 1433759)) (node (lf 16040452267) (lf 8265006121918684200988) (lf 16040452267) (lf 16040452267)) (node (lf 990909030104334484) (lf 1008906378532192310) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986798647) (lf 828752500785184780) (lf 7986798647) (lf 7986798647))) (node (node (lf 100065692762246) (lf 119856096297036) (lf 100065692762246) (lf 100065692762246)) (node (lf 136352328261814) (lf 954868679756480552) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304989) (lf 981901273039814740) (lf 15101304989) (lf 15101304989)) (node (lf 3326231) (lf 6494001592850987663380) (lf 3326231) (lf 3326231))) (node (node (lf 12819112095) (lf 1116978477548142616) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 864785691555921964) (lf 13624729795) (lf 13624729795)) (node (lf 15839543460) (lf 6051198663690790535176) (lf 15839543460) (lf 15839543460)) (node (lf 3473749) (lf 7453376400973216923670) (lf 3473749) (lf 3473749)))) (node (node (node (lf 79174032212100) (lf 131950455947288) (lf 1071957877524906022) (lf 79174032212100)) (node (lf 90068884478223274941366282) (lf 1080987063388209176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 126450682921012) (lf 14966972619) (lf 14966972619)) (node (lf 131407411994831) (lf 7453376393276635529224) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10805715085) (lf 1144008871808172043) (lf 8191327255104513048646) (lf 10805715085)) (node (lf 132503030849709) (lf 1035913683047989276) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769431) (lf 9371999931821271629878) (lf 66526963769431) (lf 66526963769431)) (node (lf 1941725) (lf 7453277316283856453644) (lf 1941725) (lf 1941725))) (node (node (lf 1269787) (lf 126452897726550) (lf 1269787) (lf 1269787)) (node (lf 434221) (lf 1008922871206674472) (lf 434221) (lf 434221)) (node (lf 140202699612367) (lf 9150666041026793046100) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162407) (lf 7453340371076686266388) (lf 3162407) (lf 3162407))) (node (node (lf 87046200935750735069642768) (lf 94563100622872) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 113263053914246) (lf 1080958476085723180) (lf 113263053914246) (lf 113263053914246)) (node (lf 1108016365720846534) (lf 7305586267904576503816) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408225) (lf 7453232287984164061210) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 7305703374689027883040) (lf 1597573)) (node (lf 2886000675) (lf 139646432870424) (lf 2886000675) (lf 2886000675)) (node (lf 565257) (lf 8634058105779951190060) (lf 565257) (lf 565257)) (node (lf 61030076604459) (lf 8191075019440519381000) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293082253) (lf 981870486713761803) (lf 972878686393663536) (lf 95118293082253)) (node (lf 130303739125925) (lf 774704901304713244) (lf 130303739125925) (lf 130303739125925)) (node (lf 131956429430928) (lf 1008926169741606964) (lf 131956429430928) (lf 131956429430928)) (node (lf 132507191877809) (lf 7305577262904345001996) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013756563) (lf 131950724382772) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 94563771711528) (lf 1499191) (lf 1499191)) (node (lf 16644833497) (lf 9150566950839874437184) (lf 16644833497) (lf 16644833497)) (node (lf 3293443) (lf 8781650055176219508748) (lf 3293443) (lf 3293443))) (node (node (lf 10477894764999764770828) (lf 1117015860944044043) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 17114325175) (lf 1080990361923141672) (lf 17114325175) (lf 17114325175)) (node (lf 123710025212065) (lf 9150621008329054142554) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408183) (lf 7674566193072293806102) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3473791) (lf 828753601907441700) (lf 4630585349)) (node (lf 11611185285) (lf 1116998268757737496) (lf 11611185285) (lf 11611185285)) (node (lf 1053962173398212746) (lf 9150666019036560490540) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1062978719843958954) (lf 7969741112153366380552) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 81605370723245044590002182) (lf 100059182333963) (lf 999906881764573252) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 1008892084880834588) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237843) (lf 1117021358502264884) (lf 121510599237843) (lf 121510599237843)) (node (lf 1859763) (lf 7453178237092054122508) (lf 1859763) (lf 1859763))) (node (node (lf 116558232961156) (lf 981890277923356683) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015642742935) (lf 128649974415400) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 136347495612492) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 7231844334202947633172) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 85764591550488) (lf 2214846491) (lf 2214846491)) (node (lf 106115624272048) (lf 1053936877918650412) (lf 106115624272048) (lf 106115624272048)) (node (lf 1925347) (lf 5460866824533992112136) (lf 1925347) (lf 1925347)) (node (lf 3457353) (lf 7969786155846221561878) (lf 3457353) (lf 3457353)))) (node (node (node (lf 188423) (lf 9060319256) (lf 7674737337554715590692) (lf 188423)) (node (lf 26940786663461) (lf 123151745466392) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 105558888153140) (lf 7449747535) (lf 7449747535)) (node (lf 110621361578709332299202606) (lf 936849886690279432) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1187857) (lf 94567328546860) (lf 7969885260326791331908) (lf 1187857)) (node (lf 1450033) (lf 9150449837458353291292) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 8265096208204882935862) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130743) (lf 828753600296828940) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745439023113) (lf 131948912148491) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819259563) (lf 1080969471201902632) (lf 12819259563) (lf 12819259563)) (node (lf 53332690034775) (lf 8265123246295321624660) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 6494019607249497178132) (lf 3195163) (lf 3195163))) (node (node (lf 14966579355) (lf 105557411561496) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 8265006130714777223212) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 7231790284410349322248) (lf 1892455) (lf 1892455)) (node (lf 3408215) (lf 7674755344256643710998) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9664798852) (lf 139647037456408) (lf 7453376409769309945894) (lf 9664798852)) (node (lf 15772000427) (lf 1144040757645852696) (lf 15772000427) (lf 15772000427)) (node (lf 16040845519) (lf 139646433067060) (lf 16040845519) (lf 16040845519)) (node (lf 140203773452495) (lf 8781541966586139164680) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11879456905) (lf 105562444922932) (lf 8781623070961850581072) (lf 11879456905)) (node (lf 132503030833297) (lf 9150566931048665137180) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882073) (lf 1008911876090331200) (lf 66526426882073) (lf 66526426882073)) (node (lf 69826438225983) (lf 909828289194442764) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10404368998033136959498) (lf 131948912230411) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356211759) (lf 1117009263874179112) (lf 35738356211759) (lf 35738356211759)) (node (lf 1144037465621479582) (lf 1080983764853276758) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3309863) (lf 7969876226739257507860) (lf 3309863) (lf 3309863))) (node (node (lf 123705863954589) (lf 1035922479140667416) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035941177349128326) (lf 8043735273822407524396) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108016365720617126) (lf 8191029983444245594120) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539297) (lf 7453277323980437848090) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 286725) (lf 3457387) (lf 7674728324857902694426) (lf 286725)) (node (lf 123708011454609) (lf 100059182432280) (lf 123708011454609) (lf 123708011454609)) (node (lf 5973352519) (lf 9150539918246993887276) (lf 5973352519) (lf 5973352519)) (node (lf 991335) (lf 7305604282303086018568) (lf 991335) (lf 991335))) (node (node (lf 614411) (lf 85770967089180) (lf 7969930279830390702118) (lf 614411)) (node (lf 1417261) (lf 819740897712603164) (lf 1417261) (lf 1417261)) (node (lf 7583965261) (lf 1053958868151468084) (lf 7583965261) (lf 7583965261)) (node (lf 9372026984762365821102) (lf 8191327221019652587528) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7674638256168252833928) (lf 5771788299) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8855301943827497320592) (lf 9371954881531346681884) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5973385241) (lf 8043735284817523802176) (lf 5973385241) (lf 5973385241)) (node (lf 140204310388927) (lf 7453340366678639755276) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14698127515) (lf 1035947767908483083) (lf 14698127515) (lf 14698127515)) (node (lf 12953575607) (lf 128649974693928) (lf 12953575607) (lf 12953575607)) (node (lf 53332690018385) (lf 1053968763756265558) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309867) (lf 7674755343157132083220) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3424633) (lf 999900283084193824) (lf 1204363)) (node (lf 15235063971) (lf 1008906378532012056) (lf 15235063971) (lf 15235063971)) (node (lf 12101460473105837752328) (lf 8634085127377715462188) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 13355938164155175485482) (lf 7305649318299359805448) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 774704907479523466) (lf 1080949679992307723) (lf 7969885249331675054128) (lf 774704907479523466)) (node (lf 130303739076749) (lf 8264916049926136627228) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 1144034160575987764) (lf 14698586323) (lf 14698586323)) (node (lf 132507124760752) (lf 8781316788803793485836) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 29139004497941) (lf 100060658843659) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015777091763) (lf 1080958476085461032) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558297154224275530) (lf 9150593972437638709312) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3514795) (lf 7231799298206673846292) (lf 3514795) (lf 3514795))) (node (node (lf 121506572230805) (lf 1080990361923141643) (lf 121506572230805) (lf 121506572230805)) (node (lf 9371810785588483047582) (lf 1117024657037197352) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123709890961569) (lf 8855473106447699329120) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309887) (lf 6493992586751244533782) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000343173) (lf 126452897726475) (lf 8781397866791225835556) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 131948912148504) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 954863182198259764) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974509) (lf 7305676339897124077576) (lf 1974509) (lf 1974509))) (node (node (lf 1695889) (lf 123154362794024) (lf 1071965575314260038) (lf 1695889)) (node (lf 7449600047) (lf 1144000075715215388) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237829) (lf 864791189114060854) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147495) (lf 7231844329804901122060) (lf 8121147495) (lf 8121147495))) (node (node (lf 47830836387863) (lf 1080969471201902603) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 954863182198259752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253801626) (lf 1117015860944044108) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326223) (lf 8781370836397368541204) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 954848888546885656) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 819749695953223724) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 6272523563778688778248) (lf 15504007331) (lf 15504007331)) (node (lf 3440973) (lf 972878684648833046) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1368199) (lf 9060401176) (lf 8191147093527231856678) (lf 1368199)) (node (lf 2751782921) (lf 1008926169741606936) (lf 2751782921) (lf 2751782921)) (node (lf 7449731143) (lf 1080969471201902644) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090799) (lf 8191210127429340741640) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2214731785) (lf 1008900880973791243) (lf 8191327254005001420868) (lf 2214731785)) (node (lf 62125695672337) (lf 8043735265026314502172) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038939215151126) (lf 9150566945342316298294) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 206716307161176) (lf 7453250294686092181516) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143619751945) (lf 1008922873824018516) (lf 18143619751945) (lf 18143619751945)) (node (lf 12752142490) (lf 119852807847976) (lf 12752142490) (lf 12752142490)) (node (lf 69825364451415) (lf 9371954912317672259668) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440925) (lf 882806691967041556) (lf 3440925) (lf 3440925))) (node (node (lf 53328528793625) (lf 123151745089560) (lf 53328528793625) (lf 53328528793625)) (node (lf 5704884293) (lf 9371810775139363586092) (lf 5704884293) (lf 5704884293)) (node (lf 61029808365639) (lf 8191020976244990836744) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391835) (lf 6272613645666841002010) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286739) (lf 3342703) (lf 6493992592248802672672) (lf 286739)) (node (lf 8265006124671624773776) (lf 5771788312) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5973270537) (lf 1035922479141011500) (lf 5973270537) (lf 5973270537)) (node (lf 8121098281) (lf 6493974564656153624584) (lf 8121098281) (lf 8121098281))) (node (node (lf 1663115) (lf 864776899422322716) (lf 7305703380186586021930) (lf 1663115)) (node (lf 26941055082509) (lf 85767678656540) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353743) (lf 119852807929908) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211025) (lf 6051198665889813790732) (lf 7584211025) (lf 7584211025))) (node (node (lf 10134659219) (lf 123154631229492) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 9150666010240467468316) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769369) (lf 8855392024062220468288) (lf 66526963769369) (lf 66526963769369)) (node (lf 140204243271870) (lf 7674737324360576057356) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1286173) (lf 1144034160575987723) (lf 1286173) (lf 1286173)) (node (lf 106115691372719) (lf 1080983764853276712) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401457315920) (lf 1080992560946430038) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211569) (lf 7969930269934786052116) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 3187075) (lf 7674728328156437577760) (lf 1597587)) (node (lf 12013887651) (lf 1144014369366392856) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 8634112148975479734316) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411962059) (lf 6272640657369000624136) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385041) (lf 1144000075715018763) (lf 891817192172601406) (lf 385041)) (node (lf 1062944631225090188) (lf 9150359765465805717532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569875) (lf 1117015860944044084) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 6493929530858903093260) (lf 811091) (lf 811091))) (node (node (lf 46732801187861) (lf 1008906378532012043) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091735) (lf 105557411659816) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287405265141786) (lf 9150666030031676768320) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211529) (lf 7231817312605183361044) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682637) (lf 1117021358502264839) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362477601) (lf 864785690750517292) (lf 4362477601) (lf 4362477601)) (node (lf 1013431976714764448) (lf 9150666047623862812768) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3547567) (lf 828753600967917590) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 9060024344) (lf 828759099465662500) (lf 11074117765)) (node (lf 127005875298467) (lf 1008922871206674456) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920104460) (lf 1035927976698888244) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856929895) (lf 7674638242969750470664) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302663) (lf 131948911853575) (lf 972891881070067792) (lf 1302663)) (node (lf 16040468655) (lf 7822284264148849655836) (lf 16040468655) (lf 16040468655)) (node (lf 990910679573217476) (lf 8633941017687197483062) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8523800663) (lf 7969714092754625363980) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546408279781031942) (lf 1144019866924613643) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136902151184567) (lf 1035927976698888232) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853205) (lf 1117021358502264908) (lf 14832853205) (lf 14832853205)) (node (lf 3227927) (lf 7305649324896429572116) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 1035913683047514136) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 8855256905078282829868) (lf 13624713411) (lf 13624713411)) (node (lf 15235326117) (lf 5534689829625983565832) (lf 15235326117) (lf 15235326117)) (node (lf 3375445) (lf 7305793441184017317910) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2751668233) (lf 123151744958475) (lf 936849888703545382) (lf 2751668233)) (node (lf 3288670217) (lf 1144034160575987736) (lf 3288670217) (lf 3288670217)) (node (lf 14966989007) (lf 5771984948) (lf 14966989007) (lf 14966989007)) (node (lf 140203907735759) (lf 7969876220142187741192) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5436088337) (lf 1080958476085461003) (lf 7969930297422576746566) (lf 5436088337)) (node (lf 91882494582086001678942224) (lf 9150539909450900865052) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426882133) (lf 9150620988537844842550) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905708208312) (lf 8781415867995595816972) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 84628054144109948558278664) (lf 119852807929867) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 532533) (lf 136347495530536) (lf 532533) (lf 532533)) (node (lf 123710025195679) (lf 8855491114249139077204) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277089) (lf 999900282278887444) (lf 3277089) (lf 3277089))) (node (node (lf 53328528744465) (lf 139646432772120) (lf 53328528744465) (lf 53328528744465)) (node (lf 1630279) (lf 1008900880974053420) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 6493929528659879837704) (lf 135805726941383) (lf 135805726941383)) (node (lf 3318163) (lf 7674566195271317061658) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 7305658338692754096160) (lf 1138821)) (node (lf 2617548835) (lf 128649974415384) (lf 2617548835) (lf 2617548835)) (node (lf 5436383241) (lf 1144008871808516140) (lf 5436383241) (lf 5436383241)) (node (lf 1925227) (lf 7453205256490795139080) (lf 1925227) (lf 1925227))) (node (node (lf 81000833945388945089052676) (lf 954848888546885643) (lf 882806693846089776) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 1080949679992406044) (lf 97318390292621) (lf 97318390292621)) (node (lf 131955422773392) (lf 131948912230452) (lf 131955422773392) (lf 131955422773392)) (node (lf 1657386792661942320) (lf 828743704692031500) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10403111059) (lf 128649974415371) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 864785690750451752) (lf 1466531) (lf 1466531)) (node (lf 15034163412) (lf 1080969471202082880) (lf 15034163412) (lf 15034163412)) (node (lf 3162371) (lf 8781559983183671934988) (lf 3162371) (lf 3162371))) (node (node (lf 18143888187405) (lf 1080987064931844192) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117023) (lf 1080987063388209192) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401054597152) (lf 1144050653250650198) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391797) (lf 828750302432985110) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3383707) (lf 7969930276531855818784) (lf 872488965)) (node (lf 29140078370853) (lf 1035933474257109016) (lf 29140078370853) (lf 29140078370853)) (node (lf 129207314768067) (lf 8855491092258906521644) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071986469458690250) (lf 7305658325498614562824) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 385055) (lf 3489988619) (lf 909834889216999492) (lf 385055)) (node (lf 3288719399) (lf 954848888547082268) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522515988) (lf 1117019159478976564) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023635) (lf 6272586616372495335436) (lf 2023635) (lf 2023635))) (node (node (lf 85771907383428) (lf 105558217064459) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669463) (lf 119852807651368) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733439131) (lf 123151745466444) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178765) (lf 7969687075554907602964) (lf 3178765) (lf 3178765))) (node (node (lf 990878240020267148) (lf 1117024658312331376) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691323553) (lf 981879282806980652) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859683) (lf 9372063008604333998182) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 6494019608349008805910) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 9328558104) (lf 972878685588357156) (lf 13221798021)) (node (lf 1035927981061849222) (lf 1117009263874179096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465227) (lf 1144014369366392884) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574767) (lf 882806691161735176) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1695903) (lf 139646432772107) (lf 1071975470918910040) (lf 1695903)) (node (lf 12819226791) (lf 8486367050803601473564) (lf 12819226791) (lf 12819226791)) (node (lf 990910679573102740) (lf 1080963973643862070) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7986667575) (lf 7305649320498383061004) (lf 7986667575) (lf 7986667575))) (node (node (lf 100066162565254) (lf 123154362794060) (lf 100066162565254) (lf 100066162565254)) (node (lf 16644513974) (lf 981890277923356712) (lf 16644513974) (lf 16644513974)) (node (lf 14832803997) (lf 1008922871206690900) (lf 14832803997) (lf 14832803997)) (node (lf 3424537) (lf 828753600833699860) (lf 3424537) (lf 3424537))) (node (node (lf 14966595743) (lf 1144000075715018776) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 7822284272944942678060) (lf 14161600707) (lf 14161600707)) (node (lf 15168209060) (lf 6124985639985762959368) (lf 15168209060) (lf 15168209060)) (node (lf 3490133) (lf 7674737329858134196246) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79174032212100) (lf 131948911722507) (lf 7305793449980110340134) (lf 79174032212100)) (node (lf 10994736874783047434250) (lf 1117015860944044056) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040714443) (lf 128649974612020) (lf 16040714443) (lf 16040714443)) (node (lf 131407411994799) (lf 7674737322161552801800) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879456909) (lf 100059182432267) (lf 7969930299621600002122) (lf 11879456909)) (node (lf 132504104607919) (lf 1116978477548617756) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287348761) (lf 9150666024534118629430) (lf 53332287348761) (lf 53332287348761)) (node (lf 1933532) (lf 7969786150348663422988) (lf 1933532) (lf 1933532))) (node (node (lf 50029859676187) (lf 126450683002891) (lf 50029859676187) (lf 50029859676187)) (node (lf 434205) (lf 1035944469373550632) (lf 434205) (lf 434205)) (node (lf 140202699612319) (lf 9372026969911710318676) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211559) (lf 7305793440084505690132) (lf 3211559) (lf 3211559))) (node (node (lf 87046201075363972919820304) (lf 954857684640038936) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1035941177349128326) (lf 1116987273641558060) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108016365720846502) (lf 7453160220494521352200) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440993) (lf 7453250302382673575962) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138823) (lf 3506547) (lf 855785095008075808) (lf 1138823)) (node (lf 6644097059) (lf 864791188308672536) (lf 6644097059) (lf 6644097059)) (node (lf 729169) (lf 8855419034664868462636) (lf 729169) (lf 729169)) (node (lf 1630363545429098570) (lf 6125057697579801018376) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 95118293049477) (lf 1008892084880637963) (lf 7305766433879904206896) (lf 95118293049477)) (node (lf 130303739125901) (lf 7084324429206577840156) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 1035947767908483124) (lf 1728595) (lf 1728595)) (node (lf 132507057660081) (lf 7453151215494289850380) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161240211) (lf 136347495333899) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 981879282806915112) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354476007636) (lf 9371927879724791709760) (lf 136354476007636) (lf 136354476007636)) (node (lf 3318163) (lf 5903633724897170210836) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397525) (lf 1144037459110920203) (lf 88521223397525) (lf 88521223397525)) (node (lf 17114325167) (lf 1117019159478976552) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179345) (lf 9371981937213971415130) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424567) (lf 7969714098252183502870) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 7305658340891777351716) (lf 1409392645)) (node (lf 94569074278532) (lf 1144019866924613656) (lf 94569074278532) (lf 94569074278532)) (node (lf 1053962173196812426) (lf 9372026947921477763116) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1071985919098699946) (lf 8191102041038283653128) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187979) (lf 105562176487464) (lf 1071964475802632260) (lf 1187979)) (node (lf 4228243499) (lf 1035913683047710748) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530437) (lf 1144042956669141044) (lf 119311307530437) (lf 119311307530437)) (node (lf 1728691) (lf 7674539165976971395084) (lf 1728691) (lf 1728691))) (node (node (lf 954848892909928580) (lf 1008911876090232843) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322647) (lf 131948911951912) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245001371) (lf 139646433149004) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 7305631310497920057364) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 774704900767711256) (lf 2214846487) (lf 2214846487)) (node (lf 106115624272032) (lf 1080958476085526572) (lf 106115624272032) (lf 106115624272032)) (node (lf 1859779) (lf 5682227753418909384712) (lf 1859779) (lf 1859779)) (node (lf 3195211) (lf 855785094336987158) (lf 3195211) (lf 3195211)))) (node (node (node (lf 319495) (lf 5100470283) (lf 8191327236412815376420) (lf 319495)) (node (lf 22542605918217) (lf 126450683002904) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 981890277923356724) (lf 5302214727) (lf 5302214727)) (node (lf 110621361574202983892762670) (lf 972878683709308936) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1140957193) (lf 864785690750451723) (lf 8191246189211708604484) (lf 1140957193)) (node (lf 35737416605737) (lf 9371810766343270563868) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641372183) (lf 9150539923744552026166) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783975) (lf 8191102043237306908684) (lf 17114783975) (lf 17114783975))) (node (node (lf 48929945346069) (lf 136347495530507) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819259547) (lf 1116998268757737512) (lf 12819259547) (lf 12819259547)) (node (lf 69825498701915) (lf 8855419056655101018196) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 7969759133148945661972) (lf 3244315) (lf 3244315))) (node (node (lf 12819095703) (lf 5100601368) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 8486367059599694495788) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913024039) (lf 7305577260705321746440) (lf 6913024039) (lf 6913024039)) (node (lf 3424599) (lf 7969930271034297679894) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1138699) (lf 85764591550471) (lf 7674737338654227218470) (lf 1138699)) (node (lf 11745452195) (lf 1117021358502264856) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 116554004594740) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 7674755336560062316552) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14026940553) (lf 5100699659) (lf 8781650092559614853200) (lf 14026940553)) (node (lf 132504104607889) (lf 8486511165991677591580) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510288981) (lf 1053947873035124800) (lf 6510288981) (lf 6510288981)) (node (lf 1720444884563640414) (lf 936849886958714892) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10671595675) (lf 136348502523990) (lf 10671595675) (lf 10671595675)) (node (lf 69823350956087) (lf 1144030862041055272) (lf 69823350956087) (lf 69823350956087)) (node (lf 9371954918371161129118) (lf 1117012562409111638) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326247) (lf 7453376399873705295892) (lf 3326247) (lf 3326247))) (node (node (lf 123708011454623) (lf 1053936877918584856) (lf 123708011454623) (lf 123708011454623)) (node (lf 5436399685) (lf 8265096202707324796972) (lf 5436399685) (lf 5436399685)) (node (lf 9076870067985174806694) (lf 8781325793804024987656) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309929) (lf 882806692369694746) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155659) (lf 3506539) (lf 7674737332057157451802) (lf 155659)) (node (lf 864779649745649808) (lf 105557411659800) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 663623) (lf 9371900847131911159852) (lf 663623) (lf 663623)) (node (lf 8121016361) (lf 7674539163777948139528) (lf 8121016361) (lf 8121016361))) (node (node (lf 1155211) (lf 85765396856843) (lf 8781587019075087368230) (lf 1155211)) (node (lf 26941055131685) (lf 864776894657396764) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 1080980466318344244) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762097385646) (lf 5534689831825006821388) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1204243) (lf 119852807651339) (lf 1204243) (lf 1204243)) (node (lf 1080969475564880016) (lf 8855473069064303984668) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 66526426865689) (lf 8265096213702441074752) (lf 66526426865689) (lf 66526426865689)) (node (lf 140204310257855) (lf 7305793435686459179020) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14698143899) (lf 1053962166686400523) (lf 14698143899) (lf 14698143899)) (node (lf 12953575599) (lf 131948912230440) (lf 12953575599) (lf 12953575599)) (node (lf 53332690018337) (lf 1080990361923141718) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326251) (lf 7969903248337021779988) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335435) (lf 3449251) (lf 1071957877122252832) (lf 1335435)) (node (lf 11476983971) (lf 1035927976698888216) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 8855446056262632734764) (lf 1663051) (lf 1663051)) (node (lf 131407546245323) (lf 7674584199774221926408) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 774704907278172292) (lf 1080949681804935196) (lf 7969930285327948841008) (lf 774704907278172292)) (node (lf 792728653582860428) (lf 8486276978811053899804) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 1035951066443415604) (lf 14295916739) (lf 14295916739)) (node (lf 132506990543024) (lf 5903633720499123699724) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 46731190542357) (lf 100064618528822) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 1116987273641295912) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224275482) (lf 9371954901322555981888) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 7305586274501646270484) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230797) (lf 1117019159478976523) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581121) (lf 1144046255204073512) (lf 1581121) (lf 1581121)) (node (lf 123709890896033) (lf 9150621011627589025888) (lf 123709890896033) (lf 123709890896033)) (node (lf 3350935) (lf 7305649325995941199894) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 85770966892568) (lf 828755800930730020) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 136347495530520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 100061329932340) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177901) (lf 7969759126551875895304) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302667) (lf 123151745089547) (lf 936859785516154954) (lf 1302667)) (node (lf 11879702699) (lf 7084369465202851627036) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237781) (lf 7822284278442500816950) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147479) (lf 7305631306099873546252) (lf 8121147479) (lf 8121147479))) (node (node (lf 47832447000599) (lf 1080969473014235200) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 100061329932328) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990912328639266970) (lf 1144037459110920268) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195157) (lf 6125057704176870785044) (lf 3195157) (lf 3195157))) (node (node (lf 6375596059) (lf 85767678558232) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 8043600165833586163756) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 6493884492663606050824) (lf 15772442819) (lf 15772442819)) (node (lf 3457357) (lf 999900282413105174) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1630343) (lf 119855827861528) (lf 855785095410728998) (lf 1630343)) (node (lf 26940786647049) (lf 1035947767908483096) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 1116998268757737524) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735783) (lf 7305793433487435923464) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3288473609) (lf 1008900883859898412) (lf 7674755370644922777670) (lf 3288473609)) (node (lf 62126769446953) (lf 8486457122796149047324) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777753) (lf 8486511180285328752694) (lf 1777753) (lf 1777753)) (node (lf 136905775325369) (lf 7674611223571009454092) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 48930482233365) (lf 1035944471588290644) (lf 48930482233365) (lf 48930482233365)) (node (lf 12752076954) (lf 123151745384488) (lf 12752076954) (lf 12752076954)) (node (lf 69825364418639) (lf 8634112170965712289876) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178785) (lf 891813891221798932) (lf 3178785) (lf 3178785))) (node (node (lf 35736342732825) (lf 126450682626072) (lf 35736342732825) (lf 35736342732825)) (node (lf 14295802051) (lf 954857684640301100) (lf 14295802051) (lf 14295802051)) (node (lf 61029808136231) (lf 5903633718300100444168) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 7231844337501482516506) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548899) (lf 3375473) (lf 7305649331493499338784) (lf 548899)) (node (lf 1008911880453079184) (lf 119852807651352) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 581641) (lf 1053936877918928940) (lf 581641) (lf 581641)) (node (lf 925737) (lf 828750301493461000) (lf 925737) (lf 925737))) (node (node (lf 1155085) (lf 864776894657298443) (lf 7969786166841337839658) (lf 1155085)) (node (lf 3288702989) (lf 981870486713860124) (lf 3288702989) (lf 3288702989)) (node (lf 132506252353681) (lf 123151745466420) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584210993) (lf 6124985642184786214924) (lf 7584210993) (lf 7584210993))) (node (node (lf 10403094675) (lf 126452897726516) (lf 10403094675) (lf 10403094675)) (node (lf 1499315) (lf 9372062967922403770396) (lf 1499315) (lf 1499315)) (node (lf 8120901657) (lf 9150539929242110165056) (lf 8120901657) (lf 8120901657)) (node (lf 140204243140798) (lf 8191246158425383026700) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 18143888236565) (lf 1035951068658057312) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372703) (lf 1117012562409111592) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457315872) (lf 1117021358502264918) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244337) (lf 8781587009179482718228) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597603) (lf 3219847) (lf 7453376406470775062560) (lf 1597603)) (node (lf 15235113123) (lf 105558217064472) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 8855473077860397006892) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962027) (lf 6494001586253917896712) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647185) (lf 94560953106443) (lf 936853188446388286) (lf 647185)) (node (lf 1062946280693858444) (lf 819740897712701468) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 981901281160872082) (lf 1144037459110920244) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 679987) (lf 7305586270103599759372) (lf 679987) (lf 679987))) (node (node (lf 83418980732527781374738436) (lf 1035927976698888203) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802505339063) (lf 5100699688) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610379350219) (lf 9372026958916594040896) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227913) (lf 7305604288900155785236) (lf 3227913) (lf 3227913))) (node (node (lf 720662262378037388) (lf 1117021358502264843) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1441187619047604256) (lf 94563100688428) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1013431976714698912) (lf 9372063005305799114848) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211591) (lf 7674593214670058078230) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 9328459800) (lf 7305703376888051138596) (lf 13221601413)) (node (lf 127005875364007) (lf 1035944469373550616) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495237412451287052) (lf 1053942375476805684) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826572574827) (lf 7969786148149640167432) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1433735) (lf 131948911853579) (lf 999913478834339920) (lf 1433735)) (node (lf 11745452199) (lf 864776896133988380) (lf 11745452199) (lf 11745452199)) (node (lf 990910679573217428) (lf 8855301946572114755638) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8523800631) (lf 8191075021639542636556) (lf 8523800631) (lf 8523800631))) (node (node (lf 819742003734659206) (lf 119855827861580) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12886417590) (lf 1053942375476805672) (lf 12886417590) (lf 12886417590)) (node (lf 14832853149) (lf 1117024657037197388) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 7674584206371291693076) (lf 3277079) (lf 3277079))) (node (node (lf 10805829787) (lf 1053928081825431576) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 9150404810258172526636) (lf 14161584323) (lf 14161584323)) (node (lf 15906414757) (lf 5682263782215928414216) (lf 15906414757) (lf 15906414757)) (node (lf 3391829) (lf 7674728322658879438870) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79790579942186610048679940) (lf 126452897726488) (lf 972878685722574886) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 1035951066443415576) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 119852807847988) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735727) (lf 8191237149027105013768) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5436219409) (lf 1116987273641295883) (lf 8191291226307494019142) (lf 5436219409)) (node (lf 91882494649641645491159056) (lf 9371900838335818137628) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 48934106603545) (lf 9371981917422762115126) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905708208312) (lf 828759097855049740) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10330573015638421454868) (lf 123154362794070) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 532525) (lf 116554004594728) (lf 532525) (lf 532525)) (node (lf 140202833862863) (lf 9150639019429028773972) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227941) (lf 1071957876316946452) (lf 3227941) (lf 3227941))) (node (node (lf 53330676293657) (lf 94561490010136) (lf 53330676293657) (lf 53330676293657)) (node (lf 6912925767) (lf 1035922479140929580) (lf 6912925767) (lf 6912925767)) (node (lf 135805726941351) (lf 828744803935240200) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342687) (lf 7969714100451206758426) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 7674593220167616217120) (lf 1204357)) (node (lf 2885984291) (lf 131948911951896) (lf 2885984291) (lf 2885984291)) (node (lf 729157) (lf 8265123224305089069100) (lf 729157) (lf 729157)) (node (lf 61030076801099) (lf 7674566185375712411656) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81000834017446539126980612) (lf 954848892238331932) (lf 891813893100847152) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 1116978477548240924) (lf 130304007577771) (lf 130304007577771)) (node (lf 1080987069898670224) (lf 136347495612468) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192107217) (lf 7010429357724455305228) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013723795) (lf 128652189450292) (lf 12013723795) (lf 12013723795)) (node (lf 1466515) (lf 94563100622888) (lf 1466515) (lf 1466515)) (node (lf 136354476007636) (lf 1116998268757917760) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195139) (lf 7969930265536739541004) (lf 3195139) (lf 3195139))) (node (node (lf 2214830101) (lf 1080987063388209163) (lf 2214830101) (lf 2214830101)) (node (lf 12819292335) (lf 1117015860944044072) (lf 12819292335) (lf 12819292335)) (node (lf 123710025212121) (lf 8486511200076538052698) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522869) (lf 7231844335302459260950) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 8191327234213792120864) (lf 1409359877)) (node (lf 10773096719422698307588) (lf 1053947873035026456) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 981897982089117834) (lf 9150638997438796218412) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1071986469458690218) (lf 7453232278088559411208) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 647199) (lf 9328558120) (lf 936856486981271620) (lf 647199)) (node (lf 4228259887) (lf 85767678754844) (lf 4228259887) (lf 4228259887)) (node (lf 1531270608053633044) (lf 1144040757645852724) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023603) (lf 7231817308207136849932) (lf 2023603) (lf 2023603))) (node (node (lf 954848892909928580) (lf 105562176667712) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841255) (lf 123151745187880) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510733373595) (lf 126450683002956) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 8781343814799604269076) (lf 3195149) (lf 3195149))) (node (node (lf 990879889489035404) (lf 1144046255204073483) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115288670369) (lf 1008900880973856812) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181492323) (lf 9150666053121420951658) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 7969759134248457289750) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 100064618266648) (lf 7305793448880598712356) (lf 1105927)) (node (lf 1035927981531652230) (lf 1144030862041055256) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465223) (lf 105558217064500) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324327) (lf 891813890416492552) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695919) (lf 139647305891880) (lf 7674737351848366751806) (lf 1695919)) (node (lf 16040452263) (lf 8633941003393546321948) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721031) (lf 1116992771199696950) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114800375) (lf 7969732107153134878732) (lf 17114800375) (lf 17114800375))) (node (node (lf 819742003734659206) (lf 126450682920971) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 1008911876090232872) (lf 136352328261814) (lf 136352328261814)) (node (lf 1008927827197329564) (lf 1035944469373567060) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3522841) (lf 7305658332095684329492) (lf 3522841) (lf 3522841))) (node (node (lf 10671579287) (lf 94560953106456) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 864785692227010604) (lf 15235342531) (lf 15235342531)) (node (lf 129757540286628) (lf 6493920521460625080328) (lf 129757540286628) (lf 129757540286628)) (node (lf 3539285) (lf 7969885235038023893014) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9195012228) (lf 136348502523928) (lf 7674728331454972461094) (lf 9195012228)) (node (lf 11745468587) (lf 1144037459110920216) (lf 11745468587) (lf 11745468587)) (node (lf 14966972615) (lf 131948912148532) (lf 14966972615) (lf 14966972615)) (node (lf 140203773485263) (lf 7969885227341442498568) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14026940557) (lf 105562176487476) (lf 8191291228506517274698) (lf 14026940557)) (node (lf 106114751766673) (lf 8486484144393913319452) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120901719) (lf 9372026953419035902006) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 855785093665898508) (lf 2089087) (lf 2089087))) (node (node (lf 10404098780955983101962) (lf 128649974693899) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 368669) (lf 1053958868151468072) (lf 368669) (lf 368669)) (node (lf 1144037465621479630) (lf 9372062998708729348180) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3227943) (lf 7453367392674450538516) (lf 3227943) (lf 3227943))) (node (node (lf 87046201075363972919787536) (lf 981879282806915096) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 126457193447558) (lf 1144008871808434220) (lf 126457193447558) (lf 126457193447558)) (node (lf 1071983720075411622) (lf 7674521149379438624776) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490145) (lf 7674611231267590848538) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 891813892027105312) (lf 1204359)) (node (lf 11208532131) (lf 100060658843672) (lf 11208532131) (lf 11208532131)) (node (lf 5973352457) (lf 9150566939844758159404) (lf 5973352457) (lf 5973352457)) (node (lf 1630363545429098538) (lf 6272631650169745866760) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 6346382602072256233604) (lf 1035913683047514123) (lf 7305793455477668479024) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 774704902915325980) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 1053962166686400564) (lf 5839167571) (lf 5839167571)) (node (lf 132507124990160) (lf 7674512144379207122956) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 7748434236364146507923) (lf 136348770959412) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 1008900880973791272) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 8486511185782886891584) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 6051207677487115059220) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397517) (lf 1053968763756265483) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114325151) (lf 1144040757645852712) (lf 17114325151) (lf 17114325151)) (node (lf 123710025179297) (lf 9150639022727563657306) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522871) (lf 8191075027137100775446) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483134469) (lf 9059893259) (lf 7453232293481722200100) (lf 2483134469)) (node (lf 30239321546787) (lf 5771984920) (lf 30239321546787) (lf 30239321546787)) (node (lf 8634058124478159274122) (lf 9372062976718496792620) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177963) (lf 8781397851398063046664) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187975) (lf 9060319272) (lf 936857586492899398) (lf 1187975)) (node (lf 7449468971) (lf 1053928081825628188) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530389) (lf 1117024657037197364) (lf 119311307530389) (lf 119311307530389)) (node (lf 135255098540210) (lf 7969687071156861091852) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 116558702747780) (lf 1035933476472012864) (lf 116558702747780) (lf 116558702747780)) (node (lf 135801968320663) (lf 136347495333928) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410684874907) (lf 1080983764853276748) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 7453205263087864905748) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 85765396856856) (lf 4228128799) (lf 4228128799)) (node (lf 106115624206496) (lf 1116987273641361452) (lf 106115624206496) (lf 106115624206496)) (node (lf 1859747) (lf 5903588682303826657288) (lf 1859747) (lf 1859747)) (node (lf 3342667) (lf 882806692101259286) (lf 3342667) (lf 3342667)))) (node (node (node (lf 581639) (lf 116557292929048) (lf 828759099599880230) (lf 581639)) (node (lf 2751782949) (lf 128649974693912) (lf 2751782949) (lf 2751782949)) (node (lf 6375989323) (lf 1008911876090232884) (lf 6375989323) (lf 6375989323)) (node (lf 132507192090855) (lf 999900281473581064) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2214731789) (lf 94563100622859) (lf 7674755369545411149892) (lf 2214731789)) (node (lf 26941055115281) (lf 1008892084881031196) (lf 26941055115281) (lf 26941055115281)) (node (lf 65427317907479) (lf 1035927976699150390) (lf 65427317907479) (lf 65427317907479)) (node (lf 17114783927) (lf 828755799320117260) (lf 17114783927) (lf 17114783927))) (node (node (lf 18143619768329) (lf 139646433067019) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819194011) (lf 1144019866924613672) (lf 12819194011) (lf 12819194011)) (node (lf 69825498701911) (lf 9150566961834990714964) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277083) (lf 7674638249566820237332) (lf 3277083) (lf 3277083))) (node (node (lf 14966579351) (lf 116553870016536) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 8633941012189639344172) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 7453151213295266594824) (lf 7449927751) (lf 7449927751)) (node (lf 3490135) (lf 8191291199919214952470) (lf 3490135) (lf 3490135)))) (node (node (node (lf 106507) (lf 85764591550475) (lf 7969885243834116915238) (lf 106507)) (node (lf 15772016811) (lf 1117024657037197336) (lf 15772016811) (lf 15772016811)) (node (lf 6510223439) (lf 981901273039798324) (lf 6510223439) (lf 6510223439)) (node (lf 9372026984762366017742) (lf 8191264170624869285896) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 11879587985) (lf 9328754740) (lf 11879587985) (lf 11879587985)) (node (lf 864788446912544912) (lf 8634085118581622439964) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769429) (lf 1080969471202000960) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884563640382) (lf 972878683977744396) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 120407194837147) (lf 136347495612427) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732417495893667069982) (lf 119852807929896) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1144037465621381278) (lf 1035951066443415638) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162411) (lf 7674737328758622568468) (lf 3162411) (lf 3162411))) (node (node (lf 106113677893777) (lf 1080958476085461016) (lf 106113677893777) (lf 106113677893777)) (node (lf 5973270597) (lf 8486457131592242069548) (lf 5973270597) (lf 5973270597)) (node (lf 8121098343) (lf 5903651732698609958920) (lf 8121098343) (lf 8121098343)) (node (lf 3359083) (lf 936849887898239002) (lf 3359083) (lf 3359083)))))))
set_option maxRecDepth 524288 in
private def p34403 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfe603383f8a4cb1b64374513787a644da931c049042144060329100a4c30b648f95209a41201ba0a7c063029d497e2e38030a3bb039c8ee525d8c7e1a9a050c08701413cfe79f8191031e3a7279fcec903263cfa8e2c2b701d60eac1754781a38a1e0292dc5a9041549662d48498a4af07542cf8208a4ab167c10543fb80ce0fea37cc6f90dc9494e32182aaa4a31984388524fa3961e963f687a48f7f1e9c3df4759905a1d62926c08903b6490a925c2d30d111d06023807281771d0405d5191808601848c85249808e0842923c047225101e606080cd00f14916081846b01b1490e081873588da0362038c021003201c204bc735012d488607d874d80c201e203dc04900f51cfe02c80bb00b21cfc40f874d24420522920c3ab03e148fe04191e48f5f1d6c3d75223878e488a8ddd1bb0175468e15d91a2a47b040c91c523b8f5e1ef641787bca473022c16380d88877023421d523785f603628dec0bb237a052a21fc08d087d48d603282c901b148be0e28081245d48ce2368580a4630c743bd522f821648b618e91e4a457031418352298e5e1e0a3a2c7450175489e37d8382a44b132428e52238c3610ba910c31b04a11cee39d80baa43f4694123481990622064358521d80a204d290dc05904ba00e403752198e5e1e3a90bc15f01ca098415a877aa3630eac177477b80b2472c3f6877b048a003400291b0a39701643998751239546ee8dd82488f4720243d15215850a0bfa3c2c7ed0f09484e1668688a423018c0ef81508f6f1e9c3db47358e6a02ea907c04d05324836110823c8e7b1cf405d520b859a1a7a904d1e703e147c602891f0a40f1b8c1aa52058e5e1ce2901c4a30ab6149a8ccc0652331476625084b284e3020c1384ae985f208f23e5c08701ea0a7c8ec471f8e3e1f2a528ca51142a32140938abe94a32944092812b15d12946528812d139d48061648250906712842838832a3330b248cc449b8936163a8ffc8370fcb20c43f251fd89361b92412c82710491d0e3a180baa3f71f7c3fc883c8f9f20c43e751f984060efa8fbc6cd0abe1c028fac015228d47ce23780d8a3e3087c11e51a780c607748d3477f905a1dfa8f7c36d17c947b60239146a3d7018407e8078a3d3086c2f3824a8eef207c3bb51e78ed61cbe40f872ea3bb017413091dc80ef01840228076a3cb016c05d91bd0299478e08085a9041d47863c091c505d9477e0228210a3bb00dc0374737905e1cda8edd19f05d94766026809ea39f020c02e821b239e09cc3ba91d7905e1e028ddd1bb0eed475610183c0a3a701748e747358e7620b439a471f81761c7c3a251d18e7e02ea3d8c81f0f61473e10d8246a39b0f1c26e83f0a39701bc0018148a393011c89351c781260bac39b91c5905e1e328e1c08d238311a406c47918f2202ea8dfc81f0e9946f63a691bb903e1cfa3c8c7412276052238ec71d0f211d264168748a35b016c01c80e502be467603780bb233a1caa3afc8090ebd1dce8d68772a373070c0a451b7905a1dca3adc82f0eb546d63b381f2a367030417f414f821a053a3a7c74f10121de28d8c14900de46be3a491ad905a1caa3a3c82f0e8d46ae38e877aa35320dc400c8311001469e196814ea34b1dec05d871d0e85468e10d8244a3430bac8cfc0bb0f164676416873aa337019416a9199843e0942409c4c902751c8e3918812a32f006c8cac02f0479464e0248072a32303c403a518f81f60c0a3cfc6670e191c9e393879e845708a411586be906712d4392c7d50dca1c9441547298e5220ca8c6c1e90b1d462e36187008f2b20c43ca47298e52208437251898da20fbc271518781ae15fa8c2c6db069a1bb28c1c6c30dc946061128030a2ff1f4425a517d8d9e1c023ccc8350f3145ee2c691798f9e20c43f95177894212d2190c14706410c7e1868241063d206e40d86b08fa3209c3e851758dae1c328b9c06d09f237e28b8c7cd0fc720d43f1516f8fc620d4410479d840616ca390c7210f3a0c828b6c6b10fce209c40d516b89c645a63e687d9906a1f628b3c36506ce0c54141516585fa0bd406c5163845e0b4c14151618daa13d48afc14709c945761678282a2b71acc8acc5110dd1203e4198835101d455e2c6849b904a209c3fa44918922031424d51558de613328a9c4eb22a3127c259514f802e00b41f5514d844608841b4514b86ca0da4045822105a20a0a8a4c38b06c9451e0308076a2470f4c8915145811a11c41e9843ea287450c74084071ced450e20e840b1ce945063b9882d0f1544fe0ef8578a27b031406a820887e7019c1f947b38f6644ee404874ea273032c0688030844b088c11286bea26f019c23883f2a26b1b5c2bb51338d3e1a9c166913188f60362897c1d50af11bbe36c86ee842303e4893420b84220304105512d8dae1bb2895c5a108da1262894c06101f601d2893c06100e944961668686a247023423884368b4f169c37a51218b321bd288fc1d50412166c37a511b811a0f3488d457b88d60fd603383cb07e915de2bd80d50aed4476030846b07e901ce03080fd00e5446e2348436a23311ac1f951178d92445628686e4a22710a43105111885214aa887c5f12201443637f8821221720d441951098d8e13ec3725107823a062a882c6c90dc9440e25384a90061440611382cf04b143fe2ad84a30a49351624284891a89) (ReplayFast.packedGroup 6 0x227a296c081010a15642b5898512ea128c29649a78dae139c37289a6934b269448889912636021403f8083263e26142b58957261a15142a086b50e1e1c2c3259323133e1884995c8070f924c92991c1d905b224444c8884500fa021403f80830cee036437a86291dca03dc97685aea61b4c8c4b48911132215ac98693298c821bd2986c0850106267c986864b08ea1884341880305b2209438786c10dae25d44d384ed0dc94c3638886f50c924c344745323934a4c8c36b860b134d4c9e042807f264b12142265323922226442b584a50a821c3c38582d908ea4c8634186270de94c7e04080850a56128c4ba531b810202142a5855126354c7604080850aaa153c98dc9850f6a25a2980c2f9077d24be13d86369223244440387c9010a01fc98c895692234c044cf892f010a020c310864b12221c3298bc5bb0ba54c0698b93010de94c2e13d8362922324441b6930aa62f0204042807f262e227c2aa854f12d226144ab87b50fd21f1c98cc48308994c5e98b837112814c5e497838b0e1a19844d2931726274c4c44f5317810202142aa854f12d226144ab87b526224c563e387e8a6270dd44885301a60226943239306a61f08841415301925e4c049875311810a01fc97f530f810a020c324864111d2267c310864b0e1a4c361b7930b87162502984c643260d4c06042807f100e1f24980530791d24c161b98910a6072094401492f925e25d436b89a709e61b04042807f0dca208c3d68645134a4c064ab92ff890e113297cc70706c924be4ba86d7134e13cc36f892f010a4be44a0910510461f9487f89850dea153c1b8889ea5f325d436b89a709e61b0435b808125f2261497ed20325f74bd43f352f992ea452437a81850a9a227c4b4849f0dca208c3e784b525ef04b448852f5904a1b92979c38b0e194bc6236848f01b11ed6250852a8f6301743da87b1235647440048246a5df0214230873aa5db021c07980d8a5d7005c11e476987960fca0f8c1f10ed2024a974c04f01414b9e0ea81010e691ece02d84dd102e1ecc0a652e5832a024a971c2b707560dfa970c5c10c694b7e15b83ab0e86025e3d2837e808303842228041012d4b762a981b6a5b74b6c70a80dd1d914b6e07280df1b95010e02180a0a5b30b3434d92d788de1a0a96ac53b220d4b4e049876903e54b4607d807aa59f072418e8148a59b0f2c93d52818c824a028f0c287042e4782965c3032593035c24a52c78b4a1bd292fc5a30de917b62e4925e8bd317a42f686bea58b1a6418252c3810e06d2960c5550de94afe0e98206a57b0f5c1ea86bea577471c1f552b988d60fea95bc7dd0fce149295ac66d0e154ace2508524a55f03d49574773842a486c3b98244a5630f2c88c52af853e4ab602680a2a36b1d248da52ab8b761742954c63f254f198431c52a5859a0bfa951c69d0de94a8606b8492a53f03fc24984950d3a169a94ec5a709254a6e0e28176a5330e9494bc30f06d14a561c480d8a5270b2c0f09242a263078489852918d0e1a14947c5c10c754a3633180d8a51701541f5526183ba018c930528982a24a1e01683f28ed31cdc3b4527388f649ca19cc33d06721afa942c2b50bc21a3c32c513185b244c2941c47707f14a062dd863aa4ff17042fc527d8e8e04ba8f3d1e703e549ee23b83f2a4e71c24939527988d6124a93bc3cb07d549d626e814ca4e70b643435271a29a08f2937c021047949b63848580a4d70a9437a526988f20fd2922c3b3069d48be16c922388f203628f0c2b323c209ca90fc70905b20e9290bc7df0d6147a607b80a2a39f040410451cd835a1bd28e3c3d1079e1afa8dcc06f235e46e28ddc7f70b1946c609d8555036500fe070803f051a20d28d6c10109250d2625083e509650d061a086b706911cfe032873e906b01fc8e3409780fe025a418c05d243d20be02e91ba905b06f48d64827856e46c240fc08524452076160922e9037017c8f4481788be473203ac06700e920560339244901b06f490b480b8576473a404c051047901be02c806e82ef02040bb424580ba0912139c08304e505e6040817882f702040bd409380fe024a1f8c05f07e1092e02e824a848f0174123424980ba09220a6c05b0299052e02d814a8293016c0a4442d810a10b204ac07f01291fe6243844884eb020c13a442f810a10ba3eec82710351f0e41387dc8eab209c3aa47ad90621f0a3c4c8310f111c6640f87188edf207c3b7473b905a1cea38ac82d0e291eae3d687aa8f2f1eb43cb47578f5a1d5a3fbc7f90fed1fae3fc87ea8fbf1fe43ef47d58ff21f523e4c7f90f91201640a88048f8f20543e347bb902a1eea38dc8350e351ffe41a87fe8f4f1e9c40647ef8f4e1fba3f6c7ed10151ff63f687fc8edb20243b64717905e1c5a358c81d0d611c6e40b86b080231c6c00847198e32004238bc71700211c5638a8010a413039402c9208a4cf071415e837ea34701748d151b98216016c8dc520180ca48028b1c08b22c54576045915ca233019c88c512b820244aa21bc08d086d029e04380a68147021c051510f80ca443a128c06504a110e60468438887b023421e425980ca096212ac06504a9094e032825284af019412b428381160a0a0aac06302a9055e0318156813f021c04f40a5810e02920a9c06302a505460318150a20f0224883418b8112062a1fbc06707ed)) (q (ReplayFast.packedGroup 6 0x184a19904104ca389aa19c06500c2097c1358e38a86321bc1f78864917321344608147117150be36b86eaa85b034405f8492a857098412e904ca853019c03294278b7217e2a12c49f23121634a11c7d90fe1508624f942122d24582a10c12b26a9507e893801904a14b8e0df92e2a83b0ad4418541b861e0d92a0cc1d702a1505e10a94158586091aa09c049228d134600d8023005200bc88184d0a82311e41fd540f81aa0314107540d8ce617042f9540b818a030c3848688a8130f3421b53d38dbe1c32913c22b04a1202e290817a8f0f073416292268217070c085814c85d3016c0e5874285cb0f6c35f42df8576092a139c0850c36086c1398831048e202c3be82e50f4e1962139c2df04e61e1c8eb87a70e7a0ba432c42df85c20b7c9e98658a80f0fa402885d69af71afc69cc4750c5a0f6c21c4ce18d8e1b243608ce11a7235ec2b5839b0e1d34e636386c919c20e6c69c4d8da61a500269cc6c70d561b0436486c51b0e3384386864b0ce20c3c6c6836306ca09bc0b98d392222444c7a8c8050fd13d360a8834a9e3f3d347a884db1e3d501633394038dba1c2aa00c5530b5d4ffe36f83910e1d4ff60e99378a7f715749fc86ad0d5618748d486fca7f315749b093f4a7ef1bcc0d981b10096028a98dc5d30ba2015498d53f58aba14929f9c64d0b6e18729f8c04f014d4a3e046808b251d234e4d4860311a54fbe3ca8318a7db1f343ec84e48f3f1b743cf4edf851a3b7a9f5c08d0112153c2a253e98db21baa9f3c02704a14f9624183e5216d4a9e31f92a6a7c704ec0da53e18faa1ac29efc6450de94f7631d863d0c7e1a1a9edc65f0d414f3e2a593cea7b3192c38653d7810e022c32482aaa77b021c04582f927794f36043808927994f5632d93d38fda1d0a9e8c54b04114f3e04680890ad615129e6c553040606ca9e5c4290c39240e2148524912f14048bb4863811a02242a693c29097212c44b8855025a218a44bc127024a240a425c84b111204ac44b43218daa0c829e4c49f09de12d29e3c6d5028e13bc09384e522d212d29e2c4290c4546c60438025002a02248d881aea78712942a353c18de606ca9dfc03500dd164641e87f70b214ef632382aaa54f023404592a68e431c8441c53bb8faa4ee64159104a76f15742934ebd832a063c75e4ecd83263b329dac2cf044e094a9d6c2c9275908be02780a2845b08b411786bea767156c9d8c7e50fe6163a9d7c08305661d0a9d6c21f04a548ee22e83c707e248ec21753ab8b3e15fa9d4c103092d1c5602e82150e294e9e23083c70bce0fc29d2c10b23794e8e042845f0e75162e16081cd23a1161e2c3858b1d054e8636586fea73f03fc9cec1d301b14e6e07f939983aa03629cbd0b9082a43329cac47907f14e4e1db83b321394e462508526a71f4de406c808906d14e3622184411d314e2e75081631d0d47fe8ff8526a71310dc31e5387869e1bb29c2c10101e63a7a9c1c28704e14e0620f84151fa14dfe028813aa6fb0b2c17f5205a40a024a9bdc5a109254de604582d101b14dde16a8250a6eb04240858e88a37b016c8de5229a45209c29b9c28926e3086c138536f80aa00c29b6c5c326d71b8435f5369818a030c38486848f030acc175878104e14d9e06b80c500e2094a9b2c69105dd4d8e0eb811502ad227e238889ea6c31fac41e87e9100a193c30e86a90df94d7e1ae929886130a8c07a80a286030c240618300a6bb0e141878362a6af4d5c1e0535ba6aa157c3e69359a2161bf29abd2930b654d5624f84e909694c1e24f9306a6a713a49a8c55f23ee163c9a4c7f710794c1e27491f7096a1f4441c53058aa21bd209fc551099904e609f8017027148de32786fe935717441ef84b293230b441d24985894a13324b4c511268d255e31f86f491d303dc24b489f87a60fea296c52d13560204042807f246e2644474889f12d215344ab9349130923a6982934f11d148de9839237269f192437a534d8c8a1a9a9a5c6430de94c76027931b879a0faa97bc6e90d66174a44fd31d13224c6c2a585530fce255c4c2889f0fa20f9425092f7096d4c76042807f09fa4d2c98e889f12ae120c1f2844b0f8a1f4497b84b8a697021403f87e90f8e255c24183e508954d26241932f0fd21f1c22653478a9a12942675345893e1f3c2595343894a134a9a0c18503694cfe28486e48fff1ffc99c533d8d72174c2e88055079e0faa99dc27b06d14ce63278620a66f16ec31a533584060ef23ffc7ff0f814cce3e7855f26631fcc2c6532f8aba14a2996c82b0dc94c4e04080850f6a12848bfd17f0fcd4c262a789a7830a150a4d2c1ef0b29267e2df85bd00612506252854092231ad42a0452da6121bd498489a50a5a1fa440287c70fce20944888991010a01fc04186410c92267c4ab88e90c4611341bb836f0d5211f444f894104064bcc4d385b2a613244491b8990934b24444c889a5246f154c98949a58a5a1fa4402864b12ea267c98486f492eb02140418620908b0bcc91b452d810202144ba849d0a5a14ac4c2452d934a24444c8852d12ea1ad438586610cda4c6c422807d010a01fc04184ab265a10e42a2532d8d6a1c2c336866f0e1e14fc0ec80d9091e0d7c2d792ed1dc94c8e24785aea63f19bc06c530d840207ec06c4975934a24444c8852d26361bd498f8647130a23a42a18377030a) (q (ReplayFast.packedGroup 6 0x160ca3185fb244a50b46f052258b0617eca31806700c24894a168e74a88321dc37286050d825102a32c5b90ba548962fd942d28c6164c030922528ca3a02912c06128c6164c9129479880239aaa3bc7bd0ee951ce16092308bf717eca3180d1017e019c2078423083651cca3ac49321d951ce2c98067244a50b486c45fb881e518c06880bf00ce51ca2fbc5fb0d6617daa39c4931efd51c606680bf041d51be20790c0a8db100c85b4fe9a8da3fa40c98ec6a8db06540c78eb8a8c71084a31546b8e920522a34c06700c63e640ad8f3ca8cf1b0c37e54638b26518ca32c5090a1621daa31c067080e01849d28e76a89b164c28e48b38dba22ca9d2c5930a35418637a892381a2008c491501783864e926ffc54d0de936fe26286f49b7b36f46e88dbb0322373a6decdbd1b7e064c6ff4dbd832a063c6de493f8fee163a491c63f087122f67328e5690af019c03084071cad21460338061080e37722c9c0cd10a202fca26820f0b260344033806500c6418442b857f084224fc80b944b028e248c45e85f90bf61aec384834aa897019c0318061080e37ca45ec0cd017e083c45e94632896108449f5463819a02fc107806d127e07bc304898e927f019c03084071c2522f645e8609127d5136435944d0b25518632285d0a8bf0be41e0545b87de3d9aa26c48310b550ce0339433081210547ba543380ce01846ee83fd1bb541c6031806128b5399620484152165214642889a38db60d3437548519cca164c428840711731b9c033806500c2108471a88b90c1e182412f82631c4a392ca199429134522e6030806700c622e46f9506180ce018481bc407084239e2428c5930dd6215c20388509fc704ac25c4e65924e164c732806700c23a1420490f28487486c39582430e753e8626d8fa09f6740f413390609f3f096c12e8e4e9ccb215c374492b84c205a47a547fb9bda05746eb45938ff6215c2c986e8924f249c27c850b12dd249e43584f110c9215e06880cd28991fee838859300ca018c49389370ff63f8c8448857069a099445c48578b261fec0318fe3124e24dc06680bf041e40dc0af8065109a42223fdc593124e39943fd893700c601947d980cd017e083c7cf816b109b099442647fb80ca018c7328fb30b26249c838834d24ca1fec27a892b131e090446247fb909a1fec42b4e658b26249c49b816309e221aa49bc06700c601847428dfb09b639e2493c59320e201844b7945f28c23a14493893710ca033405f806103de083c70d492780c601846fd834d10ca249c0b08e650766386aa30c86500da2302a2fc06300ca01848448e3d1f66058c43250718b26517c031806700ca434c8618fc720e2136c37686d90db625cc49382411181517e06880cd0dda513636b857e8f5739740b08dee8b271eaca268592a8b75164a2d8dd900c60184a2ec1591bdd516e031945900c2383aa2cd45902be059479154599e72056c7ca545784961d3c0a654539bee05646f05451803e004c09d544d81a203342bf4e4d82b63f0a2c9c593019a02fc03194530dce5134107834d285a3f7c72688b8a89b164c030944d285a3a0aa26d44d00ce5142a2ac15f2049514ea1690cea8a3057ca27c40f206551360338063081e3f62732c06300c237ec18e8e64a89723140f788bca893397c7e3815b1ed950de32890fc90e31b3ca1a4859a6b21fc2428c0672185164e3d584e710d621ec428885310ae216437586b710ca164c1bc88708b2721ac06680bf06ca0ef40b981e30412164c0c287f310ce1f94901485990ae21ac3d5887b09ce21641be8871a37645f2429c6db0dd5214643587ab10f6139c373885110e2215c429942910de1b2c713d1bb0e0121c643d88710d9e004c010823d28521924437858d0fe2442c37e864b0ca21a8443948718d9e0c6c03380650b1a1fc488586fd0c9617ec43794330ca221ca428c7ab10f621ac373884d09ce389c428943710b20d3442b86cf10e250d637e91bba37620f2438c06700ca192c2fd886f0ca2195c43988710d3a4c5a429c06500c650d2428c86b00ce0194429943710b20d3442b86cf06e6163442887f122161bf432585fb10de194443986470d4150d61bc9434a88f153c0c281b0924724ac0f78922a887508c8b04f2982be0594794501792de07bc49b48b380ce019433385fa8f5750bc273806700c61eac1a688b3285a405c45c840f1fa9405e0318061117237da459c4e70f561b5c06880bf1166124c726c06700ca018400980211c4e08f4a14806d1cea38e42f182631c9a183c17c89a291671b5ca1694428ff7090443747ab8dae034405f88b30f561fec80b84932887510ca22c06700ca103c132907ca887019c03280611cea38e42f19441a85221ba80bc06700ca01840f7806d285a39d4a218e388ff7034405f885900da124c033806500c239d4a208e388f57033405f820f0dae0344033806500c2405c24c87fb0f5621640368e131c1651062f19429127d1feea22886a8f57405c2c987fb0f565102a22c06700ca01840368e131c16510e2f19429131d510603280612882382c13194431c195106136944128870ebc34d837922e922ce45e836d11655106132826d202150fe14982fea87b0e2c1df543b8a9e1bd2a1ccdd704ca3d4aa1bc36d10a550d6187834aa02f01940308e1704ca405aa19c01300422ba41a74e2780ca) (ReplayFast.packedGroup 6 0x18c6f9810901a202fc2fd847f092639d223fd471074e018403380631be60ecc73181c900ca38d41db8e4b056a0c740a687510f4a0e0437b84df01de11fc8f2881d00fe38140cf8dc888ff018403380d1019a116423f8455090239e473989950afa14bc83045fb80ce01840a28e770b52018c6f985fb0212137c101835889bf019403380611c6a018c6f980cd017e495c10382091cf20edc1d985a90396392c7318e75056a03bc18e8459108647920a2c06100ce018c6f9815d10c90086030806709be39d4010841d1ced038e01180130aa20faa010c06100ce137c73a858504e6018c6f981091cae1be40a38159028a384c2d2859f1cf21bd4324845900ca019c0308e35019e02fc0718021056a0b041618e4b27264b1473d40219052019403380611c6a033c02b8021017647443af87a30eee1ee472282830c5618a47398e7b10161e1c702835f1cc520a6067806700c2008404180851c8a39cc315828281c702fc03380610026038c0518dc88f73086c15d91a30c12092a2fdc5110bf51be62c287b90aa2018403384df1cea1bd442d84850c8a21ca2fdc9650bf5137e2c2806100ce018c6f982730242213470981591172167473c84df00c2019c2ce8e7909ce11f437c88770a221ee642f806700c2008c009885b07d60f9473346f980ce019446086050c160f7c4378873084a17dc45987b90f76192c43d910b10521be437f48b980c2019c0318df31cee136427b84eb1cf221dc42f85990dd21ad4267484d80c2019c0318df30b4216a473c84d91ced1616030806704e6395c030806700c637cc06680bf124e39dc28d8593285a39d42c28e13041e0d3445c458582b21624435427384e650b42c2884d0bf525e61fe8e128bf7019c0308405a8f225e47334273909a1614202806700c209cc2fd8e671c2616a44bcc4131ce917ee03084011c2216a4a3c4273a93621342c284050bf6019c030943312f209cc7334923a93e3722139c06100ce104c73a81c10dea033c033806100ae0084a45869d0c7e191c34b89231c960a0c73d8e73056a391423385e104e525e62028585109a50cc2fd81e32936156403380650dea16bca288511293a178c26e897312fa17dc305869712f1527e06880bf28ff51fc24a54518b0a213403094510802376aa19c01f0026168c2a88553026e50caa3cc40728f150ce03094331bc152760318061080237c2a4dc84d0b0a019c03280611c6a1004719484d88362132a42c31d1019479e0af91e700dd3f362d4942c909b103c2c28067109a24de21090d8909b50b40338585081e1014032907500c63f342d4902b02be2132460c6050c1621bc43988518c8a1c7e2dc85d08b0b10142fd8585081e0184011801307d6132406880bf00c6373442884dd1bc2124c288897d0c222302245c71f0915161603380610b0a24dc4b7d4851efd24de49b84048b0f168ca474585a91e008c0098405098a0faa202c5850046007c00984050aa615441f5896f027a161a7bdc6c70dc925be00f8013027a019c030896f1bba10647ba496f881a0ffc6ed4405a85a10122c3c06700c2378c7c084031ef510162c285fb00ce10144b7949b2922161aa4dc0cd017e06ac104496f803e004c2a98551026d16162fd948f2936524403380610ab2018c73a8e771be6161426c85ab12dd526e2078067290552660738261056a1cec8de872b000601baa4bc40b082e399aa4ac4d910c910160338405292a3e0420f8f7ea92b10342048f8c880b019c03084051bb9524ea49840d08124332a49d0c1083e42faa48c06700c2103c8a1548989ba25e4305897c9333106c21190da931f19144cc4587a9061564033806300c2384c73b85871be613644b745fb931e103c2fd4813843620c22fdc813131e019c2fd9482a3a70aec8e945fb931e17ec40994812911523e37a948d81a202fc32284948ee709743b9548b81a202fc24a548980ce108c8795487839248c24c7c81300ce01848a185fb1026263ca40c0bf01a212542cc93dea8ff004c8f494758c8e1bd2a26c25b28394e9636b86e8a44b19c4386498f80c2019c73c840b1d09204e2fd922500ce0184409898f0b3a39e420089371cdd266606780bf060d263e9128813131e01842038401126e39aa4c7c813244a019c0308e75082624dc7334813883648942fd88130b3a514426480670842255620790d8926f1324a28481380ce007c009840f102643722fdd3a512aa103c2fd8593133224dc302898e926f034406680bf00ce01844b789370afe22cc24c914292cb008c00983ea92ab17ec2c9899900ce0184a43895512ca140ca268e770836436a4aad481244a51d42fd806700c2034405f947f0932265473a848512a951fe26393dea8eb019c030947528fe39daa3ad48701a202fc033947f21b61054a3a54878bf6164c4cc9487244951fe2fd859328fd521ea4384f712dd521e06880bf0926008c00983eb0992019c0308e772907108421190eca90317eca405225a44a019ca418f7f00ce0184a42c4211bb9520e91285fb00c2019c6ee8f8301a2033405f84231f0216742c98999093218144c788b30afd48962079224a90321ac03688c4a8ff21ac2878998a44b01846f292250b26249c28d8de2a44b01840318dcd244a3744a3e8de30b3a21446f0547d82c251ee26d8864a44b167c2d084059bc610146f045fb80c2)))) (q (q (ReplayFast.packedGroup 6 0x1d3233fc4730a7a15f22c3c1a127a2062a270c0ff040e083c17f83070aa651d21f0c67f01ae1a02139c27b055104be1648252813f013c04f40cd89de13d427d8d62812b1d348a380c500360fca010c5e72829004e04a80130042018c066840d08063f44204812f1fb903360318061081637e204ac021081e01840098063012a50b406640958b0e004c04a806300c20336a258df680270084207801280af165c37a401384e60084066801300ae05641f043e387fa3a0a1f0c06128f23f342008e1080af033401083e100ae146a1f0c013019a0084030947910ca167426e84011cdd004e3a380cd07c6008413984e10026056c3c383e100c21e8c322948d1c2e146c2cf94891d051e8e0ad8dbf0f0f1e1ca1486e70a311e1e03280610f0e178c71c8fcd1c151e1e4b3812b121d0f8637385110b26137406880bf00ca0184a14849312e6178c71c401387c6033400986e7004250a4a18401389c21d1c06684e7002621aca2083e11055138627080cd0f0e160c28d478789c2160c13981590042015e02b859289c309cc0ac886b04e60564009c0cd09ce008403380650046004c1f5851110ca50c443b84dd09c217dca14864b0dba21ec3c1c7290df91d6610a944c8e8f101c01047178b3a1c5628f85788df306dc0c546298a7a062a2c2c1bd01d646f226bc23d0bad07c606f81f081c712bc35f40cd8042524401084d704e6038c0ad80572902033226fc195031e3afa066c021081a100c872948d0199135e06880bf0926524401043e18fee1652071c27301c600840ae947a81c70f8403084d7004216140308e1900423a041fe84df1cda21ac07185b28b0b04bc2008e6c89af0084a4883e10042135ca1645638fee1ea226bc0610b42015c74243e18042018413981591c325244a4683e087c709cc03083e309ae158c0ad815d1cb9158e26b802100c601846f7840d1f89135e139812107c641c4030802100c6135c6f784091f9a393226bc06107c609cc0ad812120e23f3426b43e380c202541f184d790ae396a1f1c0950042034405f806109260f8c2d485a11cba397c26b886487c7018403180951bde0084707947d10ca397426e859d1cbd04bea4680d1017e124c066c0e30de90256207802080af13744324021819a00840338057012a034405f842107c642fa066c02104e6018c03380571f82056c04a9493218250b42d094952185015e04a802100ce04bc06680570846429202bc0cd0b0a025413980210ac6048403394830df2108c0ad80e701a202fc033806500ae41fc87482b523ba1cac9bd862921e51be6011801322364d1c1f5462983964e8a2b1c06700c6108c7eb40cd84e6008404a8fcd019905e60e58148819b04bc06680bf00ce019402b862902b6042441f86f9076651c4103859f031a108483e90a321de0ad407391dd03961cac3a487590e76052c2b1817910ce061480346f98c52019c0328421288a41f485190d7056a039ca43462980ce018c3144585812a008403389991f9a0512240c18b06c90f8e2d4849287c3034405f929c825f04bc1db898e828b106c49b412f80ce0344097929f290504be1db92c728e10256010827300ce01940a2901f202a0f8c80d8095025e0a8c14f900f04ba02fc00980a100ce034437a88bf0aa6124c4628483206104be05f80130145025603380631f3204240329015024251a401b80570046004c763807f01ba1be42408739012602541428585201e486c10a872d0e2e1d1c1f0812f205612c41f5448180ce3b1c06e8065202a0484a34803709011be60338ec701ba018c7cc810900ca40540909469006e033c05f8fe90e2a40a40e482c1063a4b3c918875104ba1e94807837f074e0bfc14282930df2406238ac0cf017e019c1d8835f2032485437cc06500ce405410d82bb01ba09c43c184818e5e099403743e384e6019c03181451f320424032901502420084a3491dd056a1cac3bf8749259e40a41f184811d8e3fa41af9373203112061398021028a019c1f1818d024251a4032901523ba1ccc38e82b504c2039c05f8013013e0a141b882ea87c7019c0318f9902120484a348065202a4774395872d0e8e1cdc073803700ae04bc258896520560f941f1809509023b1c80c920f201e210438a462988423f520a2c6f90289137e2c184de828b18a40a2802104e6018c0338fd50212059407280370046004c20d944521b201bc1f5872d096249f2314c145004209cc0b280e5017e019c0328063002606340ca818f0df241f47ea8f0d200e06f404f82850c521f2c14a905b2126486c10a82bb245118a603180671faa019483e90a30c52477413092310e56435c3bf835f26e2424a37cc421004118a603382b505820aec84e835f211917ee36384e30fbe4cb20a2c0d1017e0514249447f84ba413a0a2c02104e611fc0a2816501a202fc423855328fd11fe010827302ca048496e847f108d1616009926e88ff03340c6801f00ce09cc0a28fe90316152ca474145831a02fc00980a08043019c030827300c6395c6f981090042051473b847f1c2605640de814b237e1dac2c285fb1cea168c31480df124518a62d1858300c2019c0318df3037a05640f98195124517ee2c1806100ce018c6f981bd021205640a591bf0ed602fc00980ed03e606340ca80a11b91137e2c494628903020c10d871688ff019c03081451cee) (ReplayFast.packedGroup 6 0x28230cd10b0d86127c2af871b28ce186484854a385f20aa4155804d014250c607b86a690b70c3c1b1837923ee2b3a0ccc19906da2b0a0ccc4ff06da2b1436186e51042442c42d8aaf06fa066242dc30f06c60de40ccd1f7156d065e299943b06e2216c1ba84ff084e31a462b81971882441441183e503313d165698d7b86da2aea47bc37518bd216e1ba8c66832f0c3c1b18379032d14cea1d94a11af614cca4f8acd111a4feca02844f04de109c7a2885b155e2aec47b8abc9e8b0dd4227940504de109c1b8943118be310447bc5b709fe23da6bdc2791e8a35ec14985d307b634e421c922988d21a7a7a2d4a328ca00b4149930308713cde79b8f4503223a9242dc85b06da2b5242dc5b70d8a216c91454a38b72174c2e8823b079a44e421c54a18a961bd2981c4692605527e1c586f50e1e14dca4ec6b72291526e234843883331eb43e781989af71a9c3508469249514ce36b91dd0dea1c2c1ad85331af5113e1cd86df0e1d066625c8199089d5256187936ca9270f4c2388438a9231af41b2548f83164a62475c8eb0e1d5236187839906c5522e1b4836303b2062aa44c37511293ace040807f1d6614b2a43c12d26253ace9da85e71d65520e0469103099a133c1e69415826200c29fdd41527f5520606a83a4939f07ac4e7547f821e04d2a3ec7e5266151ee1b68d1890b713fc42d5479861a0c62068c02301a151c61b68d2a90b7216c3115469997e4f1c65654638d9e0df437f5451805a006c09d40d181a210faa26c39b0dbe1c4a937c5b70d9649baa25c6dd0bf951161ed9441879a17426b6cc7f1ada3212a19c6c309fe4bec9b95431957a0dc4630542d83ae04540c5516d8b6e45b2a0fc6af0969506687f917126a948161c59204a82b0dd41b68adaa7f72b0c1b88c66a7eb05cc9ecc38528354f461ba8b0ca7930dd45854d6d9ada322a9e3cca32126330a9d5c5b922b94e8e0b983790fba0c2c1b2539f8d96194437e539793464e5a6b6cc87212632026b3cd671ad94e5e12885f6a727040c183515d8db217ca446d15d11192b461ba8ad09acf19446b34ad186da2b428b9c14722e535a632786571ad1354e2ae855f1aa54dee096812b13a94dce25093f489c712cc27183fd0b194dc627e84eb191d4d9636b92b4a6b712843da917109654cde2b28d7e938704b409589c29b3f36ac2ae8d9ea65b442c803532ba72e3972992c7e30fe14c1e0e783bea60711d435152e589fe12e296ac2f7055d49be93786249ad719346b546258b6e195c31252d38442175a967cac106e23192963ccbd23ee324a962d3390c9e201441d86fe91ef23dc882419798be2ac462d9307032e4d4a94ec23b0bad49f6586812d1ae549be3ee8802a4af073c06c522986ea0db45694acda4520dd41b68acca4532ad41b88c58911b2afc1b88c62910b2234442521f8d8e4bd290ac1ef137d483e16986a0a40b1c4438786dd1081479e1aa83bca3bb1b5c38751c5839e08328b1c80527e522361ba836d111945761b6837515ad450e169868491ef4c0c3114885910a0dc447b50e981ca479a41ac0df25a503860708834a1cb03bc9b2458b80ba162a86bc6cd26b51ece0e587b28b0f073c2c342738c8609ca852c2c9283d427620794789333103c4cc50938c9e4fea405c1c7101541c6165939ea0c3127c9e3502983aa4eaa80dc03d25c9265615e8270904f03ac413481f88ba207a40dc2bf1035205e02f88169247153c4ca48658a9a248a114c22910c90f1622a83c48cff076c33f462983b618a280cc1152831401e1be917c9fdf078490f4fd18c8a4c5a7e6c0fb00e93f0632093369f67076c96a4ecd8c5e458a315c62b053a25ce4b98e4d01453afe21d8439094a0f3426949a7887610e41ec89a69c9b006400d8e058506035c21c4dbf8de61c2c38886b506be150a4cac1850a89263e3798987830a25f62a186bd06d125ce06180c5050600bc21c47c98f9225cc435497788f60b4c06c497386e6192432288ec92cf121c2c647c98f9221aa4b2c35f077d1f261b987c9100d23761b6837311b924de042897721fe261a475c6b706c523061ba88a2900f192432088ea8f9323041b987c90c92021403f808311e64cac99c47c986da23041b980850106192446e838b12ca1f24403893727b218823e4c559010202143e487eb262214a4472856b11c5259638789378dba1b5c29685ff11dd249e1019400924706143d449158dd617d42f982d5065611dc3b485d5121f087c12848c18c922302462c37311d923061b988de917f0c3c1a148b982564f22435c86b0c8a246243dc4cd10e71ad4374486b90e6192443588d890ef1b7497948738c822452435c86b116a183448e486f87224f4a435c08500fe21ac43788070f924c9447e486f810a020c31093f32672192c29689210db24bca435c36f11f1219e164825690cb0c9c12a485f843e095242dd3030dc9215e35d85f8909b16ec32085d2908f06f40af9472814b03dc0524843850e4712420c47505a618c434142df84360b7a09ec051027920fe1ba8377177d137e26f8ecd1fdd20a62a884ce903b1b842dc85f28e8f1d1c8a147cb81f60c1a3dcc3690526452a3a3c40f290503c601a8746808703c402147a9894a150a3d1c6bf238e10b62e28030878b0f14220842c8f0f089c8ae474781ba4814037447f9f66098423f468181f2)) (q (ReplayFast.packedGroup 6 0x532ca6394ccaa371ad425e86e8aa0f0e141878f4ca82b155435c85bf0b7a505426954c7a9aa54041b98c2717da10a4a8d46a98c9e10a488986a90c3a09bc1bc86ad06ce05cc88854a58ba252942ec54b9862e1afaa5ac5f90bea520e23c83f281a3023406884730cfe15f48f7c0d303c2459a26bc5b9298d034626b8197084e155443291452a3a0dcc068843b087a0354234847507b20f6c1e693ab09a6539c0a791ef187a308460a94b517ee156c2438fdea3df30bc6049507183130be2ae909327c630ba068c3732a3a21940688555084e548461f8c2123de52e45e886c9087a00bc00d948309ce1b9441187e521fe3052a90c3732a3a219426b81972a42307ca91c60b1839548643280d10aaa109c8498c3b0d8610f4017801b2906139c37288230fca43fc608551fa1260db45f0551d90ca135c0cb842706e6305c6138c2b2a37302ca8cc4a30aca4d8429255178aca1bf2a8ac225047952e69ae843b297210f2a87c37306da2f6aa63d3ab0bf211d416b86848d53193c30e86a90dfd4e5e09081e303612f56187839b06c92aa6187839b06c5135e55481972a2a135a2f2c3db0ba1135e26b85e50c33153c30c89868bcb065c26b8427228a53549cb843b087a035c2348475005e0a0c47b935d2a2e531c5ea94db090e0dcc60d8c37179612842ae937327560c3436790ef21fa1f9c61685e50fb94e5e26b94d5084e0dcc6008c1b286630e226bd50f09ad1e8e01883150f4522fe9ae8385117d135e0cb84d7272d52be3f387c322c150de1e6843ca72f4514a6a843b087a035c2348475005e5454a57951706e623dc5f88c3718724e5c243855d286e30b2a8bc3731869545667988f6a95f0dcc60d52058f861f9a679d205295d303e36186c919e5135ea6a842711ee10ec21e80d7005e006c1ec83db079a0a0c9ae84d70de61334273837318362f2c36486e510461f9487f8c0eaa27438c87784031d0523de1b688f6aa23192c350550f90ca2aa2a86c3731831542e1b98c22a35346a421c550985921a82a83c55f27c5319ea628c66aa0b1b842e286be96130dd458455038aca15746c155018aaa4f7a0cbd501032e10f41e683db0c8e1742a80c1970a6610f2a7fc78706c553f61b4836505a20a0aa7dc6f50c8e0a0aa7cc6e510460dcc3f28bdb17b243fc5eb54f789061632a7ad06d04c2396a86cc41d082e102c86c54f38d760d8aa78c83f158553be1ba8e4c832f065ca76c54d27bd53ae187839706c54e863238dfe8a67191429951a988d211d4a744bdf8cae2f7c8d493a0a9d3191434f54e7861e1b6c35f52d3a5a60a0aa70cc7f19163204a708c82a9cb0dcc60254e386e62feaa70c55d27c5537e187836aa7c72f7c8d494d0a4534f8c5dd5091893e35f242dd22910b64242914c36d06ea48a20cbc645032d2aa61b983751551537628c85aaa9b70dcc5f854d9825612d2969c5bf25a5535e3038b3a9e8b1bf47a2858ca9ab0dcc61254c786e630e2312c373186d0c2e25085b70cae1b2c5ef8625100620dc3ee830b0dfd523e1b694c695470dcc55146258b6e12843f2880110321ed4a478624a9a720f4a6854c3a986317aa68c6570d961bf20cbc197087a0f6c98d47c5a5ea1f1422454cf86e6307aa66c373182d532e1b98c2aa9930dcc61054c786e62f8aa62c36f177d530e1b78bb6a98331741b78bb497cb0db41b98be497832f041b78c6886170de41858362a97f0db469254bd8a0e2842a5dc36d1a4d52e606b802f0505523e137948ea96f006c89354b597a230540a38a02a967049c50d548f82e60c2c1b450a58316523c1b34dbf97620ddc55a49a781f642920cbc645032d263e379898f134e11d46df54b186de319aa57c38b11d552b6187935d070a1b6c1a68787068552ae1b78c56a953157c37e54a78f0e4d72909c187073e150c35a870e8e370c34369871aa417482c35347dfa4261a9a271c7f70fbe1f54366849f0abe138aa52c6bb2295528e2da82330ba5527e28a86e88a7f14fc35f543181a6081a9f2cc3706e632ea9f1c36f18c522fe3c388bea6cb1b5c385522986e62a72848ca9b06de2ac27a2c47d0c961a7a726c3731559261e2a7898685cb0f641724197832e14cc702c43908ea48a2299c02f003614ca5efc5b70cae1872559c10305fd216e1b8885a8c331864726897315652f561b98c00975b0dcc5504ad386da2b1e1b98bd4956706149f148f786e62f7a42dc37717591866015802d1c0914ce1ed83cd09ad066602680a0832f0234a1d85332122065c37a853706ce0da435d830f033218649b284390046211406c94310555186684894a30749066606a94410871065e0cb943b0a66528c5664197a876065ca4f888d2876065ca50949f089e50140cc861915b62ac45698ad5158e13fc2db86c5061a1b944118819093e2b3a30cc533287642440cb88eb073e52840cc949f089e023437a83510a6e0da435b92b50872008c1e6884501b20aac07b836d15764f945594199832e14cca4f844f280a50ec84883710dea095c29b83690d6e4ad421c83cd06ea0d4462b8c6118822cb412083e520d1065e0cb943b0a66528c0cc94a11e890666a508371032e50ec29994a311ed065ea1d853329462234299943b2946160c0cb819915ba2b6c55886c309fe1b94410910b10b62b1c1a8830d0c322b3a848c0c301ae0bcc21c82ab0036) (q (ReplayFast.packedGroup 6 0x4b1caa0860d16762cd45978b4108524fe2963d469258e0de41b1920d0ba94f1e28684f314190f762aa84d30d7a0f74a948173278d54a6a7e81b1036a00640ff80a2a78f033ca8083dd0aaa135426986b9093a139c2e885d5278e51a466484e72a82183459d8b35165e50d459954699936323c6388ca9195e32acaa184290aca4d829e3c82310561f943fb9543258e4f1ca348379090e54a42ca81e3036d550e64d8c71222232a2a34cc7528d231ba1eec55509a61af4a8080cf2a7e05cc1ee849d01a2208caa0860d166644244ec5541992a442450b553f99960d940e981b0aa730b1ca9ac0f506054b1e410910b10461f949639469191a47dc6525469a406444463653c7992a480c6504cc9997e32ec6518c7908524f1a631c60b0c222cf260ac60b19550f7665d8ca318f210a4a3440d18fca03441b78c6318ae444462e40d197762ebc8888bb4819f155406883dd019e129443281850ae62c8c2a340cf87ba0fa41f3855501a24f7c60a86d70dea172c9d2951b0d7e13244a9831711ce332489c9387225e033c9b24c15aa6a0f741f3843d0aaa03449ef8c150a120dcca9c553d86ca0d9c0458a5eaa73280427a8c12982b445c28d8491182a18941b99538aa771564a4e5539983e2fd4a9c8c3a982b0dcc3058c14aa7310a424390f4982b2fcc6088c1d0ab63052a9ac55527be54d2a9bc08901160d9a067c0cf28521a0aa9ac87b2a670dcc3058c26aa4b11ec89754f981ea08baa0ac0bd018e083c8d8538794be00c40c094fca22f2f540c09116a587143c27b8a5aa22f2f5488b817d02a13d3606285789993239c0db81b1045e060405f803094bf0c5418b803091cf022496143dd8aaa03449ef88e707ba12944318865030a15cc2ba84cd0ab2151c5ea8439292600bca7e86b722de25cc7f78a5f09224eac1b6837311ee2f4c5f08bd717ba121c1f7864d21e1297e2738bd527be0db452f948f198b1b9436486c71991297e41587f706e616345e9848717c125ce8b38367018625cc10781b287bb297c2ac8cc5226a164c7a689532a4a155426981330262032c2398477227250541ee4f4d8aaa03446628a5f226a3d3435c911503c20e2c2bc9387018a12fc10781b70146333602685d4998b333452f80d11e9a239c2aa93df09a633141c594f92a630d9c1b2808b0d6e45baa7cc17d033a15e41df8ccf81ae03141814ccd94be03447a688e70aaa4f7c88a838b06da3334a474a5f81a2239c2aa93df199e133427394f90dae34cc52f54f98aaa03449ef8ccf1e9a239ca7c949d198b1334273836d19895276a4e8d32aa5f0d74387552d87160ef2a7cc36d0aaa333c269819d099a139c0688f4d11ce4f7c66294c78716479a662ccc5291d333e0688f4d11ce15549ef86b51a66333c9c384e714bf0db41b988f717b22f4c5f0943517ad28fe52f8429147d333e06886b51a66523c0688f4d0d6a34cc2aa93df11ce0db4666ccc509e614345184ccb836206d4079820e998b331436494c6998b332c6628cc9199e50d466654c786e623dca7c8bd908522f4aa1ac48908521e8a7a6c30f07361b7c5ea836302fa50d4141822d1e9a113aa1ac39b061e0d8c06b82d30af25132473c55501a250d44734c0b8c964eaa473cc0b11ce531aa95c2c70505239e06883732a1e239c614838b22ea11eca7f8578aa4b44bc2bc91b129ff076c8f754c7981603441b9950f185252e636b8d32981703442aa8c0b286b12944318865030a15cc2a38439005e53f435b950f22df0e2c8b383671d9b0b4c3864c0b9d9a1564a6a8373182e2fb44fc8c0b0852128c884916f0a49445e187839b0dbe53fc1a551158d7a1ad41b281db222715e487ec47b0e193d3625486bd0d6a0e6c5ea836303b61e1c7a64ecd81a253541b9950f182e2fb44fc8c0b071644244758711104609bc3258801222535061b18ecd0d7d34ce1c5870e81a315540688c2f894a218c43281850a8e11cc8f7857e90e3193c4384c2d8c9e121c6164c15979a2fa64ff91170906455a591c3cd0871280e327946681a315dc06849fd86e630ea4a9c3150b7e1afa4a7c429212521ee1b98c2881a30344a6394c910f60dcc60a84f5140521eea808373187230f45fb8487085230543d1c55b28fa43fa068c87b298e03444fe8b232a0212445f487a309060db41b98bd9183e3074a56864f178e3024367855f22291e8e1f483e71a8234fc4a789530c9e1224699855f09e243f487c83e1097a16e436c94b90f452fa62ae8373185e424c327842909122fa4366911589e250d2591d5011645432e3058bf290f727f4a63855521960db41b98c1b17b2307ca5693df178e302460e86cf17d6157c32786fd090e20f43fb858d09ce21ea865c9fd298e03442ae950106da0dcc5918c2f0c9e424c2148bf517a652b45f48bc30d9a128c37e88390f8645844f94c2f8aba2fcc214952a96470dcc61a860f164527f606894c72a0227f41b98c1b183a2fac32784871812157c2798c2da376519a4fec6c30aba0db41b989fd185a30bc327909328ce10a441c8825222a27ca617c3730aba2fcc2148c2f2a4a481c865552b8922547e24190f6985b2f4c214951e93fb0dcc2ae88f7186a2fc424385ff185a54945e589fd0a1a455c88b5529809a028c184952783fe0efaa92d3d926ba1b840be81810f0e541aa90c3731839547621493e2a98f) (ReplayFast.packedGroup 6 0x158430b87c506e607c460f8c3717ea32de250842909fa2f2e1f28483228907c61b6837309fe2f2c5f58bc70d920f9424186e5104620ac3d687cf0fee1144972858d0b2a00f409581c103e12f2e27f836d06e6128465b872509422f2c8abc3e5090610a48a2c4b30892432e3e387d2996f2f0c5e98bf1061a1b241c586e5104620642db8bef0f3e432a3e2c37318522fb45e48c170a061c961f286c90e49185e067916f06e630045fd8be7180a10a428484830f462fe22b0c0cf031a45148ab83730ac2307c61b8bf52a9230fa2b0c36d06e613fc30b8bc717d6308436483e509061b94411882b0f5a1f3c3fb845125ca16342ca803d025615840f8461789fe0dcc30b8cb717a230e436483e5090610a43e24cb789fe1b0c2ae8cb68c2f128427f837317862fdc5f8830d0d9250cc2ae92f50dca20e441186fd0c2e20628abc0cf228a0dcc6148bed1856305c361850307ca1c9639291d8a28b45bca718373180e2f9c60286c30aba142465bc4831867455c37240d19866033c6c18cb717aa05cc0be81812a96113caa88559228a4beca6084a101a21fcc2c68489199145166358c7f190a547c6404cb7819e30cc6c1830f228a4bec65b8c791986328c65d954988520f94241937327eb4c542244cb7996e184459a4cb7996e1f9c9fa817327b22f0491494ab2a8f10a49b94cb7904a1f448ec83df0dca318c36186c510a232da9fad3b70f6a31ec2148cbca5f731c464d8ca908520f949ad93f5298545160678c6b191631fc6428c81085215742418d6d25f64512619cc332a8e2f540be81812aa2523aaa3c0cf29ca523c9ec817312e621ec1b98c3f183e30dc5fa855d2a3d54660d881b501e6028a97dc1730c8a5522619d5192a8e033c9ec817d030255440b9935d061e554c1b98c330c8a548c97d860b187930ce1b995570186035c16382d309261a8c99e936b2a464bec3028c32a5f713fc97d5557a5a60a0caaac019005e0faa97dc6c325f5554e9ec81730a060dcc5f68c172a9e3092aa3d51927b205f40c095472aa34d743c386df2a0d551e067951927b205cc8b7837318022fec6038be70aba10a4241850922895466aa38bd502e654641b9836d2a1e23dc5e98bd909fe553e214954d87ca4d6aaa5c39b089e4f4c3368578aa9344548a585d2a6d716e49b55547aa322f941b9836d2a1e23dc5e98bd9085250ca97dd2fb276f12849db53258c0a4c92a8cc0cf15a525ce2828972a70f523c63353258c222dd28f7cad31fa935966b2850d14ad45be1b98bfca22f0c541b151158d7616fca7e50f58a12341a7edc13b2a7d3f565d8836f18b1360e66d8cad09fa322266dc5090a063202617c50319b525ce53a84fd14a9242e06391ee91cf022400e953c8eab297c1b144d789ae13f428480cd94aa03346ac44d78eaa140c26b47559aaa13dc6b144d789d6360a0b6cfc520de397484d9023290a42c20a7c1510681033e2aa816d27be053c1f3875507d2033c26b86d729fe1bd42e593a52a36539c2738953185e242a26bc14f0aaa05b49ef84910eaa0fa41f380cf0aee546426b95450912164c78c90f9097a1324473938712a61b9c867490b921a242c9c3416d829e15543aa93df09220f9c21e80cf12e6146c0b69547091243d47ea8cbb18f210a46514fd58c16551a4b9cc1519591d562aa84a510ca06142a3847316450f7665e855d193d05b62849324829f0f7488a855527be124488b86d7019e3f6c252886310ca06142ba84cd09a615642a3916f029e139c0908427292625cc38493ab2a963324aa484870b1a1fcc3fa87ad10021d543fc844d011e06cc0f1954d2a9e05b40a38c9327e632420b6c16d08063f52aa7ca1527e6284aaa6cc4f27e63132aa4cc6d1412310c6398489028e5522aa5c491191e31c46558c4b1422329c0a384852a930fbc7ea4fdb87ba155488a911727be033caa08fdb29fe3c6461754ff8dae0e2c699917508f615e406394fe985f551ca55848721ee53042ad87a30b1a10a43fa87c3185d551e64a8c77194232e421484830f4551f6901855b28f9547e214848322893f6e24885551936323c6388ca91956312c5088429028e12147ed951f02a604c42695541887654ee239847526c9547e25384a9087a054c7ed51158aaa445425293c6a58f0dbc5d551158aaa033c9639115278d30be6498a15189e30bca8ec4a322c152aea558baea86b05cca9d52c7a58e32b4992cc9709ea286288ac55507ba4f7c0679115264a530a30fc5b70c9a187a992d3251976328c65f8c79286a325a992c60b1991445635a838b222a34ca8a2c58d264a14a287bcbb306de316a617cc9f0ab6324a1eec555185e0f72854c4730afd3c6628584f114190f761ee80cf0aaa4f7ca8c95450aee1244aa084d30266135c24490e30802106c8778e832246464489380fb21ee3c648548445051e2eba26bd5452a3a547c36c914509ad5506aa284a7087a547c3079540aa3f31dc6508cb90852547aaa2d543194a156c64c551d992a31dc6508cb9198232cc2ad951caa87157c2ae8c8caa832cd45978b41129e2ceaa8ccc9b191e31c46548caf195651a6214951887bb15541ee86bd278d0f762aa83dd278d4fe6596836f16210f7635c83dd0baa05cc8a553c78a361332963d3c7142213ec6474cc9977a0dbc63243dd87ba1af435c849d019e540409994691992))))) (q (q (q (ReplayFast.packedGroup 6 0x18642c8854f0dea061448580cf0afe032c06b80c508e6459c9fb854707661ad428a86ec931f153c9ef818517aa4cc437a898f0ab230641b78bab175e2ef45d98487093e16343fa87c322c227ba60ccc5718ca310462d8487093e16343fa87c322c2281a4c7c54f030a263c2a24c0fa21a1b92600c6c725f92f9e06a849283e3162422640d1819e0344185859117ce3204a618a110a0a07c25f3d4ff24523f545f394c0922b16e448a4be7996e52aa5f2c5790e212f0e08c81529407510c2c6487181aa125a41cd20521fd1aa63f9883717cd0f76239843a81a303441ee86a9061652aa1eec6a90616033c1ee47c589d6141452d450b89e2142c524472389fa4ccc8a943dda98653041ee8fd48d530c2c06787c5195e31c46408c9b07ca4dc4654842923b24d6c3e987cd02e6201488587e30e461aa465547c593461f1463d8c4318de31ac63a855d09fa20e463b848910e120e62ae8c7518d61c8c5f2817318e620e49db47c58f8a0f7464284291ada2f94a7043dd89fa0f723e2cca518fe0f9424184fd191a550c8bd91528bfb1454378430b819e17f418581850a9e18643e294fd2a52208600c802b02751f162a7818514050c2e41085fd29fe2f0c067830b06e61f1460d8c011872301e2ae8bfb87ca120c27e8beba2f647623e2cbc3019e208418583730f8a301c5fd855d0852424c9f18c0317ca2ffa3e2ccb706e630841f287c502e62c74391860f18391f161b984fd13ee2c7409584b90f9a1f8c3e2860917ca30625f3c6cd0abe3d125e1c0cf104217f41858bc30dae4e949988d3309ce05cc2ac837317ce2fac4f984a1272204ac8bf4bc3a9b62f0c1b98bf797e6183c58b4bc38e4605cc5f289a306e62f9c5e18bf717d64edc25086cf061a45b45f74be58c8a1b644288c0f28c917f62c880cf0bfa2f7628a93a497a754640dac04f03692b4e251855b22c117f60678ad30a9e061430c911512161ca44c886bd062e151c239843900360f342fe95188e5306142c8854f019e4454187872929cd2b4e1858591019e0dcc1b68be515a623dc5ec855d17a610a49b9909327c61f9c5f08bdd0fa2499442884e707be4762611c4870d29305e3279462981f015499e951497e301545f6d19507d52fa63c38bcd86560d8a5e0c99114071af418b854708e610e400d813b2a3126461b4899106c920e63f594d28f8b4edc60e860f16390c2e2c880cf0616543c9988173030a4e94273837317da30945fe954f182d1ca625694fd00323f6a2fed37f0ba90c2ea6585910bfa543c39194ad222a033ca6a837317da2ff46138bc9061a1b3c1858c170a9e18642ac8bcd106e20e43ca87cf0e52308c36c86e909ce27e409584b906320f7c3e247298b6e4f8c3ee84270e510c2e25084290616308c36c86e909ce27e409584b50fa61f34402910b0fc61aa243dd3ef106d1ca624e85468e47445432294a50ba6015493845fd8b22033c0b981852a1e52b4a6a916f06e62fb46158c17179210a4250830d0f6a0c2c3f38c230fa21b6437484e729b227e22c8c0d1030a20842c88bbf0bfa4cc4a5845fd81a2061406792fb1042164465f8cad18f2121c65d8bbf1986186432785590bfa4f646298bcd10761c8c34a82e1167d17f64108c670b23033c068818525f6208488a854f10f616449988fd509fe17f42ac8cc92956121c2c690f70fe6127c3e784b5096604841ef9519199a06d22fec1850a9e150c2a286bd131e4b922c8c87b019e03440c292fb1042153c30c85590b224f645e084ff0bfa2fa43948c7b18aa121c3648c328e531b0c3948a0297d34f6463a8c0f277117f60c291150a9e330436187291972462ca68946706f217f46594bc1990e183459845918ab21bd45f481e3178248a4a558cc9090e16445014be992164fdc5e8c0c50afd21ee0678821190252f4068818517a24cc443d8839104a20849ec910518952f4641094c290f7033c06892fb104232ac654861922ae32ba410c0cf01a24bec0c2926f27b24cc430c8559104221ec1b98c05186e2fd461f8c3b179e121c5e6883d0fee16342748c12979b193c36786fc8bfb0d9c1b2864b0f0e1af435b85fd2926151a410c0cf01a2061493793310c3215649ec92fb26aa0dcc9cb84ff17e22f345e886c90dca2084415910b0fee280c2c6848717ed2f465e18c2d17a12f365e68be917e52fc66078c3517e24ee62438c32a72f300c3068b18a6ab034497d9532a6630e2ca98526fa4de523a97dc54f27bd4bd62398438a5cb0da41b282d12aad49be06881850a9e033c9ef950f15a613fc1b6837317a62f845eb84870d8e1b9497a88230fea1f3c2ca939726a945c61f291528c3306142a786190a89455e2ac8a02912f04ac44b514585ae09425e5c2212a551f1611985d48e4b16e42ea430b89420c2c137926e8c2f1914a3245618c8a17620f8cc71193632a41f284a1085247648b887a281a307c40678d8301a2158430b8c791912328c65d84a122ad185e0f880cf01a215846c186170e4a31bc62483e5220a208c3e7915319191c9639284a107ca2f2c8ec84290faa4ee462743dd89420f942418bcb23b210a43e783dd26611c963928c428f471494a1a852a8e4b182c63b93bb23b20f7c428860518e5185e0f880cf01a215846c18c6b18fe120c64284290f4631f22b0cd8318e2312c6568c810e4a326a0f8c0d1031a) (ReplayFast.packedGroup 6 0x51746ec508f96620f94597508b8c8a4e42825c65f0c6d411e044808b06d13b7e8458edf208d3bd604694f89dd307841b24ed79dae423c77a828b20a13b5e76b8287051a3ba276bced70512412aaa9c5452aa311b42bf554fa26e17daaa5c6110c0a2e7a9f7c18327dd55262bf8544aa1f035ca875533858e0b3431b53b7a76e4f7a5f8c64510a22fc4a324be781822f9aa98d499295e1a82a94d4af2931530e2dd85d329fe530a9edc64527b546ce06991b2a54b52bc95253b78a9e154c0678fd1276e48342dd864529fd547e32285d2aa1f031417f514d8c8a4e44322914d0de91866a8f8a7484471aec1118618a29b543c0ff8645229a0be4a4c551f94fa29ac52a9519996e291a43dc30d10f54bae01592eaaa1f453417c945f077e0e141aa514d819e16ec2a7914d0c8a4edc90694ff80aa1742a7cc3cd0061538e1e69303086d4c5e00980d8a29b19140d6914d262e033a9ddce191e86378c0af8f2a829704240a553b78b76191431b863b0cc614cc21b514d85f20aba70ccd831bf205947ce4d8382b2056c70c41ad9b06191437a81ad276e517c1e094f922994ede6c186450dea069c9ec8354a6571a8424694daa4f30f6421b4d83aa02360a617c347068607740a845098a1230ba6c1c6452722360c93c531d87ca114293cd31d229a026c3229391265649e428e919106b24eea995d31d0c8a4e4428e919106b24caa8a6c6452722033c2dd85d7009a08f49db914ca3f703048fd54e185aa094a854d0a90a8d536e16c8688a02f137480b5435880239da888c54f095a060c8889139a5ea151a888c54f286a150c21c81832271424688890911abd05fe0bf8542a63b1914960931ca8531adca148a5ea9b304c40c0953ea9ab197c7e0531d8c8a4e44a6a80cf263a013ca6154d5809e0fac3229391013616f42e9829f2933526435354b189ae52c2a55c6e129821afaa15d4ab1c4650ac81d52c38a124b0aa69c1190d7d534620384211cad532e1ac948ea98716ec31d920d0ba5530618894c0a95f030c062868897f32fe406654aba95e52aaa60c313006152f62368492a0cb1a243524e519c9613746f64e3d9ca241941368e3c9ca3098c1328e50a9770b5c1295499892611bc3504c0f8d86303a3c1c6c30f05510602e94989afb52ec6574d53a882332a621c55f1af925ce6a98c4290670d64419906f20aa097472e40cd92e60332a58d0cd2182102472e54af84ce096c7184ba98db60d3a419cba916fa2e7c5c88b4113da04ac36288329a37346c6924d77967e35961b68b5c8a0735dc2818d649b0743d41b68d82a86739740788efea1eb43d468784fd1a4943d628190f49aef35dc27e8dae9a37346ca194d5b941e15945064c439aaa15946ad4a65988629942b28a5a8a1713f42854a6d94da298e2ad8a62a957417ca158e48a94b014c09d4d1b9a3615746924d5189063542088c11102261afaa47c3130685510e0ea857e9ab3356482f82651c9151060ea81b0a86b153c2a054339a02346c5fd8d0ea8330fbc8614da7972e09046d353f7813606ca9f7c4ad0a854fb61ac814ea7870db45ad4d5984c609b4718497d8b76190c13d86371ab24f0c0c2854f12fa0d9c16c870903c24a629e1c5bb0c8609ec31b863b08ea510421b487b90f61bfa68ecd1d06da32929ddd0c12172100c72e53b982fa069c06c82cd05553566321943b04f616ec321863b0c6e11d46ac808d086e008c94a836702fa036417882ab276f069c37a5295870e4a529cbc6432723154c37a4d5981360bdc1554923a612248c5ecc4ab08712ece5d98bd894c335642828a60a6e7140c2878a4897f3140c27b8bf89ab3356427c8a5494c313ac53052058daa128c214856522be48142924cf78d861b2467b5371830a151a9aac69109154cce06180c107494bf61e583f6a2bf15948af52fb803204ec96e4c6f85960e925f0cc6f17c1457e251915ea5cb1adc938c34f0dd549be1ae890aa4531b3427286fca4470dcc5924c2b894630aa8ffc6cd0aca128c8ff86fca3f703142c05195873e05f41b2518b8ade1c42888c4a109463562766c39d1d9a0d8a7a8cf51222145fe1be8d46a2f71ae425394b4885b170c216516f86e62c7a8b6c18506c9459e3668147200e13968fd84e4962b0db41b98b14983f459c60f4c0189e630028b3c3731945455e33394050d424a4c34f511586e63202886c373182533164118cc498571b540a38c2aa20b1b5418686b0a1ef549c06c4c2b9856149a7edc4a30aca149a6a3c6cd094615948ff87009a6b34d42b28d469fab477461685789e8b543ca614d6d869e50ba683c36d1a0d333618686d50fb9332627a93b121fd1aae355852698e7056c7dd4c6f86da33225f0cbe118c9319e1b98c5c90b31b3432788590b1d310e2ae855f14b12f861b98be0987303e40db4c2da2ea11ec8ee4c2ba40a1392613c4730af130963da8c219ea2187260dc0672445306601784ae978315540c293c2889310a42244bb386da2ed22c3c587077d23de47b9228975f128c2ad94af24052eae95e83fa931f1214224490b836206cc025813a8e530b5c91346198ba2164602a823c861710a4a0c40d1893e4fb2067c61901a20c2c0678591030a4cc47ea461981a2164430c80d10616061499894c28c330344185859109fa263a2c8c1850a9e033c30c890b0b221ca45e04591819e)) (q (ReplayFast.packedGroup 6 0xd8435f55fd8de61a7a502ca052bf7288409689c0abf314f489755f7830a4f6287bd56721ed57d62348494abe7080c2d655f184f64d72af7c221268914366b0850d149d57b627f850714dd2bb6576812b158557aea19869e94db03dc2d94a49941a271c0968a4894cb29945368a768f0303bc3c055e98b8218daaf2c63f0cc25792af3c6452bcb53a4aea86a0abc707540e7949cabc30d847d98d40abbf0e8c0a855dd84f20da2aedc2d50656489aaecc6490ba524568ba891526c9555e33386452aae1a7aa19c47b28653ba60ed8ee8abaf016402d805f1be507d62c481f4a43356dc1339218abab4d94949917489cb1b342728700aba7127c36691f70abe13a427255d18a96154c0c555cf809a47a2ae6c053099945ae8a8849f22d5572e25189028a7f14fc1b446298c8609ec1b383630d76046c314863aa09717048254113821e044c2a155c98aaa134a93fc08b05a651ba875c3e10d0611ec387508388d60fe2355c55d22161f8c35586fca0f70e543874fe78b5604042d64ec59d8a41ec2ef90829d8b178c2f090ea9d6f3adc0c9818f1d893ade75b81951fcd3cbe7978e9a9e871a1493f86869e6b3a8479a81911e853cb679681911e753cbe79e81911e5d4f9e9f380d8ab6f00e4adb55b58b5a16cc23695b5077d1eae3d5816b02be3f12ae3d2eb02691de61308778ab8b095c12983330455570e0158134ab8316ec3209533248556fe0868150ab7b173c37a55bb8aa216740ef84cf09520542adcc51f0315486690c82eaab6f099c03755b5a546040c24a55b38182035424a55b188d22c8aad7d23926ba0d52ad6c1df02a9467e02a83e70061439604180811d691e0615c919f21c9085e10b82870f0156ae0ac8e94ab53464c2d955a7808e08f457ec6490ba12b5657e89cd03de2b52ad2ca11141a157c50d55a3844e0b3c12855a181f60b241834ccb9996567e0e881b0808b011409d559d81f2083aacdc00b001e20c2693c26b1ba92c162af8acf959e07bc0f589c6959f28c40f48ace95bb2c146938a3d03d22b72582d59b160a079c53b559b83de07ac4ea5599859a48ac89255838c82560a32ec4670cb9565e2a5856b0a8556560868152ab270b5c12b559183ba0552ac6c5430a8e11cc1e692952a792fde2ad858e97df2c5c5f7861117e92fbe58b8bf70c12183c5f78bf117e52fde5fb8b170c1249945f74bf7ab1a2fdc5f7558f849a08f25fbcbf70c8a1bd42628850ab1b182458b558b824e12e2ac4c6b90a86151c1ed92f4a6074c0c3318634ab0f0d9c1df81cf28dd4d1602a8ef4a2fb13b49a2406380c654f408a80308e431b3c390917c84ff09fc13b80cea383073c044810123811cd607e806103c21cd2ac2c0f90b65029623480a50142006c0268273087149d60e59274ab0716ec31b55818cc21a82abfc6610c6d1ea62a687a8aafb0484a23557b8dc6146aabcc5c1125d55de366872123ed55d60c29490a5f31adc35a818525f24c22a2ad0c10bc641ba7e3cfc728aa397a9f6c37927d955cea3a80ceaae3051c0958f2aaadf19847e0556d8c8e0be43505345a3064d14411556b925e09eca79492f8c8624ba9b8c5f12975439615c90e4829705640a5504b8c7e412a80dc54f26e1037e06f901aa7df153c9f740cd8c9203324c2c54d1309090e02e82428f23016c3c852df837e4b7a495c25d1255245636c8914829706f40a547798ef21cc40378005048d55a69c880ceaacf0bdc17880d8a5ab152c96a413780a6453c09b556587160efc17b93308b87170c1f955638dae1c2c16c91dcaac3453ca52555f8b5a15442a98138aabb1b7433e870caaaf5014333879f25261a82a98d1570f3d536602983eaa96315c42d7546f820247caa1ac70d05a63b341b3811b03154c7e336931ea8670b349cd4395872a0e4c06c53b987261c3416691f8a76f08141df52d58ad616ba3efc7df0d3d4a667b58e5d02b63f128a6d35d070a0a4c1df50f581364b52879c04f00a606ba833c089011a151a82ac999286a39b2829d0f3081e3a1277bc32f0d7d366635a86b7023d239e044808b018e032494c88e69a3716f41f385d0906717642e985bd07d518663ad872c8bdf17bc35f450984064b7225bc4a1096d06b637085f882db297c2aa94d9006103362df82390ba5008ea8093b70c8a0334a328239047616e4428914d035a4cf498d94d50dea451c1ac914f07d60f2c9c8851d004600a4a4a850905565264353827701824ccc080825102ae135c0b6450985f60a4c8cc85f90bee1adc33493b90f71033606693de8a0706dc0d9810f26fd03362a993b70c8a25f4a9893b70a0608ec11c80cd12fa45342a994150c8a17442de80132aad140e2b080cda76e25f42a9851d229a0d640d68645019a08ec8a383eb0796135c0a7d46f1cb903368a794a50a9e154c28e8359050a0ab415793b504ee0bec3a68503029e346c06686192ab641bc72e90551ed604ac12e8b3e829f4ed48a78553029e06bc2708be70a11140e28e8503106514269da85530a3a053c0d7940f07ea52c20a7c5530a3a06340d0817d06be053c9b1945928663bdc28490f49887540c6218d989def414c77b8e5320ce03c2aadc36d191155660e981aea0cf419c12e8e52aaaf297c01881810f7153e601881812a7914261be8508a867397482a943304ba41baa2ecc8123b2326aa2cd4591c1e) (q (ReplayFast.packedGroup 6 0x3a5c7518ea52c1b0ec47f7560b82be487a9c1c2b3270557962078e9a9c3f078438486311c3e160288ec073223955268e48e8ca9f7018407d80d8a9671a2c18054938812103474f859d1d410af604182bd23a150e605780b708ae115422c845b1d363a747518ea5011a227ca198e411d2548f615a82bb1d2648f474853e788de1c242ce857ea7bb4af488c538d87a644629b7d1c726dd4e2e03295b700de3a34019821f007600c48e38e98a6f73a541988e86a52f06f40dd8e8720323a22948c3fd28263a62947c07b2719498e8779384a463103c6dd521f82ae3a1a038c071018a00bc1f9473588c61cd475151b183a61382877c40907fa36ec9318e98a0770b4c23a8631108210e421d802f0a6e53ea81cc28704b60bb280ec3311d293fa61958e949027020c4094f9584b609847468dbb0e833cfc3a08e9e9e7f102479bd1ed1b753cd607581c11e611cd622e84571d3a3a7c04687349e631a3c2f082631e3a3cbe04180811d220d7c7444f1d856a0174418874323b6084c10d87ed050a3a4432c835f0c2a0d6ca7e4ed988e2019c34785e104c60ad49bc8e9123a61df43d386590c2a524a756d1371d3539060ea847700ce007472092e701b23a7c07c8ea9884236ea720c5f11d1e098c15a85db05a619ac7488083043620c48958e9f08aa38be89b8e9c9c5b3a1c9c592309c57119469c8ea4837306e40aa4073803601ca711c5e7078611941f84e0f81b24c7c95a846d0d452ec68118e0f02c63e52550c16302d205ac78e4a9b95360a2c1438eac95373aa41448fa494af2b1452b49f593ea2ec4550812b15352ec60928127176127d64fa89bd025a27ba0bfc54f02fd388625185249c3b4e347bc4e099c123e142228e9e9c13111c2208e9c9c03006c1fd4dc78ade4ad2610cc2104ca097c7114c21a07609ac7184b5786d207641b148d3939a2b9c0958abc916f22dc6e382631b8522de132826d1db1164e31f8593116e44844694ac5a6f652cc56249c5a3d623ea4a5c25f04ca38aa48fc94b123d26a64d4900b04ca38224d4c26b04be382a317c6bb0c5e0da24a5c94b03de07a4543494b96ae079c548491f93ca276c0f589ba923715f44d480d891ff50e44a582631ba923ee47f891f11f623fc48f8e209213271427589c691ff09a4135825f1c5d23ee1318e1c91b718fca9986650d41234e2368be70afd22de31f86f50d3e22dc37486b70cc6164c469854b1dd21602469c63f116e1ba435b869f0cc6164c774857e916f18fc02b863f0b2615dc6ff8514914f104c87648919d06103c87745938c7e4e9495386612bca4d9434f85590b3a164a013c015004e3902441c5b90cce1b7446985f290c71a1440e484ba43e1fd22cac4870b29007600e8883116e246c8d8891b1106007444888631112212c45388fb277a0ddc46d48a79842215437183a703ce3ce44d083529123220c48d8025002a580c09a8909111223fc48b84291121137e26f8f3491070dd44414891811a021c0448f3f1c5a3fac0ca8eba9107229c48d8087011222440d788829123246c01280151c01220e1b6837311224ef44414e2d811a021c0448f3f1e61229e00e860b114d38068d88134914f246c1ba91b1114d246e00e8e0112361844468491b8c16007245bc91b0c1a22da700c0c7017a380410782091c1b4ef404590472a6e033c1c586bb209638b2700c6451c1a3802720c23d0c2d3836a9b83b50b4e1a9a700c0c7017a422c1034c2190c6009400a813a8a4b10a461085249353032c063808d011255224a5c26504da3d4a46bc28b05123d2a00ec01d11a7032c01483f29197190c94748c98d6e1aec2f94881a52218e240bd01d02be3ef2070c15b1ec500d601a80e0828b103c0a2401d902e234c4d0801c90af497c353401d90ae00741a74857818e032400e808b011250bc1d286eb0d6e0daa00ec01d018e032c05e80c913464f9c0438025002a022c01380892a6e0e2c1b486b70d76215c3758e2d07620ecc34491b1026a4f5c11e891f1196235c46488b7109e220432b81251e6d247e132826d04d640e2469c0cb0192031c00e80bd01160224b01891f12964f3406789a106d24ef49f3885711a5247e4558375123d205e4d0960d102e47d404580891c0254dc1c5836907624a5c35b86eb135138064a58e4124e1252e48f836d1295234e46989b4902f47d440b48a19fd23cba40bd53727ae205c1c58015004e08f49ee8d6d11e1205eb0695372c06032c06480c7010e022c04483a506d2536c94b86b72c1626a440b86eb076623248d882631142371c70081911c195836064802704a2022c044885706d14f76043808b1b8b37149ee8dc1050e371a9eec2890516388294bc0c92c06032c344802704b258342f1881690af1adc42b4e1f8afe152c2a349a18116022494b48178192032c045808913421a2440b8e2c934303240138259011a38dc044808b1c3e38fc2ef89a1102e18f2720c6b7208d38b606580c9011a022c9ee4e1f9c5a186c71f48178d760da23d7c8170f5e202a6e2cdc51c3e0a34720560f8e1254dab06ce7b0bc238d2b05d603011639140468e731cf6186c4d893ab134133362518429199a200c30e5609ac0e09e43aa560780620624a9e496592ca0aaab02c5bb005a09ec18b892f25020da423a8189086d580e045808d25014a7632483e92539580607a80a0abff) (ReplayFast.packedGroup 6 0x1dd48eb827485df1d7c0dc85e90d0e1a2c03c8115022e1ee474b843926d23a7490d8025003e036406d8e89015a041c19e8369074a0e9c8b28e9305de1e343ad880b085d17a608a8117023210e49b48e9d0bb617a49368e9aa6d318c41b444398ebe06e43dc8e970232045c01694db0bb617a474d926d08723a72936d21b004a007c03c81b901b2036c3dc8e970bde3a3c08a8e89015a1174931d26d0376498c745526d810220bc18d95908ebf009400f80790372036406d87b91d2e17bc747805d022a3a240408119022e02b4083802d0e0a1c2435f8ea3038e594474e845f0ebd486e01281b90bde478e80e8e8ea3b7584c6dd41b9a3b606e23afc0bb0ebe202a8edc7b91d2e01e40748e9f08d63a6c8ed8dbb01ce03947498e8b076a478c2068ea0a3b703a474f86811d1603acb208e9283731ee474b91db1d2a0cb40dc51db802e486c23884691d363a7c06291daa43704547448081015a114c2f78e8f00ba02ec3af80c5020e005c74e880b1d4611dc23696171d35407603c826304ca3a4ca7d8dba9c3f007c012807901b603a406c846f1d3d1ee608a83790ee7045c1b2471988b6119474f91191d3517be80e85ee816701e40aa40ad856200ac05680b304a1186674f80fd246102ce38c8ea50c323a6c05980ad020e009403c831b06261dcc2ed86710ce60aec08c84ad1d0e160475187b31d3a18c474884072c3e3a7a3b9c0ad05621d8e01582528e3302b4158802b04a20b1438c8e968c3302b430c9635015a00b416287731d491c667f480ac8c3302b415885ef80560942059c0ad056200ac0598250878b202c74e40b3815a02cc75282c52c6902ce059846f08f23a7c161c4071d3502ce01282b1003e02b401680170056297c0598253057717ac2f740b3805a009400f801714be02b41588107005601e408c84ad023a3a1c21f8e891d3a02cc2ed85f11d360d943d7926d1d4502ce12c8bd50d1102b605682b1020e00b400b801f004a00ac03c8e8f05860b0415a82bb1d4a3a5c7498e91016641c406c94fb1d1636ec52f835f1d120f1414187b9108a3a349b486831d461c6408c84ad1d0e10fc0af8e9d2436186440547198bd257921e2ce8f05763a441608e9706be02cc1618ea500f20f14217cea3078f1c2470f84ad0b010f1674782bb1d220b0c75286311d3a18541608e9706be3a2405c8107005a148440587630f7e10bc1e394831d3502ce74782c31d4a11d474e84791d360f1c23d8ea3003e48f474f82bb1d220ad474982c11d2e02e405980b1020e00b400b802514be0d7c744852110161d743b187bf085e0f1430a8e990f723a3410a871900724b446dd523d85863a9403c846f2479587eb0f82bb1d1d0d5e9b28356aca318b421c564f80f20542b0ec1511d0d042e16184dd0bce042a927c45b08ca118474f8e9b1d3a023440a40698dee3a2c0de831b017a3a4c03c806902be041474a832b1d2e5874927564d83921cbc02d80e9057a3a4439580070e760b0415b8e8f1d2648846dd93b50be2592e2048e9aac93072402d80e90002000c01c81491d1a46fc9d684091d3617c4752845b058a47427e6c47900f20b34a7d80151f99591e15a80eb042a091c8d596471d46116417480851c5d591e966964588263a62b21c2d900c201e407d83b123ea0c1c1d2866d01b15906081874ca3e70b348f9563fa3da3a32039d27b07963a6403984131d3d01ce039927aac7b01e415882b929f63a4ab1dc25f04c63a349238e92ac7346ac16f562b882a58e2074c0e901da58aa24cc69b093158e63b48e98ac6f03ac073962b9d161a046dd407980f258aab1acfe91d2d58aeb158dbaac6709a4aa456318aa2134ab17ce9b0bb60fe2b16c46508c238bc74d562b881e106c2108e9b1d324ac474f562980163a441f885db2769589e3d292e2a43336ec74b83ab056e03944878e8d24320a1c748910f2bc958969b7962388363a62b10d5a301063a42927c0e5075609b49278380a50b0a4c181522f8636094276cc067003a03649bc82b105aa0b2c7488e8f1d26086c91782470efa1e9c942861b1db23a72b0bce9f23b71024b0b47738be2504215fc2bf1d4a0acc74991db0ee5587615b82c52c39587e15982bf2c3b3a4c752810308de48d2b0dd5a31d21515e8f58e9ea75f106c1fd83cb1d3148be00e85e30bc23a6c9178ea48cb3176c32c8e9f059e3a4404182c91d260b5c752805b0562035c06193af0e761fb43b394570cb61a2c24a545781ae034c37b86fb1d4615fc2c185a10b3a3a2c75083ab02c207da32cc2cf1d22020c1648e9305ae3a9402d82b101ae034c077845b0d221d1439e87a70eb6196432d861b0dee1bec74e8ea30b02147c29e8e8926ea05ea006c1c900b60c748a091d123ca1ddc006824aa283001c00494569e7f1a4407782b105aa0b447478e911e7e3e5474691d3228240e2b0cc2b105920b2c7478e9704360c74085c24b0e9e042ab0bd1271b754a5eb0581f6867706f40df8e8706763a5a8edc0830be23a6c02f80db018a030406180bd2c2a36ec07e80f929f63a7c7458e9308ae1a4c159828704d24a5c8ed56158be25792a69c11729a51dce06d80fb1b76040c74f80ff1d161dcc74780c32c2a3a6cb08d61104a5585607d8dbb0206584e2048e9eac2300bc06283fa8ee7020c0af81bd057609743b9882d28e60c6c22c845b1d2a)))) (q (q (ReplayFast.packedGroup 6 0x2b408381bb228247920e2c1771d2610e474d817b1d4a179c0dc855900f20c6c74a83b106ae0e920dcc4391d3602cc7438107058e0b2c7488e97063a10bc93a417b82ee3a4c0598e87039610e474d84dd001e3a24056810700f20b3470f810b23ca05ec18e8e8b1d2e0ed407f8181040d042e0078e89005a042a0bdc1771d260b3470f80b31d0e072c21c8e9b09ba02b408391bd23ca057cad5831b063a36ecb218e9682ef005c38c963701663a1c0e584391d3613740568261025f178c010410b810602147488e9d08ea18c40c4843e80431ec4acd83f0801f10e474d80b31d0e016c0568081038604bc74783131d2606e4b1b85db00423a8c26e84630e8a1edc1f8800f078620c474c8261282636ea010c313037204bc05981731b3210e474d802108ba3a7471585f88043008475281771d2e1c2401283131d26042c00f80792c6e071406c80b31d0e070c040805b015a041c39e875b02f6147c8fd417786263a4c0978e8f01663a1c18e817686270084752812f1d1e02cc74381c3010210e474d80ad020e007c0128079059a387c0e280d929f603fc0818dbb1d163a7c0af84571d2a405c3c88ea306360c74b068e96838b00847528439038a3a6a0dcc0211d4a10e474d81b9038b11bc18941b982e600b400b801f004a071421c8e9b01663a1c03c817300423a94749810b037204bc747831d1d2e0e0c75184dd004a007c06c9637038602b4040805b067a1d143f7873d0eb6041c01683c50dee15a428f85211d3a18c421f43c5a95e18c41e24383804a007c06c802d002e502c52f83c706d10cf60598e87025e3a3c0dc831d1d2e3a4c08580211d4a05cc21c8e9b005a005c00f802500f2114c231845d01b23a8c74e940b0c62071652f836883733a4c085812f1d1e10e474d80b31d0e007c012807902ee3a5c0dc845308ae1cd406c93851b76203474541b99d2605dc74b963700423a940598e870386020421c8e9b015a041c00f802500f2479426e84db1d463a8423d91310e124f9c8148e9f252204120bbc10b2c6e04bc747817708723a6c0598e87003e009403c845308ae036474f80fd270a36eca428e8a821758dc0108ea5025e3a3c0598e87038610e474d80ad020e00b403c80d705b20b4c74b8e91063a06e41c1817b08c6117428f8ea31d3a10fc33c8580804304bc74780b31d0e070c04084391d3602b42f384650042042c7499637038a1d746dd831d0e823a5a085c02101ae10e474d812f1d1e179c0598e870386041c03c82c705963a4474b821b2c320c7408584db10361d747518ea10eea03a43ad8e9f0e2e05ea010c4391d3604bc74785e701663a1c083801f004a01e401080db01d2036474f846d08d23a8c3d78e9c804310e474d8465025e3a3c2f380b31d0e070c040805b015a1d0c3a291ab0f6e1d7419e8e931f2a07140108dbb001e00141f8814723390cf60598e87025e3a3c3ae8e95063a3a5c21c8e9b08ca070c056808100b61d0c3f6833d0bce01e41d883a50dee196c34587cb1b764e4cb09475d88723a6c23280b31d0e070c056808100b61d0c8d5812f1d1e179c0838791105e092c7ca82151d263a340368619a48e36ea19ec4391d3611940978e8f0bce02cc74381c3010202b4083801f004a01e418d81bb23ca20bc26e8f951d463a4c9218313880e3a7a0ddc4391d3602cc7438107003e009403c80db01d2036474f846d08d23a8c3d98e9c825f00ac19e81bb2c6e04bc74941bb82e60cf4189802b0c320b3c16a82c91d223a5c74981bb0705186619e8762862710e474d80b31d0e007c012802b00f2114c232846308ae3a947518e9f05ae51bc921825901b20c4c07e811f1b7612b403491fa867b00ac19e85eb85aa0dfe7f4825082ef10e474d80b31d0e02040e18107015a479426d8ea109ba3a8c02d87430f4a1cf43ad92df06fe05dc74583a7031a49521c1c4391d3602cc74380810386041c05691e509b63a8426e8ea300b61d0c3d2873d0eb64a6c933818d25be0e9c92a8e8a867b3a5c0b984391d3602cc00f802500f21d7416b833d08a6115c30c80d8867b02cc21c81730eba0b5c70f85eb1d0e070c0408e9b00b602b4083802d002e007c012802b00f21d0c05d87a522760cf493a8ea308f60e0c37b8581095a52ac128475d9b3223242f986b9023d1d3e2358e9e8e830b2c1688e931d2258dc13088128e33451c6dd462f9d2e4de474845ef81663a1c00f802500f24a4c0818e97246a0c7474745e986be3a4221cd28708d63a7c0628017224e3aa2217c74f05bd0dae164833d805648ba177c0ff1d16057c80e877a838f47940ddc31b04a906e63b087a50f0a1d743bb821b063a265412282dd24cd02ce0dc80b31d4a0b4c08a82d9037502ce0dc80b31d26045416582c70377045c1b540b383763a3c74a8331016506ee0dc80c3002e06ec03ac2611f2a36ec03a8e9a838b58dc2f387590e823a320ddc02d0e3258dc0dd81151d12020405681b901ae00b403c83f31d36179c417831b02a906ee0dc80d701860454744801f004a02dc0e381bb038a3a8c7458e9722621a0483882d51d4a36ec7498e8f04c20bbc74d8409292652f474f42ef80f23b620dcc02d03720bbc1f98e9a85df0bbc752921b004a007c03c81b901b2036c3dc8e970bde3a3c08a8e89015a179c232926285df045408c811708720bbc31786be84eb) (q (ReplayFast.packedGroup 6 0x2c41380b31d2d060e1af8e9682f74a4474d4177839601a4743414d80f2042c91a411b9d263fa474b811b0112537a08dc11b06760c6cb1b800b061e4b8c3d087a50e5e472c9c5833f1d0d046e0af937a8217040c083c4211d3d02ce8d38e94815f3a1c0e48e2c815b15ec74c40ab8b76175a03ac01324fd00966dd95e5004a36ea034c00b2c9d00960748e9f08364ac474c402185920dfa00fc10323e5003e009801d00f2003c1669242801f3a2c6dd8e93001a114c03c80d9001e3a3c00f802100d2009497896150d0d009622980790afd00866dd800d02be486200fce8b1b76003c747845300f20034384857f1b7601e4978961524e5003e006815f015e02dc05c800b00f22034a42831b1d2e3fbc1d3800f0b064bc494b92730eda176c3bc400f8e12114c2bf400d85ae0b6474794851d2d002e01684391d36003c744800b08a6118c22e80ab1d45002e0078e8901663a1c0568107003e009403c800b1d4601d400680211d4a042c23d80d903763a7c9c2924d01fa3a2c7498dbb02be1612055c17b1d3900860058ea3001a003c74484391d36005c00f80211d26493474f8409225236ea010c4391d3605dc74785e700163a8c006811b00ea02cc74380ad003e00947ca8021037a3a2c34092e723b5003603a81771d1e10e474d80b31d0e02b40c180ab03723a942f3800d1d2e0b2c1688e931d223e5479f91d31d3e1df43db93a71c463a7488d8e988157035c03a81771d1e002c75184391d3602cc7438107015603a4b1b8e9f1d2617bc16682c7029a3a9474887510bce58e20dcc07502ee3a3c0598e87015a041c16c82d31d2e3a440e4831d247d060e03a81771d1e002c751800f1d1202cc74380ad020e14f474e8085030606e475282d91d2e072491641b98306003c744800b1d4614f474e851f00ea05dc74784391d3602cc74380ad0bce003491d8e970c360b44748418381ae01d40058ea301663a1c08380ab01d258dc74f8e930bde0b34163814d1d4a3a443a587bd038901d60bb8e8f00163a8c21c8e9b01663a1c03c84db1d4201d4074963702363a7c74980d70b3a17bc16682c70af23a9474885e705be51dc0e2407588723a6c0598e8709b63a840058ea3001e3a2400f802500ea06f40e48e8b1d2e1a046dd818325ce584a0c1c59f0186035c814912f0726060c8e2407582ee3a3c21c8e9b04963a5c03a82cb05a20b647498e911d4a020c10d85e71f2a507203ac075021606e4752407581663a1c0bb8e8f00ea3a5418d824b1d2e10e474d800b1d46003c744805b015a01e43a2873d0f4e475c1f781c7047e0924749960d07623a941af83a51d221bdc138865b050a52ca124c75904c209220e3c1771d1e003c74480ad102617a203ac4391d3605dc74780751d4a042c2f181c6849710e474d80b31d0e05dc747831d00ea3a9408583ef038d092679b8e8c838f02cc74380ad020e1e4402d91d10eee05dc747882f04960854746806d1e6d01d603a81771d1e002c751800f1d1210e474d80b31d0e016c056801f0bce06e48e8882f0eee3e541258e93042a49347468e9f081218620dcc4391d3605dc74785e70c96002c751800f1d1200b400f802500f2020c042852d1d223a74239853d087e03648fd8633289501d60bb8e8f00163a8c0078e8908723a6c016807901ae01d404180851d223a74169853d087e3a942c086330bce512c296407583723a4c06181771d1e02cc743805b015a005c8e88777038e3a941698e9100ea468a0e3c4391d3602b42f38f95049106e60bb8e8f08723a6c0598e8700b602b416682c71d4a3a442f38083234a0b7a0bbc1b901663a1c0bb82c91d2658dc16a8e97039219620dcc00b1d4605dc1678e9105ae3a9404180ad05923a4cb1b80b31d0e016c16a8e9703921d143df81c50e761d9c3a187a501ae041c015807903723a2c1d581c7039215e42c085830dee07dc0a38380838b003c74484391d36147c29e881f1d3906e60bb82cf1d22020c05682c91d2658dc0598e8700b60b5474b81c90e8a1efc16b8ea501ae002c751800f1d1210e474d81c509b63a842cf81b9225e3a7428f881e838b05dc1648e932c6e02cc74382d51d2e07241678e91010602b4083802b038d05de0bb81bb88720b0a0dcc4732bf105ee29e843682ef002c751811b001e3a2421c8e9b01663a1c0568107003e009401580791d3e4b9c2368e8b01b206f407e8dbb02be05dc26d8ea10b3a15e429e8e9d010a1cfa0bbc00b1d46003c74484391d3602cc74380ad020e46f404284031d3a3a6429e911a8237007c012807901b603a406c846d1d3d002e01581771d1e002c16a922f02ee3a3c00582d501663a1c0e584391d3613740078e89015a041c08d91e5010617a208dc02b0235002e0bb8e8f00563a5c0bd800b2c6e3a4c164811b8376176c129400b9d2e06e421c8e9b020e02cc743817b24ea1d4c3db91bf02ee3a3c0e584dd001e3a2408d805b015a00ac8f282bd00163a441f882cf0bb6042c12c8ea5068a1b7c37d8980837310e474d810701663a1c0bd92750ea61edc8df81771d1e072c26e805b015a06e48f282bd2c5106e60078e89023a58dc74982c92b8a176c0dd417b82ee3a3c1b58e932c6e0c6c0598e87039600ac12a865904a105de0598e8702ee0c740e28e9682ef05dc74984391d3605ec75285e7037202cc74381cb09ba) (ReplayFast.packedGroup 6 0x3a640a68e8f063a20bc05680ae829b001c0238dbb029a00e47468177843e00340618250829b001c0348e871d2e07240238dbb00b2003406d8073001601e48ce960b1d1604be0dc938480bb011c6dd803b00b901ce0038e9700d23a1c00680c3017e002c0418085000200247488e9d00e63a3411093451d3203a402e872b236e04bc4878e8e825f0c7412240e9801a030c0238dbb04c20944747405d801a036c0238dbb001601e420a806f270a0172039c00700d23a1c74b80471b76099c0398e8f063a22ea039d621000f01a47438e970392003406d80bf008e36ec005831b00e63a3c0748083010a001c7488e9d044e04bc74c93451d1a06e474f938502063a2c749815f029305248d795b6825f00340238dbb025e3a4c08184151d3d04be0748007063601a474381c9001a011c6dd8413270a3a2c0af81492c4e1d42074c31b037202be00680db008e36ec02c8e9f270a040c74592df1d2501ce0348e871d2e072400680db008e36ec039826528e502b620485db07ea3a6a039c0691d0e003406280471b76019e0af8e8b270a1054032ce990ed2592a012c00d01b604ba006c0e91d360034012847702ee3a8a012c0671d3e03a474d80472c5636ea006c0671d3e011c6dd814d01d23a6c1e580e91d360fcc0338e9f001a03a474d80471b7600940328e8f04c258dc23c84711d4a3a74348808507ee176c0398f1d1d2d019e00680e91d36019c01280651d1e0ad40238dbb04c258dc03c846b015e007406c82d31d2206ec40985db083602b20ddc0af01d23a6c033846b00f2007406c82d903763a5a057c0e91d36071c0578e9d1d4a03a474d846b00f2019c11581c526f23a4430d80651d1e086c01282b5008e36ec130827523a508ae0578e9d010a03a474d846b001a019c01280651d1e0ad40238dbb04c258dc03c822b102601cc317422b81d23a6c0e3c5db210501ce006802500ca3a3c15a80471b760984b1b800b00f201cc41741c59d2e11ac03c81cd037e3a8c7459283225616843cf857e815f03a4756400d81d23a6c0068ea508c238ba006c00d038a3a8a006c02500ca3a3c15a9637008e36ec1308069001a02bc74b80e91d36019c03c845908ce117c74f8ea51d3a0b648e1400d80d23a1c22980e91d36019c01280471b7601e4b168ea5038e3a8c22c845f1d3e3a748e1889f001a19ac92c8e8a838f58b475281c580d23a1c05b80e91d360094b1b8047259a3a642098e9f001e39049ca41438636002c03c8143243d06ee005807903925872032c06502f706e474f406582f60b3c74882d71d4a0094b1b80471b7609b434780651d1a478430a861b1d3a56c4b114065843e011c6dd817b01920194005841b1d32015401883cb2bc905ee0bd81b91d3e019403c846b003a03620dcc0471d5100960128e92829b105474c407386360c7490f4071858e4a12030c2c7287d0176b058e8a804b011c6dd801d004a3a3c0a695e5008e36ec210874e804b009400e80790bc2178c7528e9b059a306a012c025008e36ec03395e4804b00740238dbb00160094132826b1d1e3a3474a9199043e0ccc1939624804b0174752801d008e01e403980611d1e17dc038923901b23a4401282cb0106474c74b8777008e36ec20d8e99259a58b42c58ea280c301840bdc0e91d3501860238dbb0592007403c8060820f08ac12940e9808e48c2039c0471b7601c4af28047275e36ea038c01d008e36ec03c80d7081e3a6c030c815020d017600e80471b7601e400f8106808f515c0bd80711d4a4e540388ea51f9a3a4c02e80fd1d3e0074030800b0bb617c474782b504c601cc3c78777048e084c10a8e8d008e00c4059c3cb2c8901ce0398e9100e23a947e68e930be23a3c13182b50bb6017407e8e9f0d2658dc3408e8b01660bb4743828501d2591c74640e9808e4832039c0711d4a3f3474985f11d1e098c15a85db00ba03f474f86932c6e474c3bb878f207258fa02ec0711d4a3f347498479003a1a04745806100f2036415882d705a60b647478e911d2e098c10d805d0bb6091c3bb878f1086552202ec6811d1601c475282d91d2e06fc1698e9101063f3474982d71d1e098c02e82b12c6e447474f8693104e1e2c39d84551d3a0f4ca08407180e2177c74d85e11d1e176c03980c32c2101ce03885db0bbe3a6c2f08e8f224e4d9c7004071a8ae05ec03880c500e63a4c074864b00e211ac74f868d00e63a4c0dc963b26ce3a3a0dcc6811d1611dc751846b1d3e16240dc8b9b172657f42d741b9818a03a6923807b0e4901ce03884711d3a02143408e8b08ee3a8c0e0846b1d3e162434680e908a6031432582db05721a9403988cd251e122a039c0c52c6501c600e8061001601c40398e9304c609a47478e8d008e087c01883cb07ae569a039c071003a01e407d92352c763a3a038c01d00f201cc74780711d2603ec91a407180e63a3c03886811d1617ac74b81bf075647ac74f845b0d1e0b6c3258e9f0d4a233c466878080e70074b1e86811d1601cc75181c103763a5c0e28e932c6e1a3c0dc8826838b01cc75181bb1d2e1bec3408e8b0382119c00e963d00c201e407d92391d22474c409877d01d21e9c74f865d0c364e3474e41bb88ce00743408e8b00f23cd474982cb29f506e602e801d00c2002c3c7878b0eee4bbc12394171d3a084c74683d3008e00c2059c6811d16))) (q (ReplayFast.packedGroup 6 0x321464984ed0bd217be33385eba9ae32c22f4ccbb0ab2162e3c18cbc88b3245c489864508b216ca2c2c55127bd15a632285591226245c64985690b3a144464285852a621a7c65e864b0b161f348a983df10a1162e36693588b0b324c2b48511190a127c2738559196246243ed87cf22e231d22b4c569274a32f22b4d2650c8a1bdc89094e908f61f7a293c64711ed14365dd8377019e2afa1e3c3c722020d8a285c8171ca512668138fc902be3982245c46f0931119631d863505a61a1a230c4f726e51166af586a688af142c3e28a4d09f2355219dc33b15363aaa09ed2eb0279115607f820e887f568c21cc25705aa0d8a09dc0530992453c09d442f8c82033a1f8c345068e0b5408343d3a0263eb40af8e30878f0b5412c43c58a221bc21e1c4291ea218721c1c38b067b0cf469940ab8c8202aa1c0c555036d0dfe1b98bf286d706142c043578d321bd219fc6dd0ade19ec385433d877a0eeca19870c8677023c54d8fa3051a3ed2199c08f05123b7a189d2bd07e50c16061943085df06f487442ed91a60bb4093812d14250bb6527812519050ba636e870e85bf11a421b404b8366012c0d842cf84f658144be948a8587492ca6d8362857f043c0c542bd821e073c0c542b3a57a0fda13ac55d2762149a138c0d7059a0b1c9c4424b88ea5022124cc431b5d091636694a92452435c41e8159127d08fe4cf85d48457190c13d82ac844f0f6c21e421b8c7e3f4402a92aa842b252c71f826b2089084e1c58c2c838f198438641c58cbe55e20e1c64705f21a9a0ddc665251906e6016801b0269060e0c1812702562b020c1caeb024a321a0bdc17b15ca049463f417b824e04ac55c4177987630a42438bf4829b57b42864149811a11cc9cc41438ab63322097cb0d024a32fa08dc20901fe0eea085cfc31ed2056c72d40e98aba360206dcd790abe365a05fc1db184d02e694c80b91e4605a46f740b982c605746ec40b785f20eea05ad019068902ce3238494815f10a49b08528815b10a49fa95ca80f31eac5d840738c92175a034c555269d019e0c08369053206ba032d5a32a9d01762aa93c6808f2f241b98c4a807707842bf40258c8609ec31d40218d761acc1a1400f85b24e72006c13928b1002e0ec9558800f0b3434d8304800b0f8434384750c75000e003831b001e3a3c0348e870006003400291991d1a0afcb0d4005808e00146dd4007808e36ec00380059d260014af24007801e3a3c00180691d0e00340128e97000e3a4415f8e8d043e0082003c0251d2e003c747800b00d23a1c0238dbb000e3a2c0af800d01b6089c1af8e89237200cc01c8e8d052608f2012c00d02063a7c0078e8f001601a474380471b76001c745815f000602e405a80db058a5924752806f0e565934a35400f8006003405f923d02f5002e00680c5018602f48f1800300163a5c15b805c800f04bc006400580060adc74b82b31d220ae475282b51d1e3fa48874003801a02fc001800528724e12002c003008e003c0068105000a3a740038eac800b01a4743804708c2117c002400f801e000c05b80691d0e003406d80c5018602f40238dbb00f2040c07f924f1d3e3a2c7528459004a057c7518e8f1d2a583474b901d28e5003e00180b700d23a1c00680db018a030c05e80471b760c6c0078e8f05de000c18d800f1d1e00ec23e800d017e011ca1c8104807701a4743800d008e36ec74f938502063a2c4068e92801f0c6c0038e9b016e01a4743800d01b6011c6dd800f1d1a009474f938502063a2c749815f04ce05248e5811b26ea1c74113803b26e23a9201dc00d004a3a7c0818e93270a3a2c3478827030500960038e9b08b2116c7518ea50be24a0a007c00d0186001c74d821f04a617c4b168ea4800f01a4743800d008e115c23284631d3e4e14002cea5001e3a8a001c007000a3a3c001800b9fd2011c6dd919b04d63a32001c0051d1e001c0348e87008e36ec001815f1d2a3a2c19592448007019400380051d1e3cbc0348e87001a036c0238dbb00b2467400180390f223a3418d8176800b011c6dd80051d1a085400680db000e01cc005872b236e0914012877f00763a4c9c18e91048e01a47438f2f06be090c0e18e88804b0014746821500e6002c39591b7048a001c00680db008e36ec02c81431e5e1cea005c0051d1a011c6dd803900e601a4743800d01b60314033806e800b01a4743800d017e011c6dd800b000a057c7459385082a3a6401291ab015a020c0428e912bde3a72056c0471b7600340348e8702be3a2c9c284151d32036c1748ea3259a592a012c073001a01a474380471b7600140af8e8b270a105474c8055015a03fc749800701b6091c12285db0286051c0128e9b1e6202cca088ea4815b011c6dd84151d32003405f80bd0016084c018840907963a6a002c0071e5e0014032c00d00d23a1c0de8e8b270a072c75180471b76105474c90ef259a3a6a002c03b1d2601cc0348e87001a036c06280471b7601648e8919d28821ddc002824707de58ba01dc073000e3cbc0348e87001a03fc74581bd02063a7c06d80c5008e36ec02c919d00760192039c00d008e36ec1308e93020605ea003c00700bb3a4c0238dbb02160032003c007008e36ec02e826704c203a4746821f1d1d017600680db008e36ec02c80691d0e3a5c0e480730e761cac00380c500ba) (q (ReplayFast.packedGroup 6 0x13cc24d43af8ac60eba0f9c1c103e522ce26494a4914f15442d5488d84ce38ea444c1ff27ed22161408368836b014c0da4871894a441a0ebc11526c6075ca83484b95560dd45de4383871654dc1c147298d761adc35e85f90e522322421c671122920c689b8fc0905f09540c8c5bf043e174a0c7c18f032606447a0418f8006063c76548278112495a3f6d5450fda326a412c2871da5207e20088a6903701fc0428eba8a7314e42399278902f40947808191200101060de8040902b154426a48138d7e1d7e25684ab0061199627f8b7889db13b427f8b808c0f16cc0ea85aa81b31c3c2d684590b5502962dd80a510b609ec497875f0ce2204a052c85b04f603645ab8315062e02940128643110a203c9a285d081b3216c052892f0cca181c405802504f6222444283a501b20d8c1b38317062a062c21a9607013208ec11546658cea1994409c813259d0296303885b04f6190c35d85c106c62d5c40983a5259e0b6417986390fea0294351480b804a11d4497460790b616ec40593fb0c0e4b3c3068a828c0f216c0e28abd0c0e2a0a409cabd0c062a0a407c273045602ac07a92e8901b24bc3d080249017009413d94e70db60c3ca46853f220e4cea070c0e11ca51fd613d92528fe3022c4bb47ef818221c23f6ccaf0aca323a3edc38b06c51f66908834a8f8b060c4e8812d142d13ee27d87c5145613b451147c589de141c67144fb9442336427d8cdc8f7f235c00147bda1f61a3c85347bba9823bda3dcc70d28661c3a01bc03701ca059403747b7860242623d9c0e501ba3b1a3d8c27b2b051ebe35b86bb0be91eae0dc8ebe8f4f1b7c2b5870e8e031b2c2ae87008f4b18143088b3880e716e403947a188ea10da3cec753055d1e460b08dcc8f1b021c153478b84a64ed416482a6842f2b1452b8aef024a322a073c0e7042d1e1606e93be82f705ec525812d141d03ce07982068f071e0c5768127024a32223c1ca5513a604b450c412f825e29fa1f8c35907e114362868d2115fe079c538478194e628e40f589d08eff34e42a0477d86a2356219bc6bb0d6e17d419b870c8ef70db421240ad8ab6120c05647799886368a22cc10108b1138e27584e28eef1b34a5440a581ee02923bac63f26051d3e015874e8e8b1d143cf465b8aa2196a245c10309151d9e14a9538800f040c0034763a79a38323b0c46911d11d7e31f957e8e7f00a439f475d8a9a250215ec19d05791d6e32092aa8eb301fc872475381ee4ba23a8c39d28691d3e00b91108e971b348af47459166455a3a0c15d1b051cfe00a88e688c31184530473d8aea484a39dc3112a091cd61e583d509a514f607992e8817f14f405f471d80a2460238cc1350272014c4c241cd839a1bec9ea458b917a42fa293c6b30d760aca287c2d504ad143628681e903de2b5a286c9cf146d1096287858b111a10942868ca91226245c2938cb90c8e50ec63a95312582327c65e8c0719091c5e2a7934e8dff153cab946998abe389a2c7c6472581162e2c7858a8a771af435a8d330a76452234ac84b0b191a3612993ad0b7e174a24dc49b1ef5163e2128ca90a1a0be43238c930d1a1a5498080b703c61a64a9381f9142a1bfc2c787f5104a1f0c7bd8cbb069a50ec627951d193d1bfe2128ca91226245c2ac855f197a4c7c3884699884a143434a80b7192632a455f86990ab2157c65e91dd27fe0d5234cc4250a1a1a5405b930103c6324c3468ca90b1e1fd441287c31ef632ec1a68c4f142a41848b08c8509464e8464f469599261a342128ca906f21a5455f838b197a157c8fb883d0fee463450a46958d2a327c212850d0c8e50ea34acc930d1a10942868ca90ab61a542c6847d03851a5664984a3084a32a42ad83790fea1fc43e1910b23ee32f41c88c4f22c22852349c6d92756509ca3282d7121d1a362128ca909ea285230cc5b9284e18642f94667861e1afa30cc2d70c3108c612682308cbb01dca0984d48cb714442674659a0324f62319c55326ae4cd2317c39d06cd18762a9879c8c3311ec34245f18dfe203c34a45ef8aa657ca2f5c6f117521ba22f4c64927211096212858b9972149e3078b3a88b311bc007442588b21094a02850f9962182459d4425942a32f421285270bd11096212850f0de6162a287c425157e143c65d8c7508b21bd4982854b190a04e464f812707ca14148ec87cd0fb217ac92f8c930d9a070c8af94ad189d17ae7c885651925162e2c58abe884b143c65d8c7508b2154c10189270b5a11f459d84e70a2201b46498c8507ca45c43e987bb0f8e109422883ef011e32c428186168ad31d5c3f0450f8a1e15a422c94050bd517a69c8888c8ad315a464286e30bd215442c5c37728ea2eea2b4c56907ca31d22b4ccbd0d861b8c0118abf0dca208c3e784b9024e285222cc569197631d42c28c8507ca11642b8858a88b331d42c28c8507ca15a465d8459193e15ac2c5ccbd22fa324a22cc91708b2123448985ef108a31d42c28c8507ca162c2b48cbb0c8a15648ec87cd221617c465e951128cd17c622c8917091a244c2f78845091e191498f86a08bdf245c4898c750b0a32141f2858b0ad232ec2ac8bbb0bde324c363916b07de555c65845ef86ee17a60118abe8b1715a465d850f8a1e285222cc6450d3e15a465d85590c9617a422c84e70b1615a42f78cba8bd3192c2b48cbb0aa2) (ReplayFast.packedGroup 6 0x29948694fc995aa079c0f58a6e9f6b1914a30928b0ba52d6625e86be865b3cfc086813500a23d420a7c14f065a1b8c5ac4fad8c22181459c8f9586ea2a4a78ec199055516463a986a4865b053caa586e300461914abd85911f2a3cc478e832d26023eb47da4f1d8c8a3cd47e486b90d761acc2df92c31f463c727e4c6451e6e51842e983e925863e8c9dd93012b8d3e563718023029e3cd4abd85911f9211647ca8fb58c8a51842e983e925d604d49a3815101aa3ed4a0494c29f93191479b80b91df63deca304591aaf6191479b814f1e6a552c3718023267a135c2c88fa302723cc49dd9301066a0ca435f8fad8b7e16ec7d6935c9f6b03545f387de9f5b0a0c16380c329313cc61db913d235a4d322c8c4591f5a55542c88fad2aaa053c32285d30d761acc7984fad829e19142e88f958d761acc7ca4fab8c22181477a848316d13cbe00e8f0128c201546278f2f06953c0632286bb1e013e8e1bc83b12a22303a7cac5bf1e630e147984f7b89961bd277dc6bb1df53d4e30886051dea2e645c18b8b015a2da27a8c01d0bb2174c7a5c3e9133d3be635d8ef89e7f39747b5816520453cde8f694130bb13cd6308860513cd3cc61a1825305ea0eea797c645032252ecab6823c9e3b0d2cae294bb05ea1a82780c5bf069652ec9d686a09df71acc76c4ef98446174a77bc55b1b511166a2f801d2ada070c22c80b69db30d1c76c834496b3008c308860516b22a4a77ac6110c0a2e4a76cc19129c1053e322801d0dc2214430b85b900aa3b64371864510a2185c961851b00aa1b841f5933d228e0f2ca13936b064e053a76ccd1b1da752d41268eba9c4f1b7c55487871d250e8e36f83a31c4d2afe00e863f0cc22afa765c46d0d3d2d661b88b5897a303045e84ec7a94e52d275fc4a50d7d3aee5778cd889e72dbc2798b72872f0e5c1cc93169d5b0db45994b5f96820db45af4ba997521a7a755c6f30b321a7a754c3cb29053a9680c83649d473f0c0af8e5a827f1b84a5a81ad094e0f2c09f40b5861e02d2750d3172ba24c8a2e1c5f70bea11dc2e14e9f86e20db43088a829d3b1bcc2d1869e9d3757342674c338d8615746194e998de61a8238ec71d09a53a5e0f093169d2b4ffc23d886e816b02d41b24e91861e3a441b24e93861e2f541cd8e91a0320d2a747c24d03593a3623d8d548cfb19f433d93169d17043426f438f871e4c5a744c37508491c860a395768ceb051c2b287208c67080c9e686330bdd19ce3398675262d3a1e01c82ee88e319cca06847125c11eae3d592f4838f0e2c0e38d331bae44bc0ed930126613a161c586df27fe3a1443746358cc218fc0e392510d6e1acc31a83649d0b57849ae494b8b1e15544a5449b89e6126a720c6610d3d38fe875870c9c5f1bcc1574e2d82261c62715c0c3259129360e88154840f031406a8206888f06dc027830883ff05f464f41f983fe07e48978013149911161c582a3053a50f40cf8366872b04141ca4443888a111c22184411df1111e85a84471df5111677e90c7088a42da713c5710e1d388e38795250e19387e187839b232a45b47ea40d98dae03649b24e0f81ea0c1a665d01919952b1606380d31589380617e8e009c1b191c98085a70385380659d8c852315375e1c591131a6536ee38686b70fb50ba62b582e88fe3033c42d401380261fc2413c013104d204e00988128707004c1c140d98026036238ec0130e391ee600987b88f77004c3dd445980261162319c0130c650cf6009833c847f004c11f414980260522216c013085906ee00981ba9b33004c8e14d9780264dba6c6c0132689007e009801e801f004c0074d838026383a6aac01321ed3486009960899b3004ca55499f8026267a48dc0131235332600995ae997b004c83d4cbb8026555a65cc0132ba932c600995e6995f004cae04ca98026467a3aac0130ea9327e0099566872b004c1ca4c93802651ba647c0132b19322600991c0990b004c98f4c838026561a63fc01329f105b6009816c98eb004c77a4c7380264a52627c0132981297e0098a5e9897004ca9e4c2780264ff260dc013273530660099378980f004c9c74bd9802641c2422c01310892f2600992ec9777004c9864bb1802644c25d4c01325252cee009916495ff004c8994031802600c2577c013220502fe330892f04f61aec35992a906d202fc3854aed8c8e1d12491c56b12452bae2f6892e8937156c24d4ae58ad6565c5ec8544922324445104ad7865a5642562c01301aa56cc6c64abf942a1a7c555c0130dbe4f4c949870a9537121c8634a7f80563062538c6dd2449298613d94f30049295e1f4940709a5029e05393f1009a02aa527d575203529360c283668c5b152c2b586b90d6615043168a20949717b435f4a2b8dae15342888a2a8bdb004c2f64a2b802615ac9e780d91441288e3389578944315ac3854635817e18d250ac63f2b010ba669986b507160ba438888eb293a152c81d8540930f15ac2d6475f8026261c98482790ebd27463389402876b0ed48d849cfa9a605424cac5e721a9097682e8e8504ba42224bbd34f0479252e4ab80ce9283190c31b493f9ea6375c12e8f4a922f0e441a549138a96255a47bc54d268523a66398f6091cf37ac12d8de891af09747d548d3a2b2144435a8828919f0de48b648cd8a3e10da464c6490b4d22f632684248ac7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50a46ff914b0e3a19ac987836307124bac0c5414f8b7217ec3ec8c630c22182c5bc95d9046600845a886c9029e27a23ecc5fb0c223b1a17fc84b05fe0ddc56045fb8bf61b8c00e8cbb0046184474f8b2d0f0f0dd4543477f8046216a38ec6a123320fc22fdc32d17e10fc634f92b10bed0cb622c8021240d077600e8aec8233080c067402180421b7c08c81dd0c822afc2fd84f2847f00742648131047d077608c80210dbe1b8c00e871d03ba1924066823b1a3617ec627803115de13cc35f858f1fde17341f8810d09a623dc2a8832c83bb008436f81dd09e61c742dc9197296a1e1c55445fb8b723e8a0eec71d0232540401086df02321914975822303ba4c14196c01d004232ec79a81190c8a346c8f686df0dc6146c96185fb06b2082c1968ed88bf719142fd866d003a32ec36f839127fe44fc797471d82321ef42798645260a04643de84f30c8a3d4437180212a3e1aec35c85bf0bf652ec1f8810d0ac20f7c28d93471ea5130626093de8a0f17345ac41dd8a9a3afc2e681dc87431ae42b5877f14410466010839b07420464279424d993e4eda08cc5b90a0e008436f86e3003a1c743ec85d110c60d6412680cd061e4dac6cb81190689093611e8223049a0d0a431c5b9003a1f642e886df067a4aec19386848fb31b7c324870f25d6465c11e8c4f049a1f6238ec021047601543ad955d261e2aa234ac04d00a206da283c3a109e600841cd85068d0b16e4a1383cb2969141e39295550b72576442680212aba0a0c55443a180421b7c1d0850700aa199e18792ba8bf7007434f8aab0d410e8601085070cce0e6c00e8021197651841d086e30bf5199e1d0801d1976191436f8e9507224ffc99e82251fde199c00e86bb1fd23c043ec81df25d635549808e0d1e6117ee1ac8fe88a0f00842b0951f0a0e0e8c8a781510042007436f8645197616fc7f786bb07360d2a283c021003a32ec2b090170dc6453c28395df003a008465d86df0e1e156430886051dea3eac34a8b828a0f191400e8cbb2a3e16fc7f786bb0d720fc636f891707e10e861d0866f27a512761f3868485ff0dcc425414f8256141c769413f97720ddc0678abc81730dcc1ba80cf154d008601084f301723aec2a8801d0b72053c320875b027e346c17f84bd19b1053e0108ebb01723ed432485b90dc21ef479f8863232e173c8f692eb09ce053c38e849d094a18443058ba7170e2e3484e85fa9f6b16e43708fa3803a346c2e88fa3296904fe2dc801d0c821d6c68d813f1f4709343424f3f8c9216e42a887bd027e173c8f884d48bf715942fd4ebb8c223aea601c37318053bee1b989fe93571f3c4d54ebb80423aec2794ed38dca208c3e78795283e0c6275dc02118c63aec76985b90ba2015499e949507d53aee3248eba9da716e4aec8ed28c3351943798725109a18642d74ed380423b1e6318ebb8c16488a63ad3c3167902e601080b909e5303e2ea85d90d724552332c66517292fbe06980c10605207659e881386ea2a52279c6110c1618145cd44ed89da13ca3cec301020902e62dc801d0172192406685d10f3a346c342479d8b7202e432485d10f3a1b8c2898f3710260f2c3a348138dc6144c26b80b90c923cdc2dc95d904760334370801d0062313c66c81111026046408e8fcd27b20d6230cd2cd0c3102e6371851b0b721b8400e80b90f7a465ca5a824d23e21a142e886f309a91ef62dc86e1003a1c941f483e71da502e601086e30b721b843de91ed25d6465c9bf94b5049a08f402a875b10c61e1c06a815101724d741ac40b98042318c371836d0f0e146c05c837326ba27c23ded2c30dc6146c3ce86e100421c943de8359103a0f2c8e38327284d20762dc884d0dc23b1a3dec72528261d1c39285b9229e1b84ab09413109a0f2c40e94b507d6520c06b80c501aa1e1c027830302a23b5c05c8bef13fe27e424387bc8e3b00742e886f30e39218e8cb881c8d0b16e41f48eba849f093c342481d8b721b84a5a83f3049e218a3cec0210921053e235846f103900860a7858500410bfe00b83e91ea2077668d801d0ba21ae4359871c83af0ca495d4061881e101c6f040218dc6008c0a7864503ae033417f954b264a3e8c01086a724160bec0ee823b00c21e748a78c7525024d3c3ef854b01aa42923cec1d70c8a053c01086a705f607748e4823b0d3e1b8c17f954b264a3e8c0668fef1df611e480b86e30a3241520eec14f0c8a008434f864b03ae1b8c17f954b264a3e8c0668fef0bb221348a787df01aa405c9f68c0e8043053c0eb86e300460bfcaa593251f4619140668fef091e123401086a10f3a08ec8e48efb026e232492f901703b93bee322801d0ba21d6c359899f29b6532a3cec79d0bb100860a7848d091e075c371802305fe552c9928fa30c8a00848e4929f24be0fe480b9055026e077679a83591e7d00860a7848d003a075c42286e305fe552c9928fa30c8a03347f785d306b200840ee8efa9f47191422c8f350a0e3e8c70642ff8c8a4cf42dc94951f69075e3229001029e1b8c0118bf11f6a0bfc32285bf1fde16ec35986bb10b6075ca7e50178c22181427b8b8285ff19142df8fef0b761acc35d8ed906960bfc995934c85ff0ec416582ff2a1e123c3ef5001805e006c11e88329d17406474546638cc650227f7c253297654227f4c5bf04a600827e6c5770172) (ReplayFast.packedGroup 6 0xec41b14f9f909a053a7bbc26520c519c633895829e9b03047a64eff80920844ad44a4794d610a45234e4b88de11b43884297852e47e271ac6770e21117623f8e3504b6392a15ac48913d1017e17082908083426c8609023217243248378eff1f8a0ad402f845d008119de33c8677262d33b636a8cec9a770e4caae4ceda42e2b4a609cc1319c61b446764c138da61b546c440919826024469d482f8c8220ba66ec4e919b92dee2768b97171213a45bd4f538206124a1cac395077d3d4672183be9e931d6c0a74f3faac61a0a796c4750e152b7e244848515bd0d1636f834524221c3a75bceb71e5a000a79ac7d30852458a794cf2928a50b7e16f869e9b7b22842078dbc9e63074c387417f8aea05fa76cc7bf1e91038e8e380e295b70e8c6424aa583de079c5524a3b9db228ec0f78b02947728ec76c8ada96af034c1418b569e5f0d8c5ab83a49e3b035c12c4f0188f6160219dc33b02b637126d4cda913a53bd626786b522f535d69ca90830d3d35c63ae8a649ad74724923848f0d4d1ebe9b195ad0f51142e3d785a90a1535a60c2854f095610d42a34d6781ae52023bcc7791ad2359a343c0c3018a1a1a3bccd751ad635c206dc0db0ef1224681b8890903f436440f90e1080e436a3d7c7af216138162a185490de6381276cc1e903ce34926d4ca7503d628ea512c4f1144918f67e48a348b8f171c31e4c43a152150a06dc0db1b3a156c6c5477981b636a2124cc4304921de42ad8d949a7b156c69e4e658c8a175a070c0e11f790c767e190af063a41b250fca1f0482290a208c4111cc93b1e2d985ad02064a8c2368494948b36f420688a0883b1d1c93b8417948a108c20b841d1cd5266682a8999292d387612089cc9c13382470e8f769d3f374c12d8dd496cf12145b34ac583c22b12539cfdd270237e2522ce9f0826106c74040658cbe5354032904a948329145398485148127264e48e309c670b2c1814a4589061224522441f883e17842f190c4883f41ac2ef90728823104471c841920ed104620f84111c65275683f907907fa42124e4d06b081241b226fc4df20a6271c4e4856513a93aee002863687c739bc1f18e788c7318dc31c808d0bd93acea4183f09d3f43842108e6c9c5348049bb83be911b22347cf8e2904c24142446d063111a410a474ce9f04c223a274fcf5902b63ec2738c5a7239d399671d9079082a4212721c0c301a608225e5c293179507de07281f68c37186c2008e648c37390c738861b1cd139967398e7b0c363912731c46d0b5933e608192ca995f32bc21084131ca9162e2c58cf928da396a706d283272a4d926bdd5912b5a1c3a5b6cb6d08522e3a6aac06d02e134865a2814716dd2b962a58ae49a0b120c6a74cf99cca0ff472a4cf7859a1a0a670d42315a5337e86285e320e50d1ea708346995f396c20d90b68f4f0e6c3d34c5b894a316c1e68546885b4db42168cd8930f152c4c34c938a9e0614ac44c8f8116021c1564c83847e1afa62dc4a522721ea261ec36f13dd2f5e62d837317ad30e61b88d7a97b707a45ed4c3583ce1d7a60ec36d167930463a6919100ee30e2603c2550032451a4e1c9c31599294e1b88a82826304cc098899e8f8b33e42148d0483071f140c18a528ee7054c9b195910ee50c161828bc897e7026c98b4bc182aa4d8caca959e8ebf2b640f78b0083eb4fac3af40ed81da07d211fc6b7047d220e2a793409037220c65d474f805a1d3a263c081103506ae0d584c702712ee602c919c975b419c6474b8baa6e320a3a8c0d30ea11a36164868c80cf0c5c033433385b60cca0fac1c103e9018ea9b806296b31904a614b159d661d62588d5371a412bb6b018cae8eab54dc3aa4ac1ab66055255ec371242a2aea11fc6bd047e565a555c39f073a301a553cb1527f12a1e1c58e3e95030b2ca9a4917830a2642414c1532b2a12a441441d182aa56440e883bc92070dd4545486386ea2eb2425c10f0e311e963d28d148fb32d5c43883688f5f3ef40b18e528f4b0db464a47958d7a1adc91387ae8eff21141498b5683bb1b140ee40db81b6157499b46c78942240a233c46715020dcc541446786ea119a2fdca8308cf0ddc58841cd88ce07322c8ca8106ea2c421d0cbe71925077636386c919bd053e0a787a5029e13cc1d0950103b904fe2a5813e89ef3c7415443a1829e13cc0a783a121163eb21d0c14f07424c940a793df0a9e18143088ef517322da465b8b8a8743053c3d281dd829e18443028f94827f1acc1d040b9817204fa0a7c1dd029e1644196c551269d08fe2b5952e83bb0774305823f0c222c941b78b5a847f07743058611047e13dc5c3423f8b220cb410180210dc6531c01086110c1607745a88c63029e1644196820303ba008430585fb061a1b94411879506e630d44ff8c3d17e608fca238c11240a307211fc2030aa20484099831904661c9411f83e70c3a16b497a95b308da2f042c0471da3f616ba2fdcce119ed16460ee860b0c22053c2c8864918c60dd49608a948b23033c196c1dd0c160bfa0eec14f0bf60cb40ee44058816398a196c55128e907762fd81dd0c2200843718023065a0d4448f851b04164b0c811429f853e1642196c32d0bf505160a284048cd7534472d840f217d066607b81988bf7007465d86e30efe00840a786e3003a32ec011861710a20fa43228d1b003a)) (q (ReplayFast.packedGroup 6 0x47e35c86bb023d3b6685392fd07ee420c016815314e51efe27784e914211496251852486770cec3df8ed8a1f70064ae14e17a1f6103c2038e16a1f740c42108e12a193005401483eaa0cb147c2bb4fc188ca033a2c3c01f08f616ba232d5f116b211941c28aec88cb119499445358d2a08f2232d5f120ca57dc74293d90a6e062429a86f3070a0c3c2dd936b1f8211943438ccf0b0d41961c293d92be241940d083bf199e21348cb843716b141969ec95f1070a41940c592eb109941965f79306a04714c42bb4fc9a9de53c27d2cfc108493e862a985029833078460c4f9b8406154c30e85ef1d8e11b4ad99233077e31cc0c280f70365203e4be880e85af16e436c94b5121e035c16b83f327553c8636b82131a661924169871f259a1a4a169c38b101619243868d331e4233dc06182d3077e0aac8e6911e9ebb387467b4f21901638fa702c34d2045202e4be880a979b0c3c5e68e909bdb191406686db1fde3a42333c6e1093a199a418c8312755312e32480ce95db02343228aed288a312c21e8437018a03548644179847608e40184109821205e26f4c34f0db60d626f3c37713dd312e625853727bd312e3228de70ba6312c6f3c645288a1ae42dd92f51c09312e322944528c201546254aed8c8a1794234875b281216eca76931a8bcb526cad885e48a5f191429792510cc211cc3ad869f0d4250242ba8aec8a5f065c1ee852f27bd3746428889e9a3f0b5cae282bb064e1ca2629c68f0bc2098c5cd4045836e06cc087804495ab2b547e481e91a3d30d692e90648ebf1d7c0f48c351a452fb66cd8ce504822e3a16fc2df2add2a86a0892b90d3d27fe20b92b913310b7e31f863105bd24ae322956925821d6c10d8bec91af43ec200841b1c2507fe1c581ff10151e461ba8aca89b74cec35d8024848b13a42af849f048911fe5e7837318a50b7617082dd13e1117646b847f0f22096c22e84db1bd51e4671284db1bd111fe23f826704c23e820e9c1d303aa47720b4c1691256058c790474181a63d720b3d3bb15421e443a081671bcd1e4655087911ba10b7617382dd13fd245e48b858085c30b8416e8a3891af3e6c26d8fa511ae37b27dbcacf14b53d7606083069d6f0c4c9ee8eb69c8f3d74723815b1f6d43ee815840f1c21393e18093930206440a70ec0d7245532e634d8cb8938338744e04e3b8c8e46443a682fb055d115622a80d321f523a647f88e902ba05a46f682631bd523a64748e3b04c6393a881c0d701650b96172843697032d2c0a38b80a1f703fc1834fbda3223ef43a650f78e9a03f4ac24b5796ae062ca7e50f581864a82877c2cb22e93e6e22e904e9e833d0470b815b1f35429e1fc83f7018a52da7f6c6db0dd9122e2458cb89e7f4a0c9ca870a9e6711bc9b243418dbe0e441a093fe9d7b15442d74eb788ee16ba171c9e913ae0b8c4ed4d299a1e34946948d17214e34c2118c2790461228679f9364831f3adc45083fd031e3fb40c78ebd1e6543ae9da94e106c50f8e1f195128237046c1de50dd804209221f1c3e30812105486e50e98c9216fc11c85d6a1cb1ae494e8aee89a306e426845258ab61492870d1b32a1e160275dc5bb1d75436637088510c2e1a1402a958ea1af45a48bb50d3989e141a846c28b2119405e42d90170fe13d2e2af858c95e3149c97e85d08b1b16349a4939e82633d2c09841e783ce2bc253fc25314fe041a864c63f03761a7a7add3b3240509d625082748f7f000c3df828d1eb543164dd837513b10d160dc8734862300ac1888344a1732ab40928a00a1630b9421e50a99d2a15e49ff41338aaa04cc0da95c8a14f13f436583ef0abe45aa852d4bf19594276694836d196936b6aad8d0e9a8b34b41b68cbe8e47120c3914d059a8a34146d6509b82064c5c2468302a11318e431d8475001d41ee045808705553cb606980d50d111e36045878c9d9b06041b4492787e6446423b8926829305247964e8d871646547668d331d1a1c320ffc1ff0fe941e663f82810ea92ed61aa80b695472ed41ba8aa317692ede0fe8bb699071594710413f894a04fc6414ea18a3e448a538c38b14e1316e2a68c5a8463171411846198c2e18623d5c0891d4107e623d81f8858b11cc3d5424d817a09320e6c2c5039941ce06782fe9f930e9c7e44e859d0a4f621dac2cb07691a66366869882f706340bd4e2d8a9a38b49a35071a7fe21bc36f83912be24d7418793d904ee3ecc875906785763a42405c27b0c5223aa2f6d52b0ea908ae3218273045643d4043809d03fe31cc40586bb0bda060499d4297a5820e1414b935c83ff09ec53083672ad611d40ff50638c864c1215cc2b926a941761b98b18a0ab0d541dd505184ae0b541dd473b8e761272825c30f26d541167a68012a0871c2c96b9400a077056c7cc4e639cc616ca81cc54d0312316a331c5bb0c8218ec331958282631ae409895c8a06f14642f7471d8aa21c72118c3110461409e02788328683523c9088340a0470e4436f833ca03b1accaec50178c8250ea800c64127213fa635b93b89fbb11bc9254fcd990231c41f2945c9f8b1924a324bb5976a0ddc55c4fbd81f60aba6dfc6612b0518d61c58634976f08140dd4abb976e2aea431c8631b7d3ec67d6837506e626f27d6c9ef06ee26fa5dbc37706ea2eda570c48315c13eae0ed9316979b4ed45e64fa3aa56) (q (ReplayFast.packedGroup 6 0xde0de840f04d600dc743882d0e561cc40c68dbd032a1d243b6818b03b23c0c084837b03ed072e7578fa7032a09ac01b872f1fb21dac0f9406f81ba513c037840f1f3101be042845f09ba072c807826b177201bc158872b0e661d243fe81090c260c6c1218259202903763d980e501ba3b3c26e8ea68297118435986eb0b32456c35d92bb009e00cc8a785bd29b216e429385cd0b7e04dca1b82fd00ae0664322868b0b06052c02792db02a240648d3815321e6131c8ee83311e5a3b141768f891bbe3dcc7c580590399052e0a585e50b4e103c8178f7d032a3c2a2f2c26504d63fbc81f45a7881e40bc1778fd282974b6c70a8e7f1bbe39cc6e58df50382056426e814a8b33118432285d10d661ba492f85988b432a3454c8a8f19062a222ccc64510a235d417e814488c304dc2d3819900ae1184a0085990e123a242d0837518f1168621485a08b3304dc32284610d3e17940cc80572802169c2d785510f0604e417e85988bcb50dc69c45999f0a10846ef458593a60dd450c4461a11616142d38461026e1a8c2cc85e500da2db22f2c06d174516861ba8ca28b33169c3c18139026e118435182fd00ae06646f285991bc6059c2d0942d0a42373a230c645026e17942d385850f06118409c85191f0d1c265858afb08522b8a351ca4714f9169e09b814e8b4329ac2828d5e8b33191492f441da9fe174a1abcb0b15ea2b0c57d8ae3199a2b2a17ec057033219146b585d30ac216f402491931d7a0faa0ddc25f1b85015e02b85a70c8a06ec384856f108a1a84353848f190906ee02b81370c8a030406a8571037616843ef861704761bd49828597239210720ddc64522421a9a02bc5a70c8a06ec17e80570e8a4994870859d0d4d015e0dd8645026e169c17e805721c21c2479686a085fb06ec17e938683770d5c0dd8f01026e3cb42c28bf08377191440d85a703761a8a17ed3df0aa6216c32293df0b321a9c755847b1f3e04dc11085a705fa2cec5d881db06cd1c268fd923315fd1a8e37a8199026e19142cc83bf0e121a8a2d3c3570196031cb07858080af015c9d245a18b324a8a26fca0106e62862202cab30d3d0d5e3228eab0de906ee2b78571167506660dd8645033216842cd86a706ae1a7a0ccc6450332229c34f41bb8b4a4f7a0ccc6450b4d04de83693db0b761dd41fc96030c8a21342e888db0d421a9c50a848f037641bc9c88bb703324f7c2a585510b320efc09b91c924c207642d1816709be0de4273840524c23a5c0ec85ad0aa204dc0b38a45121141be83686450b7617449ef85530a96538c012885a880b108c202506da0da16ec3229305263541b642686450b7618ec1498b58a0d70e241df411f86a2047a834c0af07de2e2282fc39729bd0886110901298e731cc1b15013850654ac9074fbd829e4fea08fc11f01bd216627a855f10b13eb6339957881a3034445c4f5d90523ac27aac127024a3112025c1b300960a3e07b828e86d707841b54045a322011276dd251032d202e1c5880a9c6718540a74e318b76009411c823b2c0a10d40184db38aaa4b049a7864120e5358612080de9a0f268c6408649019e3ec2640c5b90ba21da43494c3d93b2215465d860f142d281e8bc89668cbf053c32f8a07038a30f232fc65f2ada24ac7d64bfd87de2bd25b9cc811a0e36cc5b98bfd0c1235826b1d1ed1f792ff66b1911517fa19246dac71f28ca1a4c02a92769b67268c6b1cd630c222dca6d8c54f2695047e08f80ae97772eec6cdc56b14420b643874d8984ae1b749134cf3964e0dcc59f4cdf99b2489a52cc3c11c660ef20a6c0af05da05347b54a3fa10e178c878411f8bc2337a080c0c703b6047c01840df81be0404836470988f61c24a6d428f816647a2080c101051e464c718840f256241aa518c51f2235272607592408f0b11ec98b45938c8a53a42c9942f08f64fa43ef473794620db4506472d947e29621e9c10d1165037e06f83d320d201ec2108e3087a7037c20a874d1c610406718874d01bf037c83680c50202104c3b49068829706548da814a8203037c83689c920d60ff4a09906881bf040c82f80fd1c6203dc76d83d301be09b43c240df81fa38c4080901301ee3b6c081905f084641bc06f8f550e5a0a3c26483cb29b11cb6718840f20d50a3e20d906881bf1cb439b828f01bd0f4e07e8e310202404c06083d302ca56fc7aa4cb583224512618c6db293d2ed636c851882370d5408d4215842a3d7447d4b0995162cc409289de95ab2cfc3c0c375152d1d7e3af87808c7b2b5431e44f7aa6613da057d09d196a02bc5844b9d87160be40e1956d08de31cca6d80f70fe902be5ce80af0716008a057cc31173a02bc5da46298c8609ecab58a610c5233cc23a86871a97449427b4b9d9b66183c5ce43438c9209ec75d40af996a2c2423293d906861b7c65a91131b6636246da81731b6257dc6cd8565015e352a889c023161144460679301034251d21a1d35d186209e413b830f070a44441298342a2230e145e64c31996a0dcc6184f5b89ea3d6a887c6cd0c9e545a69ccd3928c1229e2d8910f1f3e4924453911100aa1072888c5b1221e3e7c9248416a21f444488985b1249249948878416a22716ac2a993fb03863f2222ec45d111944462d586f30c2e1a9c2b092d1221f49a43a3510789f24622881c55f23761dda74bc46d1d2d) (ReplayFast.packedGroup 6 0x764ad892512be9007e1748353047e04fc96a81b90226261c9e7801f05de4c5c28c848f01fa1ebca2c8d5913d6182c4f442ef847e044c09f92d5130e15ac2a58d9b0cf21ad42a095b12c62146211fc56b26ca1c4451086b52b2e0d7c2a58541027e4b540dc8113130e560c1a085188123024457a41b98ad6152c234846f1221044e17e8113094a04e2089c1b90c5a08fc08986d70d7d044e2a58331037215ac2a0862705fa04fc316811305de295c09a43318ad606e451087110d6a565c1af958283730bf42a5856b022604fc96a81b9144211bc1988ae483734b542b5854b0d6a15040dc949a866304fc2b5870f1b3628840ec87ab0d050bf697c8185027e4b54510846f1b3615ac2a585450292410c31393908293244c572413fa79e15ac2a582fd027e08040ce95970a8a1ad46cd8149177504fe2a5856b027e1ad42a09597066216ac644839d0e223b6c42088ea8663152c2b5813f0d6a150444f82fd0f4e0cc408991df05d216a41a988b30b1504fe17e813f02710cc6515813886530d641a342fd806e0ba42b5854b05fa15142a086b50e1e366c510835f030a4a04103868285fb15ac17e871114421ad4acb8329073a3222182c19f06090ca62b582fd0e220ba451086b52b2e0d7cac1833106520d0659188f68663061410343298ad60bf49b2854b29b90bf601b854b08ea0bf4990431193862ac217ec54b269e15acab1867905d2053c9c342ef8a32261a158c64f2205096645e8cbe848733845fb42218cee2baa0fbc83915a5075e1ba89d2839b0dcc500419986ea04da0c8c38b019e0464ada414b84421f6a09bc855015a04dc50b8cbb142618244ec40ad815a285c09bc60f13b102b6056814b006e04da0a5c0ad1412286c42a8a19006e3e7c5088cdb0046120c4df8377033227bc2128c331c62283a056ca090296286c3228f192582120c0c88a19141a02b488186991426192c1bc865715da3e920c8c6c323fa26fc6f394f70aba06420ccce33143104de5ee8137143506469d08a0e829700dc5084137826e282c50687bf0dee56945088515029628643028a130cbe3e7a0a5c4e3107a1ddc32592651426509423e94e8826f282c50687bf0dee56945088a170912182c2c68a19142602b650480ad026e30f450d4137806e285c36c915914160f9450691710fa61f1c4c78427026e15646ad854b269e15140c28fb0815b16e436c80ad142e547c428864524ca01543428515032213144bb40ad941228442418f190b72283434584910296286c48a80ad07be1c7c2ea864923da05148cb9482815b28345088a091e32120c0a58a1b274a145448a867b1086109436c8855015a283c0cc871f0c92341c80b41998b723afc1f483e714bd052e881864b0c9e20c42124137941a282c50484eb0d9a45c41f287cd22d6442c1f68c0b0df904261a08311297503763d8842480df2934ac883be80af0cfc36b9159285e16e448a805700de1c94342914f064e038a037d2eb232e12bc1f98d1f2969015e48a833f0dae4564a1786490e3e1da4342933d1a3d00de32294a100ae066432284610b3200dc20e814b00de154428885ac80df191423080370b3255547f780dd026e50dc20e81d700de0bf402b8109039a103c6f284dd1b9907362078ddf1baa178c0e640dd88c216643228037083a55540a58fef08c216643228037083a0bf409b94370486052c037840f01ba1cb452e85e31c6d037623085990c8a00dc20e819905fa075c0a5806f081e55540fb85e30bbe03740ac8e0a848701bc1f781f788c216643228037083a052caaa951f05da154ca3a823c83af453c0a988530db6075a0f9c32902a5072e17683ef1491052e32293e924ca1b64288868525760c9c6da406f8c8a00dc20e84610b32007403793e924ca1b642888685267a36d48a78327085901be00e8461006e547c322859900ae066409b810911a6453caaa806f0b6216b49d286e9091a154c35b8b5705861dfc350406f88c219146ba810900de1664469814b2aaa007401b951f083a04dc37393df2722215c74e82ed14a22ba432585b70c1208f49388b09218a0bec56d81270b41052e17e864508c21bc492f866a8213166402b81990276557a037c2fd08c219146ba8037026e1664a1b80570332234c7be8ddd1f063cf47b3933d229e555408481531e4e057c39684d9084201bc7c0410983323cf407286450db63fbc35f8f5706520c941328f27108e3dc201bc59908c21acc8ad86eb229e00dc80c91a72836054a01bc14b0b3211848ad86b30dd216f4a6c85b90a4e16fc17e8057026e191401b8109081e37946e684dd039a178c0e541cd9b0a35e42148d3683973fbc6ea41099bba1084037d25f1efd00de2c18645026e066402b82fd08c216fc2dc85990b9a149c35985bd22b6536435d92bb0066013c0a5914f0dc600dc03781090317384c0bdc1591be504260b2903a80df103c0a585830c8a04dc0cc805705fa118437185bf0b7216642e6915b0a4e16f4a6c914f0d761acc95d8033009e00dc03785e30bbe03740ac8fef1c1503766fe94bb1bd501be230915b0b7219149c882ec806f1cb401b806f07de29e45338429148501be6e48e131be638940ca81bd106a0a1414590131c8900de042868b01ba01bc20781cb021209ac743818d032a05ec5288f0f085600da084ced5032a0bbc1328fef2079)))) (q (q (ReplayFast.packedGroup 6 0x5760b383b702b901be0a987ab00dd1ece5028f55159204ac55747af8de2461421c47ab802e58023a3c3751381149e7048a1e885b0dd44e343d18c12324439683d10a4e49946488a5d00da0dcc606842d0b1e34dc52e8c911aae04ac28283e51bc65584736415d82ba2232293c6e90db2149a2f7c3731819176e2a982030bde187473186f51d8e012c1df838b06d50f462ed83d10a4f4e9422b8491279a3e6a22bc4172826429c40f44178e8e4bf420b43d18bb6115c1e885db272a420ca7443d18036451c4cc83d10cca465ca8f44578f561bc42ed83f727be15542a98457230a4884a099191085a149c3a6807723da03f41d9850f13aa06bc120835f1dae2f123d5c5db27be155437992f7251627fa21cd101045210e23d3c1470eef0fbc27c8ed91fae56547c0477586ea2a323b5c37316251d761dd829306c51d261fb83f9005e3c72399c54f0e591cc609b837513991cbe25186788e5b0dd4579472b82562972391c37516611c7609381368d3313d434c4345868a0fca384cbd90f711bf66f491588d8b1b7c5ea839b1552113c0ed90450e19148e2d2934e84c32ebc0fb852319d905a62b88f312961057613081690d8a05744734261927e3a7c13382611e8d1b160b487fa8d870b3487746a995560d8a351c19d02711a1e1208cd283d71a1c0f5469d8d3a097c13490108d3b4034131900a83d726f44f881eb13f11a1e5528bdb1539056e7cb8e1102b63cea27bc5bb12823aec34384f684130e2c543943d0e1a030c0fc82088cf313d45014305a8ea065c2a783dc833f0c140cf820686a716e469d89a309c617541a9955504a119c61b689c285a7084c169466b89c63f120dcc1b90ccb00dc247465f8b720d4a316cb09024e04ac54145e58c6a033a15ac137056a0dd41b989bb0bd2275a276c6d90dce2bc433542b5856a13b428a43498c82312a15ac4ed13be0d244f282b500a219144f086e9274a127c27486b313da26ac35442b58692499434589e5056a13b44ef89e109d20d244f38f4b13da383424883ef21d91656271872486930d24276c13706e60dd44eb806913750d264f589e513be13b44ee8f9f04660d2402882b50bca27b48c18c331056278c3fb859503c604dc36183751da655f44dd45e593d604dc1b6837313b6275c2d0c80b029d0d264f589dd09da277c42786450b4227b465d813713ce0dd436289bb0dca208c3e7943b0692278a2d0c6f7004643122ccc7d5220913f6105891f11ad014659e881318ea179427e8b3d11a20e2c2d0859928a20dcc83c8b2500a208aa2ccc5a1167a15542cc45a18c5a179446886d709fa16840678e8d0d760c5c32bc0690c924dfca5285d68c5b179459e88d10c5a2d4418786df06e60db45928e8d16b518b65d285e509fa2cf418d837306da2c945ad8f9f071641549a782f700e206941b345e5967a488c5d384fd02422cf41b68b5b0bca2d4418686cf0c5a08cca3c87930fc625f45d0864916d616845ca871725822e34aa38b788c5b25f45d086490b422dac5ca94650e2e4b045cd8b8d16f216dc2ae84a108524ada2f2c9a300422e9227ec5a109fa36cc40e44fd89fa2e942f2802116a117965bc85a109fa2e943328b870d921b9441187cf22e22daa27ecb79170e16845ca84fd174e17945b544fd983a2d6c5c38b790b422e5427e8b3d11a21b5c7028b5113d235ec28a957085bb580c16e4305839e0c12315c1bf139118868238c728c271a7472745e587ca1c8a0f9c465117d045e08b81f28b8b171474745a78c7e39020eec1dd18250a5e6318cbe83f3080c0fc424d8182093213ec2032bee0e149ae93d908ca0a5c8fc952b04fa05f4713909b0e3a0c0a2d0cb3d06e60dd459285e9152916669a592228b1b1c8435791668ad710bc96044b789424f8425b4527a442549c3a644eb9446483433844e385ae465c3248d1b1b6906e6322885103720f9c6da44d9aa523a62258c2930d423f7435344af9b4e33aa246c48d091f55b40e1846f277a46b45ce9300891b070c22c864910a20d54958869288fb0cc417e837b19560d0422f847186aa1162230c5b72795117e1a08021195910b68f68e3a8857143c06f4341966e0d0419882fd06f632ac9f4956d0cd20d343238c8085fb0bf4655837b8c1e2cda17ec33106f6329c0e282fd06f6329c62f890d1976008c61c42fd98be30e4198864728760bf42128c71193610a4198864706f6329c48686d90dd6499427384b107ca3f349ad87d302e61f1c402844908fa1a7c353864b0cd20bec310834f04de417a1bdc609166d0cc659b83310683182465343319e8a0cc465686d9068210ac1a6837a88570cc49f48cac86f719042388c8086a71b6434285d486632aec1988cab068f24ac7cf4331866217fc653433186620d045388f448683033c55d433195761b8c0118c1485fb4b045b942efa876293c0c288830c560d9a174cbe91d210b8e7d995fe85bb38c4407423f85ba0b8a0dcc2d728c904fe4339050822725a4288884a803f15ac00f89d1029e04fc08982e927f505261a793e8827f007c19f856b13a2248a089c2ef285d007e9e7856b027e4b540dc823f003e1b5c8ee956302261a5c34d848f1b0607640a442ef85d21e9c1a74113803e04fc2b592d50a9606e499488a0803f1e9c00f9593047d007e09f92d50226261c2b5801f018214643d4875d11ee) (ReplayFast.packedGroup 6 0x418448242198f9201f4a1d83751c0a37fc445889510921b5c6998559284222620d4c99b068206a40ddc375113906a63e4943a8327300487f8173084e136a0c8c3871ea105d61c6838e82e30dc4443415d8116023406480cb110105067948f40826b36941208ce8825300c452f95dc824718dc3d0863a8227117c09b8abd03d22ac2076c7831e71039e51d8da881cb425c85683ab203d036e85c8bbe80df07543c2403f86aa0046932801123d6115a01ad07f04ca39da008c01100de00fa008c0110c8a1ba497b86b3083a5184aaa8665047900460378011006a1ba435986d90aaa547c32e803e806b00442aa88732b7a1332008c03523da039ca8d80350dd203b426786f3230a1b6442f93a501ca38b4037801103222bc408992eb02a6036c532905309e2182453741138dd21b64037848f007d036e00880db0de103b626595bc81cf134493289fe806b303c932918501da044ca0980e701ca38b497e8123006a2f0c26786f325ed048e932941300de132c37a85cb2a3e00fe2488416806b01bc00881910de246140ae803f14ca00d42788a6f07de09048404113a4ca219a076c0ed24ca1eba076d41311f60042073d4b901cb01bc072854d01cd039603780e501da1af425291490aed03b637880e503224614ad6806f0022133474d84cf026a03b462d8547269611cc97581130cba1da422e9265105d044e9a5854707621bd44ab862717de45d462140ed80de039e89a86e881cb3ecc74d947f099d01be03785510bb6039c08980ed01ca3ecc15f84ce81db176c378806f0aa200440c8918501d9039e2ed86f100de15440c891850022039c076c5ab1fce16b41db85510cba20a493280371192420c24a80d701d9039e2ed86f100de154432e8191230a20a4008812307660edc932934f2506039c1148364824701bc2a8934f00de15442d98e63006e12540618191230a20a432e85db068a3b1c008926501db095c073c45d25d6487446940e580de154430380372b6501be2ed918500de055452695ad018203542d88037092901be9328139002206448c2806f012a44dc1fc874925fa0fdc84180c50036028407280e7026e104412095fb0a4d039e09c80e722e61eca072c13905da039c398406f827200440c8918501ca0bb439884f901ce3cac8c890f723da48840a386f31e3e3134157806e81cf01b427c8de281cb182400840db82ce0edc47440d181a237041328ed081a309ac0dd409384be349a037c23513ea3d84133825b1bc6301c7ac406b9786045c35f403f802206443789185111a0edc12e8a6501b6059c1f7806d02823b6473b403589f22892008c191056a13e401a80d10126048400882b50322461401f80e706ea051c59a847d03d22b4c2b4816e807f00fc19680d0806b004401a806f007e4d1c0688285002200d437882b5032246141d380ed028e039479583b3076e04947e58fbb116222d459a82b70d0237e40358123032605d475891a10a7a114c40a91ad14e5048e0a38f93175e073c1a088710cb503b68c2801101cf0dd459540e59e5604947ce816703d206548c88f5d0681034601a8466802300d415a8191230a2a14008812124ca1e9c5494093806a00fc2a68719130a4d2c81c40118de200d45419185150a0c340c882b5007e4d1c54780930252048c0088a911052154432d88150d7a12a477f8167076607f42404011828e1b5443f887d15a609840fb87e107921c9c19083230582087400891ab0bba091a049d347151e0ad454281471e5656b44148f910ab62a4201fc2b5006a18b409c8191230a034401f8b2b1506051c795815302aa2934072403fa30a1bc40c8803501a2024c15a862d027222e43e6879906ea2a140a3830d06423cac1bc803e80df46140a98a4d00de3a2a072ce8b002e030405040d1856a00d40c884ef01271c8c5454035856a064427c82b50322461493280350aaa2f0460893df00a2024c0a386011699024e6fc8ed9081e3f5a01ad265056a06448c281a9006a2cac59c8b31028e0f9476c83ef21b63f5c8a7815280731a3c02840358de2024c09080d1006a00e45b89185168a0c340c882b501ca0de41c5867516f903963789185077e00fc9108e18806b1bc401c9185056a34841d383b3076e293401a905c81a30bbc1d9944681274614932803916ea064415a8d210eed00e60d491850322499404982b5074e04ac01c830d169a1ddc0c882b50352461493283a7012600e4186812b0ed617a438b897d17022d241858b4e81271b4436a8b4c807304ac45c87d70f2e0c6411983730faa127c0c686b10b6a0864a8f80510072051c073934f162500e61b9812b11721f5c3cb83190eae1f4c3e380d102de05c40728039046e1dc43b7876d0e7203b4049931c8353499415a8191230a2cbc5a18b6916c204ac3d340e78a9e15542a98b49168a2d2c2ad8a07112d00fe9b1811706c900d6142818d1f963eec15b803f1f5249246fc80e7006a3ac2073c2a5239900fe15b818d056a00fc75891910352473414e8df901ce391a1e8ce4304ad06461e88b33056a06445b79185168e2d8c25b8b850eea0dcc4be8b1a896f49945c186d3061a16dc09583e5096e0dd45bf8a8d06e61c5c58d419187a21efc3dc855511864b049a7864103223e6c06747bf8f7215541e88b3328ea0dcc58d47b987a21dd459947ab86e627d21e8d26507a1)) (q (ReplayFast.packedGroup 6 0x6ee497895883531ec4451419b8f62264a0ccc801010a020c99c86230c3e25d4356852d0c9621dc49086490fca0204042852b131a0dd4a1d88ac80bf208c02f80011f3e08cc40089750c96020c30f852d010a4ce40cc887711e5066640089750f5a1e24042807f01060a443488373089a23f202fc05f100e066447188df010a020441187e50f6a23843d69311260a23920ccc8230f5a237c98894a111c9017e1b98823116a1e24000805f04663e7a0b7c9010f6a241a0a1d2ff12b1017e03f808300bd04a647c88dd0002053c4be8375111d02c67cf8000809b2f54298844e8003000402680b1111e0dd447c40b180020db40b8400180022474026800106da2522000c04d02860002054c12b16e5002e1b788ae80030004005836f11ba2362005c00111ba23e2004c9b70abe25ea001c6490e3d000600480b1000225f4aa04001816202a4004800100fe020c094816f001606643ac8eeb06ba000c21d82e50fea1b6c6374003800201fc001808308d2503c77381b71d8616242aa8b7310da04ac1a0419986be09ec0d7940f087505be0008009016204a4891807f0152000c4be8227286e10f421d819907b211d4a07822b29ce06bc0cd836121621b64296910102de29944b9812b0fd9066e03f80831dda3bac37d8ee08253020403f808307ba19fc13d8eb48163000403f80a9001202140418ee5098e0d7c0be8f051faa02c4a0781b71d9208ac09490231e2504a6042807f0df63c542378f110b120ea449e40b1800201fc04284c701063b941af8f0502fa09ec004807d0afa02c47899475108a08ac0d08ef31d920eac49d855d127902c603f808501063b948a1857d1e2a3c4c37d81f6815302a400084c7034a066a054c009000202a4058953b12fa089c21e83d929ce04a40d9855528a104a600481a528ea07c410c81e8816325f421d40a9810201fc04182bd281e3ad413d843a801300042a781851b6206cca07806900fa220c0c284c70f92514497a854f030a06cc44193ef0a864dfc35e82af17b20d92000c1290376026c04e82850152002400080b100fa0204042808317aa06a40fa95411fea0a7414c8295239a3fc47e28ffb1fd644047f9825b046e1dbc3c783ad05d507d604d809d0a9e1cf4a1d81f5053a15cc1b3839d262d06a699d827b062e0d9c1cf8220825306ec094858f0c8e02740408085010625f41828ff5053220ca094c129035207de4ce823512bd06a60dd81290352026c04e81f7127a0db41a041f780fa020404181f72676190c26d827b0d760c5c3b086391fee0d9c8448bb11fca16247fc41f7810a08744a8909312b106a60408085132e25144db8989265e15743f5883d200e24cc187941b06d20de414c87011f8a14b2094c1bb04ba04a44a2895b136e120c0d4837906fa506c49941a98a9e06a404d809d0102021404190091fee400c16881f508e6078448d4129813a04a20d4c7610fde554a094c54f00fa36c40fa874f2b12156409484ab29ce07dc49a8943035225320fbc1f7010a020c12f8959124a1b3c1be92c484bf4c440d487c1265a24c212ec54f037602740428083127a265c4ce825d1b6207d4ac489930a72193c99c94e7100a24b441d946284bb01f42a384ad048f12ac09442358102021403f89b7131a260497f93152405086610c822b83ee253210cc21d0432251210ec08500fe4bfc0d487c10fc624da10cc081131224cc8bf897a83ef0db449041f1810a020c49e8993132e267499c88051076305c49681850db60c3c85841e9810a256c4af8959212606144a841bb834e066e3e486f48333572447b84a7087905be76e8f1b0bce3c3a026c04d028601340b7801109ce06640cd886b026e221c37a81270a964c4c483419b8022139c3e494a103362124a438868833704ac989837511350666026816f00221444a44890082df05bc10e88a882df24740268553269e08620a1c7c927210136026819902de21e40cc804d02de262c48e87c9033625ac0a181e9258222a20a1c04d033205bc4c58085028625fa0cdc12b0a024c4a0b7c16f0f92066c0dd81f110c24b041ba884883e3066c0dd87c906ea07c44b092c1113107c6008808503ee14544d192c1111506ee0408085026e2414251855b240607dc3f388f50f860d3488393e90a59066e0cd88fd0022139c04280812a99066e04280810f6a1f9c3e8801109ce4d6c44b83e510b905be4b6890710d205bc4b1837511361f24960416f8022139c042807f025622e43e987d70f8e1d5c4d18929028e50840b781f112a10666026899b130625c400884e70102268c0cd892d0dae34cc2ac8198833726744d1892d12e2004427380810aca0666615886c809b01340cd81990f9250ec424419b8022139c040807f04561f24a1d81bb046a07a4093819b0eca1f44ac5837507ca23f211ac08500fe221c449812b09060f9425c90cb089506ee0dd8340845708ac3e48dfe845724043e4837528762252114c24102ff18b415a404d809a26bc10e88a90a9e266c0bf80cf045251d44d94229937206a44ae404d923a0874454807d1ad206141b988ef04f608ac99d8759009a297a10cc37311dd06a6042807f01061ffc97f417f835208641c5853b043a22a40c2901b25f24c240bf83670e1a004c0fc86312ac908761ba891c8433086409b886b2876221c36b89a31a6637fc47a85591202) (q (ReplayFast.packedGroup 6 0xdc004824f25a604f433687db0d6e071a09ec0090c8a00dc12792d3071636ea004c0092ade14cc6df94ed05bd00262dd814d1cca24ac09e8008829b55bc29994d90013053401b863500110536b018661196200dc2894009806e2afcb01866119620d446df8cbb2202037cab7889f029a02bc26b8008829b580c3308cb1006e0d1c26b8dbf2c0632ec01b8abf220255bc44f86610dc60d4406f90c121aa179c0a6424f81a6035c1c9866f17c908c611890e483e7093c0f94231847208c20fed3d90dea0474ae881fd12c9096e37085b9061e192499e86be849f0c3c232838505d109362539494849747b4a0985d6846f1aecaec400180020ae205dc001017508d600087428457516403e42278dc206b412785f280f301e4010807c809b00dc9ef804d0d89048e09180ae844757a4057422185aa0b241dc421d84460d8a01dcd67007508660a38c8c83b307640ed91dc83ff183c59a41f78c1e2d220ebcca128f6070465081d71e4254820ebc9a303ad07d6288801083e3578ca1e41e9806e1fc20f1c66f05e61a820ebd47b194101fe1c5807f144618a20e8c0131f823a12084c39110de0d3408441c1972207043088da2838332940e086492991070668e81c1039b268c2719464838336743048b9083530a24146904883333b7c199828b209903c61368f76807b05940e0819501e200f41b79208800b1bac35981a907820bdc00291c92bb100160d483c127d2268c43386eb00220744002851103323084150925f09d9066615a85e9001900164d186eb03a206a41de837907820bc417b801109ce1acc9f4942f08b200140cc81e30569066622c93e9134606a41e088670022308415081d70de9001643380df0bc20664610826500e20a840028e6083330ad40cc84988353004427389a327d250bc22c8681027e07346ac83bb00a20de40d482b50c02078e5a68b9f17062e4c0a387210abe1abc27241cd80221a040e682a10dea169422c81d78bfa13142488cae839b407437541a98a4600420ccc3e105b20d0a0c9c6dd0dae02bc36f86b706a210fc6b041718dae4f420b7c6d71f9103b636f86d706aa02dea9b86b5077a0eec07f804701da0bd429780b70e221524336882681db0ef41dd80ff0d6e03b40c940b78ae6306a023c3bb008e1b7436f9537077a07f47008203027e03fc36b86b702de02bc0b880b703270c0c163836282e3358456a416f808e0eeca9b83bd03fa380407f8f9f02de4d3c2cd8e35029d05be07f86b30606465c138814e816f080c291934f0aa213ec09c87b31ed5011e0b786df0dba04fc02380b70dbe1b7436b80df09e604a20b7c6df0dba1b5c09f80df008e04a41dd85590e220b341de80ff060619840a74129815e2fb4257855b0245011e36b80ed008e33cc36e86df0dae04fc06f8047077a078c076812902de090423f4047877a078c36e86df01da04a42b183bd03c61b7436f813f01da04a40b7817101be090402341718dbe1b741de81e301da04a42b1847d077a1b7436f80ed03c604a42b1916e82df1b5c36e80af02de0cc424d8c9c82df1b7436b80af2a16126ca864129827e04a4606814386e63242094c0df02522c6c1b98b32825309045e28373188d048e6718d61171103b635986b70eba5762073c5e3218502c62368faa80270e8c437839127fe3a549ae84650026093471340a7961a2c2c3278b0e8107121c158407d80fa04dc1b98375140201a44e9407d89be29542c2807d14ea020c53e87172a3229aa03ec4df0c9201f409b4083826e075c09b897d039901fe1c581ff04f623acab5809b06ce076c33b407d86ea4e444e9405f86b204e410580e701d900961d9820a8017195c8cb4009932a4302000c001004205bc30a8001001617fc29685c10106201c7cf841d09d6002402f88d48013002403e80250106017c41b816f28c6192c3d888ae80fb017c45d400b80be22ec02f8025106e05bc004807d28c6192c3d8800a80fb000403e86050a5901f602f805102de017c03e863f0e8a235202fc61100010096012807f00be1f940b78009074e000405382fd02e236c44828193120d029e831816e810b0b74167405f804a02c4004836d0fca05bc03e8e3100bd020e1b7800880ff0db4004402580120dbc1b688d8801301fc01b8009000218440008021004901fe03f8009000221d4884897a81030c9c5f4407f8c160002012c0011176231c364933e801304a401288230fca1eb40048085006e12340b785bb00021b8c0a186450dea020403f8083014e2d642998199024614dc75a419996b200043718143014e3e7c140863125d636344288dd103320d7c5764199810201fc75c8b151d8105be0a78000828700dc2f28022810b24644628649010a01fc1ba88a52722256c98c89968013020404293d9028624641b988ed0c920dd44529391030a05f44cb8989215200242944143870a4f642328001006e444406e8f9f26ba2f2c0c8930e81bb00dc9ec8465070a444432282f92602073c73886a680bf0204042816e804b04a441187ad004a4c9c47e402581ba06a402f82851046066440387ad010a01fc012939112fa050c4c940259182000403e880f004a38c41258f4883770f840cdc27b09ed03760d4805f050a208c0cc8807033603720d4c0010b76053a0cdc19b272206a20cdc8230f5a021403f819b25fe06ea0d4c3750351) (ReplayFast.packedGroup 6 0x48e00883b10dd617f435986f5098a1742080c4c525a60d8a071c14d0569018e09180e700f2191403190d90d19018e091807921b2048c36d86e900f2191477c80e72366543c013812925d6465c0a8834b05964df412794af020216ec3ad821b00c62d6429f80e28253039c03c950f004e00dc3228fd11ea61f7a091c12301ce01e4a8780371ea5048e0a480e700f246cca74802718de4a945768b58823f39e47ec815f2065039e0738115802217aa073c079004e191435386a108de00dc07393df022a047c26290f51b6a0fac10d8688823f4f7c03c80270c8a00dc428875b09b1045636d807921b21914353803721ea01e40738ef9004e1a842378689109a1d6c10d806325750406925863116b1039e00d91971a3620ca058c649258202c203cc0790163042401a40798c92346c01a8dff0b762032031d60321a500ee51f85e10bbe41f201ac037008200d4031864917a200ec774955115fd00ee01a8037008215dc5e880dd019a018c32486bb061e0c5c2e98afd029e00ec1a78d8d02f2293ca5e8d1b0b26017a031c0c7019615fa026c36d146900d602080dd0c9200d42e98afd009a018c34286b70db21b8403c83cb07e6520c88c80d70d4a0a4c797407986a2037c0a790470bee19a43bf8d771ab2098c8c99099080e425a031c035009a19242e9804101ba00dc5788063029e01e40588d1b01ce12c4972836281cf0d4428984d728aa02ba058c649083a174c258875480f3037403180411ace536c9998d67006e124ca744063806a2bf4324804101ba00dc18780630162346c1e791c729ce0ce419780230a26092c03c40b187320c3c4d08649083a2bf42e980dd006e05e405883690302047408a810f29ce1eec073814f0371039e17d94af053e0aaa058c6490962174a03cc20b00f1018e1878649006a174c02084b106c50136066804d04aa0c3c875404d8c92107457e80cd009a4ddcad183630eaa0f2c394404d8c92107457e80cd1342199a01ac0b10d7601341b182770b7216f435986b900820374083814f006a37b4938403581ba0fdc06680370c9202bc031823b0bb20f7c02483e91a52144c26b8371152e2ff401a4063815e0fdc0318b11069609241a89419024502c635d804d06ca411c3598041006e0604098949f0045013602080dd006e01346b380b1129630c401140b1832e010406e804d1ace02c401b80d5018a083ca3a80d70b721acc35d86b9019a192408380e706b20ca4617942d002e0da489384b11842247c86e902481cf16e435980370c921ba461884c50ac208ec25880c5224e1acc37485b90d72035c083803701aa037410785bd0c9230c455084c509fa051446b846f0a1a186c20d8265081e41d2058c6bb0b721acc35c80cd01ba00dc3248dff0a9240646188328809b1aec2dc86b3175616e402086bb0586411c35980dd0c921a8417d868d072e053c938811e8083033406e80370c920a140f1804d28ea053c0ee80b10b6a1aec35985bd0b72411c1e3817b2352083432580e70e1e0e7c555884515424d341d080f7055e0aac2e6817906be01042c78d6d06ae0d4440b812901bd010601b8557020206bc086814b06b2146c02040e7806e3ba42bc40b183ba053c01b864901620e7c073870702f615e2073c0dd029e0774058839f0c92107457e85d303c6033401b940501ce1c2c12f92d927ae360c07b82ab06b61afc87292ba84bf501457e8649006e03740a781dd0ba602c4073817b073e1a9c00e884481cf039c382857b0d3d02c657e86490ba6078c06e80370f3e02c4388870f0cda0fd407340b1aa6e19242e980371e9a02c41b38293293102c605881db15fd0836350870d17521c2a0eec04d0e2e03746b68fbc83734724106822a81bb03740dc847082872f9c8e741098c9216ec13d931b250102e605c8d1306da324205ccc91017204242f78c91272e1cb2084c0b9192204240a18c0d269615543964109992217bc05c8c9126961ccc9a5897d0aad02e612f80b91afe36140ee81091b1619241308dff1af2199469b894f1b0d09866ab8d7f1b0a32449a78d3706ea2bcc2a78cb71af1097e648837304be30320eecc9106e630340ee8d7f04bf19241ba939115e507760ee8c9106e63034324837525822bca0eecc91015e355c27f802103ba3e7c119872b1da50426648810902960dcc7908c0c846b0db40dfcb53037e183c6864097812e08d212ec6bd132107160e2814e837f097412f8d6d04be331c5a981bf1a12343c1a8814f105e358212fc04d04bb344401b8b7304ba157c681425d838a342c01b8d11037e342456693e30dfe1f120e2d1ef12fa2b320dfc03718b206fc68581c5158d06fe30a81bf029e343a0dfc51524c9052ea1780270cca0d3a091c3510245040627393a506a22dec06f80af095e090466e8ce2804f009c0a581010012191401b8af117ba135c28983552182053c834814f0c1202ba05dc1bf056e18ac3b680ba829700dc00480cf1d0a052a127c4050d41009e0138cba838f491c96885d882f719b476592b4829b050470b8421080e05ec6ee41018202052e00481e881cf1b7436b80af0dbe0d4442f841f01be1c0c09480e68203191408086b30ba6002435b814a820319146ff8100827b0cec2c84101871604f401b864509820f9c1f4870d0e1e19b42bc81df2a2a547c2df8f7b020104f63228dff0c8a))))) (q (q (q (ReplayFast.packedGroup 6 0x47d41f983eb028a167424a869b26c903ce36186d7262e1c2409194b119721d02007d56326ca1b5c38786f501e64c5c00780b3296103ce9b286d70e1e03541da858681b33ab40a74043808638bc9a740ab880e427a021c04301561bcc1549265225a004436b93b51d260d3a021c0ab0aa2154c37985a31f8a010c36b8f3f204e0512055c06301b217a48c88511003e1b5c0bb816901e616bc2b780ab009e192441940ab8dae1d440a28e0d0dae0c4c05583370f2902ae7e280ab0d0503ce0bd80f282ef167407b8f33092903662f4878d003e1b5c06c85710ade1d445e48a6d262d053e0a780631a2a2f5c0a789390202180405c41018c9216e47e2871f019a1074333810124ee1a4a0a7c0551a2d01c664b812515e9015602a807082372b7c5708b0080e31844305805080ab053c0388f9f0eb601541f58109232d01c603c8f9f029e19142dd875b083a48346ff8662806b190465a811a804300d40bb81b9006a01c437b819b03ae00840e9837a804306640e18197090600840e08219189107060cc8483004200d403886f70386066c0eb8197038a051c0fb4021806a01c40e1819b037212440bd8021032e004428a8555178230446fb8141083613247e740718042065c0e18035002206e428a8555178206640e0857700e231241a08c8d2a86051c2418fdf03bb252c248407180e2074e0dc8021006a004428a8555269e5332038c1c5033200d400881c10abe120c0dc851500420dcc4a58021006a00440dc85150aaa15dc0cb8bc109223f7c0348070838b008401a8011037214542aa8373269e30220e1c2b5006a018c3078a68837300842a981b9026e0dcc9a789f6837300d4008851103722dc430780631ab906e60cc83e5037200d4095801109ce3f8c3eb83730eae070c2f480208387065c58e80711aa906e60108553166a4f7c3078ca0833306640cdc0630069066669f860f16c9065e01a89a3033105de0bb8196808b092c34086f3008906660bb8035032f018c68c860f16a9064e24f8599117105de01a806306da07fc650417187ce0fa46274071978e27dc0a38c08806b05c4010897d006a2ecc1b78c67006b00840bb803500e2008ca918021006a01c40118373006a2cd43068ca082ef00d40a7897d004105c60a78035983e00844be80351b42183c5c74119870a033c99a91f902320c3c9ae93d91f461d9c0c0827d25f505be325865104450086010837506e2317455180dd194205bc651860d166905be06e8ca1134619ac59a860319390086551802102de2bec0318af9151e19ac3018af681db018c79086490cd603b20b7caa300f22be43068a8e80432ae456889a300422bea08dd5a32bd104061f382d681db25f40cd40b78dfa0f1203fc353150d01be101851480c301844b7405f8a2a0042023c3151109002602380090c824e4402f8071008e1adc042885a80bf002402386410d6e4e44042816e808f053c02386d7001200dc14b89fd0dae00dc14b85e902e1011e02380090dae017c2128c370bd24f2202fc6d70012007c02390910dba02bc36f86c100fe16dc00f80ed179e17a43c840478012007c36b90910dba02bc01b86b7050a0dcc6518259084a16dc63c83c302e645249c3400980be011c0e2805f0d821b7403780090dca208c3e780b7093e17fc05c400980be011c0a7811b0202127c00487a48237053c0048c62820301bc02f810106da1b7c0238cc50f9e12d40968047029e002468c92f915b1040636084a10dca208c3e780b789660f7c7a44009816e002205fc013287901d6009952c80bf1b5c02f8075052e02dc013407f8c062cfa03ac05f0dae2cfc36e8603015d017e36b86df00be33ac03a8b9680bf017c36b806f00fe0dd472686d725f2533c9c3868b0dae443435b914902e60dcc0bb947c80ff1b5c36f807f00be1b5c36e80af0dbe1b0435b808525f2424405f8603174502fe32685b7017e03b618687dd10064fcc3018b6c817f338c672852519ad01fe3c880750f01017e36b805f1ae601fc33087b1001101fe36b803529c9017e36b86dd015e01bc36f86c10d6e017c0288cf51b220c3424f807f1b6e16dc3ee88190d62200c3cd87d5063e12d41bc927d06c64be41378da1278a353a03fc6d70dbe33d44da80510dba02bc4178d6106a201fc4fe405f816e002406780ed0dae017a05bc0bf006901d6076819280df1b5c26b4013871654dc03a801f040608140098d330e1a1d44037401380ea05ec1c58013016d02d6187906680eb05ec1c5807527fe02dc69940758716578c080811b0dbe21bc05a830f15520ba40fc8075038641c208dc17b0716046c0fc870d016f02dc82a411b8716578c08d417b8dae34cc00889a30706167c1db838b22ea084c0e9810117ba375c0fc853b0a9a390c1a28d8900c61b5c6999427041105e6a7a909882973b7c0cc88251ddd04062dd864110160e2c426841d241a0872038c5a10295011e0bc81010dc60e2c0388355008d01c60a580dd071604046998e231bae3d341df81db06ce01c47cf417982021b120a5c0ed0706074490340ed871603b205bc3b7016d04c687e870e82530e2c5c5943d03e201d2091cc9f05ee15c465e4101871654dc29d86e301da04043868355061e2f3415d8e92820303b419e40e7806a5312031c06301ce191401b812300f23be400882f50a2a2bb437a8b590201) (ReplayFast.packedGroup 6 0x4be1e2801d0b5213248c9807d28b204bc05792b1059200dc24e8ac0825f16a42649193078a01f4a2c9019256215443008037049606c41f7812f1ecd0b2601585c502a5096e8c9825b1cba103c95890c084b7464c211840b2562395a0f1c519176a1baa0eac1d50e29076612d81d90ab6078a163c07904dd0b0e28f85808583147c21d40218a86008215fc54500410af62a38020857710cc0104187830e008215cc43500410ade2188020856315b401042ab8aea0082152c573004106260c48020830b061401042a18956008214fc54f00410a562a680208527152c010411988ca04620efc9a30cd503be0ef89ce800303bc000428991963eb2143c0031c3d00d601a882e820f337c083400188b60002025c6f3009507a60138c34836b411c74641a98c1e06d203cc079036a183c14b41038b6e1b2c23084290942200c61293a317bd008e013802281f3180c057408b8512022c77182871de1022e0d4908c80930df45a34041a3221d3403b80f90701009e01380490b4e0102024c049006e2f9a024c03721ea01240458103008207a2081ca152ade040c6cc408b8716004ca1e8e4b1675012601b808901164a9c02487f1254e0102148cdd304ca3d1a144d0491daa0a24827428d862e3b32106c20d0439088e1b681e4841b0db4111416f90ca008200fc01f0ef6083202ac05502dd0a2e02a8d6480e3015403840e780aa039a06dc05501b508ae02a822a814f0154053407d80aa01f2048c055012102be02a80ae84fb01546a2427780aa36b2138c055214909be02a8fc884cf0154682426180aa1e0a097c055025d097e02a938684b70154a81425980aa4fea12ac055107d093e02a88aa849701546c8424980aa3492123c0551a5908c602a8cd6845f01545fa422380aa31e210ec0551a01086e02a8a9684330154571421580aa2c0a109c0551619083e02a8aac841b0154695420980aa3342102c055180907fe02a8c3a83f3015461441f780aa2f8a0f8c055187d07b602a88f083cb015469841e380aa36520ecc0551b5d075e02a8cc283a701545e741c580aa2c3a0e1c055177d070602a8b268373015456141b580aa2cfa0d7c05516b9025e02a8af480c30154565401f80aa35340da8021035e06e42f48dab003e36e46cf806100fa025c6db84870e5e363a04bc1af016206e2030c055084a4f2402a8cf100fa4f640b98385035e17a48888dab00aa06d40108db7074e007c6dc89ad1b1e01847ad91ff03da07943298655012d06d602a81af136206e4649874f15fa153c0c28889036a091c5d641b980aa3a2458541af80aa4f920cdc35500e9007e02a84252792015400f84250bd2189200fc055003e00842128dab019e35340348d6f00120db46958d330ab22fea00fc055003e033c2a78185084a50eca388013088a06ca0ccc055187630dc3278c3e832f1294010418fab460954287911681d715745b940bb81d602ea0bbd34f019d05c6014825a82d3233c010412991ee0082091d43b004104162a0802081f71ea401040f181be184430480af07d203c432280fb06a903c61f483e701be184430480af0b72007407881050aa204a477a84c3024503c61f483e701be184430480af0b720074211816909221544094934f19f203c20b4c423084209ac8429041098a56f2094c4bd024733641aa41058922341471c40ff87ce191475940fb8b723ed493b81ac81e705c428340cb82f640a2055c1450b3a01fe031849080c336e46a38d8e80af4f3413e404987160d9a021d447004100a64d0830f04624daa00ac36d029d001e85d90b50a423ff2001c057002a00a40038003028a4a0c93d802f003608f4392401580ae15bc2b891f5002a1b0ca7d4015a74a464401480570b3e15bc00385110006007c8f680950086451c03b80170036005421b81af031e27d47048a9e8087012420980ab080e010a024c0490802428482c828d1e11012678690a3051a416a014c0492322000c024822f018600a2024c049274a04ec288914f00ae167c00a81ae80534e9428880492002432402b80630276165c2cf856f0ae2001c00186d7262e01841808105009e4aec03f801f005101fe03186d71c7e0d745e94061a74a1444024900100c61b5c03f4049a74a015c288914f242204ec966859f000e000c00f8061018601240799413232e032a079d3f12826018c3ce404981864fc4031813b07d64a2c02481050602032e03186d706a629fca1780cb01c501869d285112192015c2b78571262e01ec36180c900064fc49d280570a22453c90892cd0b3e15bc0038395027201840a689f5026e0dbc4e140cb909a23ec71f83b10601015e36b8d330dae015a003d3a500061b5c2ce870f26ca001cab1812900af113c93840078716001a021d057051a3c1a00ac01f03b2574437c400f9c0614847344003a74a003c8f680030b464d3a001c0151c1a0cfc3b48002802b148c288800f002a154c9358502802b007c288801506a600a602b8148802b144409c806300c2060c30082ec801f003c7e28e0c801f4e94021800f0a2203d408180ff01f60bdc17d80c1028a55548a788b31f8a17a43c5815101c601840c182ed109a08543268a50801f010c361800f0022018c183400f80861b5c00785970e1e00546e382131c3900563798c8f0d860e7c98b400f802a032c2b7800e802b144407980150052)) (q (ReplayFast.packedGroup 6 0x190409140b180ba15aa057c1f706da070a051c73f27221d8c0ae80ce81375244010407d84fe18ba004c05d04be4b04004838300fa0d52043c05d04bd011ea0a8555030a065c15e804702660ae40b6407d80ba009c4d0811904bd01a60438bf280cb0a749e0405d92fa02c403c805d00ca059c03e8069044601e40d7801f04ee10a40ec827d26c21b1a03ec16700ba02c4032897d003e01e40d780f106da0794a34814e80f70da41b381e126bd01960b385e900ba4194034934f01620b2403240738852040c07593e280cb02bc03285e901621244133835509ae147486640658bd202c432493d9034e06940d0896500fa453417b807300f6124413384d70a3a3a0481a8f1721f23e34036803c80bb192403286f525820a7c004805d1a6501960b3805d089e0d4405e80b102ce01740328649272201e44be801f0136031406a8e1d055202fc0579101014502fe33e9402813702f4324809b01860aba04dc64902ce017405e80bf12fa0b0405880652722026c24b931702fa099c064c107218d030e32480b102ce25f4160939100f2007c9d4820d06da10a41238a9b049102fe9c880c304fe0e7415486a9059a1adc38940bd82ce19249c880b112fa007c03c80bd01ae09fca7582c1019102f611c80b102ce01740328649272201e44be801f017a031416080bf0b721b74064830f17aa06046cb8afc81930d441b6821d049210a412384870922431a05fc23902ce017403c80af04a6113c1a8828b1ac20db410440bd847202c40b3805d00ca19249c8897d003e01e405e80af04a6113c051c3510516028c6b08230817b4e4405e830f289a465433e40bd860e0d4414582510922099c8e4817881470d4406f80af04c6056a032c649011202f4064907b293a0c1a02ec0b10c92017403283df0ab24e4403c897d003e01a40d7842904fa09dc95987e904e21f1c3fc40658c9225f4960838b017e004c00495370262327c0da80a3046d0176058864912fa0174960838b017e004c00495370262019464f8cf7014601ca02ec97d024a19249c88079003e02c40dc805d0852031423b846d021e02bc03991c904ce39f486f840321cd01764be801f037210a487481250c924e440588175010e027404d849704ce437c1f2827715de01720bac1b912fa0494324939101620d640ba41b980f206be1b6821c82eb12442214167853e4d3a0adc15b08c22004408827d184609c20adc64d04f9043e2ac810f0c9a0db4123410f8b6e388400a40f7830a0a7c15f40f5821e56e2077c2930de9028e1c481db20d62f2c1b34071859202ba032c0090e19015e02b93d9030a09ba02bc255006e015c032820e80af0a4c101818501de06ca01fc50507ca12e200cc0370032015c0bf860f030500660908037007e17a410185530a1216bc07b805700e2464405195cf0032006c07a834d19f2125488c8e2911f611bc2fb82c9056a2dd40958b3881eb00fc02b903681df080c2a9835500e100fe09082030aa606c4284803f018a03d4a9380ef00060daa077c2030242142401f80f507820d542f48037279a046201fc1210406154c0d880370a1203bc01f9019232201f4a2c85e9279a055e08c8354824b11cc160403f840614242a980710aa600fc2ce8c11040606c480c93cd176217a428483b1069a1b9c95681250b8623ec94180e2824b143caed82d50f2a1ae475b915c81df048401b82030aa606c42f48509077e1d9c667830303b606143108fe9058500fe101803f077e142430e82030aa606c40ed8e6301ee18cc0088cc8807f142430e80f70aa6080c73193cd02ea00fc3194057806e015a06dc0dd04dd01961b981b880af04840fa805700ca0cb4137407187821bd407a82a314b101960fa85510a12080c8c881b1203208aa02bc0db0aa203bc2d781f500fa0d548f5815700ca4ffc2a885af03ea0484b1886b50d7a065c9ee815b00ae01c42b2812482b7047c0ad8dfb02b2386a0adc121080605940ad415783ea19641aa40ef83ea055cad6833501de0b242dc80ae82af04840fa807d02ae16742a881672c621ad435e8eb7035e05040e0815b082a25e20e0c16502b237c41fe8df2835f04840b3963103171ae48f685d482cf504c09092cd03ea01f40ab859d02821084203818a82af154426a85b30b5a464cadd816681b7055c0fa8203065a0dcc06d4157840607d4163412583ae04940e2412f9f8605648104107a19e14847ff408b81162c8207fc12f2a360f9c1f480ff0db2041a097c01d2a361cea083c5b9003a0fcc34280d7020d03fe36c85b90e52546c35f40918496019436c915900fd022e6e2840f0115019607f806506aa024207fc24b1f6a173c3de40f1852e0dd42f4821280cb019424840e7852a0412048c12f04b5019612580230122019406e81c080cb19140d78fb500ca0db40734091806e092c87a8617232602440ab80ff0bee1a6c078415787d2092c00e821f0cce243a078c5b9035a1df2048c24b00461d4c01b8be70c8a185c1f49193004e037411e92eb043e03c413182651f6a03fc1f8955102ae1a6c71e88b71ca20242125c2cf015e092c16b860909220b7406e81ae85bb008c0578609038307041bb821a85b313c488142d7859e0db403c836f03850b4627a855f06fa1632167c06304961242164c6010c120142125c24b016f07d405b424b815e1804304803700a1) (q (ReplayFast.packedGroup 6 0x4bf4a2d8b32817f002409b8005002214542f482030aa6304405f91d5266a1bd4069940103c2036c2c5813b088d036e002847724f64a24a28945881a74a8c67c40bf8012001400885150032080c2a9834d0dea02fc06580f90126138c3928092819700246088005002204ecaaa844700c638a447f8050817f00241a680110dce001428a820300061a2c04984e30e4a186432f95551c56094205cccf9138902d60ef8008815737642048f6681530014410409f800a423a049c2c91966183c59c4091815211f2045c09305210016045800501fe0022045c0090116004400284c5269d022e00480910116018c5f7408b8012004400284bd01561b9c04880c728264bf41a680d304ae02fc05a80ef0182027c06a88fb03d2014405c8601011502fe00481f517cd024600280910012004400280ab098a1bd42e786e7097a02fc1d883e707d221344a985ec817f002400880050156131437a85cf069a10e407781f503220024055834d0022055400292fd28261b9c26484bd01de07d447d82b501c644f45e4813d017308b44268282816b4bac1128ca8815700240ad80052826002400293e9014302d497e80da811b539c004402589160022009cd9900a90016002807723da004c26986b90ba9004e00291ed0de61762002c009002203bc00986b50d661b9c00280250de61742012c4d321f620242ea401380121bac0fa801101de268c00986f309760a5401283b7028644f47218a4d019605ec353922700d6043c04683e280d744dc1f9800f005a02fa012c009002607d40308009052a1bac4d180250142047c80c95ad00d6003c1ed88cc814300943798d1b07e5009600482950de6268c07780d502aa047c89b8477001e56e4016871f07ed008e0a0807901e1004e00489a301de055c0ae8013023e44dc1a2847700aa0354055800f01ea134a009c00902ba00444d186eb02ae07d40778025076e44f4721811d021e004c06583e300460234a3a86a503d21ca42fc86b91a81008ead18023244d02367a185f70076028404680b9028e3ee47d78c531fc10576004815b83ea0182055c009002207d4077913d01aa129c0cb84bf10e2056c93d80aa82b7002400791372a76043c1f1814100f1055eaca8bc309a5047e087802b8056045620d84011ce9043e2108413080e399a015ce6b1f9e40b40af82b504ca09ac136907720b24664850400f8212003c087841b0056381a087d0df0a424012007c4210826003a084c0f10842104c73740f980c60022078d0e308363a0a077c5550dea00240fa834881cf12245b340db9cae021e05a8086816306141b240af992a319466082d118a1029e9f4800881334bf48418099215502865378a7b0abe02e204cc415215d01e603c8a6314ed01e62b28078812f29ec2ae8a6e811b02e4673855f19dd0226309925e810f108485f407f89ea13bc5b940798aba296a038c1150011018603f800880bb0fbc2b2811e8013002404340578112023201bd13700a9008e35e87d8803f297c525400980ba007c0048551269e002402b801f00120cb40048037004609bc004820306aa4cd48ea8ac5199e33e416194008047018437081f28013025c03c80090046018403895790c9602c41ba80a080e3025c03c802300e1025e004826e80470374011407181620dd40534061821e008c0384055832e039a014c0d3230d007e00f81a901b5007e00f80af04c1007e02e808701e200a4057837500c2007c10a824f01b61a2c05381c504f6190c02a809705ee086c07c95790ce60e2404c8367055a05cc0c382330d561e4ca3c409781e2036c00f80a70c8602bc0e2827b00aa021c01480610d9e1a2c9298273013208cc1bc887a803f017407880db015e0dd40e282190c9203bc084801f28d2025a081c3e522a1036e0ab808701b6040a0abc009006e040a099c4ef21ae1d2a081c08701630a5c1ba83730162084a043c08704b1017602e825f03a2066a02ec1030052066a004c00900ba033a098c71502624192092c4bf033a0324073411da27a0d1208cc0b90aca3bda05ac40f080e396a018c0311caa1024859403187fa105472b4029850a268c05893d9070a119408c86e1005204740188d3325e63ecc05a411d9f8a0462014c0290233268c087c0dd00e100c6081935d17960a6414d827900ba4f644d086e104c204e411d85b920960b8c0fe811d09ae145c7c8803103b20a82053c05d0206037405380a181420712083c29305620082050c215012e122416c409984f655ac530847506ce190c0ae8099020e061c050801b1199041e13d956b14c211d432182891a95026613d8363062e0d9c53080c1013256e415c8a5e8207017412c40f1815e09ba075c1850041030e8558403215902fe0e795b8814737842078f7e8047008c137402f9f8643340b181611cb6477c810402b9cfa148474140098c8200bc2dd805d0012028c091884d083a00ac11e402f80ba55a2015c02b005e172405f408d811a0af2057c373015d02fe01882810c7218ec05ec475119902be02e80af016302c4800805d03da02f408c80b10406479c058805d045e07b405e811903a607fc1bc838b03e2066436780bf23aa0b6c24285f0817f01740f68157017b422c058c05d03f202c4241822e81630174117805d017e00240f880bd016208140fc8bf90aba0f945f540bf80ba10ba05ec05d019e) (ReplayFast.packedGroup 6 0x5c07c8032809b1454017c005014e00bc85f8017026e019c1f7804c80cf001400b8736805f002489b8511002e4a0c7068d71219d005e00b8e5b005e44dc043402f8012019c810806f002e042c01781ab00e614442cf86a301920afa039c00500ce40840378017021600bc0d585150416503c25f8125033a075415e406f80ce4084526806b90a60022033c0171cb605ac0b28ea3219a3da41e9810d0b16484489b90192b7e032406a80fb28a20fca00bc68100ee451c3a68f69002e03040a8812e80670024037806b1ed2019c3768fed0db201cc019909880e7002400280030e825664433815518de434418e8a29145a1944513406f800a08fc3db406b8bd204e2033c03300ce4262019c005056a160c170806b23221a048a3874d1dfa408400b80330182065441a8151037a3f0a035c26d1cb5019e0028515060217a40028671026d01962448d508027035406280d708da004a01bd2cd006d011e0028047019d017e0028b5e805300142aa8197030a05bc15e802900f611cca21806480bb00146be403fa82601dc0944035800a216a015c005069d00663b4913707e6006c1ea821100d60412008c00506e206fa002c01901ba027c1ba8009006a004400280190c12077c583401980120014008806305fd001600480630012017c01a805d00da00fc037855318220d345e082030bd24e4400c8011000a032c03383e51bb6514405489270a6a38a408780b90055019e02f85e900220dfc04f405d80be17a4008809f01f23bea01fc00900c6017c2f48011013e0014601403580120044031805080230024037834d013e001401a8011007e0dcc0768b18807f002403780110c8200d4002809f06e603ac1a6860301da2ffa008c05d006a001401f868b019e4d3c324829f01d600443bc860f16c22ddc5ba807316f90046004801100de017401f80cf0c9203ac34586e705a5017601a8005013e240c01a800510c619240758035000a027c1ba860315cd00fe0048019002200d4002803f0bd219246b180b502722bc492f860f014612145b0403f8c1e001401a905d013d00d604f803f025a04ac15a80350c9203ac0698009006a192409184a101d601bc04f803f02560ad400c8121069a0044273805d07be47643e687cf0fc61fcc0768603012d0176324806f019a17642e8823b0d7616f4823899f18fe0ecc0334035813e00fc095801900ba027c1b9800900de0d344fc89f3090e033c3208b59006a1d6c09180eb1d420f3451880bd007627ea02ec0050f56027a01fc09f06ea00fc03a860f00b903ae0e6800880bb03ac02e80f515120024324809f0246225c25081df0f9a1f5c0788b6880bb0024324801109ce01742f48123094245dc0ef87cd0fae2e4c078c79701e10176004801100de4d3c324834d1522077c00182930a46165c3b98a9315322a346b18af100b903d600480eb0c921a2c24380f50246077c1648a9281eb192404f889709421f4c3e687d70f8e1e5ca3c80f1046617647e2884d07be11245cc40eb80121924037834d013e2a142f4897d0246077c5a58b43169e225c79a8b4c80eb002401f80eb00ea01bc008834d09ce00149a7897d0c920a7c25091770f9a1f3c3f187f301ea36d404bc0090022139c5218a6f14f2259c21487a3012d03d630182b481e3027ca3c94a30e3503ae004809f056a0dd40ef80d38c06273203ac009013e0dd42f481df0c02273201fc03f00ea0024008806f0006027c1b9834d0dce0014307846716362c4c59482030aa6064c09985b5030a06c4088890a807f027c1b9803f0c1e2c7a01fc03f0c1e119a01fc075013e0dcc067860f162e0f9401f87d30f8e1fe42138b5880eb183c15a406f8012268c053806f000a01d4176817f00321ecc0698d6080eb03ac03a806f000a04e4053809f01c637640778f6707de3e52069c0a700de0f4406940efa5fa420c7b284151ed101d60048075000a01bc09c80a7013e004428a801901c63764036842c81d7002403780050272029c04f80e31bb201b44d1813f0e8e037a071d41323d61d348a38f651ed2031400d83fd07f63d9a03ac06f014e027c7ca807501b703e4028407580de00140bf8139014e01d404f868b06ea119c54c8649037619447b740d38442095a05fc29f01d501be004806f017e0f04957805f000a3e8202fc009000a017a05fc009000a004405f85e90a2902fe1de83c1059603e48c7800901f20ef41e08a81000a004405f813b25ba17f205fc00927d20f0407c8cf9199e0ef45408005017e175c37981b728a20fec2c540bf878203e46678cf90b7a0fcc2c5406f800a01bc008409f8012001400881370a2a006405f813901a60d3404f9413229e018c0a980db00da37343078c95028e314206dc009000a0044069834d017e145400c8003026e2ccc5988b41165604cc149934f0bf5027e00480d3069a001405f81390022145400c8003026e036c5998b311682027c5958133028e3c9480c81551786041a06dc0090022001405f81390a2a006409b806d01b6376c04a91eb1eea101c7bc40db801204dc036801101a60d3400280bf0272145400c80db0802104c6ee8de10b2a420a06dc09523d610042098f7e81a7002400280bf0272004428a8019026e034c7b2809f00da376404a91eb1ece0ff47b440d38012001405f81390022145400c8137282637649f4806d1672)))) (q (q (ReplayFast.packedGroup 6 0xc6000803f097a0144a098049004e042c1cd8133023a00c43b48d1f02de23ea028c001007e042c02884bd098a03cc28380c700ae0c9401840518006145201fc003004e124401f80030a2a05140b28051049a0fca01fc00100061454024802702161a0401f874d244247b402080c100620cac34e860f02b5014633d8477025100c600180308097042c3ad884d2c0603ca024c15d00f500d6000832b1a3e0472019c02b000100c6098812480430a1401a401b890e02e2000c06b0001005e082816d029e079a00ac00f057d00063b98000801b122424180e880130d9405881731eb50006053800101f2124400b8009031e037a004c009001a02d424486871a8500360288d4904823352004c483090a04d40284001814e00240018001214e0fe40b380991ca500060888095000200543d982ed0012006c00681cb215a08a4215400d8222025400081390006003407081430349006e0888095000200543d982ed003608a406f401ba32244048f689a702960a9c4fa401582220254000813901c6044404a8001027200247b18003028606940b383f91ece3c8c0559459002e02b42ce8f6d09ba0052004c111012a000409c8003000e038c6ec80ef0006044404a8001000e04e479180e31ece02ac00b859d0b523db4a2c84dd002a02b2003c2170f660df40b180090e3a03fa000c5531822044404a8021272200040f18033031e05e46ac40018222006c00b858b006244dc024859f03f603dc029804b0b1644dc00b858301ae11e409180071caa37bc7248e591cc2016c0e484410001001e088859f002e160c02c84151f7e425400390bd03920674221800080a7000c02581671ca61054855404b82920fe2024c5530006500402181b108ee076c161401ba72200840888553031a0254001859d0b5205e400d80490096059c02981430166208440493772855014e0018167022216a49c88553036206dc0be80dd051e0b5434a8c208097030c729401ba23211ac00d9451051e06da024c3790006235caeb804900da012c84b90c301ca02ec08285670191012e20190952176118c05d40499bde397c7248e57075613740824033822202540f180a08063044404a9451006600c40f183f6806704ec08840218042012400b40218042044415a800300be16742d4850b1f8e00cc37d93910aca126407b806f08de1a5c3139142809300840018111012a051c024882128a231fc0298031014e0fda024c02102220ad4001805f0aa65164070859f289200cc2b280668067012408240218006017c08882b5012a00cc0b381430096005c0109401184e0a3404494490aca01d2044c111012a5144a5283f30061012e00193910286059c088809500660ad402f85a9011202cc7e3804b28b206040c281a306be4dfc2b2814b1635039e2438c7a816b039c2488016815f0354adc4065820e509a02ec06500b902362ad856500b901de0578515033e005c0cc810f002e00e403b83f707ae0f54046802a80ef01dc08a40af807201dc057809528a202d41fb8115822a04ec4aa8e6a816b02bc01c813b007202bc04a882102721c942f48808815f005c0cc810e80f701ec52980b4800b00140574089800a0222004c0050621000e001800883531b0c00441018202002205bc0b70011069e002863c829300240028148834b001495f41a1800a496a0cfd2650011044e0028112833b00140cf419b800a07aa0ccc0051bd1064e002845483230014707417b906200220bcc0050c2505d60028e1c82df00143a0416d800a3eda0b5c0051995059e0028d6682cb38340044163800a270a0b0c00517c1057e002820682bb0a1c00440a5800a02920adc0050ebd055e8ac800882ab00145824153800a2b720a8c0052b39053e0028ace828f001439f4143800a4cca0a0c009000a49c209fc005281d04f60028d52826730b4004412f800a54fa096d51b001104a69b28008824b47740044123800a138208fd3a5001104768ba800882231bc4004410f8dd20022086c6e70011042e36d8008820f1b640044105800a053a07fc005037d03d6002894681e3001467d40ed800a33f2075c00518ad03a60028cfe81bb00141d240d9800a082a069c005145d033e0028a38819b001451940cb800a28da064c005147902f60028c608173001463240b5800a2cb2054c00518d1028e0028a1c813f0014620409d800a0c0204dc0051a45025e0028d2e812b14440044087836e1bd404e830880f700141b68786802b001400a4075800a0362031c0e91b2500e603d80391ebe0024031807480f73dfc051840128263de201cc07b1e9e021c7bc8095007209b4a098de0812b01ec7a780871d523de2043c41b23da378203dc07b1ef2106c04a8de080f709a4754803985b61a9401c8f8e80eb002400280750db216e403d85f5059a1f2c6f0841b0d0a3de203dc00500ea16e4ad083011c3a028c3b48afc80eb001403a81c70c920c0203ac0051bc2028c20d8f791c3a0fd2039c005046901be0c2836680cf061404d404d800a06fc1be8c44804300142a98033030a16bc01081fb04b900ce0028d672666154c0f0859f183200cc146926e806700146b389168023004455a402f800a2a9a00bc017219a00cc01790be806700cc02690a71cb501360198017219a106497e90b68067002400b86ee805f10341ff8e5b282642da00bc04d005e) (q (ReplayFast.packedGroup 5 0x4c45c87d30f9a1f1c88587e3002a002c00bc60f005d0056307807a8017041400193970d9a03fc00580ed061e443c0b492368017000c2a9848507ca01dc22885a9011e1bd49e081731fb6002a006c00306da0034248807680270db40128097001f183c02f400b830a0a7c0d940038006002c8258032800702dc00a800f000603f424940038026000c00b81a6800700541fc800f0006007c8188401282640b200fc0030826101ca09902a802f180407c815a802b014400740138082003e00980150056005c1599083226e4bf41fb939525060fe418b800f01aa56e41b085550b8e05da00bc0150026000c030814509920094832889100f2053401680371d490056030841680270184009802300aa227c07d8189002a002c14a8057000605144488e17082e00ac2649019002e069c0a683ef003e00e40148027148100e601c8e751e1a182401e401f879a002c027801f164500a620b802300aa227c0018e17002a054c07d9019028a13240a6889102aa0a544e58a4106ee51d40cd40138046015444f80150006004c15b82bb1c2e46a40ad8601034d008e00a8003004611dc00982a508f6385c00b8153034e0fbc02490f1084239ea011c023030e00942bf4023852a002c15e86f5002a19041624015852a000c00592c1017e011c0c28029036601f415582a500d1000e00580030d0200542aa8071012a04fc0ee83f9028a132401180bf030a04f2011c025002a01c404a81dd0d02000c09f83f903aa22444a5808d02321804031401580e2025406c400b8d6a1af40968157021e12fc25d800b00060364159812f03ba05f40a8814480171ad40ab80610016014c0cb86b502ae0094832810f097612a409686bd028a44dc18980af0029002e02981970d6a055c0129065021e12ec25f812d129607740b5802300ba04242ae800b011a12146c04053825a062a028c0c50e99003600680f1090a026a025c1ef075e2692024c6510c12036a01fc5010121009601280328017002c69a400185d2000201dc081000100de08b8000805b2b5c000402b821a000200cc001063600aa005c55d1a79000e000819f0056009400c813f000616e407c80370aaa012c113876907e61754016800b0e6900de0cf85150033000400185b9020e154c0a081fb040200649a78081209606b41ea94b48033580c339817a800716e407c819f020e03640d0815f000605042cf85a500324ca4113403582e609d40c24031977a0dbc05c401b803603aa012c11f00061454028803f282601240018027097a1324262803100ae00dc01a88fb011602740c98175035200940c88087135203440ca884d00ca046c67b803b034d) (ReplayFast.packedGroup 4 0x423e800b004600140038379001307bc1878008800f000c1bc8c99020a31f40f7803528350016001802308fa0de40908007001a0014007801519320df4082401588fa127c00a80a90abe122433c401588fa07bc00d8243027e510c00f400f98aa027c62381ef10b200d4212836704f64b1a000c0330006003c00983790016042c049800103063a449c885e90c8200ea000c003003a042c1bc860f02fe2ccc2dc8045002a0c3c0004023800600fc03f8c7c803707bc12180428027000c0058025004611f40098cc1190e140464a95d302b24d42009c003004a008c23e8013191602a402f850105ce039c02540138046004c23e801b0d32041402582e71665006e0018487003631b463581ef26a5004e019810b0025008e0118017802e0582010c003004227d2011c00f004632543078b32801f00940078cc08047000c0118c870c1e2cc2011c00b024e008c21293970149008e00186cd0016008c91b85e90305008e27788370f9e040c597860f18ed007e14f8066801b000c0268c8a801700340058092801b00340b880328027139c087400d802e002c0184001a7221904000400b80160584019800b06da03d400681050026192479b80158c92042c087830f0dea040492f859705260acc2b288908017000c00680330216043c1b680ff020a))) (q (ReplayFast.packedGroup 2 0xc009837900160094000847d000a001c10b80110306044c0108127061e4c2c55b88590849001e00180250016004c0008005004611f41bc8007001a002407f400d804a004c000847d0016008c00280070216003405c80a90abe0914366864b0092193c05e84250b8217cc1f6916b07be1d6a006c0250026) (q (ReplayFast.packedGroup 1 0x6400b80250002033c32480c901460c3c04280cb000a0334082800301fe13a404180d2800b1bd4082829328d2034a000c0030002002c09580728003) (ReplayFast.packedGroup 0 0x3e4000813706da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34403 : (runProg 6 (evenMask 217) (s34403,get4 s34403 0) p34403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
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
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h76 h84 h90 h93 h100 h102 h107 h114 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34403 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,(R Z7359 u28 28),(R u1 Z4 1)⟩,⟨Z799,(R Z4782 u76 76),Z799,Z799⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5273,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z6768,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4052 u84 84),Z7615,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1067 93),(R Z4904 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u36 Z2036 36),(R Z5375 u90 90),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2873,Z6874,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z369 71),(R Z4275 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1230 u84 84),Z5039,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2255,(R Z5606 u102 102),Z2255,Z2255⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6998 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4619 u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1578,(R (R Z5158 u84 84) u107 107),Z1578,Z1578⟩,⟨(R Z2453 u107 107),(R Z5799 u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3519,Z7154,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3858,(R Z7448 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R Z4803 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5291,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6795,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z295 u102 102),Z4104,Z7707,(R Z295 u102 102)⟩,⟨Z1115,Z4927,Z1115,Z1115⟩,⟨(R u57 Z2089 57),(R Z5394 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6897,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z440,(R Z4311 u90 90),Z440,Z440⟩,⟨(R Z1364 u28 28),(R Z5068 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,Z5634,Z2310,Z2310⟩,⟨Z3333,Z7040,Z3333,Z3333⟩⟩,⟨⟨Z682,Z4696,Z682,Z682⟩,⟨Z1597,(R Z5187 u84 84),Z1597,Z1597⟩,⟨Z2489,Z5835,Z2489,Z2489⟩,⟨Z3609,Z7202,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3931 u102 102),Z7496,(R u1 Z42 1)⟩,⟨Z926,(R (R Z4852 u76 76) u102 102),Z926,Z926⟩,⟨Z1925,(R Z5314 u90 90),Z1925,Z1925⟩,⟨(R u126 (R u114 Z2803 114) 126),Z6818,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4154 u84 84) u107 107),(R Z7750 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R Z4949 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2167,(R Z5416 u90 90),Z2167,Z2167⟩,⟨Z3018,Z6931,Z3018,Z3018⟩⟩,⟨⟨Z493,Z4451,Z493,Z493⟩,⟨Z1388,(R (R Z5087 u84 84) u90 90),Z1388,Z1388⟩,⟨(R Z2342 u125 125),(R Z5730 u102 102),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3386,Z7077,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),(R Z4736 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5207 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2544 121),Z6717,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3671,(R Z7250 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4011 u76 76),Z7581,(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,(R (R Z4874 u76 76) u107 107),Z976,Z976⟩,⟨(R u7 Z1993 7),(R Z5347 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2853,(R Z6847 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u7 Z337 7),Z4215,Z7808,(R u7 Z337 7)⟩,⟨Z1195,(R Z5009 u102 102),Z1195,Z1195⟩,⟨Z2209,(R Z5478 u107 107),Z2209,Z2209⟩,⟨(R u121 Z3059 121),Z6973,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z553,(R Z4555 u107 107),Z553,Z553⟩,⟨(R u93 Z1490 93),(R (R Z5138 u84 84) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2411,Z5769,Z2411,Z2411⟩,⟨Z3447,Z7124,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1713 36),Z5244,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R u52 Z2620 52),Z6743,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3724,Z7286,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,Z7383,(R u1 Z13 1)⟩,⟨(R Z806 u76 76),(R (R (R Z4788 u76 76) u90 90) u102 102),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u36 Z1825 36),(R Z5277 u107 107),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u52 (R u36 Z2676 36) 52),Z6779,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4060 u90 90),Z7627,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R (R Z4910 u84 84) u102 102),Z1079,Z1079⟩,⟨(R u36 Z2047 36),(R Z5380 u90 90),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2877,Z6885,Z2877,Z2877⟩⟩,⟨⟨(R u1 Z389 1),(R Z4284 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1234 u84 84),Z5049,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u36 Z2259 36),Z5612,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3257,Z7011,Z3257,Z3257⟩⟩,⟨⟨(R u93 Z644 93),Z4639,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1582 93),(R (R Z5163 u84 84) u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2463,(R Z5809 u107 107),Z2463,Z2463⟩,⟨Z3528,Z7160,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,Z7454,(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R Z4810 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,Z5296,Z1879,Z1879⟩,⟨Z2749,Z6802,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z302 7),Z4115,Z7724,(R u7 Z302 7)⟩,⟨(R Z1124 u94 94),Z4933,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2119 121),(R Z5399 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2939 57),Z6903,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z454,Z4339,Z454,Z454⟩,⟨Z1370,(R Z5072 u84 84),Z1370,Z1370⟩,⟨(R (R Z2319 u46 46) u61 61),Z5645,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3341,Z7048,Z3341,Z3341⟩⟩,⟨⟨Z689,Z4704,Z689,Z689⟩,⟨(R u30 Z1609 30),(R Z5192 u84 84),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2498,Z5846,Z2498,Z2498⟩,⟨Z3618,Z7211,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3975 u76 76),Z7505,(R u65 Z65 65)⟩,⟨Z942,(R (R Z4859 u76 76) u107 107),Z942,Z942⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5319 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z6829 u28 28),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4172 u84 84),(R Z7755 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),Z4956,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2177,(R Z5434 u107 107),Z2177,Z2177⟩,⟨(R u57 Z3022 57),Z6940,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z514,Z4463,Z514,Z514⟩,⟨Z1392,(R Z5094 u84 84),Z1392,Z1392⟩,⟨(R Z2347 u125 125),(R Z5744 u102 102),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3422,Z7083,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),(R Z4743 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1678 1),Z5215,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2551 121),Z6724,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3677,(R Z7256 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z141,(R Z4019 u76 76),(R Z7589 u28 28),Z141⟩,⟨(R u52 Z983 52),(R Z4880 u76 76),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u71 Z2007 71),(R Z5351 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2857,Z6857,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z341 7),Z4235,Z7819,(R u7 Z341 7)⟩,⟨Z1201,Z5017,Z1201,Z1201⟩,⟨Z2243,Z5491,Z2243,Z2243⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6978,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z561,Z4571,Z561,Z561⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5143 u84 84) u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2427,Z5780,Z2427,Z2427⟩,⟨Z3470,(R Z7132 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z771,(R (R Z4765 u76 76) u84 84),Z771,Z771⟩,⟨(R u114 Z1758 114),(R (R Z5259 u102 102) u107 107),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2651,Z6750,Z2651,Z2651⟩,⟨Z3738,Z7300,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,Z7412,(R u1 Z18 1)⟩,⟨(R Z810 u76 76),(R (R Z4792 u76 76) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u36 Z1829 36),(R Z5282 u107 107),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u52 (R u36 Z2686 36) 52),Z6785,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩⟩,⟨⟨Z267,Z4072,(R Z7649 u28 28),Z267⟩,⟨(R Z1099 u54 54),(R Z4914 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z5385 u90 90) u107 107),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2888,Z6889,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z421 65),(R Z4295 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R (R Z5057 u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2280,Z5616,Z2280,Z2280⟩,⟨(R (R Z3261 u125 125) u128 128),Z7022,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z654,Z4655,Z654,Z654⟩,⟨Z1586,(R Z5171 u84 84),Z1586,Z1586⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5814 u107 107),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3550,Z7167,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,Z7469,(R u65 Z34 65)⟩,⟨Z859,(R (R Z4829 u76 76) u107 107),Z859,Z859⟩,⟨Z1908,Z5305,Z1908,Z1908⟩,⟨Z2761,(R Z6808 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4125 u84 84) u90 90),(R Z7737 u28 28),(R u7 Z309 7)⟩,⟨Z1129,(R Z4939 u90 90),Z1129,Z1129⟩,⟨Z2136,(R Z5408 u90 90),Z2136,Z2136⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6913,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z473,Z4355,Z473,Z473⟩,⟨Z1375,(R (R Z5078 u84 84) u90 90),Z1375,Z1375⟩,⟨Z2325,Z5652,Z2325,Z2325⟩,⟨Z3355,Z7062,Z3355,Z3355⟩⟩,⟨⟨(R Z701 u94 94),Z4716,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1637,(R Z5198 u90 90),Z1637,Z1637⟩,⟨(R Z2505 u128 128),Z5864,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3645,Z7223,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3982 u76 76),Z7518,(R u65 Z69 65)⟩,⟨(R Z964 u84 84),(R Z4864 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5324 u90 90),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2830,Z6836,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z329 71),(R Z4180 u84 84),(R Z7762 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),Z4983,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2186 u122 122),Z5441,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3032 57),Z6946,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4523 u102 102),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5099 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2386 126),(R Z5751 u102 102),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,Z7091,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z736 71),(R Z4748 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),Z5221,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R u114 Z2607 114) u116 116) u122 122),Z6733,(R (R (R u114 Z2607 114) u116 116) u122 122),(R (R (R u114 Z2607 114) u116 116) u122 122)⟩,⟨Z3710,Z7268,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4034 u76 76),(R Z7594 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1044 u29 29),(R Z4885 u76 76),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2016 71),(R (R Z5366 u90 90) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2862,Z6862,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z361 71),Z4248,Z7826,(R u71 Z361 71)⟩,⟨Z1210,(R Z5022 u107 107),Z1210,Z1210⟩,⟨(R u36 Z2247 36),Z5504,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z6985,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4595 u107 107),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5149 u84 84),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2437,Z5785,Z2437,Z2437⟩,⟨Z3493,Z7138,Z3493,Z3493⟩⟩,⟨⟨Z779,(R Z4771 u76 76),Z779,Z779⟩,⟨Z1791,(R Z5264 u102 102),Z1791,Z1791⟩,⟨Z2658,Z6756,Z2658,Z2658⟩,⟨Z3758,Z7314,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,Z7427,(R u65 Z22 65)⟩,⟨(R u1 Z821 1),(R (R Z4797 u76 76) u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u36 Z1833 36),Z5287,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2732,Z6789,Z2732,Z2732⟩⟩,⟨⟨Z285,(R Z4087 u107 107),(R Z7692 u28 28),Z285⟩,⟨Z1108,(R Z4920 u84 84),Z1108,Z1108⟩,⟨(R Z2081 u100 100),(R (R Z5389 u90 90) u107 107),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2908,Z6893,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z428 65),(R Z4303 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5063 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5629,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3321,Z7028,Z3321,Z3321⟩⟩,⟨⟨(R u30 Z669 30),Z4666,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u93 Z1591 93),(R Z5183 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2482,Z5821,Z2482,Z2482⟩,⟨Z3572,Z7195,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,Z7490,(R u1 Z38 1)⟩,⟨(R u114 Z897 114),(R Z4835 u76 76),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1920 u102 102),Z5309,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2769 u125 125),Z6813,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4130 u84 84),(R Z7744 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R Z4944 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5412 u90 90),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z6925,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4436 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1379,(R (R Z5083 u84 84) u90 90),Z1379,Z1379⟩,⟨Z2332,(R (R Z5722 u102 102) u107 107),Z2332,Z2332⟩,⟨Z3375,(R Z7072 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z705,Z4731,Z705,Z705⟩,⟨(R Z1653 u94 94),(R Z5203 u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z5871,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3652,Z7243,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3998 u76 76),Z7541,(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,(R (R Z4868 u76 76) u107 107),Z969,Z969⟩,⟨(R u7 Z1986 7),(R Z5342 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2848,(R Z6842 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z333 71),(R Z4191 u90 90),Z7798,(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),Z4988,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,(R Z5464 u107 107),Z2196,Z2196⟩,⟨(R u121 Z3046 121),Z6960,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z547,(R Z4539 u102 102),Z547,Z547⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5122 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2401,(R Z5759 u107 107),Z2401,Z2401⟩,⟨Z3441,Z7103,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),Z5239,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R u114 Z2612 114) u116 116) u122 122),(R Z6738 u28 28),(R (R (R u114 Z2612 114) u116 116) u122 122),(R (R (R u114 Z2612 114) u116 116) u122 122)⟩,⟨Z3716,Z7275,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4043 u76 76),Z7608,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1054 93),(R Z4894 u76 76),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2022 71),(R (R Z5371 u90 90) u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2866,Z6866,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z365 71),(R Z4263 u90 90),Z7843,(R u71 Z365 71)⟩,⟨Z1223,Z5033,Z1223,Z1223⟩,⟨(R u36 Z2251 36),(R Z5598 u102 102),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3230,(R Z6993 u28 28),Z3230,Z3230⟩⟩,⟨⟨Z621,(R Z4610 u107 107),Z621,Z621⟩,⟨Z1553,(R Z5154 u84 84),Z1553,Z1553⟩,⟨(R Z2449 u107 107),(R Z5791 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3503,Z7147,Z3503,Z3503⟩⟩,⟨⟨Z787,(R Z4777 u76 76),Z787,Z787⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5268 u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2663 u116 116),Z6760,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3763,Z7340,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3805,Z7365,(R u1 Z5 1)⟩,⟨Z800,(R Z4783 u76 76),Z800,Z800⟩,⟨(R u36 Z1822 36),Z5274,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u52 Z2673 52),Z6771,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4056,Z7622,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,(R (R Z4905 u84 84) u90 90),Z1072,Z1072⟩,⟨(R u36 Z2041 36),(R Z5377 u90 90),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2874,Z6875,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z370 71),(R Z4276 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1231 u84 84),Z5040,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u36 Z2256 36),(R Z5608 u107 107),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3254,Z7002,Z3254,Z3254⟩⟩,⟨⟨Z632,Z4623,Z632,Z632⟩,⟨(R Z1579 u29 29),(R (R Z5160 u84 84) u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2454,(R Z5800 u107 107),Z2454,Z2454⟩,⟨Z3521,Z7155,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3859,(R Z7449 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R (R Z4804 u76 76) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5293,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6796 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z296 u102 102),Z4107,Z7713,(R Z296 u102 102)⟩,⟨Z1118,Z4929,Z1118,Z1118⟩,⟨(R u57 Z2095 57),(R Z5395 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2928 u128 128),Z6898,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z443,Z4318,Z443,Z443⟩,⟨(R Z1365 u28 28),(R Z5069 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2313,Z5635,Z2313,Z2313⟩,⟨Z3335,(R Z7043 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z683,Z4698,Z683,Z683⟩,⟨Z1598,(R Z5188 u84 84),Z1598,Z1598⟩,⟨Z2491,Z5837,Z2491,Z2491⟩,⟨Z3610,Z7203,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3939 u107 107),Z7497,(R u65 Z62 65)⟩,⟨Z935,(R (R Z4854 u76 76) u102 102),Z935,Z935⟩,⟨Z1928,(R (R Z5316 u90 90) u102 102),Z1928,Z1928⟩,⟨(R u126 Z2807 126),Z6821,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4156 u84 84) u107 107),(R Z7751 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R Z4950 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,(R Z5417 u90 90),Z2171,Z2171⟩,⟨(R u57 Z3019 57),Z6934,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z499,Z4455,Z499,Z499⟩,⟨Z1389,(R (R Z5091 u84 84) u102 102),Z1389,Z1389⟩,⟨(R Z2344 u125 125),(R Z5733 u102 102),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3388,Z7078,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),(R Z4738 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5211 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6718,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3672,(R Z7252 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4012 u76 76),Z7584,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u52 Z977 52),(R (R Z4875 u76 76) u107 107),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1995 7),(R Z5348 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2854,Z6849,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z338 7),Z4223,Z7809,(R u7 Z338 7)⟩,⟨Z1197,(R Z5010 u102 102),Z1197,Z1197⟩,⟨Z2210,(R Z5479 u107 107),Z2210,Z2210⟩,⟨Z3071,Z6975,Z3071,Z3071⟩⟩,⟨⟨Z555,Z4559,Z555,Z555⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R Z5139 u84 84) u102 102) u107 107),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2412,Z5772,Z2412,Z2412⟩,⟨Z3449,(R Z7128 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z758,(R (R Z4760 u76 76) u84 84),Z758,Z758⟩,⟨(R u36 Z1714 36),Z5245,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u52 Z2623 52),Z6744,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3733,Z7287,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,Z7398,(R u1 Z14 1)⟩,⟨(R Z807 u76 76),(R (R Z4789 u76 76) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u52 (R u36 Z1826 36) 52),(R Z5278 u107 107),(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z6780,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4063,(R Z7633 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R Z4911 u84 84),Z1082,Z1082⟩,⟨Z2054,(R Z5381 u90 90),Z2054,Z2054⟩,⟨Z2878,Z6886,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z398 1),(R Z4286 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,Z5052,Z1235,Z1235⟩,⟨(R u36 Z2260 36),Z5613,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7016,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z647,Z4643,Z647,Z647⟩,⟨(R u93 Z1583 93),(R Z5167 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2472,(R Z5810 u107 107),Z2472,Z2472⟩,⟨Z3545,Z7162,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,Z7461,(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R Z4811 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,Z5297,Z1885,Z1885⟩,⟨Z2755,Z6805,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z304 7),Z4116,(R Z7733 u28 28),(R u7 Z304 7)⟩,⟨(R Z1126 u94 94),Z4934,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2126 121),(R Z5400 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2940 57),Z6905,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z456,Z4342,Z456,Z456⟩,⟨Z1372,(R (R Z5073 u84 84) u90 90),Z1372,Z1372⟩,⟨(R (R Z2320 u46 46) u61 61),Z5648,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3351,Z7049,Z3351,Z3351⟩⟩,⟨⟨Z691,Z4707,Z691,Z691⟩,⟨Z1614,(R Z5193 u90 90),Z1614,Z1614⟩,⟨(R Z2501 u128 128),Z5848,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3619,Z7216,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3976 u76 76),Z7508,(R u65 Z66 65)⟩,⟨Z943,(R Z4860 u76 76),Z943,Z943⟩,⟨(R Z1946 u46 46),(R Z5320 u90 90),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2825,Z6832,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),(R Z4176 u84 84),(R Z7756 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),Z4964,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2180,Z5435,Z2180,Z2180⟩,⟨(R u57 Z3029 57),Z6941,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z515,Z4464,Z515,Z515⟩,⟨Z1393,(R Z5095 u84 84),Z1393,Z1393⟩,⟨(R u126 Z2377 126),(R Z5745 u102 102),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3424,Z7084,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),(R Z4744 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),Z5218,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u114 Z2592 114),Z6725,(R u114 Z2592 114),(R u114 Z2592 114)⟩,⟨Z3696,Z7261,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4022 u76 76),(R Z7590 u28 28),(R u36 Z159 36)⟩,⟨(R u52 Z986 52),(R Z4881 u76 76),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u71 Z2010 71),(R (R Z5363 u90 90) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2858,Z6858,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z342 7),Z4239,Z7822,(R u7 Z342 7)⟩,⟨Z1203,Z5018,Z1203,Z1203⟩,⟨(R u36 Z2244 36),Z5492,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6979,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z564,Z4583,Z564,Z564⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5145 u84 84) u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2430,Z5782,Z2430,Z2430⟩,⟨Z3471,(R Z7133 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z774,(R (R Z4766 u76 76) u84 84),Z774,Z774⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5260 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2652,Z6751,Z2652,Z2652⟩,⟨Z3739,Z7301,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R Z7413 u28 28),(R u65 Z19 65)⟩,⟨Z811,(R (R Z4794 u76 76) u90 90),Z811,Z811⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z5283 u107 107),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R u52 (R Z2688 u50 50) 52),Z6786,(R u52 (R Z2688 u50 50) 52),(R u52 (R Z2688 u50 50) 52)⟩⟩,⟨⟨Z268,(R Z4079 u102 102),Z7668,Z268⟩,⟨Z1103,(R Z4916 u84 84),Z1103,Z1103⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5386 u90 90) u107 107),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u52 Z2897 52),Z6890,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4298 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z5058 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5620 u107 107),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R Z3263 u125 125),Z7024,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z657,Z4659,Z657,Z657⟩,⟨Z1588,(R Z5173 u84 84),Z1588,Z1588⟩,⟨(R Z2479 u64 64),(R Z5815 u107 107),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3563,Z7184,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3880,Z7471,Z35⟩,⟨Z864,(R Z4831 u76 76),Z864,Z864⟩,⟨Z1911,Z5306,Z1911,Z1911⟩,⟨Z2764,Z6810,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4126 u84 84) u90 90),(R Z7741 u28 28),(R u7 Z312 7)⟩,⟨(R u7 Z1132 7),(R (R Z4941 u90 90) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5409 u90 90),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),Z6919,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z484,Z4359,Z484,Z484⟩,⟨Z1376,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1376,Z1376⟩,⟨Z2326,(R (R Z5717 u102 102) u107 107),Z2326,Z2326⟩,⟨Z3357,Z7063,Z3357,Z3357⟩⟩,⟨⟨(R Z702 u94 94),Z4723,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1638,(R (R Z5199 u90 90) u107 107),Z1638,Z1638⟩,⟨(R Z2506 u128 128),Z5866,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3647,Z7224,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3986 u76 76) u90 90),(R Z7522 u28 28),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R Z4865 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,(R Z5325 u90 90),Z1977,Z1977⟩,⟨Z2833,(R Z6839 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z330 71),(R Z4184 u84 84),(R Z7763 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),Z4984,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2187 u122 122),(R Z5457 u102 102),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3033 57),(R Z6949 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4524 u102 102),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5117 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2390 126),(R Z5753 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3430,Z7096,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z739 71),(R Z4749 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),(R Z5236 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u114 Z2608 114) u116 116) u122 122),Z6734,(R (R (R u114 Z2608 114) u116 116) u122 122),(R (R (R u114 Z2608 114) u116 116) u122 122)⟩,⟨Z3712,Z7272,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4038 u76 76),(R Z7596 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨Z1046,(R Z4886 u76 76),Z1046,Z1046⟩,⟨(R u71 Z2018 71),(R (R Z5368 u90 90) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2863,Z6863,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z362 71),Z4251,Z7827,(R u71 Z362 71)⟩,⟨Z1212,(R Z5024 u107 107),Z1212,Z1212⟩,⟨Z2248,Z5505,Z2248,Z2248⟩,⟨(R u126 Z3207 126),Z6986,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z599,(R Z4602 u107 107),Z599,Z599⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5150 u84 84),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2441,Z5786,Z2441,Z2441⟩,⟨Z3498,Z7139,Z3498,Z3498⟩⟩,⟨⟨Z780,(R (R Z4773 u76 76) u102 102),Z780,Z780⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5265 u102 102),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2660 u116 116),Z6757,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3759,Z7326,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,Z7437,(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R (R Z4798 u76 76) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5288,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2735,Z6790,Z2735,Z2735⟩⟩,⟨⟨Z287,Z4091,(R Z7693 u28 28),Z287⟩,⟨Z1109,(R Z4921 u90 90),Z1109,Z1109⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5390 u90 90),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2914,Z6894,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z430 65),(R Z4304 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R (R Z5064 u84 84) u107 107),Z1341,Z1341⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z5630,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3325,Z7035,Z3325,Z3325⟩⟩,⟨⟨(R Z674 u46 46),Z4667,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u93 Z1592 93),(R Z5184 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2484,Z5830,Z2484,Z2484⟩,⟨Z3574,Z7197,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R Z7491 u28 28),(R u1 Z39 1)⟩,⟨(R u114 Z909 114),(R Z4836 u76 76),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1921 u102 102),Z5310,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2770 u125 125),Z6814,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4131 u84 84),(R Z7745 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z4945 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2163,(R Z5413 u90 90),Z2163,Z2163⟩,⟨(R u121 Z2962 121),Z6926,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4439,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1384,(R (R Z5084 u84 84) u90 90),Z1384,Z1384⟩,⟨Z2334,(R (R Z5723 u102 102) u107 107),Z2334,Z2334⟩,⟨Z3382,Z7074,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4733 u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5204 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6713,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3656,Z7244,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4006 u76 76) u102 102),Z7547,(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,(R (R Z4869 u76 76) u107 107),Z971,Z971⟩,⟨(R u7 Z1987 7),(R (R Z5343 u90 90) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2850,(R Z6843 u28 28),Z2850,Z2850⟩⟩,⟨⟨Z334,(R Z4192 u90 90),Z7799,Z334⟩,⟨Z1182,Z4989,Z1182,Z1182⟩,⟨Z2198,Z5466,Z2198,Z2198⟩,⟨(R u121 Z3048 121),(R Z6961 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z548,(R Z4543 u102 102),Z548,Z548⟩,⟨(R u93 Z1484 93),(R Z5124 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2402,Z5761,Z2402,Z2402⟩,⟨Z3443,Z7107,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4755 u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),Z5240,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6740,Z2613,Z2613⟩,⟨Z3718,Z7278,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4046 u76 76),Z7612,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1058 93),(R Z4897 u76 76),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2023 71),(R (R Z5372 u90 90) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2868,Z6868,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z366 71),(R Z4264 u90 90),Z7845,(R u71 Z366 71)⟩,⟨Z1224,Z5034,Z1224,Z1224⟩,⟨Z2252,(R Z5601 u102 102),Z2252,Z2252⟩,⟨Z3231,(R Z6995 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z625 u29 29),(R Z4611 u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1558,(R Z5155 u84 84),Z1558,Z1558⟩,⟨(R Z2450 u107 107),(R Z5793 u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3505,Z7148,Z3505,Z3505⟩⟩,⟨⟨Z788,(R Z4779 u76 76),Z788,Z788⟩,⟨(R Z1817 u107 107),Z5269,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2664 u116 116),Z6761,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3764,Z7347,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3806,Z7372,(R u1 Z6 1)⟩,⟨Z804,(R (R Z4784 u76 76) u90 90),Z804,Z804⟩,⟨(R u36 Z1823 36),Z5275,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z6772,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4058 u90 90),Z7623,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z4906 u84 84),Z1076,Z1076⟩,⟨(R u36 Z2042 36),(R Z5378 u90 90),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2875,Z6878,Z2875,Z2875⟩⟩,⟨⟨Z386,(R (R Z4279 u90 90) u107 107),Z386,Z386⟩,⟨Z1232,Z5041,Z1232,Z1232⟩,⟨(R u36 Z2257 36),Z5609,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3255,Z7003,Z3255,Z3255⟩⟩,⟨⟨(R u93 Z635 93),Z4631,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1580 93),(R (R Z5161 u84 84) u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2459,(R Z5807 u107 107),Z2459,Z2459⟩,⟨Z3524,Z7158,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R Z7450 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R Z4806 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1840 36),Z5294,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R Z2745 u61 61),Z6799,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R Z297 u102 102),Z4111,Z7714,(R Z297 u102 102)⟩,⟨Z1121,Z4930,Z1121,Z1121⟩,⟨(R u121 Z2115 121),(R Z5396 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6900,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z452,(R Z4327 u102 102),Z452,Z452⟩,⟨Z1368,(R Z5070 u84 84),Z1368,Z1368⟩,⟨(R (R Z2316 u46 46) u61 61),Z5636,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3337,Z7045,Z3337,Z3337⟩⟩,⟨⟨Z685,Z4699,Z685,Z685⟩,⟨Z1604,(R Z5190 u84 84),Z1604,Z1604⟩,⟨Z2493,Z5844,Z2493,Z2493⟩,⟨Z3611,Z7204,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3955,Z7500,(R u65 Z63 65)⟩,⟨Z938,(R (R Z4856 u76 76) u102 102),Z938,Z938⟩,⟨Z1931,(R Z5317 u90 90),Z1931,Z1931⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6822,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4162 u84 84),(R Z7753 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R Z4951 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2173,(R Z5432 u102 102),Z2173,Z2173⟩,⟨(R u57 Z3020 57),Z6938,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z500,Z4459,Z500,Z500⟩,⟨Z1390,(R Z5092 u84 84),Z1390,Z1390⟩,⟨(R Z2345 u125 125),(R Z5736 u102 102),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3390,Z7081,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),(R Z4741 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z5213 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z6719,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3674,(R Z7253 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4014 u76 76) u107 107),Z7585,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z980 52),(R Z4876 u76 76),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1996 7),(R Z5349 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2855,Z6853,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z339 7),Z4227,Z7812,(R u7 Z339 7)⟩,⟨Z1198,Z5013,Z1198,Z1198⟩,⟨Z2212,Z5486,Z2212,Z2212⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6976,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z557,Z4562,Z557,Z557⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5140 u84 84) u102 102),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2413,Z5773,Z2413,Z2413⟩,⟨Z3454,(R Z7129 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z765,(R (R Z4761 u76 76) u84 84),Z765,Z765⟩,⟨(R u36 Z1723 36),Z5246,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2625,Z6745,Z2625,Z2625⟩,⟨Z3735,Z7295,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,Z7400,(R u1 Z15 1)⟩,⟨Z808,(R (R (R Z4790 u76 76) u90 90) u107 107),Z808,Z808⟩,⟨(R u36 Z1827 36),(R Z5280 u107 107),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u52 Z2684 52),Z6782,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4070,Z7636,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R Z4912 u84 84) u107 107),Z1088,Z1088⟩,⟨Z2064,(R (R Z5382 u90 90) u107 107),Z2064,Z2064⟩,⟨(R u52 Z2884 52),Z6887,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4288 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z5054,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2261,Z5614,Z2261,Z2261⟩,⟨(R (R Z3259 u125 125) u128 128),Z7017,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z652,Z4647,Z652,Z652⟩,⟨Z1584,(R Z5169 u84 84),Z1584,Z1584⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5811 u107 107),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3546,Z7163,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,Z7463,(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z4812 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,Z5303,Z1893,Z1893⟩,⟨Z2757,Z6806,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z305 7),Z4119,(R Z7734 u28 28),(R u7 Z305 7)⟩,⟨(R Z1127 u94 94),Z4935,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2128 121),(R Z5401 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2945 57),Z6906,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z459,Z4343,Z459,Z459⟩,⟨Z1373,(R (R Z5075 u84 84) u90 90),Z1373,Z1373⟩,⟨(R Z2321 u61 61),Z5650,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3352,Z7060,Z3352,Z3352⟩⟩,⟨⟨Z693,Z4713,Z693,Z693⟩,⟨(R u30 Z1620 30),(R Z5195 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2503 u128 128),Z5850,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3620,(R Z7217 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3978 u76 76) u84 84),(R Z7512 u28 28),(R u65 Z67 65)⟩,⟨Z958,(R Z4861 u76 76),Z958,Z958⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5322 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2826,Z6834,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z327 71),(R Z4177 u84 84),(R Z7759 u28 28),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),Z4981,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2183 u122 122),Z5439,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3030 57),Z6942,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z519,Z4467,Z519,Z519⟩,⟨Z1427,(R Z5097 u84 84),Z1427,Z1427⟩,⟨(R u126 Z2380 126),(R Z5748 u102 102),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3425,Z7088,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),(R Z4746 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),Z5219,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2596 114),Z6731,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3707,Z7265,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4023 u76 76),(R Z7592 u28 28),(R u36 Z161 36)⟩,⟨(R u52 Z989 52),(R Z4882 u76 76),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u71 Z2012 71),(R (R (R Z5364 u90 90) u102 102) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2859,Z6859,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z343 7),Z4243,Z7823,(R u7 Z343 7)⟩,⟨Z1205,Z5019,Z1205,Z1205⟩,⟨Z2245,Z5501,Z2245,Z2245⟩,⟨(R (R Z3120 u122 122) u128 128),Z6981,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z568,(R Z4591 u107 107),Z568,Z568⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5146 u84 84) u102 102),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2431,Z5783,Z2431,Z2431⟩,⟨Z3472,(R Z7134 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z776,(R (R Z4767 u76 76) u84 84),Z776,Z776⟩,⟨Z1765,(R Z5261 u102 102),Z1765,Z1765⟩,⟨Z2656,Z6753,Z2656,Z2656⟩,⟨Z3756,Z7302,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,Z7416,(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R (R Z4795 u76 76) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1831 36),(R Z5284 u107 107),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2719,Z6787,Z2719,Z2719⟩⟩,⟨⟨Z269,Z4083,(R Z7689 u28 28),Z269⟩,⟨Z1105,(R Z4918 u84 84),Z1105,Z1105⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5387 u90 90) u107 107),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6891 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4299 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5060 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z5622 u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3317,Z7026,Z3317,Z3317⟩⟩,⟨⟨Z663,Z4662,Z663,Z663⟩,⟨Z1589,(R Z5175 u84 84),Z1589,Z1589⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5816 u107 107),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3564,(R Z7192 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,Z7479,(R u1 Z36 1)⟩,⟨Z875,(R Z4833 u76 76),Z875,Z875⟩,⟨Z1914,Z5307,Z1914,Z1914⟩,⟨(R Z2766 u125 125),Z6811,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4127 u84 84) u90 90),(R Z7742 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),(R Z4942 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5410 u90 90),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z6920,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4427 u102 102),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1377,(R (R Z5080 u84 84) u90 90),Z1377,Z1377⟩,⟨Z2328,(R (R Z5718 u102 102) u107 107),Z2328,Z2328⟩,⟨Z3372,Z7064,Z3372,Z3372⟩⟩,⟨⟨(R Z703 u94 94),Z4724,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1640,(R Z5200 u90 90),Z1640,Z1640⟩,⟨Z2507,Z5868,Z2507,Z2507⟩,⟨Z3649,Z7227,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3988 u76 76) u90 90),(R Z7527 u28 28),(R u65 Z71 65)⟩,⟨(R Z967 u84 84),(R Z4866 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1981 7),(R Z5326 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2834,(R Z6840 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z331 71),(R Z4187 u84 84),(R Z7765 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),Z4986,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2188 u122 122),(R Z5461 u102 102),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3034 57),Z6952,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4526 u102 102),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5119 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2393 126),(R Z5754 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3434,(R Z7097 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z740 71),(R Z4750 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),Z5237,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R u114 Z2610 114) u116 116) u122 122),Z6735,(R (R (R u114 Z2610 114) u116 116) u122 122),(R (R (R u114 Z2610 114) u116 116) u122 122)⟩,⟨Z3713,Z7273,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4039 u76 76),Z7605,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1049 u29 29),(R Z4887 u76 76),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2019 71),(R (R Z5369 u90 90) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2864,Z6864,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z363 71),(R Z4255 u90 90),Z7833,(R u71 Z363 71)⟩,⟨Z1217,(R Z5027 u107 107),Z1217,Z1217⟩,⟨Z2249,Z5506,Z2249,Z2249⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6988,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z603,(R Z4603 u107 107),Z603,Z603⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5152 u84 84),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2443,Z5787,Z2443,Z2443⟩,⟨Z3500,Z7145,Z3500,Z3500⟩⟩,⟨⟨Z782,(R Z4774 u76 76),Z782,Z782⟩,⟨(R Z1814 u100 100),(R Z5266 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2661 u116 116),Z6758,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3760,Z7337,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3840,(R Z7444 u28 28),(R u65 Z24 65)⟩,⟨(R u1 Z827 1),(R Z4800 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z5289,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6793,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z290,Z4095,Z7698,Z290⟩,⟨Z1112,Z4924,Z1112,Z1112⟩,⟨Z2083,(R Z5392 u90 90),Z2083,Z2083⟩,⟨Z2920,Z6895,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z431 65),(R Z4307 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,(R Z5065 u84 84),Z1358,Z1358⟩,⟨(R (R Z2294 u76 76) u100 100),Z5631,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3326,Z7038,Z3326,Z3326⟩⟩,⟨⟨Z679,Z4671,Z679,Z679⟩,⟨(R u93 Z1594 93),(R Z5185 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2485,Z5831,Z2485,Z2485⟩,⟨Z3575,Z7198,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,Z7494,(R u1 Z40 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4837 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1922 u102 102),Z5311,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2771 u125 125),Z6815,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4138 u84 84),(R Z7747 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R Z4947 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2164,(R Z5414 u90 90),Z2164,Z2164⟩,⟨(R u121 Z2963 121),Z6927,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z491 u90 90),Z4443,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1386,(R (R Z5085 u84 84) u90 90),Z1386,Z1386⟩,⟨Z2336,(R (R Z5724 u102 102) u107 107),Z2336,Z2336⟩,⟨Z3384,Z7075,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),(R Z4734 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5205 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6715,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3663,(R Z7248 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4007 u76 76) u102 102),Z7561,(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R (R Z4871 u76 76) u107 107),Z973,Z973⟩,⟨(R u7 Z1990 7),(R Z5344 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2851,(R Z6844 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z335 7),Z4203,Z7800,(R u7 Z335 7)⟩,⟨Z1193,Z4990,Z1193,Z1193⟩,⟨Z2207,Z5471,Z2207,Z2207⟩,⟨(R u121 Z3055 121),Z6968,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z550,(R Z4547 u102 102),Z550,Z550⟩,⟨(R u93 Z1485 93),(R Z5125 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2404,Z5765,Z2404,Z2404⟩,⟨Z3445,Z7114,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4757 u76 76) u84 84) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,Z5242,Z1706,Z1706⟩,⟨(R u52 Z2617 52),Z6741,(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3719,Z7283,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z194,(R Z4049 u84 84),Z7613,Z194⟩,⟨(R u93 Z1060 93),(R Z4899 u76 76),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2030,(R (R Z5373 u90 90) u107 107),Z2030,Z2030⟩,⟨Z2869,Z6869,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4271 u90 90) u102 102),Z7847,(R u71 Z367 71)⟩,⟨Z1228,Z5037,Z1228,Z1228⟩,⟨(R u36 Z2253 36),(R Z5604 u102 102),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6996 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4614 u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1560,(R Z5156 u84 84),Z1560,Z1560⟩,⟨Z2451,(R Z5794 u107 107),Z2451,Z2451⟩,⟨Z3506,Z7152,Z3506,Z3506⟩⟩,⟨⟨Z794,(R Z4780 u76 76),Z794,Z794⟩,⟨(R u36 Z1819 36),Z5270,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2665,Z6763,Z2665,Z2665⟩,⟨Z3799,(R Z7354 u28 28),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3808,Z7378,(R u1 Z12 1)⟩,⟨(R Z805 u76 76),(R (R Z4786 u76 76) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5276,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u52 Z2675 52),Z6774,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4059 u90 90),Z7626,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R Z4908 u84 84),Z1077,Z1077⟩,⟨Z2044,(R Z5379 u90 90),Z2044,Z2044⟩,⟨Z2876,Z6884,Z2876,Z2876⟩⟩,⟨⟨Z387,(R Z4283 u90 90),Z387,Z387⟩,⟨(R Z1233 u84 84),Z5048,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2258,Z5610,Z2258,Z2258⟩,⟨Z3256,Z7009,Z3256,Z3256⟩⟩,⟨⟨(R u93 Z641 93),Z4635,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1581 93),(R (R Z5162 u84 84) u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2461,(R Z5808 u107 107),Z2461,Z2461⟩,⟨Z3525,Z7159,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R Z7452 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R Z4808 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z5295,Z1871,Z1871⟩,⟨Z2748,Z6801,Z2748,Z2748⟩⟩,⟨⟨(R Z298 u102 102),Z4112,Z7723,(R Z298 u102 102)⟩,⟨(R Z1123 u94 94),Z4932,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2117 121),(R Z5398 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6902,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z453,(R Z4334 u107 107),Z453,Z453⟩,⟨Z1369,(R Z5071 u84 84),Z1369,Z1369⟩,⟨(R (R Z2318 u46 46) u61 61),Z5637,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3339,Z7046,Z3339,Z3339⟩⟩,⟨⟨Z687,Z4703,Z687,Z687⟩,⟨Z1606,(R Z5191 u84 84),Z1606,Z1606⟩,⟨Z2495,Z5845,Z2495,Z2495⟩,⟨Z3613,Z7208,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3974 u76 76),(R Z7502 u28 28),(R u65 Z64 65)⟩,⟨Z940,(R (R Z4857 u76 76) u102 102),Z940,Z940⟩,⟨Z1937,(R (R Z5318 u90 90) u107 107),Z1937,Z1937⟩,⟨(R u126 Z2813 126),Z6825,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4163 u84 84),(R Z7754 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),Z4953,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2175,Z5433,Z2175,Z2175⟩,⟨(R u57 Z3021 57),Z6939,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z503,Z4460,Z503,Z503⟩,⟨Z1391,(R (R Z5093 u84 84) u107 107),Z1391,Z1391⟩,⟨(R Z2346 u125 125),(R Z5737 u102 102),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3413,Z7082,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4742 u76 76) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z5214,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),Z6720,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3675,(R Z7254 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4018 u76 76),(R Z7588 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,(R Z4878 u76 76),Z982,Z982⟩,⟨(R u7 Z1997 7),(R Z5350 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2856,Z6856,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z340 7),Z4228,Z7818,(R u7 Z340 7)⟩,⟨Z1200,Z5016,Z1200,Z1200⟩,⟨Z2242,Z5489,Z2242,Z2242⟩,⟨Z3107,Z6977,Z3107,Z3107⟩⟩,⟨⟨Z559,Z4570,Z559,Z559⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5141 u84 84) u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2418,Z5779,Z2418,Z2418⟩,⟨Z3469,(R Z7130 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z770,(R (R Z4763 u76 76) u84 84),Z770,Z770⟩,⟨(R u114 Z1746 114),(R Z5258 u102 102),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2632,Z6749,Z2632,Z2632⟩,⟨Z3737,Z7299,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3826,Z7404,(R u1 Z17 1)⟩,⟨(R Z809 u76 76),(R (R Z4791 u76 76) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z5281 u107 107),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u52 (R u36 Z2685 36) 52),(R Z6783 u28 28),(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩⟩,⟨⟨Z247,Z4071,Z7639,Z247⟩,⟨(R u30 Z1090 30),(R Z4913 u84 84),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2076,(R (R Z5383 u90 90) u107 107),Z2076,Z2076⟩,⟨(R u52 Z2885 52),Z6888,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4294 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5056,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u36 Z2262 36),Z5615,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7019,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z653,Z4654,Z653,Z653⟩,⟨Z1585,(R Z5170 u84 84),Z1585,Z1585⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5812 u107 107),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3547,Z7166,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,Z7468,(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R (R Z4827 u76 76) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z5304,Z1897,Z1897⟩,⟨Z2758,Z6807,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z306 7),(R Z4123 u84 84),(R Z7736 u28 28),(R u7 Z306 7)⟩,⟨(R Z1128 u94 94),(R Z4937 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2131 u107 107),(R Z5402 u90 90),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z2947 57),Z6910,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z462,Z4351,Z462,Z462⟩,⟨Z1374,(R (R (R Z5077 u84 84) u90 90) u102 102),Z1374,Z1374⟩,⟨Z2323,Z5651,Z2323,Z2323⟩,⟨Z3353,Z7061,Z3353,Z3353⟩⟩,⟨⟨(R Z699 u94 94),Z4715,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5197 u90 90) u102 102),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2504 u128 128),Z5852,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3644,Z7222,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3980 u76 76) u84 84),Z7515,(R u65 Z68 65)⟩,⟨Z961,(R Z4863 u76 76),Z961,Z961⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5323 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2827,Z6835,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z328 71),(R Z4179 u84 84),(R Z7760 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R Z4982 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2185 u122 122),Z5440,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3031 57),Z6943,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4522 u102 102),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5098 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2384 126),(R Z5750 u102 102),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3427,Z7090,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z733 71),(R Z4747 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),Z5220,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 Z2605 114),Z6732,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3708,Z7267,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z162,(R Z4030 u76 76),(R Z7593 u28 28),Z162⟩,⟨Z1023,(R Z4884 u76 76),Z1023,Z1023⟩,⟨(R u71 Z2013 71),(R (R Z5365 u90 90) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2860,Z6860,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z344 7),Z4247,Z7824,(R u7 Z344 7)⟩,⟨Z1207,Z5020,Z1207,Z1207⟩,⟨Z2246,Z5502,Z2246,Z2246⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6982 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4594 u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5148 u84 84) u107 107),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2435,Z5784,Z2435,Z2435⟩,⟨Z3491,(R Z7136 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z777,(R (R Z4768 u76 76) u90 90),Z777,Z777⟩,⟨(R u36 Z1773 36),(R Z5263 u102 102),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2657,(R Z6754 u28 28),Z2657,Z2657⟩,⟨Z3757,Z7303,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,Z7418,(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R (R Z4796 u76 76) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z5285,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨Z2731,Z6788,Z2731,Z2731⟩⟩,⟨⟨Z270,Z4084,(R Z7690 u28 28),Z270⟩,⟨Z1106,(R Z4919 u84 84),Z1106,Z1106⟩,⟨(R Z2080 u102 102),(R (R Z5388 u90 90) u107 107),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2907,Z6892,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z427 65),(R Z4300 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5062 u84 84) u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5623 u107 107),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3319,Z7027,Z3319,Z3319⟩⟩,⟨⟨(R u30 Z664 30),Z4663,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u93 Z1590 93),(R Z5176 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2481,Z5818,Z2481,Z2481⟩,⟨Z3570,Z7194,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,Z7483,(R u1 Z37 1)⟩,⟨(R Z887 u50 50),(R Z4834 u76 76),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1919 u102 102),Z5308,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2767 u125 125),Z6812,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4128 u84 84) u90 90),(R Z7743 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R (R Z4943 u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5411 u90 90),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),Z6924,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4434 u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1378,(R (R Z5081 u84 84) u90 90),Z1378,Z1378⟩,⟨Z2330,(R (R Z5720 u102 102) u107 107),Z2330,Z2330⟩,⟨Z3373,Z7067,Z3373,Z3373⟩⟩,⟨⟨(R Z704 u94 94),Z4727,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1649,(R Z5201 u90 90),Z1649,Z1649⟩,⟨(R u57 Z2518 57),Z5869,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,Z7234,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,(R Z3990 u76 76),Z7539,Z88⟩,⟨(R Z968 u84 84),(R Z4867 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1984 7),(R (R Z5341 u90 90) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2836,(R Z6841 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z332 71),(R Z4188 u84 84),Z7777,(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z4987,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2194,(R Z5462 u102 102),Z2194,Z2194⟩,⟨(R u121 Z3045 121),Z6955,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4535 u102 102),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5120 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2396 u102 102),(R Z5756 u107 107),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3439,Z7100,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4751 u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R Z5238 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6737,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3715,Z7274,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4042 u76 76),Z7607,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1051 93),(R Z4888 u76 76),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2021 71),(R (R Z5370 u90 90) u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2865,Z6865,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z364 71),(R Z4262 u90 90),Z7834,(R u71 Z364 71)⟩,⟨Z1222,Z5031,Z1222,Z1222⟩,⟨(R u36 Z2250 36),Z5507,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3211,(R Z6992 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z620 u29 29),(R Z4607 u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5153 u84 84),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2448 u107 107),Z5788,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3501,Z7146,Z3501,Z3501⟩⟩,⟨⟨Z783,(R Z4776 u76 76),Z783,Z783⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5267 u102 102),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2662 u116 116),Z6759,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3762,Z7338,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R Z7446 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R (R Z4802 u76 76) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1836 36),Z5290,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6794,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z294,Z4103,Z7705,Z294⟩,⟨Z1114,(R Z4926 u102 102),Z1114,Z1114⟩,⟨(R u57 Z2086 57),(R Z5393 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6896,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z436,(R Z4308 u90 90),Z436,Z436⟩,⟨(R Z1363 u28 28),(R Z5066 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z5633,Z2295,Z2295⟩,⟨Z3328,Z7039,Z3328,Z3328⟩⟩,⟨⟨Z680,Z4695,Z680,Z680⟩,⟨(R u93 Z1595 93),(R Z5186 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2487,Z5833,Z2487,Z2487⟩,⟨Z3579,Z7199,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3895 u76 76),Z7495,(R u1 Z41 1)⟩,⟨Z919,(R (R (R Z4850 u76 76) u102 102) u107 107),Z919,Z919⟩,⟨Z1923,Z5312,Z1923,Z1923⟩,⟨(R u126 Z2800 126),Z6817,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4146 u84 84) u102 102),(R Z7749 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R Z4948 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2166,(R Z5415 u90 90),Z2166,Z2166⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6928,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4450,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1387,(R (R Z5086 u84 84) u90 90),Z1387,Z1387⟩,⟨Z2339,(R Z5729 u102 102),Z2339,Z2339⟩,⟨Z3385,Z7076,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4735 u76 76) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5206 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6716,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3670,(R Z7249 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4010 u76 76),(R Z7578 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u52 Z974 52),(R (R Z4872 u76 76) u107 107),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u7 Z1992 7),(R Z5345 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2852,(R Z6845 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z336 7),(R Z4211 u102 102),Z7803,(R u7 Z336 7)⟩,⟨Z1194,(R Z5005 u102 102),Z1194,Z1194⟩,⟨Z2208,(R Z5476 u107 107),Z2208,Z2208⟩,⟨(R u121 Z3057 121),(R Z6972 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z551,(R Z4551 u102 102),Z551,Z551⟩,⟨(R u93 Z1487 93),(R Z5126 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2407,Z5766,Z2407,Z2407⟩,⟨Z3446,Z7123,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4758 u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z5243,Z1712,Z1712⟩,⟨(R u52 Z2619 52),Z6742,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3722,Z7284,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4051 u84 84),Z7614,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1064 93),(R Z4901 u76 76),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u36 Z2035 36),(R Z5374 u90 90),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2872,Z6871,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4272 u90 90) u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1229 u84 84),Z5038,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2254,(R Z5605 u102 102),Z2254,Z2254⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6997 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z629,(R Z4615 u107 107),Z629,Z629⟩,⟨(R Z1574 u29 29),(R (R Z5157 u84 84) u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2452 u107 107),(R Z5797 u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3517,Z7153,Z3517,Z3517⟩⟩,⟨⟨Z798,(R Z4781 u76 76),Z798,Z798⟩,⟨(R u36 Z1820 36),Z5272,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u52 Z2671 52),Z6764,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3801,(R Z7357 u28 28),Z3801,Z3801⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34403 ok34403)
