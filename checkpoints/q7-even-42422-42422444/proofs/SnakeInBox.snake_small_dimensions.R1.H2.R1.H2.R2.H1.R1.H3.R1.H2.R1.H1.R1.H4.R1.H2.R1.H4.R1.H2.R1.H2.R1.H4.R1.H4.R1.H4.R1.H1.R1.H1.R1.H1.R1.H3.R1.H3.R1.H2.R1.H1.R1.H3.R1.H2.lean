import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s38962 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9328607284) (lf 972881985465417790) (lf 57349)) (node (lf 125905692565637) (lf 1117018059967332392) (lf 125905692565637) (lf 125905692565637)) (node (lf 15906480325) (lf 1144039658134208570) (lf 15906480325) (lf 15906480325)) (node (lf 2007219) (lf 1103512760522489876) (lf 2007219) (lf 2007219))) (node (node (lf 1400971) (lf 963886877818667092) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 100059450884148) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348821) (lf 954873079279550536) (lf 53332287348821) (lf 53332287348821)) (node (lf 3219847) (lf 1130514567882424352) (lf 3219847) (lf 3219847))) (node (node (lf 14295408787) (lf 1144000075715264540) (lf 14295408787) (lf 14295408787)) (node (lf 434205) (lf 1080981565829988404) (lf 434205) (lf 434205)) (node (lf 123710025195735) (lf 8855419057754612645974) (lf 123710025195735) (lf 123710025195735)) (node (lf 3506485) (lf 1130514568956166192) (lf 3506485) (lf 3506485))) (node (node (lf 990878240020267148) (lf 112155286781992) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111478853765) (lf 8855419040162426601526) (lf 117111478853765) (lf 117111478853765)) (node (lf 8121016361) (lf 1103486371437723656) (lf 8121016361) (lf 8121016361)) (node (lf 3482023) (lf 5682263784414951669772) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597573) (lf 9329000500) (lf 1597573) (lf 1597573)) (node (lf 12215181474) (lf 981879282806980652) (lf 12215181474) (lf 12215181474)) (node (lf 16174882961) (lf 900825485704495168) (lf 16174882961) (lf 16174882961)) (node (lf 8523817079) (lf 134702925594646) (lf 8523817079) (lf 8523817079))) (node (node (lf 7526974222789667537028) (lf 774704900767809564) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91882494649641645491191824) (lf 125351036928052) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101272279) (lf 8486511190180933402696) (lf 15101272279) (lf 15101272279)) (node (lf 3178765) (lf 1130507971080994852) (lf 3178765) (lf 3178765))) (node (node (lf 12416360585) (lf 9371927859933582409756) (lf 12416360585) (lf 12416360585)) (node (lf 140200686117023) (lf 125351439925300) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690018337) (lf 8412724223781565628506) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162443) (lf 138004682702958) (lf 3162443) (lf 3162443))) (node (node (lf 12819095707) (lf 1035933474257109032) (lf 12819095707) (lf 12819095707)) (node (lf 14362935490) (lf 1035933474257109050) (lf 14362935490) (lf 14362935490)) (node (lf 13282196226605524254760) (lf 1103466580496564236) (lf 13282196226605524254760) (lf 13282196226605524254760)) (node (lf 3383707) (lf 7010456379322219577356) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483200005) (lf 117657073008698) (lf 2483200005) (lf 2483200005)) (node (lf 58827026571307) (lf 1035922479140782124) (lf 58827026571307) (lf 58827026571307)) (node (lf 14430134467) (lf 8265105220901695832128) (lf 14430134467) (lf 14430134467)) (node (lf 17114783927) (lf 1103473178505953306) (lf 17114783927) (lf 17114783927))) (node (node (lf 1187857) (lf 774704904928591900) (lf 1187857) (lf 1187857)) (node (lf 1387137825643986964) (lf 1116998268757737524) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232909840411) (lf 8265096220299510841420) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 1130507971215212582) (lf 3211543) (lf 3211543))) (node (node (lf 50031738740763) (lf 1008900880973791272) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115624272032) (lf 963870381587251254) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504023779) (lf 9372063005305799114848) (lf 15504023779) (lf 15504023779)) (node (lf 3424599) (lf 1103500669518282826) (lf 3424599) (lf 3424599))) (node (node (lf 123708011454623) (lf 954875276826345512) (lf 123708011454623) (lf 123708011454623)) (node (lf 14564270277) (lf 981896874993221690) (lf 14564270277) (lf 14564270277)) (node (lf 69826572574823) (lf 1103489670241091596) (lf 69826572574823) (lf 69826572574823)) (node (lf 1116978478823964700) (lf 828753600833699860) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1122313) (lf 954868683447631936) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 8265042159511796252716) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406084) (lf 1035933474525855808) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007261) (lf 1130534358689366042) (lf 2007261) (lf 2007261))) (node (node (lf 1450129) (lf 1144000075715215388) (lf 1450129) (lf 1450129)) (node (lf 136902151184567) (lf 112157300195380) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853149) (lf 8855419056655101018196) (lf 14832853149) (lf 14832853149)) (node (lf 3227943) (lf 1103489672254357546) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236565) (lf 7113965608) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734412161093) (lf 7896107283534492270646) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099008066820014244) (lf 134699301388296) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3457381) (lf 6125039683181291503624) (lf 3457381) (lf 3457381))) (node (node (lf 12013838499) (lf 1117010363385823272) (lf 12013838499) (lf 12013838499)) (node (lf 981896882577490058) (lf 1144031961552699450) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7584210993) (lf 1103473178103300116) (lf 7584210993) (lf 7584210993)) (node (lf 139646432772107) (lf 828755801064947750) (lf 139646432772107) (lf 139646432772107))))) (node (node (node (node (lf 548869) (lf 112155286732811) (lf 548869) (lf 548869)) (node (lf 125355399856260) (lf 1117019159478976552) (lf 125355399856260) (lf 125355399856260)) (node (lf 8707854107422429315212) (lf 1144040757645852730) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023603) (lf 134700912082966) (lf 2023603) (lf 2023603))) (node (node (lf 42334217805837) (lf 1008923973604081750) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 1035927976698888244) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769431) (lf 8265105225299742343240) (lf 66526963769431) (lf 66526963769431)) (node (lf 3285391) (lf 1130525562998865952) (lf 3285391) (lf 3285391))) (node (node (lf 14295408773) (lf 8043645193033766928412) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244527) (lf 1026940568519524404) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025162911) (lf 8486511197877514797142) (lf 123710025162911) (lf 123710025162911)) (node (lf 3424567) (lf 1130525564072607792) (lf 3424567) (lf 3424567))) (node (node (lf 2214846487) (lf 123151745237032) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311429) (lf 1026920777712959542) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584129065) (lf 1103492968507588616) (lf 7584129065) (lf 7584129065)) (node (lf 3506547) (lf 6272559594774731063308) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1335443) (lf 136348770959412) (lf 1335443) (lf 1335443)) (node (lf 126456052375714) (lf 94565113954348) (lf 126456052375714) (lf 126456052375714)) (node (lf 131955087179920) (lf 7822338327135587500096) (lf 131955087179920) (lf 131955087179920)) (node (lf 8523800679) (lf 134703730999318) (lf 8523800679) (lf 8523800679))) (node (node (lf 385041) (lf 900805692213231644) (lf 385041) (lf 385041)) (node (lf 132503030833297) (lf 136347495383092) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709622493385) (lf 1026930673317609544) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293453) (lf 1103500666968145956) (lf 3293453) (lf 3293453))) (node (node (lf 14563942537) (lf 1035913683316555804) (lf 14563942537) (lf 14563942537)) (node (lf 139650863194270) (lf 126450951569460) (lf 139650863194270) (lf 139650863194270)) (node (lf 15101321437) (lf 1035947768177016922) (lf 15101321437) (lf 15101321437)) (node (lf 3293515) (lf 1103500668712976446) (lf 3293515) (lf 3293515))) (node (node (lf 1318945) (lf 1144019866924613672) (lf 1318945) (lf 1318945)) (node (lf 15436792002) (lf 1144019866924613690) (lf 15436792002) (lf 15436792002)) (node (lf 1630361895557480490) (lf 1103472078054785036) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539327) (lf 6494001588452941152268) (lf 3539327) (lf 3539327)))) (node (node (node (lf 10000343173) (lf 125351036928011) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 1144008871808286764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043744303020015894674) (lf 8486484164185122619456) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2039929) (lf 1103478676064174106) (lf 2039929) (lf 2039929))) (node (node (lf 2214731785) (lf 864776894657495068) (lf 2214731785) (lf 2214731785)) (node (lf 11437512780695877238806) (lf 981894675969933364) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558295504352788506) (lf 9150548943038434689100) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326231) (lf 1130514568285077542) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897477251082) (lf 1116987273641295912) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 1035927976698921014) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 1117018059967381604) (lf 15504007331) (lf 15504007331)) (node (lf 3440987) (lf 1103512764146368586) (lf 3440987) (lf 3440987))) (node (node (lf 106113677893777) (lf 963886874261880872) (lf 106113677893777) (lf 106113677893777)) (node (lf 1663051) (lf 963886874261880890) (lf 1663051) (lf 1663051)) (node (lf 61030076833871) (lf 1103503963892465676) (lf 61030076833871) (lf 61030076833871)) (node (lf 3489988619) (lf 6125039693076896153626) (lf 3489988619) (lf 3489988619)))) (node (node (node (lf 9740205152082650513412) (lf 1080969473014235200) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 95119232770189) (lf 9150485875051465343020) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834291348) (lf 1116998268758081600) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826438225983) (lf 1130494776672829472) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812127763) (lf 864776894657544220) (lf 1812127763) (lf 1812127763)) (node (lf 4228341803) (lf 1008922871206674484) (lf 4228341803) (lf 4228341803)) (node (lf 14832804045) (lf 9150593983432754987092) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 1103500667370799146) (lf 3162411) (lf 3162411))) (node (node (lf 18143888187405) (lf 100059450884136) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926090784102505085681668) (lf 9150485880549023481910) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007335) (lf 1103469878763061256) (lf 15504007335) (lf 15504007335)) (node (lf 3359083) (lf 828752500516749320) (lf 3359083) (lf 3359083))) (node (node (lf 15235080355) (lf 1035947767908483112) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 119853881704506) (lf 1679437) (lf 1679437)) (node (lf 16175177905) (lf 1103478675661520916) (lf 16175177905) (lf 16175177905)) (node (lf 94567328596012) (lf 909828290939273254) (lf 94567328596012) (lf 94567328596012))))) (node (node (node (node (lf 286731) (lf 117657073008692) (lf 286731) (lf 286731)) (node (lf 30239724216359) (lf 139646433312808) (lf 30239724216359) (lf 30239724216359)) (node (lf 15101173961) (lf 1117024657037197370) (lf 15101173961) (lf 15101173961)) (node (lf 1859795) (lf 134701314785302) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017453136398098442) (lf 1144034161448697946) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 35737416605737) (lf 1144014369366392884) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426865737) (lf 9371909869724328706120) (lf 66526426865737) (lf 66526426865737)) (node (lf 3514795) (lf 1130494776941264932) (lf 3514795) (lf 3514795))) (node (node (lf 10256777031044682629126) (lf 9150449837458353291292) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576148527) (lf 1144034160575987764) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202699612319) (lf 8486529212276024311894) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277119) (lf 134703329247300) (lf 3277119) (lf 3277119))) (node (node (lf 4228112411) (lf 131948912001064) (lf 4228112411) (lf 4228112411)) (node (lf 8412634141899923931268) (lf 9372062982216054931510) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121098313) (lf 1103503963624030216) (lf 8121098313) (lf 8121098313)) (node (lf 3424633) (lf 7231790286609372577804) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1089541) (lf 1116992772475125814) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 7379517379178834346028) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839167571) (lf 9371864829330008408128) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 134705073340438) (lf 7986798647) (lf 7986798647))) (node (node (lf 385055) (lf 1116978477548240924) (lf 385055) (lf 385055)) (node (lf 1080969475564863632) (lf 954868679756480564) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14564368585) (lf 8855473093253559795784) (lf 14564368585) (lf 14564368585)) (node (lf 3260687) (lf 1130534359360454692) (lf 3260687) (lf 3260687))) (node (node (lf 118757994430600) (lf 1144000075715657756) (lf 118757994430600) (lf 118757994430600)) (node (lf 4362592289) (lf 131948912394292) (lf 4362592289) (lf 4362592289)) (node (lf 15101305049) (lf 1144034160576118874) (lf 15101305049) (lf 15101305049)) (node (lf 3490125) (lf 1130534361105285182) (lf 3490125) (lf 3490125))) (node (node (lf 10625756950164884652048) (lf 981894675969933352) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4899512329) (lf 981894675969933370) (lf 4899512329) (lf 4899512329)) (node (lf 15906676941) (lf 1103475376589717516) (lf 15906676941) (lf 15906676941)) (node (lf 85771235524636) (lf 972878683977744396) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 11074117765) (lf 7114014731) (lf 11074117765) (lf 11074117765)) (node (lf 11544125578) (lf 8043645201829859950636) (lf 11544125578) (lf 11544125578)) (node (lf 1531272257522515988) (lf 8412724209487914467392) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1121531563521802424) (lf 1103486372645683226) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805715085) (lf 963856087936040988) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669479) (lf 109958276907060) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 8043744303011894837332) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277083) (lf 1103512761730449446) (lf 3277083) (lf 3277083))) (node (node (lf 120407060603027) (lf 109955995041832) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235326147) (lf 7527136373262611120182) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 9372063008604333998182) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244383) (lf 1103512765085892696) (lf 3244383) (lf 3244383))) (node (node (lf 15101075617) (lf 116555346772008) (lf 15101075617) (lf 15101075617)) (node (lf 58829040083011) (lf 1080980466318344250) (lf 58829040083011) (lf 58829040083011)) (node (lf 110621361578709332299202606) (lf 134700106694676) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 109960491499560) (lf 6494001599448057430048) (lf 109960491499560) (lf 109960491499560)))) (node (node (node (lf 109960827576452) (lf 1026930672914726923) (lf 109960827576452) (lf 109960827576452)) (node (lf 1062946280693907620) (lf 9150539918246993887276) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122610110882003) (lf 9372062987713613070400) (lf 122610110882003) (lf 122610110882003)) (node (lf 140203773386943) (lf 1130500274231050272) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013756563) (lf 963856087936090140) (lf 12013756563) (lf 12013756563)) (node (lf 532539) (lf 1080980466318344244) (lf 532539) (lf 532539)) (node (lf 1826911) (lf 8855464092651374805076) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 1130534359763107882) (lf 3309867) (lf 3309867))) (node (node (lf 121506572230805) (lf 981884780365135912) (lf 121506572230805) (lf 121506572230805)) (node (lf 117111478853827) (lf 8043744286519220420662) (lf 117111478853827) (lf 117111478853827)) (node (lf 7584145509) (lf 1103473177297993736) (lf 7584145509) (lf 7584145509)) (node (lf 3506539) (lf 828753600028393480) (lf 3506539) (lf 3506539))) (node (node (lf 29139809902627) (lf 1144034160575987752) (lf 29139809902627) (lf 29139809902627)) (node (lf 1495237412451287052) (lf 1035951066443415610) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811091) (lf 1103486372243030036) (lf 811091) (lf 811091)) (node (lf 981879286095626284) (lf 8191327237512327004198) (lf 981879286095626284) (lf 981879286095626284))))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154631229492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 864785690750517292) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15101173905) (lf 8043681241621995257920) (lf 15101173905) (lf 15101173905)) (node (lf 2040053) (lf 134701985955862) (lf 2040053) (lf 2040053))) (node (node (lf 95118293049477) (lf 1080989264223535204) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416572945) (lf 116553870164020) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311441764553) (lf 981894677043822664) (lf 119311441764553) (lf 119311441764553)) (node (lf 3227913) (lf 1130500274499485732) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546408279781031942) (lf 9150485866255372320796) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 96114251527134608588390430) (lf 1080987063388209204) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1144037465621479582) (lf 9150621006130030886998) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3178821) (lf 134704671424600) (lf 3178821) (lf 3178821))) (node (node (lf 6375858207) (lf 963875879145439272) (lf 6375858207) (lf 6375858207)) (node (lf 14430052547) (lf 963875879145439290) (lf 14430052547) (lf 14430052547)) (node (lf 13282196226605658701896) (lf 1103463281961631756) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3187075) (lf 8781316788803793485836) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 109955995090955) (lf 4630585349) (lf 4630585349)) (node (lf 3288670245) (lf 963864884029112364) (lf 3288670245) (lf 3288670245)) (node (lf 14698586323) (lf 8412670166292385923136) (lf 14698586323) (lf 14698586323)) (node (lf 16712130775) (lf 1103469879971020826) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187979) (lf 7084324429206577840156) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 1026926274868150324) (lf 12282388643) (lf 12282388643)) (node (lf 16711950553) (lf 9150666034429723279432) (lf 16711950553) (lf 16711950553)) (node (lf 3227925) (lf 1130500274633703462) (lf 3227925) (lf 3227925))) (node (node (lf 972878685320413320) (lf 900814488306286632) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691389089) (lf 1144046255204073524) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859683) (lf 9150612004428334268512) (lf 1859683) (lf 1859683)) (node (lf 3473749) (lf 1103503967650562116) (lf 3473749) (lf 3473749))) (node (node (lf 106113677910173) (lf 109958276907048) (lf 106113677910173) (lf 106113677910173)) (node (lf 13490495625) (lf 109958276907066) (lf 13490495625) (lf 13490495625)) (node (lf 62129856929895) (lf 134702523580428) (lf 62129856929895) (lf 62129856929895)) (node (lf 864776899690758172) (lf 7010456383720266088468) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 13221798021) (lf 136348770959418) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 9150449846254446313516) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112149942421) (lf 9371954901322555981888) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056411) (lf 1130514567479771162) (lf 2056411) (lf 2056411))) (node (node (lf 11879456905) (lf 1035913683047710748) (lf 11879456905) (lf 11879456905)) (node (lf 1107986675685277862) (lf 954875276826345524) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956382669815962) (lf 9150548947436481200212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244321) (lf 134702523826218) (lf 3244321) (lf 3244321))) (node (node (lf 981871590655615114) (lf 119852807651368) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14161633475) (lf 864791191127326774) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820260036) (lf 1103458883646619656) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440993) (lf 6124949611188743929864) (lf 3440993) (lf 3440993))) (node (node (lf 2885984291) (lf 1008923970718318632) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 1008923970718318650) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17047617775) (lf 1103469879568367636) (lf 17047617775) (lf 17047617775)) (node (lf 125353654517800) (lf 8191102056431446442020) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 352267) (lf 1080976068271767563) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 9150611975841031946284) (lf 3288719403) (lf 3288719403)) (node (lf 14967038163) (lf 7896161336625625464904) (lf 14967038163) (lf 14967038163)) (node (lf 1148555359906676926) (lf 1130507970812559392) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 46732801187861) (lf 1035913683047759900) (lf 46732801187861) (lf 46732801187861)) (node (lf 532533) (lf 1008923970718318644) (lf 532533) (lf 532533)) (node (lf 69825364451415) (lf 9150666041026793046100) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244337) (lf 1130507971886301232) (lf 3244337) (lf 3244337))) (node (node (lf 121506572181645) (lf 1116992771199516712) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377182403) (lf 9371909859828724056118) (lf 125908377182403) (lf 125908377182403)) (node (lf 8121098343) (lf 1103478674856214536) (lf 8121098343) (lf 8121098343)) (node (lf 3285391) (lf 828759097586614280) (lf 3285391) (lf 3285391))) (node (node (lf 55528894341157) (lf 1144037459110920232) (lf 55528894341157) (lf 55528894341157)) (node (lf 15906480331) (lf 1035953265466703930) (lf 15906480331) (lf 15906480331)) (node (lf 2023669) (lf 1130514567077117972) (lf 2023669) (lf 2023669)) (node (lf 1080958477897957420) (lf 855785096081817648) (lf 1080958477897957420) (lf 1080958477897957420)))))) (node (node (node (node (node (lf 90117) (lf 105557411659787) (lf 1071961177267748926) (lf 90117)) (node (lf 94569074278532) (lf 1144039658134208552) (lf 94569074278532) (lf 94569074278532)) (node (lf 13758931085) (lf 126450951569466) (lf 13758931085) (lf 13758931085)) (node (lf 2056439) (lf 1130534358286712852) (lf 2056439) (lf 2056439))) (node (node (lf 1663115) (lf 1008922874092453972) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 864791188308672564) (lf 4228243499) (lf 4228243499)) (node (lf 48934106603593) (lf 8855392028460266979400) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227907) (lf 1103500666699710496) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670547) (lf 7379562406379015110684) (lf 117108525670547) (lf 117108525670547)) (node (lf 368669) (lf 1117010363385823284) (lf 368669) (lf 368669)) (node (lf 140202833862875) (lf 9150566962934502342742) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522869) (lf 1103500667773452336) (lf 3522869) (lf 3522869))) (node (node (lf 990879889489035404) (lf 116553870164008) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125907571875973) (lf 9150566945342316298294) (lf 125907571875973) (lf 125907571875973)) (node (lf 6912811049) (lf 1130507969201946632) (lf 6912811049) (lf 6912811049)) (node (lf 3391859) (lf 5903624713299868942348) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1204363) (lf 131948911951883) (lf 1204363) (lf 1204363)) (node (lf 15436406946) (lf 1008900880973856812) (lf 15436406946) (lf 15436406946)) (node (lf 16175079569) (lf 8855337980866691924032) (lf 16175079569) (lf 16175079569)) (node (lf 8121147495) (lf 138001460477974) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046280383705464964) (lf 85765396955164) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91882494649641645491159056) (lf 126450682773556) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 136903762043081) (lf 9150593976835685220424) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195149) (lf 1103489671851704356) (lf 3195149) (lf 3195149))) (node (node (lf 14563844233) (lf 8486529180390187106332) (lf 14563844233) (lf 14563844233)) (node (lf 140200551833759) (lf 1080989262411497524) (lf 140200551833759) (lf 140200551833759)) (node (lf 193520556818520) (lf 1008926170412744794) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195211) (lf 1103489673596534846) (lf 3195211) (lf 3195211))) (node (node (lf 14966579355) (lf 105560230330408) (lf 14966579355) (lf 14966579355)) (node (lf 15436677314) (lf 105560230330426) (lf 15436677314) (lf 15436677314)) (node (lf 61030076604459) (lf 1130488178260787212) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408255) (lf 6272613637970259607564) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4630683653) (lf 119852807700491) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 94565114003500) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134419) (lf 8412679173491640680512) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 1130494776270176282) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140957193) (lf 9150359765465805717532) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 1144019866924613684) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275530) (lf 8412670172889455689804) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227927) (lf 1103489671985922086) (lf 3227927) (lf 3227927))) (node (node (lf 50031738707987) (lf 1026915279751708712) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115624206496) (lf 981884780365168694) (lf 106115624206496) (lf 106115624206496)) (node (lf 15369789635) (lf 8855473108646722584676) (lf 15369789635) (lf 15369789635)) (node (lf 3342681) (lf 1130522267282505802) (lf 3342681) (lf 3342681))) (node (node (lf 10805813393) (lf 1026932871938015272) (lf 10805813393) (lf 10805813393)) (node (lf 13490495625) (lf 1035940071326974010) (lf 13490495625) (lf 13490495625)) (node (lf 62129856897103) (lf 1103492968776024076) (lf 62129856897103) (lf 62129856897103)) (node (lf 94560953106439) (lf 7969876226739257507860) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 9740061023700435124228) (lf 963875882702389312) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288702989) (lf 8412616112101741101100) (lf 3288702989) (lf 3288702989)) (node (lf 9003002018649834406036) (lf 8855473088855513284672) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1941725) (lf 1103472079396962336) (lf 1941725) (lf 1941725))) (node (node (lf 1204243) (lf 819740897981153308) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 1117004865827602484) (lf 16711622839) (lf 16711622839)) (node (lf 15101305045) (lf 9150566961834990714964) (lf 15101305045) (lf 15101305045)) (node (lf 3260711) (lf 1130511270018580522) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236557) (lf 131948911951912) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505183301) (lf 8265042165009354391606) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 137997836271624) (lf 1892455) (lf 1892455)) (node (lf 3506533) (lf 6493974564656153624584) (lf 3506533) (lf 3506533))) (node (node (lf 15235063971) (lf 1144031961552699432) (lf 15235063971) (lf 15235063971)) (node (lf 112163810721930) (lf 1008926169741606970) (lf 112163810721930) (lf 112163810721930)) (node (lf 202317723713584) (lf 1130494775867523092) (lf 202317723713584) (lf 202317723713584)) (node (lf 94561490010123) (lf 828759099599880230) (lf 94561490010123) (lf 94561490010123))))) (node (node (node (node (lf 286727) (lf 116553870114827) (lf 286727) (lf 286727)) (node (lf 125355869642884) (lf 1144040757645852712) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989323) (lf 131948912394298) (lf 6375989323) (lf 6375989323)) (node (lf 2056419) (lf 137999446966294) (lf 2056419) (lf 2056419))) (node (node (lf 80999653353768227677749252) (lf 119856096428122) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 100062672109620) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882121) (lf 8412679177889687191624) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293443) (lf 1103512761327796256) (lf 3293443) (lf 3293443))) (node (node (lf 117108525670533) (lf 8412580074508629049372) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956091) (lf 119853881704500) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202833862815) (lf 1008923971389489238) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522871) (lf 1130534360165761072) (lf 3522871) (lf 3522871))) (node (node (lf 4228128799) (lf 125351036928040) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182341) (lf 9371972910223507357750) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121000009) (lf 1130514566271811592) (lf 8121000009) (lf 8121000009)) (node (lf 3252619) (lf 6493920523659648335884) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 100059450884103) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 1080958476085526572) (lf 26940786663461) (lf 26940786663461)) (node (lf 131956429389968) (lf 8265060184905422045248) (lf 131956429389968) (lf 131956429389968)) (node (lf 8523800663) (lf 138002265882646) (lf 8523800663) (lf 8523800663))) (node (node (lf 647185) (lf 1026906483658653724) (lf 647185) (lf 647185)) (node (lf 132504104607889) (lf 139646432919604) (lf 132504104607889) (lf 132504104607889)) (node (lf 136904298930389) (lf 8855464086054305038408) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162383) (lf 1103503965503078436) (lf 3162383) (lf 3162383))) (node (node (lf 14564139169) (lf 8855473069064303984668) (lf 14564139169) (lf 14564139169)) (node (lf 139650796011678) (lf 1080990361923141684) (lf 139650796011678) (lf 139650796011678)) (node (lf 15101321433) (lf 8855473103149164445786) (lf 15101321433) (lf 15101321433)) (node (lf 3375437) (lf 1130522266477199422) (lf 3375437) (lf 3375437))) (node (node (lf 35736342732817) (lf 918844280247222312) (lf 35736342732817) (lf 35736342732817)) (node (lf 1646665) (lf 918844280247222330) (lf 1646665) (lf 1646665)) (node (lf 16175177957) (lf 1130493675819008012) (lf 16175177957) (lf 16175177957)) (node (lf 85771235426332) (lf 828753600296828940) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 11074084997) (lf 126450682773515) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267570048622602) (lf 7379562415175108132908) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1744981) (lf 981890278997311552) (lf 1744981) (lf 1744981)) (node (lf 206716307161176) (lf 1130500273828397082) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3288473609) (lf 900805692213329948) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091763) (lf 1008916274136809524) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610379350171) (lf 9150593979034708475980) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162395) (lf 1103500667102363686) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957989897410068490) (lf 1144008871808172072) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1614019) (lf 100062672142390) (lf 1614019) (lf 1614019)) (node (lf 1035953273856082082) (lf 9150666049822886068324) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473755) (lf 1130534361910591562) (lf 3473755) (lf 3473755))) (node (node (lf 123705863938193) (lf 1008922871206674472) (lf 123705863938193) (lf 123705863938193)) (node (lf 50033081294923) (lf 1008922871206674490) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438324303) (lf 1130525561656688652) (lf 69826438324303) (lf 69826438324303)) (node (lf 9328558120) (lf 6272613645666841002010) (lf 9328558120) (lf 9328558120)))) (node (node (node (lf 9740205152083120300038) (lf 1116998270033264704) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 97318390243469) (lf 9150503889449974857772) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 1144019866924957760) (lf 1761367) (lf 1761367)) (node (lf 1720444884563640414) (lf 1103475377931894816) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403094675) (lf 900805692213379100) (lf 10403094675) (lf 10403094675)) (node (lf 4228341787) (lf 1026937269984591924) (lf 4228341787) (lf 4228341787)) (node (lf 14832803997) (lf 9371954912317672259668) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 1130522265135022122) (lf 3195179) (lf 3195179))) (node (node (lf 88521223397525) (lf 864791188308672552) (lf 88521223397525) (lf 88521223397525)) (node (lf 97926681079912863791333380) (lf 8412634131997808754742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 1130491476527284232) (lf 16040911015) (lf 16040911015)) (node (lf 3391851) (lf 8191093033839028895752) (lf 3391851) (lf 3391851))) (node (node (lf 12013887651) (lf 119853881704488) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 1080983764853276730) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507124990128) (lf 1130500273425743892) (lf 132507124990128) (lf 132507124990128)) (node (lf 900814492802809900) (lf 972878685722574886) (lf 900814492802809900) (lf 900814492802809900))))) (node (node (node (node (lf 286739) (lf 119852807651339) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 1117024657037197352) (lf 56628540153895) (lf 56628540153895)) (node (lf 16174915785) (lf 1144050653250650170) (lf 16174915785) (lf 16174915785)) (node (lf 1859763) (lf 137999849668630) (lf 1859763) (lf 1859763))) (node (node (lf 81000834017453136196747268) (lf 1026943869671735392) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 62125695672361) (lf 105557411708980) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526963769417) (lf 8265123239698251857992) (lf 66526963769417) (lf 66526963769417)) (node (lf 3383707) (lf 1103475378200330276) (lf 3383707) (lf 3383707))) (node (node (lf 10256777044239291965458) (lf 9371810766343270563868) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 69823216705591) (lf 1026943867054456884) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699579551) (lf 8855464093750886432854) (lf 140202699579551) (lf 140202699579551)) (node (lf 3309887) (lf 138001864130628) (lf 3309887) (lf 3309887))) (node (node (lf 6375596059) (lf 136347495383080) (lf 6375596059) (lf 6375596059)) (node (lf 8412670170696942895236) (lf 900825483422728250) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121098281) (lf 1130525561388253192) (lf 8121098281) (lf 8121098281)) (node (lf 3449251) (lf 7453151215494289850380) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 105557411708935) (lf 872488965) (lf 872488965)) (node (lf 3288670247) (lf 864785690750566444) (lf 3288670247) (lf 3288670247)) (node (lf 6107603027) (lf 7896161332227578953792) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 138003608223766) (lf 7986667575) (lf 7986667575))) (node (node (lf 647199) (lf 1144000075715117084) (lf 647199) (lf 647199)) (node (lf 131954281685136) (lf 963875879145439284) (lf 131954281685136) (lf 131954281685136)) (node (lf 16711885013) (lf 9150620998433449492552) (lf 16711885013) (lf 16711885013)) (node (lf 3293455) (lf 1103475378334548006) (lf 3293455) (lf 3293455))) (node (node (lf 118759605141652) (lf 9150666010240467468316) (lf 118759605141652) (lf 118759605141652)) (node (lf 35738356162593) (lf 136347495776308) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101304993) (lf 9372026973210245202010) (lf 15101304993) (lf 15101304993)) (node (lf 3375445) (lf 1103492972534120516) (lf 3375445) (lf 3375445))) (node (node (lf 87046201075363972919820304) (lf 1008916274136809512) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5973286921) (lf 1008916274136809530) (lf 5973286921) (lf 5973286921)) (node (lf 15906676909) (lf 1130496974353940492) (lf 15906676909) (lf 15906676909)) (node (lf 85765799510027) (lf 693635708220522516) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 13221601413) (lf 9329000506) (lf 13221601413) (lf 13221601413)) (node (lf 94569476931722) (lf 8486367059599694495788) (lf 94569476931722) (lf 94569476931722)) (node (lf 1531270608053633044) (lf 8486511185782886891584) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1121531563521802424) (lf 1130507970409906202) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11879456909) (lf 981870486713958428) (lf 11879456909) (lf 11879456909)) (node (lf 855785096552530086) (lf 1080973869248479284) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 9224371956933029675162) (lf 8265105231896812109908) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293467) (lf 1130534359494672422) (lf 3293467) (lf 3293467))) (node (node (lf 120407194820755) (lf 112155286732840) (lf 120407194820755) (lf 120407194820755)) (node (lf 1663171) (lf 7822284278442500816950) (lf 1663171) (lf 1663171)) (node (lf 130307497681061) (lf 1117024657037197418) (lf 130307497681061) (lf 130307497681061)) (node (lf 3318163) (lf 1130534362850115672) (lf 3318163) (lf 3318163))) (node (node (lf 8265006124671624773776) (lf 1117009263874179112) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 58829979623499) (lf 1117009263874179130) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203907735783) (lf 137998641578004) (lf 140203907735783) (lf 140203907735783)) (node (lf 112155286634507) (lf 828753601639006240) (lf 112155286634507) (lf 112155286634507)))) (node (node (node (lf 1138699) (lf 1080973871060746312) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907596) (lf 981879283881033772) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564384979) (lf 8412634141893413404744) (lf 14564384979) (lf 14564384979)) (node (lf 1148555360443678942) (lf 134702523744288) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14161240211) (lf 981870486714007580) (lf 14161240211) (lf 14161240211)) (node (lf 483381) (lf 1117009263874179124) (lf 483381) (lf 483381)) (node (lf 53332690034775) (lf 9150611997831264501844) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326251) (lf 134702523875376) (lf 3326251) (lf 3326251))) (node (node (lf 88521223348365) (lf 1008906378532012072) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571876035) (lf 8265105215404137693238) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121016421) (lf 1130494775062216712) (lf 8121016421) (lf 8121016421)) (node (lf 3162479) (lf 8191102041038283653128) (lf 3162479) (lf 3162479))) (node (node (lf 29140078370853) (lf 1026943867054456872) (lf 29140078370853) (lf 29140078370853)) (node (lf 182524098150412) (lf 123152416636986) (lf 182524098150412) (lf 182524098150412)) (node (lf 811059) (lf 1130507970007253012) (lf 811059) (lf 811059)) (node (lf 1026915279751708683) (lf 8781650069469870669862) (lf 1026915279751708683) (lf 1026915279751708683))))) (node (node (node (node (lf 1138821) (lf 125351036878859) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 900814488306352172) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16174915729) (lf 8265042170506912530496) (lf 16174915729) (lf 16174915729)) (node (lf 2007269) (lf 138000520839190) (lf 2007269) (lf 2007269))) (node (node (lf 112711552835717) (lf 1080990363735162982) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446953) (lf 117653516009524) (lf 62126769446953) (lf 62126769446953)) (node (lf 136903762043093) (lf 9150566955237920948296) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260681) (lf 134702523777060) (lf 3260681) (lf 3260681))) (node (node (lf 10805747849) (lf 9150539909450900865052) (lf 10805747849) (lf 10805747849)) (node (lf 96114251522628260181950494) (lf 1117015860944044084) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1144037465621446814) (lf 9371981935014948159574) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3195205) (lf 138003206307928) (lf 3195205) (lf 3195205))) (node (node (lf 10805829787) (lf 981890277923356712) (lf 10805829787) (lf 10805829787)) (node (lf 15503794371) (lf 981890277923356730) (lf 15503794371) (lf 15503794371)) (node (lf 13282160192310947151912) (lf 1130484879725854732) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3219847) (lf 693631310174011404) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 109960491499578) (lf 1409392645) (lf 1409392645)) (node (lf 2751766537) (lf 981879282807029804) (lf 2751766537) (lf 2751766537)) (node (lf 14295916739) (lf 954868681233039424) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 1130491477735243802) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302673) (lf 8043555121041219354652) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 1035933474257109044) (lf 12282388627) (lf 12282388627)) (node (lf 16711885001) (lf 9372026963314640552008) (lf 16711885001) (lf 16711885001)) (node (lf 3277077) (lf 134702523793446) (lf 3277077) (lf 3277077))) (node (node (lf 1269787) (lf 954857684640038952) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 1144050653250650164) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 9371972933313251541088) (lf 6913040483) (lf 6913040483)) (node (lf 3490133) (lf 1130525565414785092) (lf 3490133) (lf 3490133))) (node (node (lf 123705863954589) (lf 1080973869248479272) (lf 123705863954589) (lf 123705863954589)) (node (lf 1777865) (lf 1080973869248479290) (lf 1777865) (lf 1777865)) (node (lf 69826572574827) (lf 138001058463756) (lf 69826572574827) (lf 69826572574827)) (node (lf 981870490002604060) (lf 6272613642368306118676) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 73735) (lf 139647305891898) (lf 73735) (lf 73735)) (node (lf 3288703019) (lf 9371810775139363586092) (lf 3288703019) (lf 3288703019)) (node (lf 121510599237829) (lf 8486529200181396406336) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056429) (lf 1103500666297057306) (lf 2056429) (lf 2056429))) (node (node (lf 1187977) (lf 85769020932124) (lf 1187977) (lf 1187977)) (node (lf 1107989974287311014) (lf 981896874993221684) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 15101305051) (lf 8265123246295321624660) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 138001058709546) (lf 3277089) (lf 3277089))) (node (node (lf 981870491076804746) (lf 123151745187880) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235375299) (lf 9150449851752004452406) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820260004) (lf 1130480481410842632) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490145) (lf 6493884492663606050824) (lf 3490145) (lf 3490145))) (node (node (lf 2886000675) (lf 1026938369496236072) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 1035945568885194810) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139654084813030) (lf 1130491477332590612) (lf 139654084813030) (lf 139654084813030)) (node (lf 126453166161960) (lf 8781397866791225835556) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 614411) (lf 1080976070084001868) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 9150620983040286703660) (lf 3288719399) (lf 3288719399)) (node (lf 16577716439) (lf 8265096218100487585864) (lf 16577716439) (lf 16577716439)) (node (lf 3162371) (lf 1103489671583268896) (lf 3162371) (lf 3162371))) (node (node (lf 10182836931262867980292) (lf 85769020981276) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 532525) (lf 1026938369496236084) (lf 532525) (lf 532525)) (node (lf 69825364451359) (lf 8265123247394833252438) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260721) (lf 1103489672657010736) (lf 3260721) (lf 3260721))) (node (node (lf 720662262378037388) (lf 1144014369366392872) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111747322053) (lf 8265123229802647207990) (lf 117111747322053) (lf 117111747322053)) (node (lf 7584145481) (lf 1130500272620437512) (lf 7584145481) (lf 7584145481)) (node (lf 3309935) (lf 855785093397463048) (lf 3309935) (lf 3309935))) (node (node (lf 88253503491431971867082756) (lf 1035953265466703912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758980237) (lf 125351439925306) (lf 13758980237) (lf 13758980237)) (node (lf 2056437) (lf 1103500665894404116) (lf 2056437) (lf 2056437)) (node (lf 1116987274916986924) (lf 972878686393663536) (lf 1116987274916986924) (lf 1116987274916986924)))))) (node (node (node (node (node (lf 155653) (lf 105562444922932) (lf 999910180299456586) (lf 155653)) (node (lf 125355869642914) (lf 126450951569448) (lf 125355869642914) (lf 125355869642914)) (node (lf 14832738445) (lf 1080990361923141690) (lf 14832738445) (lf 14832738445)) (node (lf 2023651) (lf 134700509380630) (lf 2023651) (lf 2023651))) (node (node (lf 1155085) (lf 1026937272601968724) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 954863182198259764) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882133) (lf 9150539933640156676168) (lf 66526426882133) (lf 66526426882133)) (node (lf 3252619) (lf 1130522264463933472) (lf 3252619) (lf 3252619))) (node (node (lf 10537312389) (lf 7527136358968959959068) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 1144031961552699444) (lf 1564735) (lf 1564735)) (node (lf 123710025195679) (lf 9371927891819419615318) (lf 123710025195679) (lf 123710025195679)) (node (lf 3359031) (lf 1130522265537675312) (lf 3359031) (lf 3359031))) (node (node (lf 1302559) (lf 117653516009512) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 9371927874227233570870) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121098341) (lf 1103489669972656136) (lf 8121098341) (lf 8121098341)) (node (lf 3424627) (lf 6051198665889813790732) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1335435) (lf 131950724382772) (lf 1335435) (lf 1335435)) (node (lf 126456052375714) (lf 1026915279751774252) (lf 126456052375714) (lf 126456052375714)) (node (lf 131956429390024) (lf 9150485886046581620800) (lf 131956429390024) (lf 131956429390024)) (node (lf 8121147479) (lf 134703328296982) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046286980976582794) (lf 85765799608348) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751766673) (lf 7114014772) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564384969) (lf 9371954905720602493000) (lf 14564384969) (lf 14564384969)) (node (lf 3244301) (lf 1103492970386636836) (lf 3244301) (lf 3244301))) (node (node (lf 14564139157) (lf 9150611967044938924060) (lf 14564139157) (lf 14564139157)) (node (lf 105565935550622) (lf 1117018059967332404) (lf 105565935550622) (lf 105565935550622)) (node (lf 1585320401457315872) (lf 8486529214475047567450) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244363) (lf 1130511271360757822) (lf 3244363) (lf 3244363))) (node (node (lf 14966841503) (lf 1080969471201902632) (lf 14966841503) (lf 14966841503)) (node (lf 126458200129730) (lf 1080969471201902650) (lf 126458200129730) (lf 126458200129730)) (node (lf 1630363545429098570) (lf 1103469879031496716) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3441023) (lf 7010483400919983849484) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630814725) (lf 119856096297018) (lf 4630814725) (lf 4630814725)) (node (lf 58827831894059) (lf 1080958476085575724) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698569923) (lf 8265123235300205346880) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 1103475377529241626) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731789) (lf 819740897712701468) (lf 2214731789) (lf 2214731789)) (node (lf 34638307581975) (lf 918844280247222324) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275482) (lf 9150539935839179931724) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277079) (lf 1130511269750145062) (lf 3277079) (lf 3277079))) (node (node (lf 85231410240267290920763402) (lf 1035922479140667432) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115221553312) (lf 1008906378532044854) (lf 106115221553312) (lf 106115221553312)) (node (lf 15369789603) (lf 9150621013826612281444) (lf 15369789603) (lf 15369789603)) (node (lf 3359067) (lf 1103503968053215306) (lf 3359067) (lf 3359067))) (node (node (lf 12953329821) (lf 1035940071326973992) (lf 12953329821) (lf 12953329821)) (node (lf 119310502109321) (lf 112157300195386) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826572574799) (lf 1130514566540247052) (lf 69826572574799) (lf 69826572574799)) (node (lf 94560953106443) (lf 720660604922314774) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 9740205138888510980100) (lf 981890281211904064) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292645) (lf 8486403088396713525292) (lf 97318390292645) (lf 97318390292645)) (node (lf 9002984002601856041108) (lf 9371981922920320254016) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 137455329968348) (lf 1130493677161185312) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1543675923) (lf 8043600157037493141532) (lf 1543675923) (lf 1543675923)) (node (lf 16711688377) (lf 1144026463994478644) (lf 16711688377) (lf 16711688377)) (node (lf 15101305037) (lf 8412724220483030745172) (lf 15101305037) (lf 15101305037)) (node (lf 3309863) (lf 1103492970789290026) (lf 3309863) (lf 3309863))) (node (node (lf 2214830107) (lf 136347495333928) (lf 2214830107) (lf 2214830107)) (node (lf 55531042054213) (lf 8412616117599299239990) (lf 55531042054213) (lf 55531042054213)) (node (lf 7986864231) (lf 1103466580228128776) (lf 7986864231) (lf 7986864231)) (node (lf 3309929) (lf 6125057697579801018376) (lf 3309929) (lf 3309929))) (node (node (lf 11476983971) (lf 1008926169741606952) (lf 11476983971) (lf 11476983971)) (node (lf 119860459298954) (lf 1026940568519524410) (lf 119860459298954) (lf 119860459298954)) (node (lf 16175194349) (lf 1103475377126588436) (lf 16175194349) (lf 16175194349)) (node (lf 94567328546860) (lf 855785095410728998) (lf 94567328546860) (lf 94567328546860))))) (node (node (node (node (lf 548871) (lf 116557561364532) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 131948912394280) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 136347495776314) (lf 7449731147) (lf 7449731147)) (node (lf 2056403) (lf 134701180551190) (lf 2056403) (lf 2056403))) (node (node (lf 81000833945388945089052676) (lf 1080983766665396314) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 1080963973643681844) (lf 1450033) (lf 1450033)) (node (lf 53332287332425) (lf 8855401035659521736776) (lf 53332287332425) (lf 53332287332425)) (node (lf 3318163) (lf 1130534359092019232) (lf 3318163) (lf 3318163))) (node (node (lf 954848892909928580) (lf 8486367050803601473564) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356211759) (lf 1080983764853276724) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202699612375) (lf 8855446079352376918102) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162431) (lf 134702926594110) (lf 3162431) (lf 3162431))) (node (node (lf 6375612447) (lf 126450682773544) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172896167502018) (lf 9371981917422762115126) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8120999977) (lf 1103500665089097736) (lf 8120999977) (lf 8120999977)) (node (lf 3375481) (lf 828743704692031500) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597603) (lf 100064886734902) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 1116987273641361452) (lf 22542605918217) (lf 22542605918217)) (node (lf 131956429357200) (lf 8412634137495366893632) (lf 131956429357200) (lf 131956429357200)) (node (lf 8523800631) (lf 134704670638102) (lf 8523800631) (lf 8523800631))) (node (node (lf 253963) (lf 1035913683047612444) (lf 253963) (lf 253963)) (node (lf 105564995944592) (lf 900825483422728244) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101272277) (lf 9150611991234194735176) (lf 15101272277) (lf 15101272277)) (node (lf 3211535) (lf 1130525563267301412) (lf 3211535) (lf 3211535))) (node (node (lf 14564139145) (lf 9150620974244193681436) (lf 14564139145) (lf 14564139145)) (node (lf 1581121) (lf 1117019159478976564) (lf 1581121) (lf 1581121)) (node (lf 123710025179297) (lf 9371981937213971415130) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391821) (lf 1103503967247908926) (lf 3391821) (lf 3391821))) (node (node (lf 53330676293661) (lf 954873077803057192) (lf 53330676293661) (lf 53330676293661)) (node (lf 5973286981) (lf 954873077803057210) (lf 5973286981) (lf 5973286981)) (node (lf 16175177933) (lf 1103473177566429196) (lf 16175177933) (lf 16175177933)) (node (lf 774704907143184412) (lf 7453250294686092181516) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 13221568645) (lf 126453166161978) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 7527136367765052981292) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933972254741) (lf 8855419045659984740416) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437720) (lf 134702523695130) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3288604689) (lf 918820090991247388) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957927) (lf 1026930672914726964) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066955) (lf 9150611993433217990732) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195163) (lf 1130522264866586662) (lf 3195163) (lf 3195163))) (node (node (lf 87421711769747) (lf 3892740136) (lf 87421711769747) (lf 87421711769747)) (node (lf 13624713411) (lf 1116992771199549494) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1117019159479009382) (lf 1876069) (lf 1876069)) (node (lf 3490139) (lf 1103503968992739416) (lf 3490139) (lf 3490139))) (node (node (lf 123708011454621) (lf 1026937269984591912) (lf 123708011454621) (lf 123708011454621)) (node (lf 58829174317131) (lf 1035944469373550650) (lf 58829174317131) (lf 58829174317131)) (node (lf 110620845065368920025317422) (lf 1103512759985618956) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 100059182333963) (lf 7010483408616565243930) (lf 100059182333963) (lf 100059182333963)))) (node (node (node (lf 13490004101) (lf 1144019866924613643) (lf 13490004101) (lf 13490004101)) (node (lf 130304007577741) (lf 8265096202707324796972) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775720983) (lf 9150666030031676768320) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720444884563640382) (lf 1130496975696117792) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013707411) (lf 918820090991296540) (lf 12013707411) (lf 12013707411)) (node (lf 3959775259) (lf 1035944469373550644) (lf 3959775259) (lf 3959775259)) (node (lf 14832738461) (lf 8486529211176512684116) (lf 14832738461) (lf 14832738461)) (node (lf 3244331) (lf 1103503965905731626) (lf 3244331) (lf 3244331))) (node (node (lf 88521223397517) (lf 900819985864507432) (lf 88521223397517) (lf 88521223397517)) (node (lf 97926681115941660810297348) (lf 9371864823832450269238) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 1103472077786349576) (lf 16577781927) (lf 16577781927)) (node (lf 3441003) (lf 8781388844198808289288) (lf 3441003) (lf 3441003))) (node (node (lf 15235113123) (lf 1080983764853276712) (lf 15235113123) (lf 15235113123)) (node (lf 182524098199620) (lf 1117012562409111610) (lf 182524098199620) (lf 182524098199620)) (node (lf 974947) (lf 134702523645972) (lf 974947) (lf 974947)) (node (lf 918828887084204043) (lf 999900283486847014) (lf 918828887084204043) (lf 918828887084204043))))) (node (node (node (node (lf 548883) (lf 119856096297012) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 1144050653250650152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758963857) (lf 7527172407557188288576) (lf 13758963857) (lf 13758963857)) (node (lf 1728691) (lf 134701583253526) (lf 1728691) (lf 1728691))) (node (node (lf 95118293082253) (lf 1080987065200279648) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416605713) (lf 109955995090996) (lf 35737416605713) (lf 35737416605713)) (node (lf 12691792317210438565960) (lf 8412697192288196706376) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3178761) (lf 1130496975964553252) (lf 3178761) (lf 3178761))) (node (node (lf 10256777044238822162438) (lf 8412616103305648078876) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 96111964126363120197550110) (lf 1035951066443415604) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1144037465621479638) (lf 9150611998930776129622) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3350935) (lf 134703731900490) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 139646432919592) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 918839882200645690) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7583899689) (lf 1103512759717183496) (lf 7583899689) (lf 7583899689)) (node (lf 3506553) (lf 7969660049559096819724) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1409359877) (lf 105557411708939) (lf 1409359877) (lf 1409359877)) (node (lf 2751782921) (lf 900814488306401324) (lf 2751782921) (lf 2751782921)) (node (lf 6107619411) (lf 8043735284817523802176) (lf 6107619411) (lf 6107619411)) (node (lf 17114800375) (lf 134706147213334) (lf 17114800375) (lf 17114800375))) (node (node (lf 647215) (lf 774704901304713244) (lf 647215) (lf 647215)) (node (lf 3691421747) (lf 981890277923356724) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930377) (lf 9371981927318366765128) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326223) (lf 1130496976098770982) (lf 3326223) (lf 3326223))) (node (node (lf 118759605043336) (lf 94561490010152) (lf 118759605043336) (lf 118759605043336)) (node (lf 4362477601) (lf 139646433312820) (lf 4362477601) (lf 4362477601)) (node (lf 15101272225) (lf 9372063002007264231514) (lf 15101272225) (lf 15101272225)) (node (lf 3391829) (lf 1130514570298343492) (lf 3391829) (lf 3391829))) (node (node (lf 10625756967207516225552) (lf 1026930672914726952) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1646789) (lf 1026930672914726970) (lf 1646789) (lf 1646789)) (node (lf 15906480301) (lf 1103478675124649996) (lf 15906480301) (lf 15906480301)) (node (lf 85771235573788) (lf 6125012668180596998164) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 11074183301) (lf 131950724382778) (lf 11074183301) (lf 11074183301)) (node (lf 11476942986) (lf 864785693569187884) (lf 11476942986) (lf 11476942986)) (node (lf 1531272257522401300) (lf 1008911876761583680) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 136905573990584) (lf 1103489671180615706) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1187981) (lf 1008892084880834588) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651925158) (lf 1117002666804314164) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 8412679184486756958292) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178785) (lf 1103478677137915946) (lf 3178785) (lf 3178785))) (node (node (lf 711654513434574986) (lf 116553870114856) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1728707) (lf 8043645207327418089526) (lf 1728707) (lf 1728707)) (node (lf 125909316706469) (lf 1144050653250650218) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375457) (lf 1130534363252768862) (lf 3375457) (lf 3375457))) (node (node (lf 1335331) (lf 1144030862041055272) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 1144030862041055290) (lf 58829979639883) (lf 58829979639883)) (node (lf 139654084813030) (lf 1103466581033435156) (lf 139654084813030) (lf 139654084813030)) (node (lf 117657073008680) (lf 6494001601647080685604) (lf 117657073008680) (lf 117657073008680)))) (node (node (node (lf 106507) (lf 1117002668079775816) (lf 106507) (lf 106507)) (node (lf 1062944631225090188) (lf 9150566939844758159404) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14967054551) (lf 918844282260521032) (lf 14967054551) (lf 14967054551)) (node (lf 1148555360443678910) (lf 138001058627616) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 945853788618653843) (lf 1008892084880883740) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 483373) (lf 1144030862041055284) (lf 483373) (lf 483373)) (node (lf 69825498701915) (lf 9371972926716181774420) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178801) (lf 138001058758704) (lf 3178801) (lf 3178801))) (node (node (lf 121506840682645) (lf 1026920777309929512) (lf 121506840682645) (lf 121506840682645)) (node (lf 117111747289283) (lf 8855401025763917086774) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040457) (lf 1103475376321282056) (lf 6913040457) (lf 6913040457)) (node (lf 3211631) (lf 8781397851398063046664) (lf 3211631) (lf 3211631))) (node (node (lf 55528357437477) (lf 1035951066443415592) (lf 55528357437477) (lf 55528357437477)) (node (lf 13758980293) (lf 1117015860944044090) (lf 13758980293) (lf 13758980293)) (node (lf 679987) (lf 1103489670777962516) (lf 679987) (lf 679987)) (node (lf 94567328989228) (lf 855785095679164458) (lf 94567328989228) (lf 94567328989228))))) (node (node (node (node (lf 1204357) (lf 126450682724363) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 954857684640104492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16175079625) (lf 8412616123096857378880) (lf 16175079625) (lf 16175079625)) (node (lf 2007253) (lf 16443179030) (lf 2007253) (lf 2007253))) (node (node (lf 112711552966797) (lf 131950724382826) (lf 112711552966797) (lf 112711552966797)) (node (lf 91880723694654925561987088) (lf 119852807700532) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14564384981) (lf 9371927884122838220872) (lf 14564384981) (lf 14564384981)) (node (lf 3293449) (lf 138001058660388) (lf 3293449) (lf 3293449))) (node (node (lf 12416458901) (lf 8265123215508996046876) (lf 12416458901) (lf 12416458901)) (node (lf 106115691372703) (lf 1144037459110920244) (lf 106115691372703) (lf 106115691372703)) (node (lf 1144036915530088606) (lf 9150666042126304673878) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3260741) (lf 134705074077790) (lf 3260741) (lf 3260741))) (node (node (lf 12819112095) (lf 1008911876090232872) (lf 12819112095) (lf 12819112095)) (node (lf 15503909065) (lf 1008911876090232890) (lf 15503909065) (lf 15503909065)) (node (lf 13282196221107966115880) (lf 134699569823756) (lf 13282196221107966115880) (lf 13282196221107966115880)) (node (lf 3416479) (lf 6125012663782550487052) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483134469) (lf 116553870163979) (lf 2483134469) (lf 2483134469)) (node (lf 3288670217) (lf 1008900880973905964) (lf 3288670217) (lf 3288670217)) (node (lf 14295916691) (lf 9150539929242110165056) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 1103472078994309146) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302667) (lf 8264916049926136627228) (lf 1302667) (lf 1302667)) (node (lf 100067571941522) (lf 105560230330420) (lf 100067571941522) (lf 100067571941522)) (node (lf 9150593986187843240136) (lf 9372062992111659581512) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3326229) (lf 138001058676774) (lf 3326229) (lf 3326229))) (node (node (lf 50029725442067) (lf 963864884028997672) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115288670369) (lf 864791188308705334) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181475939) (lf 9371981940512506298464) (lf 7181475939) (lf 7181475939)) (node (lf 3359063) (lf 1103512763743715396) (lf 3359063) (lf 3359063))) (node (node (lf 12953329823) (lf 1117002666804314152) (lf 12953329823) (lf 12953329823)) (node (lf 1646729) (lf 1117002666804314170) (lf 1646729) (lf 1646729)) (node (lf 62129856929871) (lf 1103486371706159116) (lf 62129856929871) (lf 62129856929871)) (node (lf 1026906486276390940) (lf 7010483405318030360596) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 188423) (lf 900825487919087680) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 7822320301741961707564) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307415701) (lf 9150611986836148224064) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056413) (lf 1130522264061280282) (lf 2056413) (lf 2056413))) (node (node (lf 11879587985) (lf 1080949679992504348) (lf 11879587985) (lf 11879587985)) (node (lf 1107989974220161190) (lf 1008918473160097844) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832853205) (lf 8412697198885266473044) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 1103486373719425066) (lf 3195173) (lf 3195173))) (node (node (lf 981871590588432522) (lf 125351036878888) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1613893) (lf 9371810780636921724982) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 1103463281693196296) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3514795) (lf 6124985639985762959368) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 1035945568885194792) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385855918090) (lf 117654858416186) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17047609574) (lf 1103472078591655956) (lf 17047609574) (lf 17047609574)) (node (lf 131950724382760) (lf 855785095276511268) (lf 131950724382760) (lf 131950724382760)))) (node (node (node (lf 1155211) (lf 1117004867103031372) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 1144008871808679980) (lf 4228259887) (lf 4228259887)) (node (lf 1108007568621101266) (lf 8412670170690432434248) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3187075) (lf 1130511269347491872) (lf 3187075) (lf 3187075))) (node (node (lf 10182981046450943836164) (lf 1080949679992553500) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 532509) (lf 1035945568885194804) (lf 532509) (lf 532509)) (node (lf 105784551419033653416149022) (lf 8412697199984778100822) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309873) (lf 1130511270421233712) (lf 3309873) (lf 3309873))) (node (node (lf 990879889489084564) (lf 105557411708968) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907840344261) (lf 8412697182392592056374) (lf 125907840344261) (lf 125907840344261)) (node (lf 7584145449) (lf 134702523547656) (lf 7584145449) (lf 7584145449)) (node (lf 3342703) (lf 972878683709308936) (lf 3342703) (lf 3342703))) (node (node (lf 88255274378863047984037892) (lf 125351439925288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713566560397) (lf 1080989262411497530) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 1103503964429336596) (lf 2007267) (lf 2007267)) (node (lf 100064886702132) (lf 882809992917844030) (lf 100064886702132) (lf 100064886702132)))))) (node (node (node (node (node (lf 286725) (lf 109955995041803) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 1080990361923141672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15906480269) (lf 1117019159478976570) (lf 15906480269) (lf 15906480269)) (node (lf 2023635) (lf 137999044263958) (lf 2023635) (lf 2023635))) (node (node (lf 24740152582149) (lf 1080980468130512980) (lf 24740152582149) (lf 24740152582149)) (node (lf 4228243495) (lf 963870381587218484) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348809) (lf 8043744296414825070664) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260675) (lf 1103503965234642976) (lf 3260675) (lf 3260675))) (node (node (lf 14295474325) (lf 7822284264148849655836) (lf 14295474325) (lf 14295474325)) (node (lf 35738356244535) (lf 1008926169741606964) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202833862871) (lf 8412724221582542372950) (lf 140202833862871) (lf 140202833862871)) (node (lf 3408183) (lf 1103503966308384816) (lf 3408183) (lf 3408183))) (node (node (lf 2214846491) (lf 119852807700520) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289221) (lf 8412724203990356328502) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584129097) (lf 1130511267736879112) (lf 7584129097) (lf 7584129097)) (node (lf 3473779) (lf 6124985642184786214924) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1597579) (lf 136347495333899) (lf 1597579) (lf 1597579)) (node (lf 15436529831) (lf 1035922479140732972) (lf 15436529831) (lf 15436529831)) (node (lf 123158994157712) (lf 9371846814931498893376) (lf 123158994157712) (lf 123158994157712)) (node (lf 8121147447) (lf 138001863180310) (lf 8121147447) (lf 8121147447))) (node (node (lf 253969) (lf 864776894657396764) (lf 253969) (lf 253969)) (node (lf 132504104607917) (lf 131948912001076) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711885015) (lf 8486529204579442917448) (lf 16711885015) (lf 16711885015)) (node (lf 3260685) (lf 1130514568150859812) (lf 3260685) (lf 3260685))) (node (node (lf 12416458889) (lf 9371972895929856196636) (lf 12416458889) (lf 12416458889)) (node (lf 139650863194294) (lf 1144039658134208564) (lf 139650863194294) (lf 139650863194294)) (node (lf 193520556769312) (lf 9371972930014716657754) (lf 193520556769312) (lf 193520556769312)) (node (lf 3260747) (lf 1130514569895690302) (lf 3260747) (lf 3260747))) (node (node (lf 999903581619609754) (lf 1116998268757737512) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 15436792008) (lf 1116998268757737530) (lf 15436792008) (lf 15436792008)) (node (lf 1630363545429098538) (lf 1130491476795719692) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506559) (lf 7453223273088327909388) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9463472261) (lf 123154631229498) (lf 9463472261) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 1116987273641410604) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569875) (lf 8412697187890150195264) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 1130496975293464602) (lf 16577650871) (lf 16577650871))) (node (node (lf 3288473613) (lf 85765799706652) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578662) (lf 954873077803057204) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224209946) (lf 8265105227498765598796) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293463) (lf 1103492970520854566) (lf 3293463) (lf 3293463))) (node (node (lf 85232590831888008332066826) (lf 94565113888808) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 1026920777309962294) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 9371981942711529554020) (lf 15504007363) (lf 15504007363)) (node (lf 3391835) (lf 1130525565817438282) (lf 3391835) (lf 3391835))) (node (node (lf 15100813469) (lf 1117004865827602472) (lf 15100813469) (lf 15100813469)) (node (lf 14564270217) (lf 1117004865827602490) (lf 14564270217) (lf 14564270217)) (node (lf 69826438324327) (lf 1103500665357533196) (lf 69826438324327) (lf 69826438324327)) (node (lf 94567328481320) (lf 101166210138134) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 79791760605864921497911300) (lf 1026926277485690944) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 8855337969871575646252) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002017000365523092) (lf 1080969471202246720) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089087) (lf 1103473178908606496) (lf 2089087) (lf 2089087))) (node (node (lf 1812111379) (lf 819740901202378780) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 963886874261880884) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304989) (lf 8855446078252865290324) (lf 15101304989) (lf 15101304989)) (node (lf 3326247) (lf 1130514568553513002) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 139646432870440) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 8486403093894271664182) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 1130488177992351752) (lf 7449927719) (lf 7449927719)) (node (lf 3342697) (lf 6493992579054663139336) (lf 3342697) (lf 3342697))) (node (node (lf 12013854883) (lf 1026940568519524392) (lf 12013854883) (lf 12013854883)) (node (lf 119860392116362) (lf 1035947767908483130) (lf 119860392116362) (lf 119860392116362)) (node (lf 16175194289) (lf 1130496974890811412) (lf 16175194289) (lf 16175194289)) (node (lf 94561892663307) (lf 882806693175001126) (lf 94561892663307) (lf 94561892663307))))) (node (node (node (node (lf 155659) (lf 117653515960331) (lf 155659) (lf 155659)) (node (lf 30239321546787) (lf 136347495776296) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449862223) (lf 139646433312826) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 137999715434518) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017446539126980612) (lf 1117012563684425818) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416622121) (lf 1116992771199516724) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769429) (lf 9150548940839411433544) (lf 66526963769429) (lf 66526963769429)) (node (lf 3482023) (lf 1103473179177041956) (lf 3482023) (lf 3482023))) (node (node (lf 10256632915856606773254) (lf 864776897476165660) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823350956087) (lf 1117012562409111604) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245099679) (lf 9150593984532266614870) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244351) (lf 138001461477438) (lf 3244351) (lf 3244351))) (node (node (lf 2080595991) (lf 7114014760) (lf 2080595991) (lf 2080595991)) (node (lf 7822338331541218279556) (lf 1144014369366818870) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778593321) (lf 1130522262853320712) (lf 6778593321) (lf 6778593321)) (node (lf 3408249) (lf 7010429357724455305228) (lf 3408249) (lf 3408249)))) (node (node (node (lf 873787397950750852) (lf 864791188308672523) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 2751782949) (lf 1144008871808237612) (lf 2751782949) (lf 2751782949)) (node (lf 1728595) (lf 8486421113790339317824) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 138003205521430) (lf 7986798679) (lf 7986798679))) (node (node (lf 385035) (lf 1080949679992406044) (lf 385035) (lf 385035)) (node (lf 131953275011216) (lf 918839882200645684) (lf 131953275011216) (lf 131953275011216)) (node (lf 136903762026697) (lf 9371972920119112007752) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244303) (lf 1103512761596231716) (lf 3244303) (lf 3244303))) (node (node (lf 101165808386184) (lf 1080949679992946716) (lf 101165808386184) (lf 101165808386184)) (node (lf 4362592305) (lf 1144040757645852724) (lf 4362592305) (lf 4362592305)) (node (lf 15101321377) (lf 1080983764853407834) (lf 15101321377) (lf 15101321377)) (node (lf 3457357) (lf 1130525565012131902) (lf 3457357) (lf 3457357))) (node (node (lf 10625612834976808796176) (lf 963880277192015912) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933166948361) (lf 963880277192015930) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177901) (lf 1130494775330652172) (lf 16175177901) (lf 16175177901)) (node (lf 85765396856843) (lf 855785093665898508) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 10000375941) (lf 7114014727) (lf 10000375941) (lf 10000375941)) (node (lf 94569476931722) (lf 7822284272944942678060) (lf 94569476931722) (lf 94569476931722)) (node (lf 1531272257522516036) (lf 9371927879724791709760) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905708437688) (lf 138001058578458) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 9731940489) (lf 954848888547082268) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091751) (lf 1035937872303685684) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 9372062994310682837068) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 1130525563401519142) (lf 3244315) (lf 3244315))) (node (node (lf 120407194837147) (lf 105557411659816) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161584323) (lf 1144014369366425654) (lf 14161584323) (lf 14161584323)) (node (lf 6778560549) (lf 9150666050922397696102) (lf 6778560549) (lf 6778560549)) (node (lf 3211615) (lf 1130525566756962392) (lf 3211615) (lf 3211615))) (node (node (lf 15100813457) (lf 1035944469373550632) (lf 15100813457) (lf 15100813457)) (node (lf 50032947060803) (lf 116555346772026) (lf 50032947060803) (lf 50032947060803)) (node (lf 110621361578709332567638062) (lf 1130534357749841932) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 9328607272) (lf 828753601236353050) (lf 9328607272) (lf 9328607272)))) (node (node (node (lf 13490069641) (lf 954873081494143048) (lf 13490069641) (lf 13490069641)) (node (lf 792728653582860428) (lf 8412670155297269645356) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12618104422856315822162) (lf 9372026958916594040896) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1720444884563509310) (lf 1103478676466827296) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14161191059) (lf 954848888547131420) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 116555346772020) (lf 34638576050203) (lf 34638576050203)) (node (lf 8265136760400524181660) (lf 1026937270387376212) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3260715) (lf 1130525563669954602) (lf 3260715) (lf 3260715))) (node (node (lf 86322065875085) (lf 954863182198259752) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681115943860034904068) (lf 8412670160794827784246) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1108016365720846502) (lf 1130493675550572552) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457387) (lf 6494001586253917896712) (lf 3457387) (lf 3457387))) (node (node (lf 1351717) (lf 1117012562409111592) (lf 1351717) (lf 1351717)) (node (lf 182524098199564) (lf 1144034160575987770) (lf 182524098199564) (lf 182524098199564)) (node (lf 974931) (lf 138001058529300) (lf 974931) (lf 974931)) (node (lf 981879282806915079) (lf 1071957877524906022) (lf 981879282806915079) (lf 981879282806915079))))) (node (node (node (node (lf 548899) (lf 123151745187851) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 94561892728876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16175079629) (lf 7822320312737077985344) (lf 16175079629) (lf 16175079629)) (node (lf 9224480056518695862450) (lf 138000118136854) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112711552868493) (lf 1117015860944044043) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446957) (lf 112155286782004) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709622509781) (lf 8486484168583169130568) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211529) (lf 1103478676735262756) (lf 3211529) (lf 3211529))) (node (node (lf 10256777044239291965446) (lf 8486403079600620503068) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 96114251527134608856825886) (lf 123152416636980) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1008928926708973726) (lf 9371972927815693402198) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3547567) (lf 138002266783818) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 900825483422728232) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167501956) (lf 954868679756480570) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8120770601) (lf 1130534357481406472) (lf 8120770601) (lf 8120770601)) (node (lf 3539321) (lf 8191020978444014092300) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483101701) (lf 105562444922938) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 954857684640153644) (lf 26940786647049) (lf 26940786647049)) (node (lf 14430150867) (lf 8265096213702441074752) (lf 14430150867) (lf 14430150867)) (node (lf 16712130791) (lf 138004682096662) (lf 16712130791) (lf 16712130791))) (node (node (lf 81605370723245044590002182) (lf 774704901707366428) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 1008911876090232884) (lf 3959873587) (lf 3959873587)) (node (lf 15101272265) (lf 1117002666804592712) (lf 15101272265) (lf 15101272265)) (node (lf 3195157) (lf 1103478676869480486) (lf 3195157) (lf 3195157))) (node (node (lf 118759605141640) (lf 94561892663336) (lf 118759605141640) (lf 118759605141640)) (node (lf 106115691389105) (lf 1117024657037197364) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976714764448) (lf 8486529217773582450784) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3424597) (lf 1103500669115629636) (lf 3424597) (lf 3424597))) (node (node (lf 10805829789) (lf 1035937872303685672) (lf 10805829789) (lf 10805829789)) (node (lf 14564270277) (lf 1035937872303685690) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 1130500272888872972) (lf 1957999) (lf 1957999)) (node (lf 864776894657298439) (lf 6272586620770541846548) (lf 864776894657298439) (lf 864776894657298439)))) (node (node (node (lf 13221666949) (lf 136347495383051) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 8855301941074556616748) (lf 1417261) (lf 1417261)) (node (lf 119311307530437) (lf 9150593972437638709312) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089211) (lf 1130511268944838682) (lf 2089211) (lf 2089211))) (node (node (lf 10805715081) (lf 1026906483658752028) (lf 10805715081) (lf 10805715081)) (node (lf 1107989974287311026) (lf 1144024264971190324) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 9224362949183415074970) (lf 8855401042256591503444) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211553) (lf 1130500274902138922) (lf 3211553) (lf 3211553))) (node (node (lf 8043492070650799079562) (lf 117653515960360) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1859779) (lf 8412580088802280210486) (lf 1859779) (lf 1859779)) (node (lf 130307497435301) (lf 9372063014101892137072) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408225) (lf 5460866824533992112136) (lf 3408225) (lf 3408225))) (node (node (lf 2617548835) (lf 981902372551442472) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 981902372551442490) (lf 58829979607107) (lf 58829979607107)) (node (lf 16108085478) (lf 1130488178797658132) (lf 16108085478) (lf 16108085478)) (node (lf 119856096297000) (lf 828753601907441700) (lf 119856096297000) (lf 119856096297000)))) (node (node (node (lf 221195) (lf 1026932871938015243) (lf 221195) (lf 221195)) (node (lf 1062946280693858444) (lf 9150593961442522431532) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16577667287) (lf 9150503904843137646664) (lf 16577667287) (lf 16577667287)) (node (lf 1148555360443547838) (lf 1103486373048336416) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1220629) (lf 1026906483658801180) (lf 1220629) (lf 1220629)) (node (lf 483357) (lf 981902372551442484) (lf 483357) (lf 483357)) (node (lf 69825498701911) (lf 9150621005030519259220) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211569) (lf 1103486374122078256) (lf 3211569) (lf 3211569))) (node (node (lf 121506840682637) (lf 100062672109608) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907840311491) (lf 9150548930943806783542) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913040425) (lf 1130496974085505032) (lf 6913040425) (lf 6913040425)) (node (lf 3244399) (lf 6494019600652427411464) (lf 3244399) (lf 3244399))) (node (node (lf 55528894308389) (lf 1117015860944044072) (lf 55528894308389) (lf 55528894308389)) (node (lf 14832738507) (lf 1144037459110920250) (lf 14832738507) (lf 14832738507)) (node (lf 1666396739890462770) (lf 1103492969312894996) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1080958476085461003) (lf 7453367404769078444074) (lf 1080958476085461003) (lf 1080958476085461003))))) (node (node (node (node (lf 1335429) (lf 7113965579) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 963864884029063212) (lf 127005875298467) (lf 127005875298467)) (node (lf 15101141137) (lf 8486403099391829803072) (lf 15101141137) (lf 15101141137)) (node (lf 2023543) (lf 16845832214) (lf 2023543) (lf 2023543))) (node (node (lf 6346382602072256233604) (lf 136348770959466) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91882494582086001678942224) (lf 123151745237044) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136904298930391) (lf 8412724213885960978504) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326217) (lf 1103486373316771876) (lf 3326217) (lf 3326217))) (node (node (lf 14563942549) (lf 981870487788011548) (lf 14563942549) (lf 14563942549)) (node (lf 140200686117047) (lf 1035953265466703924) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843297) (lf 9372062999808240975958) (lf 1843297) (lf 1843297)) (node (lf 3342661) (lf 138003608961118) (lf 3342661) (lf 3342661))) (node (node (lf 14966595743) (lf 1026926274868150312) (lf 14966595743) (lf 14966595743)) (node (lf 15503909059) (lf 1026926274868150330) (lf 15503909059) (lf 15503909059)) (node (lf 13282196226605658472488) (lf 137998104707084) (lf 13282196226605658472488) (lf 13282196226605658472488)) (node (lf 3359103) (lf 6272586616372495335436) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630618117) (lf 117653516009483) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 1026915279751823404) (lf 1400875) (lf 1400875)) (node (lf 14698602707) (lf 8043744292016778559552) (lf 14698602707) (lf 14698602707)) (node (lf 17114783959) (lf 1130493676758532122) (lf 17114783959) (lf 17114783959))) (node (node (lf 10604380298) (lf 8412490002516081475612) (lf 10604380298) (lf 10604380298)) (node (lf 3557072917) (lf 1080969471201902644) (lf 3557072917) (lf 3557072917)) (node (lf 1794139) (lf 7896161338824648720460) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 1103486373450989606) (lf 3162391) (lf 3162391))) (node (node (lf 50031738724379) (lf 981879282806915112) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115624272048) (lf 918834384642457654) (lf 106115624272048) (lf 106115624272048)) (node (lf 7181492323) (lf 9150666047623862812768) (lf 7181492323) (lf 7181492323)) (node (lf 3408215) (lf 1130534361507938372) (lf 3408215) (lf 3408215))) (node (node (lf 15100813471) (lf 1144024264971190312) (lf 15100813471) (lf 15100813471)) (node (lf 14564270217) (lf 1144024264971190330) (lf 14564270217) (lf 14564270217)) (node (lf 62129856929839) (lf 1130507969470382092) (lf 62129856929839) (lf 62129856929839)) (node (lf 1080949681804935196) (lf 6494001592850987663380) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 319495) (lf 918839886428602432) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 8043681230626878980140) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330671253) (lf 9371972915721065496640) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007277) (lf 1130525562596212762) (lf 2007277) (lf 2007277))) (node (node (lf 1319057) (lf 1116978477548339228) (lf 1319057) (lf 1319057)) (node (lf 12953526455) (lf 1026932871938015284) (lf 12953526455) (lf 12953526455)) (node (lf 14832853197) (lf 8486484175180238897236) (lf 14832853197) (lf 14832853197)) (node (lf 3162407) (lf 1130507971483648042) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 126450682724392) (lf 1286173) (lf 1286173)) (node (lf 46734412128323) (lf 7822320307239519846454) (lf 46734412128323) (lf 46734412128323)) (node (lf 9003074083391570215076) (lf 1130484879457419272) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391845) (lf 6493920521460625080328) (lf 3391845) (lf 3391845))) (node (node (lf 11476967587) (lf 1080981565829988392) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385788735498) (lf 1117010363385823290) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 1130493676355878932) (lf 1974385) (lf 1974385)) (node (lf 136348770959400) (lf 882806693040783396) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 1269899) (lf 963886874261880843) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 9150666019036560490540) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 8486457146985404858440) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 1103492970118201376) (lf 3195139) (lf 3195139))) (node (node (lf 10537312403) (lf 1116978477548388380) (lf 10537312403) (lf 10537312403)) (node (lf 434221) (lf 117654858416180) (lf 434221) (lf 434221)) (node (lf 105785658223678075989245982) (lf 981902373625217110) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3473717) (lf 1103492971191943216) (lf 3473717) (lf 3473717))) (node (node (lf 990879889489084556) (lf 109955995090984) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377215173) (lf 981884781439172662) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121016393) (lf 138001058430984) (lf 8121016393) (lf 8121016393)) (node (lf 3457393) (lf 666609712141336588) (lf 3457393) (lf 3457393))) (node (node (lf 125905692565667) (lf 1080989262411497512) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832738501) (lf 1117018059967332410) (lf 14832738501) (lf 14832738501)) (node (lf 2007251) (lf 1130525562193559572) (lf 2007251) (lf 2007251)) (node (lf 3892740107) (lf 909831590682116158) (lf 3892740107) (lf 3892740107)))))))
set_option maxRecDepth 524288 in
private def p38962 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x914105826b0cae0cac19482df0689091612280bd21e509166e7820b21d6438c74680c500ea19748768ef10e4e43cc0d281a11eaa38dc730817f02c603a402e90ab217e195c86a80b705023b4c11082c3021e1afc360867d0d021b5436681b1028e051427a8245126143ce10590eb0cae43ca393c20b21d6195c39390f3a18e0ca2393cdcf041643ac8718e8d0052433c730816321da3bc432d827503ba3b4c140805f005a031485f80750cb206941f38f551c6e3d2c85580e909821c9a878c79b0d9943b66e7820b21d6438c74680c5217e01d412b86590cae099412a8eb1005200b401e90cf1cc2058c04586a10cfa1b2c8768329034a0f9c7aa8e371e9643be07484c1028d43b610590c721d7196c139827721cb020487250e98416196c32b80b901760ca415280d504e6439e13b90e583be0952393c147016e1b34368c79b0d5900360a386cd0da21a0434486ad0e4e02dc00683d8a1c7067432b833b86760ca2105c20b1e41438636887790e4d4356074805d21a9437e05b90b50da9437632c90db80fe0562857d0af02c601f46e750d98cae0caa105c6572196082c785833721a70ca4868c0bb0559432e32b819d06720ca2105d0c51de2082c12c8eb104ba373c028807d04f2196474690bf21a2365c869815f013e02ec852815905860b3c7308e371da603a40ed90caa1a7016c06690bf04f201e486981a503423d5471b8e612156435e07480b721ab1aac35686af0cfa1a0434286d50d9a1b0c0d8814709e60442869c2790cae0cac19482cf065a3b4c0ed90cca1a3014403e865d019e080c04f8029024205f4867c1a1212d433611880cd217e017c0d786d50db219f434286df0d32085c03185630072408c79f50cb80be08c4860c10f042a42c636287790dc541ee0878063117b1afc3e1c7990d291ade3cd86b6841741ec79083371e16082c3e188bd0cae0814758822b1da60b3c195507ba182082e83d86590fe2082c05d81a5034206747aa8e371cc203a48589092a1930ce479050c7866e3c82862c08104a1430e1fd83e4a137038c074909aa183195c19450b38d1a1b9283dc65920f51f0e32c893f0f8641ee0d281a11eaa398426090928f87195c3e183288f8f1e8c3b5c79d0ed51f0e790832d128e24dc3e382511de209143e187c50cb224fc105865706720cdc7468f0b019a42ec85583d521663d547a5851908320f9237bc6e5016e1a3435946b9a0363d52105c6b91cc2063c71b4205840a007c10546b9a17e3a340c280ad014e22f483d865900fe05640ae816b02be05b400e802901c6380c6e7803b01161a8c35286810d0a1bdc35c90c1040e3ac40fb80faa18342fc74681850162029c32b8329065a0cec14e8f0aa17f062471b50bd83b6085285dc29d217302dc85bc6f5216b1e6435550b38cb2195c066829d0dea1bec33e86890d561b6c05b90ab1eaa146428f81b302be42bc0ac8e60a163398474690af215601dc32e8659098222ec0a3817f02fa1b4402780a30d120fa439383d90692100c79f50af82be05840b18e031b9e42b6027809ea15719642059093a0963d2a45ed0930cae0c9c19581a5034206747aa88bd1b2e24f479083371e1608c411b8ed321531dfc758493d8cb2195c3068603129624fc27c84f5127a2504853c4a108f922f67908e8d1cc23d5432e812d02423d4c29b8e0302fa14840b088bca14b195c05d832a8eff0774110468f8d1e1dfa851c34506514286010909f805a080a84ec04d203d426e84b8e60a133033c03850978cb2425603f815ca127423c32d860b0c0617ec2ac856f204542460d2851ca11f0b3c790508d8cae1772845c5d30ce9422632382df05720b5a843c61d06f613a423041e983ce07a430b50858c3212bc326508388a21a4639d864b0d221e52349c6930f3d4206310866e8d271a4c3c6864aa0ff18bc237507d834a146a83dca3f05e62892836d06d0a4941e6310864aa0ef40f401750758a4a10c43ac873708a141ce316866ea0e31e84382506f8a4641b639a879d0ead41ae0e19069820e05f2833c61d086e1274275810708c541962198450a0c718e4830c4a720b51e163c285f68e6f1e4c39b505f81be0d1282ec7330e8b1e843a2505b8c32193282cc46f0e661cf63d0873c85570aac05f50578a461e443c98758a0ab186c2ac866308c1414e24190518862113a827c01d00560e3a826c35307c1412e041835307cd330e4e08cc50b1a330a824cc050b022642000c007000209ec10b9047853e411636f87990de91c363cc870ca087195c33250418746190c1d0503f8ef21b1281ec1e103c6185a81dc08307cd40e6302861108f940de0cf85168ca718dc32950358b6a199232ac6190ca940ce297842ca063195c607502f81b201c21f0c08307c140b6301847d17b940ae2998664a05314a433250279b1613046c9502588fa190c811501781060d3480b5023876a40861a583a2a03f036c80ec3c300e1406e0cf852f0a3140661de83a2a02f0fd41f05015877a0e82809c4ed0cc9093e0f2824e8ebf1e743af50118c1a17fc2da900f89ca1992806c3d30991401e2b59006883f107c05f4d0d8cda1e34673c7a10f3d335e66b8ce7090a343266bc489091e335a805c6270c95402621d843d005d16fe2de85bf016d401e0f2822896e713cc21a84c296c32d8c5b0849316e52d8e244848b16c5) (ReplayFast.packedGroup 6 0x49c6bb51458312063c71d514388da33fa6d5c2591b55450601a8062a27f195c3078603033a432c16c832aa27b1e6c35150b9a1720a7a89dc2c3217944e606a913780a2027a89ac05f0cae1abc34286e104360b0c19551338f361baa887d10f0dc144c60e68344a25f017c88f512d9d92362c88f80cb208d44ae0c38163016e0234894c6ab0f321a82893c07d008e027a601c657181216ec60151258cba011c0248180a2471abc05b512183aa095288fc1db042d430e03e86592185447632b860f0c060b641a28326a237425c0148254a1c343dc73847f58cb210348258f008d0301e412e80c70015003600690eb218a082c34087f51db53bd6361810e8feb082c00686810cae01e477a87f5068a0c9c19482c3030a06940d090e0a227412c72c47f59dea082c006868121d606743fa8dba941b28341218990a1ff018c002810e8dfb1bf405b47f584ba1fd4851c0df017d1fd604187f50b463c5a77ac20b001a1a0477a48bb810602fa340d0eb218a197432c8657059e432c1958221017a06140d281a1005a07540ee817f07ce428c3408e711c9636dc74c8ed71e123c040b184c104be22ea340c05d220643fc889868104b209746d5511384fe3a046e28e591e8e03340b1840f21ad43fe32e817f0cb236cc74a8e471cda3b9c777826102c6130445d50a3817a431487f8e16801b00340ee87270416195c8518185034a06840ce8345064e0b0c8895119a22202da344c689016d445e3c586c2a22b195c6378c670b8e318a889c07d21f2440c8708ef49347195c4d189a90b762692870c27f1c3e39d4727805d01d2033408790e122231b0c887c78b0d5d1a2634486b0a21b08f46bf50a3a146442e03e80be8dfb1acc150868d8d1a1bf2884d1071cbe065c7035107831e064c719400b84fe196414e90bb0dea002c02e867d1c2e1ba48258249220b168c715510380ee01e47234ddf80a2080a006c07d0cae003419582cf214602fa539ce47031e385a122c7990d7d0036006865b00fa43e4138820b0cba02ec0c281a5034206741228079050a377c539822104460b3c881804700e2027c0be80ff073600ba6efce991c1e38fc7328ead019a103c86b807d02be058404f804f1bbd29ce105807d21f20034122828500f206740d081a5030a02ec32d82710cb229cc7388e4b1c363c2420791011af6011c05183fb1e02168c26089eaa1af017486b510180ba00dc06490b580c602dc85a869494e7082c03e90f9001a09140ec819d034206940c2865b04e209643938a72a1c3387c78f805d081e02da539c07d0cb2387c02e868121863c5a393c2cf0441091611082cf1db5003632d807d21f209c4105865d0cb2007c014802d219e1c9c88280bb030a06940ce80a3013e0f9c0be83e902be091401490cf03aa196c87c827100f20a14880805d001a29cc7258f091e0203a420784c10b460f74870814694e708dc12c86811e2e04846c54681850a01e432c840d0b4629cc12486eb0d021ab405b80cd1c761304744400d9d3238fc7328ead1d4e03a4066800ca20b196c03e90f904e2195c194832b059e428c1a281c5013d440e77a82371afd440632d90f904e2195c87f832b059e387a87fc029219e00b432c81a507ce386c7078e071c5638cc12c85a3098229ca122c2451c2d1c9e32d807d21f209c41058727059e087c3f790ff21e63b6a851c6570176034485150ff805a007c03e8657140a28442e08a0d01aa028c20983a2a1e7195c12189950b8e26323f7c657128e252c2e389448e4f00a4867802d003e196c03e90f904e2196432b8327214a0cac19680a3013e06140d2819d07d2057c1f387271c36385c7058e331c1e381c715827f00f2033420784c104b21fbc85d47278cb609c402e82450e4e0a1403c8f011d4e3a047a38259019a103c85d47278b46251c17a898e848b39b476b8e471dde3b9c066827f00ee03a4006c40f09820032105c65b0416091403e8727213643cc87ec27121f3079412a50f3a13642fc79050e9876a0e4279fc1d900f2100c1fd8f3f1e9601141a48018a18f0cb40d750bf8cae0cdc1678326a1371c9c7588ed3045e1c9c7588ed303ae017c10582570cae426c05380b1030a42fc74690e31e160cac19490c185860cb4879509b9da6082c122909b1e16099c77882810e4e3ac40eb807d21d2195c05f81a11c6e398407490c1218e0c9a860c05f0586430287ac6e30d131a24362810ea1371c9c7588ed303ae091403e820b04ae196c146827104aa00a48678e6100ee426c84780cd1d1a432c790509b848a01f487490ab017e06947aa508f84f6017c32b80b721761abc1968685064e1b8416182148e4f091410582570cae09a41358ef11e1601e413c8727030a06940d0819d1eaa38dc7308e8d2156017406680b70d5e1a14370908f1da6426c85d90bd21930cb41618326a13703341188d971e42426c86a47c38f861b7a35cc6590cae42ec85586b8a137049c0908e8d02c2380a847c1dd211e0882393c245041609ac78590f51b2e43243938231211e3b4a393c2450e4e3a3487b8e6121920b0c87a8d9700b643e433e86bf1c6e426c87dc18f021d43e6122820b04d63c2c87a8d97019609a4778827904ae195c37a829d065a0ca287bc16d21b943263938e8d0cae432419350f58e4e3a340938f20a1e70a748228214a1db1e6436f47278352)) (q (ReplayFast.packedGroup 6 0x113479291c717e6071c0c18131019e40728e3c5fb0c06123c3268c0ca31f196486c8be92062195c8c78bf309ea1464797518f897212dc60685971771436632c8be9206218340d190d91e5d43f632c8be920621834075909703463cbc27c812520591fbe3858aa510a646c432b83270fde465c32c8be9206219742fd86570c1a393c6eb833902fa23ec07c8bcf08c612b424e918f17e51fbe32d893d1c9e470c72591c71c7e07cc11587ef21fa390a8e3c93d2386392c3bf8e43046204846b351c5891e2f3a8dec65d0176066c8de82aca387195c19b8326a37313c486cc4f909ea2f7481684a117e51c2e38590a785e62a2a385c2f123761c2c78790d90342393a385c6570e160cac38591b90342069472f86590c061834853470b8e1646e432c86030c1a394c8e18ef9067a47140d18f2f214f0bcc58584f909ea2bfc8538b16a38b01fc32c815d02b21974014801d01d646f410151c380fe196414683432383066c0e28158a37f148423684f108fa14dc68551bd84d6060a88dd11b1d711c2e178870b23770bcc55e47a98f3a1d1a385c2f3237246ec599862d056e46c438582c7046608bc74e8ea1066e3a62385c659161618b432e870b0e2e1ea433782f709e213e427a88db15fe2c5c0e6849f0a6d46ee8d882f30bf6182c32d858d0ab62c828dcc657236f0bcc59a47918f261e428dad0e321d5463e28a918ea3671e7439a51b1931e0bcc4b051af87ce3c9a8d6c2551dbd46961968b59234a40c253ec657148629f41858a54a3572d645d151a980be42f410a91211c8d469e7218e530c1e180c70382dd058a2d645a54b8f866e393a5acc65716b20c1c1898c6a96b3195c5c7830b16b146961878b4aa34707341a151a18546177c2ea519f8c5613dc337519da29a3c9a8cdcf27081a3cc28ccc07f04a1465e0d0832aa32b066c075815ca3270ec401c8066a323066c87b518f89ea397a8c5c07f0cb2462a8c6c07f0cb200cc01a8dbf1be6462e075816f02b5460620180a28f3f1e843cf90809277460449d51899c8e168c72c5181851a460400687ef04663af28c0c7ef0c1e180c32b91810656461c16c5027a04e359a0a0c14109f6397a8c3c657230b15ac2ee51838cb2195c80d51818fde0a3432b819d0bba15ac88e517f84f209ec75a517d88164562823c4f91c65250611b8e90927b03ac867493b926e0bcc49a47ef851a1fbc88d90cb0cba195c8ba894b034206942ee904702fa041c09281050a6e45f449d8949127a25042478f4ea2fb048411c823d1ae635bc8bdc1dd0405411e82388b522930bcc45b5047a08e0484856917b22fa058c6b591491d1145f66b391491cbd45ee6ad8dcb229308f449e50ad817602f485650478ad639a472181611bc5228645090471b3605846d1504782d2058c6eb48a19bb638ec0b38da68fdf19742fd860d0fde432c8a4812d0242118c4a580bb034205f489388a1208e031c8bcc0cd1b4d252e32b894aa08f08cc862893b208e24d407c8de6914308cc45051758cae0b941718326a2931fbc86586571296452c11981a5218a411c49e8eeea08f09ec02f86570bba17642b185df208e447a4a5c32b05be0ca23f7c7ef024e45243f79175030a425c015807f0cb2251c10590c51296168c1f391779d0206247155175824e459a4a3ca4305e628a23f7c7ef0466251a3f7d149030a082c13d820d00be431432c86572196252c2d19167212e00a400e820322ca1fba8b3d1451c0e061c705494b9cda062470b47ef8fde252c2b1912d8b76412c8965149846645228afc10f01d203946eb5149a2be082c13d805f0cb2251c3e285bb0b96412c85c91672292033409385a31d0145ce12486d1816e1b4437551718f321ba28afc65714920bcc5174daba2be36ac6d950f3881a45346e29099877a423e02390988d0b19648258ee68cfb017c13f80b70d5e1a1437086ab0cfa1bd432b81db223e42f48478563058643cc1938a11065a1704151516f8102094412a825703aa423a8b6c033011945ae3c586e0a2d3032c0638d5aa2cf032c8a485a31b15459611582311add457e130825d1d29456e36c91538f161a628a8c6592096362a8a0c05f0462450288dc00d00e6454432c86571c26454c0c4819722b639a2039c07300ee01e47218eb50342446a8a8c0cd22a239a28a9d153001a384c8a7805d0416457413f8657016e1aac357867d0d0a1b54361915f1d6a45947348339064e0b0c0875165a29e017432c8657021e0444161846b064e0cb40da851f0a2a3b3c27984f71a62412c8b1c5a31d91457e040825503be08e47485153801a384c02e820b22ba09fc8a98eb50102094412a913f04ae00a473490cf019a062472180770bc242e28a9c00d1c26453c02e820b22ba09fc32b8079047e454c73480cd031202dc355867d0daa457c1618327214a0cb4340800b1b5e095c12c807d1d22014404f916182be06ba8afc05d00f20624344915d8cb210348acd04b1d91454e03c800d229e082c13f86590cae067419c8327058645448a9915922aa103c8add01b1d9d456632c8657031e065c7218ecf21ba455e0e38518a2ab017405b91110231454e32c865708d61474767904b1d92168c4f584f91421454606581271ae5453e07180e9219e390a8a6c6592095452e06680cb1ad5318632b8c61222a17046355149a18a03340658e6d228f) (q (ReplayFast.packedGroup 6 0x19648258f2700f6102c05b51fd881646728decef9058a386a863c15f033606147078e0b218e46f28fdc1850176196c13a8e65218e0ab28fcc28103b601e432b86b10dc602dc10e85630b9217748558f54a3ef195c8cb51f581d2063c03c82ef058a05148e691f3a22e1b3a8f8d1a517453a6674c90e51dad47b68f68e60a3af077c8eb51ef87ce3a9a8f6c2ef1de147ae1f38f00a3d3077c13951e780fa099c12851e585e623aa894d129016d478e028826903be080a8f0c6ad016d464606480c31cd246446d751df81ca384a8afc65922be043c03f80e302b5477676b82ef1df1476e04090f8a3b3057c0b18e2f1b75475e040826504a547568ad81aea3a70b3c1a1472783ba1c9a5fec2f317f945ee02a917aa3a3016c061808b00ca473e8a986a4a39b03a408751cb85de091a262c43509e613128e4c4f31a75471e06e91baa38b195c8dfc1a1065146ee0cd918f80fe02fa53ec433089d251e03c824684b70b24150825b128e01848c782df14f946c61788c2094fb29f417c82f115491d1e3a380b694fb46ec5d1494780fe183c301865b033643dc8da82dd21f209cc06e80be84b7251c15082c900c246fc8d8918f05be096c0d0894a84b7466474a8ea114fa056412d8e9882b301fc32e8659055a02ec06981592383425c0758182a3630a844a391bf233201fc8d882c90cb2066c0ac90f71d3a07140e191c11d4229f46d582ad1d31470687182cf1d3208c474851bf85420b248d382030c1e180c01481dd219e0b728d3c07f0cba196400e805500a2056c0ae819b0305251e15082c900c2251c8d3918f05be46de8db8aa4928f46c44a381f323730bd45524947854201fc0f7819b21ee425c01489470cb6095413a51b785e22af28d3c2c9054201848c782df232b0bcc17c8ba2a31f183c301812f127a0b5a374c05b019206240d7810f222e1b62150c2a11bae1ba48c78d668dd346c4374823d1c95463e0908e4e8dd30a846eb86e9228b012487ec0d921bf0ef403850d98cb2195c28e50a78cba180c30691be8dd3359c37482a11bae049472746e99cba0ecc37450478ea61aa2818ce3f203b034c13582ac8dd3016c1508dd705920b0c8d8823b046a393c71f8e4300aa077416782031c0e394c08e825704d609948a28e3b1b46391c88180c900660a0c03286950f321afc37486f1821e004c12442a185920b0c8d880f71c9e0b7c15081270256381c6b38e5d00ba00d43788e53032a457c35f87990d2a08f472580dd055a0ecc03280c31b4609ac11d8e3e8de30b3c87186f08543459c1508e4b0cba03dc0be8e4f05920b7c63488a11c5e38fc069807d058640c472990471c0e43e4156805d22be391c88182570d8a0a0c0ec87792039411e1648e4f05be469a818c2a11c96197407b817d1c9e0b2416f8c69114238bc71f80d305860b3c7218e07055a017c0eb915f04ae099c3628e4722061de4140901d8dde0922634c90f05e223ea150c65d01ee05f415088db18770bcc47d42a19c76197407b82c91c9e0b7c8d885fb0c1a0a842318c3b0666394c16782331c8530ee61d8abc854303dc4508e3b019a0b2472782e305be0b0c8d8812d1c0e459c6b3805d22be00d411b82310d7e38fc721879900a20b3c0ee86950dea394c101806504fa0ccc12b82a10b2231a261dc0f9187538be03e80d304d644da713d0e31c951bc672182311c951a2e37880190ea61a2a685c6570346176471986691c6d2f7600e80470306056a5e7d0df03651d1e3bc86b08e17197429b86030c1a11f47098e691d9e3b3423685211a150b2616490a705921c2c32b8313236d1cd608d812106810b2639a8e070e6a214c818870b234a46ac18286590cae0b2447d815902b602ec0d1819b003a03ac71983431c16374c33481691c6e367c2ec82a7013d0b2639a90310e1646948d583050cae0b24075816b212e0d0c0d18e330cd21c1671b84ab8bce1762164c735169640c4316865d0bf6183416484630956465460644ab8cb22fa48188657093612ac5ee8515208d0b2639a8dd30e1646948d58305236219745e782c91c3e2a940e282e50686060c606870508fe1244226813117720f0c71347059c5e04b46b1822d1c1e09ac17f8a4285932f3c5528735169640c4316870b234a46ac15a82c91c3e1c1417287a1181a1e3486c864a8e6b2d2c818862d10a619645f4870b234a46ac182860d058a1cd480e82e5154a303487e918f232a2f3c21990d90c961e3c3ce8747237213128cad0310cb22fa432e85fb0c1a118c833847f17ba192c21a84f90f1e1ea4262518f90a619645f490310c1a23ec0ac815b034600a41108de31d9e03e427c8bcf17ba127481650fd8e1646948d583050e6a214c5a5901d21fa0d0c55282c5236219742fd860d1c86375c0be877f11f6088471f88a101f2007c0fb80d3179e2fec050838508cd43f61728c0d10a619742fd86590c1a06f40e281d1025605645f98463238a397280ec6591c9e47041a047358e16214c8d291ab060a196439a8c0d05ca393c8ca83408e6b2d2c818862d0e6a436480e8bcea1b311fc429860d091e12442428bf317722f748168509083d1cd607b865917d2192c3c7879d0e6a40748328bcea03b041c552830111f51fbe11b8e3e8e1746c438587ef1ca619644298f0f21fa37cc86c815d003a056432e85fb0c1a463c7958463179e) (ReplayFast.packedGroup 6 0x66c8ed8e6d0192068476f92230452061405d80bd00b6196435586af0f321e2c35086d50d86043c43680e3065a0ccc0ad8ed702be0ab46ed82570115090618d822907a206840c2805b048200148c6810f05064462120c31b04520f440d08185017a016c32c824102b600a4071810f0d8a1de435880b705060a14111856b1e610c6e0cd80610192452c06191211ce109060cd80610482485c0d08241245a057c911822907a204ec12d819b030a016c05b86ab0d5e1ac46ed87990f161de491586d50d861c4412e8243022e39c477c81b109ee0c6a916c28304f23be2120c15f244606840c2805b0cae09048908ddb016e0a0c14291fb89563cc26edc22907a2066c0c2805b0cb2195c35586af0d621e643c587790daa1b0c087811701ca376c905886d036213dc1788bee9bb7369c8c58ddaa24304ec12d819b0cae03246d390c322423a02120c15f23b604ec12d819b030a016c04280c32456095c120825f016e1aac3cc86d523f607748d38202a457030c11483d10342061402d808b23a21a9435183ab0f161e6c36186ad022e02dc2358283050a3cc42b583a6a447476c11483d10336068c0d08185017602f402d86591e5e3a2477780c900f20a0c91180b70d561abc3cc878b0d421b54361886d021e0cb419980e3000a0394784815b1bfe0ab40af918b04ae022c6e5522383461964914422987a202bc0cd81a30342061432c82c304523b3c7978e8923b63bbc03c82830efe3ab4911910124534894913d04b1e8d489632b840d230a3d52911c22903460b0c0578ecf0efe08ec756430d8b463d1a114c0af033606840c280bd00b6196411491911d8239a48be921d243e3ad48cc825504ae00a401681df02b60f9c748815f1d9201ec186879b0d46022c6d791e71d720ccc13e9221846e42ea186c6ad0dae02dc18681aea43f02bc90e917d03423b048c8813b04b6061402d865700f20a0c05b86ab0f321a548a68ec90b463b4c2ec8063047a179c75c521d806600d46d7918b1bc5486e02d8039076201928bec65922f908a632b82292433103c8c290aaa41308ec031520585163bc2890c5a32421174619982a284530b0c11485d10efe431e32c904b1d4d42a68ed877f1d29174611491db05860f440cd81a1030a02f432c8221005a0f9c7408f271dce01e414185d08453476c16183d10276096c0cd81a1030a01ec11485a31dbe39b4145877f105f3a542e8c23b220108a616185d1105e08a42b58971858642a2114c657045217740ee8eb0905f01ec8ed83d1033606840c28657230a3cc47468ef1050644022e8c221044e07742b5823b1d610f46057813b04b6384c8ed8e17229a38ac2d191871c6d08360c280bb0cd2174418c85df065a0aca057c13b04b6066c0d181a1030a02f402d86590c1e180c32b820d05ba02bc4b88e0b1c4638cc064828723fe20bc90290c7016e367c35586ad0d5e00cc3cc879b0f161a8433f86e11a1608b470791d71c2e076c1e8821d02b6158c0af85dd011638dc1218669169d342e05e90bd042a448470b482f834225c471182870336382c06480af0c1e180c10682dd0276096c02d83431c3608c4199882f1a1525c60cd806112e2482490bc0c9229639c2904c971015e06843078603041a0b7409d825b0336068c0c2805b241208c41168ef91e1239c474c91f90ef21b1436d920b241e21b2904c0af030a4824143907aa42b02f485e821521eb4484736507b80b643fc3a986e5042a004c003907a92e302bc0d18185017a016c11a9209050e43d44b890ff0ea61b9485e821522423bba87fc05b0d3a1b1c87f50f5846a482414380af0336061402d80c90186369c8c591e71bb639b407290f5217925c611a9209050e02bc0c2805b0cae25c43bc86b10dc6085410d80110ac602dc2ee9213881e42aa4b8c235241202bc0d0860f0c06083416e865712e2482c909897aa21f443c10d52138336195c334921189563a324b8c235015e06843078603041a0b7432c8970a41302bc0d0860f0c06083416e819b0346061405e805b0cb2195c8c68e791e5e032403186950d321a6c3cc878b0ef21afc36c920b021e045c5c280e309ee4822907c6590cae2e141858b42a41b412c740520b8db61b140c280bd00b61964087811701c613cc904c15b02be06c2903c0b706321ac4900c7790e21374e73691d71cc921b60c280bd00b6196408781af01c64802057c86d046a02ba436c13b04b6066c0d0805b0cae382c71180c9050e374c1a191bd04620ccc6858835062621b2685c19b1c1606847118333034638cc8ff81850cae02dc85d86ab04ae1e648cc86f51c2e0a8c12185df1a162ea26e9d0c71b3e00cc0d18e3323fe068471182870336382c064818500b6481405b86ad0f3619fc35587990daa1a54350813b04b602ec05e865900c6083c1e8815b02be06bc045832d04ae0ab21e8c19b1c1602f432c802b01c603ac1f380191ba638ac1e881690119431e0d18e3323fe068471182870336382c064818500b6481405b86ab0f321b5434a918b1ba600d4031822d1c1e431c717520580f201d470b9203a3ce367a8ffc6590816412c71540af8336068405e805b0cb20b148c68e790192018c34a86970f321e6c35586a323fe02bc13d82811df23b7c8cc91e704aa095c6df8029011648060af815aa3ff06840cd8e790192068c797818500b6)))) (q (q (ReplayFast.packedGroup 6 0x1a543cc867b0d7e0064088834708d611b478d83bb07410c260578e4f00ee03240c2805b23ae476476d90d5050202dc205914d1e2d09060578185222609047258e4f066e0c22120c1852226032402d807701d2473437486bf0d8a057c0b187990ef20c2434a86b10dc64634120833710d9463602d822d006e018a436cdbb1c5e3a72147c229019202bc0c2805b051e21b4889918d1ca63be407491cd0dd21afc0af81630f322fdc6df869500ca38bc01b8ea0a31b0614147886d019240c6143903090db0a3c0d480af034e08a4064818500b6390c76080e9239a21b437486c31b5e057c0b0878b1bc61c3c856918d1d6a0a0c188c2ef06290a3e0d480af034e08a41478e431d820594188518d84ae016c8f382691d723a4413e8237006e0a740319181a2a61be2188c86d1b5e02bc72182290192061405e805b035e1b5c36d831105de1de475a86fb04aa09448f381df04ae3ae47488237053921b60578e4300ee08a40648185017a016c0b181af0dae1b6c17787791d6a1a9c12882570066022a36bc0e900ee1b5c0a2428f835202bc064818500b619741628e5322da01dc074828f02be05f40bf886d035e013c1a186d90f161a0c34c86c3022211ac8c0806500320eac1a383a0a30302ec05e803700723a84792826b23010a3e162918c8453195c196822905860c9c14782c510da46368b68bf7015e394c07480770352069c0648185017a016c32c86572322019434a87990cf61afc00c8111068e11ac1f385151e4e147c8c65191817602f40188033007236fc8908f24a31b02bc72980770192061402d80650d2a1a643cc878b0cf61b6400c81b106924634792516d817a07540ed91ac97ef06a405781a70cb2195c1d58bf71e4a0ebc79584750a5614525fbc0af1ca603a403b80c9030a02ec02d8bf702221afc3cc86a10daa46340d8851f084e0fa4201916d1b7d463605d80bd02c2058c6f98dbf009e448620180a097ef11ac88c486d815e195c1618327058a394c07481a9034e03240c2805b0cb2057c5fb81b10db21e2c34c86c310da04441d5846b0a2a14ac79583af1e4a44661a583a097ef19740d480af02fe195c1618327058a394c07481a7030a016c32c851f0a2a11ac08886bf0f321a544368bf708ea3caa5fbc3ab0a3e02ec1d7842708063c92436c65d035202bc0bf815f0cae0b0c19382c51ca6069c27880c900b601940358037046221b48de46d78cb2195c36786cd0f161e6c36186d702220f460d8846b0a3e1452147c32d0cae08a41618327019206a4057818500b619747218ec100ee03a4183830f1d7a0a3c0af817d028a041c09286cf0d9a2f54766878b0f361b0c36b8111090206c2147c0af1c8602ec05e8657120205840b181ad1bc636bc5fb804f024a0284766840308223b141d78bbe84530cb406480af030a016c11483091c8601dc8e686bf0d8a1e643bc86a10d2a1ac41e880b7051e3a4401b9208851f032405d80bd00b60a3c0318031006636bc717809f1d7209a48bf428f815e390c03b832d019202ec1478eb91c5e0ab46d782571deb00cc77a43d18cb2183c301917d1d9e069416e8ec1241e46941ea915886130324057818522260c2472583d11c7e475c7238281206308d483d43d1819202bc0c2805b0cae08b40eb907b21fe0a243a98e610dca40c2184c18522260c24064805b00ee473435f86c50f321de434a86b10dc60f446db8241006608b40315113819208c413d907a87a3016c0c291cd0d8a1de437186bf0f321a54064865707a208d483d80630512001c01b8ddb206308642b185dc9deb058c0454ddb9de2475c75843d180b606148e686c50ef21bbc37186b100ee032405d865703b60a0405b821d0ac60ab42ee82570492091c8fc85c905de06947984309830a016c18491cd0d7e1b143cc87790d2a1b8c11a83d08483061432b8e9903b60a0405b821d0fea158c2ee8f0a84530cb40d480af0cba05fc114830900ee19740d480af02fe016c0c28309239a1afc3cc86950d8a1de437183d1045a08c4361878b0d9e03a40af8241028e0514260886d1d323c2411f81a523b921b68f3901d1d5a3a540d291f51d410f46064818500b6195c83d806304f60a041448007006e3a6410c91e70ac617747784309819202bc0c2830920f609ec1408e4b23ce391a184c0af046208b41e84241815e061402d865904821de436291cd222509060d480c90d36090418443d1a062392a120c6e30cba06a4057817f218600dc0038ea707a208c412043d18192061402d865720f6086414382890ac63c9c2ee909a86131974057817f00b6018c118822d229a3a9c120d01d1e0108a632e81a9015e05fc0af80c9030a016c721807701d2473436286c30ef21e2c35886cf028a051c11490c31d9108a603b81850c1e180c2608ecf034a0b7476091a506120f5405b40af830a02f432c860f0c0606840d1819b015e0f44114824105ba46447608ecf1cd2487490f8eb52332095412b8029005a056c1f3815f1d9201ec4368333241e3ae490591e70ef236bc353808a90db48748c881af0dd21b6c8ef87791bc61a9c8c5808b1b5d090632b91db244621b490c824090db01e403a807b1b660c6e8618ee68483476c11483d1033606840c2805b04823b7c73680c910da02dc357831b0f16001477a486da3b6195c145827d1de212ac76b431b87a2) (q (ReplayFast.packedGroup 6 0xb412b83e7053a38ac70d840d0e0901ce0c2805b0c1e180c039820f0da61a041828287058a0b7411a8de30d7240c40618229033e170c90a8da70dc2479c3c58e6d0e1e0c42114c2c5060a02bc0d3896901d20b1414380bd00b6195c11482ef0382086c10a856303aa075c2ee82551d323a547788db30cd238bc0dc8b5c8383061432c86e50dc21d4c3c586c70e1e046418c84f709f209040e08b7aa0630614762c2c520612d5632c840d241925a618280af034e3c7c784833d04822d5459e46b980e6083c3698681058a183c301830505ba08d46f1828700b60a340658ecd0d72170c4b48f548b870b1411a8de3060a067c1a185c292d301dc1438ec51dde0bbc4b44ec5830a02f432c825504a200b412b83e7217610347a346b980b60a1c162823501963b346f18077015e061405e8ec504521ae4334840f240d1ae635c91ed226f095c1284ecd8cae17742ec85630bbe3b3410d4de3850e02bc0c280bd0cae0a3c8d486df0dc21e643c586f50e1e0c643348e610bb2177c6e98e4b01960a8a6e9c657095508a632c822916851a061078235015e374c72980731cf2083c8908dd70da6378c7878681226d453e2d18edea26f19648258f270982266a630c28900b6032c05b86ab0d5e1e643c586f50dc20a8c10b85df0b72158c6304681815e394c03b916d030a02ec05e805b03720cf48de80cb04f643d4798840f2176095c1288edf0d0209646df91371d4143d613d86570bba17642b185df042e3b3682282a29ba701cc8908dd70da6083c0578657227e38ec11a8ecd1ba609ec14082891ce239b474690c5054e17626e9c0af1c7601dc0c280bd00b6195c73a83371ce2032c6e98e8d0bba17642b185df05461be43c586e1042e447c87a4dd39ce2103c8b7867d1cd91b4e03980af1ba644843698e53227e38ea890c19f034a39e2369c20f046a01cc6e98dd7065a083c32b8ecd1bc61b4c13d828923f646f286ac3a30756019a369d16d01d2016c86a82170dca1d4c8a68f2709821b4a86ac6570ac617742b38f308da701dc0c286d3208f0bf40a347838f3a1e0c2fb4de3a2da061402d90471bc60852823c65704f60a248fd8ef89d9b083c0398657227e0c9c1618ec504f60a249088e709d8b016c0c292151bc71b943a986c72399375e797913f1d11374e107860f0c060c1416282dd046a21b25aac077050e02f402d82ef027e3bbc12a825123ce075412b8dcb042a030c019808b208e1b92436c65712f61bee18589688b8701dc1628287030a02ec02d819f239a1b143bc86e30dde4854118822d1ce2374c15681db05de095c12343098f161b0c8e6428f9cbe067c71d42298cae2d3c27a81bf1689083e03980af0cb2183c3018e431cd244fc0cf82dd1d823b3c10782290423196432b920f060e0c3c5f7420f80e639a40cf8ecf22fa44fc760860f0c060b740578e4300ee061405e805b0cb2195c1078ed30bb2177c1088eb504aa0944016825707ce3b242608241054e3ae4065827d0df9090632c865716aa313c1898b9a842301cc734819f1d9e44fc76080af1c8619641778211173608a62609158842301cc734913f1d820a0c32b820f1da617642ef819f1d9e45f40dc82111d720cf475e4211815e390c03b8185017602f402d80cb0dfa095c12e82591b5e44dc748420f80e639a40cf8ecf227e3b040578e430cae19a41078eb505de06f45d4420f80e639a40cf8ecf227e3b04334828b22fa02bc7218077030a02f402d86590cae0954128802d03be095c1f38e911d9213046278ebd067a3ae4065922080e708a4147820f042201cc16191c31d7901ce1088229051e083c0d28ecf22fa453c03980af1c8603240c2805b0cae473437486c502c61de46d786b123ce02dc75a828509563b4a108c28f034a08a41078ecf229e03240c2805b1d7208f4108806b00c6486c1d583b3006200cc01a8ec51d9a36bc6f18403069611741c742118d2a1a643cc878b0d7e1b64088886d0369083e0d280c9015e061405e805b0cb2090418491911bae1b6436d878b0ef21a0c34c86c30dc21ac437d85c300c608c4108820f1c963c2403b80e9016e0064205834723d5170e064818500b6000c00281110b8608c41088f09016e102c866d14d1e01170e23580c900b601ac1d585c31d320a0488f8deb8ac60e9a2e1c033000e000c01880c9030a016c32b827b21aa0a8c05b821702be177c2e185d92199375e18480c9030a016c0d7815f1bae1afc36287990ef21a5437a86b10dc608d403180310006001c01980391bd643560c280bb017a195c13d829d054602dc10b82570bbe170c04f85d91b9d37ae05d80bd1b6e448477e4dd7830a03240d781b50cae0904161832703520c241a281a5015e375c1188e4b1e1205842908deb024a3c126ebc185019206bc0af81b52322195c12082c3064e06a41848345034a02bc05d80bd00b6375c074816321aa044437c886d0f16372c756869900a20284031803908063cea6ebce5f0a4221b472e811101ca04946eb5191861203240578185017a016c116918d0d2a1a643cc878b0d7e1b6437c81b5035e4354725827b053a095c12c82511c8d43560af81a5030a03a40b08163022221b47848dcb1bfe09ec14e8257215921b632c865709e613dc4f8430984820b0c0d280c9015e061402d91c31c9e3c7c03b80e906123a7401b81d7231a) (ReplayFast.packedGroup 6 0x435c7154dff815e01cc8ed9103001647640c2805b2352069c630820b050a02dc356879b0dd619640af813f1bfe04fc0af80af00e6476c881800b23b2061402d91a9034e31841058285016e1ab43cd86eb0cb213048258e8102c2058c6fc8dc51c5e42b412b90c6a3b319646e99213245137fe744904b02c2058c7a38dff1b96168c85682570495424e32c9092a35b1964797904b09823c9a8d4c68509823bba8cec5a31e4d46460748e16a3133b7c1428f3087a3388c1e89158a19306bc86491cca18f02bc03991db2206091c12581d91d62168c86351859cda05846f3515980b6044286ac0bb017a19641f280a11b8a13046e550b780e6476c05790ab84b642a68c48e6087bf168c1ef5031815e01cc8ed8e47030a016c818504780e6476c73680af1c8e061402d865d1b6605fc0b189211dde40c670b91cd0dae0c1c0d749218cb2195c33484c112413a56141920498cf0b0c1104a0d9ba6002a4d1c46b0fdf03a408845c5a2423cbc0ce8e888b7b42fc78f400b80e6002c2de8ef9230e00322dec073001616f43fa91871e1516f603991db00163b5c14180af1c960bbc881818500b6196405b86ad0f361b34375904b1e02461c78583098b460934125801306060512176c28305de005400b814b07ae0932005c0730cae461418480af00e6476c881818500b600346f1800b2242394c7988edf1e5e0c5471180b701d21ab48ce879b09821b34176814a801716f403991db001a378c18480af0cae319c18a800b1c7639b41a182ef17522e8c2d189a2862b10342e2400b833e0c24039800d23b6378c2de8c67015e440c0c2805b016e1aac35887990ef21bd4388800b0cd20a3c77782ef062a0b0c3bf8a0d1d59002e057807323b6440c0068de3030a016c05b86b10ef21c442de831905860c5c35587990d2a0c24633800b215200dc11b8062801702bc03991db22060614177825b04861dfc3f7800a98cf02bc03991db2206061402d8e8d1de247b40cf8f55215602dc35586b10f321de437a8711062a25c4506c23704b20a722dec05b015e01cc184800d23b6378c19785bc93471964334870f033e4832387c659244d171632c8b55081e067c91345bda3b6440c0c291211ca63cbc8fe8e23016e03a4356879b0d9a46742609046861301cc32b8e950bb2003450683090666178479843099d2a01cc32b85d9001a06a41a18a0d1346476c6f180af0cb617142de8e611de23a6413881dd00e6476c05791ed1cc2061402d822105860c5471b83090e1d16f6057807323b6440c0c280bd00b619642de90bb046e319c11090a9235600b40ee85a323dd319e057807323b6440c0c2805b0b7a02dc35887790e221aac3cc86d50cb20b0c18c83150b760a84625813f035d1716057807323b6440c0c2805b1ca63cc42de80b7206242ea2dec6570b7a171463549a38cae176414b829318ce268c7984c6785260a5c4be8293052e195c2ec80af00e6476c4d191ec941b06a403986571d2a1764006834323b602bc32c90b7141a31bc6268ba518ce090c7238edf028604fc18986e91c2d28368ed83330522283476f50b780e6476c32b8e950bb200346f181a9068602bc0c2805b216e440c32b86fd18de2e9463385cb23da3cc285bc3331e6242dc206919ca16f0ccc0578e5300e6476c881818500b642e405b9031846e1abc750878b0efe388c36182c323993bd635580b69d330ccc1778a329d2b196c63085ea9bc748b413e8ede9a1702dc85c86ab0f321bd42e88edf04b23a82630d18700e51c1638280b692d3032c2f38e708e0b42dc15146f7846a1ae2369c6d305120a2c76046d39da60a1c79846a98666313a340c4c11e01172634a90d48b7f168c5f4420f85de168c2608be880e7083c03980af030a02f402d8e071c2638cc03b85bf23fe172470b825503be383c11686811c6e0a242b386b90196030c9018e1a8d0301cc0578e07041e38cc05e85c91c2e095470981df1c1e08b48ff85bf00ee061402d86570bba17642b186a90d7209ec34046b98dee085a2e4c073041e38cc8ff8e130b7e02bc7038077030a016c32b82810b9238dc2ee85d90ac608d410b86e50ea61acc05b86a981961a062f38e1a8b9301cc1078e33015e381c32c914d1c5613042e1c5a305da2fa2107c0731c2608d40398e13034a388c0cf8e0b0c1e180c16e820f234a08442df80af1c0e01dc14380c9030a016c2e186e50ea61acc05b83d5229a38aa2e1c2870cae08541838229861e2652107c0731c2616fc0578e0700ee06947118287033e382c064860f0c060b740c2805b0cb2195c10782170ac6170c2ee8e1b1c6e412c715840d016e1aac35687990f361a8437582291c2e0bbc2d1824c8b8716fc0578e0700ee382c0648e23030a016c1468343235643d471b85c918c116fe05e81d503b6095470b420f80b601cc0d28e23015e381c709819f1c1603241078077050e183c30182dd030a195c37286df0ea61e6435986f50b8646f41a182a32356177c2df85d91c6d170e039819f1c1603240578e0700ee384c0d28e23050e061402d86e50ea61acc05b86e10f161c3c37686a90cae08a470b81db05de0c5c12685cb0e0908a60578e0700ee067c70580c9017a09448f382571dea367a107c077050e061405e86590cae342c37286df0dc21d4c3cc878b0d661bd438780b7062a0bbc70b825504a2))) (q (ReplayFast.packedGroup 6 0xf44793832b06520b0c19686e91d02461c89f441b84b224ea057c0090cae196c17780af1ddd0f3620d80be82cb002432b865b05de46a4057c08104a209540ef85d9017e179c039c0d504ed002e357915300cd002632b80af0012032c061800b1c96368c86184ab216d002e0398659001606740cf914d02ca461c27f83cd1e5e3d1c7aa82ef0b7d0f3627f8165229a002c0ce86590cae1a045f48bef079a19a48ce43cd8cae059432c868117de01cc8c3800b1c6e0f345eb846d09ee3d4c29a8be2879b0614057807323b6440c0b2800b033a13fc8c383cd0d9e1e2c36186839c6e03a402d846b02211a0627f8073230e05948a6800b033e067432c86030c1a0bbc7118f311e4e168c340847d22863caa340c00b033a01cc004918709fe0bbc79880c3229a3c9c2d18dbf02ca02ec32c83bb0a6a3264213840307623c9227fc073230e0594005819f033a476c32c86571dbe385c7778ef10cd213fc682846d1dd60eec64e83a106960ec477144ff80e600248c391db1de2002c0ce8edf033e3bbc3348e1701d20594055818500b611ac27f87510f161b0c08841658012030c8a6800b033e0674065807323b6180c32b860d235a46a434082ef02ca0c543418f470cd21a2c23e8f4308da2f82345c00b033e01cc00480cb0186059418a819d235a45343418f470cd237148ed91a905de02ec32b83bb0a6a2efc213840307623cd2341c00b033e01cc00480cb0186059418a91db235206748d682ef0c1e180c30684c10b461a0c7a7902d037a06fc5d18bf3234a122416b82e318191a0e004819f0186372c05d83bb0a6a2ee4213840307623cea0b2c65702ca1762340c3d12186367a18dceef1b66130418d41658bce36dc78490c30d01002e00480cb019201cc738800b217e39d2005c0090192030c6d390c31d0201cc8ed8e6d00163a342d186591cf20594177834917d239f41e784031789059600480c90186369c8618e8100e6476c736800b1d1a168c0658e71015202bc8818e7905de382c07481651cca07741358dde82cb016c01b81d90d160932005c0090192195c4b485d8801301cc32c80092096461c85b4009801602bc03991db2206061402d8165001206740cf903123b202dc356879b0d9a1bac39191870d32051c34191908d33196482586b5079a1a6488243cd9c6e0f3479846b59c2e1a6607482f702950f3607482ef029500260b280af00e6476c881818500b6196432b8dff034a40c4506800920960f3434186cd0f361ab405b90c723360bbc5f78be90dae172c7464683828e052407482ef1c450f3603981a5206202bc8ed9103030a016c6308699016d00265068dff034a0594057807323b6440c0c2805b0cb2195c0af882f0012412c863919b01d20bbc5f78be90296172c3678e8d21261e2c0b183cd0d061b0c6e791cd17823cfc4b8400982be20bc50680731bfe06948188165015e476c88181850176016c32c80b70d561ab43cc879b0d2a1b3437587230d6a412c88280e902960bbc73c8f2717ee0f7c0048064a20b388c71590af85da0f7a417ca0d00e637fc0d2903123b631844174dff80e6476c6ff8a0d2062082c142800b217e3b6a6ffca0d00e6002c8ec80af034e42fc10580af00e6476c881818500b602dc356879b0e46059432c8dff209642bc00a80e907be38aa857cdff0cb2412c057807323b6440c0c2805b016e1abc3c586c30d5a1e6c39186ab0f321a540b28e1f22b211ac85783df1e2d42be02d834700120e841d580649bff01cc8ed8eda861b19a418646b59d1a3cc485782ef04ae052c0098246862f1ad405b4165801602bc03991db2206061402d865902ca06740cf91ad206246a48ec82ef016e1ab4358879b0ef21b343758711141a412c18a83d1062e03a40a2431785de092c7a3866905fa0c5a125c2ef0b460c0c12543d19c66130471543159eaa1304849416580e6061432c8dff034a059481883d1215a412c8c3919b05de431c36b8314a18f38dc2068e2a8daf016c36b50ada3b6461c6305031a0620a0c14291871e6140c68ed8edf230e3a521e8c1651bfe02bc03991db2206061402d8659016e1ab43cd86cd0dd6412c8c3869907a2051400980e9049a441471b43d19bfe059434c86af0f161b0c35587990daa06940c286590cae050c17783d11cf11a66357878b0d861aac3cc86d5034a01cc8ed8edf206239b20b2c165141a1a6418ac3151d191a6603991db18c202d409e813f02be002c0579103030a02ec02d816102c6431c206914d1c5637e46e28e2f215a3a9c12b803703b2091c376878b0d061a64361801900ca45641a390d78756432623583a0a18f058c05a813d027e424c8578dcf07aa0f2c12b826b178a092c7588f3f0dda1e2c3414c618d0a103477841659bfe069403991db18c20594823ce95231105966ff81a518c204fc0af80af00e6476c8818185017602f402d8659016e1ab43cd86cd0dd61c8c417904b02ca3a348908e8105da168c1ed824b07d2022412b80a51b4d20be057807323b6440c0c2805b016e1abc3c586c30d561e6436a800b1dbe1a147368e171de2411c717882e9bff002c057807323b6440c0c2805b0cae46a48ec81a718c2082c14280b70d561abc3cc878b0daa1b0c6ff90c71c66432474450c79bfe01cc8ed91a9015e069c630820b050a002c8ec9103030a1964260904b1d02) (q (ReplayFast.packedGroup 6 0x52412383e90112057c12b80a51b9d1a160ed86850291377e04080be9bb7016c05b86ab0f321a5403380070d71252e15480be8def3ad48f38dae879736fc8f38ede815f002405786f7015e002432b894b1bbe0f2c194832b059e460c1a243cb9bbe252c8ed83cb0cb23be482591871bc6466c6ed4ddf9296196405786570012146403091831bbe42fc29581369bbf252c8c3800910b60f2c8cd8dfe9297196405786571bbe3cc480d894b22393cee36a81b4929700244a54f319bbe3b8e32b80090c1e180c194832b1ceb0cdc16c4ddf9cea16dc1e586591bbe3ab6825919a9ceb02bc1e586811ba639d4753c65700120ca432c901b12960d1273ac0af0796196432b80090a3a14646e9851f08d601dc7608ef91932412c039917f030e3c9c7118edf1bb60f5407481db22b21afc36287990ef21b5437781b1027e09326ffd0311bb5377e3698ddb815e196432b80090a3a11ac1e5807700b6388c074818f1a0b02dc88881109933196432b901b1cf1303e09d91669807196481d4bf78bbe195c60785c1180630125ebc27f05123ae21e5c0af00120f2c37bc0c90196030c5e286f717ad2fce1628be18b462d2a5ebc6590cae406c6d34bc58cb2195c80d8e709423196432b901b1cda479c6d343e79de2479c6e743098d9a1bac18443cba29a0f9c1778191015e01dc004805b0cb2195c28e851908d6147c1e58e2b01d2044435f86c30f321e2c36a86cf028a406c74081b502c60ccc6e28f010def01f43a843cb815e0f9c37b86590cae002428c82ef07960f545e288531347106405f482f86662e8a37bc3e70506064405780770012016c32c8657016e1ab4357879b0f161b3437586c30dee0c244d18e2a8def0f9c14180770322016c05b86af0f161b0c05780090cb2195c28e846b0d06461c50686f7027a38aa341c6590cae0024341851c8def196405786570012146428e846b07ce0a0c03b819100b602dc357878b0d861ab43cd86eb05de17ec3018a0d03b609341e9813d1c6e1ad42ea852b082e10743268bc3175615fc5e346b580b6158c37b413d832201dc09e46858606091a184c2ef0506064403b830887cf1ad432c808307ce00b412a83c90d091ad60c880af0012196432b84ff0d6a20bc2068c61010243e4863901b22ba0b1474091130ea23c02417c6b50516064405780770012016c32c8657016e1abc3c586c3105e476c4d18e16905f1ad4057867d105e25a2506c00900b6196432b8e131347268c28e497180b646f408b8e1a92d30024039482f810220ba33ec28b00ee064400486590cae3ad433e8e168d6b02bc27f83050cb2183c30186571de23d2c04090f91da61ad41ea82dd1c6e406c8d280e9058a3a345a5813f0dd11ad6778808121f23b4c18286d3032201dc00486590cae38dc33ec51d01d20b1423591548b7b1aac3cc86951de2020487c8ed3231a376a27fd187001206446e9824b00e63ad476b8e17079f08c4197c2c520f5092e13e82871d71050632c86570a3a11ac0c8807700e63ad470b813d81d20b148aa40af8cb2412c27f8009015e0304061910b1b9502be05784ff1eaa3d1c206813d1e5e092c77785a302823b3c2de800c828302bc27f8f5504963bbc03b813b0cae0cbc7848231142219f40a0898e865f002432b86b50651092e03b800900b6195c04090f9218a3b3c12a832b0652095c14481d503be0b0c1968ead045a085437286df0ea61e6435986f5016e0a740c38f0921c63a2209ec0af09fe3d54206807700b6064414580b70d5a1e6c36686eb027a476c77785a305de092c1268013028904f605784ff1eaa103403b819100b60a2c05b86ad0f361bac767813d1dde168c17781db049904f627f8ecf015e3d5420680770322016c14580b7027a3c2411885e1051602dc35587990dea0cbc151413d81021ab43cd867f0d561e6435084ff00ee016c8f3825104aa372c12b81d50066172404583cf027a0062494d11b1d79216e0418750905f00243a8c0e1017d13fe32c904b09fd1a662dd85c1180604fc494468184163cc22e4c033011d13fe05784c11e96484c0c980770012016c32b84ff1dce0a142558f2706560b0c2e480b70d5e1e2c36186988b93032406586811d0112ae773865705de19a442d80bf01c212aa27fc0af09823d2c909819300ee13fc06580c31e02479c6e244ff80b6020487c82551d9200b40ea81df05123a9c05b822d006e1aac35c87990ac61722057c009015e050e32b81430bb102be27f8f47015e01dc00486570bb2179c78480731dde441c13c823d0196195c2ee856300b6461c76781db223e1ae437083d50f161bb412646d784620a8c82290bc8d6b0cdc78f4699a39a0f42345c0cb018636da005c00b016d13fe260800900b6195c27f85d90bba177c2f3856300e6050c7938ee71e020ca40658279047a0cb415186f90f161b8488f91871d911a068718f0089ff130405780090cae17642f380730d02050c00486570bb2179c03984ab017e3c0432d84fe8d03130434244ff80fa3714139825d0fd112ae7808ee7060a196c06f80d51d020d0c1f2cdc504e6059612e8e98828719641f240738cb602041288255017e077c03940af827e050c0b28e330012195c0578f2f06560ca4161832d0dd23a248658f1e82cb002432c86570bb205941f2c083079a0f920b2c65702ca13040a1813f0012) (ReplayFast.packedGroup 6 0x195c36691fd1d823cbc118851d08d6388c07491590d7e1b143cc87790d2a1b8c031911f0072158c44846cd85da02bc32c860f0c06195c366870f0cb202bc0a482ef0e0a3b3c11889868e1f0294382917d0462052417780af0cb2261a382d18705da3be405280af0cb2183c3018657219a102c78486cda0360d0c35ac2dd048308441204149814a0bb405786590c1e180c32b8149242613fc2e1840d18c2020487c870f20360d0c5aa904b05ba3c9c33ec3330481170e32c86570d023bc47aa808121f2406c76983431d1a08c4199899a89ff1fd4785414985da002403984ff1dbd029617680af0b8602940a4820b001a222c33e89290d53016c03086590cae261c4f889eb0b8e090c2d1912c8cfb0bb40528149001a222c10585c3015e01dc09d800900b6196432b80731d6a08c44f889eb0b8e29cc89a80b6829302942e182ed015e002403086590cae0ca41958149059e0d1488687d72145052632b80a505da00242e1814904f219f42ec85df06520cb403b805b1d4e3b3c11e81930e0919f62e1814904f2002432b80a507bb0cac1618329065a016c11890bd0dbe1e6437a82a3061b177c2ec4149a30e170c00482ed014a01cc11e86570bba158c19582c300ee04ec02d8eb51d4e45fc884902c814b170c17680af00ee016c32c8d230cfa476c6f180b70d5a1e6c36686eb0e461aa435a81490d02412c793830d0b460f7c1ee8015002e0fa40a3824902be095c12e8dbf01aa02920a4cde31a4601dc32c82ef108a052c0a4801301ce03a40af824704ae097412c914d220a380c6e78eb100aa25c235ac6a91a4601dc02d85c305da19f48ed8de3016e1abc3c586c3015e002432c86570cb63bc476f87ef0a3a16fc33485eb0bc234ca354d1870cfb348c2e180af00ee016c32c86b50da602dc35586ad0d5e1e643cd878b0d2a1b3439186e10cfa1aa47608681209608c4793911f07be158c1a48891a0463c92354c0af0cb20bbc5f4914d0d52458c76946a99a4601dc05782ef0296001402d823100c519f617680090cfa424a342c60b0c0615ba33ecd2300ee016c35a86d3016e1abc3c586c305da02bc32d867d1da628348568ece8cfb348c35a86d30d0a1ad42e182ed015e002432c86571de219f42df8669112202fc06f83430d5239b2342c0810d0a170a4b8c0d5013d25a6129825721711a1612a868504a11ad669185c305da01dc02d8969245a02dc35587990d2a25c4760823103b61ad481191931e4925c603b805b016e1ab43cd86eb0d9a170c05786590cae0bbc5f7884502960524009815f048e095c12e825912e2016c05b86af0f161b8435587990dea195c11890bd0d6a0c3c8d0496985da00244b4909380e63b7a4b4cd230b860bb4057807700b6183c301827d016e1aac3cc86f512d23ad41188e910bbe0a8c16e82109d23195c2ec4d238322061c64c909292e336bc89c8e908d0b075412b8d228b870bb405780090cb21a1478590cd00e6170c76b46858d0a0bb403b800900b6195c039832b0bba3b5c1618563230e3ae4753823505023c240c9902c8d0b0bb4057807700b63be40c886851e160a2c05b86ad0d5e1e6c3c586cd0dd61c8c36190cd12e2476c8578ed692e33be47858191015e196c75c89711e1242b633485eb0cb2195c698860b0c0634cc2dc856f1a591a168c382ed1df2064405780770012016c1258eb9016e1ab43cd86cd0dd601cc76b91dd0d0940c617782c5168524a611889289a5f094476f4d2380ee016c05b86af0f161b84057823121760854161821092e3002432c86570a3a11ac4b84c0f8cb2195c6998d2f0b8e34aa5ebcef921863c2a445c6d317ae426a42dd17f05023ae2176c0af0012196432b82ed10b642b48c38c0f0d02038405f88910b96222a607c0af0012348a42dc85b181e438c8c1909290b70bb48ed80af0276002432e86590cae40c4871832906560cb41619187041642dc070885b017e01f4445817f0b461eec74081631b8942de0048e6d1c2e038407480bf0dd201f40b18db2a0630bb48ed80af00ee002402d9187206202dc357878b0d861a0c85b8d231bfd1a0e34080e110b61a0a691c6591a4537fe32c86571de237fc76f50c38cb2195c177866917dd42de8ed80af0012196432b85bf0a3a1fbc691c2ef108a1d423f7c46b00b61fbc70b45bf8cb23bbc7aa904b05de16fc7a34cff9a4613dc67f50938322064c79742ed85da41160578dd30416002432b8329066e196482580e11e2e02fc040888b0b463b6a816d10f016d3cc614090bc85db0bb407080af001219646e9868120961a0e79380bf061b1964040914f11150bb605780090cb2183c301865703220bb418685191ba6147c82582dd218e0844341915d058a2e142e58b7e8d07196432b868320361afc74687991e750c3632c8dd324263d54206922685db064403b805b05da374c36980b70d5e1e2c3618a0d05da064403b805b001202bc6e986d3016e1aac3cc86d50cb2195c28c851f0a3a11ac3078603027a406c16e8e0b042206d2176c0af0012196432b8dd305da3b3c6ff8ed285db374c36980af0cb2195c82582ed1e620bbc5f4830d17dd3cc60048f311ea73bbc79fc0e11bbd3cc605780090cb2195c6ffc66911221d422dec16312410bb60c8807700b602dc356879b0e461bac36680af0cb216f484980e105de076c17683d9108a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c06c80870cb2195c1eb851d08d61bbc7698e1306120174074879b0d820442377c0d905de017c1628e3705da431c70f8309234a1e6c5d186ad067a02dc70583bd018a01c40238d9e8dd30f5c2df824121860cf479043d789820f441628ece810f0bbc32c8657105620b45a18b4b07aa130417685a307ae03a47698f5503b61474235813d02321b1436187790f161a1c37786cf0032091c0a28031010e095c0af809f1b9d1b5e0048d731ac62fcc6cb46cd9ba60f74307860305ba050c00486590cae35dc76f8ee71d6a385c77880d9058a1034354851d08d604f480d83bd1cda03146d986bb808e01c2354c6590cae3bbc8d4868b8cd22e12341c60f0c060b7400486591ae6358c6c1902720610f9e0b18dce87bb42a4150414997ee302a0a1c14305060a04760414382863b7a057cf17001b130478f4009801a05243668009015e01fc86e865706520cac167868a815f05241f3800da29a02bc006425b8ef21aea057c1490012096c32b8329065644fc19682c31d4e196403f800902ba038c86e815f015e0f7437481971d110f76705818d1c65003612d80af014e02c40a4800d0012016c32b8e431c9608c41ee8081218a095412b83290656075486043dd801a02bc05380b10292002432b86a907ba391a057d14d015d0f2e0e28344815f05241e580090cae0cac16783290d0601fc86e80af0d170d140e480be815f0024057468382920f2c1f3c0090cae0cac167800d1c9d0f2e0a4860f0c060f2c1f3868b0b87471473a91f687cf032c0648149001a389c71d43cb8292002432c860f0c06195c1e5832906560cb416183e700fe43740ae913f05b2057c01480e3066e095442d868287cf0524004865706520034721827b171e392a1e5c70f04b605240068e4b1cb2390c1e5840b1d4e397a1e5c231001a396403d81490012016c32b80b722de1abc723878b0dc244ec195425b9dc6052600680090cb20524729807f02ba00ac8d7800d0292096c1e58ec123b63b7c2d191870d010f3e02d80b700b61abc3c586c318ce043a1e5c1491c460f2c0cb818919323cba1e5c6cd02923be40068e231ca6196403f800902ba03ac6f9868b22821a543cc86bf0d5609ec03d80e300b6195c05b8111081611ac28e8f2e82931964825800d04b61c8c0a491db07961c8c0a491db0d52196403f800902ba03ac071802b0d9a1a2c74a805b00c2195c1e78e2b1bf23b9c01a807907ce02dc90985c31e8d0f9e02d86ab0d5e1e643c586950d860f9a1e7c7230292476c354865900fe00240ae80eb01c600ac366868b001a096c3fa8e9500b6018432b807b079e02dc205840d1eaa170e28e901b08ea04c21e7c00d04b6476c176805b0d561abc3cc878b0d2a1b0c1e785a31bce00d41f3c06521ae04421e7c6ab0f321a5402d8e03006a08f403141498e461b3400486590cae1b4c42290dd029206540c580a522ae382a0a4c6cd0e461b4c422868b02920f3c86641498e461b4c36688450c1e180c16e800d04b61b5c11f814909fe102c20683d50b8505268cc825700f6196403f800902ba038c86e815f0d16016c05b86ab0d5e1e643c586a10d2a1b0c1f381490dee48740458daf00c609a44a046f780f6016c05b86af0f161b8435587990dea1a8412b800d04b608c414f90bb0b72084435c821b07a6001c0eb82c5011e383c1348d9e8293016c70d81491d711b5e32c807f0012057407186d70ded21160068e610d52392c72c8e4300f61034422888b832a381a422c23101960204006825b00b602dc357878b0dc2381c162902d042a16e40ea896885db0bb471b47f59e023b5c2d18f0a8e47461c36687230e1f01fc00490dd0cb20574075870e8fdf0b1408c470f801202fc32e870e8e47092c0068e4b1c86032c1188e07032a0cba387c0df01aa060a1e7cec9079e38aa345c0090192032c870868a8e0b48b46f18ed68d9b19648258dd3001202bc36646f780b638dc7788ed3032a0b141f386c50ef21b8c11a90bc8daf196403f800902ba038c006825b00b601ec20685a31d6a385c162810f0d8a1de435880b70192030c73690f71b651b360048f3f0d5102be32e8659015d1aa600690aa8d07385c3748e6c87cf016c71b81491da50f2e0ca8e371c560bb62d18e1682930b140874143850e3ad2057c07f21ba057407580bf01a603740c140a5832a0664719400d8012003406080a5208a003406580c9015e050c0a482ed178a2f5c78442ed815e050c17680090d050bb600480af001a0524060865905de211405f4149815e003406581430192196432b82ed0d162f1477c8f0b1dae01f478490f90cd2052475c42ed801202bc00680c30286032450883cb05da476c6ff8eee85db003406186f7019228440a183e7001202bc32c86571ea619a40a4c23513e1050e00680c10012374c052d10b0d150036057800905da029405a81490286082c00684ff22ba01cc63082310d51050e0a480a505da02bc00480610cb2195c194832b0bb20cb416185df0d9a050c36b82cf068a037c80d80bf0e0a44343eb46d7816a3a9c38286d722fa3b3a36bc05b0dad1c16780840b1e111b36004807302863b9c2058ea71ddd052605282ed015e196432b81490d9a484c27f870505de2fa45f785cb1eaa406c1a18e8d06662e6a382c0a50d9a196475646cda30e1c140a480a5016602d4004805b0cb2) (ReplayFast.packedGroup 6 0x6ce32d808702820204128825503be09dc0b280d1017d05960438141010209540ef81d5003e195c03980bb0bba044c86f80091ae635ac8a5916500be0ccc87a41138ac60754016824b032200246bd8eb91c3646f402f80e9043a1b9480a875308d61b1c08941418322021c30786030cae05042ee856302ca3b2477381b3033e0b7471586ef1e8d06ce77381db00be3c047408333019a08cc87a41658cae05042ee80870c1e180c3068165033e0b740d982ef0d0604a41de905b08fa06f40df824109820f5c7a78b4d16c62d020d9c19f0ac6092c76b8eb51dde385c02f84c101d20b1410881c10466086a0b2c1410176021c307860306860b740b281b305de08a40048d731af635ac6b18333058a2cf20b2c0870686183c30186570bba0b7412085630496064403b865d0cb609cc0bf81b305de0c6c1238e6902ca36ba123c05f048e08cc88f424783b6017c37286e10ea61e2c35986ed049a091c1ea825d22f202da18dc60f0c060b7475c8e71237a1aa46db41b384963b5c75a8e6d1c2e017c19980cd058a08cc7664141810e00240a08d8b03660b560938f16836700246c583431d0242640d94229808e437a0d9cee71e02196c1f24141810e05040d9822905aa196432b901b09820a660938f1e852b049c19f42298cb2195c80d86828367196432b901b1dde13041478009228d0506043824b032201dc32c86570686050475a8eb91cd20bbc19980cd10662e8c5cd83d5098202dc76781ab8d5614643cc851f1e7505060438343049601dc32c865700be0c6c28c851d0a3e14ac23586d101aa050417781db03561d1c02386b511163a140d9813d0dae0a5414c82470dda1e2c370822904291b5e5d183d3172a100c20886d71cf904f609e8e0a91170ccc5d183d3172a10440384747801219646b5914b06662e8c5cd83d5027a358a0d5c08700be0c6c12583430cb2195c28e85190a3e1b440a082ef08d614ac7388f050d6a06cc42d8747035647d470d474797460f4c5ca840308223bf436bc3ad172506ce307860307aa2e8c16e91a48283196432b85190a3e0d0c1258ed71cda0ccc06686b503662e8c1ea81408367064403b860f0c0604fc0d986db0ef21ac405b83d505ba2d62368c46b00be064403b865d0cb609cc0bf874705de076c44586d711ca369c12e80c71486091c1ea86d091cb0bbc36b8333019a3a645d1825d07aa224609e8d9e91170bbc23586591ce236dc062816311f623cc1ea885b827a386a3a3c19100ee196476b8db31cda058c06383330dd706cc48789090db60f543a343e78d6202da18dc05f010e0d0c125819100ee0f9c18d82ef0dd6216c2608e89066603345d183d5016e1ac43bc871107ae0c4242dc3430d6b183c30186b48dd7183c3018f090da7130435a431b810a0d0c30786031dae39b418d82dd0cf90f9e32e865b04e605fc1f382ef0da61b5c2608e8902ca372a36bc659173628ec199825d1b4d1b4e32c8e711b6e3c240b184c111e50f9e32c8ed71b6639b477781630666130448442d5824e0a3e307860305aa0cfc12040878012183c30186570c1a021c05e818507ce394c72c8d671c8601ec02f82871ba60f7473091d723ce094412a840d1c7e368c12b801f007a16fc36680c5051e38ec278866902520b747038e5d08fa0b142368b788b7f00246b383eb203e395a1f3c087017a0024305860307ce360c6e986d30b7e3b7a369c3e71ba6466c34086d3010e3b048b68f270012360c0c280bb0b461b5c89083bd0d76017c0048d8300ee36fc06280b70d5a1e6c37580710492012c12f8ea08daf069c345c0091b06049c78743e7810e02f4004860f0c16180c6e983e71b163b2416e8e2b058a1a2c77385bf84aa00b42df468b9e96182c301865705de2d3c5a585c70ade2d221f3cdd30da6021c05e865d0c1e182c30182dd07ce067c34591d723ce09540bf802d0b7e01dc00486591ae6358c6cb8d6b1ade356c02f82c5081a00f40b180c511ce44ac1e988e48d17021c1f3819f0c1e180c16e8dd301761b5c1de86bb0d151ba62d191f08d17183c30182dd0dae19740bf868b05de1ba42d191a511f62e8c39a88a08dd33b4c7468dcf1c6e0b14354c16311c51a2e75a8db31c2e39b4162816305d6238a1f3c60f0c060b746e98087017a182c0d383e704aa00b42de85bf8ade40622dec0090cb2195c6b98d631b2e409c6c982c50d150f9e1f382ef0dd2216a1f3cef11d6a385c16286a8862b19642de82ef062a16fc86188f307ce3a3218ac4c1062a3a246e585a302c623ea42dc65916962d0c2d183148b7b3bc46d98e6d0b7a3bba422c0090cba365c8138d931ad6430c6bb91e702fe20ae2de8d5a8ddf0b14074828700be196432b82ef03b62d0c5a7821d09f21bbc37247238cb22d2c5a183d3167d1c3e1778be08daf00246bb82ef0dad1bde06c80be810f3cfc04346cda252023a043c0871a46222c7294087a206002432d8dd307ba1b340438d831e4e1a0406c85a31e1e049c1de80710092012c0239125114209d47508dbf04be23020a1c0091b0619648d683bd00e2012402391251142247a043c60f0c060b740a186590cae0bbc0438ec91c563d2c02f81db01d20b145a78b4b0cd2171c7a3821d0a3a1b9423586ef8ea61b1c08c408785de183c30182dd0286196436b80d9010e1bbc5f482ed0b460b1476946ef85de)) (q (ReplayFast.packedGroup 6 0x425c1e981a3170a19a46c9407380e6476c057918707b902be0578f0f015e08ac08940af8226050409e81270c1e180c16b8241230602ba09ec113028204f414a4141822601cc8ed9187049904f608980730c1e180c6e9813d05d6049c16b8f210286050478b414380e6044c6e991db05d6050c32d82d504ea037403e81bd017d0b5606e82d505590bae8ed824d8012196432b8d97203609320a1c12702850b5619e80dd0c1e180c16b81bd044208a601280be8287183c30182d70efd04f603981130012476c6bb81271db5044e03991db0012196c089813d1b063c9c77c8edf230e1a042d180db028601c4024804b008e44941388dab114223020a1c009077a360a09ec113068601cc8ed86570cb604f47808e811dce0ccc1778ba91746461c7a585bb0bd62e9209ec113068601cc09e80db04520bbc0a190de85330774104422981b60d0c8ed8ed71cda0ccc1de86bb1cda19740bf82d51b6505961e380708287197432c865b0092011c892804d1142102447988fb07a623b209ed1db001235ec8c3816482270024089813d0286360a09ec113001204f40a18d8a827b374c089807323b6440c09e814381b2197432d83bd00e2006c0108047009a1d4480a84090a12109a09ec19123b6411c00485fb0c16196c6cb8d771ad610342d182ef109e0c243cd86ad0eea02dc06080c51ab604f42ef85cd0ac6088c81181dd1b0e15646b7854f17f504f600491db1aee0bbc2d18c0b0bf6182c32d898f055e1624135855b17f5044e03991db0012044c6c18f271dbe03646e986810b46050a089c07323b6044c7a38dd31e96069c255411380e6374c42291db0cba021c0bf8314810f03641144073810e01cc7278009024e359a043c0731c86017c72c807b010e394c1258e4b05420d0c71d818b0666033408983dd1cc2020420680b70d561e6437a82332176174412b85b904a6075435c4113819a394c1998e4300be0a8408983d50cfa08cc1618ecc822701ec09e80cd0316017c05b86ab0f321bd411985d080e7044c3458072845700240938d8280e7044c0438f27068639e403986811df2182c301865b0bd615bc2f08335222901ce77c8e79019a3b0413d805f0012360c32b807301b60ef411582511d42075c74885df053202f42ee8563042e1b7c3cc86f5053e095c12c8d2e853303340c380091b06196432b85190a3a147c2358e2301d2044435f87990daa1bd40d8829f02be058c12b91271b7d09460258070845700246c1822b00e2012c750413d8cae0c32039ce79030e0d0c03b8f2f0816130409e81a700e504f60048d8301b63be4066805f04f602dc357878b0dc23b7c09e82510466342c147c04b21bd094613d805f0cae177c14d85d50ac6447a09ecedf1df209ec02f86591736312c12182332175044e32c8657027a406c08941b38cae1c8c1858b6c82830bbc3744113827a044c00481408227044c09e800903660a646c9424d801235dc81390c31b2508762dc8d2c8227021c19f8113027a183c30182dd024e16f209ec113010e092c0c880770c1e180c32b8343027a02f410e8ec91e023d2c740805f0666033416e8e2b23560b1459e8b5d05de172c2dd8ee7226e1bf210ec13d017a021c1a181130c1e180c16e821d04a20704134824d1cd239c47058e65058a08ac436831a849b095c307860305ba0904125819100ee195c1268333019a46ac1ea828f0622384c02e86fd0b760bac5d44311a356195c02f86fd217616ec1158b5d058a383a147ced31d62017c11590ba849b183c30182dd1d7246f4198831a843b183c30182dd0686092c10e824d1cd239b47468e0b058a1c3a126c241032201dc19980cd23560f54176805d016e1ac43bc8711049a168c75a82c5063509360c88ed31de20b14188421d8fea47748f8413d810e0d0c089824b032201dc00486590cae04f46c58ec91e023d2c740805f0666033410e8f47049a021428c828f0db61de435890f3016d09367808e81019a01dc32e86590cae37140bf81631226243c28c85cb0a3e2f3a10ece811e96064403b86590cae484c33480b7189e2ea4355813f0f3206ae36a81ae827b021c1a1811300120874126813d035642646b5431b85d62cf20d5c24b032201dc32c8657066603340d58ed322ba146414786db0ef21ac405b805d1c2506ae0668333032201dc32c865700be0c6c20681ab016d0c6e02f80cd0666064432c86570a321474235828f0db21e2c3618e3701d21fba147c51f036904f6125865d0cb2195c0bf85190a3a147c235828f1cd23a345aa8da7018e04f2147c19100ee0ccc066831b1b5e058c3db828e8637064403b805f051e058c6e7840d11210a3e32c86ea849b021c1a18113049a426400486590cae365c6b590271b260ccc3348c4e849b0d0c32e817f063619740bf824d1d1a3a242608921051e0484450431b866606cc6e582d582c60bac474424d8012365c6b5882b1b2508761a1824b001235ec75c8e7109fe06cc78490990439091e06790de843b196432b8db7018a1474235885a8383020432d90e704a106ce30786030da505960048d971aee35ac2d182ef105d044e08981b282830b546c54113810e0504040825503be05940ea802d0496183c30186570c1a067c2ee82dd0ac6044c0e08129042311f480a41c1833e00246b990271b2645946b1805f0422085c07482c50381) (q (ReplayFast.packedGroup 6 0x409c05240af812201cc8e180ae8293375c0b18dca82870cac0d291c300190246307860301220b620a0c00d1c9d04f632c8657027a052432b813f12621a64497413d9a62303c2e08d288227303c2dd821c815f04f476d4091858602440398657066e0ca405d80bd21c6197405782b30226011c038812102fa104c050411380e60cdc871865d02fe04844508c68815f0b0c04880730cae0cdc19481a521c600246b99027014a002432c89eb203a08bc6b740a5801235ac150865d0cb205fc6ad8163123d024605280730cae0cdc19481a5017a438c8b3811300f60c1432e80af23ae479c862825502fe095c00f8141048e04848af88a10d7e1b0c3cc878b0d421b3c0488e3b21de1712048c25700f6050c6d185bf0121050e03d80e9028e43541e98091818a02420a0c0091ace35ac8138d6f1ab603a401e8163018a022c0a386a1016f1e6436540af80e6195c19b832921c602bc0d280b7027b168c6e9909a816f197432c8e471cda3bbc260812d024214dc775817d230a148448e40af801208aa052c0730cae0cdc19481a50cb2381c1e880af014a312c1788be8815f01cc32b83370652069470383d121c6382c32e865923ce05fc6cf816312120bc447940a59ba60bb2039c13d1e2e01cc09e8f0e80e701cc09e81410336183c30182d7014a196403f824d02b90296039813b0c1e180c09e82d7059202bc19f824107aa0504108865900fe066c0ae80e321ba43dc03d865d0bf6195c32d860d0226050c12581b30812406c09483c3014a194423e81c71c3e043c36287790d6202dc0b280c71b7505967848f0508da2d845bb414180e602bc09e83090276183c30182d705920cfc0b28f0f02820a548ed8704852b01cc057813d0612059414a813b0c1e180c16b82c9067e0504126909701760c6c038424d805208820b2c073052a04f40b280bb00e2091c8c5830c848f197432d901f081105960398295027a01fc32e865921ba057407581830266033c0b2413d815e01cc004813d024e362c6c1821180f6066c86e816b02be43dc00486590cae35ec6b191691ab6357c13e805d032a00ec108808b0d461e6c35680b70816406c6c942118012095c12e91991aed04f60578073001204f48ed87050422388c6c18f271cf23be402e8189024201ec0668df301ca04b4795824d03463cbc18a8246849b01cc004824d1b050846057834300e6002432e86030c1a08446c58f011d0238ac09080cd066604b47a182e903463d1c29b847d08da148462042e99e8638ac6fc80e500ba3a048bb90dd02be06bc36c878b0d860444235846d21b23d1a108c0af027a476c382834300e6084414a812105d202ec86f431ba3b60ef4108431588164892174c073015e0d0c8ed8705042201cc126c65d21ba060c067918e842301ec0048d7b2296358c6b5805d032a0ccc1088d5f01ca09340d18d93081602dc35586af0f321e2c36a86c3036a043c08882c309e60902126c0091ac6017403d86590cae43740af81af0db21b6c3c587790d861ac408880b708d6102c28e8d92842300246bb8d7b0cb6462c6ad827304ba0ba4519413d815e01cc0048113027a388c6c18f271d8239e477c8189052a048403d80cd04f637cc072812d1e56084486e81a31e5e47f4123c46d1a09084632e80091b06091c0c1413d80e6183c30182dd015e0d0c004865d0bf6183409e8d8b1d923c047408e2b052a048416283331bf204b42318f4316a6113480f8f34827b01cc057860f0c060b741a18211025a17ec09e4211848204ec16483d500f6092c089807f001219646b98d7b2296358c6b582c5032a0ccc05b86ab0d5e1e643c586d50d8605646af80eb22c2056a0acc0e5021d02be03991c7015e01cc0ac8f271e1e00246c191db1dbe39e4711812d1e56374c16a86811e5e168c8534159815e476c039813b0c1e180c32d821106820b5c0ac82c90efe088413a824d003e462c0698071061b0f1c0994211815e01cc09d86030c1a0c341648221005200b484b81a3049a04b4108424d815e476c126430d861a0364039829521bd0c460158394861b0b0c05791db00e600246c58d6b1ac635dc03d818b00ba0a0c6e98d97081a168c07082d51b2619a416f81590566095c2ef85cf0eee1df43c587150d861bcc37842d580fe068c3a840af80e601fc32c80af03360574014825500e602bc307860305ba196403f819b02ba007406e813b05920b5486f8308836706cc12041438286387a184c0091afd0b56093824d8012362c115cd770b46374c6cb40af80e602bc79380091b0601fc32e86590456479c12a802902b6060c0908f0e845704ec307860305ba0b2476f85a31ba61a020a0c22b048102be039860f0c060b74057829501b204ec164807f0cba1964038814123ce0954014815b03061cd409082410566104c126414180e6183c30182dd1ba60b541a0814085d703ac0174141815e036414a807102760b24159841302810a5602482948283050478b42d5815e036409090df052b01fc32e865917b9050612082ed07a605041628eb50b463b4a126cf1704570f4c70f8143028106ce1e9814082870b1475e414183662d4209ec64d05cd044e02e805f1c2502be09d82c900fe002432c86571ae6362c6b58d6300be0a1c03d818b058a374c6cb840d0b4635dc8cc91d723ce095412b8d6f1ab600a4062803d0d9a) (ReplayFast.packedGroup 6 0x30242fc86030c0e13c427c84f717ce2fc426d84d309a219943db83c90a6e12d41fc8bb717860d841f64cff9a16301c2478489179a2f6c8338cfe9a1711fc31c8bdb09022f34685810719fd342e303846309d633fe551830111f13266271866498d3138c1ee4c618c760f52627c43f09a5303e07581549817180c3324bfb8c2212aa5fbc43907b92fce17283d097d30d4c1d14be18a6e2f761a2874106810e5e5a583f0871b0e34010839697af03540514bcf869a0e3a5e2c4dd0872118a5c7c4312366113a5c2c61b0cc92dfe21c83d696db0dfc5b1c43707c92d861bf8460869f18442ad84ab00b20d3c1c74b5d886e118a5acc64705ad2d56242908296a307341a04b4f8a8612aa5a5c6810e552d268d98b4189ee2cfe3ab852294e7191c24e847c94870dfc82a4a118a8a00ba506c78f0c9527c626f861b029127ae0a8802e92e315142a1802e839710e426841bb839606ec05f4969820e118a4a0c2a70685212e092817c903b2074179884a92631a143a5492f83be094a48fc07b00f2247a494c7910c95248621180be923f14f42d4491d88661322484c07b081a1ac247dc01d040523b626f84d691cf0d2c1db83a091cb014c05048c180aa08223a9c0df0ea522860cf90a2912300ec02e80c510da0564445c2450d4121b60b4808a90b7186c104484f8072032c11e83b100cd211606383eb007e023a419c4e7030520be02380a09057179c2eb47f58b6a10223f7c63f0ab11f0e0ca82c5021d1ede075819b02d605523d0c15521b603cc268479d8a6219923cdc5e70565152e2a586168f3313a43c9c61d0cc91e2e03e81808f1308b42e5478789d619923c2c64109fd1e061ab83550c2d1df63e18216827b0b1409e90b104291dee202817701411de61a8838e8eef0eec1d347758d7e1d2426147738866130a3b7c1d7231a1f0c10a4769866e0ab23b3c61b04091d9631f850709b11d8603291cf01191d7619b83248eb717a433247538a5e074a3a6c5ad0cc91d1e15987438b5e09d23a0c1a50ea11cee0d280be8e6b126421b90868e6301641c7472fa2b606c2396c4e908c51c8e01980628e4303540bc840501411c7e1a5838e8e3700b41c847178c32199238ac44d01f91c4e08891f3028d1c461a583a88e1f18fc27f470b880a1992384c32d06491b9604586e50d491c1606a840301451c0e1a583928de305dc332435186a20d3c30b46ef80c61bae45e85c48dd318fc28384fe8dcb454c03146e18d52148a36fc4eb02fd1b7606f842685b7172c371903f0b890b4e169860905b50836207820c8d9b01d436646b980be1ae236dc47f214d1b5e0c491008da701e48e545d184fa17421efc07b07bd1b4603a91d082b306240ac46cf83124562365c1892225172603a85c88d8b002481346c380aa080a033c05b00cd018e02d806280d3016c034406580b60192035c05b00d5051603b8144842b017c10a408f80ea023a049c0750125092603c8248828f01dc0a3414b80ee052a045c07501150f6e03d83da8433017c10c421780be085a10dc05f0435046602e811882230174088411580ba045208bc05d022d043e02e810e87b301ec1ec408d80ea02320a1c61902851afe3c987848d771e4c3a046b58f261c22359c79d0e591ac63cc8ef48bab1e642ea46af8f321dca356c7990e411aae38b87028d531d743ad46a38eba1d3234cc75d0e751a2e3ae87308d0f1e043b746858f021cba341c7810ec11a063d087688cff1c543be467d8e2a1d9a33dc7150e8519e638a871e8cef1d4c3bd46758ea61d92339c7790db519363cd864c8ca71e6c38d46518f361b722fbc7890bed193e3c385f680331a1c00c464d8cfe00622eac67b00310646064805b0321172e02f8f308b8b03a402e90fa8b8713ac83545bfa34a46aa2dec6572115158630c86528abf037c81940a380fa028a2adc61b0ab50f8e04183e2849f020412742538102094a2aec6570cf1156632b867489ff195c33944d98cae19da231c61d08c5134e32c84d289ab196426a44d78cb2135a268c65909a1028603e80a0813f01f404f44ab8c361562234c61b0ac1119e30d855c88cb186c2af44618c3a11a21f2c61d08c90f7630e846087af187423343d58c32193a1e8c6190ca1055e03f815682ab01fc0aa415b80fe056a198c65909b100361e4800c84ab020412a431b8012454218ac63720b50c361a983a085db012c81742e98012365a164c0091b250a860048d8e852b00246c5424d8012361a125c0091af5091e0048d76848300246b9422b801235ba10ec0091ad508460048d62836700246ad4191a3aa018a0b2c0cb22810576203902a829316c43324143894618e4326414184fa0334199829c827b064402f82c52399044e2979036815f146428d843f09ad029687f80918ea61c4a006c0730c1e180c2e1807321c6197432b8091064e00348f390c502fe0a9c2ec820b0d0a029409e82a0814b01cc0488657064e003486282a70bb21a141058659022601cc32b8091065606948e18140801b0244057800d014a01cc8e18657065619645bf8309008e069485290e300e227ac6e986851a52084c1e3870a814b02bc15080730cae02440a1400d815e0a84039865701220cac0d291c321c60c1432e86590c0618340bf80a5001a34c448f88a10292048c23e853719fd003603986570656069400640a58012)))) (q (q (ReplayFast.packedGroup 6 0x363e0f581ed0c2d362e0ee82229b0f146c05d842a9b0703842154d7f81ba0cf41564d7b81d22ce26bbc3e32076137c6274d7380f6102c3584d6f850e06648914d6b834205526b3c0dd1ac7067405f4d5f81ba356e0cf80be9a67162c2c28cb09a5315e42bf857319551e7e3cf878c9a4714f42a84d0b89820f62379c67f0de534162b582248e2b010c38a45cf8b46173a5f3c4e103012f7607280e91f012f3620380a30b5e10aa59cc05d1a0905160c7814523e6044257ac059005d2a5e2a38a918c8a185a04bc2a50b6a025c1394a8988ea0e9a543c1a1064917b635187a70e961a1c2dd85a50bda19aa51cc0d30145238e0ba8664919f13b404e8182918b14dc25b84288c3f187c45bc8b712ca162459248b78b2616144ae461f966e258c2c68b228a4b18d431d8525116e0bc417b82f305ea2314467861f147223545f38a228c3f0bcc17b82f10c7618e431b861f0c0e2aec55988c915062adc2738313056e12e40e3853708c613c4558907308622af43d1853f0f05233e31a863b0a4a22dc17882f705e60bd446286390c6e17e430188cf15762acc4648a83143213dc189919f0f4e1aa469984eb146e2ac2467c2f505e60bdc17288cf11c622d2467c2e505ee0bcc5f388d9119e0d1454b833e919f0a9c46e857d114523165618a2f17ce238245bc5250c7618d44628a8706020bfc45b88cf12022f9c5244a878c6a14944628a391556233c54f4a3985ca12e40e88132916f2314292863b0c6a0c0445b8be7150a23d245bc2ff06020b943f48a87116e07445ee8bcc91e31d041a248cf918a0b94292863b0c6a28e418082ff119e22dc471c1c506820cac05d81a102fa05ec09784ed008e028a467ca390602231417286370a4a342c31d86390c6a2f9c47888e3068a0cfc0d483051a46233a471c8e3054e23f445282270b82084c2ed8fee9473231417286370a4a342c31d86390c6a2a6c51c8a89118e0c0c50b8af515220cfa57ac8c70606285c5488345152f06f41954a91854e2a9c2be894c951313dc0e28341060a467c3d386a9152128e629288c505ca18dc685863b0c6a17e430186651472285c18188c7038a0d04477d19702f9231631b85251a1618ec31c86350bf2180c47788c505f60bf417c8a17118e2a6c540830f15122a7c27b919f0f4e1aa451c8665152313ac51b8a989513149446282f905fa231c17d8a170c6e342c2fc860309ce199451cc5af0b662a9c2b88aa0918b18d429288ef152628e44628b9c94730bfc519830111d218e45cc86371a16187c2fc860309ee2a2433587a70d5228e433285af0b662a445d24a898b8e2e8a51cc4eb172e28de2408522918b149454982ff14660c0447486371a1617e430184e70cca16bc54b45258c7218d430f80f71512231429288ef146e28e418082f911d22e645d281070b822e5c59c8af517392ce669484f70e662c06673866a95eb2a244628525146e28e417c8a97974a0bfc519830111d217e430184e70cca16cc548c571173d28e651b8635118a14944778a8901ee18ec31c861f0bf2180c54d8a81154e2a4c18785c105f60bf43368a17118e1e8c08391b3153234a42188a9f08a6139c33285b50b662a5c1b38aa0946f18d4462852511de03dc31d86390bf2180c51b8a9b15022a4c18782fb05fa285c46385af020e199454c84e717862a7a51bc8c50a4a03dc31c861f0bf2180c18082ff05f223a45198b99020e16bc5cb8665086213842738b9b173a13cc694848120b123be5d482f91555149646280f70c7618e431a82e511de07140838341068a0cac05d81a5179a195425d842d054e28dc51c8a870a4a2aac17f8a48950f2a7c17f8a3c947328e417f8a9a946f2a6417f8a3691df0b9446280f70c7218d4543830111e2240454288f50a4a233e46788ee950b0b945424a8785ca231407b86390c6a2aac54d8a1d153214945428a9e943b0b9446748c59512356c17288c5119f12cc32a48c59512356c17282f305ee03dc31d86390c6a287447088d1118a233c1898bc311aa2a1625c8654943b2a246ad82e505ea0bcc07b863b0c7218d40e28341068a0c1419581a5179a28741538d5f15ea2a145488bc3150d2bd631a863905e60bd41828af5143b288c50f8a1d178628ba57ac3050c7618e431a8637054e176c1138af5160215f44ab4af59abe2ce457a4d5f963230262be895a96732f0c59c857d12cd2bd657a8ae915e2255427b8c089ab70bd417982f705e203dc31d86390c6a17e43018a19150623245618ab30626041c5588bc3156e139c699c6650b5e16cc55f8571157134be47782fd172d34b624090748a4b2f0c24084f71a520c148d983410eae06a42924d29886212042284c09842617047f94bc388623022544c63b0c7218d431b8a891785348e24084f7233e149467fc6a90f4d2a2617982f705e203dc55d8b2f15fa236454482e5038a041c189834115da10c419581a5179a2c54604c481233e114439bc7370f492f3625c84e70a6d2f0e31b8aa306020be447c8ba105ca33fc31b863917b618d460480f70c3e07140838341179a0c1421884510e721ccc3428ce7178619ba67fc637109a11fc67f8aa317e20c0417c88f91742071427382e517c1342e31d863515460c0417f82f911f229045d08be7838a0b941a08345054a0cac0d0817b026604bc04c84bb00e12f0e31c8bdb0c6a) (q (ReplayFast.packedGroup 6 0x1dea0acc05d02b1172606185c88f9319640ad802b21b640ec0d080728f8b0b946db4721809e1c823b8c47511cd1a8e08383d68d170be4179883487df0fc41f782f310a113260e8853687df0bcc17f83ef0b661f9a1f7c2f3099201ec03a80790d4616a43b8868b07dd1a8e29e8848899313242d985b10f89132626488770b6a0bfc3f944c989921a8c3e485ad05fe1fda3e4c6a30f8b0bfc3f646a38b5e16d443c44c985fe13242da85890fa513262c487c487e30fc43e4882287e3198c03b807b00ea16b42d5881f1012206c48f87710d161a8c1f8835d06c60d9c403880b0fc6205c815881309922dcc217880f205b12641ee502b8cc6207c2d5881b123e1dc4345807b00ea16b440483f106c6201c1b3880b06ba1db43c8843907ba11fc2578499104e3cbc40747e380ee01ec1ae8367101612a41ee842f0872132440947c98f9240ac3f185b30b12206a815c2f50ffd409e18f8e80a03f00a400e8208a0370cf40e9422583ba08927f9c61505b1050612c81409a5f015408649079a5e0bc417b89069fdf0d9c6914fd186020c0c5164fcd89c6118a7e5c62f0c4a18ac6a84fbd8b0e3ef22bdc5870af616446a24fc99f9215e42c989b69f9326f42be8cb2922b2b3463e80f912293f167de8cad0b2626d27dec5950b2228024d5c36706ca26aa7ddc5710b0e16146594d29995a34a465346e580661b927dcd0b1022d20be067882e9f6f10e42694fb58c2e0d447d9c549005d3e9e5928fa585e62ffa372c0c30dc91e16194878506493e8e15685af05653e862738f0e9f3b13b40c14f9b8b62186c27290428d271a4c33544cf899e055a7bbc2c3150d3d8e2988b849ec3022c17d81ae8e2713043894f5f88b619927aac1951e013d4e0b480c501193d3e32382dc9e9700ec0b380fc9e8f13943a64f4384f60a047bb4f3b858a1b2a397c72f00c53cd6130808e9e630c243324f2f8c4a192a795c0cb046209ec3588b390d2a00140314f278d2a018a792c2a10cc93c860ed86b89e2f0a04897476f845a1dba787c5af0cc9106e20d82469e17003414a449f8c72127c82d4f098a82156a782c9090d293c06143832e9dfb09140874d7b831e35ea77cc4dd0cc93bd631a83d49de316ac2554eef86d63bae32986969dcf10c483f4ee3854e0d1276fc5b320850b8631d82e107a93b6e8c0829e9daf18d482d4b018a4616dc58087549da719bc767c6e10f4d3b367b082331ec53b2611a823d1fa13ae627086649d6b3d7c11a8fbe9d6341bc2274ead8b6611a2753c6470f013a8613d86b89d3313840c14e9583ae0a2410b4e8d89d60f72744c34d07c13a160738167028d3a0632085588e5307a411043db87b6173433b87289cfb13040a54e7986b6185a73ac4cf20991c4e0c780e902c21c4a738c2f9154d2a3617c8a8c9cdb05fc41980eb212939a61ad83e29ccb1a1c3a542298452088a730c5d31cbf18f427f4e5d886e396632386169caf12bc8434e538c820c7c26c4e1b887e2fa426845ef833a377a2f6c4f50bda17c42f785a50f8e19aa2f6c4f50bda386a725c66302fe05f402780a29c7f15042554bcf8ab612ac02c8bce9c3713d42614e138b6a0274139484186e60e0c0174311803a0c423edc5930af21f6a3fec07d00fe07140bd477d8efa019a3f4c7fd10821fa22dec63d0b79381e270817e9bf3020c03f84e109a937ce31b83d49bcf127c6dd47fd85ea1ff26e5c1d1068936ce2fb8699089d211e2d586649077129423e47bd89b638fa355ce3b05ca216472586ab0f7a1ff617987e48f7b1ff4423802510761ef470d88c11ca51ef617b85850f7936ae03e801b010200941048274907720b40128221067a0cdc03e807f0c3616cc3328dab02f620ec6f34dab81ee37cc313884d1c6e13846d58dcb1bf136ae325878f23660bcc40690651029211e3cb82f3104920ee7038dab05de384a416c07d010209cc13785b31bfd1ed625483dc8f2f01f404082a71c151aae1728859105a392c3f486ab1b661ed2355c84d1c36211c0f78e5301ee200415a82c10d561e5c41d87ce9ca701f4040807f02f6060419e8e4f8cc609ca725c2f5108138de03e807f09d6041c0c0484d80fa01fc71b484185fe200241dd00b0b2e122441d858110820e744264e4781120f4c7d34e4389c6125c5ae4e1380fa01fc7098daa9c7f020c03f850309a9381e0408e071c7e058c0b38fba9c7f381c03e80811f1205847d14e3b817a020c32b832b00e538de27381cd02fd38ce17982ff0fd138ae1e984c29c4f126c31c905a9c3f020c03f84dd1c3d36fe6f387b490b336fc42c4e238a7a090c1e985a89c3f10e426b4e1b80fa020403f826f04ea0cf4331817e9c2f006c01282029c27384c1628fb31f8a05a47cd4e1380fa01fc7e48fb502d23e72707c85b04e9382e2d782729c0f01f4040807f1f3e3f2c0b48fb69c0709d46ffc01b004a08226d7c58d0b0a1f726d5c07d00fe36bc6d58fbd02ce3e926d7cdaf1f9937e617988189be70bdc6f3c2f30f61378e041807f1baf10fc26b4dd38066373e03291cf0b911ff617987fc9b97123c179880c9b8b07141a04dbf85e620a241bc83705f220026ddc63907a136de31c84a707a136ce18088009b5f3ee40b48fa09b5705840b18f8e9b4f07941114da3876208ec2a789b49b3f486c6cbc8bd021d364e02980a2938327344e083631359) (ReplayFast.packedGroup 6 0x399673285a4a2af2b3417c8c1ca21f443c8ab520589363b5a8fbc3d307d9455e8ab8aac94a3294455a510f85f247da885d10f2215293e5278ab0949b293417f8aaea407146423e51ff8956016410151fd89763b5a686cd0d0c9547ee2db84f1223947e62208616a0a712345a49052a3ef0bec50d51f586c21234837d06f14f947ce1728ef4a3e312ec8c9516589ee422a806d16500a60602263c3d3201a131c2f884f10b4a16dc88e51ef908212aa84fc059213e0e3a8f6c38308cd212e095884aa3d70d8482951e789e2148a8efc54108cd477616f8b58a3b316ac78451d58b5611a28e8c43307a612341b0844f07da47363428738a397415c32551c792620fb28b2c17d03020344051514f803e00b41c74a918c3615045485075a0ea15fc2c089aca27f44fc8b2507598fe165c4e74d93856a189c1634ce999d230da43cc87915aa2c6c2468af290f3364c43c8493158d364e565849115d133a62498c16994716048a74c8fa11e04ba63dc0b908592e3663d8c8f20ea2e3263dcc7b1b26328a63dccd319d2122c63d4d93890a12446444ca39946120c6874b8d99b2121c6424b3f8c42189c3118b8c94b70f4c52d47c789ea1f1a2e1c4eb020e170c6c98180898b13142798b3e960b14fc2dc85a6943f287c17d8ab295ef2bdc58884f316092bde27b84f515ed47164a782fb1269470e17d8abea37b06740be51afa35e16442c98950a35f258c2cb8ad2a35b164c2c08b2a8f1701fc3c551ab850e1dba8c8c3d3232146a681d8408a34b035421651a18c36211a8cec5b10955466e1c29199869a0f8a2f6c3d30bd9464e1728654a2ef13ac8bb519189e62cfc5b9518f89d611fc8b6518989d6041c2588460a30f07241a15147820e451a8c2c4f7187d1f1e1e987c6a307181c22b905aa15b16c4856517d8b620e142555179a07a080a841c435210545de259916c8ac312ec2b0516f8b62404a04fc04f013d443e17c910ea2db041c23051698b5a1c5a67ec4f519f9459e187919ea2cb44ec56051638c8a152430b516183f207dc4a4515f89f213d4687515d89d61a8a8acc58b132d455e17f8a4a927f07e449f515589f2341a7e8cfd111bd44561809114a2a316ac71f51278c86185a888c4b108c51f1e88887c72281442e8938a28919310c468148b99172442c46448b985f20c0445c48bf860222fa8a7cabb05f6289a8a3c1c5030544fe17c913ea28701641c951418b8e18a43354a0d856a1e0c506513f85fe2962528c2ff14a144ee17d8a2c94b72ad417d8a20945f28bc17c82ff14b528be51782fb158544e620b904ca26f18e430b50938c6e424a89ac4f70cd5235e18188d6942311a42ad8389142144be354912d89ee148a895caad0b2e253a894c2f911ad449e17d8abca243191c23e511f8c8e20ea881d1031585447631a84fe91730bfc45c48c9916a0bec464511b896a416a88ac2ff118539e61ac8e78a22712142478d06a22314fc2e385a4a2170bf48854a4f85fe293a45fc2ff117d443e17f8a54a21b181c269510b86062862883c051014144160289100a207171c55d510181aa0282466c8cd05fa2aba87dc5b70bd5345669c84811a2943e61b39050a15742ac59a50f786a60f8a87ac48919c91ece18082f30f651ebe3d782f70ffd43ce27483f507ba10ec21c903aa1df165c2bf89fa9093212418091e4a1cf0bdc46550e1820600ba841c4f909852446488908285d7020c1ee8463069a0baa67ec4f719f9214687088509253188449450e185f20bcc5c950dd85e62e9286bc1cd10692cfe3d48b3ea1ab036c03850cd85e22a8a865ca9f05e22ada863c2f317a5430e1798ba697530bcc5d450c185f20bcc5cd4bef85e62fba85eca9d05e22ad285dc1c50685317617c8c5c882b105405f50b9888200ba85bc62d061e19b2858c1b7017d42be1ad903a91a70bdc46947638d321d8a84dd03b06b6426a0f6c1ed03be156a856c37d1c7d42ae1878a8aa1530d7471f50a78b222b4284dc34d0955425e06f842c92230c0417c8910a107237c17e8ac0a063420c818509385ca0f52845c6290b8219aa7a5c0e1056535be6b78f4aa1070c0417c8912a0ff13d427b8cd0a0eb12242498c78a0d7110c30b50658976416a82ac28b0d99411e0108208a08b0a9413b5033a0660bcc17c8b96a0672a641788ab098770bc4555479f8f3e192a43bcc3b10ed2d563128b54a063238417e8ac2a05737f46f886691c01406e35f876c9ea712342478cac90db23a443643c582660f140974f4b91b63cd617e8abc9cfb0bcc5ef4e6d954e0bdc46e4e5d8c6a1362707c0eb0219323e246848f0902323a6dbc19b03a523d66db830105e623d26dbca9f05ee235261dc301187523a617c830105e623a26b7c2f90602243a699caa105ee235a436c91f10d92f3624784811605247e17e82f1118d239e1738f1890f312342478ad490ef2a9417b88da90db232417b8a9290a32ab41788a949093232c17b8a948e5f032439743db881a0f6a41ac4e71cd9208e32f8e0e903f017c6b7481b819206c209ec2870279205e06e901a9013039c7a5403d807a3cd22f6c5bb0bd91fde0c98e7c8fe7187472e47ed81aa2f323f3c5731a65051607481448fc700ec43646d385061b4a2e8c0cd0ba10f7e20683de8da300cc36847b589c61ed2267c1a3099d1f4e01d8f528ea7067c3a9477b81a2))) (q (ReplayFast.packedGroup 6 0x1b0c89f4a65a13a106a517c083252919ae3618a2f0d8616ac4a291511e12150484f8377071247fc10181dd14ca48fc2db83a106ba190c3354a65a13e0fd48a84945928a1b0c17d8b92928b2514532926a9cb3196472c52af8d8628ba72cd2711cb1106e1258073083608aa956c17f023a060293bd27714654aae17c8a16a5530bcc5cc52a781720ab2952c3e30a862f3a895c2f905e20bec50b4b93a2562e4a72cc43f1cb148fe91f83a0a38319948e0817ea54702bc26a52a18d862d1284fc5ab213d4a4e27584ed252616ac941909fa2a2427c78441c3809a070a94dd075091e124465085811365292617d82f114914a4e27384ed252124f62d5855a8d872d3c2d5861b2526139c0e6924702fe060c361893d12814a4e5a785ab25264a6c153928904e64a7e0ff8254a53716ac27581c50d8524ee862893b04ba091a361c61b0cca182c94b86c308c94a4e5a785ab0c364a4c94d8665253e0a9c875529f838a1b0e0bf8183219e1b0a94dc1c5253547fe30981e123fd4a6e94d82a706863b8c27682df21f60caa94ec1a121294a6e27692930b564a6c0828203005a15141c784aaa53713842769293169e05ec47d909521f702ec21348fb805223ea336c62120f21e3467390fb0cd94a6602c84aaa5272d3c2d5861b252619943058465038a4a5e0bf818300fe433c075893d00ae01cc94ac34d005d49fe93f8bb309222f2a93fc48f24fd28f617f8a3ca5274a4c2d58f090bb94a4e27685ab0bd64a460708426a51f2c3c1798beca51b003c358528b81ca0442944c2a704ed4a1e06481aea50b0de41d052838bba17aa20dd0c508352ad655a8b1aa19f00b401490cf1877300c0394ba997520be461d46a3a0121a8a7becf7d1ff608c47f5484b89ce491c18482a110960b9a937c659248d48b61118c56827305b40b781389d73186c6714b93974215fc5c94b5398260c1c5c84b4f96a645445a783a2974713845d14ce38cb23ae25d1c44702a20f8c26b48c9a45a23246714b4f96a616ac5a7484b8c06212c8678b9b9b160b725cbc14f09a52ac655882f3172e2e4c5ce8b9b174647445ca526b928a24e2532c58114c942360bc817702712d4e029807d0b564234784926f09ce1c1404a81ff16a60de401780bf0376040c9354b5380a6027438f466b8c4241e43c68ce70cda0c1416e866b16a549be9378704a4bb19149388616974f49745d352738f2a1aa42934b538c42192c349878f0f1a13c48d98ce724e619b45a98a7d1832165c4cd466b8c42192c349878d09e2339c939866aa2570bcc89552818b460f6a933c2f513251bee93386fb12d52ade21c8ab6a4ff124c5d6527d95d20bcc5e54a7b81760ca24a2ca7b0b2e251293dc64720d542368468704928b15fc4a24a7b94f6160c4a4527994c2123c52e527785e62862938c2b924e11c16029870494ef29a453b848d14e128f61798a3ca4eb01cc3325273887e2ada936c515087249b2938c2bb005d2f8e1798be2a4cf0c3c189897ca11b186c2d5926704d64234937c095013a109a846d247211a17aa686c6211a1949b628a84e109ae053c28d46938c421a4a795c05f1e552e9e5d3831316b541fe78586649a0713dc6814cd3a0fe334a935c14d02f949a61c785430ab5499e029809d24cd440e8818abca4cf16ac30d855b0c16150c3c3838ea4cb108405f5263829a03fc0db817a9687191c22182bb0c2d19ae3368b430cd5492e2759009005e040c2314cbd997a0bc417c894c997b492c4a74c27977a0bcc56a4ad78afe254250acad7142a32f42c18d5095af309c17c8ad70b2e259a930c183030206dc84a50c792ca306e17c89a6968b306c17c8878968742dc1858b4509ea2d0a7d8d0c715e533a60db81a698af191c16c4c3d9efa1b947d84c1b9836309461e848d18ad306e6748491091e306a613cc7118ca15fc6134cd399a613e466d525f857a0d42861d0c305f20bc455450c3a1862b025a9cb9706262d4a92ec30f06162d325d4cba91585496e2738716a4b303b4077861696ef18845bb5257a1ba164c92541c3838601c292ac1c32161494e0ce8328a49349247f182351ef11fd627687f4a3eb42540bd463b8c76484255bc4e109a12ad61798bf495632adc5568ab5155e2ac427a91f4906b06ec05f809510694946185894c9a37188c68d524f85e63042926c2f31325492e179897ca49308cc11e8f70a48f139c3325245812a0a941395243888a0f8a920c3f90cc948fe321856ea47b0d2c1d2523b8a7a169291cc5751a9d48de2c5858d0b0a26ea680c4330862340263bc36718ed48d62838e60a46712e418a52318f4a42da691cd2314f92dde315862d16ed27b62c789eca45f18dc88d4c7786ca31da916c433086a3362915c4eb08c548a62448cd4a44f0aac1a2522588760e82910c6430c2e3ece2a38fb293f316344fc4fb58c863ed23cfc6210f3d24a68cf89290f4929d69108a74a4470ad431686be941b10cc506522185fe2c3a90fc5d31cc21d042f5521d8d5a1a8290cc5730b1a27d2506c627141917de31982b50bed485e1559187a30e02fa691c7631a45420e1e99082927f07dc49f5215856a18cc35f50f9890243e28b4c4ed22d1484e1728dc4a4230b8c1ea520f820e12cc231518589ea46122d3c53d0b4d483617c8c6294af0be417f8a56a41716244cb520986f64622903ce792075) (q (ReplayFast.packedGroup 6 0x5a46d052c982ce05846d252c5874200840384571a5924b145008a130ae22822966ca0112ca07e44a452cb83e607d459252c9a5924b2c4ff857913f54b2e2b98585140d4b262c0858d0b26350a963c04b22f14b169628d4b0afa3512962c5770b12353a961c58f1a954ad601b92b4a58308f403552bf806e019295ec2311f994aee113822305a207a295cc02707211aae16f86aaa3cb03a408848cba3ca232a8ccc3f523314ade2718792a2db06248b65181a3020a7295ac23700c54ace0708428a5630ed488c52af80660192956c0bb08514aae2568130a52b007494a52a185e6291294ac02b0721497e016802b24bd4a4e0258209040649de2d984aaa4eb079411052739a6e33b42478d44a4df0d4c1d4526d8ace3a54373867d0b3549ae2d78270a4d3136c28184d29253032c76d80668e9f122449444fd8cb2138438b414789fa051c878874ea39b016451743ed89020fb48e69050a0f3121483c524b8336055291fc349008a006219dc19d0675002e02d800aa43f065c236928aa41f039c0c381468ec30ebc1f58760903714840c6881aa3f3063c088488b8fa6222c0ac4fb789ba3eda8dac37f0b6638fa8cdc69b00c9463e9398f2e92d313ac4b4511189d6041c888516d819206bc8ad8064a2570dfc778510b856e0c1c16350e38b5e0a9c2f55079a0f22e3c3c750e18c260b72869c5ab215f0dfc71f509f9b1e095283fc56b04451b6e0d486da8feb02743fa507389d6483a48fc6572341031e17c891e807b031c01e47e3818a1f8a280c4db0a0128562d98a1497ef13745fb506b8cb2082c8258072841b0a2c106468980ba1a22822c18925153f36371869b00c6001c10b4d7b80ee35ea7e5c41707c50a9615280be8a8f151c1d04fb5905615727bec5ab1e63487c2de4f2580ae0e3a71bc6571e1d378e2568fcc9a3713641a08d5f067d340e19080be899312b42644c71894a04d2627c4f520e530f604a9044979f01f40418408972b49c493d4b53a406053407a40cf819e028a5a7c54306f212aa564d26908d12ad6871807294b743c434b46a3839a20ca0f5c1a50651070e0e18b4f03d61a8c1c28a5b03fe08043fa808309d63bc4308854321c20f5a532c439087a4252351c1c3169e299452d81ff03d638dc10084eb0d4529960f584eb03862d3c2d5861b06f229949238659252e46d41f0c3e100e529960e181eb1c6e16ac5a784eb06f228541c5802f02061b740c14a158a8a07fc2ad41ed83da09520f5c1c3169e16ac0f58f0903fe29ec0f59151142a0ddc0e18b4f0c362994276875b252e46d40394a65810616ac78481ff040200bc931894a942b07ac2d5915103863c24100871e93d7457c6818ab492772d4c63846c3833a05ea0f5c1c304ae2d3c2d5893b09da07ac361820103fe299413980811b4e2b243fa8417097a2e3450a8ef10a8627ac8574ac99276105c2d5893b213a07ac276861b1591299649d84ed0b56186c53281c3169e24ec36181eb09da16ac30d8b95038e4a5c9234b9585da13b4564c4bd171a3c9255bcbb115630bcc56446c389da16ac30d827714b60aa41c480710b8600a43328659252e0c2408e926083d724ec0f581c303fe2d3c2d58a7b127613b42d5861b0d862996255860b0eb51b0e5a786c3038624ec0f5861b0b5608041bb8d8b05da13b479882e7255a299403f927083d713b40e186c3169e16ac30d827504ee296c6d382a9071201c42e181eb14ca3cc250ac15f030205fc956811b1efa30f249dcb4f0b56186c49d8a15038e491c419817f0cb203fc94e8aafa09a01ca50acb4f038624ec5ca8a1503fe16ac30d84bd171a2abc13982ed1e492abe8eb8a7a942b24ec5a785ab0c3628540e384a10a6e14248e04a15969e1b0c0e1893b172a07fc10082570b56057c5e784ab0c2618142a1825504e60bb46c58a6505b20c9c5578a151bc62e8c0174a15942a2adc5584a6585ce29949564bcf969e070c49d85ab172a07fc30d8555179e095413982ed1b1641fa49dc4e703862d3c2d58c4f03fe29ec49d81c2989f070c5a78b958b56170c2a2893c956f0be4178830f15012abe7d78fe51ef608d43724a7b84aa09ca532d1bf1e9d296e2d5827508ca151412a4a4f8c8e47e249dc2a9084d19ae7e58d1a8b87095413a41c38d8644fc2e1866b08fe4a4c5a785ab0c3624ec92381c30c1a31a2526c581183d24ee33586c3225624ea4a2c2f1142d24ee4288491149d14062808c4e8b871b0c949866b0b8611fc5a2838522d9170e2e1893b0cd611fc0838bc492774a8433545c38d8619ac2e1918f1689212e03881308b871b0c3359293169e2d142e1838b06f201fc23f924b005242540cd81070305070e306929708c6070c08e83088cd716ac4258f0922a2016430d866b25262d3c1018025248e06ec94b484b8cd6105c30d85ab0cd649bc42541b3849624ec0d9484ba09a186c2d5866b25261b0c92389450c1e01cc47d884b14f609424a2c5ab0c36491c305846514b62994923466ba55e19ac36185ab0c3625148a88f0906ba0e141c588fb23fe080c012919b149a196421c8ab71f6a49b2526d13f149a0bec83c878d19ce4aac18582f32102288c27a8a20949b41e43c78a4d24ed25163618945227d296e8699274949b2abc8858a4d05fe296a557c6b3172a1acc17983ed155d2e561f68b949727190c835466b8cd6) (ReplayFast.packedGroup 6 0x1d0c3d5810d1c0e205442c82f905fe21943f887970fad1eae70f852d102a041c99447438a5a2164011801b0e861eac0868e1f0fad1eae3a1852d035203dc041807f038e05d40e28107263637e46eb84d709e210bc3d5885910a606a443485930faa1eb45aa88828f5b1eb417c88608f5b41b422847ab901a204469688188e8714b43d58175038a1d0c719880110091d0e04185af0e86382c6ff8ab517091eae29680230036043470f87ba8a5b1eac3fe87cb0a5a1ee443d87b106021eb23d8c7e50f611ee605e80b90f2e21ec0e9452d8f96209442c808300fe07440e3850109b6135429688470f7221543d847b98036387c013839505f22184433886310be1ee41b3848501f23f0a423c07f0106135c2ff8659108d21a617c8869038a22323e5c7cb10f701f403f8be690a7214c242848f1111214e440848911051f2e6df83010f95209670f8859010601fc47684df085e10fc26a84f1104a214c43d8bcf08220df44428f9f1d6222542c288929f3f335c2c2911290f716d43f4485380fe020c26f855f09a9209603f808311da10fc013841307411ff640a9329102a1ff498c47bb8f760c0440a47ab80fa01fc0bd87ab104a1ec417e885290ab0bf44024825904a0c0403e807f02f64caa412c07d00fe05ec17c83010f711146218848508a11eae03e807f02f61eac44688248f57216403e807f02f6164c3d547f986fe477a044c7f910aa022443d48878b6240b2442c859110e16144424853900a1e5c3f2c3030fc90226041807d010201fc0448fad1f3e0f4c09f88528dbf01f403f86dea6571e5c3d6c2ff0f594ca618087ba97f70dfc5fd87b4a64302e4215902d89d20e145e7488d86021efa3ebc88d0b261f5a6d7c37f20591f2e42c88250b261f2a3a1c07d01021d0a44cc20323b11f666d787d90b2622626d7cdaf10b34c8442c53278bae13fa732c3d31cca130a992c61b0cae02e48a885ab0bd60ed421383ff0eb54a8e32c80bd010601fc95153238172109a758cbcf06ba3ac2990c02726420e8c0a183a8a643009c98f83a120c318dc8304fbf846a08f47df47ab8f960c043d5531f8c6e419298ec07d0046006c03f810d023a05fa400c2f110014c6e40a931985f2219298bc0270ba61ba420e83a0a02716d480952d1844215ba2d0c0330b424b4433e869e9c1701f40408e0a9fab08d411e823b1fa931ee2d88c7b06fa2f3a98ad09d252521ae41482f910d54c4e7c2854f1f2122760b181b090ab1fe444e824310a928462d88a10a62300b401582bca61f16bc38b5215886a0f4c90a876d0b494c36275891ea61716cc5c2530984ea034c0504c398a1a1c3a537c2f905fe30e41538a6ea39f473c2e45301a6022bca983c7970fd14c16072819702214c0e0ee907ea6030d9c571421983ae08b410c52ff99e607dc4e952fd85e62d3297dc0c900c94be630d861d139233540fb8ae6a5ef186c025820903be081432f908f05da09ca97ac61b0c3a33944e581f715d1461e1529186a5e7073429b52f183ae4bbe13d82169ea744f43e943fd87fa0e5273ec0d508062392689c1952515341e33081bf0a1214da67bc6190c3a321456a80f9123133b633081bf034a14da64fc9b3017d07e630c861d10f2186c53b81f919e63d4c69c4c8b8c36186430e8c9f1ea631f2603c04d0e05277e30d861d0e051e6e92a80bf03461e6a4d9c5f90bfe067c23e49af8c3218744d7844d19da26ca4d7c61b0c3221d46038c8b13c2276c248848f0b0a26bc4ec841d13bd322e64586191cfa2c0a645c61b0922123c2c9858d1a0e322c20e8d12980f186430e89b3a5de336243ac47f19da21d46038491091e26cc676861b18ba33dc07c895d073a15cc4af4cf78c3622ac2b9839d115931764a880f9115126ce07b86610c3626cc0e38183213204c24d9c9b313e60e7490c4c0790ea11fc67680f70c3618644b28a0101f222c46038571141215d44de92f10c321f7c9324c078c3211fc676896501f222c407b839d137a12344fb81c719ed21d623f8c5d19da15dc2c6858f10ea0e7460352f1836e4bca603c619165b2cb41798c0690eb03dc30c8ad510ea03e448c925519ef19849784c5d99da03dc30d86190c3a31741d58491091a0ecc7de8b251a72352c07c8925038e20cc8478417071a361262ecced01ee186c30c8cf7164a32b407c892508fe186430d8b2525e6071462e52f3877a04c267bc47f19da03dc330861b0c3a123c67b8c9f122a071c978c183211e04c267bc581073a186c30c861d24e610742b84ced8c36186430e92f119ee33cc2c0859719d933de30c861d0aee16342c78cf7073a3212978c61b0c3218744e689d30b1615cc4d6839d139d33b630d861d18fa0e7467652ef8c36187466a858d13914bb632282dc8f0f18743c344cd88ea0c321acc359099a40ea38dc01f0e354bae1678728a5d316cc85052e78b6609da972c5b30ab54b8e274838507b92e565ca802ea5c318fc28984d88837196c138841aa5bf07744605181a56a08dc8c04ef98c3a196477c52dd895a1182067c047019d4b6e61d834d00e529ce21b8a729c87390c271849725b3015c1ee5059a0a210c482c4e2b886a38aa96bc5b108d14b5627583d6a05b10dc81652d38102428a3cdc66102f9086e143821a867b0cf43cd4eef80720d241f58eef25a3030c03352cf9a061362964d2c91c72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c360c2870d048a1abc0878e351c42083471848658046252a42fc08b257d029e16180b1014e06543b78f29059e3b2a3f8c61911cd1dc64d781f18c3218740f8877109021224579477183e218643f892f483e3186c30c81f125ea121469c81f713ed07c630d86190c3a120424492fe80330aa40f880188b3312144ed435f9a3216344ee41f1803a437a00cc2a70552007430d901f01c600ac014861d0bbe35b441b82c31ac2179c0458d950ee235a40c4810f0d8e42cc33a8019083a104c1ca8d850a9e07c41118d710ace08bc74a41f18c3618742b1859907760e746c6911321ea4be200cc0e3054e0aa400e88371ac20b0c04587711ad20624087903f00ba186c80f8d6d0056008c30e83931b0a01142a78acd18fa26d443881f1003248fc1af8d8918e60c343a883fb10ab21546ac4771906e186c80f8d6d003a00ac30e8771072636142a79156908f0be45664771804617e43008d6724aa0b5c08e8770906f18641738d7c8fe3121458d47718c0217fc33f819b01e919fe20e81d28b9317e430082dc87cf31744d643178c36187413a88232285023e6d38d8b04e9022e04783ab0bfa17e430c82a70bce022c1738f1113be408c00f92d08117022441b808f0756186c30c85e70ea2022c133826b104a211c7708ea31b0a3cf4186823b1e66168c4fe858b141d022e2f38837011e0eac2fe85f90b5e022c6c289df10be408a045c0890ea20b0c04783ab0116446418683a11b823ccc1f383171045022e1d98185058620dc04783ab0552095c23587710116045a1f3c3b301121d4441b808f07560aa412b81a10ee2022c2e485c51ca90c5e13283b30bce023c1d585fd0bf20aa412b83171e7a408c8ed856e862f17e42ac8033018601d402d80890ea20614161861b0c3a103443286cd07ce0c5c1f492010cfe0e342138f371d463c8c295823b1e72083433487f090cb0a2c14491db1d7d023e1d8808e90c7103c36b408f8c320a9c04782e7106e35f2047c2c301120eac41b85e70ea2218c04783a1005a095441148639b2a186c30c826704d635d46b6854f10c236242d189fd0b2e3522430c3fb21ed211e0c2846b104a423c13582670552095c7708ea31b0a01e411d85e707663cf479b828508ea1dc479c808b2516103c6fa86d7023e39ea411c02d0042208a2e4c0330186061430d861d071a0d2c4ef83e90742016402b85c908d61a9494591531bba08ec0314771817a17f42fc8e2d1c4a1dc42f3902313be209427f856f003e016402b8221108e3742045d03f0d360ecc1d586190c3a0a9c12b808b10c209ac4128ea31e6e00dc11d886300c612f406481bf1cf5218e12b83ab0c320a9c431808b0586218417388251e21218e81f869b0d8e19dc04886c10ca20eac15382570766022c430826704d620947708ea31e6e00dc0ec823b0bce11d403181fd1e7a3ce40648575041a39ec0ce8f22811740fc34d86c1227a186406180330116018c0af8597122121862fe85f90b5e370481189df0bce217e2b7805910b3476c13a408f830a11ac41b8859022e023c1d88d5890b30ec46b0408f807e0d7441b83ab0c36187415482570d8244f442a808f06c20d8c5378aea811f023c2e480c51ad206fc21348558d8244f405e86610b5e095c1f48409011e17241a980c51ad222840cd8d76908f0b0c0c286190c3a214c88c84bd1b8238940df884690a717e430084a108ea109c1f488531ac604ac16b485381ee0b0c09782cf10a636a46ac8dcd1b3a36946e48dbd0476103c14586690fc21b5a429c03b10a6222c0b48d611c1a08ec37248539d1635a47438e7700b6030c2079054906f0eac2fe85f9055216bc12b92f7211e01c402482750042013441b8dc11bea179c1d183a10ade21d471292751e6e0b0c0948847912239ea41bc25707560aa42d7908f25ee09d41d680710042006c024908f0bfa17e42f3875107460e840c2856f24ea0b0c0498dc71bf626cc71688911d05024e0388021074211ac018801d0092423c33085f90c0204b409484a105ae060c2138d6b07d237b496488370d4a024c6dc4837a22e4a2c70e482580a6277a2e7c2850b9d206640c8235045e3da240ccfd704763dc240ac4b920b520460df8536901b20347ad82331eb1203611a823d1f51132e0d184cb21b520167648ecc900347fc10247fd81aa101421347f1940615d44df47e5845e08d47b647dd86263b4a3edc519254602fa3ecceb51f7e08cc7ae47d78fb23f543eb87d91faa3d9a3ecc239047608bc7b747d784663d923eac2fd05e223aa3e8cc1f05f22b3a39bc73714f91f2e06c87bf809a01c23ddc01b004a2262044c0890f7320dc04482f105e620123d8d3170f61022698380888f63174c99247ad886e449a3d5c3b509551d0e2d78daa811321643ec87e9011216cc296c0b900fa0204159827281131eac2d980890a5a1d0c3d683b71c7d1eb630d85b31c7e1aac3d884bf017a020c011801b004a01fc1dc839d0f7241fc813851d0d8a1eb23dcc0230b6601f404082730d56186c041801b1e161eb23d8c023003638ec1dc87ad826a04dc471810c8e8721643ed87dd0b02226a044c7ad0e86022442c85930036009410187db0ff21f42044c743110e14b4439837f231202243df47ad8b661eac5fd93208f5721643a188730b261f423a1c8590b2e16443ee452d80fa008c00d807f0a5a) (ReplayFast.packedGroup 6 0x153c788420f811601a20b3ce451c2a39ac06486ee80eb022c2d7801703de09d400c861d05520a9c12b8167041e0c5c086805707be030c36892af0d2a01d46b585cf02c613ec73d45cf89f6395203ac0c300b6179c03a84fb8c3608ec2a784cf933e0b5617c895c80eb01d47918f3d1cf6062c14581630d62395420782d51e710f7e30d8dc10476153c4cf833b85fa22aa18bc0370cc218640af817f0da2369406480650d2a1a6c1228673062e36f40c581b11b72147c17381250586371c6ce81f1022d0c5e04081a10ea1083e08e85ef0bf2180416b92751c3a36e47868ebb01860b148d541678116005c02d80190bf20aa4153825702ce36642f3807501861b449578e0102be1a5411d820f1bb21d4c27f8dfd081e0c5c6ea81930d620a2c19d8df0862f17e43a984ff1ad636dc815841d137d083e0af807502c637546b58df103160a2c3588909081e37dc2678dfc82cf022c2d7801703de09d4030866105520a9c12b8167041e060c09883bb07cd083e153861905ce02043a8819d23b617220b3cdb90da2057c0b4816707ce39cc726819b0cfd005e107870d04ca208c30d861d0b5e005c18b805908260e52188c0c31ba5005e30d870d1bfe083c188808b002e0f7c2f38dcd081e22846e443df8116005c05582a706221c3410782651046095c6e986d107d2057c1f185e70ea60f7c7a4840f1e890f7e20683eb1e79005e107870d04ca208c30d8dff062219842ff801707be370c81d87510336067c26943df8bce37341328db10c3637fc2d187511b9a19842fc85ff033606740cf8da109a615646de8dc90cd21304698401784ae030c6e9820f0e1a099430d8dff00b6005c6d88dc10bce01e401c8dcd050a019434a86b1030a1d4200bc3e9041e1c3413288230622006415482a704ae177c1f1886107d63b842f38f3d0b460a14019807500b60194368869502be45c435686af0d621d4c12485cf1e72005c27d83de90c300cc03a805b0c3a3b942f38f49050a0194368869502be1ac469781851bee074c20e83e68e1b083c188805b05520a9c2d7825704ea36a403a80c30066022c03286d10d2a057c2f387531d5e3aac2078e0d032e1ac414585ef1d3d1b36027810c87cf186c30e8cf7122a16341f343db80a6186c30e83da841f09ac1338e9300fa0c4433085ff0bce3abc3a888611142359c0cd8ea509a23aac74f820f1c790c4615383110192030c731901d1b490ff602b810c87b70d341fe431180b60a9c12b85e701160c441ed8e631cf63a2c80e8265007236944118e6b0d9a3a0c1dd80390e1a0fa46e746cd8bce3a2c1428da51cf6022c30c861d054e1b34386841716891c361f18e7f07d6168c63a46cd8bce3a2c12b841307c6175473f8185081a0fac36643db8622022c2f385fd0bf20a9c2d782570bbe1c342b1856f0baa0f6c1dd88651d4640740ee885b1b82015436881691be921960c2805b00722194133826b1d263abc14288611d4a3c1403248658072018443281dd10b601540984865830a095c75482751b5249d403286d105861a540b182451c7a0b547068eab08da045a1edc61b10ca0e84016802104123a8c12a83da90cb061412b846b10ca40740ee877f10b60b0c018805500ca1a5412281171c4a486c34a8697048a44f408b8dd10fc63672432c46b030a3a8c1ed92750586383408b88bd24350f6e757861b0c3a09d4749828510c23a941a485a3195232041b383da8e1b016c3868d8b0446369c01681d51d260e8c2f38eaf050a01e412b841307c6175475281850b4610348b9470d8622022c2f382a70e1a407413288230746179c04583110e1a0994153901d1046177c20983e30baa061430c88651e7a3b446e68f49046a3bbc1f5885f0ae6271a432c86510be08d47618dad1d663b1c142834907d64a02432c05b0ace36b47598ec7255e0a14782485f92be0bcc4c6470d8c3618747578e8f1d46159c11a89fb136e273c209836713890c4630d861d06220ed41c646eb851208d46ed45d58c360aa42d7894b1bbe01f47014311811616bc12b83e90826100c18b82651ba636a200cc61b0c320aa4153801d01c6407c00c870d01d61754173811d01fe0b0c1888e0d1c7a398c0c785c5019240fc34d808b255e367c6d48ea308060282188c02b003a186c30e8311003200dc15386190baa0b9c161870d01fe0474075861b203e0074154885f0dd608ec432485f8192030c6d280a10826217a375c6190032186c30e86eb10f6107411d854f139a280424789f290f7186c6d146eb854e18642ea82e705861c3409280eb0032396c0458e2d0dd64afa432ce550dde389242fc61b1cc6368c73d45d590ca1c3470e80eb1c9a186c80f8e9b0032008c01486610bfe21d40d28d6709a639cc064887b1e22217c2ea869503ae091475d8c670b8921ee015801d0c361874188c31108260e4a2eac019004600a4386861b203e3a6c0758e4d10ea359c73980c900ee00dc02d80e310be1a542ea834920963c5243ace1d0bf2180416b8f0d04423aec11681d702791c3600c80610c36407c07186010c3217fc1538865030a03d40cd812f05ce0b0c3868ddd1c1a398c01a810f10e70324438d03f0d3621a604580648e1b00a443286010bfe03d40d085f9054e186400c8061033604bc17382dd0446158c16181a301c600dc2f3808b0e1a1a54433c23b00d1)) (q (ReplayFast.packedGroup 6 0x3e247c28f8b04de096411c8942877f0efc0ec83a088f71dfc7c24249850a092437985cc88f30b3c7c644778b8a3e02239c0791e410f9e0938f8c87bf3e541edc12d1f190cbe2b386eb062f000c008877c85b70cbc7bf42bf83123dfa14cc67106550a0e04a8182845b16b47254019803215ac0a283230bb9086649382f71801083e03a82f505f62a4a0fecb8b18be0c1c60041f183e22d5c1898b9e83e30c3c1858b4683b311dc239861682b311e423d81e8828b15ac1134093974e24ea045cd7906663602043c4e1172d01d617c82ff05e628ca020cc35185238ac61940198ad607f497085dc802f005c00c80411ad201d408e812b1aba36346b089af08da021c6c84075802e35f4020c0190c320a9c03a82e71ce6010409487f080830a9c30c807505ce00647398e1d008237b44d7846d1e3a021e0cf85d480eb010400c8075024e04b46ec822d1d0501d600c8e730bf2180416b819d0ba9010600c8121023639ca00cc01705520a9c00c82c3106e029c153801700320b0c41b861905ce06a43308ded0082060c04583bd07cd0106153861900320b0c1738ded002e20dc135908f1d3610743b883c70fe1006604585e7003201d40d480170c3617e430082a9054e095c1dd85d5017a06140208559010e024c87e89df106e36546b68d811b0a0b5c2a78125195e357433483e70f363642049c5f90ab20eec3008257003e008411083a105ae04b409284a11aba109c1f3809d10a5021e128901d041e35846ac805511223572020c5d5030a0eec00b82a9054e095c020801f04420b3c04983bb00420e842358031030a005c1548d61025e128408b804f00ae21542134041a1fa20dc1678d7c803306a400c8041228a04ca020c1a9026d006603a81a9002e006430d8619054e0b9c16780411ac204c46c092df1ada021c30e825704ce1b346ba816f03b207c46b240878b5e2162020c2a70c320b9c03a85fd0b5e04840208dfb213a022c6fa8089010e023c10f83bd0ea208649498d071bba153c645404182421864153807505ce0b3c12b822d1c5a0514794805d01ca0564133826b211e1b047748ea9226601e40ec82830492010432683470bce104c1f18f510b463d02116c9af08d6086680a802121f9083e30d829883fb41fc0fdc56b016300b41d44075802e095c03a8d711d7604846f08e11112242646d6407580ea005c33085f90c02186430e82a704ae02c417382dd03f635846ac88911aba4c740928d8d0bfa17e42ff85e70ea21d042b78d9519da44846c8856708da148468441fb8bf217f415485e7077a15bc0b3c07100420e8a0a2cdc71c5a22446fd40b1802e17e430082a9054e095c16c88371b7238744488ded014f012486f4075802e17e430082a700ea0b6484c883680eb1804135826700fa005c2fc8619054e0b9c16e80750ea2068484c8d611aea359411782da80eb42646b64017814e032415f82a70c320b9c0a282cf058601d41338017006e006412b808b257e1a5434b824521da19440b3876f043202c4116856303ae172c0fe8e15022e153c23587111dc1059e30e8e1102b217146f08e4102de1b32053c2bf054e18641738145059e029c161807504ce005c01b8e6b1cce08b42e590ed0d2a083a0a2c0a7054e186415f82e70586005c01b8145024a059c73b8dd91c120654072810f207e1a6c045886682cf059c0fd8e210506062c064801703b201e403a803704ae022c95f823b0d2a1a5c00591710ca21b4c0fe85d51c0a153c0d18e251c620f6c2058e2883f7032400b816703b20afc0a28125006e095c18b8df10506022c95f823b0d2a1a5c8b88651128e0bcc0fd43178192005c1538619057e0b9c161803710e205620b3c2a70c320afc1738145024a029c161807504ce005c01b8e151bca39ac4398158828b029c1538619057e0b9c161807504ce005c01b80610032187409886cd02de051411d8166828b01d40308619054e0afc053801705ce04c430e80190d9a05bc161825703b20c5c0648144862f39dc70481f11c71051603a80610c320a9c15f80a7002e0b9c098861d00321b340b782c3006e05147108e5104761bba0a2c01703b201d40308619054e0afc05381310c3a0064366816f05ce0b0c12b81451c5a396c0f8c3170b89051600b81d900ea018405381310c3a0064366816f006e095c0a28e050da61bb48a98868828b062c03a8061014e04c430e80190d9a057c00b8037028a08ec39741458316005c1538619057e0b9c16180370a3e07c44388116814f01d403e82a9014e06fc05f40a7857e1864153812b023a0b9c161807504ce005c1548257014e37ec6f28dd103e207641ef815f02da37542e281450d8e0bbc8598df1059e1e246f043df902e36dc0c2819d1baa045c6f883178d8244cc36940a7857e1864153812b05ce0b0c03a8267002e00dc02d82a904ae1dc47748e2d00f2076407280a7021e1b04899864d062e205c6db819d1cb61b4c7944317868e186c30e8099013a0e5479b834921ee3d0215fc075057e01f415490b10c3a006403a82bf062e37b400b806105520a9c09a85350116074c6db83e7033a39342098875003e028218bc1730d990afe00b823b1ce6032400b807504ce3b640ec80370552095c03186970ca207f40fd83df062e057c15f816f1c9a061c17c8190857f0afc6f643df8a9e100c788431791ca) (q (ReplayFast.packedGroup 6 0x2d47ab80bb213a01c40eb80210289075e05a8f57027a3e2c0a582ed0cfa3e4498983ad0b36177c079414b816a0ef47ab413d816a3d5c1de813c828b158c80c413d81223e1c13d8233016a3d5c0c280bb00e209440108f8503ae405480c846b1efe158c369821681e702d47ab80bb00e2008400e8251213a4c4c7c880bd085a4ab450889b513fe0eb47de84b91f2902d60488f87046a02d40648f83033606747bf8f811f1e0b14079813d0d8e40fc00390b30d3605142b1821a816f22f403540b585b60a147c9807b01223e1c11a82ad1f2e02d40c284fb1f3202dc90d918d00c63e447c280072046158c35c8ea10502172a05bc07b01223e1c02f818501761a5434d9153016e35cc339881f04f63e3c7c5819d0342179c7c18f7f1f0210b45ee84c10a3e052c17881b485b70a147c9807b01223e1c11a82ad1f2e02d41d583bb1f2a01ac34a9153048a207c7c781a11efe3e042368bdd23f10a160488f87046a02d40c282db07560ed47c8806b00721a5c34e86530cea0cbc7cc8285050209ec7c48f8b063220aa142c0911f0e017c0c290b500ee3e040d08284865f08d4144832e86330e742b183b51f220eec7ca83ab21ee0fa420890ad04aa077c989859d22260dba16dc35301223e1c11a8d9b1b322fa418690410ac646647c880390762019c34a90ed1e2e3e24825843f213d02d60488f87046a02ec05582ad1f2e102c7c98353016a0eac1d88f9107ea43ec7e58428816b02ac05a869500d50ab60488f87030a0694156428585b63e3a05ad0ed016a02447c382850ac63c5c10b8f8903aa0952142c245015602447c38185050a0ab67c78f011efd0a160ce81a1034a3e0c7bf8bdd1f2e1b3c205846b24de3e4a137c0cd01963e0c1f38f5683cf032c95a414580d20ec48118f9081e7066c23b8f7e8163179c7cc4091855a3dfc0798f9903ce3d5c05881450121045e23c8f8e81633dfc15681851eae024406480b11f2a0c6408b903f0d360ecc03540f3a0fe03cc0f3c3db077103ce0798f7f035202c409840f383ba07947c482ad01763e0c0cd819d1f023e3c7c682ef067a3e247c28f8b04de096449b40919f0606747c7819f1f2e066c7c080f30446088483f856305863e642e2840f05161b1c1e780910cee032c0f340f39f0606747c7819b1f020ab405e81e51f120bbc92a81bd114a0bf44be40b19eae0ab406482851f3241fc0ee8f85006e018c34a824501e606140d080b117ba0442142cf5701920ab40c2820d028a13340018005006e1a247c2827f050a172e7c591d71f1113361568145019206142668063001e365a266c05b055a061406481450dde42d47c0828b03423e3a18ccf9508da0c647cb43b99efe0ee416183e71f060ab40c28d9b1b3204cc16782cd05a23e3c2e5907f1f321bac1458f8b019a178419982a30df2445c2f7846b022d0ee62e58220855b133415683b8899b088400f80bb21be0ee2156c2ad043e1bac7c582391f0a012c104854126290ab605d8d8b0446089c7c282391f1a3e2c16f85cd05590ee67ab81851b36366418c823b047a3e5c7c28f8d1f161dfc16782cd05860b447bf8f8f01e63e0c0cd8d7f1f022f7413285c51f121b0417790f10fee052c7c984bf240d0c660d2819f1efe03cc7c1420d881e10347cb8f93077613320f3c20d1f15051616180bb044249d411381dd1f123e1403c8285028a0ee40f38f56828b0b0c11085cb01e73d5c0798f99028a08ec9818f84828b03cc7cc83190586051218cc0f31f323d5c064818506323e1401b86ef00c63e0434a81a3048a3e5c08b846b08da3e542b58776863303cc9818f98834f3d5c7c7833304fa03243bf8f852302095c12c824f1f1103ce7ab80c91f1e061438681a71f02068c7cb866901e63e2c2f0823d014a174416186f90efe454c95a8f8481e73d5c06481a71f02068c7cb840f0e1a061405e805b1b36366418c823b1f0a3e340ee877f1b160b0c16882cd0ad2185c07983511f22486c6cf928d0d290c667cb840f06320b0c3bf8f850b9f1b5c1acd27500f23e2218ccf8f1f2e19a420785b70192061487f80910cee08342b1855d1b161f8436b8f84814b0324199823d014a0c620d3c1a90276069c03b870d1eae366c6cc85cf005a07740ac8f85075208ec2b686d703d210341ac8f928b9f03a43868f57079e10347c985cf06a606140448f571b3636643bf82c31b3e3e4402c9023076a28bc938856924f60e821e7c0e900ee06141e7470d9eae02a4142828b04fe3e247c78f8b03ca06847bf8f8123ae173e7c280370476319c37744fb80b60a242b386b90d62001c79343bf811202fa1dcc19d034a3e0c4318f9683cf07940ee81e70a9200b400f8d9b1b320f9c03883bf0772119c98981330b9e1da427d40b18ad611ac058470981c23e2a379c27d0ddb1d447c546eb844643f47c682cf009a3e440968f95075a3e3c02591df2626036404482df00da0acc7d18c1d1e6232bc1858bb482cf0ef40b346e384f2096438491808da71b8c81f811702220b145ee8f8f00fe068405f46af9d2a09447c2467f8026085a328c15f02a9062e0c5827d0d61193613d82811f163cfc7c445ef8f0240522eac35320290d461a88af48063366c6cc92b500c63e1401881dd007200bc1a88f908b9f007c0f281dd21fa09ba2e6c1e503ba09bc06c87468b97036c00f90de89f7) (ReplayFast.packedGroup 6 0xa0e2828086850315342bd9238845b16bc116426f8a2a093e0d285bc84931f947ba823b1fb5086e7ec82351ed5085e2a091ec842b2fbc588420d859a087c39392db24f60d42105c5b504ed07961788bb083af0c7c3b241a78c0e185416b4141854e0cfa08ac5af0b6a10a2087c5d9041503c61e991c71c5503765948579166102ce14084728163038421640ad893a2d72055cbd905e62be2052c58d13b1024607f88ce80630bd454f401193f234ea007c1a10d85001e69487e71f7632e2001c1a700063e2a002cd6b04a6425427082828007000c13e8f8f04f23e2413f8f9904f63e1c23c900680070a1400380df000602c40078f931f063dfc7ab80111f0e001434a824521da04541868be908d6158c33f86ce801f3dfc058840d0816003a002cf8300223e1c7bf80b11eae069c1428f8b0182018c055833d000a3e4481191190ac611ac95e903f0d9d0046008847b01623d5c0d38f8b00220a140608091256a1a7434680311f1205043718f8e80631a7434681a71f16004414280c1200e3e642f0829f04ae093a008c00301663dfc14280c1017202c47ab82c300220a3c7c34011850a02c47ab80111f0a037c0708f831f1608dc8ed803080230a140ee80b1044615ac7cc820d0631003e7cc80a51f2d001e0588f57034e08f47c54003801e000c7c3800708f2043a003c1d700063e1c0788f7f050a03040588f5700b642d400280370d123e14161877e800700440078f7f050a03040588f57034e3e2c056832d00061a6c34e80dd0ce61a347c1829d03120c0c943400380220a1406080b11eae018c0eb8003000d037619c8f8c815b00440078f7f050a02b406e800683af0a147bf80dd8312086a003c1a71f1600447bf8285018202c47ab805b0d62448c85a8f2b0d2a45ac003846b00d6085c1d58dea815b3dfc14280c101623d5c03b80ad1f023ddc83d4011850a02e40eb400f9efe0a1406080b11eae3e3c0ca800f1d8a3e1a007cf7f01623d5c14280111f1603747c1800f0efe3e142e7810f81623d5c3bf823b1f09004600780b11eae004411b823103ca3e140ee8f8680230a1406080b11eae3dfc7c7819500223c047c34011801e02c47ab8011006e11ea008cf7f1f1e06540588f5700b60a140608011216902ae0588f570072043a008c00f1f1e3dfc03c800300223e240558f8503be0794087869521da07a43bf8f8683d30b1410a41e581623d5c11882211f0d043e14280c10162018c7ab40ab801e3dfc7c780b11eae08dc0558f87058a1f32055c359001f3dfc7c78195050a03040588f5701560b0c0f48f87049201e403d800f1f123e4c0f2826f1f2247347c280e11f16043c45e92b484df0a143848249001e3dfc0ca82c31efe3bf40588f570d2a213a124c2c31efe065414280c101623d5c02d86b122461b5488b8f7f032a0a140588f570156024406f80e11f063e2c2e283331f02194494341e99efe3e3c0ca8285018202c47628f56834f038414241678912123c619415988260f8a0a2c5a3049104661fa8428822f07a411140f381b6059a018c2bf05863e2c13780ab012211e47c78333022e3e3416882cd1efe00c40798d96822f3e3c7c4807f1f020bbc3e741158112024420a90f6814b022404887511f063d5c7c58091017e04547c38117034e029408c89210ad6176a08cc0911b36366408c851a822f3e0c7ab8115022e3e1a08cc56b02b2088a08bc0910ce211e4195411581221b2c79d82c305323e3a078c07923b63e22055c0f105863dfc08c8f87058a3e3c7c680ab0312063c7c18f8106722a1a055c1191f0e3dfc07882c51f1e0b0c0488f8d01561d747c540ab9efe02c47ab80ab022a158c08b80e3005609bc1188fcd207e044423583a107560c5c6ed4119855a03c2055c0ab1eae008c0488144815702ac07882c30052088408c40ab85b602ac05981150ac63dfc08b80e3005601ac1d583a108d6044481f8fcd1f0e15ac7cc820d05150b6e01580e301663dfc34a8245022211ac1d0806107760b6c18cc0df02610b6e0118091017d04567bf80e300560ea41d1846b077a3d5c08a80b30156044445e833c822b008c04886ed00560e8c1de8f571efe0244137832f0229046611a8f86822b00ac1d183ab075211ac7bf811701c6044459c903f0006466a078c01d063203c486a8f5681e30b6c7c5802b06320e84221846b07463dfc071811508ea3e5c0cb8119207e09bc2b18f7f022e366c6cc92bd1f0e052c2b580f11f323e042078d7a822b0b6c7c5826f00560c641d08f95022a40fc34d83b325810c661d58319207e1a6c1de8f5705b63e2c13792c0867b0ed490d8f9086333dfc0488319065f06247c180df077d04567bf80e308d6045218ccf7f01c6043a16dc02301221d42156c02918cd0a3e0eb907a85170ecc7ca428581220efa10dc0df1f05075e0488233046a3e2c37b8f56829715a42b68616828b036c05f4117828a00a4110814502963e64145811682970514014907e828b3e1c048864c827b191410f856e814b199c7c18189058602e47c580911f1a0b3c7c786f3014903ce0c480e3000a2f743288190816b0b147dc821a8163024406d83be812302447c380bb016a3d5c058822f051e3e12058c13d1f1602d47ab80911f0e02ec0a58145077a03cc35780b0828b02d47ab80bb028a008486f414b816a3d5c1ef86e70296)))) (q (q (ReplayFast.packedGroup 6 0x245c2c088a8903f160456b48179cfa09da284c50922411ff63f881308fef427409b47e18fc212aa3f8c02b004204323f3c133026e012408647e58fca16342cb8c1c8fcb45644cf47e192e2080423447cf942a47ba3e6caab120203e45ea47ada09e0ff2391c0c30e45065621b8c68816b065405a47a7860224120fecbf905e2316a0f8c1f103f91e4630486010f211e9673682f3060223f23cdc6090f23183c30a909e8f13189c3108b788c672ddc3198b908efb13cc078477793d634d23b8c101021200ba370c1870dc10c5e06f8d62850f00e418b41e9850e07a23b7c62b22691da630e87ac8ecb032c960475d83a24aaa2edc3bb0bb50a2e2fe828a821f195c08745298a521ff2107c257041d06ce87581b28eb3030c9574755854e49aa0b0c161241d1d3e24c8b6c8cd7192433547478b5e4a220e5c4dd03950a660b982988e5f10dc721470d81be02246b146db8c16180c32d83bd0ade195c32c8413209a10741ce8515059217ac55a821d063641ac8ed82470b460eec15086db04211c262d785c28df3161c4f6466b8c4219aa37bc2b922c51bce2c590ee86ab0d2c1aa83d68ddf321c64e84f719251bb61da84268dd7015483b46e1818a2272369c18f23c914060d08dde86a70eec82683530742140421346b98c0e3fca145c6050c26182c14546b5869643a2358c9d10b1a33ba357c4b116c1021e04391b68ad313dc76945618b5e1e1a1b8c4eb20d1021e04383710d722cca1b8c6af15fe158459a86b1162e13dc0438b310dc20dc22b0c561166618d45f984bb15a21ac40438569075610922b4c5611666186432b86d311b613b42b446af8dd6158635c80878d5e021c4a081c510ed021e43b808715fe1ac435785af162e20842b08b0b0cb2138433285f90d6a13c427b8b35259e30f487292448d6b1ac435785af09fa2ccc1668aef010e1bb457f4561810e2bfc2b086b1162e13cc35a85228daf195c3c346b5810e2bfc3588b17060a158435787590eaa1e44673919f166a0c7c54581c51dc6402c35a4087810e1bbc56846cb89ea3b4a043c6b1162e050c5998087091e1b2a06ec5af054e13ec944408782862ccc35886af162e208443b842107b62cd406e86210dae13d4585843f010e02fa377c6eb0b2e2582375c7c516651ad61728b328ad340d435740dd89e22cd431080dc8ac31ac458b8489090e2ccc1b8d1f115a1037606e837116661ac43758b1686e315a4568837123e22af21b8c56915a20dc459880dd065a15843d386a90d69158659a86b1162e45948cf8b2921560b8c2b046b58d6211ac28a8b170d6a28dc57746b58de635ba2b4c37116621ac406e8b17166a121c2c88b330dc21ad42358b350d6215a458b46e18d622c5c17286e10f4e45946f98b288dc31ac458b84870dc10dc635880dd162e2cd41b886ef16661bae24486ea8de710e488846ef8d622c5c1ea863b20b60b94545847f157a459c35ad12f0f4d0dc635880dd162e18141b88aef09021bbc599863716521ad4568905906ba0d947788b208d6b18ec5458b350d622c5c8f88abd22ce25843d282130d6a442c55246ef8d621bb658b84810dd50dc630386b1166a2c5c1b88ad1090e1bb446d9073154a2ccc3a7830506160c4c55e835915151bb63768b33143a3cd2376c6b1162e1bae82b8f2e86e31ac4235851509ba181c2588bf7210e0dc41f184d70346146a06ecaff01ba418c59986eb0d622c5c2498ad1091e2bbc8318b3312c21bb42c08b288ddb418c59990d30b1a2c82375c6eb157a2cd43cf830b15491bae06e86b1162e2cd435786d79602438a06ecaff0dae2ccc06e86d716662cc41ce90a68daf18e423a905a8d63258436b8b330dd62ca49178ad10d62165459846eb8d622cc42be89608dcf23c45a846e389ce4bca36bc6b10d711b4e17b8aa48d732cc42c989608d631ae43588b328d7312e435c46b190ee1ac4324841d15a2070c36946b18d6210745688e610afe2ca2369c58b1641132627184c88d8712b429b46b18d862ccc20b841d15c22b443588aef06c21b4c2858509166a41e457f46d390422482358c61d082e1ac43698505034a41340398c988da7187435886d30a52410c77c851c8da714ac21b896910ed1b2e577906710ed1b0e29586b9862a2ca420e8ad10b062582358c5af0d5f46e451446898d12353c2e38d528d1316ec2e08d4c8cff35446ab85b91aa919f63d084d48cef143c04346518a920952326c4e907b901e603c91728bb714d436e45cf91f634ba2e6c541224d172e9888780822f045c16c459b864e40022bdc2f3148d15b61699089044515a657f8abd154a0c2c8cf44fb840a08242d791e8899b418c173447b8ce2176223cc2f3132111de179898a88e7493c59b440f97760bcc56943e7831206c21efc61305760ae44208ef087b7340c97080be86df0df496b436d86da0dbc4e143cf8f020e821dccacd074b2b141b38ac686df27041b6836113690db64d589c086b30b7c6e2433d8c7a1362197c32509b10c6611d854f00d23bac1b64317875e206c8ad92fa85df102c68542db82fe013c0be423180b608c413d90b485af02e405e81d285a303bc85c42cd8b5e3be215fc0eb02ad0ab6027910085330344147c04f01410a2e3c083a4850b26fc2c68cae850327ac6a041e583ca3062003c0070af60a042c5857f1a850a062bd82811a95) (q (ReplayFast.packedGroup 6 0x2a82457c8af05ee26424c5c98b0c92187c2c6858508f1290e28388909367136c4d9450589b614dc282841e80db46fc1949253034a04dc269806d113928d616f84b70869262e4c58bfd1645262e2c9864913160bcc30f49fd863e27f2518c2fd06022ae2514c645143717642b74a0998b6248e17e8922937f110491049ab8d7e309a472c49703290b6e0bf82db17ad1b9e27a91ca8d7f1b9c4df858d0d7d1b9e4d58bb48d0f1bbc27a84f91911159604e84ed02fd10d60e6884d0dce1b8a15bd29511c9090e15b8687086a0adc12186570ac215924ffc581194d27f632082df1a3527ee2eb855893f310dc91049ed834a145a4bfc2f312fd277e3f48d0293a3142c26c49c3a06e13624dbd29d25c2425248cc50b1069245e31a889092070cbc00784d8906706ec05f80d5106523ae0d091bc90df0bfc53347eb92320c0456a47d58b5e3cc23bac4b91dad17a63ea890306022ab2121c2430bd11ba65678301122d0ee6281926924861352121c657086a0ee412184e1261e0adc37482f50fd60b940e28dc50642489a374c243056e10d41dc84e10cae4c3c4ff43b9856e15941dc84350dd21dd21dcc3b90bd3159415b43b9886a090c27083b90a1a398470d43b9856e1a1c121843510a20adc2f48b8d097a13841c685af20863cdc17983b88bd313843de886f208617a42118d03234521be3de85ff050624823bac687056d10d621a91f311cd10d615b8775086a0adc178920a90bb16d4821477585e2308a3b6c63d259d10d64e882b794522ed44d58bbc848716a412184350dd215941218435056e1ba632b9013002e24ec8728e12886b10d42d4c6870b511afe17989508d0f0bd41798a1a8b5328d417f8a94886b239c30c82430cae404c21a856585e6439a21ac6570c32404c15bc8eb06022a52121c24323e627b44fd824322ae0adc4fe8a4723610ade5d88a471771090e4e18a09071a1ba442e85a90aca174c826824321c627e2121c5bd0642398427885d3204e090c640886f190a2d7c1e9853d056e189c3ba843518f20f6c15582f514ba16bc06a874721ca09ca121ce6109e2174c2198243196e0f4c261874b21c61a1c52d424388660d9c73084f10ba6409c2c690e3218a26e41e9853d09863fdc3a4824314620adc31386be8acb16a42b28c9b0ae6325a2b2c5a90aca32142b98c7e8acb10cc3278cb7196614f43b685b70aca409c8718b6914d20adc80d8e228edb14f41e98e65247613c43b68e5316d20adc31886be8c9f16342b989b68b53325463e8ca90b52329c2e98a428b530f4c2198cad0a7e188c52585b7204e2d9415b864f0d0e16a412189de94970f4c73285a509e21db472986bf056e2d92521c2f513bf438c531485d8dd227f43748a091486277c2198a4f1cc213c41788c2110ba0f4c261874b1e621a1c2d78e231495296e7118a68949f0bc46128573183d290e4e886e8946719047408a2f8e8213fa374ca09176a2eb45d88bbd06ce10cc5dc83d30ae62edc2e98e610dd213c453e905d098528264e18a2f1562239c5198a43148e28245174a4787a60d9c2198ed708fe29f439c87330d0e1d1491d91fb0985290e5178a3785e6021a519c9bf145f2ed45dd858912fd28a68f988508dd32eb493f84850dd22eba504c2f3158d27fe17a82f1149527b64f68baa93fb0bc460c49fb93be2eb24fcc2f514bd24a64948bb493db0bc460a49df85e2305a4e8c2f11839270e5d582f3158927065da89bf85e62b324decc8518ee32b24d9c5030f7a22424d6c50309fd26ae2c6897e92f3140c29b49738a1a11f21bac3750c9925be05080dc92d31874271904292c313bc332480d89ba2dfa402c80502d22032251c4a31dad251e2d987869277027410548d78b66496a45ec8bd0da522fe45f88d7144924b6496893b1a8a163c659493b8b0615dc656492d937a28042ba8a0892530bd4531446189d61182493c6050c0e12bc52149158c3a496422c86ea921315140ee855a920b0c8c9704901809201c247ec3b915d60d8456f48f195ee21dc58348e791ce48dc7e28cab0b2e27fa473c8e719724b0c50948e79f7a3f142c489bc8297118c32e814a91570e4c1c785b11e110a6e2c088aa85230a4414d8a7e8f1318943c448e5a0120f5a471c3131749236e5278b94919b164c42f48ab980a0bcc595489ba13a077444d822291531dc41f2489d888e1114017489b83ba012c104854125252266242848f13b10a5e5098949052e269a077c0ef152208222f1c5e30b6e3b5c88e847f23cd22560778d2e821f043c03948938a7e16e4732489189b20c5c29b488d9a5e0ff4232488b80a208223d3c8cd05f21e9a444c2f705e6237a442c5030f0a1572432ccd71a7e34742408cf882c3058452d8864816f02dc088488388da1b4a000c27b019600044944881819608f476d884e90f702ec2164877963a13e457c4875a2aa34ea439c4f509e63242438c871116215cc45648718aee163449648698922123c530486786020bfc8a44865806a0324031468992e625e4247896e8cff1a2433f47e18b661f8450a884090c71824309856e90c302742da91a890b3190428184d890ab10dc24e902107b91f9e25281330fce00a4076839d245902b621b80ad093a1dc41a583dc833b0674970485381ae094240fc81f159e165c4af4837894a04c2415c2231e9d208e00d92b89043) (ReplayFast.packedGroup 6 0x184488f84f111e9188631086230e620be459748f5a39623d2280d11f011203d43a981a300de20bc44d82dd129614041394a0389ae22e23a9d11f094a1d4c09848958bca280c2c082f315d9135e16f8011022e27fc44a808909ae0b4a501cbc909122f2a16cd2a91565059e0b38c41090a30da077c64505b2226c09a830901dd27fe0088117122716ac459c3b51c7d0a8616c889b0542496409a473192260c0456141d98b563bc4398855a822f076408b864911660042456c30111592776883827293ab29344cb49cb8c8e10dc0d6466d8c262e6a0f1c305066e19b208bc1e303b2192400881c3022e272a4e7cb4f011212ac30885451151272e16f81410b56186c4e789d11de2156c42991ff08be302c4e549d18c2627524e7c5ab05be05044e7846915921eb40268134822f00442d581d905be05044e88649022e12f23bec5970afe266450289dd13d21df44e2498d931a0bdc4564457811211a42ad838b12e1045e16f85ab0c36045c8ff89cb0c0618147af8ef0822f186c234855b08ae182c309811693a30b7c4c8861313a127d630d808912e20d4477848958b5622524f1c5ab25ae12ac30986051735275630289ca93a347fc2ad49b589e634f20f1c9b503c6076491e41178c0a045a4e7c5cf10a704d4429813282833b8c04483170281272e44a82d8936b07640f18011051716ac14584aa933f150c1d141e383b2004432481e31167070c2f485970afe22cc45649998b2e15fc4fa41e383c60e241bb82df0b560224938899198ae2256484822283c70b7c2d592d70956078c309922c83b300442d5915123b2076444a892312cf2d3c1d0492380b21c7a44ac01122a20ddc1d081d98c8a00442a0915123b201642d5861b011207645a78437093a29cc72c92712406069410641d98c9200440ec915123b201641cf838e83b3070c044861b22a247642a0805906ee49c4106838507ea427420189231522076444a8935862e04c2491c1b314ce3c2a0ecc5410c360762106c64516b2083416e48e18c820c8c4e848bf85e20be4550487189b6199219dc8710f9a0cec2c08922899f26841acc2f912bd00461ac801103fb22fc267858103f922fe2b9858d10bd21c632485730b1a21c4459c2fd13411e56247879524e521d62b9858d2432123c4e747cd98b616044cf4207805a008410347958b02273239ec73d0f291bce37989f28f53276c2c08d1086b3262c04487a909ae0d622b6c2df0ad91ea6008864e8f3721d46904795940616046a3473d8ae61634505435f8c9215cc1af46f38b0234da33bc43f0ced1b6e0dc83408c9f1bcc32786f313fe26d2008c0110db60c744c582df01121cf236dc01106b30b7c4c5814106b21b6c45f473d8556417c05f46db8b1a1ac635882f305fe24da358c94d05ea24d2354c99505e6259a16dc93f12b1086610c858d05b5141605d851a89af0c7493242db91660c044b341cf864649920d6c61d0c2e197423140ab9e1606ca008c99100220ed48c4845080db297401740418c3a402492e40118112262c4c88041002206949324011808213c44c58991073a16f403685b714de1074052869323960042036c98b0b7a26441ce8041083a1454209808900da02ac0d1819f0176298c36d821f04aa1144270822d0eb6297c16d40ab8a36147405f84b7039e1412036c98b13220104278839d011210742098421014a1cec2de92ed0a36145430a860105760ae4431879b033e068c2db85e707360ef41dd90f70d2600bc09884d71492013c727404188a2262c4c8841d008206b4167821f073a272c73084131752022405584e1077601b2293cb8f0f4511460638a7c835b262c4c8841d0826022421080bf073a272c358873d1cc229bc325878f0f2a46cc35487a913c626a44e4801108a2149c0d687cd05e623823d4c98b13220e7473089cb083a104c0448421017e1ac439e8a6f0f522a1c27b88f48f53031c4cc473d829e33a2358ce61175202ae53786490c961e3439e878f0f5202ac52791cb13aa1ac46618e2b19b5293e47884f909ee2f8a055c0ab149e472c67e858d13ad2a1e325878d0e7a241c4eac43108dd272e20e80a4939327542c68cf4814b02942f2858d0ca348a467245e5939212244e54041931639842f283050ca216dc543898b1322179473091bf060a104c20e839d014a010454590f709a92a2e27089068ca3262c7308645011226442f28305082610741ce83bb0ade18442a483bd21ee2a6402086511516359c09880f7175229bc325878f23661e7c4788cd305f211444cc4a8b95162a52020c0a5152601043584a99a37e0cc2020ccd321021e8c3d4804105f20bc454c45e59322262c1de92ed0c020ae4431879b0bca179c52f8a95840a1f5c03a91c4952702944f1848919d502968898485091e0292545c5af14bd292652489a8950f34345d44a6f8c4229ba53ec8e914f926664cc858d188526a64d4858d18bd29f64a7858d157129be31289e39a2e16344f142eb94ba0baa534c3a108760d2c63445478a8e15ba52fc271111609ca4c8c7e505e22642142c2850b2e297a4c8c2f91321299e85f830894c7022432f85eb0ea2005c8684a6185fa0be42f485971145297e2c58a02908f16342cb884694bb4b642314a5b8b2e162c24889cc949f18843734a4b8cc617aa0cac72f092e0e440ca4a478dd60f5a4c8ca950b16))) (q (ReplayFast.packedGroup 6 0x195c30d885f0aaa01641bb92710c2e15b432084d910de1124014822305b921be04485110799217e044856d01123df44f1482b811227f2357c097011200447be8641127a151411186af039e4382357c09701121abc397c8e112411abe00881d723aa24f42a185ab0c9212f43578ac91e4a013436e81308d5f004449e8089012e00447be85450446184c32082dd0adb0c8c1e6446785f2275214dc4370c3602242a086f716860a6a0ebc1d70ada119c322466b85f60bc449b8593148919168d688f488cf119c04b8089120a49922b6c39d08cd1426451859311b9119e23387ab00220f5e81083d688f7184c2a2882a88cf075c04b801101123df48d741d783ae119c04b847b092f0be445785930b02318a23dc31f0ad9075e04b8089120a49940eb4467873a075e0eb90210022075c3d583d7933e3bc20ebc0970c82195c008861b011215045a181d7086e1bdc14dc29b00830de4020429b8a82477c25592e90cd5075e0eb8591041b164c4bf41d7841a022404b80111efa195c17c829b055e0c7c72992e10a1a075c057930b230e13ba157c5d90b2e269214dc0110c36025c32b8541168602241c48377005e2854280420d8022150425585b30a01069e044846708d218442a185450cc61dc41eb40d9944e0bd455140b185fe0bcc52040af85fe4a8204bc0af0022025c05880d9034e1eac1bf87b508760ea20d3c011015e02c404b80d9034d06fe17f8938834f12b42a084e3011229a4357837f0f6a04240df900881df42bc4b340d989c6004430d80891b5e10dc24b872f0f564b8c634854106f2396492e8e8900e602240568a7308f604f2058c097015e02c406c85810b262cac3d58301125628d490640d98162165c2c98097015e004404480d90b6603bc5698a2b096e0abc8e140ef802203642d980b10b2e164c04b80af011221bc25b82af015e164c52b40d9834e02c4008854109560d742c980af01b2165c6418c8d20f232ea06cc0b10b2e025c057801101120e7425080d90b660abc88740d989421504322861b01123c24255805901b228541cf9271005e083407782cf143502c605780b111ea0a6c05780b10f56025c51a887a855f198c16f81d117c10a861a087410a6d02c600888990161085e4aa82f3130502c605881a791660042058c0af235e02c416f82ae8163004405885b3015e46bc04b82af03a2205c1a240b1815e02c416f81a681b3150428484aa816303640088541095601640588a150e3e0164008808906ee49c4017821708fe03ba10bc08900b200441bb92710c8a00bc2a080970c360a842508377074102c62a084ab00b242848ff80b081b3004406c83b523bd036606c82df015e069e15791ae81b3004404b80af01b23c2432d854123be191430d8089042e0dcc92e81bf108249641e281a703a2494a06cc0110a824b9404b80af235e217c06c82af85f2258a06cc1d1068a0abc06c812e92c717642c889a490bf3c242d891df06963c9214dc2f9115d025e05780970536217a47ac95f0af2258a457c8af134923c605d82ae915f15e44d0485f815e025c44a857910bd22662d986b0912b11e44b1487b915e15e44c6481781c20aba14dc59305351eae3d586491f9226ec2c08cb08f57165c2c8857f140d1e7e66b85930bcb22642f24693a50a477a335c61b011212ac32d8663148d17664cb8593184501062a0838b008102c6101890918ae0e8204bc0110a8202bc32485d90b6612ac84e87ab0a824b9410085b30956285430d808910f61094058842d08060e141bb80df24e200bc3228097065230ec1069259097a04c204bc09705be070492c812e8bb300442a080af0bb242b433586630856037c06a8a29076a119c349917b030622e2349c42b01be360c8e98d8320be10aa335c8b30bb310942d88f090a824674284c059040606fe2ec813c815f02bc20e81be88af40241a7c7711bc5076600e838b069e115a0dfc0af002207640df434f969e186c04484ab0c22182c3028a4683b3108c2d58b4f011202fc1d08437092e14220dfc0af0022105c0ec85ab037e4a0a128c81708d106fe05784230a02004420b81d90b562854111834f0c3606fc12892a51e1640a43ce9121074d06fe05780890a02252c00884170b56186c234855b159242743058057037e1e7409841d9802215040ec801106964542280c6b10b2e16a2081c10325a9135e0d285188617123c2428cc6822f02244208971095502be057811700220c2c221c37f23110c2e22184d7015e27fc00881170826022444a87e100562e8c5d4850106160bcc33589890b022fc2335c30b0cd623d2185c66b0c961e34673808711e21a4c3cf914122060c2c55148f585e6192c3c68ce705f246548c29141174123a64ce82f912b5110e0578011022e104c04483df0c8e129422189ff09ae225635880751945110e3f0802b1746110c07f8b528ea70b7c4e840af822e00442d580af0c430dfc25889ce815f27fc31080af0a03225424784851a1216044ec40af93fe408c0088117082627fc26b862108fe1cc42d5808907be2644323861b09561844305854320720f8c3a987e1257614047a780eb0bba0694057894b14951d4e32385cf258e1d4a398c5ab204611a2310c621076a045a311c64b0f1e46cc82888e915660bc454d4621822e02240088a030fc200ac26b89ff0c420ea400885ab0956) (q (ReplayFast.packedGroup 6 0x16bc2f540a5812e10741ce80a501620a2c324801105ce025c1dd8510839f095452f400180023dea0d3c089077e340c0d34167a19a2aea0a9c2f305f22e82063c0970842031a079c5af13ba1d52063c097018e0efc079841d012e054c05840f381e602c4063809702ce02c42d780891e620cea0b3c5af01123cc41988d03083a2504052856d0352463a063c0f3039e031c04b80b101121f8401583a8818f025c20e81cf012e02c400881d301e645441ae820f018e059a107c7890c46241a0e9c0890fc2007450a85af054e104c0508a7a839f114404b80b101e6107405281cf043103ce05885af012e02240798f31083a0f6c1df81fd02a702243f0891f082600ac1f1815309dd03ce04b841d0022025c058839d06be192417384a5041e074c0798136841f004404b80b106be083c2d780890fc2007419384a503da00ac61d8413014209cc30d858b09de1d6a107c0b1012e00441af839d167e1cf420e866b0022083c325878d19ce41c41ac85810ae617a44ba43598cd628242c683588a230044183859a86bf438c1ce85dc86630d7c3d44153888e14440a983308ca319dc286832e83b3444c32841038b560224275912b06fe0764308810312e119ae3e685730b1a26822f4c30f216e171c2b38d93010d162e287858b20723bc22c8c60b06124274778420f90ea19243ca856c8163083c058458b887e143c81240b18d621604058456da4321bca142c0110509083e04b89130d6216340dfc1bf15420bd4512407580ea083c4a28a188a7f104c04b4307802207c429f858d1352122c183897a8a7f004437d858d03e1122e4ca858d1801119e1ce80a4869f0c0c17b8a16850b25ec2c68b8a83af43ec8514097812e1eac04b881f03ae025c324828509d614fa142c285012e207c04b87ab03ae119c324856d261a070a0ebc0970f56122c04b834f0b16207c0eb90748b17025c32484e70a7f036432741d7812e19242b680d909c215fc94d8581012e075c4dc89b10a7e28322bfc2f3176d0a1604b828489932774138434f8916025c1a7448b812e1eac04b86490992122c27380d90ad9140668185dc8993140404b84c920ea025c324856d0c36070c32b891f202613842bf8597133228144e291d113d115b604b864e8993025c245c81f08cf025c2cb857f1159036648f81c2816302c406c434f903e0a16180882083af00444b6858116cd025e0eb8851012e1324275846703ae022435f82850b660d3a142c097099213ac23381d70c3a022435f8541050a16cc50a81d925ca2d3c821848b005e46bc5d182f317662ee45dd8bab177e17b45d844c983ae2122068c0d104e5122e15390e508f315b4213446783ae16a2106c5b50f3102be057820c850b15048be41d783ae16442cb8479235d083651582f5154d075e04b8089041a16bc0eb84e3050a0d3e50a8b4f03b2115a142c20d03ae0a1404b84e30b5e187404482cd0cca108c89c80730e7613220ebc20d03ae0d3c145809723b24544008832725b6192417385af169e285404487712616116c429434f83ae0d3c10642d58c3a27e2142c58b05a9075e1068097059a0a2c2c5859703ae27cc14289e70c4e124c373420d8b2e1ac204bc097235e119c10682f31775119e2cb859108f10db692f838e812f0db404b864901123df40e184670b2e17a2233ca61129e0c04453436d8a02025c1a7d1510c9202247be81c30b560a9c73e81ed04e5072e0d992da812f192447381cb012e022479885ad04860d3c2c5859703ae27343138e6109e2276c1b69058869f162c245849119a90b562cb82d50fc9072e04b82430b1616440e58491092633c491a8ce4851702243ea41cb8c92239c04b82430b1600440448f310ba6398491a85ad187213c40e586270b16165c8e589f283972dbc5c48b8716d647445be41a78372250204bc285012e296c35f4097834e192447381cb039e025c3f241d7802225d42cb8b64839f16bc0448141054e078c1a181bd2145072e2c586be837f0bcc17f8a3e834f069c0df858d125106fe0df8950834f165c2c5894305fe257204bc84705a900460e78011034e0dfc2588097139e16cc04489fd231222e20d3c28b039e00442d586210112025c0e780110b562d3c7be81a70c82195c30d81cb142a08042b0822320121dc493889f50c2e155487080f5101a0c8c86d41cb8022025c0d385ab23fe02247be81cb063e01d440f41cb8c822e6a0d3c1cf03ae025c32080110112069c1ae838b06fe0e141bc869324e21eac40f85ab127a21bc3a986110a8a39a4111834f05ba19c40e5877d08cd17661bb919c892f125c32241cf8112025c4fe81cf0bb219ac178894d0b262a9a335c94f0b262afa2ecc2f924ad112603a820f0cd62862165c05100aa060a157d25503050a2e8d78097011227f417c82af0b2217620e7c09700220224357828b039e190404483df1efa2e6a145c6af0516016400880970112075c32086570c36192422487790cda136419182cb017e108c06d86dd097a04da336c089012e1cbc04b86410516004430d86570d5e016441584490ef2453c10185ab06ba19b43c8808910be02fa336c089012e00447be81d70a221df4428428b8d5e025c00880891efa190414581cf0cda3bc2437c089146617aa42fc94b0adb0354139428b83ae022404b80111efa0a2a224c1d70112025c0088f7d0c82) (ReplayFast.packedGroup 6 0x18ac2b4418b8762062a2c5c58b07c51f960bf818301d64a723b4d10d09fd069e0d38d32839f073c18087688d23213434847cf85e62f023e6caa305ee23623d8d3111cf11eae24b886c8f53196470f843924b91e9632b8946845f013c117479f886e127445443cb85be0f2a3cdc2df03a21f9a2cdc38b06f2166a3cac4eb228d1e4e039833706111e2692c888c8c9f07443c484a10c9e04da3c7c437093a191c901478d863e27ea3c4c1d1094204ca3bec2f3147500c60188a228eef156421189de8ed716cc784476985e622920f9c1f31c8d07f643381fc8ebf473c39140d78f7e035c099422f84aa19da10dc21b047608bc7b942978c821d7a148c291052d1d862c489328e5f174c397475f86460b723aed1051c9d1d4e05d85168e9b12745b142938cae1d32148c29118da0a44149454ba07a152a39ecbf517a612045ef473193a633cc2c48cf884cb0144132472f8c7a397c1ce89ed0ab10a4e1498a588e53264c608858917fd1bbe3778cca8df7345467946f38bca27dc4f0848113a51bbe2408cc88dcf0c840aa46bf89da218233ed2610cfa4032357c66f1379003e00792e088931284224467d80a619f2348c283017d0fe63ce852b07f21342231c46316ba4892343c483123519f693080a301764252220c441226d19de98482708cdf19bc679836106ca3332337c36306ca3312336c65910e10ac605d82b08cd729fc18189328ca34724693428193d60a043bb84f31a3d193e024902e84230624108464b81c21bb2324c8050fb119165c989bf005d18fe0158392867f0d1418b833e8c6716ac2a2846483ab340c0ea4627898233ea312c0570725188e7eb8fab04be3f82310c6870dde21cc65245f1806a00cc00141b5819206d22f4c385084917664e383d313dd0ee626d83b88b4f13e4337432b868a0d04478832a8b3725c493887f282170e2c085880c8b23238426d85030b1b19f41f183b90b1700ac0aa4581952e3ecc92e457985e22a022b9c4db12f115b621f863f12e5152684782768a7f17c42294511810201f413a450ba11e3dc2284c49d086e193227dc63f0ca112a626e8dae892f16cc75c448f8fc20362244ccc1091232fa0f1c1e315ce1224574448b89da104c06c44678a821da2228c095017d040e0618102889f15044cf44498c7e290a1f6c64f12590d3e31286328633064c508413d8a9204f2118c7b11ef908660158ba2842f197494b41938a861762023d125003a1f2432e8659008e0124930418b806e0c620a3c0cb046100160d08004820700fc3b040cf8326051a058c0cd031502be06f8c9e813729dc93c8869092629b204bc0210136015c8d440018002025c32282f3209215e446640978002004404b80af069e0e748da8449011216cc2a087cf0432033c3cf90ad1c7e0dcc5d1835d042e02c40818af105e62f4210bc097069e1124057839d011216cc2a087cf0432033c8568e3f06e62e8c1ae91b50b260fb410b40cf81fe033a1f6c44f05e6263c4c48981130a0fb44c3444f92ae021c4ad895312b20fb61e983ec815f00043588593015d11261a78001012e11242d988b3092d1126000844882071a44081435f9a061fba1acc30723110d3e000898a86770cec86e8abe86770bc47384331917e2e7c1798ab8860f041c84e875c819f12dc27381c70a6e1044351817d034604c486c930b019d0a160d2832a84cb09ac51c421984ca000428482f70432164c4a6426586020bcc10c85931149086600087a4841f18f44d941fd869e22d417a88c683c7123c2428af883ab3ed41a141cf91460bdc4a641a786020bcc47b414589c612a4044863d1122142c20f41039a02113a058c6250c4e2dd2052ca312252242a000c0a5016216bc0a286d7000202c408185dd21c5040e0008097014a051408181fc828b00040588097011210840a290e30bba340c0d383be828b025c05280b10b5e188422840b38c2a182439488628003025c05880a5000213ac059860d222102ce2d787928003025c2108413014a02c42d790af00020a9c0e7801f12dd000604b8413014a02c42d790af0516158c12b85df07560044324808905ce0c1c19380010bce0e744a59003030a05147f281e3077a43dc7ee8f7b1ffe40741328235081a3ebc7fa80c30165051693a82211fea00b40ea83e31ffe10340a241e3a006177c9588fe51ffa08bc2a7926c80030044058828b064e02942d78097215e0c1c32482e7082610842b183ab03c6441c7fc85af04ae177c26484fb24ea012c924800083c70044058828b064e02942d78097215e0c1c32482e71ff2104c21085630bbe0eac7ee82391ff2095c264827724ea20bc000c0011fc9069e0de8940814b14fc052414d99fa1e6a063c14d19d1029606380b10b5e025c21080a503c6438c0d381ef916617720f1c0c7014a078c04b80110c920b9c2c880b12342179c50a80890fc210842d783bf029a0954139817901ea3bc484e83c1211903d6308861301e9078e05880a5012e031c04487e103c6083c4a58731203a498a0f1c5af1165029604b8421083a031c05885af014a438c0a081a7038a25042ee82190eaa07bc23381e3050a272424586270c961e3c3af82f3010e2c9c7f78ae4843302c40638141038a250487185b70b5e025c11f846703c60a1424586270c961e3c3b582f3010e169c59340a5814a07f2107c0b103a7))))) (q (q (q (ReplayFast.packedGroup 6 0x106a081cfe902f23f9c03283ab04c63fac081804f009201547d58f711fae20642a78eee84c70eec032410381123f1c032847f020611b47f683bd114204da081c065077a3f1c7f481791fce01941d580151ee200e4081822d0d2a091436986ec845b3dc40348759249220647178faa820705e47f3803900ca0eac0af81031f5605cc0b78fd31f9e22f497d4179876a01920b8c11b1ee1026e030813680cb026c37e81710136019400a87f1094e0e820b8c1a900ca026c0608ebd02463dc4064826302e205e4216822d0e2d05c61e88fe70136048c7b8803902be05c2131c3d11fce026c0918f710072057c0b781719f5605c404686a5035f454c90d417181820fa41f590fb11763fa2032c09b07a23f9c00a8ebb1d7a12f408f846b02463f4c7b88fc7019200e434f826300ca1a5412286d31f9e1c8c0af817102de1d6c7d58fe3035e1b42391c0010fd5098e04d81231ee20f44131469f818210b204dc3d11fce3fac34f8f71075e026c39189aa81373fac00a872310f200541e887230d3e3f9c7f58f71075e00e417c82ff0602026c36885b31f5611a413591e31fc63f84065827900ca1a74346924905391c8e6dd87228e4f24047b84723862a0e9a1e8c3d108020ffc20d46fd823e3f4a376ce0f1f9d1afe3df81368d3f030448045a38da63f1a00ac0c1002a109c2d18fe70d7e3fa41a48015089603041d58107051e3eac01f83eb06d219e434f87590d9f0ef47b846bf8d7e3fac00a80c10776109a35fc0150b4611fc5fb904c8b47005406086ec87a30304213411380022cb200acebd002a168c089434784c21d7a089cebb1d7a3f9c3268bf70c0e185421b83cf0bde3dc4044860707a210dc08983471fa5044e06081131ac63fb426c828180020a022d1c4010f3100561f4845d1fce048c7b8844b023e3f4c1d88014868f0eac1f4844b00724bec34b865306d20d248798fe8802b03241dd803900ca1a5434b82450ca60da41a38015074211ac3678fc6835f095c12e8261035d14fe08d8fd289ef37fc3b6441b9d763af433240c181c2035406d8fe31f563dc4060823d0e45098e1d88fe6835f3f5c4978fe08183037c7e9841b018203847f180d51f56098c7e0869b0ce602ec27b81af02be058c6078fce89ef03847f180df066a3f4a131c697227a098c3f1448b84ae24ba20dc1891f8d103630d916e8493175c124421789063b9a108c863036f182c2d992e509560df420181b70f96070413941b787ea02ae03980ab0e4e0c220c0c211043902462d9861b013a0244809860b042e12aa0a8c4ed261e122a048c193038e0544048831882a313b42d9861b0106207c63d8ab50eb502460c9840d10a606dc048809d09da186c07f818102a20ca435f901700e645ba206c193038e13b42458c7b013a0c6407f818102a21afc1be90968123024404180b9109a1e5c3fa837d085902460e2809087932abc33243398aa21a6429f42cb8e6e313a06ec1cd09ce1d1c16580dc8637140c27285ff0bf2134c26c81a113450ba627b8ecf0edd0b6e35382ff0fc50a261a483eb05de487404641fb83f63412123c4bf0a29076e16d8a2c805b00b496640798596080a016c02d25964584516402d94024b2c53c400da22a3f42004c0210056009c01686570cb2002486a800d0bbe0884120805f079201cc14a8f0b064e429412a929d00f6092c1968f430836428412b873b1ac60b24884914b08161bf2006c02121aa0c24748887b0042435403c800d063501e601090d510f60904174828900be195c016824b229a01cc14a832704aa0ce42068247083608748a581db0b464284108825700f121ee016822090eb186c32b916e8ddf0b940a0467d89660c521adc6ef19890d361f1834d06b63bc2328cef10a860f8a230c05900a6170a21ec4eb178a48ac230843d0cf90536328814d1a2d21ce5a583f290e30c9c03948638c36218a437c10725b921a625d8c8e8ca3053432843f787ee49021e4c3c90635219e73c83e28ea71d4c213463f803a18fa431c5b1201d21861e284aa800b00140bd40918326024418cca15005e080418c44658b6615140ff846481a30344264485f87321dc2429c6190cae404a327c4e3095a115c804837907b907460e884a1086a193a3cdc4e30159087e10f889c8a4713dc2918cff21150e26255855b00b2236a1bbc377071249c2327c79b0c9d1d863b088b085b729c407c88c283eb0b6c49f81f514411b6e18e86da90930d9456c484791122aa418088fe85eb15ec51682f5155115ee17f857a8a4f149c3b7462f886218bc6d9482f861a4464204482b98da0be459b482196362f34579448990421e3a185c30b09112086813831f211241fc169481f810201f413940d781ae04d2406c8e11345059e00d802707262f3a0a9c15302cd20160958125119d1fe62768f9d02fe03fc94e476d8fee1baa0efc1df118107563b681d48fef00b482347ef839a21343718573123108be11785c288a70d9c229479b895a1fdc472464f8f36193c6e54031947a00c2220c61908811f9e01583a288770aec14b434f88d60d3a1bac43b06e90cde4939084854319648258ab500e6195c26b865d034a147423a81eb066e0224150478b8cae196428a8411209a4244039464380fe2482128c5b304a10abe3c582ae829718740a540f3854e03ca14dc64305351a4e3fc86928ad3) (ReplayFast.packedGroup 6 0xec402e8fed008600547e0803f1ee200d401e8fd31d763af4030804f207e1a6c3ac8fab0bb6101c0244061807e026a02ec043007e005423a8134808700fc00a80c100ba010c7f68065026901760198fe7007e0ec47b840438742008400a8fc1007e3dc401a803d1fa6030475d8ebd00861d647d5805d00931bc41164043811a3fa42058043074200ac0198fe7069200547e0803f1ee200d401e8fd30d2a1a5c356865306d60f64177854d097e3f3c121819b02ae071c3104043874200840198fe7011a3fa40608ebb1d7a0fa41f580611f5500ce06c803f1ee200f47e9808d1fd200547e080c11d763af49588fc700863eac05183b31fd601942ed8fed07d2065c02780490d823f3c8788032814700547e080e5007e3dc43ac8695048a04443698d13032e3f3c7f280a31fd9010e201805300c100fe01e8fd3025242747e380a9002a3f047f58fe7089a02347f4834900860ef401e8fd301820eb48478fab07d60da438c871d048a096c90f88091fda3f3c01f855f0b5a132c20440a9802a3f047f58fe7089a02347f4834900860ef401e8fd30182057c0e38fc7084e03941f480fd0d7a19e41d683688147030403f873a813f0004500403f8a5e109a01ec03d077600fa030c05d084e491c050405d880e04545eb403f807e038c7f3808d1fd2027c205818d00f601747d5806101463dc402d81af2245028e02e80a280c30324285405d807e038c7f3808d1fd2027c205818d00f600547e080c507d60174067403f818200fc23580611ee20ef4962406180c200540d4812e807f3f1c00a8fc1208a02a47b8803f21323eaa054d03f0d3602a4071921b1fcd038e0d48015213a04ba06cc46b2561027e00a809f035204ca067cf5323c102c60738fce814f174405886f48147423c7d5409f9fda0054060806588ea14ac1dd8427085a0e84544806509be0d546f984bc80bb01747e3403d807a3faa04dc0150269023687b8ebb1d7a0fda032ca8904de145a027c0151f8211ac9828fc6809300547e080c1032e4a2c36091bb227a1f4c7e9403f802a3f04072816900764114360903f0d6e0b6c07d403d8352005423f81328067130474240159f8e00fc7f380331fd600f400a851f0182012401580eb1f9e013c0328f71007208b434a869b048a19cc369888321923fb4208852f051e3f4c3708faa80cb0054024804f01da00ac00e802300523aec75e83bd202a40646f386450a8226aa027c03f1fce00cc1d68fea809300fc7f380331fd6030402483ab075e1c9a024c03f006600f400a8ebb1d7a013c0328f710092043427188e507ba181c30a85ee80cb00cc04d404f802a013c2978fec809f013c7e780331fd6005428f846d11061b2481f867b0d3612542258171007a1d643668faa809f1edc01980c1014e04da01fc04f08be00f401f83fc809f00fc019803d002a4ac41da8de707fa1164027841725c6239a027c3b500ae030475e811f0d6900fe01e803f1cfa3eaa01fc34b076a3f1c0758fcf031e038c0198feb002a147c8648111222e40fc36c869b0dc23f4c08d8f7107661d62019c03d002a3aec75e8065009e00cc7f3805708ba0d2c1fe87031e4a03b427285b1105e0e8c2a08b928067023400a81231ee201947d580330186147c29a85310a563f4c7f6818d013e3fa4205834907d6028c7e7803f036a033c0d78724819f0cb47f4803d1d763af41ec84bf057e06847f283331fc61d6c158403f818600fa051c1630511027e00a804f09420c32046c0c1002a3aec75e83bb022a1e72032c0c1002a00f475d8ebd013e0a3c2da879c809f12dc00a403d80ca3f9c01e8fab02e63f4c0b78fcf030e00540af851f009e3dc4064803f0361013e01e8fab02de3f3c027815f002a030475d8ebd02463fac1de8fc7011a028c7d08428811b03a428f8ebb1d7a0fec2038fe920523fb4260846d0816033a032c03d1f56013c00a80c10806036201ec1031fa601947b8803d1fce015c00a84e701823aec75e808d1fd611741e0879d08020e3408fd1a1085102360af80c1011a036627383b52562379c35a80d90851023601980c31d763af41f48401011a40a43538fed0ce6206a081c1c70029019601e8fe70182048c1e1811b0d7d00f601e80c3018a14fc7b8403d802a00f47f58fc70246057c28f8f710a6a3f4c1f3803f835e1b6201ecfc7007a11ac2368fed002a00fc0af851f00ca0234353867307ce071c7e94065807e057c1f58fe90baa14bc1868f711fa60eac36882fb22d900f601f815f007a1a9c04683e907d643dc7f4403d82be005428f903f0ce61b4c1f38fcf02d63f4a00acebb1d7a040c1fb82631f5600f4032801502f23f4c0b58175023e046c060842b0caa3fac75e8ebb0eb63f3c1d58f7124921d64379869508d609142d141798206098c01e81791fce078c0324287897e41320f1c1a902be0eec1de904d1fd63dc427082871fda39d40bf415983c6208201ec103018200f41fd828e807b019436780651f5605e47f383d102b200f403283ab02f2040c00a80c10622104c328901e82b301940158061020620640ac806507560054060831188560fa418882570b9d0f46030801507a234bc40c43d182f23f9c03280151a5e00f61d58fab0eb21a5c89e80c11fae153c1e883e908260c4401e82570c463f8c4788dde87a310ac00085df0b41098e02787ed0e42)) (q (ReplayFast.packedGroup 6 0x10542a989608337190432b861b0e9e10dc81e885e8097012c2a0847a8097066c0258055035e0b7c63841af840201d20d4c09110d9066e1cc86570c362d0c938802f03ba3d3a0c7c4a3007a0e0c1b9927123ba0c7c0c5c4a30079061e0dc834282f337b46f7866482eb2ddc1a78d1e82e707744454171871a0e4c029820a82db07dc1b382c10dfe1c04341833882d70bcc5ed40478482011c86a4163890e15a20aec30105e623e20abc2f305f22e620aac237068d053e27d89b6827f121c29141398902149a099c4811691039e8a883b701cd047e276817d1f3a423c434813881df0a6c077411b86c2414a08cc0ed1a5d026e0008b3680f317ec3e4865b0cba433c03c826b2382068432c91a70412026c55741158c3a1ea2088c4e7060e21ba082c2e5097210d2081c65900120f8207ec97f12a1010e1d08193214216cc5a7804281cf16ac073915107420de402140fb8bba292a079c01d054e25043bd8a7a81e3095405440eb85e60232071c0eb0063432c0718b190dde00c2071c0e3010d03ae0008b1a81c7256c07185931635038e01880e3162616cc07580f112b603cc31b8e3f00860edc82d40f18062038c589895b0b6603c471f80f38afa2c52078c0e31626256c1be8595159503ae01880e3162616cc0758add036e1e62075c0e3162603c41ae8e2701d503c601880e3162616cc71f8c09162903ae01885b31df22c1c57c91f701e21cac43b87450d021e9426388d5027e0232073c193074103963f0843b24c9038e2c4895a81b303b43098091070a2232069c61b1dbd033e0c98318811b00040468bf4818b177c212408d80ba0232060c4e9013502a61538478811b2a7c17c8b9c80bb0b9429283d4800f000400380c100ba2442003c08d000e18f43de805d0a0602a4062880d07f6240a062c007011a140c19e87bd0772068441940a9800e140c3de833d09b613540d08833011b023426d8503000e0cf431e805d018a02a426a40c5800e023431e8659018a17fc30a83f710cd03160038503067a18f402e926901530684197408d800e140c10787bd09b623844d1841f0b2211240928105011a0c34268408d843e1ae2003c007015212e42b9400781b2175c26d8007082e03140a7808c800f1ef449080a909b615cc067805d0a06038c06986070c82001c26840e38c0a034a003c4b705ce04bc06d88c50232467400340d98a06157402e89ad0c0e49a40d08784819f02a42b984db0cb2033c20b80d30c0e17e41fc40d38bae26b2067c0cf0152034c06c83b881a715cc28184db0c0e134406983e281b3140c26c89ad0342190c2eb40d3895a1fc2067c0cf0c0e0a0c069860705061ef449085d681a7017444240cf8a06136406781a10c864c9a067c503264e031620b83b88183136c28187bd0972245a054c0a901822162054c0c101521ef428184db09b2181c2fc84d124d206ec925802b05260f8a054c0a90a06030472e857081831ef418b40a980ba140c26d80a909aa13440cd8607065d02a605489ad0c0e49a40e3924b00563e6c1f140a9804a175a02ec0c100ba07340fe405d8182140c26d805d018a1da42ae832113be106405440c580ba140c26d80c5017610642c640c5818a03044ef8342818b03042f3881680bb140c06291a309b2038402e40c58ae603043de832113be20cc07080d2818303043de80cf0189030606087bd0fde053c41982a501a7049489840cf89b60c6c42e40c589b6140c06080c509a20f8c0158155249602ec0ea40c58c0e111c37384d88183140c26d926909aa111480883e2811b140c1dc80a91022140c730841d09720232054c58b0f4102361f680258c3616ac3368025083a16ac04684ab082e12b4058871e8147070c436408d804a182c2d58f62804b02a4012841d0042023429b84e30146105c06091d51e4a04c2060c0a9004a023429b84e7040207f2058d2990ab502a62d580a90956105c012808d0a6e138c20e842309ce1eb442540a9883a113a051c41d004a105c04685ab0c36028c2ad91d50c16184c302804d0ef2138c36140a3883a012c2118070804b0094490861b082e41340d2807301450206000913e804b105c82685ab0c36020400d807d01721074038802504ea02ac8144025882e4134054849f0a0e107401285ab254e1eec9414025838602e404080f300fa006c01282030002223c43e889f0fbe20a43e081f30ff502a630d80bd0a3a195c051c5ab2051026e0db930a811b1c3430d85ab0cda105c29983c880db186c2e6406586ea01b2030c001122101763038690809f0b7c0e8404984260052021ce3f12463c2201fc761124900f600090c2806b00041484033806647548ec9022806700040a182f502860dbc0008089077a285475692e50b660d741c188410a72150459682230066021401a82710cee034c10c803d049216dc33f835f056500f65078a13138e17642dc83970b4900d6042823f04ce1f5c5078a13138e21cc58240338b6628542e14015806600541da8fe6802b010c7f58033075600547e0803f1ee200d401e8fd3011a3fa475d8ebd069211340c58fd700921a5c3ac8069045a3eac92480510de209940ae87ec809300547e080431fd6113401f8f71011a3fa41a48033006a0eac0c58fd7007a3f4c06086530d6e0da41f483eb1f56441c0af816d01621c52021c3bb006700fc7b880331fce) (q (ReplayFast.packedGroup 6 0x30402782a70b66186c0e1825104d2070433280bb07fe45442ee40bb8b66030405d40d3818216cc1538273004a186c05481b70e15030602785b303de438a05dc0250152438c94f91d90bba013e3cb80250c3602ec02780c11282034c0eb40c1833a02ee3cb86570b66030400e83db084202ec0a8816b248902ee3cb80c107b602ec00e80250c3638dc1e684ee8183072415380250c3638dc2d986570f0e03cc060817b03aa07fc07841d58e8e39f40ea41c98392009430d8e37054e16cc27783ff080a119453d41c9854e1e5c02987970642499432b815102d600942d980a8833b1e5c19092650c3638dc1668497009e05ac0bdc2a70eba1d520b5c25521ca453c319414f8cb213840a88219091d01560b58afc80a300941d181932521003e03a800f00a2082c3884051801e082c3f483db08424082007c21f0416085c2d5861b08d212ac70b90a10c22181402a822d00a2003c1d583a280a302ec0ce83db099a04ba007c0750b5611a470b84ab0c0a02fc00788fb12e2014430d861100aa087c1068025055610841e680fd0dba1924465400f845a16ac2348e17095623ec4b880510c3618443028055042e003c05f81c9029e0cbc450817a8393338c0e491f4845b082c2d5846921420ea210fc5ab213a12ac30286570c3611a42558611258d085e10782e100e9083e00082f4841b16ac484822304171eec7be4203969e1dc42a284ab122a156a0fec2ed0f9611a202ac0550cae45e20d4c1a900e907ce854905083db124c93e41e58c361e22053d04f229e0af2018c031014d051e0188146801700c400541e38ce241f20b6c36703ee05b42f985f50aa21d8c22941d588ca0952036c43f00d907464718c6e838f333c6648cc51786332a0ddc3a506c621220d8c3151cc211d40d841b5849e39820c8c19123e601d20c8c667032206d42d78f310092163c2ba89e8836b15343a141b18c6a174c2a3404d8cae01320c8c6f9009306440d782150002012412191fd251d01260d881e5263601d4012872f036a089c8fe8b2d13de0b9c0248b82837316ac0f641b5942a088c07241b18362034c8f88a74836347cc64d40f38842104c06989df09de0d0c89586051385034e2d5842101a61e5c50a8d0301e61f820d7cb0d05e62faa0d6d0c1217906565be8d250092279a0c8c001042a06445f682f30329066e17f877c832b0644587859312b106468fe8ab68297052c12f82611da9052e749825d1d2d05262ef85630002167a01dc18d02d21b9401d82fb032104260b486a10daa3d82075c63505e902b626f814880f74ab486b4077813a1a8a018c00100621a2c40182f10ffd01960d287da806300c454280ac8063019401880ad00ee204c179884280ef464c25984bb05ca1f1403b82f301d501de03b87490d76203c403807b101503ae03b87490d7620f441f883900f713cc10b8df3103901de03b807b123a2dcc43f4031912e03ac018406580ca02b641382f310ad019630c806507e2338c3d7406587de186467187b280a7061c90b404f89be2172026c5cb07450076902801c809747a413b402f8fbe0124418401da0ce063a00dc01d0096006c21b849d14e600bc026839f009e195c32c865d054230ec26b83dd21d6100c0ca404f873e191c21b861d207a37fc80f83510f3d013630e885507461974753402f94e61274833801d0096006c32384370c3a1cd41ce83990a96182c15081ad055a43aa00ec01d076a00ba00ec01d093a419c00d8647086e18745b183dd0212198c32e85110cee1e046c78770805f007424e804b003610dc38d929510460d2c0568771005e0e8c331814b00a601347a782771ace04c200ec49d086e1cd42da85090e5a0e1c288804b003610dc22e912106960e8c1c8801d0cae196461d84d7034a268a00ec4370c3a00742c0404b8036013c3f9844f0036013c3f98545086e191c3a7837f09321ed402584a9240602f442f404f893a197430581b70cb2195c2d9801b086e272c1ee8e8900e6448415084d7034a207c87588350559006e309801b24ee419c00d82bb0572183c32384370c3a1274284874d07ba13dc331822e80370aec15c801b009e01f40cd404f8572183c032879b0172013c4168fa3256d019600d82b9057601940cdc34b005d01960d881af05720aec0cd80651046387c05e80b90c8e1e3c1ce882d0f1a0aca0d8c1af0576183c2d9859b017a387c29686ab091106be15d860f035e166c03780bd1c3e1e3a0d7c2b90e12006c1044065886e13a42da8065110e37fc2e1419b88b6126c0cd845d035d006e0cd82b900ae014c230801b0cc6126c0d7c183031d006e010801b086e297433184610f3d066e15c808903360224307820d0f0e29cc3c880d19abe03420cdc6630159063e000884680571f3c56d401d8056008c0148771076a413c31f819b003a008c014818f036e23ea0cdc02b003a22ac3f3418f8c360ddc2aa88da83174b9c98581ff04aa393a037c06f1efa012c1eb40ff85f2307a037c06f01fe1e5c18f85ab1c2e156c30991dc81ff195c206886c80df02e4213804b80de1ee4025406f8096409c1ce85d70f2e385c019404b8c82063c02591d523be1e340c5404b80960c7c0c7806f08ca01d2037c0ff00960c7c19184a5017e01bc098925510d903fe0cd804b0646190432b861b00aa0b44252856d073249c4375861701fe) (ReplayFast.packedGroup 6 0x22c07b80170cc2186c30c861d0cbe077410281730c3e297c93a80110e6203e4157803e8173005c11a82331af102d604580ad017238841dd80b48173022c04480ad0756005c05c8ef71b021d9434a824501ee0eec7948131243e037c6ad8f2c8173022c07b8089015a0eec49a40b581ee022449a408b8c3618642b88089015a028c00b86610c3617f42fc86190c3a0eec1cd839d017215bc05d811d011635e47818e191cde3adc06482351eaa3bdc0608537016a3c1a045c0a3015a0eec1cd80b9017604742fe85f90ade0e742b180890cc2186c30c861d017a36346b08d711ad208cc04580c10a6e364405ac86500fe148423685851a1d022e6b48d711ac2005c2fc86010c32187416e8d810686022c16280b5206612145ad40c1834a107c0f140bd814602b41d583bb073602e405d811d0ac6022430d80cb047a1d9434a869d21da1a343b380bd03be032c00b865f04e63ba47598e151cd603549778f550312004c76e80b70e7611b477640bd84ae09e478b829d066a399a05dc563002e35746f48df51bc21f6442786950d2e43b489e8f171bca24bc00b8de904ae09a4001875f108a0fa41f18df68173005c30d856b25be38041028d5d1bd237d413f85e104ae2202056c61b0c32239a02cc059002e186c30e865f040a1fdc42d83950806012a051c61b1bfe35f400b8ef3047a028c30c861b015a187a058c9d306ce271a056c619014f000460d40a3802e0cfa049c3b11e6d00de01c80371d45020e00086ae80ff076437d406f800201ba00bc0010c3201fc00b82f4807f186c30c803e80ff186430d806f80de187a039cc13182216ec606406f85e61ca2036c61b0c3215c202bc0570e05014630d861907d9010e0218051150a2142021c0510c760144021909310a1002643880091805010e0378b67008601cc0378cb50c5a1ba4028919308fe01bc6508cb500da18646719213192e0c14365407380de1f42021c06f00e61f44021906100a1010e121806d008601bc56780ff00e701bc039807f0afe2b3a03fc24300da010e0218f0880e71f14028406f80e601bc207407380a203f40078577138101be2be80fc80db03f4331865b00de103c2c4806d138101be02886630cb64c3c2d4406da61616a2028c001184d00ce24881ec803b000431a803300da026c0758051003a2c92028c63500a22592036c6350c7a2cb4019857d12c900ce0198635249a18d431e857d165900ce019863508e500ce0198635003a15ea019c0330c6a3e92019c0330c6a014631e8577165900ce31a924c805f081c1d4402786160d6a011d14302e1006e00e913a801f008c50e801b23e20b941ea8605127a23ec2d584ab0c0602c4013838f22d20ff470b800f03fa04bc0de83cc801f006c00785ab0bd6418c2ee80e70629009e01090a1169e064c564402380ea006e012861b009e008c017860b0c0a1504985901307aa006c171906521f60cbc0194023805e02442d980b124ee186c31d80270046195c31a91fd06d9008e012863b20c616cc27e8091009e1454193834d10e24684028806d00de01cc011926480e716cc0588a15022d01be05e80c70fc101b618a803280a3418c25d80e70067014407d4027a30641ca00ec04f0079006e50a804f0b66186c00d801d004e02f40d280330a1e426c039906300da000404982e704420054037854101621912037c5dd165a159c801406d8c360e247a78541044500ce00e804f004a16cc28a803309fa21b2019c025003a145401380bd029e00be027886c804f009400e851b003a006c01280270a3219640364027804e4b942a180330745009e00e804f00362854013863907aa088c266832905b9009e50a8223004e013c00e801b06523d3a013c04f0175007650a804f004a16cc0dc801d00de144c00084cd04420c9477a85bd165a00bc4a580bb04e10076118801d123e009c03e92650a51009e2d981b904e60aa41df801d942a16cc11181b9003602f40cf81a3052e0074139807f0c0a009a03fc71124ed009e2f380c0803b247c02785b30a521c848fe87e105ce03d4430401b8146006c013861324ee0094041807f00de007428983cd014d028e309909d24ed020e30992770036009c2d986091142156c307802500fe020c101811901b2125c3a940838c2649dc48f8025025e04c422d84bd05c60ffc053407f942a3df4111804f01ca47f43f0926505ce03b40cf812e804f013c00d8a15004a008c05e82bd00de1eac28b401b8b66184c05892770ab6185450a804f004a028c03f8023004e020c05c80bd01e20af428c87db003623b4270838f05ae04641de88368147028c07980250a2a14142d9861324ee182430780ad019e1efc0128137025e11740f284fd0979033e30985b30fc203b443040ad8c12013c056906507be0b9a056c61324ee1824307861b0f7e033c171905b096602b405340cf8b66184c058804f004a053c1739271169e034a051c04f20c6033c17383df0145033e83185b30c2602c493b855b0c1e285402781410386035c15e80cf0b36043487280d103d60b4a068c89b01a204ba06bc0ed08ea035a0a0c4a50fc20ef4076813481e7067c012851a81e302f428d40c18bd628bc2ac40bb844a0b9c0008015165a02ec06092fc81a712f43fe40c18426306a05dca8f04262592050c4c904aa007c050804a809f050417280d321c6)))) (q (q (ReplayFast.packedGroup 6 0xb2001c0171bba37a41308002803f010c005861b0c32187453c8a7103b60d946038df480330044093800a80230044009c3bd0015004600886190086002c330861d0cbe004c78883ad1e32048c25e812901b605e42358e731c3a109c82283e90d8244f43e9908f1b71004e005861b0c3a301a008c00b077a1864008861b11cd004630d86190c3a107420b8043071a00bc788400b802e004c005801f002219842fc86010c32187432f85eb083a10841dd80311b1a35846c080191ae20b7405c82c50d11004e005801f075600442ef80170cc2197c210841d076a17ac01880131e463bec065823d011201ac34e868d1142174473d40138022005c32f85eb0046004c11d82351d2e4c0c75b4013803e005c0118e190cc2002c0088421083a197c2f580311dee00e41d580690d2a091487680191d6e1f0c00981e8804700e4330800b0022007c210841d002e197c2f580310756032c11e802300cd00c6338806480471a7401180198022005c32f801f0bd615ac21080190451008e3468011003e108400585df00463afc04485d11ab6399a011c0890d1a00442ef80cb04f60a8c19686010bf20b7400f84210016008c2e88f551ab63822011c61905ce3c3200fc01f00860ecc011402f800219ba011c01f08fe010c01180a31b09008e00f80110c3618741c6841700da015c6ae401f8046007c6c64023802e186c30e8059003e3c0c79b838d104a0d2c1f48dc7228608f41a38ea8803f002c29586190c3a11d425e400b803e002c02180370022186c30e8023082e0e340174023803e002c0218037004600be1d98092804700c400f802f001600dc00b86610c36187432f838d08060d2c95881670c4a450c011823d007e00cc6e38dfb007602bc741403f9d5201b46ee4031803e002c0218037002e0ecc781401f805e002c0288011002e198430d86190c3a17fc0958031071a18fc1fa8403082e134425e812508d6060c0ad801f1cde3bfc6f48e190e26392200fc00b0c3a186c01880510c3200441c684170696450c2018703003e005c011812b024a094c02280370be212f4235803f07d200bc02d818d047a018c3af86951b3a000c122928a80b7369411e875e80b30ec402140318016010c01b801100a200bc1d8812b002e186c30c861d1df639ec01883e9082e12f423581251c4a37d482286c1207e44f434d87d303ce05946e08ea302e63b0a018c12b1cf6063400b8efb0196186430e8031097a109c23581251c4a03546fa8dc10be241141228108806300c420590f71e6500c60958e7b0846005c77d805b0bbe022411e80311e4602fc0d08e5506a63ccc2608161024a37d2017c00b006e005c78380430c3618741d8823d1e7220941a5838d1b92450c1f4805880170eec1d580370022005c1da800b005e389479c8efb1e6e065c044846d019608f493280b7034203a472a402f802e17e42ff847d0826107421086610112358c93281850342134c826802f1e0e38647818e6f1c923bfc23685210c4d00be20986610bfe134c82680390bf211f400b865f0bd608f44278695048a00bc7168f4d1e82396c20585c5028e0b0c0fd8eca805f187420e86190de5002e2fc85ff08fa004420e8037002e186430e800b1dee027c794400b8bf217fc23e8011002e0ed420e80370c3218740058efb013e3cda005c011006e02b42fc85ff08fa104c20e80170c36186430e800b1c323c0c236807f004e0d9c0008cd8801700dc01c8011015a06642fc84d90bfe11f420e83ab0bbe198430d80cb047a09f4427888100161a7412b840b0cea0524017926f1d4a13442a7814c815b17e42ff847d0c3a107400b86191e0e3d3404fc23d0de5022e1d9804280db186430e8b8d08d626ba028c5f90bfe014423e83bb008600dc1d885f90bfe014423e83bb006e005c30d861d1de63c44412834b071a450c6dc83e902aa3a6a02cc3471d55014678e8e1d006e004430c861d00a2016423f8b8d026e04d41d58413053236e43ac8695048a220c3db8e4c80b3004401b80510c32187478c83bb0979014630d861d083a105c1c6804307623c4201bc6610bf2186430e85ff1b2235840288d8d08fa11b44d78d5d00b22e3401b853680b326bc6ae80110c36186430e841d082601fc0ac80271afa04746b4852124fa343c0b685e480a301441dd861d0022186425e84170c360e340418d8480a336442358d611afa0eec0cb80171af204ac0928d691aba033494586c70d1a42cc00b8d790022177c32f85eb00a2158c2b58d71017209ec9788f17053e35b42458d74806f04746be4011802e004404580ad016a00dc6bc8d8d1ada016411c806c806f022c05680b50022005c01b8f031d2e3bec11d854f00db186c30c861d0ae228044e6839d0b3100de05680b5002200dc1d5861b0c321874065823d00ce1a54876809f00da15c42b1839d0de610440008a010e62271c1b38ea325e23b0a036c0ad0756004405a8037019608f4033869d0cea01b42b1856b112a17847578f3d0a9e00042ce409f8022022c75480b51e6e153c11e861b0c32027a05ac3b50159028e1d683b11b19022e30d86190776239a02ccd6d0a9e3612022c017029636d46d482591b6100ce021861d006607e201fc0170196030c6da4037806e36140228d6c8023016400880b5060a028c00b861b0c32187c2e482e721760004180803e8023) (q (ReplayFast.packedGroup 6 0x39843a0800d000e4c8a006c4130cae00e40138413007200ac276800c800f195c00f8775000e032c02782ff0199013e3ba8657000a0114030400780a600743ba8025000e002c1f4807907a6013c06f806b09fe13c4261874b0d0a107404191f680d71dd4012806b0001013e3ba80250002107402740538eea0094000805300d7174c089857500d5014e3ba89690b5e02044b485af0eee0094029806b883a010a029c7750c7a044c2ba8000809f010c91a85750225009e01b8061000b16bc0028011054e105c21180a0800b009c153804f0b5e063c02f8037038a42ec054842701aa30f4025901f11820012013c02700f1014604a82f70181009e20990e3004e1e5c15385af084214044a080a100be005c0c3817725a6393a013c04f000214f43cb82a70faa014c20e90e3082610842db80bf01fa01ac0288187060a0e74005828101e6037c73280c9004e1b2c05b40fd8b5e108415384130141014e2d784210f2e02fc1538413063a014c05040fb85e60272000c0011f4d03e6000926680e70004039401b8002006a07ac001218d03ce000817481e3000423940ed80021d82075c001105503a6000886a801b000400640e780021ca2072c0010e79037e00088c881bb000433540d98002222206bc00122bd034e000882881a300045ef40cf80022c0a066c00114d5032e0008ae28193000466540c7800222c2062c0011265030e0008ac08183000455440bd80022a3a05dc00115e502e60008a7e816f000466740b58002304a059c0011a3d02c60008d40815f00045e340ad80023042051c0011699027e0008b3a813b00044c940978002252204ac00111bd024e000896480ff00044d3400380060f8a03dc575008501e60008a37181901de21c800a80db05743e6406b80be1582034c4d10015019e7db800a802b090400a80430b2e160c5968385071600ec1c583850482010c2cb8583165a022421284e3095a118c95892b30c9e040416a81e10fad00ee2d5804900760b9a024c3790a82013c49e85ab1002119c1d0403b81de1c7a01cc6350cae0c546f981b10b7a39842e982cf00720124238803a80cb0d84021405f8022195c32c865d0016017c032893b038a0f2c1a18345232e135c826817d02421b12032c05f038a01a404e8065038a1974033817d00be01a432c86030cae18340088121211e0d048f8806b050a20ec1408f1e80d7017c0e28069013a196c305908f0ab61974033817d02420d0418291f102460dc407b80110cb2180c32b860d0db6000478d92031f4e3ec40e386f302da0562033c05f038a01a404e860b0cb618348c58065211e47c4888855b00d60b7c74e83c500ce3c4a035c6590cae465c55740698cba196c2e190cf02fd017e32e81c500d2071432e86590cae00440af832d07960d0c3bf87e509ae0274134904d00d608740c0824b04820b2414a914b22fe017c6b981aa80d7071432e83430cae0f2c1a2812111dd01a6135807902fd019632c904d0f250046082811100d201ac008808300d601a40888011071a041403288e680d701a40278091092e01ec04a842880d30414273841d096e1fbc371800100d216cc985849721361e2c087839d0cfd01a6082841d00dd019e0008fa7260207dc0584065808a0374847824c80c7120c021405b8b5a005a014c029056d01462d7805080b3464c45c400380061ec2026c0030099015e0018f0e80a3000c6714049800602ca022c0031f4100fe001885c8077000c1e7403980064baa01bc003202500ce0019246805f000c37b402d805a0dec8bb802d095e464c72b860d0f3216d445c402d80024824423402b80060a4a011d1a5105d005e00186648027137c00540118006139c0e685b500ee404c04e85650cda025c86782090b85002e0d6802b005a464c23f800b002228743e2921324fa334418280130ad2064410a4011802e00dc01687c513ae008c017802b07d203140158023005e010c008811b13c900460168215035e064400840178056008c016800b006600bc0218b7b0f8a07141728b71068a47ac08d828d0e7246cc10a868f0eae06442f18016806f008c017804306c2112c1f4802d001600cc0e282e5068a00dc1c68039054e37cc1028227032a07d47ef40398056008c1f4802f084900de0168033005e010c0078df3044e005410985951a5500ae01681050015008e017802d001600cc01b802b004621d401c4023804600b40058033005e064401cc1c505ca484c08f87f9065605bc2b24037805e00b40079193001600cc0e282e51dc637cc1138205032a07d401b811f22d2048c115403783362b6a017c02d028600b48f8802d006e0cdc1d58049005e30fc8198039188a1204174802d001e00bc62683ab009216ec6254039805e00b401b800b2236180c46b8a50806f00b48f88037005e00b425d8315133615dc6244037805e00b48f88c46806718ec0164031826643e2017c2f105f22a72016c001251d008e5f282f31611007e0018f4680330d94021401796fa003c5c04013a3e2010c50e927d0f8a0b9450e8cdd19a2003c6f98ce119be47cc09f82148023003c4f3400b80160bcc469400b91e60c0454e40038026002c00b865f002215240014011a5ee002a001c00b211e002c0088121025a006402180010cc2186430e8183003e000c0118e631b523aa40b48687135d008e000861b0c32) (ReplayFast.packedGroup 6 0x30aa03ec01b185d01e600d8c2c80ef006c628407380362aea038c01b129d01be00d8ab880d7006c561406980363152033c01b121d018600d8c6280bf006c541405d80362d5a02dc01b1339016600d8a5280ab006c52a40518036317a027c01b18d5012e00d8c648093006c62c404180362cf201fc01b12f900f600d8ba48077006c5d0403980360bcc4a74035a63e0002019c4bb000100be00d8cbc805b47f4000402b8036055a014c4b30001009e8318000804b050c00040238c760002010c4a70001007e00d886c803b40cc00dc05d0001005e0dd88fc8027014c009805a802337cc00040038002416c3038011000a000a00ac0210001004600084eb00b1000e00083dd0cc631a432683e51d1a464c156800300223d2c02588c104ed00460008003055a01c43318041000e008418a8247011e0ea43fb8011002a012410d40158002464c2bb80a4802300048c98315099e00040039193206200048c988e90f4e1f1c6b7400d8caa0002001c001066e003c2124001807a0044000801f00050006107801b00220104006803b001a005c0068001002201040128095002a03cc17980e3017a02443ee400d80020044020800d00450006008802d004a0054006801d008201e41078033236a000429e82f300e600e2012c011004a01dc888818e804b083c008800d008200cc1798023811a034405a80730145005600a80230b66083a011c00d00dd0056008801d001a008c012805300ee00bc0388041084a361c00a806707760baa012c2df004600440208095048e009c03c83d3050e4012011c00d00220104274802d00450076008801d041e16cc5a7801100820ea200ac0770029007600e80030022007e274803f041d00761078033003e00042c480fa8023083c0088033000600fc276818e8023063c0088657000600dc107401185e6007401e820f0022007c2ef808d016a0394068807305d1007600f80fb0afa0144089401785e6027a001c04f01b2083c03c8061000611ac01480070cae015406580bb179a464400b85b30c3d000e00f820f009e00ec02782f300f20094014818f0176034c065805f007a007426c83210e1e16dc32b82a5006a000c015818b000100ae1b3802a8007394c035800b000500ae1e991f7169648ea012c0290176032c278802b086601e40128893073a044a014c04f008200a401dc2f3019d00a6034802900ee4444030851f000e1092014c06909d6041c01e81c502fa1b7c3ca86d700c2195c01d930b013209b485d88eb14ca02048888028807713ac08381c502fa04ec21e84b1007501a606c804e80c300f410780550036038a02ac2f3009f083c01e801b009e044c00380ad0afa0272027c04f000e02b404e8051873a0182027c079015e063c003865701ce0344046930b128e002c07291908047008c212404980aa13e44da402587a60092020d0671c4e063a01dc0910989005e0058016806b01f4228402580ca1dcc49891f6803700440c74005800a19f48114005800a006c1c0838b11cd006e002801b070a0dfc9568089213a00ec21480250ea203540d98102804b001400d837f004a00d4271930b0e0a1e54054806101b900ee1c2837f204610a407080d5039603bc14d85570d2500d6811801b06f20dfc0128005011200d41738457027a49c41d08e9108cd00d600d837f000a0e14959909d06f2009404484ad08ae285401a8ffb01163de200dc001004a00ec04185890036025c1818049018d006e000803b0106408c0128145003600440198589014d006e8118025000200ec0418145000a006c019403b80820014012803b000a009405c8303018a01261ac807480830014473403b813603ac18080110189009600280a1076a239a00dc30101d900560388068800b0ed400a8001012603d400a8001012600140274015a046434c028801500360014054401b80fe0be400d4015804a408c869838521f647641c5909d000e012402080150466192c924824b00750106811808903ba1dfc020832925b5012681190d300a239f48ec909d233202ac02440a9812e0c0c06340a381220ba2050c37f0bd1025606b80b109e602ca001c63d0cae000c03440438b06010a049c58f008502462438042810b123402140838b0e010a040c4bf2129002e270800a80e31374005406b887e002a029c6590015007e00f80f0806700cc00f809a8067177c019861e809b1204174403380a6027c019801f031e00f404d804d00bf017c089404d8022038c060854100d602ec21c90670216033c8ae804d06f20c4c08a80bc80d7026c06580110b66112c03586b3236601c41ce804310f20d841f98455010a03dc0e28e9880e3112c067815903e501ae225809301c61d5c030839d019e056489640618b2a010a02fc57d012501360b18443008500ce00f800b0b66027c04d804d01c6063c01e805f0065014e10880530136027c071804d001606dc4f84053800a030c17880c080a3001c0e1404f81f2025a026c0790bda032c45b809100a1008601083c70a4a416a010c0db00e2418c0109014800f001c3209211003d001e00f863520ca001c00f8635009900e605780a3242a0342015c50d0015009e05782f30195007e01e800d800a083a003c28b041e001c98381b524ca00e2003c5d3000e074c03a4007800e003431e9064801b003498380e8801b1f5410740078b7a))) (q (ReplayFast.packedGroup 5 0x1aa401a895f007a107400180050022001c354802512ae255402680e2800b014c0108005003e00d458f400580220084029800f163e026c0488007164e008c05b8009000a038a010c0170042038c0298043003e10745914021805a010a002c00300a600440038b2715d6008403c8afb05f634cc09c8a25001a0012016c02d00a6007c0088007004a2c9c57d803d05d100b6016800308fe014c0088097001e02543018aeb15f612040718045034d00b6029802d003e2892029c057012500b617d8020805313d48374021804200060038000802b014c00a4021803e01bc0148073004601ac02f80030122026c05e80a508fe008404e402980de15dc038401f801e004200bc5df002301d4057802f0afa02e4008801f017e005a00fc02f015e16240584017800608042d98e3f069600d41c74011815e00bc2c48075005e02c43b5857d0171002e354925100e100160018016800300b400f86570022000421240038052000c04b8607000a0f72004c07b0cce021c048809b017a0294004807908fe00a4045809d061e0be4071856915ce0064165800a813b020400e80190862414434c91b3013a024c038409d8bee14f45a080688117021c05e809b08fe01e4333807b01160204055856900ed022e04d847f061e0be4071856915f5021e01e80b880f7006c2bc805e80370be400d403d804601ec01e85c7001e25dc2bb8b8880f7008c01e85c1151a00f403d8023011501ee02180578142029201ec03d0b8e021a01ec03d042600ba01ec2f90079015600c853b00c618ba01ec03d00f600f429d82b50c52015416387070f0610bc02b801d0862023e012808080af158c047800320460f7202ac03d0aee0bfc29d82b50586171c2e086290cce19a404f80bb013a0074047800300ae015204ec025010210c43c1873f08de120420e805a807b170417c80b1001e0bcc01e400d900a003203cc0ad001900fe04e800c807300e401f400d816a0032005c0a305fa015c00588d0802b002c02b4011806e01d2006c011001a00cc00a830907460e9c1ab93110165019600386a88083007400c806500f1006e179804080031dd400040098036002205fc01b035102f69198000801f003c00040bb8036074205cc01b02a502de40a8000816b318400040b388820002058c01b066102be00d833a80eb006c03a40ad80361332055c01b03e102a624f8000814f48bc00040a5a0ca0002051c01b143d02862928000813f006c2df409da2ea000204dc3150001026625a8000812f416c00040958c720002048c6370001023e2578000811b006c618408b803625aa044c01b18a5020e00d890c8103006c16c407f8036) (q (ReplayFast.packedGroup 4 0x400e800700ea0054007801b00fa0224018804a8037000c0128081003a026c23f90510e6646cc3a2801b00fe0124841806880372d045b9808d07a6013a007c003001602c400e800706ce00d403e4009800e0014053809900c2025c3018008801702c404980388013002402282ff00b1002600380050602020a003c023003e006c00780090ac6017410980070cae00fc05582271d81001e00d8007003e002400580210052003c00180770ac601741098027003a12040474029808a0042003c00b0042003c00d8009003e017410985630022009c0198007002a10740128051044e01dc12384f51fe1009e001801d0022001c00a8051044e011c022803700ee010404280288043007c00481a680370be4002400f80120014008800f08ed002e004801f037d0026001801d000a0024011801a8013002c2bb8008801715dc010853b000a0044012800b086200aa005c025007a18c415a878300161e8c040841d0ede016a010c0050042009c0154021800a0ad402a400b807a488c918400980ca0042002c011000a00840548957005a073c001800512aa0024007895d0032018c828873319ce001c354862b002a002c2d3402d800a1ac2010c0050d62001400881cf000600144aa800901c6021400386a9001e257400c8029002900260028011000e) (ReplayFast.packedGroup 2 0x3e001417c8003000a00740588001005e07dc00380910022025c23f8009006a006418080671a46004a004c075000e0244000800d012d001e003800505e600ea000c017002200040058035000e01b2000c0030016009404080b10012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38962 : (runProg 6 (evenMask 217) (s38962,get4 s38962 0) p38962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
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
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h75 h76 h84 h87 h90 h93 h99 h103 h104 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s38962 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4260 u90 90) u93 93),(R Z7737 u28 28),(R u1 Z3 1)⟩,⟨Z909,(R Z5181 u84 84),Z909,Z909⟩,⟨(R u104 Z1962 104),(R Z5576 u93 93),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2953 121),Z6166,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4556,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5313 u90 90) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2243,(R Z5668 u117 117),Z2243,Z2243⟩,⟨Z3320,Z6328,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z470 76),(R Z4978 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5387 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2428,Z5793,Z2428,Z2428⟩,⟨Z3569,Z6512,Z3569,Z3569⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5104 u84 84) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1753,Z5485,Z1753,Z1753⟩,⟨(R u52 Z2675 52),Z5994,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3830,Z6885,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4300 u90 90) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5200 u90 90),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u104 Z2075 104),(R Z5594 u117 117),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u57 Z3019 57),(R Z6198 u75 75),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z295,(R Z4904 u84 84),Z295,Z295⟩,⟨Z1206,(R (R Z5334 u90 90) u93 93),Z1206,Z1206⟩,⟨(R u76 Z2275 76),Z5688,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3372,Z6368,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z586 76),Z5035,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1589,(R (R Z5404 u90 90) u117 117),Z1589,Z1589⟩,⟨Z2461,Z5817,Z2461,Z2461⟩,⟨Z3661,(R Z6568 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z745 71),(R Z5122 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u103 103),(R Z5516 u93 93),(R (R u99 (R Z1813 u67 67) 99) u103 103),(R (R u99 (R Z1813 u67 67) 99) u103 103)⟩,⟨(R u52 Z2692 52),Z6038,(R u52 Z2692 52),(R u52 Z2692 52)⟩,⟨Z3881,Z6923,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4388 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1027,(R Z5230 u93 93),Z1027,Z1027⟩,⟨(R u121 Z2123 121),Z5618,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3057 121),Z6242,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z334,(R Z4933 u117 117),Z334,Z334⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5350 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2310,Z5710,Z2310,Z2310⟩,⟨Z3424,Z6416,Z3424,Z3424⟩⟩,⟨⟨Z615,(R Z5066 u84 84),Z615,Z615⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5422 u93 93),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2535 121),Z5852,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3719,Z6658,Z3719,Z3719⟩⟩,⟨⟨Z794,(R Z5138 u84 84),Z794,Z794⟩,⟨(R u104 Z1855 104),(R Z5534 u93 93),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2830,Z6070,Z2830,Z2830⟩,⟨Z4116,(R Z7097 u28 28),Z4116,Z4116⟩⟩⟩,⟨⟨⟨Z141,Z4432,Z141,Z141⟩,⟨Z1088,Z5251,Z1088,Z1088⟩,⟨Z2183,(R Z5643 u117 117),Z2183,Z2183⟩,⟨(R u126 Z3205 126),Z6292,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4951 u90 90),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1427,(R (R Z5369 u90 90) u117 117),Z1427,Z1427⟩,⟨(R u126 Z2384 126),Z5765,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3501,Z6462,Z3501,Z3501⟩⟩,⟨⟨Z653,(R (R (R Z5084 u84 84) u90 90) u117 117),Z653,Z653⟩,⟨Z1723,Z5445,Z1723,Z1723⟩,⟨(R Z2612 u116 116),(R Z5962 u75 75),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3780,Z6780,Z3780,Z3780⟩⟩,⟨⟨(R u65 Z845 65),(R Z5163 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1919 u103 103),(R Z5558 u93 93),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u52 Z2885 52),Z6118,(R u52 Z2885 52),(R u52 Z2885 52)⟩,⟨(R Z4187 u84 84),(R Z7568 u28 28),(R Z4187 u84 84),(R Z4187 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4271 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5185 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1975,(R Z5580 u93 93),Z1975,Z1975⟩,⟨(R u121 Z2957 121),(R Z6174 u75 75),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z267,Z4596,Z267,Z267⟩,⟨(R u7 Z1148 7),(R Z5322 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2248,Z5673,Z2248,Z2248⟩,⟨Z3324,Z6340,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z481 76),Z4983,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1555,(R Z5391 u90 90),Z1555,Z1555⟩,⟨Z2434,Z5797,Z2434,Z2434⟩,⟨Z3575,Z6524,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5108 u84 84) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1757,(R Z5495 u117 117),Z1757,Z1757⟩,⟨(R u52 Z2679 52),Z6006,(R u52 Z2679 52),(R u52 Z2679 52)⟩,⟨Z3840,Z6889,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4308 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z969 u67 67) u87 87),(R (R Z5204 u90 90) u117 117),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u104 (R Z2079 u103 103) 104),Z5598,(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨(R u57 Z3029 57),(R Z6210 u75 75),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4909 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1224,(R (R Z5338 u90 90) u93 93),Z1224,Z1224⟩,⟨Z2279,(R Z5694 u117 117),Z2279,Z2279⟩,⟨Z3378,Z6386,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z590 76),(R Z5047 u117 117),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1603 u87 87) u93 93),(R (R Z5408 u90 90) u117 117),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨(R u104 Z2482 104),(R Z5828 u117 117),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3668,Z6586,Z3668,Z3668⟩⟩,⟨⟨Z758,(R Z5126 u84 84),Z758,Z758⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u103 103),(R Z5520 u93 93),(R (R u99 (R Z1817 u67 67) 99) u103 103),(R (R u99 (R Z1817 u67 67) 99) u103 103)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6046,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3886,Z6960,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4399 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1046,(R Z5234 u93 93),Z1046,Z1046⟩,⟨Z2131,Z5627,Z2131,Z2131⟩,⟨Z3071,Z6250,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z339 7),(R Z4939 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1365 u28 28),(R Z5355 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5723,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3430,Z6428,Z3430,Z3430⟩⟩,⟨⟨Z623,(R Z5071 u84 84),Z623,Z623⟩,⟨(R u1 Z1666 1),(R Z5426 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),(R Z5858 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3737,Z6670,Z3737,Z3737⟩⟩,⟨⟨Z798,(R Z5148 u84 84),Z798,Z798⟩,⟨Z1871,(R Z5542 u93 93),Z1871,Z1871⟩,⟨Z2837,Z6090,Z2837,Z2837⟩,⟨(R (R Z4127 u84 84) u90 90),Z7294,(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4460,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1108,Z5256,Z1108,Z1108⟩,⟨Z2188,(R Z5648 u117 117),Z2188,Z2188⟩,⟨Z3231,Z6300,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z398 1),(R Z4966 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1449 30),(R Z5375 u90 90),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u126 Z2391 126),Z5772,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3517,Z6478,Z3517,Z3517⟩⟩,⟨⟨Z663,(R (R Z5088 u84 84) u93 93),Z663,Z663⟩,⟨Z1734,Z5452,Z1734,Z1734⟩,⟨(R u99 Z2655 99),Z5970,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3801,(R Z6796 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z853 65),(R Z5167 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,(R (R Z5562 u93 93) u117 117),Z1924,Z1924⟩,⟨(R u104 Z2920 104),Z6126,(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨(R Z4200 u93 93),(R Z7591 u28 28),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4280 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z922,(R (R Z5189 u84 84) u117 117),Z922,Z922⟩,⟨(R u104 Z2067 104),(R Z5584 u93 93),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2961 121),(R Z6182 u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z271,Z4648,Z271,Z271⟩,⟨Z1193,(R Z5326 u90 90),Z1193,Z1193⟩,⟨Z2256,Z5679,Z2256,Z2256⟩,⟨Z3337,Z6352,Z3337,Z3337⟩⟩,⟨⟨(R Z515 u12 12),Z4989,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1564,(R Z5396 u90 90),Z1564,Z1564⟩,⟨Z2443,Z5802,Z2443,Z2443⟩,⟨Z3610,(R Z6538 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5112 u84 84) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1761,Z5508,Z1761,Z1761⟩,⟨(R u52 Z2683 52),Z6018,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3860,Z6893,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z35,Z4364,Z35,Z35⟩,⟨Z976,Z5210,Z976,Z976⟩,⟨(R u57 Z2086 57),Z5607,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),(R Z6222 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4919 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1232 u87 87),(R Z5342 u90 90),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u76 Z2283 76),Z5699,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3386,Z6400,Z3386,Z3386⟩⟩,⟨⟨(R u76 (R Z594 u75 75) 76),(R Z5053 u117 117),(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨(R u30 Z1609 30),(R (R Z5412 u90 90) u117 117),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u104 Z2491 104),(R Z5834 u117 117),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3677,Z6600,Z3677,Z3677⟩⟩,⟨⟨(R Z780 u12 12),(R Z5130 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u52 Z1834 52),(R Z5524 u93 93),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u126 Z2815 126),Z6054,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4060 u90 90),(R Z6997 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4407 u93 93) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5239,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5632,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z6258,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4943 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1376,(R (R Z5359 u90 90) u117 117),Z1376,Z1376⟩,⟨Z2342,Z5753,Z2342,Z2342⟩,⟨Z3446,Z6446,Z3446,Z3446⟩⟩,⟨⟨Z632,(R (R Z5076 u84 84) u90 90),Z632,Z632⟩,⟨(R u65 Z1695 65),Z5432,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5868,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3753,Z6698,Z3753,Z3753⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5153 u84 84) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1877,(R Z5548 u93 93),Z1877,Z1877⟩,⟨Z2850,(R Z6102 u75 75),Z2850,Z2850⟩,⟨(R Z4144 u84 84),Z7412,(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4491,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1124 u94 94),Z5275,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2216,Z5652,Z2216,Z2216⟩,⟨Z3257,Z6308,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z430 65),(R Z4970 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5379 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2401,Z5776,Z2401,Z2401⟩,⟨Z3524,Z6492,Z3524,Z3524⟩⟩,⟨⟨Z685,(R Z5094 u84 84),Z685,Z685⟩,⟨Z1740,Z5473,Z1740,Z1740⟩,⟨(R u52 Z2667 52),Z5978,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3808,(R Z6808 u28 28),Z3808,Z3808⟩⟩,⟨⟨Z866,(R Z5171 u84 84),Z866,Z866⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5567 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z6134,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4224,Z7627,Z4224,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4288 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R Z5195 u90 90),Z941,Z941⟩,⟨(R u104 Z2071 104),Z5590,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6190 u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z290,Z4684,Z290,Z290⟩,⟨Z1199,(R (R Z5330 u90 90) u93 93),Z1199,Z1199⟩,⟨Z2270,(R Z5683 u117 117),Z2270,Z2270⟩,⟨Z3353,Z6360,Z3353,Z3353⟩⟩,⟨⟨Z519,Z5000,Z519,Z519⟩,⟨Z1578,(R Z5400 u90 90),Z1578,Z1578⟩,⟨(R Z2451 u103 103),Z5809,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3632,(R Z6554 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z725 7),(R Z5118 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 Z1793 99),(R Z5512 u93 93),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u52 Z2687 52),Z6030,(R u52 Z2687 52),(R u52 Z2687 52)⟩,⟨Z3866,Z6900,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4375 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u52 Z983 52),(R Z5226 u93 93),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u121 Z2115 121),Z5611,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3047 121),Z6234,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4924,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R Z5346 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2287 76),Z5705,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3415,Z6408,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z598 76),(R Z5061 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1638,(R Z5416 u90 90),Z1638,Z1638⟩,⟨Z2507,Z5841,Z2507,Z2507⟩,⟨Z3712,Z6618,Z3712,Z3712⟩⟩,⟨⟨Z787,(R (R Z5134 u84 84) u117 117),Z787,Z787⟩,⟨(R u99 Z1848 99),(R (R Z5528 u93 93) u117 117),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2826,(R Z6062 u28 28),Z2826,Z2826⟩,⟨Z4072,Z7059,Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4416 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,Z5245,Z1077,Z1077⟩,⟨Z2171,Z5637,Z2171,Z2171⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6272,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4947 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1391 u75 75),(R Z5363 u90 90),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2347,Z5759,Z2347,Z2347⟩,⟨Z3471,(R Z6454 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z5080 u84 84) u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1703 65),(R Z5439 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2607 u116 116),Z5954,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3760,Z6718,Z3760,Z3760⟩⟩,⟨⟨(R u1 Z817 1),(R Z5158 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,(R Z5552 u93 93),Z1893,Z1893⟩,⟨(R (R (R Z2875 u87 87) u103 103) u117 117),Z6110,(R (R (R Z2875 u87 87) u103 103) u117 117),(R (R (R Z2875 u87 87) u103 103) u117 117)⟩,⟨(R Z4168 u84 84),Z7498,(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4543,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z5301,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 Z2226 99),Z5663,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R Z3261 u128 128),Z6316,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z459,(R Z4974 u93 93),Z459,Z459⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5383 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2413,Z5786,Z2413,Z2413⟩,⟨Z3547,Z6500,Z3547,Z3547⟩⟩,⟨⟨Z696,(R Z5100 u84 84),Z696,Z696⟩,⟨Z1746,Z5480,Z1746,Z1746⟩,⟨(R u52 Z2671 52),Z5986,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3823,(R Z6829 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z882,(R Z5177 u84 84),Z882,Z882⟩,⟨(R u104 Z1953 104),(R Z5572 u93 93),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2949 121),Z6148,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4244,(R Z7688 u28 28),Z4244,Z4244⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4263 u90 90),(R Z7740 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5182 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1963 104),(R (R Z5577 u93 93) u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2954 121),Z6168,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4564,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5314 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2244,Z5669,Z2244,Z2244⟩,⟨Z3321,Z6334,Z3321,Z3321⟩⟩,⟨⟨Z473,Z4979,Z473,Z473⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5388 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2430,Z5794,Z2430,Z2430⟩,⟨Z3570,Z6518,Z3570,Z3570⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5105 u84 84) u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1754,Z5486,Z1754,Z1754⟩,⟨(R u52 Z2676 52),Z5996,(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z3835,Z6886,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4303 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5201 u90 90),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u104 Z2076 104),Z5595,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z3020 57),(R Z6200 u75 75),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z296,(R (R Z4905 u84 84) u90 90),Z296,Z296⟩,⟨Z1207,(R (R Z5335 u90 90) u93 93),Z1207,Z1207⟩,⟨Z2276,Z5691,Z2276,Z2276⟩,⟨Z3373,Z6370,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z587 76),Z5042,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1598,(R Z5405 u90 90),Z1598,Z1598⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5819 u117 117),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3663,Z6570,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5123 u84 84) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R Z5517 u93 93) u117 117),(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,⟨Z2735,Z6040,Z2735,Z2735⟩,⟨Z3882,Z6934,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4391 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,(R (R Z5231 u93 93) u117 117),Z1032,Z1032⟩,⟨(R u121 Z2125 121),Z5619,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3058 121),Z6244,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4935,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,(R Z5351 u90 90),Z1341,Z1341⟩,⟨(R (R Z2316 u46 46) u61 61),Z5711,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3425,Z6418,Z3425,Z3425⟩⟩,⟨⟨Z618,(R Z5067 u84 84),Z618,Z618⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5423 u93 93),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2541 121),Z5854,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3732,Z6660,Z3732,Z3732⟩⟩,⟨⟨(R u76 Z795 76),(R Z5142 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u104 Z1857 104),(R Z5537 u93 93),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2831,Z6078,Z2831,Z2831⟩,⟨(R Z4121 u84 84),Z7148,(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4436,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u30 Z1090 30),Z5252,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2185,Z5644,Z2185,Z2185⟩,⟨(R u126 Z3207 126),Z6294,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z387,(R Z4952 u93 93),Z387,Z387⟩,⟨(R u76 Z1430 76),(R Z5371 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2386 126),Z5766,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3503,Z6464,Z3503,Z3503⟩⟩,⟨⟨Z654,(R (R Z5085 u84 84) u90 90),Z654,Z654⟩,⟨Z1724,Z5447,Z1724,Z1724⟩,⟨Z2613,(R Z5964 u75 75),Z2613,Z2613⟩,⟨Z3782,Z6782,Z3782,Z3782⟩⟩,⟨⟨(R u65 Z847 65),(R Z5164 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z5559 u93 93),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6120,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,⟨(R Z4191 u90 90),(R Z7578 u28 28),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4275 u90 90),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5186 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R (R Z5581 u93 93) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2958 121),(R Z6176 u75 75),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z268,(R Z4636 u117 117),Z268,Z268⟩,⟨(R u7 Z1149 7),(R (R Z5323 u90 90) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2250,Z5674,Z2250,Z2250⟩,⟨Z3325,Z6346,Z3325,Z3325⟩⟩,⟨⟨Z484,Z4985,Z484,Z484⟩,⟨Z1557,(R (R Z5393 u90 90) u117 117),Z1557,Z1557⟩,⟨Z2437,(R Z5798 u117 117),Z2437,Z2437⟩,⟨Z3579,Z6532,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5109 u84 84) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1758,Z5498,Z1758,Z1758⟩,⟨(R u52 Z2680 52),Z6008,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3854,Z6890,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4313 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z971,(R Z5205 u90 90),Z971,Z971⟩,⟨(R u104 (R Z2080 u103 103) 104),Z5601,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u57 Z3030 57),(R Z6212 u75 75),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4915 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1228,(R (R Z5339 u90 90) u93 93),Z1228,Z1228⟩,⟨Z2280,Z5695,Z2280,Z2280⟩,⟨Z3382,Z6390,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z591 76),Z5048,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1605 u87 87) u93 93),(R Z5409 u90 90),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨(R u104 Z2485 104),Z5829,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3671,Z6588,Z3671,Z3671⟩⟩,⟨⟨Z772,(R Z5127 u84 84),Z772,Z772⟩,⟨Z1818,(R Z5521 u93 93),Z1818,Z1818⟩,⟨(R u126 Z2809 126),Z6048,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4052 u84 84),(R Z6961 u28 28),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4403 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1047,Z5235,Z1047,Z1047⟩,⟨Z2136,(R Z5628 u117 117),Z2136,Z2136⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6252,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4940 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1368,(R Z5356 u90 90),Z1368,Z1368⟩,⟨Z2325,Z5736,Z2325,Z2325⟩,⟨Z3441,Z6434,Z3441,Z3441⟩⟩,⟨⟨Z625,(R Z5072 u84 84),Z625,Z625⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5427 u93 93) u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2556 u117 117),Z5860,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3738,Z6672,Z3738,Z3738⟩⟩,⟨⟨Z799,(R Z5150 u84 84),Z799,Z799⟩,⟨Z1873,(R Z5544 u93 93),Z1873,Z1873⟩,⟨Z2839,Z6092,Z2839,Z2839⟩,⟨(R (R Z4128 u84 84) u90 90),Z7295,(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4464,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1114,Z5266,Z1114,Z1114⟩,⟨Z2189,(R Z5649 u117 117),Z2189,Z2189⟩,⟨(R (R Z3232 u61 61) u64 64),Z6302,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4967 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1450 30),(R Z5376 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2393 126),Z5773,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3519,Z6480,Z3519,Z3519⟩⟩,⟨⟨Z679,(R Z5089 u84 84),Z679,Z679⟩,⟨Z1735,Z5458,Z1735,Z1735⟩,⟨(R u99 Z2658 99),Z5972,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3803,Z6803,Z3803,Z3803⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5168 u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,(R Z5563 u93 93),Z1931,Z1931⟩,⟨(R (R Z2926 u116 116) u128 128),Z6128,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨Z4208,(R Z7593 u28 28),Z4208,Z4208⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4283 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,(R Z5190 u84 84),Z926,Z926⟩,⟨(R u104 Z2068 104),(R Z5586 u93 93),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u121 Z2962 121),(R Z6184 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z272,Z4652,Z272,Z272⟩,⟨Z1195,(R (R Z5327 u90 90) u93 93),Z1195,Z1195⟩,⟨Z2259,Z5680,Z2259,Z2259⟩,⟨Z3341,Z6354,Z3341,Z3341⟩⟩,⟨⟨(R Z516 u12 12),Z4990,(R Z516 u12 12),(R Z516 u12 12)⟩,⟨Z1566,(R Z5397 u90 90),Z1566,Z1566⟩,⟨Z2446,Z5804,Z2446,Z2446⟩,⟨Z3611,(R Z6540 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5113 u84 84) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1762,(R Z5509 u93 93),Z1762,Z1762⟩,⟨(R u52 Z2684 52),Z6020,(R u52 Z2684 52),(R u52 Z2684 52)⟩,⟨Z3861,Z6895,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4369 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u52 Z977 52),(R Z5222 u93 93),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u57 Z2089 57),Z5608,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z6224 u75 75),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4920 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5343 u90 90),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u76 Z2284 76),Z5700,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3388,Z6402,Z3388,Z3388⟩⟩,⟨⟨(R u76 (R Z595 u75 75) 76),Z5054,(R u76 (R Z595 u75 75) 76),(R u76 (R Z595 u75 75) 76)⟩,⟨Z1614,(R (R Z5413 u90 90) u117 117),Z1614,Z1614⟩,⟨(R u104 Z2495 104),Z5836,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3707,Z6606,Z3707,Z3707⟩⟩,⟨⟨Z782,(R Z5131 u84 84),Z782,Z782⟩,⟨(R u52 Z1838 52),(R Z5525 u93 93),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u126 Z2816 126),Z6056,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4067 u93 93),(R Z7037 u75 75),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4408 u93 93) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5242,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5633,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3121 u116 116),Z6260,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4944 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1388 u75 75),(R Z5360 u90 90),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2344,Z5754,Z2344,Z2344⟩,⟨Z3447,Z6448,Z3447,Z3447⟩⟩,⟨⟨Z638,(R (R Z5077 u84 84) u90 90),Z638,Z638⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5433,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2593,(R Z5869 u117 117),Z2593,Z2593⟩,⟨Z3756,Z6700,Z3756,Z3756⟩⟩,⟨⟨Z808,(R Z5155 u84 84),Z808,Z808⟩,⟨Z1879,(R Z5549 u93 93),Z1879,Z1879⟩,⟨Z2856,(R Z6104 u75 75),Z2856,Z2856⟩,⟨(R Z4147 u84 84),(R Z7413 u28 28),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨Z194,Z4504,Z194,Z194⟩,⟨(R Z1126 u94 94),(R Z5288 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u99 Z2217 99),Z5657,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R Z3258 u128 128),(R Z6310 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4971 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5380 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2402,Z5777,Z2402,Z2402⟩,⟨Z3525,(R Z6494 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z689,(R Z5095 u84 84),Z689,Z689⟩,⟨Z1741,Z5474,Z1741,Z1741⟩,⟨(R u52 Z2668 52),Z5980,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3818,Z6815,Z3818,Z3818⟩⟩,⟨⟨Z875,(R Z5172 u84 84),Z875,Z875⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5568 u93 93) u117 117),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2946 57),Z6136,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4231,Z7631,Z4231,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4291 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z942,(R Z5196 u90 90),Z942,Z942⟩,⟨(R u104 Z2072 104),Z5591,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6192 u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z292,Z4700,Z292,Z292⟩,⟨Z1200,(R (R Z5331 u90 90) u93 93),Z1200,Z1200⟩,⟨Z2271,Z5685,Z2271,Z2271⟩,⟨Z3355,(R Z6362 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z583 76),Z5019,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1579,(R Z5401 u90 90),Z1579,Z1579⟩,⟨(R Z2452 u103 103),Z5810,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3633,(R Z6556 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z733 71),(R Z5119 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u99 Z1794 99),(R Z5513 u93 93),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u52 Z2689 52),Z6032,(R u52 Z2689 52),(R u52 Z2689 52)⟩,⟨Z3868,(R Z6901 u75 75),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4376 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u52 Z986 52),(R Z5227 u93 93),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u121 Z2117 121),(R Z5613 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z6236,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4929,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R Z5347 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2288 76),Z5706,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3417,(R Z6410 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z599,(R Z5063 u84 84),Z599,Z599⟩,⟨Z1640,(R Z5417 u90 90),Z1640,Z1640⟩,⟨(R u57 Z2509 57),Z5842,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3713,Z6620,Z3713,Z3713⟩⟩,⟨⟨Z788,(R Z5135 u84 84),Z788,Z788⟩,⟨(R u104 (R u99 Z1849 99) 104),(R Z5529 u93 93),(R u104 (R u99 Z1849 99) 104),(R u104 (R u99 Z1849 99) 104)⟩,⟨Z2827,(R Z6064 u28 28),Z2827,Z2827⟩,⟨Z4092,Z7070,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4420 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u30 Z1078 30),Z5246,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2173,Z5638,Z2173,Z2173⟩,⟨(R u126 Z3197 126),Z6278,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4948 u90 90) u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1392 u75 75),(R Z5365 u90 90),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u126 Z2377 126),Z5761,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,(R Z6456 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5081 u84 84) u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1704 65),Z5441,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2608 u116 116),Z5956,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3762,Z6720,Z3762,Z3762⟩⟩,⟨⟨(R u1 Z823 1),(R Z5159 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,(R Z5554 u93 93),Z1894,Z1894⟩,⟨(R (R Z2876 u87 87) u103 103),Z6112,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,⟨(R Z4172 u84 84),Z7500,(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4544,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z5305,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 Z2232 99),Z5665,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3317,Z6318,Z3317,Z3317⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4975 u93 93) u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5384 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2417,Z5789,Z2417,Z2417⟩,⟨Z3548,Z6502,Z3548,Z3548⟩⟩,⟨⟨(R Z699 u94 94),(R Z5101 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1749,Z5481,Z1749,Z1749⟩,⟨(R u52 Z2672 52),Z5988,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3824,(R Z6839 u28 28),Z3824,Z3824⟩⟩,⟨⟨Z885,(R Z5178 u84 84),Z885,Z885⟩,⟨(R u104 Z1954 104),(R (R Z5573 u93 93) u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2950 121),Z6154,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4248,(R Z7693 u28 28),Z4248,Z4248⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4264 u90 90),(R Z7756 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5183 u84 84) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1965 104),(R Z5578 u93 93),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2955 121),(R Z6170 u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z247,Z4568,Z247,Z247⟩,⟨(R u7 Z1145 7),(R Z5317 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2245,Z5670,Z2245,Z2245⟩,⟨Z3322,Z6336,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z477 76),Z4980,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1553,(R Z5389 u90 90),Z1553,Z1553⟩,⟨Z2431,Z5795,Z2431,Z2431⟩,⟨Z3572,Z6520,Z3572,Z3572⟩⟩,⟨⟨Z705,(R (R Z5106 u84 84) u93 93),Z705,Z705⟩,⟨Z1755,Z5487,Z1755,Z1755⟩,⟨(R u52 Z2677 52),Z5998,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3837,Z6887,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4304 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5202 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u104 (R Z2077 u103 103) 104),Z5596,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R u57 Z3021 57),(R Z6202 u75 75),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z297,(R (R Z4907 u84 84) u93 93),Z297,Z297⟩,⟨Z1222,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1222,Z1222⟩,⟨(R u76 Z2277 76),Z5692,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3375,Z6378,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z588 76),Z5045,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5406 u90 90),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5823,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3665,Z6572,Z3665,Z3665⟩⟩,⟨⟨(R u71 Z751 71),(R Z5124 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5518 u93 93),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6042,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3883,Z6937,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4392 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,(R Z5232 u93 93),Z1038,Z1038⟩,⟨(R u121 Z2126 121),Z5625,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z6246,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4937 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1358,(R Z5352 u90 90),Z1358,Z1358⟩,⟨(R (R Z2318 u46 46) u61 61),Z5715,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3427,Z6420,Z3427,Z3427⟩⟩,⟨⟨Z620,(R Z5068 u84 84),Z620,Z620⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5424 u93 93),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2542 121),Z5855,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3733,Z6662,Z3733,Z3733⟩⟩,⟨⟨(R u76 Z796 76),(R Z5143 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1859,(R (R Z5538 u93 93) u117 117),Z1859,Z1859⟩,⟨Z2833,Z6080,Z2833,Z2833⟩,⟨(R Z4123 u84 84),(R Z7173 u75 75),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4440,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1103,Z5253,Z1103,Z1103⟩,⟨Z2186,Z5646,Z2186,Z2186⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6296,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4958,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u76 Z1439 76),(R Z5372 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2388 126),Z5768,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3505,Z6470,Z3505,Z3505⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z5086 u84 84) u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1726,Z5448,Z1726,Z1726⟩,⟨(R u52 Z2618 52),Z5966,(R u52 Z2618 52),(R u52 Z2618 52)⟩,⟨Z3799,Z6793,Z3799,Z3799⟩⟩,⟨⟨(R u65 Z849 65),(R Z5165 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z5560 u93 93),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u104 Z2907 104),Z6122,(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨(R Z4192 u90 90),(R Z7588 u28 28),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4276 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,(R (R Z5187 u84 84) u117 117),Z917,Z917⟩,⟨(R u7 Z1993 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2959 121),(R Z6178 u75 75),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z269,Z4640,Z269,Z269⟩,⟨Z1182,(R Z5324 u90 90),Z1182,Z1182⟩,⟨Z2253,Z5677,Z2253,Z2253⟩,⟨Z3326,Z6348,Z3326,Z3326⟩⟩,⟨⟨(R Z491 u90 90),Z4986,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1558,(R Z5394 u90 90),Z1558,Z1558⟩,⟨Z2439,Z5799,Z2439,Z2439⟩,⟨Z3606,(R Z6534 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5110 u84 84) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1759,Z5502,Z1759,Z1759⟩,⟨(R u52 Z2681 52),Z6014,(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3858,(R Z6891 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4316 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z973,(R Z5206 u90 90),Z973,Z973⟩,⟨(R u104 (R Z2081 u103 103) 104),Z5602,(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨(R u57 Z3031 57),(R Z6218 u75 75),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4916 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5340 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u76 Z2281 76),Z5696,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3384,Z6392,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z592 76),Z5049,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1606,(R Z5410 u90 90),Z1606,Z1606⟩,⟨Z2487,Z5831,Z2487,Z2487⟩,⟨Z3672,Z6590,Z3672,Z3672⟩⟩,⟨⟨Z774,(R Z5128 u84 84),Z774,Z774⟩,⟨(R u52 Z1832 52),(R Z5522 u93 93),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u126 Z2812 126),Z6050,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4056,Z6976,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4404 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1049,Z5236,Z1049,Z1049⟩,⟨Z2151,Z5629,Z2151,Z2151⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6254 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4941 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1369,(R Z5357 u90 90),Z1369,Z1369⟩,⟨Z2332,Z5741,Z2332,Z2332⟩,⟨Z3443,Z6436,Z3443,Z3443⟩⟩,⟨⟨Z626,(R (R (R Z5074 u84 84) u90 90) u93 93),Z626,Z626⟩,⟨(R u65 Z1692 65),(R Z5429 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z5864 u117 117),Z2560,Z2560⟩,⟨Z3739,Z6690,Z3739,Z3739⟩⟩,⟨⟨Z800,(R Z5151 u84 84),Z800,Z800⟩,⟨Z1874,(R Z5546 u93 93),Z1874,Z1874⟩,⟨Z2848,Z6098,Z2848,Z2848⟩,⟨(R Z4131 u84 84),Z7298,(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4467,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1118,Z5270,Z1118,Z1118⟩,⟨Z2196,Z5650,Z2196,Z2196⟩,⟨(R (R Z3233 u61 61) u64 64),Z6304,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4968 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 Z1455 30),(R Z5377 u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 Z2394 126),Z5774,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3521,Z6482,Z3521,Z3521⟩⟩,⟨⟨Z680,(R Z5090 u84 84),Z680,Z680⟩,⟨Z1736,Z5463,Z1736,Z1736⟩,⟨(R u99 Z2659 99),Z5974,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3805,Z6805,Z3805,Z3805⟩⟩,⟨⟨(R u65 Z856 65),(R Z5169 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5564 u93 93),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2939 57),(R Z6130 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4211,(R Z7594 u28 28),Z4211,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4284 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z938,(R Z5192 u84 84),Z938,Z938⟩,⟨(R u104 Z2069 104),Z5587,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u121 Z2963 121),(R Z6186 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z287,Z4664,Z287,Z287⟩,⟨Z1196,(R (R Z5328 u90 90) u93 93),Z1196,Z1196⟩,⟨(R Z2264 u12 12),Z5681,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3351,Z6356,Z3351,Z3351⟩⟩,⟨⟨(R Z517 u12 12),Z4996,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1574,(R Z5398 u90 90),Z1574,Z1574⟩,⟨(R Z2448 u103 103),Z5805,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3613,(R Z6546 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5114 u84 84) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,(R Z5510 u93 93),Z1763,Z1763⟩,⟨(R u52 Z2685 52),Z6026,(R u52 Z2685 52),(R u52 Z2685 52)⟩,⟨Z3863,Z6897,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4371 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u52 Z980 52),(R Z5223 u93 93),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u57 Z2095 57),Z5609,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3045 121),(R Z6230 u75 75),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4921 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),(R Z5344 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2285,Z5701,Z2285,Z2285⟩,⟨Z3390,Z6404,Z3390,Z3390⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R (R Z5057 u84 84) u90 90),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨(R u30 Z1620 30),(R (R Z5414 u90 90) u117 117),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u104 Z2498 104),Z5837,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3708,Z6608,Z3708,Z3708⟩⟩,⟨⟨(R Z783 u12 12),(R Z5132 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u104 (R u99 Z1845 99) 104),(R Z5526 u93 93),(R u104 (R u99 Z1845 99) 104),(R u104 (R u99 Z1845 99) 104)⟩,⟨(R u126 Z2818 126),Z6058,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4068 u93 93),Z7055,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4412 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5243 u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5634 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6262,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4945 u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1389,(R Z5361 u90 90),Z1389,Z1389⟩,⟨Z2345,Z5755,Z2345,Z2345⟩,⟨Z3469,Z6450,Z3469,Z3469⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5078 u84 84) u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5435,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2596,(R Z5871 u117 117),Z2596,Z2596⟩,⟨Z3758,Z6708,Z3758,Z3758⟩⟩,⟨⟨Z811,(R Z5156 u84 84),Z811,Z811⟩,⟨Z1885,(R Z5550 u93 93),Z1885,Z1885⟩,⟨(R (R Z2872 u103 103) u117 117),Z6106,(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩,⟨(R Z4156 u84 84),Z7490,(R Z4156 u84 84),(R Z4156 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4508,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u94 94),Z5290,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u99 Z2220 99),(R Z5659 u117 117),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R Z3259 u128 128),(R Z6312 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4972 u93 93),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5381 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2404,Z5778,Z2404,Z2404⟩,⟨Z3545,(R Z6496 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z691,(R Z5096 u84 84),Z691,Z691⟩,⟨Z1743,Z5478,Z1743,Z1743⟩,⟨(R u52 Z2669 52),Z5982,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3820,Z6817,Z3820,Z3820⟩⟩,⟨⟨Z877,(R Z5173 u84 84),Z877,Z877⟩,⟨(R u104 Z1951 104),(R Z5570 u93 93),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2947 57),Z6138,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4240 u117 117),(R Z7643 u28 28),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4295 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R Z5198 u90 90),Z943,Z943⟩,⟨(R u104 Z2073 104),Z5592,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6194 u28 28) u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z293,(R Z4712 u117 117),Z293,Z293⟩,⟨Z1203,(R (R Z5332 u90 90) u93 93),Z1203,Z1203⟩,⟨(R u76 Z2272 76),Z5686,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3357,(R Z6364 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z584 76),Z5029,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1585,(R Z5402 u90 90),Z1585,Z1585⟩,⟨(R Z2453 u103 103),Z5814,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3637,(R Z6558 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u71 Z739 71),(R Z5120 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u99 Z1799 99),(R Z5514 u93 93),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u52 Z2690 52),(R Z6034 u75 75),(R u52 Z2690 52),(R u52 Z2690 52)⟩,⟨Z3875,Z6919,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4383 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u52 Z989 52),(R Z5228 u93 93),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u121 Z2119 121),Z5615,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3055 121),Z6238,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4930,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5348 u90 90) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2289,Z5707,Z2289,Z2289⟩,⟨Z3420,(R Z6412 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z606,(R Z5064 u84 84),Z606,Z606⟩,⟨Z1649,(R Z5418 u93 93),Z1649,Z1649⟩,⟨(R u57 Z2512 57),Z5846,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3716,Z6626,Z3716,Z3716⟩⟩,⟨⟨(R u76 Z790 76),(R Z5136 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u104 (R u99 Z1851 99) 104),(R Z5530 u93 93),(R u104 (R u99 Z1851 99) 104),(R u104 (R u99 Z1851 99) 104)⟩,⟨Z2828,Z6066,Z2828,Z2828⟩,⟨Z4100,Z7073,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4424,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,Z5248,Z1079,Z1079⟩,⟨Z2177,Z5641,Z2177,Z2177⟩,⟨(R u126 Z3198 126),Z6280,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4949 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1393 u75 75),(R Z5366 u90 90),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u126 Z2380 126),Z5762,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3489,Z6458,Z3489,Z3489⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5082 u84 84) u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1712,Z5442,Z1712,Z1712⟩,⟨(R Z2610 u116 116),Z5958,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3763,Z6735,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z840 65),(R Z5160 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1895,(R (R Z5555 u93 93) u117 117),Z1895,Z1895⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6114,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,⟨(R Z4180 u84 84),(R Z7522 u28 28),(R Z4180 u84 84),(R Z4180 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4548,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5309 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2238 u75 75),Z5666,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3318,Z6320,Z3318,Z3318⟩⟩,⟨⟨(R Z462 u12 12),(R Z4976 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5385 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2423,Z5790,Z2423,Z2423⟩,⟨Z3550,Z6504,Z3550,Z3550⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z5102 u84 84) u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1750,Z5482,Z1750,Z1750⟩,⟨(R u52 Z2673 52),(R Z5990 u28 28),(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3825,(R Z6844 u28 28),Z3825,Z3825⟩⟩,⟨⟨Z887,(R (R Z5179 u84 84) u117 117),Z887,Z887⟩,⟨Z1957,(R Z5574 u93 93),Z1957,Z1957⟩,⟨(R u121 Z2951 121),Z6158,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4256 u90 90),(R Z7733 u28 28),(R Z4256 u90 90),(R Z4256 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4267 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z913 u84 84),(R Z5184 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1966 104),(R Z5579 u93 93),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2956 121),(R Z6172 u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z259,Z4580,Z259,Z259⟩,⟨(R u7 Z1146 7),(R Z5318 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2247,Z5672,Z2247,Z2247⟩,⟨Z3323,Z6338,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z479 76),Z4981,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1554,(R Z5390 u90 90),Z1554,Z1554⟩,⟨Z2433,Z5796,Z2433,Z2433⟩,⟨Z3574,Z6522,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5107 u84 84) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1756,Z5488,Z1756,Z1756⟩,⟨(R u52 Z2678 52),Z6000,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3839,Z6888,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4307 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5203 u90 90),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u104 (R Z2078 u103 103) 104),Z5597,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u57 Z3022 57),(R Z6204 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4908 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1223,(R (R Z5337 u90 90) u93 93),Z1223,Z1223⟩,⟨(R u76 Z2278 76),Z5693,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3376,Z6380,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z589 76),Z5046,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1601 u87 87) u93 93),(R Z5407 u90 90),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5827,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3666,Z6580,Z3666,Z3666⟩⟩,⟨⟨(R Z754 u75 75),(R Z5125 u84 84),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u103 103),(R Z5519 u93 93),(R (R u99 (R Z1816 u67 67) 99) u103 103),(R (R u99 (R Z1816 u67 67) 99) u103 103)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6044,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3885,Z6953,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4396 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1044,(R Z5233 u93 93),Z1044,Z1044⟩,⟨(R u121 Z2128 121),Z5626,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3060 121),Z6248,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4938 u90 90) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1363 u28 28),(R Z5353 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5718,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3428,Z6426,Z3428,Z3428⟩⟩,⟨⟨Z621,(R (R Z5069 u84 84) u117 117),Z621,Z621⟩,⟨Z1659,(R Z5425 u93 93),Z1659,Z1659⟩,⟨(R u121 Z2547 121),Z5856,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3735,Z6664,Z3735,Z3735⟩⟩,⟨⟨(R u76 Z797 76),(R Z5146 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u104 Z1862 104),(R Z5540 u93 93),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2836,Z6086,Z2836,Z2836⟩,⟨(R Z4124 u84 84),(R (R Z7217 u28 28) u75 75),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨Z164,Z4448,Z164,Z164⟩,⟨Z1105,Z5255,Z1105,Z1105⟩,⟨Z2187,(R Z5647 u117 117),Z2187,Z2187⟩,⟨Z3211,Z6298,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z392 1),(R Z4962 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5373 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2390 126),Z5771,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3506,Z6472,Z3506,Z3506⟩⟩,⟨⟨Z657,(R (R Z5087 u84 84) u90 90),Z657,Z657⟩,⟨Z1729,Z5449,Z1729,Z1729⟩,⟨(R u52 Z2620 52),Z5968,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3800,Z6795,Z3800,Z3800⟩⟩,⟨⟨(R u65 Z851 65),(R Z5166 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z5561 u93 93),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u104 Z2914 104),Z6124,(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R Z4199 u93 93),(R Z7589 u28 28),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4279 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z919,(R (R Z5188 u84 84) u117 117),Z919,Z919⟩,⟨(R u7 Z1997 7),(R (R Z5583 u93 93) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),(R Z6180 u75 75),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z270,Z4644,Z270,Z270⟩,⟨Z1187,(R Z5325 u90 90),Z1187,Z1187⟩,⟨Z2254,Z5678,Z2254,Z2254⟩,⟨Z3335,Z6350,Z3335,Z3335⟩⟩,⟨⟨(R Z514 u12 12),(R Z4987 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1560,(R Z5395 u90 90),Z1560,Z1560⟩,⟨Z2440,Z5800,Z2440,Z2440⟩,⟨Z3609,(R Z6536 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1760,(R Z5505 u117 117),Z1760,Z1760⟩,⟨(R u52 Z2682 52),Z6016,(R u52 Z2682 52),(R u52 Z2682 52)⟩,⟨Z3859,Z6892,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4319,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u52 Z974 52),(R Z5207 u90 90),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2083,Z5603,Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R Z6220 u75 75),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4918 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5341 u90 90),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2282,Z5697,Z2282,Z2282⟩,⟨Z3385,Z6398,Z3385,Z3385⟩⟩,⟨⟨(R u76 (R Z593 u75 75) 76),(R Z5051 u117 117),(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨(R u30 Z1608 30),(R Z5411 u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u104 Z2489 104),(R Z5832 u117 117),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3675,Z6592,Z3675,Z3675⟩⟩,⟨⟨(R Z779 u12 12),(R Z5129 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1833,(R Z5523 u93 93),Z1833,Z1833⟩,⟨(R u126 Z2813 126),Z6052,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4059 u90 90),(R Z6992 u28 28),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4405 u93 93) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1070 u87 87) u93 93),Z5237,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5631,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6256 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4942 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1372,(R Z5358 u90 90),Z1372,Z1372⟩,⟨Z2336,Z5752,Z2336,Z2336⟩,⟨Z3445,Z6440,Z3445,Z3445⟩⟩,⟨⟨Z629,(R (R Z5075 u84 84) u90 90),Z629,Z629⟩,⟨(R u65 Z1694 65),(R Z5430 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2576 52),Z5866,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3752,Z6692,Z3752,Z3752⟩⟩,⟨⟨(R u76 Z802 76),(R Z5152 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1876,(R (R Z5547 u93 93) u117 117),Z1876,Z1876⟩,⟨Z2849,Z6100,Z2849,Z2849⟩,⟨(R (R Z4136 u84 84) u93 93),(R Z7322 u28 28),(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4476,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1123 u94 94),Z5271,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2210 u35 35),Z5651,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6306,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4969 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,(R (R Z5378 u90 90) u117 117),Z1461,Z1461⟩,⟨Z2396,(R Z5775 u117 117),Z2396,Z2396⟩,⟨Z3522,Z6484,Z3522,Z3522⟩⟩,⟨⟨Z683,(R Z5092 u84 84),Z683,Z683⟩,⟨Z1738,Z5467,Z1738,Z1738⟩,⟨(R Z2661 u116 116),Z5976,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3806,Z6807,Z3806,Z3806⟩⟩,⟨⟨Z864,(R Z5170 u84 84),Z864,Z864⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5565 u93 93),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R Z6132 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4221,(R Z7596 u28 28),Z4221,Z4221⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4287 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,(R (R Z5194 u90 90) u93 93),Z940,Z940⟩,⟨(R u104 Z2070 104),Z5588,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z2964 121),(R Z6188 u75 75),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z289,Z4667,Z289,Z289⟩,⟨Z1197,(R (R Z5329 u90 90) u93 93),Z1197,Z1197⟩,⟨Z2269,Z5682,Z2269,Z2269⟩,⟨Z3352,Z6358,Z3352,Z3352⟩⟩,⟨⟨(R Z518 u12 12),Z4997,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1577,(R (R Z5399 u90 90) u117 117),Z1577,Z1577⟩,⟨(R Z2449 u103 103),Z5806,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3620,(R Z6548 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z723 7),(R Z5115 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1764,(R Z5511 u93 93),Z1764,Z1764⟩,⟨(R u52 Z2686 52),Z6028,(R u52 Z2686 52),(R u52 Z2686 52)⟩,⟨Z3864,Z6898,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4372 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,(R Z5225 u93 93),Z982,Z982⟩,⟨(R u121 Z2112 121),Z5610,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3046 121),(R Z6232 u75 75),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4923 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R Z5345 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2286 76),(R Z5703 u117 117),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3413,Z6406,Z3413,Z3413⟩⟩,⟨⟨(R u76 (R Z597 u75 75) 76),(R (R Z5059 u84 84) u93 93),(R u76 (R Z597 u75 75) 76),(R u76 (R Z597 u75 75) 76)⟩,⟨Z1637,(R Z5415 u90 90),Z1637,Z1637⟩,⟨(R Z2503 u128 128),Z5838,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3710,Z6614,Z3710,Z3710⟩⟩,⟨⟨(R u76 Z785 76),(R Z5133 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u99 Z1846 99),(R Z5527 u93 93),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2825,Z6060,Z2825,Z2825⟩,⟨Z4069,Z7056,Z4069,Z4069⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4415 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,Z5244,Z1076,Z1076⟩,⟨Z2164,Z5636,Z2164,Z2164⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6264,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4946 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1390 u75 75),(R Z5362 u90 90),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2346,Z5758,Z2346,Z2346⟩,⟨Z3470,Z6452,Z3470,Z3470⟩⟩,⟨⟨Z647,(R (R Z5079 u84 84) u90 90),Z647,Z647⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5437,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2605,Z5872,Z2605,Z2605⟩,⟨Z3759,Z6713,Z3759,Z3759⟩⟩,⟨⟨(R u1 Z814 1),(R Z5157 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,(R Z5551 u93 93),Z1888,Z1888⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6108,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,⟨(R Z4160 u84 84),(R Z7491 u28 28),(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4531,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u94 94),Z5296,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u99 Z2223 99),Z5661,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R Z3260 u128 128),Z6314,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z440,(R Z4973 u93 93),Z440,Z440⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5382 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2407,Z5781,Z2407,Z2407⟩,⟨Z3546,Z6498,Z3546,Z3546⟩⟩,⟨⟨Z693,(R (R Z5098 u84 84) u117 117),Z693,Z693⟩,⟨Z1744,Z5479,Z1744,Z1744⟩,⟨(R u52 Z2670 52),Z5984,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3821,Z6818,Z3821,Z3821⟩⟩,⟨⟨Z879,(R Z5176 u84 84),Z879,Z879⟩,⟨(R u104 Z1952 104),(R Z5571 u93 93),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6146,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4243,Z7661,Z4243,Z4243⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4299 u90 90) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R Z5199 u90 90),Z958,Z958⟩,⟨(R u104 Z2074 104),Z5593,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3018,(R (R Z6196 u28 28) u75 75),Z3018,Z3018⟩⟩,⟨⟨Z294,(R Z4716 u117 117),Z294,Z294⟩,⟨Z1205,(R (R Z5333 u90 90) u93 93),Z1205,Z1205⟩,⟨Z2274,Z5687,Z2274,Z2274⟩,⟨Z3359,Z6366,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z585 76),(R Z5032 u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1586,(R Z5403 u90 90),Z1586,Z1586⟩,⟨Z2454,Z5816,Z2454,Z2454⟩,⟨Z3641,(R Z6560 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z740 71),(R Z5121 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u99 Z1805 99),(R Z5515 u93 93),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u52 Z2691 52),(R Z6036 u75 75),(R u52 Z2691 52),(R u52 Z2691 52)⟩,⟨Z3880,Z6920,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4387 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R Z5229 u93 93),Z1023,Z1023⟩,⟨(R u121 Z2121 121),Z5617,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3056 121),Z6240,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u67 67) 71) u87 87) u103 103),Z4931,(R (R (R u71 (R Z333 u67 67) 71) u87 87) u103 103),(R (R (R u71 (R Z333 u67 67) 71) u87 87) u103 103)⟩,⟨(R u30 Z1305 30),(R Z5349 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2295,Z5708,Z2295,Z2295⟩,⟨Z3422,Z6414,Z3422,Z3422⟩⟩,⟨⟨Z609,(R Z5065 u84 84),Z609,Z609⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5420 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 Z2518 57),Z5850,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3718,Z6628,Z3718,Z3718⟩⟩,⟨⟨(R u76 Z791 76),(R Z5137 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u99 Z1853 99),(R Z5531 u93 93),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2829,Z6068,Z2829,Z2829⟩,⟨Z4112,Z7096,Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4428,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,Z5250,Z1082,Z1082⟩,⟨Z2180,Z5642,Z2180,Z2180⟩,⟨(R u126 Z3204 126),Z6284,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4950 u90 90),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u76 Z1426 76),(R Z5367 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2382 126),Z5763,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3498,Z6460,Z3498,Z3498⟩⟩,⟨⟨Z652,(R (R Z5083 u84 84) u90 90),Z652,Z652⟩,⟨Z1717,Z5444,Z1717,Z1717⟩,⟨Z2611,Z5960,Z2611,Z2611⟩,⟨Z3776,Z6737,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z843 65),(R Z5162 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1897,(R Z5557 u93 93),Z1897,Z1897⟩,⟨Z2878,Z6116,Z2878,Z2878⟩,⟨(R Z4184 u84 84),(R Z7523 u28 28),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4555,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),Z5310,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,Z5667,Z2242,Z2242⟩,⟨Z3319,Z6326,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z467 76),(R Z4977 u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5386 u90 90) u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2427,(R Z5792 u117 117),Z2427,Z2427⟩,⟨Z3568,Z6510,Z3568,Z3568⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5103 u84 84) u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1752,(R Z5484 u117 117),Z1752,Z1752⟩,⟨(R u52 Z2674 52),(R Z5992 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3829,(R Z6884 u75 75),Z3829,Z3829⟩⟩,⟨⟨Z897,(R Z5180 u84 84),Z897,Z897⟩,⟨(R u104 Z1961 104),(R Z5575 u93 93),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2952 121),Z6160,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4259 u90 90) u93 93),(R Z7735 u28 28),(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38962 ok38962)
