import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s20210 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116553870213160) (lf 90117) (lf 90117)) (node (lf 7449485359) (lf 909801896888844296) (lf 7449485359) (lf 7449485359)) (lf 6241820701) (lf 3227975)) (node (node (lf 9887652990688889487364) (lf 8634040091381441675308) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15369543875) (lf 972886377069330452) (lf 15369543875) (lf 15369543875)) (lf 61029808136231) (lf 3473789)) (node (node (lf 10256777031044682629126) (lf 126451891093568) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12175256455500754599946) (lf 909818389563260966) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1076488969238724782) (lf 109960223064128)) (node (node (lf 4362346525) (lf 891787497707831304) (lf 4362346525) (lf 4362346525)) (lf 118761551708356) (lf 3227913) (lf 7895981168451274506268))) (node (node (node (lf 1204363) (lf 1026937269984591912) (lf 1204363) (lf 1204363)) (node (lf 35737416605737) (lf 720652908340871180) (lf 35737416605737) (lf 35737416605737)) (lf 122610245099727) (lf 3391835)) (node (node (lf 1187979) (lf 8053588022) (lf 1187979) (lf 1187979)) (node (lf 56630687948871) (lf 882787995705966614) (lf 56630687948871) (lf 56630687948871)) (lf 9076870068535266394278) (lf 1026906486007955484)) (node (node (lf 10404098780955983101962) (lf 8634103157169387765832) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 14765605004) (lf 972874282441506864) (lf 14765605004) (lf 14765605004)) (lf 811091) (lf 954873081225707592)) (node (node (lf 1417349) (lf 7231817306008113594376) (lf 1417349) (lf 1417349)) (lf 119311441649815) (lf 3227925) (lf 954848888547180572))) (node (node (node (lf 13221601413) (lf 94562295398444) (lf 13221601413) (lf 13221601413)) (node (lf 1556650) (lf 7969687071156861091852) (lf 1556650) (lf 1556650)) (lf 1585317652275527712) (lf 3359079)) (node (node (lf 1140957193) (lf 1053962166686400566) (lf 1140957193) (lf 1140957193)) (node (lf 44535120453701) (lf 7453376403172240179226) (lf 44535120453701) (lf 44535120453701)) (lf 15638257893) (lf 125351036780551)) (node (node (lf 15944730714125) (lf 1035944470581657684) (lf 15944730714125) (lf 15944730714125)) (node (lf 14966972615) (lf 8560262136579375169606) (lf 14966972615) (lf 14966972615)) (lf 974951) (lf 1035945568885194763)) (node (node (lf 57727649128487) (lf 7305658325498614562824) (lf 57727649128487) (lf 57727649128487)) (lf 5973401673) (lf 3162407) (lf 8412670146501176623132))) (node (node (node (lf 9740205152083120300038) (lf 94566053576748) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 13356277955) (lf 8560181039900245147660) (lf 13356277955) (lf 13356277955)) (lf 1876069) (lf 3391859)) (node (node (lf 1543675923) (lf 1026937269984591936) (lf 1543675923) (lf 1543675923)) (node (lf 48933703852041) (lf 8191246169420499304480) (lf 48933703852041) (lf 48933703852041)) (lf 7315742821) (lf 1026915279751708683)) (node (node (lf 6375612447) (lf 1035953266674679908) (lf 6375612447) (lf 6375612447)) (lf 14295916739) (lf 2097372) (lf 128652189565034)) (node (node (lf 15771984035) (lf 104462732099592) (lf 15771984035) (lf 15771984035)) (lf 12765570287955624935450) (lf 3522861) (lf 94562295316520)))) (node (node (node (node (lf 155659) (lf 126450682822696) (lf 155659) (lf 155659)) (node (lf 11879702695) (lf 8781559980984648679432) (lf 11879702695) (lf 11879702695)) (lf 1810645) (lf 3195211)) (node (node (lf 11611021453) (lf 8634058105779951190060) (lf 11611021453) (lf 11611021453)) (node (lf 13490495621) (lf 127550328799252) (lf 13490495621) (lf 13490495621)) (lf 128108608643271) (lf 3383707)) (node (node (lf 118208171532435) (lf 8412670170690432434248) (lf 118208171532435) (lf 118208171532435)) (node (lf 14698504387) (lf 8560262118987189125158) (lf 14698504387) (lf 14698504387)) (lf 17248886961) (lf 119852807749643)) (node (node (lf 1335331) (lf 1044909887320129544) (lf 1335331) (lf 1335331)) (lf 52232775721031) (lf 3178765) (lf 8633850931400998748188))) (node (node (node (lf 1597603) (lf 1035945568885194792) (lf 1597603) (lf 1597603)) (node (lf 11215841098488869093392) (lf 104463000043532) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 122610177982622) (lf 3318163)) (node (node (lf 1695889) (lf 1035937872303685686) (lf 1695889) (lf 1695889)) (node (lf 98531217821735768159698950) (lf 8191246163922941165590) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9076870067985174806694) (lf 1035913683047514123)) (node (node (lf 10671595675) (lf 1053952272021405768) (lf 10671595675) (lf 10671595675)) (node (lf 5436465227) (lf 891820483728162884) (lf 5436465227) (lf 5436465227)) (lf 2023651) (lf 1026930675532202056)) (node (node (lf 30239321546787) (lf 8559982879317617229832) (lf 30239321546787) (lf 30239321546787)) (lf 122609976533143) (lf 3227927) (lf 1035913683047809052))) (node (node (node (lf 188423) (lf 981879282806997036) (lf 188423) (lf 188423)) (node (lf 4362575917) (lf 7305658327697637818380) (lf 4362575917) (lf 4362575917)) (lf 6778806307) (lf 3359083)) (node (node (lf 3288473609) (lf 125352379449398) (lf 3288473609) (lf 3288473609)) (node (lf 48933703852103) (lf 6494001599448057430048) (lf 48933703852103) (lf 48933703852103)) (lf 128108541542600) (lf 126450682626059)) (node (node (lf 85837127663781805736280084) (lf 8634058128869695373398) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 5436416017) (lf 16577781975) (lf 1026940571136852058)) (node (node (lf 1333122667058085896) (lf 8191102041038283653128) (lf 1333122667058085896) (lf 1333122667058085896)) (lf 66526426865737) (lf 3375401) (lf 8412679153700431380508))) (node (node (node (lf 106507) (lf 8412616112101741101100) (lf 106507) (lf 106507)) (node (lf 13624729795) (lf 747685501624123412) (lf 13624729795) (lf 13624729795)) (lf 13134604255219359170628) (lf 3408249)) (node (node (lf 14161207443) (lf 981902372551442496) (lf 14161207443) (lf 14161207443)) (node (lf 128106595147973) (lf 7305703377987562766374) (lf 128106595147973) (lf 128106595147973)) (lf 1957999) (lf 94566053412875)) (node (node (lf 12819112095) (lf 1071953476190060592) (lf 12819112095) (lf 12819112095)) (lf 14430134419) (lf 25636487262) (lf 900805692213231644)) (node (node (lf 59926672416811) (lf 7305793433487435923464) (lf 59926672416811) (lf 59926672416811)) (lf 122610245066907) (lf 3408183) (lf 981879282806915112)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963880277192015912) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819226795) (lf 1071931485487497224) (lf 12819226795) (lf 12819226795)) (lf 6376087639) (lf 3375445)) (node (node (lf 6346382602072256233604) (lf 1035922480349102124) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 14295801989) (lf 720658409120333846) (lf 14295801989) (lf 14295801989)) (lf 135805324288199) (lf 3506559)) (node (node (lf 1237129) (lf 8412679177889687191624) (lf 1237129) (lf 1237129)) (node (lf 129207314768067) (lf 891817191635730480) (lf 129207314768067) (lf 129207314768067)) (lf 17181819056) (lf 126452897726528)) (node (node (lf 1400995) (lf 7305586267904576503816) (lf 1400995) (lf 1400995)) (lf 103367511432038939215151174) (lf 3162383) (lf 954848888547098652))) (node (node (node (lf 1409359877) (lf 1053962166686400552) (lf 1409359877) (lf 1409359877)) (node (lf 3691405331) (lf 76971182817292) (lf 3691405331) (lf 3691405331)) (lf 6376103969) (lf 3490145)) (node (node (lf 1302663) (lf 1035944469373550646) (lf 1302663) (lf 1302663)) (node (lf 127008023060679) (lf 999881586957221910) (lf 127008023060679) (lf 127008023060679)) (lf 57731273498665) (lf 85769960259595)) (node (node (lf 10671579283) (lf 963886876543598676) (lf 10671579283) (lf 10671579283)) (node (lf 5302214727) (lf 972885277557784644) (lf 5302214727) (lf 5302214727)) (lf 991349) (lf 109960223457352)) (node (node (lf 30239724199971) (lf 7305631303900850290696) (lf 30239724199971) (lf 30239724199971)) (lf 9076798002144061571222) (lf 3195163) (lf 7896107269240841109532))) (node (node (node (lf 1237127) (lf 94566053494828) (lf 1237127) (lf 1237127)) (node (lf 175926223011888) (lf 7305703363693911605260) (lf 175926223011888) (lf 175926223011888)) (lf 15772459235) (lf 3195245)) (node (node (lf 5436219409) (lf 963880277192015936) (lf 5436219409) (lf 5436219409)) (node (lf 48933166964745) (lf 7305676353091263610912) (lf 48933166964745) (lf 48933166964745)) (lf 13355938164705535475754) (lf 94562295316491)) (node (node (lf 121506840682651) (lf 1026938370838528086) (lf 121506840682651) (lf 121506840682651)) (lf 6107603027) (lf 1693419988264583256) (lf 119854821228555)) (node (node (lf 90068884478223274941366282) (lf 765686708812726280) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14564384969) (lf 3162411) (lf 8634058096983858167836))) (node (node (node (lf 1155211) (lf 7896161321232462676012) (lf 1155211) (lf 1155211)) (node (lf 15235375299) (lf 792724797103849492) (lf 15235375299) (lf 15235375299)) (lf 15638241507) (lf 3506553)) (node (node (lf 46731190509573) (lf 1026940568519524416) (lf 46731190509573) (lf 46731190509573)) (node (lf 1044953874296258756) (lf 1044939578295517222) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 7449927727) (lf 116557561364534)) (node (node (lf 14966579355) (lf 6493884492663606050824) (lf 14966579355) (lf 14966579355)) (lf 46734814781461) (lf 3252619) (lf 1026906483658653724)) (node (node (lf 11068532865973856059404) (lf 8191237149027105013768) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 999920078253801626) (lf 3408193) (lf 4295409704)))) (node (node (node (node (lf 1597573) (lf 1053952271081603112) (lf 1597573) (lf 1597573)) (node (lf 16040583343) (lf 8560289124092278980616) (lf 16040583343) (lf 16040583343)) (lf 778319) (lf 3359063)) (node (node (lf 647179) (lf 119852807749686) (lf 647179) (lf 647179)) (node (lf 1630279) (lf 7305703369191469744150) (lf 1630279) (lf 1630279)) (lf 135805726941351) (lf 85771235541020)) (node (node (lf 1777825) (lf 8412697192288196706376) (lf 1777825) (lf 1777825)) (node (lf 14832722061) (lf 891809488611885104) (lf 14832722061) (lf 14832722061)) (lf 958515) (lf 128649974513675)) (node (node (lf 15235113123) (lf 8191029983444245594120) (lf 15235113123) (lf 15235113123)) (lf 119311441748167) (lf 3293455) (lf 1035913683047727132))) (node (node (node (lf 4630683653) (lf 125352379449384) (lf 4630683653) (lf 4630683653)) (node (lf 1396180759362289702) (lf 1071933684510261260) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 6241853473) (lf 3424613)) (node (node (lf 1695903) (lf 1026938369496236086) (lf 1695903) (lf 1695903)) (node (lf 8486466154191170060422) (lf 7305658335394219212826) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 66527500738633) (lf 109960223064104)) (node (node (lf 1286173) (lf 981901275053113428) (lf 1286173) (lf 1286173)) (node (lf 7449862223) (lf 8781560015069509140550) (lf 7449862223) (lf 7449862223)) (lf 991351) (lf 1035944469373550603)) (node (node (lf 1035923583015338118) (lf 8560009900915381501960) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1777753) (lf 3375389) (lf 8633977032190565351452))) (node (node (node (lf 40134925950981) (lf 981879282807078956) (lf 40134925950981) (lf 40134925950981)) (node (lf 1441187618913386528) (lf 7305793435686459179020) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 15504007363) (lf 3285391)) (node (node (lf 11879456905) (lf 1053952271081603136) (lf 11879456905) (lf 11879456905)) (node (lf 44535120437257) (lf 891817190561988640) (lf 44535120437257) (lf 44535120437257)) (lf 130857656139978) (lf 954857684640038923)) (node (node (lf 120956816408716) (lf 8634103167064992415834) (lf 120956816408716) (lf 120956816408716)) (lf 5839151171) (lf 892989) (lf 126452897874022)) (node (node (lf 11611234467) (lf 792708306576998408) (lf 11611234467) (lf 11611234467)) (lf 52232909905995) (lf 3326251) (lf 1026906485001322524))) (node (node (node (lf 1155085) (lf 8634031084182186917932) (lf 1155085) (lf 1155085)) (node (lf 55531042021381) (lf 1044931877552914452) (lf 55531042021381) (lf 55531042021381)) (lf 1892455) (lf 3375485)) (node (node (lf 1237015) (lf 1035953265466703936) (lf 1237015) (lf 1237015)) (node (lf 1044953874296258696) (lf 891803991053746214) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16040943791) (lf 125351036895239)) (node (node (lf 2214846493) (lf 720650709317615624) (lf 2214846493) (lf 2214846493)) (lf 119311307530437) (lf 3514795) (lf 774704901438930972)) (node (node (lf 96768634470540) (lf 891787498379329544) (lf 96768634470540) (lf 96768634470540)) (lf 761947) (lf 3547567) (lf 125351036895272))))) (node (node (node (node (node (lf 155653) (lf 117653516058664) (lf 155653) (lf 155653)) (node (lf 3154468903) (lf 7969903241739952013320) (lf 3154468903) (lf 3154468903)) (lf 14832853205) (lf 3293511)) (node (node (lf 9731940485) (lf 963864886311043116) (lf 9731940485) (lf 9731940485)) (node (lf 125908377182403) (lf 999907975236206612) (lf 125908377182403) (lf 125908377182403)) (lf 108203214782563847118798886) (lf 3506557)) (node (node (lf 10671546515) (lf 128650914381888) (lf 10671546515) (lf 10671546515)) (node (lf 99740291233317385788735498) (lf 972868784883367974) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 17248936169) (lf 109955995140107)) (node (node (lf 10805829789) (lf 74772159561736) (lf 10805829789) (lf 10805829789)) (lf 120960574963908) (lf 3260681) (lf 8043555121041219354652))) (node (node (node (lf 1335435) (lf 1035944469373550632) (lf 1335435) (lf 1335435)) (node (lf 26941055115281) (lf 747674506507747340) (lf 26941055115281) (lf 26941055115281)) (lf 122610245099679) (lf 3440987)) (node (node (lf 1187975) (lf 954873077803057206) (lf 1187975) (lf 1187975)) (node (lf 98530627489893313900199942) (lf 7453376400973216923670) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8781695141208057757862) (lf 1026906483658555403)) (node (node (lf 85232590831888008332066826) (lf 1026930674257133640) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 120959836651660) (lf 1044931877553176624) (lf 120959836651660) (lf 120959836651660)) (lf 811059) (lf 963880280480464968)) (node (node (lf 1876141) (lf 7305604282303086018568) (lf 1876141) (lf 1876141)) (lf 122609976631495) (lf 3277077) (lf 963856087936139292))) (node (node (node (lf 1613957) (lf 900814488306368556) (lf 1613957) (lf 1613957)) (node (lf 1556634) (lf 7305631306099873546252) (lf 1556634) (lf 1556634)) (lf 1859683) (lf 3408231)) (node (node (lf 2214731789) (lf 119854821228598) (lf 2214731789) (lf 2214731789)) (node (lf 48933166964805) (lf 891797393983979546) (lf 48933166964805) (lf 48933166964805)) (lf 128108608659657) (lf 125353386082344)) (node (node (lf 33537051025429) (lf 1053958869091172436) (lf 33537051025429) (lf 33537051025429)) (node (lf 16040714439) (lf 8560289158177139441734) (lf 16040714439) (lf 16040714439)) (lf 974935) (lf 117656804851798)) (node (node (lf 57727112241161) (lf 7453232278088559411208) (lf 57727112241161) (lf 57727112241161)) (lf 8120901719) (lf 3227943) (lf 8634031075386093895708))) (node (node (node (lf 13490069641) (lf 7822320301741961707564) (lf 13490069641) (lf 13490069641)) (node (lf 13624713411) (lf 1044912086343876620) (lf 13624713411) (lf 13624713411)) (lf 59930162520133) (lf 3473779)) (node (node (lf 1812111379) (lf 1035944469373550656) (lf 1812111379) (lf 1812111379)) (node (lf 57729796874249) (lf 8560181050895361425440) (lf 57729796874249) (lf 57729796874249)) (lf 7315742765) (lf 1035922481355735084)) (node (node (lf 2080595991) (lf 1053967665184194660) (lf 2080595991) (lf 2080595991)) (lf 14295916691) (lf 210014640652382) (lf 774704900767809564)) (node (node (lf 8633859947400709554314) (lf 972881982244192264) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 12765561280206010400794) (lf 3178801) (lf 900814488306286632)))) (node (node (node (node (lf 286731) (lf 128649974513704) (lf 286731) (lf 286731)) (node (lf 12819243183) (lf 972852292208951304) (lf 12819243183) (lf 12819243183)) (lf 14832803997) (lf 3342667)) (node (node (lf 10537246853) (lf 981879284820557868) (lf 10537246853) (lf 10537246853)) (node (lf 125908377215173) (lf 130849266335764) (lf 125908377215173) (lf 125908377215173)) (lf 128108608643239) (lf 3408255)) (node (node (lf 963857191810515078) (lf 8486457146985404858440) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15772246211) (lf 7305703380186586021930) (lf 15772246211) (lf 15772246211)) (lf 17181819112) (lf 125353386082368)) (node (node (lf 2886000675) (lf 5903633718300100444168) (lf 2886000675) (lf 2886000675)) (lf 52232775720983) (lf 3195149) (lf 774704905868115996))) (node (node (node (lf 7158066364012550996100) (lf 1053959967663112232) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702701) (lf 882782497342128140) (lf 11879702701) (lf 11879702701)) (lf 122610177917086) (lf 3375457)) (node (node (lf 1302667) (lf 109959216431158) (lf 1302667) (lf 1302667)) (node (lf 118210990497987) (lf 8560181045397803286550) (lf 118210990497987) (lf 118210990497987)) (lf 1908841) (lf 1053928081825431559)) (node (node (lf 10537361555) (lf 8043744303011894837332) (lf 10537361555) (lf 10537361555)) (node (lf 5436465223) (lf 7969885260326791331908) (lf 5436465223) (lf 5436465223)) (lf 2023635) (lf 1035937874518523976)) (node (node (lf 30239724216359) (lf 6125039683181291503624) (lf 30239724216359) (lf 30239724216359)) (lf 135804653068439) (lf 3277079) (lf 1053928081825726492))) (node (node (node (lf 319495) (lf 1026915279751790636) (lf 319495) (lf 319495)) (node (lf 4362575901) (lf 747674509326467084) (lf 4362575901) (lf 4362575901)) (lf 7181492323) (lf 3391851)) (node (node (lf 5435957257) (lf 126451891093558) (lf 5435957257) (lf 5435957257)) (node (lf 57729796874311) (lf 7305658338692754096160) (lf 57729796874311) (lf 57729796874311)) (lf 1925227) (lf 9060679720)) (node (node (lf 85837127663781805736280076) (lf 981902374564741206) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1513254010252492816) (lf 16577773782) (lf 1035947767908483083)) (node (node (lf 1333122667527872520) (lf 8560036922513145774088) (lf 1333122667527872520) (lf 1333122667527872520)) (lf 8120901705) (lf 3424553) (lf 8634040082585348653084))) (node (node (node (lf 221195) (lf 8486403088396713525292) (lf 221195) (lf 221195)) (node (lf 14161600707) (lf 891800691847462932) (lf 14161600707) (lf 14161600707)) (lf 13134604257418382426180) (lf 3424633)) (node (node (lf 14161240211) (lf 1026938369496236096) (lf 14161240211) (lf 14161240211)) (node (lf 128107668906183) (lf 792724799251415078) (lf 128107668906183) (lf 128107668906183)) (lf 7449960551) (lf 94567329103916)) (node (node (lf 14966595743) (lf 630578715964833800) (lf 14966595743) (lf 14966595743)) (lf 14698569923) (lf 3187075) (lf 954848888546983964)) (node (node (lf 59926672416781) (lf 7453367386077380771848) (lf 59926672416781) (lf 59926672416781)) (lf 122610245001371) (lf 3424567) (lf 1026915279751708712)))) (node (node (node (node (lf 1106053) (lf 981894675969933352) (lf 1106053) (lf 1106053)) (node (lf 16040452267) (lf 8191327221019652587528) (lf 16040452267) (lf 16040452267)) (lf 778331) (lf 3391829)) (node (node (lf 253969) (lf 1053936878858616876) (lf 253969) (lf 253969)) (node (lf 15369543813) (lf 7305658333195195957270) (lf 15369543813) (lf 15369543813)) (lf 135805324288167) (lf 3539327)) (node (node (lf 1777815) (lf 8486466154184659615816) (lf 1777815) (lf 1777815)) (node (lf 8634058124478159274122) (lf 1044939578966605872) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 17181769904) (lf 126450682822667)) (node (node (lf 1859747) (lf 7453160220494521352200) (lf 1859747) (lf 1859747)) (lf 103367511432038939215151126) (lf 3211535) (lf 963856087936057372))) (node (node (node (lf 4630585349) (lf 119854821228584) (lf 4630585349) (lf 4630585349)) (node (lf 30239992635415) (lf 972854491231715340) (lf 30239992635415) (lf 30239992635415)) (lf 6376071249) (lf 3514795)) (node (node (lf 1433735) (lf 1053958868151468086) (lf 1433735) (lf 1433735)) (node (lf 127008023044291) (lf 1044917583902015510) (lf 127008023044291) (lf 127008023044291)) (lf 66527500755017) (lf 94560953106443)) (node (node (lf 14698143899) (lf 8412697198885266473044) (lf 14698143899) (lf 14698143899)) (node (lf 7449731147) (lf 1044942872669454404) (lf 7449731147) (lf 7449731147)) (lf 958565) (lf 981901273039798283)) (node (node (lf 88858040197222780681601030) (lf 7453205256490795139080) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9076770979996205891734) (lf 3244315) (lf 8043681221830785957916))) (node (node (node (lf 1368199) (lf 900814488306450476) (lf 1368199) (lf 1368199)) (node (lf 175926223011872) (lf 792710505600253964) (lf 175926223011872) (lf 175926223011872)) (lf 15369789635) (lf 3342701)) (node (node (lf 9731940489) (lf 981894675969933376) (lf 9731940489) (lf 9731940489)) (node (lf 57729259986953) (lf 7305703374689027883040) (lf 57729259986953) (lf 57729259986953)) (lf 13355929156955920744490) (lf 94567328645164)) (node (node (lf 121506572230797) (lf 1035945570093285462) (lf 121506572230797) (lf 121506572230797)) (lf 5704933443) (lf 1693419988130267224) (lf 1035953265466703883)) (node (node (lf 10994736874783047434250) (lf 8191120055436793167880) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 14564368585) (lf 3195179) (lf 981870488727535644))) (node (node (node (lf 1269899) (lf 8043735273822407524396) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 91264834125844) (lf 1613893) (lf 1613893)) (lf 15369789637) (lf 3539321)) (node (node (lf 1243008891726479364) (lf 1035947767908483136) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 972888033719779464) (lf 7305793449980110340134) (lf 972888033719779464) (lf 972888033719779464)) (lf 13503516619794991923246) (lf 117656804573238)) (node (node (lf 14966841503) (lf 7305541231908302716936) (lf 14966841503) (lf 14966841503)) (lf 102762974726248130400632900) (lf 3285391) (lf 1035913683047612444)) (node (node (lf 11879686315) (lf 8560172030501967134728) (lf 11879686315) (lf 11879686315)) (lf 990912328639266970) (lf 3440961) (lf 109955995058216)))) (node (node (node (node (lf 1204359) (lf 109959216431144) (lf 1204359) (lf 1204359)) (node (lf 1450033) (lf 8781650052977196253192) (lf 1450033) (lf 1450033)) (lf 778271) (lf 3424599)) (node (node (lf 647199) (lf 125351036977206) (lf 647199) (lf 647199)) (node (lf 47833655337027) (lf 792716003158392854) (lf 47833655337027) (lf 47833655337027)) (lf 131407143297191) (lf 85766202163211)) (node (node (lf 1777801) (lf 8634058121173113978952) (lf 1777801) (lf 1777801)) (node (lf 14832672909) (lf 7969885249331675054128) (lf 14832672909) (lf 14832672909)) (lf 974947) (lf 128652189450304)) (node (node (lf 1417379) (lf 8559964864919107715080) (lf 1417379) (lf 1417379)) (lf 122610110881991) (lf 3326223) (lf 1053928081825644572))) (node (node (node (lf 9463472261) (lf 1053968763756265512) (lf 9463472261) (lf 9463472261)) (node (lf 1396180759362289686) (lf 7305586270103599759372) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 5973352481) (lf 3457381)) (node (node (lf 1695919) (lf 1053959967663112246) (lf 1695919) (lf 1695919)) (node (lf 8486466157489772093574) (lf 7305703371390492999706) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 66527500738601) (lf 116557292929064)) (node (node (lf 18143888236565) (lf 8486529211176512684116) (lf 18143888236565) (lf 18143888236565)) (node (lf 13893198023) (lf 972886377069412422) (lf 13893198023) (lf 13893198023)) (lf 8121147495) (lf 1053958870097805396)) (node (node (lf 126455045701766) (lf 8781370829800298774536) (lf 126455045701766) (lf 126455045701766)) (lf 5973401685) (lf 3391773) (lf 900805695434719260))) (node (node (node (lf 9740061023700435124228) (lf 1026915279751872556) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4765294659) (lf 882782498147827724) (lf 4765294659) (lf 4765294659)) (lf 15504007331) (lf 3309935)) (node (node (lf 11879587985) (lf 109959216431168) (lf 11879587985) (lf 11879587985)) (node (lf 57730333745221) (lf 7305793446681575456800) (lf 57730333745221) (lf 57730333745221)) (lf 130857656139946) (lf 963864887317676076)) (node (node (lf 120957017759884) (lf 1026940569861783642) (lf 120957017759884) (lf 120957017759884)) (lf 5839151123) (lf 761917) (lf 126451891093515)) (node (node (lf 129204227498147) (lf 8191147077034557440008) (lf 129204227498147) (lf 129204227498147)) (lf 52232909840411) (lf 3375405) (lf 8634112140179386712092))) (node (node (node (lf 15944059559941) (lf 954857687056285740) (lf 15944059559941) (lf 15944059559941)) (node (lf 13490495683) (lf 891820483057057812) (lf 13490495683) (lf 13490495683)) (lf 61029942616135) (lf 3391869)) (node (node (lf 30238650327059) (lf 1053967664244621376) (lf 30238650327059) (lf 30238650327059)) (node (lf 1044953874296242312) (lf 7969885243834116915238) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16040911055) (lf 126452897726518)) (node (node (lf 4362346527) (lf 747672307484491784) (lf 4362346527) (lf 4362346527)) (lf 121510599237829) (lf 3383707) (lf 774704902110019612)) (node (node (lf 1433647) (lf 7969885227341442498568) (lf 1433647) (lf 1433647)) (lf 6241869909) (lf 3457347) (lf 126450682740776))))) (node (node (node (node (node (lf 286725) (lf 119852807749672) (lf 286725) (lf 286725)) (node (lf 7449468967) (lf 8191264170624869285896) (lf 7449468967) (lf 7449468967)) (lf 1810651) (lf 3342663)) (node (node (lf 95118293082253) (lf 8412697176895033917484) (lf 95118293082253) (lf 95118293082253)) (node (lf 14295834821) (lf 111056043720724) (lf 14295834821) (lf 14295834821)) (lf 108203214755541699262988326) (lf 3539325)) (node (node (lf 14429642899) (lf 7896161336625625464904) (lf 14429642899) (lf 14429642899)) (node (lf 14698537163) (lf 999890383050244134) (lf 14698537163) (lf 14698537163)) (lf 16040927409) (lf 117656804573248)) (node (node (lf 10805813393) (lf 972852292208459784) (lf 10805813393) (lf 10805813393)) (lf 120960776315076) (lf 3293449) (lf 8412490002516081475612))) (node (node (node (lf 1335443) (lf 116556286296104) (lf 1335443) (lf 1335443)) (node (lf 35737416572945) (lf 765688905285664780) (lf 35737416572945) (lf 35737416572945)) (lf 122610177982670) (lf 3473755)) (node (node (lf 1302673) (lf 963880277192015926) (lf 1302673) (lf 1302673)) (node (lf 98531217785703672605851654) (lf 891795194960723990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9076843046387410583718) (lf 1026906486276390940)) (node (node (lf 10404368998033136959498) (lf 8634112164368642523208) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14765555852) (lf 909835989131280454) (lf 14765555852) (lf 14765555852)) (lf 679987) (lf 981894678989979720)) (node (node (lf 1876101) (lf 693629114774667272) (lf 1876101) (lf 1876101)) (lf 122609976631447) (lf 3162391) (lf 981870486714056732))) (node (node (node (lf 1105927) (lf 954857684640120876) (lf 1105927) (lf 1105927)) (node (lf 12752076954) (lf 7969714092754625363980) (lf 12752076954) (lf 12752076954)) (lf 6913040483) (lf 3424615)) (node (node (lf 3288473613) (lf 1035953265466703926) (lf 3288473613) (lf 3288473613)) (node (lf 57729259987013) (lf 8191246166121964421146) (lf 57729259987013) (lf 57729259987013)) (lf 15638257865) (lf 125351036780555)) (node (node (lf 18143888187405) (lf 8412697199984778100822) (lf 18143888187405) (lf 18143888187405)) (node (lf 16040845519) (lf 1044953867785797712) (lf 16040845519) (lf 16040845519)) (lf 974903) (lf 117655797940235)) (node (node (lf 57727649128457) (lf 747672310303211528) (lf 57727649128457) (lf 57727649128457)) (lf 5973385289) (lf 3309863) (lf 954848890963263516))) (node (node (node (lf 900799099506311300) (lf 7896107278036934131756) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 14161584323) (lf 82468740972564) (lf 14161584323) (lf 14161584323)) (lf 107598678076773038304280644) (lf 3252619)) (node (node (lf 1812127763) (lf 1053958868151468096) (lf 1812127763) (lf 1812127763)) (node (lf 57730333745161) (lf 1044923081460154400) (lf 57730333745161) (lf 57730333745161)) (lf 7315693613) (lf 1035922479140667403)) (node (node (lf 6375596059) (lf 1053968764695822438) (lf 6375596059) (lf 6375596059)) (lf 14698602707) (lf 25636552814) (lf 85765531172892)) (node (node (lf 1417261) (lf 999903580008464392) (lf 1417261) (lf 1417261)) (lf 12765570287405265141786) (lf 3309873) (lf 954857684640038952)))) (node (node (node (node (lf 286739) (lf 8053588008) (lf 286739) (lf 286739)) (node (lf 16040468655) (lf 999873890375827464) (lf 16040468655) (lf 16040468655)) (lf 1810589) (lf 3244369)) (node (node (lf 11610988677) (lf 8634103141776224976940) (lf 11610988677) (lf 11610988677)) (node (lf 125907571875973) (lf 7305604289999667413014) (lf 125907571875973) (lf 125907571875973)) (lf 135805726957799) (lf 3441023)) (node (node (lf 1319063) (lf 8634031099575349706824) (lf 1319063) (lf 1319063)) (node (lf 15772377291) (lf 7453376411968333201450) (lf 15772377291) (lf 15772377291)) (lf 140753462165680) (lf 125351036977163)) (node (node (lf 10699552943005631823907) (lf 6124994647185017716744) (lf 10699552943005631823907) (lf 10699552943005631823907)) (lf 48934106488855) (lf 3244301) (lf 85766202376220))) (node (node (node (lf 1089541) (lf 117655797940264) (lf 1089541) (lf 1089541)) (node (lf 11879686289) (lf 891789696731086860) (lf 11879686289) (lf 11879686289)) (lf 122609909481630) (lf 3408225)) (node (node (lf 1433739) (lf 963886874261880886) (lf 1433739) (lf 1433739)) (node (lf 118211393167559) (lf 909809593470238742) (lf 118211393167559) (lf 118211393167559)) (lf 66527500755045) (lf 1053928081825431563)) (node (node (lf 120407060603027) (lf 8412679184486756958292) (lf 120407060603027) (lf 120407060603027)) (node (lf 6376005711) (lf 8191246189211708604484) (lf 6376005711) (lf 6376005711)) (lf 1859795) (lf 1035937872303685643)) (node (node (lf 56628003282983) (lf 6493974564656153624584) (lf 56628003282983) (lf 56628003282983)) (lf 9076798002144061571270) (lf 3293463) (lf 85769960554524))) (node (node (node (lf 581639) (lf 1035922479140749356) (lf 581639) (lf 581639)) (node (lf 4094009373) (lf 8560036924712169029644) (lf 4094009373) (lf 4094009373)) (lf 7181459523) (lf 3441003)) (node (node (lf 3288604689) (lf 128650914381878) (lf 3288604689) (lf 3288604689)) (node (lf 44535120453641) (lf 747685504442744864) (lf 44535120453641) (lf 44535120453641)) (lf 61030076604459) (lf 8053391371)) (node (node (lf 85837127663780156267462668) (lf 8486529212276024311894) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1728595) (lf 13872496543863466164312) (lf 119854821228551)) (node (node (lf 1400875) (lf 8781397851398063046664) (lf 1400875) (lf 1400875)) (lf 119311441764553) (lf 3457321) (lf 963856090218020892))) (node (node (node (lf 352267) (lf 8633977040986658373676) (lf 352267) (lf 352267)) (node (lf 15235342531) (lf 87966299193364) (lf 15235342531) (lf 15235342531)) (lf 13134604257418583777348) (lf 3449251)) (node (node (lf 115459056910483) (lf 1053959967663112256) (lf 115459056910483) (lf 115459056910483)) (node (lf 119310502125705) (lf 891817190964641830) (lf 119310502125705) (lf 119310502125705)) (lf 7449960495) (lf 109960223064118)) (node (node (lf 10671579287) (lf 5903588682303826657288) (lf 10671579287) (lf 10671579287)) (lf 14698569875) (lf 3195139) (lf 963856087935942684)) (node (node (lf 11068316686594672508940) (lf 882780299124572168) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 999920078253867210) (lf 3350935) (lf 1035922479140667432)))) (node (node (node (node (lf 1204357) (lf 1026930672914726952) (lf 1204357) (lf 1204357)) (node (lf 12819226791) (lf 8560262102494514708488) (lf 12819226791) (lf 12819226791)) (lf 6376054863) (lf 3424597)) (node (node (lf 253963) (lf 116553870213174) (lf 253963) (lf 253963)) (node (lf 125908377182341) (lf 747680006884605974) (lf 125908377182341) (lf 125908377182341)) (lf 131407143526567) (lf 9060024331)) (node (node (lf 1319049) (lf 8634040106774604464200) (lf 1319049) (lf 1319049)) (node (lf 14832722117) (lf 7305793455477668479024) (lf 14832722117) (lf 14832722117)) (lf 974965) (lf 128649974513671)) (node (node (lf 11476983971) (lf 675614716265152520) (lf 11476983971) (lf 11476983971)) (lf 103367511405016791359471638) (lf 3244303) (lf 981870486713974812))) (node (node (node (lf 1409392645) (lf 1035953265466703912) (lf 1409392645) (lf 1409392645)) (node (lf 65424633159703) (lf 999876089398591500) (lf 65424633159703) (lf 65424633159703)) (lf 6376071201) (lf 3375461)) (node (node (lf 1695879) (lf 116556286296118) (lf 1695879) (lf 1695879)) (node (lf 7896134315035445444742) (lf 7305631313796454940698) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 66527500754985) (lf 3624206347)) (node (node (lf 14698111123) (lf 8486484175180238897236) (lf 14698111123) (lf 14698111123)) (node (lf 6375989319) (lf 8560262135479863541828) (lf 6375989319) (lf 6375989319)) (lf 958549) (lf 1026937272333533268)) (node (node (lf 88859811084653856798556166) (lf 720650712538939400) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9076798002144061472918) (lf 3277083) (lf 8412616103305648078876))) (node (node (node (lf 1630343) (lf 954857684640202796) (lf 1630343) (lf 1630343)) (node (lf 1441187618913386528) (lf 8560081960708442816524) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 15369789603) (lf 3211631)) (node (node (lf 10805715085) (lf 1026930672914726976) (lf 10805715085) (lf 10805715085)) (node (lf 48933703852101) (lf 792721500716531744) (lf 48933703852101) (lf 48933703852101)) (lf 13355938164155175485482) (lf 900814492534374444)) (node (node (lf 87971467575436) (lf 1053959968602800214) (lf 87971467575436) (lf 87971467575436)) (lf 5704933395) (lf 958525) (lf 1053968765702455398)) (node (node (lf 11745468587) (lf 7231916385199915925512) (lf 11745468587) (lf 11745468587)) (lf 119311374647496) (lf 3244331) (lf 8486529180390187106332))) (node (node (node (lf 1400971) (lf 8412670155297269645356) (lf 1400971) (lf 1400971)) (node (lf 55531042021443) (lf 1044926379994693652) (lf 55531042021443) (lf 55531042021443)) (lf 15638241477) (lf 3187075)) (node (node (lf 10182981046450943836164) (lf 1053962166686400576) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1044945627757707400) (lf 882796791798988838) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16040943847) (lf 117653515976715)) (node (node (lf 1318945) (lf 630578719991365640) (lf 1318945) (lf 1318945)) (lf 102762974726248130400632852) (lf 3318163) (lf 1053928081825529884)) (node (node (lf 11611234445) (lf 8781532959386884407304) (lf 11611234445) (lf 11611234445)) (lf 999919527894007962) (lf 3506497) (lf 116553870131240)))) (node (node (node (node (lf 1335431) (lf 963886874261880872) (lf 1335431) (lf 1335431)) (node (lf 26941189365801) (lf 675616911396077580) (lf 26941189365801) (lf 26941189365801)) (lf 6376087639) (lf 3490135)) (node (node (lf 647215) (lf 126450682822710) (lf 647215) (lf 647215)) (node (lf 47834058006599) (lf 891817189890899990) (lf 47834058006599) (lf 47834058006599)) (lf 135805189808295) (lf 954848891969896476)) (node (node (lf 118757994446984) (lf 981894677983346760) (lf 118757994446984) (lf 118757994446984)) (node (lf 14765605060) (lf 8191246178216592326704) (lf 14765605060) (lf 14765605060)) (lf 974931) (lf 9060679744)) (node (node (lf 15369347235) (lf 8781325793804024987656) (lf 15369347235) (lf 15369347235)) (lf 135804653084887) (lf 3178773) (lf 85769960472604))) (node (node (node (lf 1122437) (lf 126451891093544) (lf 1122437) (lf 1122437)) (node (lf 1396180759362191382) (lf 675616915288408076) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 1585318752055656528) (lf 3506533)) (node (node (lf 7600842271574581133446) (lf 117655797940278) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8486466157489704943750) (lf 7305793443383040573466) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 57731139051561) (lf 116553870016523)) (node (node (lf 18143888236557) (lf 8634103163766457532500) (lf 18143888236557) (lf 18143888236557)) (node (lf 14966972619) (lf 1044943972181082182) (lf 14966972619) (lf 14966972619)) (lf 8121147479) (lf 116557293224020)) (node (node (lf 126455515504774) (lf 6494001586253917896712) (lf 126455515504774) (lf 126455515504774)) (lf 48934106603593) (lf 3522845) (lf 7896161312436369653788))) (node (node (node (lf 9740205138888510980100) (lf 1035922479140831276) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 5033746499) (lf 891789697402585100) (lf 5033746499) (lf 5033746499)) (lf 15772442819) (lf 3342703)) (node (node (lf 792721505079361672) (lf 963886874261880896) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 48933166948361) (lf 882793493264105504) (lf 48933166948361) (lf 48933166948361)) (lf 130857655943338) (lf 981879285827190828)) (node (node (lf 2214846491) (lf 1035947769116541018) (lf 2214846491) (lf 2214846491)) (lf 14430150867) (lf 1711431637323710524) (lf 126453166309478)) (node (node (lf 15772000427) (lf 8781442887394336833544) (lf 15772000427) (lf 15772000427)) (lf 12765570287955625001034) (lf 3391789) (lf 1035913684256079900))) (node (node (node (lf 80999653353768227677749252) (lf 8043744281021662281772) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125907571876035) (lf 107757508788244) (lf 125907571876035) (lf 125907571876035)) (lf 61029942616103) (lf 3416479)) (node (node (lf 47832447049751) (lf 125352379449408) (lf 47832447049751) (lf 47832447049751)) (node (lf 1663051) (lf 8191246172719034187814) (lf 1663051) (lf 1663051)) (lf 16040911023) (lf 9060679734)) (node (node (lf 35736342732817) (lf 792708304429285384) (lf 35736342732817) (lf 35736342732817)) (lf 990910679573217476) (lf 3178761) (lf 7379472334386467536924)) (node (node (lf 3288719403) (lf 8191246156226359771144) (lf 3288719403) (lf 3288719403)) (lf 761941) (lf 3162439) (lf 8053506088))))) (node (node (node (node (node (lf 548869) (lf 125351036977192) (lf 548869) (lf 548869)) (node (lf 11879702699) (lf 8560199052099731406856) (lf 11879702699) (lf 11879702699)) (lf 14832853149) (lf 3162443)) (node (node (lf 10537279629) (lf 8486484153190006341676) (lf 10537279629) (lf 10537279629)) (node (lf 15369576645) (lf 118753162035220) (lf 15369576645) (lf 15369576645)) (lf 131407277777123) (lf 3359103)) (node (node (lf 14429708439) (lf 8043735289215570313288) (lf 14429708439) (lf 14429708439)) (node (lf 15772278987) (lf 1044926379995037734) (lf 15772278987) (lf 15772278987)) (lf 17248936113) (lf 119852807749639)) (node (node (lf 88521290514576) (lf 999873890375335944) (lf 88521290514576) (lf 88521290514576)) (lf 1761367) (lf 3326217) (lf 8486276978811053899804))) (node (node (node (lf 1597587) (lf 1026938369496236072) (lf 1597587) (lf 1597587)) (node (lf 91880723694654925561987088) (lf 792710503452540940) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1004422578034032798) (lf 3490139)) (node (node (lf 1433745) (lf 1026930672914726966) (lf 1433745) (lf 1433745)) (node (lf 98531217821735768226848774) (lf 7969885235038023893014) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 9076870068535266164902) (lf 1035913685262712860)) (node (node (lf 87421711769747) (lf 1035937873511891016) (lf 87421711769747) (lf 87421711769747)) (node (lf 1695823) (lf 108864402489414) (lf 1695823) (lf 1695823)) (lf 13651122103079349665842) (lf 1026930675263766600)) (node (node (lf 125355869618308) (lf 8191047997842755108872) (lf 125355869618308) (lf 125355869618308)) (lf 118211661586583) (lf 3211543) (lf 1026906483658850332))) (node (node (node (lf 73735) (lf 963864884029079596) (lf 73735) (lf 73735)) (node (lf 1392794) (lf 6494001588452941152268) (lf 1392794) (lf 1392794)) (lf 7181475939) (lf 3457383)) (node (node (lf 2214731785) (lf 1053967664244621366) (lf 2214731785) (lf 2214731785)) (node (lf 40136939708425) (lf 8560181047596826542106) (lf 40136939708425) (lf 40136939708425)) (lf 15638241481) (lf 126452897726504)) (node (node (lf 33537319477269) (lf 8486484176279750525014) (lf 33537319477269) (lf 33537319477269)) (lf 5436465225) (lf 7986667575) (lf 1026940568519524363)) (node (node (lf 1333122667527872550) (lf 7969741112153366380552) (lf 1333122667527872550) (lf 1333122667527872550)) (lf 8120901717) (lf 3326247) (lf 8043744272225569259548))) (node (node (node (lf 1138699) (lf 8043681230626878980140) (lf 1138699) (lf 1138699)) (node (lf 15235326147) (lf 972862187813158932) (lf 15235326147) (lf 15235326147)) (lf 13134604257418583777378) (lf 3375481)) (node (node (lf 10403111059) (lf 116556286296128) (lf 10403111059) (lf 10403111059)) (node (lf 119310502125765) (lf 7305676356389798494246) (lf 119310502125765) (lf 119310502125765)) (lf 1639370194860933164) (lf 94567060668460)) (node (node (lf 6375596055) (lf 891789699885613068) (lf 6375596055) (lf 6375596055)) (lf 14430134467) (lf 25636552798) (lf 85766202261532)) (node (node (lf 26941055131661) (lf 1044939576282251272) (lf 26941055131661) (lf 26941055131661)) (lf 122610379350171) (lf 3359031) (lf 963864884028997672)))) (node (node (node (node (lf 548899) (lf 954873077803057192) (lf 548899) (lf 548899)) (node (lf 11745452199) (lf 1044909887320621064) (lf 11745452199) (lf 11745452199)) (lf 1826911) (lf 3342673)) (node (node (lf 11611119757) (lf 1026915281094344748) (lf 11611119757) (lf 11611119757)) (node (lf 15369674949) (lf 7305631311597431685142) (lf 15369674949) (lf 15369674949)) (lf 131407277777095) (lf 3473791)) (node (node (lf 14563942551) (lf 954873080219074632) (lf 14563942551) (lf 14563942551)) (node (lf 129207314800843) (lf 891806190077001770) (lf 129207314800843) (lf 129207314800843)) (lf 15973810352) (lf 125353654517824)) (node (node (lf 1368227) (lf 7231799291609604079624) (lf 1368227) (lf 1368227)) (lf 52232641372183) (lf 3293453) (lf 900805692213346332))) (node (node (node (lf 872488965) (lf 1026940568519524392) (lf 872488965) (lf 872488965)) (node (lf 97318457409680) (lf 909804095509004300) (lf 97318457409680) (lf 97318457409680)) (lf 6376104025) (lf 3440993)) (node (node (lf 1695883) (lf 1026937269984591926) (lf 1695883) (lf 1695883)) (node (lf 127007486189767) (lf 972859988790345750) (lf 127007486189767) (lf 127007486189767)) (lf 57731273498697) (lf 85770967646236)) (node (node (lf 14698127515) (lf 8634040113371674230868) (lf 14698127515) (lf 14698127515)) (node (lf 7449747535) (lf 8560181070686570725444) (lf 7449747535) (lf 7449747535)) (lf 16510632146) (lf 1053952273028038728)) (node (node (lf 56628540153895) (lf 7231844327605877866504) (lf 56628540153895) (lf 56628540153895)) (lf 8191327264458147414166) (lf 3326231) (lf 7822320292945868685340))) (node (node (node (lf 1122439) (lf 1053936877918666796) (lf 1122439) (lf 1122439)) (node (lf 12819218590) (lf 7305676342096147333132) (lf 12819218590) (lf 12819218590)) (lf 15504023779) (lf 3457387)) (node (node (lf 5436088337) (lf 954873077803057216) (lf 5436088337) (lf 5436088337)) (node (lf 57730333745223) (lf 8560036935707285307424) (lf 57730333745223) (lf 57730333745223)) (lf 13355938164705535475786) (lf 94561624227847)) (node (node (lf 88521223397517) (lf 8634103164865969160278) (lf 88521223397517) (lf 88521223397517)) (lf 5839167571) (lf 1693419988264583272) (lf 119855828107354)) (node (node (lf 10994466657705893576714) (lf 7305676339897124077576) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 14564384981) (lf 3522857) (lf 8412697168098940895260))) (node (node (node (lf 614411) (lf 900814491527741484) (lf 614411) (lf 614411)) (node (lf 14161633475) (lf 972865486348091412) (lf 14161633475) (lf 14161633475)) (lf 128108474425541) (lf 3473785)) (node (node (lf 46731190509587) (lf 117655797940288) (lf 46731190509587) (lf 46731190509587)) (node (lf 128106595147913) (lf 999903582021730342) (lf 128106595147913) (lf 128106595147913)) (lf 7449927759) (lf 116557292929078)) (node (node (lf 12819095707) (lf 6124949611188743929864) (lf 12819095707) (lf 12819095707)) (lf 1744981) (lf 3227907) (lf 981870486713860124)) (node (node (lf 11068532865974057410602) (lf 7969876220142187741192) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 999920078253867162) (lf 3375425) (lf 94566053412904)))) (node (node (node (node (lf 1335429) (lf 1035937872303685672) (lf 1335429) (lf 1335429)) (node (lf 16040452263) (lf 8781623031379431981064) (lf 16040452263) (lf 16040452263)) (lf 778327) (lf 3490133)) (node (node (lf 385035) (lf 117653516058678) (lf 385035) (lf 385035)) (node (lf 8412670170696942895236) (lf 8560036930209727168534) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 127008828350631) (lf 774704900767711243)) (node (node (lf 14563942537) (lf 963880279473832008) (lf 14563942537) (lf 14563942537)) (node (lf 13624713357) (lf 882802289357127728) (lf 13624713357) (lf 13624713357)) (lf 958547) (lf 128651921014848)) (node (node (lf 15235080355) (lf 7969669054559328321544) (lf 15235080355) (lf 15235080355)) (lf 122610110882003) (lf 3260687) (lf 1026906483658768412))) (node (node (node (lf 4630618117) (lf 1053967664244621352) (lf 4630618117) (lf 4630618117)) (node (lf 1396146124410372118) (lf 1044912086343385100) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 6376005665) (lf 3391845)) (node (node (lf 1433759) (lf 981902372551442486) (lf 1433759) (lf 1433759)) (node (lf 8486430125394151096454) (lf 7969714100451206758426) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 57731273269289) (lf 4295294987)) (node (node (lf 8043492070650799079562) (lf 8634058127770183745620) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7449731143) (lf 8560199086184591867974) (lf 7449731143) (lf 7449731143)) (lf 2023543) (lf 1035944471588290644)) (node (node (lf 95668720124038) (lf 8191075019440519381000) (lf 95668720124038) (lf 95668720124038)) (lf 9076798001593970114710) (lf 3326235) (lf 8486403079600620503068))) (node (node (node (lf 1122313) (lf 963864884029161516) (lf 1122313) (lf 1122313)) (node (lf 175926222913568) (lf 891817189219811340) (lf 175926222913568) (lf 175926222913568)) (lf 15772475619) (lf 3244399)) (node (node (lf 11879456909) (lf 1035937872303685696) (lf 11879456909) (lf 11879456909)) (node (lf 57729796874309) (lf 8560081971703559094304) (lf 57729796874309) (lf 57729796874309)) (lf 131407411962027) (lf 900814488306286603)) (node (node (lf 120957017759898) (lf 8486529214475047567450) (lf 120957017759898) (lf 120957017759898)) (lf 6107619411) (lf 893021) (lf 1053968763756265483)) (node (node (lf 129204361732267) (lf 7305703361494888349704) (lf 129204361732267) (lf 129204361732267)) (lf 1794139) (lf 3309867) (lf 8634103132980131954716))) (node (node (node (lf 1663115) (lf 8486457131592242069548) (lf 1663115) (lf 1663115)) (node (lf 55531042054213) (lf 96762392346644) (lf 55531042054213) (lf 55531042054213)) (lf 127558718603460) (lf 3219847)) (node (node (lf 1243039678052057092) (lf 119854821228608) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 8560262138234951729288) (lf 7453376409769309945894) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040943823) (lf 119855827861558)) (node (node (lf 35736342749213) (lf 8559919828922833928200) (lf 35736342749213) (lf 35736342749213)) (lf 102762974726248130400518164) (lf 3449251) (lf 85769960357916)) (node (node (lf 11879686285) (lf 7453376393276635529224) (lf 11879686285) (lf 11879686285)) (lf 1810525) (lf 3522881) (lf 119852807667752)))) (node (node (node (node (lf 1597575) (lf 981901273039798312) (lf 1597575) (lf 1597575)) (node (lf 35737416622121) (lf 693631310173995020) (lf 35737416622121) (lf 35737416622121)) (lf 6376087583) (lf 3359067)) (node (node (lf 81605370723245044590002182) (lf 128649974513718) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 56630687899719) (lf 7305793441184017317910) (lf 56630687899719) (lf 56630687899719)) (lf 9076870068535266394310) (lf 963856091224653852)) (node (node (lf 1269787) (lf 8486529204579442917448) (lf 1269787) (lf 1269787)) (node (lf 13557596300) (lf 909823887121399856) (lf 13557596300) (lf 13557596300)) (lf 974899) (lf 8053587979)) (node (node (lf 1876131) (lf 5903651732698609958920) (lf 1876131) (lf 1876131)) (lf 135804250415303) (lf 3195157) (lf 900805692213428252))) (node (node (node (lf 1155205) (lf 128650914381864) (lf 1155205) (lf 1155205)) (node (lf 12819194011) (lf 7305604284502109274124) (lf 12819194011) (lf 12819194011)) (lf 1585318752055656480) (lf 3539301)) (node (node (lf 1187857) (lf 1026940568519524406) (lf 1187857) (lf 1187857)) (node (lf 1646665) (lf 882790194729222170) (lf 1646665) (lf 1646665)) (lf 66527500509225) (lf 119852807553035)) (node (node (lf 33537319477275) (lf 1026937271326900308) (lf 33537319477275) (lf 33537319477275)) (node (lf 16040714443) (lf 8191327255104513048646) (lf 16040714443) (lf 16040714443)) (lf 8121147447) (lf 1026938371845161046)) (node (node (lf 26940786663433) (lf 7231871349203642138632) (lf 26940786663433) (lf 26940786663433)) (lf 66526426882133) (lf 3391779) (lf 8043735265026314502172))) (node (node (node (lf 79791760605864921497911300) (lf 1053936877918748716) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97322144410151951708749891) (lf 8191246158425383026700) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 15772442787) (lf 3482023)) (node (node (lf 1204243) (lf 981901273039798336) (lf 1204243) (lf 1204243)) (node (lf 57730333810761) (lf 891800692518862880) (lf 57730333810761) (lf 57730333810761)) (lf 129207784521898) (lf 981879282806915083)) (node (node (lf 2214846487) (lf 1053962167626055770) (lf 2214846487) (lf 2214846487)) (lf 14698586323) (lf 2105565) (lf 128651921129578)) (node (node (lf 15772016811) (lf 891817188951375880) (lf 15772016811) (lf 15772016811)) (lf 12765570287955625000986) (lf 3457325) (lf 1053928082765594652))) (node (node (node (lf 9887580933094851559428) (lf 8412679162496524402732) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 14295802051) (lf 108857020432404) (lf 14295802051) (lf 14295802051)) (lf 57731273252903) (lf 3441021)) (node (node (lf 10256632915856606773254) (lf 1053968763756265536) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 58829174300739) (lf 8560181054193896308774) (lf 58829174300739) (lf 58829174300739)) (lf 131407411994831) (lf 8053506059)) (node (node (lf 2214830097) (lf 882780298318872584) (lf 2214830097) (lf 2214830097)) (lf 120960776315090) (lf 3211529) (lf 7822194192156302082076)) (node (node (lf 3288719399) (lf 8560181037701221892104) (lf 3288719399) (lf 3288719399)) (lf 761885) (lf 3211591) (lf 109955995140136))))))
set_option maxRecDepth 524288 in
private def p20210 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa9203ec06900f90a8e02682a28553013415442a7809a0a9a0dac04b03690406024810081ff012407f430180de0c0203fc06900fd0dde29a837686eb14d41ba41d380da074a181c06f0605153e298854e8aa714c42a943738a6a0dca236c53308d91196299846488cf14cc23346398cda191230dc66d0c3517ae33685ea8c6719b431c46078cfa194a0c6c67d0319177633e85dc8b7719f42dd40118cca00422d0c6650b41164633a85908bf319d430345f78bf217da2f0c5f90bc1173e2fc85ce8b7b17e42de46318c6618c2313c6330c4d1876319861c8c2f18cc30b425f8cbe097a324c65f0c9d191e32f86468c77197c31d46418d1219222f6c6890c81139e2f684e68cb717b432e460f8bda183a314c6290cb515be33b856e8adb19dc2b6455d8d0a1572331c6830ab9194e33d855c8ca319e42ae45fb8d0215722dfc67f0ab9149e331852689cf194c273456f8ca2139a12fc5fb04bd06362df818c802315bc008456d8ada00425dcc04b1771038e0ae80e28377014c0dd41b980a606e20dec0530379078e03a81e2856f015415b410b80a2042a048c07101210196027806496b301cc5ac413780e604da15cc05505710aee02a82ba856b015415a4b7784d22dda1dac03d0769038e03580e302760482614c45d0055309e0188bdd8192167c5ee4c2581922f72611c40d02ad0af602a82bc984310ac2168c1f86ca0fca43ec41710f9182e2f6860a983b038407f4c1b820e0eca60cc2b10765305e10985008b2f013c01e8064813f165c04f465985de01922e0c5c10101168e32c85a28bfb17f42be4593813e305c2c94b618a622d825dcc203177117fe2ff86098cee1822116c22d0179305e33b860906012f4604f8bd102010c4e03b8312982b01e41904c1380a6082405e4c118d16158a607c02f01012f4e02382cd0549166e2cd809e978b011c0804bbd8b0218322b8c0470ae116462c8809e8cc3079411445c5977a06d22d6c67d0cc2149a0d9cbb700c1003606381bf03fe011c2d686290b8a06cc0068005178916b602385850b5a2f4a606c1e5045d302e2d485b29793004404f8bc90ad9175e31485d69813083428046058bda18122e0c5c1013d301e2c9809e980b0834285459f8b3e03ca601cbf104b1300606b822e97ff09f45b64bfd8b0216325fdc3f906ae10441ef4bb380a62eca0e7c06d039d071e5f481c717f317343374be98a622fa25cec249044209622e5cb9d0b952fde1dc811c97eb175c314858e97e7035c0fb822e979f01c406b81f7179d2fc633585f297df153c5f6c55d0cd219f433d45cd8cbe17322bcc5790c2d2ece1048bb297d72e3c21f46878cce1a24343841317592fa629c854e97cf1a2c310c67d0c412f96209895e8cd719b433545998b32027a5f1c61d0c661a42309c67d0c252f862a184170acd2f7e2568b668b3f167c33b857e8aeb034c2ba45d18cea17422e1c6650b851606332858097bb012c0df803100b5162e33b858a97b7178c1144bd996d2159a5eac531175a2da62ae8b690d0d15ee2bd86870acd2f3e01f80908ba719dc2e9460380962f52300c09f00fe17062c886750b1115d6038803b012115ae2e085c50ad615d42be8603179d16562ca809e8ae3027c2c885950ad615c42be8601179f2f3c02f4bd78cca18025eac18b03692f4e02d800301fd15ce2b9809e8b5319942d44bd18b5219942ca45738ae6165a2f2c5750bc92f3e00382a48b4b19d42d24bcd80b62ede04f8bb70af916d610a81b780a606da2d5c6590b6915ce2b985ab01fd2f2e33a85c08b6319dc2d845fd8cea17f25e4c6770b252f1e052822e978b03fc02d85a50cea15f25e1c6770b3d2dd603b8b74978315d42e24bbf8d16192e33e864a977b171404f85750b312eee2b885a101e52ee60c581b28bc7027c2f18bb78cea16425dac053042a2ece0c781b6976314e42b28b5d0a992d8629c8b6086fb0a14204837c832f065c29745798af219c25d7c53b096615325d6c5390acd15de3358577175717cc1284ba996f200aa5d3c43f0a6a0d3c317861506e92e960c8803f034d2e8e2a28566974317bc2f3c6890bcd2e7e1ae83cf08160dfa5cec5770be52e6e1b283cf08060dfa2a8c5310aa12e6620285608c2b19b430a461f8d12187a5cbc0db045d2e561c886110c331a2430c4b9388120a3c18e4b91880a0c3418e4b8f8cd619b43174b8d8a8a08e25c5c191048d2e26121824700ea064410881e2970b01dc19d82690625282e5c28a0b059627ea5c2cb85141e0b3c4fc4b87814a02a42154b8585be0b244ff4b8380aa0adc2a482b4970319642d54491856e122624484910a5d05ae0b5842a96ff02bc05a802a96fb14cc2368b7b8aba18e4336867e96f3064c2974b7780aa0cec15a4b75867a0c4a5b9c34501792dc605180b1030d10a605b8186876b013c06c8064875f0ed429583ae884b10a405c842496df1574128867b0cfa17c25b6c1a5033e00aa5b5c40d0ac12da6344867896cf14c42a7846716cb19a431bc67d0c6d177e2ae85df0cbe1a025b1c3f907bd2d862a78b5f8aca2d763338b5b8d121a1a5acc0eb026d2d5e296852b094a127c10b81b696ab14c425f83cb0aa52d4e298853f0aa12d461b0836300552d3e1fc8411169b0d5c1ee4b4b87860f2c46848a587860f2c4524b4991de0f0446d4b47835e071a2a6c5310a99) (ReplayFast.packedGroup 6 0xfe45ec4a1980aa013c50c8b4305c627f250cc2cd0596286259fc055009e284c1668b3e9a130d3c1b94c4184b63102683c05500a6013c16482e11381341602789e49a072e8c680c25119ff17dc3494cfd935607044d64ac9838607145644a7983e608ba4beca7912fa070c5384cfb80aa014c67cc44f094915ae2b581b48d0708140da460d8d06183256bc343056d2b3e56b81bf159d336605480a70a0126961ed81248d1301b403589d10bb308fc4d2427186ce09c429745c7880a0c1421040e582c6039409d868881a7034c03241d180de13340c581d1036a33e42e341d199b207442ec8cf98cb613ca66cc22319b213ca67bcbf10aa533d613b8cf3888e11923a9c3fd0ea533c6186832299d3113c6744cef87f2104c1ee4ced811e07e2146c27d051a00aa618c07700ea30c2241c4eb090533ae29883cb07fe335a674c4c308ed329e653843e99cf2d6c2b24ce58c2e0dca671c40d0641338630386690aa5337e1e883b099bb12ec5b34cdb80e201cc205815899b318a42cc4cd7989e16fa057c0af015601dc0398ccb085a0fc266ac44708cd334e1a88374890f121c2974cd18bf618ec2324ccf8c9213425b4cb690ac9333620983de999701dc0398c1e999310340ac46e58dca0dca62ec53118b929160a08a44998f146c2908390998b138c661c4eb0c0e1a2c65e41998a5e06641234cc1969e0f0c2088cbf8c4218b421f4c3784c230da199c33304ba120415442a789020a9a65ec5410ac932ee06d8169017932e61a182ba996f111c5b34cb596ca153a659c24904a5147e028851e98eb0d9463a4cb1888e11aa657c531195b2d4c1248bec99572f9c1ef451f80aa0eba11ec0d5146108de11b851f04792fd60c5807d17ea073a24dc49b037104860b18120995301745decbbd0695329e3188662994b032c1948bd0994701d410880bc97a301245e84ca183ce327e0c581ce993b010c0154c9b82da039c085471386761c4a64cc40d011e056a64bcb5b0ac52e9e2ad83bb174d3256222846699170d3c1dd837498af2d6c5f04753869e1d4a3adc43f0eaf18c4348475387762f841ba874b8c2a1a323a0c36507dd0df61af837c8e73084412743e387c61d6a389c269056d1b9630b86628d93104c354c3f9087d134e201835f06fd0f8e269866917d20f8c364875289a70f8c3a9864b09a61d5c2708c5689a7134c1f1875309ca1b942ab8621191601ac03783e089a7188426983f907fe0ff43a586a90e720c343a0812f188d134e31085bb0a6201ac037860707c21d2c26986e50e26315435481dd192704bc1234c918c2618dc232852106e51d06035806f069a0d7c1ae874b0e8210741f24c8f89d21592646c35f07053206263847687c70f8c26981a30dc91cb6047832489a7092438943e389a609cc037872d0cd2188403583e30e72312c3a583fd0a62181c64686e509c63202646c06f0e5a19a4310806b07c61ce46258c8b8e9616ec64544d380de1cb4334862100d60f8c39c8c4b0e960ff41e3866716b6192c30985bb00da0dcc1a68521190e1d5c26984e30dca322e64486a918aa1c4a644c405011e04bc0ac4c87880a14e4228830d07da321c26c43e380d601bc64483e307c21d2c2018c6099130fdc1fc874b06be318614783828e5b3184396853907961542630c53918c214e42a883c707861ce43a0828b06ba0e02643c4e9081e158a642c5fb0c92134a641c35d06fd32065c887568d9312ec3644c7f83ba091a63ec45109b131ee202830d07d931e62038c7498ef18b421e4c75825e0fba1f0c41307c10f8e035806f069a0d7c1f1874a98e7185c338855098e30f1c637c5390aa231b629c857b0ccd31ae29c855098d31154229802a98ab0ffc62a4c67878e0dcc139832498cb0d7c1f64c638a560fb2116c22b0459312e1fd8c4a97e32fc41294c618772154262fc1dd09b531765f6854c98b707741204c598322078a62bc06f00da313262ac06b00d2314e125814b8302052a628cbfb0c46313e3358550989b111c2694c4b86a20f8a624c595001606d2623c40507e5311613082e7056917f615285fd00bd310e22b84d8988300cc16382a5187f17f402e442188420d941f643e987d22d6261ec173085930a622f8c2884db01c40ac426b84da09ac2974c3b8716040261cc35107b930de17482b6986b14242b045078a0e1582619c45108ed175e101818b00da012c2cc85d703a5048607281209777082c12745b3977616ca5b9c17316e530c622b84de985f0f341ae837c8a4f13dc05e425f84be149a5b9c21916e530b622884de985716842c64c1d81fe282e50580f2981f10241bf4c0b85d20ad25e9c2e100c12f165bc81a68cff062c0fe867e96930404505c5a50b391a260808c0b02451a1613082bc8b1f175c2c786448cff19fc61246838b02017a340c34304c20ada33fc57d0ba2074a33ec26105d20a5a33dcb7b08d519e623a82968cef160403046758aba17dc129426584ce0994297466d8432093a2e0c0690b81171602585c489230154248456b809a15aa332c4ab1415197e5a58b488cbb057c60e465980aa1962329c15f178900360af800c8c9f0cac5e9464580d2303a02fc04700bd016e023805a80bb011c02e4061808e0182234c53308d111ae299846a824301ac090408180d202020e8c06d03a1048e0358122824b01ac09242a5809a)) (q (ReplayFast.packedGroup 6 0x2c400d89a7028225cc09189a3026e053c08e4123934e048c5b8804f00a22fda091c04f00aa01444c880e102c604042d38bc30b6205044b9813901ea048c01c89e9062e27dc1ed8d1313f90506027805500a2264407081e71346058c5a4814083cf00d4027805500a2264407080b30162006c09b813901ea16742d085a50b1a04044ef809302be08fc03e89b1139e07940f38b9713ad269e1dc84d313430f2c39e4141806a050407a434788ee14b41c14335851e0cd2114c04f00aa0f044fd8119136227e421b8055009e0e1c05a80b1085a27f2017c02f04520d1a4cec5030ac1263e02a804f135e26d416089b093070154027898313d227e416b89fe9307128c4f982c1141d25fe16089c492f3275416089d88b83015402985490949129e028804f131e0b044ca44a38596128a1a3c04f12fe260a114c4a705b208a41a344a7845200bc02a8a7a866b113c23b4229805e0b1c1668a7c805f129c4ce822900a200bc1c78a64805f129c114899d066a014c028897905a62a245328a7302ce00bc518831b062e2a1461a8a7700de01144c0402f805e03044d08a7700a629cc05980a3008a08bc28281e5151608142e049a1818200bc0298a73008a004c00e81ff0b82079423a81a692f3013c4c144a7894e267402782cd045210dc08c8978933b129c114805514fe10dc08c8a6a933714f42a845798af20dca4c0c0c9037e07fc2c88bd10afa000c02d44a780aa129c4c08a8105c229fa4c0c2d1059a2a1a253c055009e129c4c0466580aa013c4cd8665133a0b24507499b85a2266a4cec055009e199450a499b859a0b4c5a2499983161712301c2030c05264e6368be8931b0fec669498595b60b3456e47558a9a325c333474196560b6459d471180aa014c57d8d0715f1178e2f182e105c62d022f1cb3b05ca2cf2253c9850592260a114c04f02d608a44c144a3858a27b2239c44709c2119a238c52d0a520eca114c16b045211c41698a8888e305ac1a34397894e14a4251422982d608a41a3c05514fd08a60b5805300a20114009801d058e0b445328a7314fa2a1c1a3837b051e069c0f285610a12140c08c8a77151629b406481bf03fe08a419b815f0d2a178a1a3c2bf058e19e453e41d1870e0f520b5c1d100aa01440b58471155105ae0b581d1016a02c402a8347085a2a0a1a3c16b057e0d240e88347072e0f541b7811905b202c402a801b006203842388ae1165a0de41bd847314be1c4409c813b158a0c5c1f681368e23014c02a8afd006202cc07a85a30b0630945f98b1c88e70514615447182d6342a1cec39d156a0504521439d828a04ec51f439785c202d4058842d167d05ae1c3834705b20b840e88349057e01540298051003e004c00e816b072e0a5c595897f153e2bcc08c80e115b6194c2d38b810b16160c6128b150e22069a0b5c0b500a2013c1e78b3f023a134c0b5439788e60b6417182e100aa2cac5968b2f073a0e5c238852e8e2307940fb864514b111ce17182e100aa11d450c8b41073a0e5c239852e8dc70d742048c608c1313042a48cfa8bff14e42b14593861a13621a3c34707720f2c1e283c10e861cf4237c40919050d1e0e8804f00aa27f42378347069202d405889fb023226044d88593070e10b22c9c04f00aa01444c8815f01c2014c4e080b501622f4410189cf13be10ac1eb823f01ca268a237c04f00aa02d4058806f00d627dc4d1833387d610aa0e8c347016a02c40e88a191a160e1c21582cb059a013c1648a151312266c50c833302323432199c15f07ae038407281011352169c1f586091a2a281a0e8c2cd016a02c40e8842d0b2507461a4834705920b3468785030a120afc160855f03a21d0423782cb06661d52237c3d700a601440278045138e27244c689cd137a0fac10089c300de0974180860b0b36057c08c89aa86670e1c1eb8051009e164c1f585ff08de267419989928bff285c1998a028b2702cc058824f1a0911be1eb801f00260f3c14b832108de130426c85ff02be164c24087110dc6060404786a68b27013c02289dd141207fc037825d0b2517fe02785ff090204644dd45ff8eb21cdc68885528667097419985ff06011d5616082cd05920d1c02789ef133227c23a0c2bf06920d1c16482cd0582343c2af85030a12074405a80b1009e1d0421689870eaa26661e789a0930f02c4059804f049e278a3aac3cf0cf11b8e3aa87370eb21c44371853507fa154c12484e317d91d0650989f107de1d041bc83d483a302d4058805300a2013c022842b142627244f889991436276c10281d1134e01ac0b18c070b6204644c380e3136d07460278053016a02c421589c91436120410280511332011400d81370232056c4db831702be28140e889d3047e3412687c2c1059a0d1c05a80b1009e343c4f889a113d610aa68bc40b070527ae1af84030705268602782c100a20b344c782c913de0afc1ea8119070e26bc4bf815f01c204042d386091a260f5c07289a107d627ac68ac25d0601344e05a80b10855343e15f8d0f0cf3007c00986789a2319c431885fc9a1f0b246878b3f016a02c421584030ac130ae03f8c2b01e9343e1bd85608bfb0ff421f400f801e00142fe499b80aa0144027899b05962642686c055009e26e416589b09a1702d4058842c92ff01544bf82cd05b229ea4bfc055009e2604160897e9687) (ReplayFast.packedGroup 6 0x3940ff80cd009e2784344804f13da00e412d815f01ca038402281a91786079c4e881f701e506a62d381a9180d07f6060807d023226444c741f7809e04ec2ec41a9853a04020bfc04f018201f408c898f03ee003402780c100fa260c28282dd01ca128c08c898f04360b0461a81fd098206a40bf86c304ee102435d41a9809e01a40378975063228020bfc02f0072003412d8337040a057c06080450352269c2ca817f081a1aba16eca11058227d20fec00d0182039402784a30436120436381a90eb107de4c889ec83532fa433785cd03950396029804f12fe26fa060c00d05a60b34163802f006201f408c80e1057e02d4058805301ca0b8c06380c103522c1c57a81f700b630d457582dd03fa0f3c2ce85a5019210b458241f7859a0b1c0298af501c202d4058857d0b4a17e40648653160a0e1c14d829d062e109c58083d7060106a602282ff059a0b4c0d48b2303ee08a217fc15f018e038461281bf03fe15f42c085a51796194c14f829d189106a60af80c7058e0b340708045035230d458b8c25037e07fc2be85810d2a16542d2829d0ca506a606382bf059a00c4070804503fa16742d18c350b4a160c18b805b184a2c7c03781a881830afc16382cd05a600c407080530182296c5258a6303fa168c2c18c35184a294a060c2d3059a0b1c07082bf00a60bfc58380c115e90bfe0a28069018e00c4070804505fe016c50581a982be031c01880e10cba194c0d581a905360a745e442ff828a00c4070859e85c70afc16382cd05a6038402a898505c62b92060c0c10062004c00e847503fa069c2d081e50b1a1912171c053159a00c40fe85a3186a160c6128ad481cb003403e82d3059a0b1c08c82bf00aa03944c28ae503a30dec33c40e5801a0b4c166807d005e038415f80e506f60c6c17181d10ca50b8e01885a70b1601fc33c8a6281cb0fdc00682d3059a0b1c03e83b9005e0afc058801b081a1014204813707aa2afc1c380e502761abc34e855306a215e216ec053037e2c1c33c8af48243051409d8a4080fb003409082d1005e0b3401880e10162028c0298051009e04743328b03030e01f409c8c3517ba2c8212fc05100aa0ebc05a80b104bd04860068987071a04841e5874284bf134c2154235881e264a0e7c253036317cc091c66b17d1048623783c5134103fe12c844101eb18c42fa4011806a01a4070815f00fe030c2c685890b5200442c881b101fd03260b3838f02010036006812300aa032409080f516360b8458c40f5824203d4017812300aa178c0e780e100620afc3888c250afe089e5e181fd8cf20dbc07b41cf80aa014455382e11549048608c800c81eb0034091805502321d0417082dd1651032603e8c3500aa04642f1407d8162028c2068186801b048c0178055001a0324569807d00aa07f45718c350636073a03ec0550062290c060812101ea163403e81e5045103d60908055148603040288a8f01c2014c5658031057e16042d0805b01ea070c1b78ae30cf2073e56d82d915bd048602a8a43073a2b6405980a300aa08fc5688c0d00a60154565818b040603042c781ce819300bc02a800d00a62b2c0918c2503fe15f42e88ad902420324521839d047e328456840c9805e048c0068055024204e40298acb184a16142f281ff037e032405180130cc202420fec2e315bd048602a8051151e03840298c27159500360068121024600bc15f805500a601444c88af9154a2c640708c250afa169432983c103fa2cea090c00d024600bc02a8051044e26445528ac30242038401885b2844f048c017899100aa014c57c822704062c9c11f8b0e844f01540298af9018e00c405980a3045e07940fb81f314ba2fd458741fd81c200c42be857f0b4a2f0c32980f5070e0dbc1ea400d824600bc0518055002604e40a2813b001a2974561809103ca2f3c02a805315f22c644b98c250afa2c9c2e8823f193e2c3a006c02f028a04e409180c700aa028c0298051008a004c16c82e3135200345498a3b153e2aac048831b062e079461a8aa3153225cc0378329184a06fc2be85850b2217940bb8226801b006c09c80b1005e048c16c82e3135204dc0a28055057e014c070815f001a1c445248af315fe0c5c0fe823f15d907f602a805315ee01bc2028c3515d202d40588ae703fa19e46528379070e10b41f6400d82be00bc07080b10272006c09182d905c626a409b8145018e00c402a80450ba6259c5308405186a29444b98c25001a15f42bf82350466295c2d2823f0ca6293c036867f03ce16441ac82ff089a097a4d7c4050641174e091802f179e0b8c02a8973137626bc4d885d306522cda4ddc0b1003604dc16c8055062e0fac21b8b2c936325cc058801b026e101402a8561135e174c19783290a062ce24d7c06d00de2c3411f8b2492e701540ff8203162208fc58545d38146004c04881e502be0384063803100aa01142c88c070ae615f42e9805b184a06a44b981cf161526a609d80c700aa014c0288045073a2ae45468abd158e057c18d8317158230d40378329157630940ff8bb6934f16a4070865d035200424d1cbfd184908a605980a3045d048e0278055005e08a409189b113f2264621b816a80ff051403f49738146004c0fa809083cf01b40c5856c828300d403fc0c300fd048e02a804f024604644fd4123878a013c02a80510772))) (q (q (ReplayFast.packedGroup 6 0xffc3e94a07848e090c10881e2940b0fe445f4a0390b22d3c42b4a0189721ffa4ffc4b9079627dc23342df87f21dba16dc3f90f490b3e16f82db059e2ca24fecbeb0aa127ee139838293f309cc4ec49f796ca15324fac3ff0f5927ce22784c108ed27c62a4852e93df13842718784938b13844e249ed87a60dfa21cc33f0a1d10be4f18439085e27a61298cff1745278e5a9858d0cce10c42d949e184422dba4efc3f910e51efe1fc83ff0f7d27762bb854e8eab13a410d8510875b1d541d649d989c232d467949a993522efc4e849d789ca181a31ec2770c7a33ca4eac27707c218f6672863c93a709242c644a9836e12a24e0c3c504ee0dca26ac6210c96312c4e084d493a313ac2a08562939f0d4437249cd888e154c334863708cd27261e385390492335a4e3c2490cc527060e689c0938b138c42d49c3867e142a4e0c11f048d0dde1bb863c8bdb17b433349bf888a14ec5ef49bd89c633aa4ddcc050a2518766048512872318c430e86170a860d3c20b83908b47105c2d146e58a6a1b924dbc0d70a1d26d625c83e09367131428549a18a7626824d8c21b0a1d26b627487209353112c27584ce8bbf177c0f845bd830219d20a5c5bd0bee06041258247023e052c12a8079043607e21bbc61706ed269e2628396934b06043a049a386da04d41f749a1895a153a4cfc3bb12a1265e2a4849e932b105c6534991848205bc09b498f888e13844c5cb7b08cd09be13780eb16fe0c4a41ac4bf096620d24c3c549095125261e18948930b02e4127497f887e2e3c2a64979882e25124bac40912e70a441c1496d8a72313a326c64d0c6633ca4b3c00d0e6124ae0068700889b14f422649058c4231da361c3c70d3a154a00fc01f0d851d56296849e8e83300c2a8472d89c23132390c5450ac91c460c180bc8d8702d4189469d881a19a43098c668cf3112c29d85ad0cf1048e091868c8d130da40154683850e33a20b6c16d01ce04da33fc4ab0aa519e6334854e84e309c418946658826105c495466187860f2c482465d86a233ba1c8c37307220b0421e4653805619161b4852e8bf31e9c25d87668bcb17dc12845e389d60f2c0e845d989d607422e9c413132517463488ba28b672d6c5d145af8c3e18aa2d2c3c706ed135622584eb09a9168e5f087570bf9168602183248b3f0a24192459d8c921a3c2b2458f830216365f88b528b13131c14382f48b0b181c3348be88af30f141e389228ad70f141e389288a0b12d44c944a78426143a251c00d0e4105260c0814889370f141e383bb122d123e27084471909116e29c8cd6889b0f0c66b442795922b3a14dc53d0535079e02581e687d305944d243e189c233d21cec40519e10a9e19b82a6872b082c65d438d87f20f82180c407060103de0b880f686f71034396435989c232c2199c21709350c6e0b9866c86330ff464540d3880e31d201dc03b01a50c560b883e8861712040074301825e0fc217fc34107363112171c3d1075d0b7625884e51929082610481bc85a7063c0dd400f801e15aa154c345053b05cc215429b877e0d3c1ca41218242291455b425b848e07cc5c442278322069a0fec35f07dd07de22d802a83a314e43aa4141891e2b5a07bc33d066501fe22e830b09b100be020809080231204341400d80a20034008802f00fe0b441668aae80ff0144027899705922652017c051009e0044006802f00fe04644c5407f859a014408c8a90805f0144008800d005e014c0a08031059a0b4c0e880f7152a2acc51e8c3500fe268c54d40f788120afc02880f70cf22aca0e8c1d1063603da0e8c0c705a60b3402880b50162014c02280f7152a2acc18b8c35155a2a6c037833104ba07fc612857d0bf21644180816107ae10ac558416b881a056a0a0c04f002201444c8899481ef014425382c7059a2a82072c4090705030608085a7178603da03ec3fb06a20dca01ac56316ba1542008c07d005e003415f8119018203940a0803502d600440e88141182a05aa008c2cb00a6013c0228d0d0022272a0b5c00d005e01f406080e5028200d408c8053009e05ac4c889aa83533264373416b801a00bc03e80c101ca050401a832b0232038402781a9136625b4686806f063605ac1a48167071e2f440ff8c35135906a6017800d00fa03040728141132200d608c8053009e01140d489c5136a004601a806901c2057c061801100fd06a608c80e100a6013c50089c5136a25d4198825d02be0c6c0fb89d9035204042d78605055211fc61a8a0e8353013c0d441f7809e2804198806f00a6271407081ff02fe06a61c3838f1a1628320a0c07d01ca030408c802f01c20034029804f008a0c5418b81f7044e07f412d89c5136a057c0a280c3028200462c6858b0b5206a4080809d0536004212dc0c100fa046461a89911a1907f6060807d0232013c0fe4227809e01a44ba82cb186a25da0fbc0e5062e01f40608119009e07dc03481fd92ea26444b641f781ca0c5c18a807d01820464006802f0162013c00d81f7136a26b44b68d0d01a207f40b38163136e267c1f5815b026d07f601a804f00a626ac0ff80e1057e011411381a883ef039418b80c1009e07dc4c8897483ef057c060802f01c20034029804f008a051406181410b1626440d489c503fe27620bfc15f019a2f42072c00d0182013c0bf897900fa04644c7802f03fa) (ReplayFast.packedGroup 6 0x1384483456b89ca111c2b586008bc315745c4812f0a662e7c2f0888911ea23044a484e50492278c656460196ce12ec401426f878609ba2f0cb9f0bc214f429f88b68bc3111c2708b6713fe12ec31e88128abb157420985e11206224c41f82490442340c46645e187f203145c4812f023e14cc22385e108ce263c31a861f0c911786223841307f203142058533173e18042f0856b097a23bc46d8bfb1482188c139863308d515ae29982490ad616fc313863307be0d641a689fa879b0f34641455d971204bc312895f111623dc062883304422eac3198cd506b209cc2ae464997f62e7c47782491105189647b8249111518065cf8a490fde188c25e863310de11ac1398a408bc3203436e882c8abb20cc25e8a41123911561e38509139e178444488f509ca092422a84bb0ab9178627083c70a72241c28489cf09761fa4270855d87fa0f1c28489cf0a62201465687f683e3142448680370a7214c40f8893711ca21e450c841304922f620f8c509121a07c401b448f898a23a20f8c44703e214e465b41f18a7212ec40087e5049206641fc881e833314e42988a170a6221ca01bc037003e23f449f853512c6223c27183fd0492181c3458a4312c206644ad8413174623220ccc12f17c225441b28549033107be20985b282530d9c22c89f0806f00dc062c4e509c2224a01bc9690a1200dc445885114be260a01bc9690a120ff4299803711422334461856b0c4e2a1201bc3fd0a6624cc28483fd0a6604e409482430482047c0e68545018a0924303855d0bf6123c5ec89830d16178431d806f083610643a6872103e207bc1ac84ed006d03161fe88f714ba188c31286330c921cb417e840d13520d6201bc0c5006e1802094c50907fa14cc5c4811f0252093c10c82150a8a260c47b82490bf633144c78bd90c762574255841706b20e5c4a58277056224724c1c3fd082629745f38ba292d321ec4738249121a14cc284893907f2104c303868b174622d249ac61f14c124ce481824916de088441f47f589761fd2326c64d09351f9666e87e490e721cc46f824916de088440f491b8976241a486c4e509c221e2483c54d16ca3352482c63719a923a61588396910f150c1ab841d1956159a0b5c08b02d51d6e3ad85668ad3126c5df856890fb0ff44ef4877882621f22cec41311d113462ce849b888e13420ccc199140d101e203812f18f20fcc51e849a90cf2dec679483187fa0fe4499475f878a09dc03e474f8bf6111c66746dd97f6189c2b5463d850a29022f2c8f1049222122f1c3c50c791766299898e8af702a4216456b89c6271a00fc01f0a1304bc5c444d596be154222ac53507fa3382137c53d18a107461108b4680472d6c647401f83a21034143831d003e008c0d28455171209bc64040f581ea2e72137c12b17fd074613784d503a2243439d89430796185429c84ab0a9a199c5ad8a7a83a3135413781d11272241c2b583cb095613042a98a81126907461fc826f082614242b584ab098215ec27181d10cc21764471457b90c6178c43b41d18a6207441e58863049216120e8c53103a23384275824910ed15ae25186148a132dac473873d10f6185427182491506140c28484eb13a22094345822112d2181a26ac4d50ad615ec4af88f5123622244c182490956154c4188673044217922bdc3510ad60ff45b5840d0826273c3af89291126240c30a84c10a12259441f854104421b7403e857b0c211b762098273064a0c7401d82fd1712241407b82d913b5135626a874f09c61b74433888b0c2a0f1425584c10aa6221c33384eb16b61c84424474f89aa0ff429a89c9078a1d3c4c184ab0982154c670866716b6290c4798249110d1d3e445874f11ee092430a84c1198a25724c1c00d0c2b2e2409581a50046115423b828116d913562068413139e260c271886f078a1854260889113a21a2c30984d514fa01f24e7c41318e1260e209840d150e0f1430a84c1130622444e782491201273e1fe85351476273c53ec2fd135309cc18e498393a226a434582fd0c2629f418e4615878a104c1fe81a500462e2408f8a5d0c46188430a862d00fa10f413982d908ee260c22a4a8787fa14d446d886f0492194430f8a8594be2972541c4c112812a063338b5b1485272629a891d10ce27244694a7f8c3e0f7a53ec27300f929ee49b8a0d11651ce61238739048529de2a0891294e708846814a6d8c0e3042531c54914c529160c88a4494d70ac44cb4a65881e0b8a531c2b109492416209890519dd29861a88b6294bf047c5c44a5d86a23332525ca5d096612d4407445588aa114c5254a5d921612fc4114a5b8a7e14ec4584a59878a22aa52bc22104a119861e588ce89370cf421643c1893619841e045a587fa1692529c3f91271294615a8396804701cc0118a06878324c41e0890e84df0a3c1374a4f8a62335a137c40b191a102c5c9819f034a2e241378382848b01cc03a8244949700ac0958a069493222c5fd888284db01cc13648978a7e14f444b4a45840e078a521c4eb1979290620583d3070923a620b88e8947f34042b24a3d82e6090a51dc3f90ca2187c2098cef0a3a2f6250dc5f104b128661fe83f9126d285e2098bd8942b0ffc1fc87d082930ffc0a44a1387860f2c48a4a118fae13943c44979882625e2507c44b12c128362098ba294170fe44ad4a0987f2)) (q (ReplayFast.packedGroup 6 0x24ee49d83c712c12a4619d826905792a3e19c832f08792a36256848495170c3462341bd842e06f2544c401149d1aa620886a8950f0ca41a5455d87861572542ccff0e410e061e983809507092c129468f8c8e1a3a540c043010d1d3e299874e94770efc51d8c6a94ff03441a54331866209741514a7d88a2136a0fec40303f929ee2c1805c94e7115c62f4a5187fa29446844a5f80aa014437982e30dd90d6e070835b0725296617e84d894a309cc1794a4b85163202524c3cb17d62eba4fec3fd078e27f2520c055009e162251dc6690c2634220a4c24b029128661fc8cc09007023c401451789c2145a24dc4e10935192620486488f7f0ff43df4a1789c233ca2b9c0490ae5277e16c803300b9275e01e8ba8938f14cc4eb4967887a1d5c2b3493385620f4417c48c18a66181a451cbf10a9d18760c083ff087d185630e850a864701c403b83228a5701cc03b83f2894700ac095812d86d204b224cc4990a5d0ebe45188c08077068c01d41838826060a14ac16902a904b608280ec8077103409683b9052a27cc26080430076067c1bf826d0a5633ec5a8403b852a27cc22784c1025a103401d83c10b820a0430a8c3113ce2db214ac12d077210341d78c83052a259c00683c30e450ebe096840d00760ebc096840d0076128c192828113ce08345b644a3878e128a1d7c66112da056c4608175196617bc5ad881f0e42103c274810d075e1c4c63e8036825b04b4206803b02b6271c14ac40d04da277c01d815b052a067c08c8932940b0adc21583b693bf0a0c1c1836316d90a0e14183610705271e0ba892b0daa259c00682490b1a1bb2322c4f509b508be2a48644825b04b44b3820d007610344f389df16d908360398075048d04b601d840d041a08bc5028c6b0ce617dc4e3812d0641098e66c850e825b10e4096408780ee021a117c40d0076281463586690c26279c190845108ee09cc03b8263061a08bc5b64a05881a00ec23a832493ff10ac07b8a3c93cf04ac0ac472587fa1102117c4a3001a01f4392420d881a00ec10688b70452279c19040ad814202b411749e7986a04b609689e188a60a0423b412d80ee0c4c5b6812d02b1277e140832493b70e5c3a68b7693a31d3452848b7817622da106c40d007611441068b9702b50836103820d09b527260d788f2931f010c23b4959816e2f1a45bc0a9045d021e131802a807701c4043803b08160e0c1c2852d06ba0d841b183b908ee2db4255800d12ce154c45b8722807725640d1803a92b3053c0a9c9c9048500ee0438037033e27444c783c10772069401d807112b2259c08e8107020a1ce401581530ac2140c03f4959810e27442558be90cd217744ac48a38796228a4acc03708a201c403c8b6b0a06136c03f81cd12b22db40958c2293a311dc0478451006d263e0d184ab00e200dc22889d10256054c2b0850309b607344ed8967131d276e01b807100f2154c33485dd12b2263e03f8b6c92b31b544ac892b0492263a4e8c243184627260b48738938f1b544ac892b1377092452b481f8ace2e8c40f4701843214021d7c3b9075e0f022edc53119c1049e184831c810f0c5c047803708a231f427b84f909be11d44dd855f006e07840e6831718fa0104140808709d201c403c81270daa00344b389590e0214e42ed48a391460f1c45545db849208840f68ce70bb526ee28989bb180126a61e38a4a931f08840f64981878e218a22dc53108b525b643783c510f519e6298867892d32c4c4f381bf15e1256600686b88373085c0dc44d58a72135201ac5390069252602589808307105c4a54127805602f40c1812702ad24de20987f69267102c5a8837e9237103c09148e9811e338a460ca591169198633088db078a239a330c3c70cc1207e2a088ca8e23104c47b444d8a7211320c2c1850e21200e20683228fd306bc5c64123824617fa3f2c27710cd1d362a484a08dab003436a4563814e02941274517888e133a284ca7f0ca111362a18545117907c62a1841d06ae32ac2b141ef86a20d5c49841998492278201bc037003e06640f781f112b2258c5c4811f04de2e7c4a741ef803e00dc0cc8963127a14244e78958833307bc0cc8b9f006e007c2038830833306645cf81ee833307bc3f28037003e101c28b84e3089a066440f451790ea273c44241998a7e14c466b83c70331113640185e50492273c43a41ef8fca00dc00f81ef03e211342ad8a0507f223c43a68944889b07bc0f887e5006e007c5c4811f0fd21134271887f110e2212226c44d128a145c45c41ef8fca00dc00f888903de156c1fe88e113c622ba45bc41718d907be00f80370fca07bc2718875139e142444241ef803e00dc3f288890a62142440f853f0aa2335c33381ef0bc922261e38873878624b240fc8af139e22fa401c8e1139e23c2226c53108991fa62f2826f11d6092443f47e5806e007c5c4812f1416256c08f888f09c623f412488c90a2f104c2a28ba30d162f64310851716c51d361e189e28dbb152429781f788b207da324c285063907c620381f08c671074636462584fe0e0a2f0cbe3072515ae270891a8abb2f844b6868c88ab0f0c1e38870880f04bc06984230e7107c61af8406806f157401b845503e115762ae8b89023e1784137841307f2102c5cf856b0fce12ec4c9456b8a7215ac41588ed1176188e1248a728c03) (q (ReplayFast.packedGroup 6 0x9c00a826900ca02a415a8b8306d2046c1d8404994620cbc1968a3915a228d2000ca31004e012415b82bf0022287400d802115aa016c4b580010136057c5108a29072a289c02582e914562ef44ef40df95aa0d2a025c96b15aa0afc51b8bbd152900060138049057a004402d896b15aa0adc15f8387143a037c080800117020cbc2c18a390096277c0308a231456070c0a08a3680b7009c02482bd00b628d41cd8abc80b72b540088a1d02ce0cb456d8001804e012415b82bf057a0e1c0088a1d013a037c0808bd11702000453d40498022287404e80df064e0d0419d8a35145e28c40b3806f15aa2f445188ad5002228740248327068228d40b3809d067628bc03785910afa009c1c3838b057228cc17382ed1456277c4b5404b804a0cbc1998a3880230a94008848d1471004615280111592289a008c0e9004a0044511804b145a07ec0dd404b8022288c546811112d60cdc01280e90096039c50f815d00d6027401281bb08f2065c2b8404b838a28dc0dd84930915004615280a7002a00440df8ac1038225ac5168659146d0046546815d054a02ec04e802702ca28d419c801112d62b04516804b08f211f41d982b680972a344cc8a25042228a2008c15d0096039c50f806b013a16645e08303145a016c008430382ba012c0738a1f00d602742ca8581054a02ec18142e585ca28ca181c027020a018415f82b482cb2a1c0258a8d02ba0a940738a1f00d603a404e80270b322f0451480bb014e0844512818b00220c0c516415d854a02ec05380e7143e03a4013801b004205940ae8a35144228a45b98115072a085451c896b144e288c1818a2d061628c2181c17314aa0ea451b848905790a96010801b02e60a9405e856314510a960738343048e031c19383031446012c0738a1f00d6027404f85990b5618a424a8a39054a0cec51684811582289c2e2802503e6078a152c0e7143e01ac04e83270606288c025809f0b56125451c859517ae037c51783e9146a0d04516848104ba065c152449581be0d1419f8a3507d228ba1f7c1730382070c5138ac712d50eae189840507dd0d0e56a8a3083f7125c24e852e813b02740fd8303804a06da12dc2cd157625aa101c495093102760fd801b004200940b98a2303fe080c5138a25013a096c11681e284b7288c1018a25145208fc01380210036005404e82051472009426b825b146a30f41b48653075603b212dca23145207fc5138021013a006c1ca8a21086e28c204eca23040a28e419f8a2f068628b412e8345146a080c51281ff144e28a404e80df047e287c1ed83e90b6e182c18184cb04b52b6e4b58115086e288256cc173177628a2569c173049d2b261058a2884d32b241348ad895930d0408a8a21056a0e6c564417394622b4c5108a2902e610dc51a4ad58196033c56a4ad984c20c7a56aca21022a25aa569c1691451016e2c8800500b5295602a820d017a082c52a8a2695a30c6c51443b385de28da1c7ca290416289c10c8a390a9202ec1d982b30922295451b410b870e0e3c0854acf822a288408d8ac9887628c2563c04f01b202f2562c265193910ee21d8a3295770b2455d410f821e28ca085c10b1439017e065805e822f0b34164896b022e28ca561c215145126660368998958328c455fc30b12d6046c55ec115146610ec5104abb823628ca185c0d1040a06fc166830a951b03445184a87865e28c20c4c47d03820624538c06d00d6289411f8a1e8b8b132c279418983fe012c2e2859917b606240c5862903ca2894279823f0996281a52ac4e904362936255850e891b086451443a594460b465da8a28832f0444089896b05a228ca063c48d02ba058450f8a351452326c1d283ab018e065c51140c799360ea411f8a25145a04444b5811314660b441c380c7054f0c6c51c40c7818e0a9c0038c3e818f0cdc240806d040a014402582a517ae18142c380c70b2a0434620805d144228ac016815d02c2287c51a807301ce326c1d583a516f2099401540c7818e12360868a20890f1234243414185d20502523c3c7108917b64d085ed088a2a324dcc40d06391836065860d150d25de1e3880e9053254c25d88288207040c07640ff84960ffc07f4971848e05bc120496f92ee26e44b881c112dd26e60e181c5148d25de52a8a4d12ed109e2138cfd137126261fe83ff0ed525f621580af017925ee4be897b131206fc53a497b94e207044bd4a778a8629da55cc24904961df23a5c74b00f90b5e16b8b3a827b0d3c1df83748243048409e4ab788120a3c191446f879e11ba538c1c3038a29c255ac07700ea137a559c3ff0f4127de4fb8a1695630ff43e24aaf87fe0ff43e042db87fe0b6a556caab03b20902555c02b026a090a554c07500ee30b2553c24d07fe181a552c40f18f50dc62d6837108d1016e2be805a9547111466848678196277a2dac4e110cd15e629f88a28a1b15e4484420983ba07840d341bd837a08242864197832e16d2550c1d9048d0c061868300947b05c451e4a9f882617fa2f0c34f0a862f8420b83bb0bc12a6e684834f1729191622b864494ff001c065805f0b0e183c1978a7e953313d4621430b866e0c2a1c2c409070929be3908cff1965299e29a84010c0d04f65198a67027a29ba526c1bf14992a560e2806095270f5c09b448b891614ba3d9c4130f65083e0ca820f036d) (ReplayFast.packedGroup 6 0x5762a4815c86630ff44e0432f87fe314a06fc54901bd0cae0fa8ba48653102431243278806319218dc04f13ad0c2e19e89fe86072eb440f42ff89c2134217dc4e10ad10bbe1fe85e285db156c4f142e9880a049a173c4e10c990b961fd8a5c85c312e441a42d18106167a15fc3eb16e90af6143831c81ff060407f42bb882e259a15cc41704710ade20b8be105671d5c30e42a7897a151c14f8445035e1212152cbeb13350a8e5fd813f0d510a561fe83908473060411c42698a920ac41d6425d8a62161212dc24d0b7d08f625b81af15fd08e65d18cff1505085627084e510bd084e2258482840b114401d81ff850e32020fdc44f13e1079e1078241048e08540b7824e83a7189c31086630c5a051c21f41c5974208e207cc0f9053229920e1c36518f507062918238837f0eec2d141bb8886146c64784da8367015c2968a8a832f0f0c483418b8786266a0c4cc2909bd05ce27087e48093114402b839d032200fc0fa804882cb0c942028313063d02ae05080ab030d058e60b87010481057e1b6836b16d905761e88c1882a310fc2d783dc82830fe42098cbf07bd045e1e38c5c822b117c02b4111804a00540d3410f89c21d3a085c4f514e503ee27c852681d3157c19240df88b20acc24f40dd856233e206dc417128d03361e78c82818f0a141c240bf823e221a04ec0cd17b5026e17e8802812713a44d8825080eb09cc23640638492271a030c1dd09bd017e015805b88be078402bc30d09bd012604880a71722078a023c3ff156100ce0158b5104fe345a007c3fd14a5001e2af831c800b05bc14a4003860e310a000c3a5000228840018a29040a28e45188437063628d2000c00101b6289c0018a2903fe0012001c049000500165da8a2280070e940018a27000e28a40078a1d00022b3c4b58a71000a059c0af8a35144208f402385870c1e00cc516830b054d00ce000800f143a057c510823d01be00040078a1d02be288411e8167146a2b3c4b582d905c200cc51540478002003c50e815f144208f40b38a35017e2b3c4b589df00c228ac08b82e1145a00ce17f8a32800b000c5138007001e287400080bf01522b3c4b580470b2216545e689490afa170c002838700c206d415f829f08f20aec5164003800e28a4538800f143a000406d8a2102be28c405f80a9159e25ac0238591179a15f4001803300c22f4c5e88a2b059a28cc1c38c451459001e514800f143a000405f80a9014e0284567896b008e06fc1f78a27146e036c5188a2102be29c42c885950afa2f5c4ef80571456001c001857317a206bc1c3864f145a09846054057800202fc0548acf12d6277c02e8a2b05c20b3423a8043146628b433e83cf1889012e05381b6801f000400780db144228c4089843a80230f0c1e388dc801f289c56780010436043406e400180b62a340008a2d001e00441a08093146900460008a2d159e25ac02d82d1144606fc514817300aa328c5128011009615f45e5860308f22a44342831e809700445188001145a2b3c4b5805b05a2288c0df8a8d0096018451582bf04c20ad2008ca31000228b402a8acf12d6016c1688a23037e2a340b98a291946289400884790c062f2c2be805707422f4c519405782e60004516805500220ac40078a1d02c6059c50f8a3500e60e8c1cd838f01790046514800f146200045168055159e25ac02d82d1144606fc5468173002228740b18167143e28d4039839b16e628cc51c82e114aa018451b8c3700ad00465188001145a0e841d48a33086628d2007c00f144a0004516805502e600446518a28802302ec008400f9462003c0008a2d00b60b4451181ff159e25ac0df8a8d008e01b44cc859508f216040258a2b04c2017c3898ad7145e28e426685d680bf2b3c4b5805b05a2288c15f8062809700cc16c805e801f28c40078a35145200045168055065e0ca451c8a2f00ee2dca007c32d14610006518829900b60b4451181ff159e25ac0df8a8d02e60c2c02582cd065628e4007847f146e02745128075042602f40288a1d00021a5404d409d85a2288c567896b00b606fc0ff832b151a0b340078479061628e414c804b031628a43808063099617540e94001800205cc0b1816702be287c51a8a210a0615840a883e7026d026e02381b28127031c0b38a1c80b72b64513404d840e29e2025ca2d144607fc0268ad5064e00040b98abf14720cfc1a28a2f146a01bc12e825b012605840b38a21143a045402d896b00960cc2049c59517ae042c1514063837e2a3433b4057945600cc17083b9037e015c3068a2f00c60bec389406382e60cec5488c37145610cc51a83a9143a28a412780330afa2f2c2bf82e1037e07fc5468047042208645128a3900da2ee4197859114fe03ec0f3405b8712043a025c6050b0e0182000c05b144600045168a290022082c10c8a27158228e2008cad314510006025896b000211e40088a1d013a009c00d802100b6288c51480630126059c0af8163146a288450f834101d608fc1ca8a25144e062c0df81b5179615f403082bf056a12441cd82e5146d018e02d8a231452012c4b58049000211e404e8173049e082c1088a27144a2a340df899880b7009456181b6809728a40258011143a0454510815f0092000400d802102e60abc1778063146228dc05e8ad50432082c10a8a39144e0624511404b8022))))) (q (q (q (ReplayFast.packedGroup 6 0x85a1adc00d08650626006818882bf00340af41f7801a07da1a1c00d0db903ee00680fa85f3003456242f3801a2a02019c00d00650aee0068aac854b003455542a1801a31a2149c00d12f90a36006865284bf00342514185801a0612043c00d010d095e006828c845b00341164229801a2dca0e9c00d16d902f600680bc8057003401541d1801a2d420d4c00d16ad050e01c8c5e827f14f41df8c4e81fb2ae43cf824d10a503de1a683ec819f1b9428e8a4e81671394270886c81631044058898d174e184409f89348163050c0e98a60814712ec2568816810b0034228830d09be164c0f08085042e2e64149850318650216006830d08a2137c0f0805f17220a4c1408aaa809f0a44027405f801a2a2c09a8c7b061a08fc0c484dd16e6020c4d74055820a0f3a029c35f025e2a2a028c4b503a1013e0068a8b026a017a01cc00d185100760d0801c806302141f4401d801a324c63c81d9042d006e2af8510802717dc4dd400d801a006c398801b002608a400686b90dda14fc00e854f0cd219bc31b85cd03461c9c10d800d0d72028c0268b4708e61cac322872e803b12ec0d187268027003400d86b90dda0d0c05980b100aa014c0288013003a00c436a8249044200e40d3804f096a1cac3048397049e1c8c27484d50712188a027c53f13ba0d0a01cc00d0d720d0c36a8221049214fc25589dc8063003400d86b90dda14fc01884ab0a9e19a431b84ab001a068c39384c908e6042c3974031801a02cc0588053009e068c39384bb049e25a200dca410062006c1d4873c8037004c00e81a7006200e4058801b0a7e0ea439a86bb0976153c334863708e61cec0678737088a11a463f827306f62e4409b40cf80aa014c12f40cb87860a9205ac53f07bd00c602a804f002600740188589034d00c601880390a7e0f1c2a8866716b6015402981a3016a12ac06584bb095a11fc36340cb8956033c24940b5834600c401c853f078e15441fe80cb00aa014405a8c99011e05d434e83e7069e103c171873e819f0f445f0873e816b14fc1e385510cd218dc1fe8055009e3264047811905e61a7402ec273008b148423440318196011401883430d9608840d440458062032c1a1805500a205d436582210dce1034474808f02b203dc17181bf0e8500c606581390072003405a80b30162014c028804f008a095c36582a1070e151c17c811d07720ff4127842d17c2178415d84170ea606fc4f2868d01fa033c57780310c3606ac02e42f982ea06fa150c0390196095c05a80b100aa01443a182e3080e10aa12bc3430a7e0a840ba83c70aa219cc2fb8256854314fc1a18051009e04741dc83d10aa219cc2fb825106860924150853f07721544079cc570ccd017602e857d0afe2f0c079800906b610542c842a199321b6a0bdc57716a503c61e3858e81970d0c02a804f019603c43ac84c505f224cc1dc817a81e300e406580f106860ee41c9824b05410e4e24a86a6819700e41c980cb092e03c4150c3430772163a078c0b10146014402781870239032e1c9803900a2013c36581af01962dc408e40cb801a0d0c02a8053009e0ee41e881190e86060453489ab15962b3407880cb054232a21c9c6af00aa013c2c486a1088a268425686690c6e0e4c179827308d10e4e02a804f0b121a844d0866716b60f441c944978686015402785590496162435789bf0d41125602a8053098a11fe1cb84e907790e4e5f0869e856f19cc2fb833c84bf13d44d3417b8d5e0adc3a14039868612541c3825f07720f4c37e86ef031614f41fe834f092e19a433386710c2618643188d090072105c23f83930c3a0d6c0bd8c1c84bf097c028804f0239125e24a83bb0632185c338899b0df9125612f8051009e0e6c379425f801a01540288175023212543798a5f08e2097c20786ef0dfa27f41e3853b0bfa1bec31785c10cd619fa24ac11902ea1bf402a804f03160f0c33486710c2618c435486f709a62944377449380aa013c17c447f88fe27f2246c4011475122e27089048907164c2968c7a868724ac38e855d0e0a0f44495871d0a7202d4058805500a2013c1a182f30a3e11c425584c704e6103c215870b0246276427485930e2d12060f0824688ff14f429f86f288b3116423f8961097a249a23fc4b70962248a22cc81b107212bc41e4347882e25fa16bc28f08120d1a0dbc4b1168d063e209895a809700f40c781b700950b1616282d685832cd45a082c1168906de0db82d2887714cc29a893e886f2d441c141b7831e13140db41978a7a065a1b6c52f042f0db410b443382ba0d9c344421786d600aa0dbcbb3036e085c28743ef88be076c26d43e983ba07e21f3c9fd0a3a1b0a1efc53117dd0f3e09a836d01d90ef65a98b5d0e4101960328777095a1dca032c4b109761f72025c04b00c90ece13d82e8875b077453e438987120e2c54e402f864200bc18e40c5818a223c271896287530f4c06343a587a60df21d1c5410826159a0e2c1c504a50e8629985b4873b13d44d940ff878e2632065c0cb044a03fa1cdc3d102390e5629d84b50a9d0e463db84b50ed10e3e2098c6e8697075c26e4345868a12ec25f88d4868b2804403434380aa0be4495434187fe16f2061c53b0bd902060618080867b0604541433b96b632f219bc3fd15650ace1598ba28667041423842138a82084a14ac3bd0529) (ReplayFast.packedGroup 6 0xff406740d9803a1a0c06c4433849609242ae8780874b05ec12f845a82f72d4c3338b5b02f6086c4d6850e84bf097c42584e1109d097e27184e5118d036629880d9086e10cc2fc83a504be116a1d2c2490ad212ec3b140d981b200741d48491003a12ac1d283bf0a1e13a41e384d4874b12ac229845b17aa13a41dc84cd081e09a206cc491003a256439c8137074a0362248c24d049604fc25d885a81b3256445b821b003a0364266845b18d619cc2fb8251042b08544e288fa88a714c429c8b6881b3083425582b1126603645638c1309fa0e5a21bc9ef142110ce3b284bb0f2d0f6e21984bb117e17fc32e83db05c910ce49b85fe877f243443a84e3127903762a480dc872312ac0a28aae868b0ffc3cb41fd895626240a2c2850c920df42c240cf8fea22ba00ec01d028a033a0c2c1811739033e00e8345030a033c2b583bf0a7612d421b87e3072207f44d4824d0b0d0efe21b88a90b0610cc485853f078e293a0c2c01d068a05140c243458346028a0c2c4b3097e00740c287ed049a1dca0c2c3450a7e00740c24345896612fc00e87fa83fb007440c84b51249061625984bf10761fb44de8772828b00ec05140cf803a028a059c8ff09c6217200ec01d016600cc059801d019e068c0d083bf068a06141068b53028a199c5ad81fc877f0684106819b03a20ee46074145830a0d140a28b530b1a31bc25d8667081e2d6c24842ed833e074212dc36303a5053608f814c816700742558335019e02cc01b80fd04b5097e3288b5b174610d433a425b8a620d1412d84bb06821da212dc4970f69061645384bb030902ce059886909c624820a2c7ff0afa1632067c0cf0346033c25c84bf003a08340d0819b03a20f2c2ae8c6f104e103c2098343105e100c4d140cf819e00742558334820704c408140cf806e0f2c00e84b9028a033c103c7850fae1e9c4f782ec819f12e4067856902c3093442d41458a62212c463889b0f2e138c2b483cb03020ffc4ca846f1171037e1e5858e819f12e425f87eb040e20dc3b884e30a7e33aa00ec01d03460074067809d0781033e00e80cf007602742bb85390aa2199c3398b5b0bee037c07e84bf027d037e06f84bf119e295c43140df97c22072067c01d013a0f0400e809d13e609cc01d80cf0ab603f425f813f0af5033e00e809d0a7227cc139803b019e154425f8669086e037c3098d0910ca138c48a409d833e083404e40cf841a00740cf89f304e60ff4067809d93e6010c22785490139033e29c8c73019e34243f384e3105504fe126824b0fc10276132828c803b02741df809d003a04fc2ae8910827f027400e84bf0aba209a00ec01d0a7204fc0a2890910d224842718161006e1ed20b0c24d1511051625f813f013a14e441088270aa20a54338413f813a12e425d80b3006e14e429887e3101e135c3b48401027e096a06fc437149d02762518145041a12ac00e809d114e235463583bd0cce31bc2748b5b081e037c12f824b02c21ed212fc4910b19027625f8145003a079410684ab040e1b043628837068a0ef463784e909da037c04e824b0ee205860d0819b04bd02765a986730bee0ef419c858d04a2058404e401d841a12e425d8345101e1fcc40c8b5309c231bc334866708fe103c5ad8769003a283440942078ff212fc4534145840e128c2558bb502221524106845317120d142b1816f0b2e31ac26a824f0cd219cc274820b0bee12840fb803f006e0512229c4bf0972061441b87eb09c60bb41a24207868a090410782270656316401e8207006e128c63584530cd219cc2fb81458956164425d896f12f621a43da81451965164640a880f0ed202cc23f4453897e12e40c288370fd6138c176c2ed195d06163f984b90ff1056e0c2815a82cb07fc143845302c9162614784768b0f138c5274585970a0bc2257c3c7095d160e49284e310d5129e0f18207094d160642c824d0f4910e6150847682cb0c7c0b288b70871098e0488bcf04c515f60c087688af728ec3b645778f5e12fc3b5457382ca270c18f4571882e18722b5c4ab05ad15a6124824b0f091586268802e8a8f0834255822d0a2514361e3850d1275149e25684bb078e208a28fc8f9096a201a00cc0290032069a032c4ad097601940c088088a1b12d44104407904e12d44a642e1895a20a2051c2e101460b84203881489af2454408856b12211346052857a899b0f1c25784bb10e512be1e1881c885b06840fb43f3885a05c41f9449f880a26bc1f68083042d0efe24f84af097624441df8908895f20441df880e8947127c28684bb12ed127e25f84b907922082157c4fb055e0e5a24eca9105e9126e27484d48933157447544978682235201ac417078600d224ac55d0f9107f6125878f0e422e8c5f084e9081e1ecc3d881fd06be04d40a183430f72290c3db44938e421d54128449197c228340c089111232034c3da447f8496299a1b3c367068510de1fe83ff0f5d10ce3db824d10d510ae0d08c7f0256050a0aac08f02a910a62098b42882b083c4ed441189d2103c241426b84d61242203c4b5123d0fa631a864109350d761ae834287cf07441bf439381da25d4015438387060d8c1b0838983420e1e0cd802a82b3029c21440338816023c0ac812b04da06840cd8032826f044409b41b785ba088431f85cf036d0036006843686db00341b64217801a)) (q (ReplayFast.packedGroup 6 0x8344e78859024f04d42ba81d308ea049a174c53f0a9e199c5ad809c851b2154271828c854709940b2807108de14fc19b8215003a153c1ef866909160582146c33708420f7a132c03702cb068c038853f003a153c33481650afa14fc2a7866716b606844e78a4311e223e420280550799059631b846f08e62382065c3510999027604e84d6818f15244f9844f04ca010c0cf828c8167047c39c4071816601c41dc853f003a153c33985f7018e068c1748455137612ba063c53f018e15ec44440c7877214fc2a7866716b6031c1c289f90195048629f80fd856e153a038c0b300e2096c07e83fd02ca00740d1853f0a9e199c5ad86690a620bd4098812081fb0074059825b02ca068c29f82a307be138c07e83790f010bd65f08870854710cc05941658a7e0074300816501fa163c3e440fd8a7e03f212dc037040f023c20681a113ce066c28641658a7e153c3338b5b04960a8a090cbe10f7901c603880ab956e0392038c01d0166096c2a380710a7e153c3338b5b0156138c5f0887e81570074059825b02ca151c038801d09da081a038c4090652151c17a838506fe0a441b1819b005601cc03886a50156048217ac5470a7e0bd42a74379830233da17ac329081219c4318820d03420e0c089819b06f20e4c015813501e61f244bc861c82cb092c29f854f0cce2d6c0b282a397c21f2212dc033006d08ce00e80fd81e6153a065cbe107962442059c0cb1696156c29f801d0a621534334866f0cce19c432386190546096c19b82f5087603f41ef84e30ef62154429848d046609cc4f980b281fb108414a80fc85eb068c151425b8b0a096c0d18621003a14c421d82f507a5161616d8403851e27aa12dc1a309c61b4c072c28f0652096c07242f5834608345c4811f17f6160420181350506074a151c01d0a7e032c5a582a30a9a19a431b82f511a223ac4da88dc85eb0074065853f169603cc2a642a38a7e032c2ad813d9696007417a813d042a0f7c0b28160827b007409e8b4b11a223ac3d184e102ca33aa09ec01d05ea2d2c151813c85eb0b6c4f5827313b20bd209ec01d027a0f4a151c54d0ce218c4334862102ca1c3c3d382a3034223c40cd84d302260f3c2c1c329005505962ac89cc8197032c2ad81a3098e1a0c0b24577934600aa065c55b0a7e0074298854f0cd20ea419b80cb0c0e04f62708498819714fc2a786690196122c47540cb8a7e0ea419b85770a9e19a4309857d027a051c20b80ca8afb14fc2bdc54f091619a2061c1af018515de2a7866909161e9a2bac9e103a5156e2ad856b834600da2adc53f0ab615aa266c08f099915ae00e8011006e180404788e111d60d3c266455b8ab618f45a5455b8556007424c85478a7e1802155c28f05550ba6147838485030a04174452789c62732109c1af0425147e263803a8a1b0dec04388e889db0ffc2ed44d7948612e2225c16f0fa908ce1a7853f04650a6e12582490efd08ce2258679053e1214119829a88b3092c12487788877215c3d1813189c62a9a010c021026110ae106842a8147028c22c42ab99b60aaa06ec4c301b90d86298843a86530d8419444cd87fa1b0a24bc3fd0d39052e1ff814a82a30fe40a8411787fa045a152c245054911b6236896c85df1384177446d87962602229c78d049a210218cc8e5063223b2216cbe10f95108642a824d0f41101e203885f049a1eaa203c24904961e221edc63311e90f4e62e80b511490f36665836506850e961ff87c2867f27ec23642f587fe1e9a176c3fd115d0b8e1ff877885c323b43d5848d11c90b4600e80b485770ffc34c413d91d604f447042af88160f32155cd17034a0bb20b7c4eb077905160c08252806b0f1c1e188ac803b12ac00e803507a60512083c16f0cd9033e15f810880cb09044b8824e809b0f1c1e1892e806b019400e820d006a029c05280a90a8e157c12782d101120c94190827b05760c4a01ac065020e068c0678491034602e405d824f006a013412040cf803a12ac08380b90176093c157820f048100d625585390aa2199c5ad86690c42144c287855f09d20cfc01a83bd05c2033c21083da835304cc51e83f082bb08b40f98970820f01940d181068263090412181d5026202f2083c10700ca057427484cd09a90576526820d045a01344b84109947a1ce2083c4ab003a01940ae820d020e08b405e81d504821c042874107841a041c4b882ab03b20684084802a82bb0f4410684ab056206a417a815d017a041427e842d132d06a60cd81a882130da4084813101d9041e0838a3d05c50b86170840687230ff447040db8826036a12bc2571901019601b806482c315a40b087a680cb0e4400e84ab08a601921c0c51f095a12ec40440658722007403280d994960a2c296838080cb0364032851f0ad212ac0bd834507490e461c880d9003a12ac24b413f827e1d9c1248762897312e43c382490f5112e6125824d10b90e4606c801d095605941c880650a3e15a41d24065895a12ec03287fb0fda274c40444a3878e22c2250c135140d125e248816582ca098e01f82628923149c28644538772051206cc03701b10bd62a482b1183507f61fe83ff0f21036606c83f7003a0bd40fe442f8ab610ba17ac4ab050a1924192857505ea27ac5c241fd803a1a0c06c81fd07720e462ad84ab066e05ec22941fd803a07f425d839088a7) (q (ReplayFast.packedGroup 6 0x13a452c42a190ae1e0443b861c85370f2403e428d9552007a141c9bb1095080e25580ca8373080c0dc427984960d0208ecac7023909d61f48472826f091c4b8813684df077c05e41f383e6258a132c2211349097e43d83bb1105095e4cf893e806b100c01a423b92aa0eec4a14215833e0852119c4af105a0eec41242158542095a0fec29f0479030e08880c283e72594258883e83d70ffc3ef41e387fe1e2a0e8c5330cf5072e44983a1111d06ae07d84da833b067455a418980560c440c4419d8a5a14aa0cdc3dd169a0d44496412789ea115c5354117822e049c430401b80360c72093c117024d065e05b81e312e105ce1398b9082df04bc084830082cb3164032414d8e261a0426c41458176261209ec94309d62502093c24b0f15048609382cf02422ccc1648b2e824f0b041628b3105962caa090c2d505862cf208bc24d04921eb205acab501f602d2086c5331315040e20b895481fb145c50784ce81e30ec417583b681df11d426440e588ae08bc067c3670055030607080c0819713d454c84150c8903265bb8cb918f9030e11380b589b6137403b8038813f07d4123407583e62912038c27706ee0f8202ec53302e5015629a85fb0c7609dc23285210dc900d655b828f08120a0c192803f001a067404880a906262e4a00fc055003e227c01a879b07fe060402e88b3078e0604125801d19ed017600e846f00e222ec29e8346806b15ac00f8055006a2e7c45983c7003a231c2a986690c6e00dc047837b00ba125a01ac01f00aa22ec29e8232803f00d400f8055015615ac0fe4035803e015400e803500ea007c02a8071006e07f203ac01d00aa007c01a8037068a149c1714035806a01c417685390af501c623783a9114900d61fb8553006a19a40198637068a0aec50b8273070500d62ab89cd05d9007e02a801d006a02ac0d180b5003e0ebc34184a30a760f7c2718a46803f015400e8035034602d42a985db0ce6138c2fb8841003e05143bc403580aa007401a807100ea097c04f85da80eb01c401a8055003a027c01a8055003a154c2ed867309c217dc44d8075028a1e5a03ac89b0ce617dc64c817504a501c601a8055003a11bc1d488a50aa6176c33884e104be18c444d88b9006615c43cb403580aa007405a8075018601c401a83af078e2254378824b0f2232642bd81a1021a296c0cd835a8187154c334863701860324065824b09161e5a065c48b1135032626680cb0a3a15ec64488be818711cc45740b5806e027203ac46f0ab200cc03a409f8bb201c204ec45908a501d602a801d00ea092c3c981970f2d01d644b83a9027901c61e388ae80ab0274038807500aa02ac061405580aa01c403a8407013e14fc00e854f0ce617dc33485bb1712047c05a82d10192060419781eb04b1032629f801d0a9e19cc2fb89bb0ee902d600e82650f11027e04e805500e21c6c07288e51712027c4e788f4813f1014093409d8a7e027400e854f0ce617dc02a807100ea027c3eb888d03022e7441b409f880e14fc00e854f0cd218dc04f88c107ee285405a80c387fa0e9205ac35f067d027e29f801d0a9e19cc2fb833d086d02760388055042a14fc00e809d11ca00dc2038116813b01c402a821510be14fc00e853108de0ea4509854d0cd201d455387aa80eb00dc02ac1a300aa01c41038075013a14fc00e854f0ce617dc33886310cce179c5ad86ab0d5a1f5c3e18775078e0ff405a85590e422e8c1288201151e106c112809f0b362e0432d84f30fd2030c0d78231019208da05ac7c30342083429f801d0a9e199c5ad819b137e2d9c3ed8443016a0db44e787d0816b1524216407583420834038801d00aa081c204846f0652066c0e8802b06fe044c1c983cf023e04843e5826f0fa10156038820711f601d43d5871b0a7e00740d0854f0cd218dc2dd8613016a239408b80ef0336273c47a8405042e0154291852508d20cc413988d9063a0ecc067857680ab239400e854f0cd218dc38d853101e201541a188ff088a0dc2078c8e5003a153c334853111da0b841a784630b5903be47283c707fe23ec18c80ff0b4a0dd447a827304ee0d3420285c711b20c7419283b3019e01e40a683aa816b068438d846f065223b40cd802b03a2040c39c813507b501d63d583ff0e321c6c38a853f003a1564405854f0cd219bc33386710c6e184c2e685e70c6201d447283c7192209e413a80b5028e03bc39289fd065a2d9c29184490ada15fc43381cb039203440d58c0702ce08ea05ac8e506ea14842334075881201d41c1409d8a7e007407e4071816a14fc0b2801d0a9e199c5ad80710ad603c414683fd013a007429f83df09c6153c33985f7034a2e2419e83c7139e05bc3c18787080a04d41e6428d8ad61b8c29f801d053610bc1ef84e30efe09960c0857881e3068c05ac16500e2099400e803708de02d42ac83bf01e227ba05ac46f0afa15a455780b484cb00740388165040e14fc2a786730bee199c5ad81a104ca0a8c270833d05190a8e132801d0a7e153c334847f0342199c5ad857d051b0f1c4e78ba308961f3c207840513460f32132c46f0a7e00742a786730bee0994270833d0f81099629f854f0cd218dc132824b07fe02d2132c46f08e61f020b2c2a304ca0594038801d0a7e11bc14683370a9e19a431082e907be138c5c4811f05ea1014172885885eb) (ReplayFast.packedGroup 6 0x9e43ee4035912201dc4b0883d00621f74480803512ca1144042818103fe25745ce8927082617d4318861d078a02ac4a04077920200c43ee853309ca05aa02ac40b070500c612d803103ba01da018c03100aa091c08f812f12ba221c4a982af0256250201cc2a906161372018c25b0062250401c805312b900e601c88911202092401d896100aa271c34584130541015612d83f902de257201cc29d0063249c20683fd0076258448080a30062224412484e500a900c612d875d03ba068404f842b12e200e405a850700610a8e1a882ee8257260c465409f8256027c4f342a19746232a14ec03312810a6e0ba8c9883ab07540fc4189826a062214ac1350ae90a4e209865d054629b2144c74b141909b610d8512806b224427184cb120200d44b0853302d600dc3ee416b907a0884124818102d500d6448890109c6132c01b87dd04da17c423f8941099600d2136c83d112226ec48042358596316c10c842a842301dc322415185fa0542105c9af170d082627584e10421076e46881db14ee20444898917003e12d42a78b610ce613a42fb89bb10ca0eb421580011221076e0ed84e909ea245c00e8b6083b7204446881db10ca092411088d1122e007c22b82510be619ac1018be883b7245c539801e82e3060442d4077832205c403b822703fe131c22884a683af273c410417392ba230c0d7883282e300ec03b8226826f0c3454c88cb02de1e741ff813710a2093404288c9088a13940b981d0826f05bc3ce83ff061a2a644658171114222f40c08417026e06fc1dc84d3116906ee143803a82d72a9c50d415d88a207fa0adc4b1088a1212030c6690cce18845ad806082af090410580648277100454d41378a821d6a07fc2950d2103de209891881c7036c41f882510361384223827703a1032e06580db0bb220fa06dc80d04961dda065c3ff0eed01561e2805481870d5c0a040b7816e02e4280408180020204059c08f081a007c4748307016608ac0ad40b391d20c1c047840d19da075c0ad40938956028c045c4570195020600f800108c201fe03b8209018613e40324063881a018a03cc49d137101de206808b0b41018e0b580630256055a031c07f09b60784015402d89ca0432000c001003e11842558077005a007c22b84f50406164c0314077897612b425584610702028c13687fb0ee605ec1dc8491047230bc1be80da8003007c000810b00ee156429c854f0cce2d6c00f800103762d9a03bc5390a9e19cc2fb866716b619a4310801f000201e403b808101262e8c3908493081e13a42af81dd18fe317c4b884dd023e05b45ac852905fa27b466f866518962f840e787c6812714e42a786690c42007c1068c5b03ba31fc16581450ac60a744b8811f02da2d6427c815d1326137429483a905fa337c3328c4b039e1e52040c01f041a316c0ee8c7f059605142b1829d12e205b45ac815d132614a466f859c80ef007c0008461099200b662d82cb028a01dc27c850e800301e400f8461000200b4031c081073900b629c854f0cd218dc0168559192a12e2016c5390a9e19cc2fb866716b601e4230802d00c6124c040c55f026e089c19585a080c701e4000802d0a72153c33886310cd2188430982d101fe1de44248649185e060417e8a19108d00b629c854f0cce2d6c33482db138e21741d18858800301e400f809309ea115c54c864501960bf410780b3000209241258be90d0e1e0a000c479003e132c2308be90cd2199c33886730c422d6c31885f701ee09445d187210402094c19c84f30caa16c42c58063044e0cac01680810002038c1c682c480c7018c11082c081ef04ec4e382c8816702cc2e9858081670b6c00f845717d20974334866709ca18845ad8859140601844c3834d0911024e03c85390a9e19a433786670ce218dc309864716b618c40598093049212e412583a30f05024e03c80f70a72153c33486370c2619bc32386710c6202cc33985f70cce2d6c23084c901261c8207bc5390a9e19a431b86130cde191c338863101660b4416440b38a720a4c05982c3046902ce42c885310ba1f8414d83cb054e215423782a080f3007c202830d033a2a6407b8b910512076c00f8405061a0c8403c85390a9e199c5ad802f014a0b3c29c854f0cd216ec31b809d05260b443bc80b3065d03de00f8405033a017c07b42c3827e0b7425c40f781ee007c29c854f0cce2d6c167423589ca08d416e88d719d61ea211ac2c30ecd03de00f830d153214e42a786690c2618dc202809d05260b44426877910860b8c11a8181108a2924198840f01ed0b4629c854f0ce617dc334863709ca0b4416e8b9d03021e62168c2c30ec90a4e44e884105ba1fc20edc1db132614b45524171861a101405783650b8e307c63d81710642022414980fb06950b3e390841117450b2e0ee806485931de4421884110920f2c209861c846b007c1af823518f5013e0278b90858b073c3c142c387fe09720edc0570576076c10b4061953e0a8c677405f861a018462d852d00bd04ee1ff813a85830ffc16f413b87f21e5207fc779108a21241e380ff05ca04ec36442bb8b2631ec274891a837707740dd429b84ee0a6a136c38104961dca108cc95067618d20e7c181039d057605b8211035502165548084824f1314093415b84da056a050c0a1093d01de106815c80e701cc03b83f08547)))) (q (q (ReplayFast.packedGroup 6 0xaac5cf8bad010225e2033c0d703ba25c462d80670cda10aa033c1a30b760334065808118aa1a8a02fc0d700ce03cc02f80fd0c4201ac037838d0e6503f6079862100d601bc62580fd020e1d1c04080ca820f035c033805e81fb068c079c62100d601bc07e8c4b01e601bc035862118961774066806900da09240f6822101ed03f62ee80cd00d201b436c824903da088435e40f7800e1afa079c0070dbd03b61ca86c4803b032c1ca83e317d203b4093801c81db032c29c80cb0a9e0e54255801d01160f8a066c0cd01af007c06540cd81960334040870c819b0334102869a819b1adc065806700d601bc066870d0346067c0d286d1049a0ffc06b84e30e3211440ff870316aa12fc3348621071a03b438440d7819614c4034806d0bbd033609c800101971c7c06686b118aa16e430f800701961d42066c6ff0e3e1b34066875101ae1ba4311840f082e034c3a240d7819a32243a840cd80d601bc1c68be71419032e035806f071902ee0ee8c5b18fe041c26e40b5878603ca058c7bb115608e446d40af901a06043bb40a9901a09e43bb402d888a12c401640a18b962d1a02accdb00a902463f881810ec9012e2a2804a811f2ad40d5408787f630e2001c4ff0005020e1fd80b080e7069410a404f9036013c02dc0810099013e40d85390ffe00ec3b481810156203c4fe8413000e204a026c8d5114e013400380f6809b01344348623102901363948923003e042c0ee855d03b60b2c63f8971014e02ec27c802f03560fbc01f852d0a5211740a1818901ce2812023c24b11450106260808a805300a401d402f84560752014c4511495005e14584c31865004e27582130d1e1c82008c541147d001e00880731732011c2028013000e0c341928091014e0592009c011080a00fc192401180e6011c20280af04e600441af828f04fe0a44142804f009a005c0fb835d003e079c1138165022e031412080bb0432274425580b50052004c4a88839111e232420b86228027045c1d08a170196078c009863e805307ac5be8962802f10140578011052209fc039835f051e0a1402784c9002e0c9c18281630a1e089c0ab4017802210140398047021203342b04011808601040398011044e020a008c087032601040438029052e005c008827306c20a640078073008e007c08b80c50ca2190401782fd011e00c402d81f308f603f2047c1e7072e13f40b2402f80e6011c20289af005e035c05380a90a1e01940b1819514c612942688c62810f01cc0268017010e10140398047005e129c0538064809b00942504041802e10140578073010a0a545c44017802e01340398047080a00bc02081150141010600b804d135e0104047824103220a9202dc361018a19445518b5b1486258a00bc073008e101400b804d895609cc0398047061a11d41b0800f026d004602180110956003c1398073008e016c026847506c204de00f813680b70044039805b011f2e6420280730212011c01784d1014e140c014828104c209ec13384c9011e12a202dc405021206a4023802f0152308409a80af0056016c08ac1910481016e0238405002f158c0174011808601cc008802913c2069a008c0730022005c1b28405015e045462381350056016c20280730022005c1b28115188e04d41e685c7008e058c01789b704150456211830d06120afc39c4017808e13440218091135e0c341828309057e30f41214011809a10144d1801106ca171c1f6811505e6005c1e6816302ae143a08ac04d00e60644253404d880a02bc1868083090606a40f080a101f5004608a8361001e01cc0238011003a045c06286510bf6186431d804c807b00f4406404d818a0d840078273009a20e4447819911f901361ac846b009a25540818cc6802309cc039804706c2003c09b813b033a0044119813f0bb504ee22a85530cd218dc09d81610f0a216c0b88cf6827711cc2348789110221e428d8417027500460ce800f033209740088539080e27dc0b0419d886e0efc27184e5091a253a09bc117018a072c05a812f833200f208ac405134602bc2ba4083880a0c340ce81b3022a137c26e8189026614b407d83ed0106082a05ac90311fa27d41d0408f8a921322039c1d3025e101405789af011206a4039823b011e023409b8315016a08b409a8387034609041e682290a1e0ecc264423b817601940e9c12f03ea26ba09bcc471542085a097c07302130fac0844073880a01cc097813682d708ac0324137880a0fb41b58073135e02344d18386825f10144d18309071104ae09b88c2820b150c20b853517b103fe07f8be081e703cc2a9406186a20182076c21705750136026823a809709241108a3e807b00dc1a08776804f083401e827d004e074a01ec20d004e00f421c4027850e0f440828369025e0ec409582ad1866009c02580dd0c2a157c07682bf057904be2948476825704142388476816b0fcc212409f876a144a01ac2eb073e0e64135400f806a027c0f28037013e079401a8047016a20c4040800e816b081401a409f813e02d4040800f191200d205ac1a3025602d41c8412b87fa24fa05ac42f05d9027e01a804710f901de341803a808f05bc01b4035806a2abc0008046806b1efc0238085003d00c601881a3006900c64b0853312c200d448080310fba1d7403b84e112ca017c4ae84130472232a03bc9010062) (ReplayFast.packedGroup 6 0x60419c81830be217cc2fa85eb0c621b8c49c80970a6a1c94098834912be010401881730fd213c411b82310199005e26381ff0d060a1c4f0845104c603a42b9400b8002007c056809b009a01ec00480410956002c402876f01be1fda005c1a317d219cc2fb800b0f2a22640c288488017068c03d80b10016088406f8782801701ec0588be90ce218c433785cd0cd2184c0d187a510b21c1c16d88f3043a088c12e83cb003a005c0d781e903920164055806f01820dcc00585210a4a0632060cbe90cce179c33786470a720b1c0e0848481632fa433985f7038e09444e440ad82ba026e01188be80f701ec04d824b11e2026c125800111ed026e03d87cf00021f4a03dc07b03461e0c12487a480f7068c126824b10b1008e011800100f61262048c45f004a07842408057132101ee0118001000e23c44e7846f00dd008e03d801f013602b411c801f00f6026c056833d0a7e17bc01184ab000202c404880a28163022c20785f30cd62d4c1dc82690bde2d6c00082cf12f102b600087d508ae080c093849480f714fc000809b096a01ec3b8409b800214fc00f854f1326199c3398b5b0bee0cf420982cf0f9d01ee125809b030227a454185f10be617bc2dd85eb16b6159423e84f109de071411b82310716059c1e3841300da04042d385b1024a0cbc0a4807b0181026e125858e81231f541258181057216344a68c2f1275021e0ab880d0ffa001c67688330eee28340a58692810b0214406405b9112095a027c247023e260a026c04d003e013c02d804c80ab09bc047404f809a013c00388d30156273c037404f809a013c0d1803b001212ac5f486730bee0152004c1a30116002202ac9bb01210136003891d115602b402680d108262834058868b046a18dc310892906b209cc04d8055010e243a068c8ab015a15140268533000e247443784e511b6092421440ad800e247401d8413016102864ac88b7172e02b408e409f8256233204ec09d0a6a113c26081a3066a209443d86230096105c274893103ce1d3204ec9f3008609cc260819f013e027419a800e813f068c2278683066a027c27186eb10de11b443d828901fe222c441854906d9027e0d18893107e1d84311857502060da40fd409d834602740d18279006e1e2a04ec249025d021601881a30fde021412480d9001e209429a8cc502ba20fa042c1a3007600c43f780af0eee1ff419e823914de17bc20984eb16b620cc167883e80bf088405089ba8013027c2af803b08c2007c29c845118660b4c0a6800900be02142a886730bee26ec29c85510ce617dc33785cd01ee02440358aff01ba0722035c5510ce617dc3388631003e132c068809d109a1de400b801d035a01aa068c1af0972073c3c34091867a1df2042c1a5033e0a341dc83e708da26a40d889ba80bf013c1e5803b027e002429c80d709d200ec287817b043602443a04009803e30cc13984510012013c40483cb175e1624334806f0c2601f404288048013007c619845104e6002446b83950cd2184c003858911a601bc330807c801312fc5f486690c42007c228800901fa13a42c984d90b1223cc17e865d00dd002625f8be90cd2184c1e5805f003a002202fc01f186609cc228858900de01f40428898801312fc00f82d3186611440a681af03fa071c53a8b0900be086c08c811b01c2109c06884f10011027e079809f0a1613a4068804f01da2022068c0d101fb235c25f8b6081e7027c28584e901ae03cc0258b6101ef12d425f886a81e714e401d809d01a222a43cc884d07960992068c4b516c101ae1e583ff030233ac2208b9d0e82139c06886cf00d5035e02780d70ff603b625983cb1761035e1e583bc80a301445fc8394813f035c228850b09d230cc0a681bd0062027c01d811701da1ff405787210d2617dc136825481db045c008878b10a22a1419e40118442004204fc09f11b6203445084b7047a06bc4e580dd859a2c1a06bc03b003e00c406b853501ba1eb443088db101a228448184b70262190c10940dd81ae0dbc00785350076007c08b803101ba20fc66287ee81bb0374428889310de12dc00940dd84422dbc2718007119a2f9431140d7803e0b5c03788b5027a2094025887a819b059c03640cb81d2144204cc0af006206bc45081810f39025e1e583c5127101be400800711be104c473806f0a0a238a037c06f11c2239c04ac4c1003e1a0c045406f8102239a004c00902fd01b60048bd080d700242cd40698012301a01ac0350569019e1e88a6305620ccc0fb405f952e044c5844053849a00b2014c2110061007620c84ef0245005e1ff8179083610fa005c00906e60d541a98bc88013005c35a801700521a2c33485f101ae032c0668b530e422e8c2748009003a0eb4359843519650026014866901962d4c2f480d70996002c0048099012a025c27986570b52170c0da8c3b046d007606580290cd226843624017819603340148669003a14fc2a784bf09762d4c06b839507c6115c34585f10e4226ec2748c5f09b61b5c370820f01ba005c22a401d819600a4334801d03161bd2014c06701e6014c06b80cb00be00a410883e3134203b202fc6210bba16ec066806b00de01a403680f680a7019c02f866716b618842ee85bb019a01ac037806900da014c07bc0fd049207b4110838d01ed03f60668c550d2d014e06b80cb00a6)) (q (ReplayFast.packedGroup 6 0x1bc2d985c90c2218ac03e843d05b2072202cc05909ca0074030c00d18b50166019802f000214cc06f809b009a001c005805900ae11bc037875f0b66184202cc0630b6603b4328404f813602bc0268039000212f4270844708ce16cc31a4039805e068c271801c8067103c06984170386015a017c0af034603b400e802f00da026c2a280ab00de299c3458567000e034a017c1810442011468189bb082e104c21885f100a2002c30385351736007a00ec0bf0302024a00dc2f102420132006c00d000a00740d1800106de006c00383a9009a021c25e8473006618d45ad80690acd003600e801b0176081c02c8091011a0c5c006401d801e006c00e8007001608340438971048e068c0008361040e05b40b581f9011200bc00284e100c20d440a280bd043200e40268597097a2fdc4ea4039809e143a017c01b02d607e40448971048e001c0d1820716b205b408f820d0016191401c808f01f614a426e82fd0a1e132407880e101ae0f9431386910605006e0ee8075005e01340ee8005047e00740aa81a3000214cc27080a9034600040e681dd000a001c005841305f613a425e82a300d2159c34586370c96285c396827305fa006a034c545089a11bc04b406180de09e400f402f83ba0734017404f8956131410480308067104c005402f8346001c0058005000200bc255850f09d2104c17d402f800e00141048031098a144c287855f09d213ec17382fb05fe09cc070853704e20c7200ec169177600740b4824f02a6053c017401d82d2061c06a81f9047e054a002c04f000a007401980b4809f00dc05a801d815a02cc11c800701b1001603480b1003a14d405980ad04f2260c05a811f006e090c027873903ea001200ec3d701b202c41a8801d018a018447482fd19de189c2e880ac80c315641eb80d9016602d40c080ad13d202ca00ec1a307ae036404080b3003a188c056400180020182043c001010d02160008084813f000404f409d8002027204cc001013103be000825e815f000405740a9800202a201ec001007900c6000803081c7000407140db8002036a076c001022d0386000818281bf00044fa40dd800204f2062c001018903660008be481af00040f740d380021c42068c0011411033600088bc818300043bb40bf80021e2a05ac0010fbd02ce0008902816300044a140ad8002233204dc0011141025e00088b4812b000443d409380022182040c001112501ee000885080db00043d6406b8002220a02dc0011019014600087cc808b00043ce40238002209200fc0010f890076000883e80130d7c0054001803e01ac004800100fe007a004c0b3000301b4004801d0102000425a8023118900060408be900461e5c15b8000801302540408045003e0ea4004805b18d619a431080510936310a028c00f05fa0c3400589790335002600f81270011007602881a3003a01a6003800a803b01a402889cf071e0f2c02683a9003a1daa034c13900d20146040800700a2075c005405187520142036c0090346005a035c45103fe0022034c0170011003620483230019000600080231135018603088fc80c702fc63f406180c61f64034806112a2001c505800b110e047c0a9815480d320e4003888f031e188c4644063800e063c11c88c880c3232403180611a0627a441c82210536223a031c249111e2e7c49f88c91912002c4c1804f023e0cac6644061881e105c0c780d312a101660ab81f880af23bc00f8009010223ac228808103fe23aa024c40500150026028800901560122004c01f00a212ac004404997d2199c5ad8051051a007c228805700160124030806e8093014400f828d17d2199c5ad805700161144026804900760f2c338863100c2104c30e876a80af057c643404997d219cc2fb80510346007c29c845108c2013401d8041001203bc024800b13760f2c5f486670bce2d6c03581c7044a087c02b80611089015e5d18721171a0ce420e841f046e08c4036405181020112023c9731789011600f8093008e014400f823500461e5c0c0804480a3011c00f809317d2199c3398b5b0bee016414187f8808f007c04980471136008c5cf80b511d5011e00f804d0126011c028806f00ae007a028c04d003e024c028853f0a9e199c5ad801f00b32834167800a80af05bc4e7800a80a3011c00f88af0ff22fa41e486730bee13544dd84e90856212a023c01f0996008c3cb86f9113622bc3fc840104962fa41e4845b0ce617dc022817d02ee31bc26a825113760ce4100856f00d1011601185390f2e011c44d4029801611444c78aa913c2015c0c88217005604d4545400b808a002c014801f00b2079410288f1117e17943a4855d128a01444ab84f508ae049c02683cb0b1a05d40314051801600a400f8059040a011445f88f100a220ba02cc0590052007c11a800a80b30114014801f001608144424045810200a6005801d12b60114103888b11ee20cc46181b70051011612d800a803b08142b5400b801623dc0058833003a256c29987d3008a01ec0c0827909c2257c1d48939037e094c4a585f30bde049c2f5863916b600c42a088c302e60c0c0ad80f9046d0116026800b003a256c47b88c30fa6011449c846f0572252a022c833078a060420084bd04ee2a0c2f886370c2601141b9401d8346002c44587d31066005c02688c311ee012c31189bb0572) (q (ReplayFast.packedGroup 5 0x90c031824103b209140d0802b03ea01240348320802f0034122824103b2005412180630342160a00ac1e7009a047c00a81a30002018400284e1040e0084012801f00da104c014806f06a2013c53080170c4e1a445218031091e19840198140805311bc1d480170cbe00cc061401f800e092c4438983002e11bc00f4025808a092c04d402183460004299804d023e081c0038061000a13840068241039a111c642802108261422010c51d07b22f6200ac00d048613a40308005001a09140d18001040e001c08f80211526009400a80eb048207340878029037207c40188017090e09d4033846f00a9008605280b9004100a606d84b104e9008608f8061001a081c0108a93016e13a40308005001a09140d18001040e001c12081cd03b2043c0d080cf03e2005e02b824b00a1000e01b8002802702fc19e809280170124040831c80070834009800b0a9204a427a812708ae1914297808b045e07840ef80e50952000c01f8035074e028417c80ca8017010c009802d001611bc07680170062021401480530066198404d86c9082616cc315405380a6017c0088097075e13a41a884130302054463e4053808a017c0364043802600b400580bf0826009e0138092805b03b40008031000e010c060802d017d010e009846f01220d840d38043007e016400084e500621114003810d0c0e014c25585f1015e016c12c80e904d90166049831f0102104c013c23900f5004e002820d0026031c0008447018a11bc094854901da001c08880750bb209cc255802700ba0c6c02a82b107a20bda02ac08700b1009e5c4807d032e2a4a009c0ed041a11bc018807f0026009c5c4807301ce05940ac839a802703b4018807f010a00a400284eb0026015203fc005000e0d840628cc280fb00945c5819112e22a4a03ac00703a101c60d78030806f081c01b8207040a01fa026c00d048500a601880a3009a0212005c1a51552002c053802900e2158c1218063005607840324029805231f4024899c80ab03b403d80110135002e00584f700fa31f2005c45115520234005807500a9002e02e82470322077c01580bd00e228f4005408d80c604b2044c6510c3e0a4c32e854105fa2a64018404d896e0132043c4bd0099020e14f804c80170fd40054081861a002a03ec30f001501d6099800a80e30c4400540698612002a031c135001501761b2800a809f0eec0274027898e009a02cc00701c5013e2aa808280730ff40824007800e0342019c0af009a01b406f8033000a00e400084bd009e105c21a805708de01bc02e814700e100ce06f809b015e013402c8001008200c404c84b70066001c055800b0cc2) (ReplayFast.packedGroup 4 0xc055800d006e0014209800101da002427280068013009c05f4007800611bc2268005082600dc00380010a662f62002c037000e000c1d48409000211bc004801701da08340f380190222011c4b9802b0a52152c11380910482019400281450432176425589d08007003400e8011001e000c04a85350c0e17c401b80128007002c00e80110006008c29a803c8007000c005800f0022066429a8361012e012c04e80dc8017003c001801d0022002c04a80230036145428c8361040a05740178041002a025a00dc02300220662005c00f003a004429a801f003600c42a0800f0022007429a86070be2000c0108001004a09cc214800a804b003c00e844500220742010c205010a00bc5ce401f9532115c04480808007000c00ec03701d9000e0378011000600e402b401b806e000c05f806b082e009a008c01100021394006801b00d603bc00084e5006e02fc20b8093056601ea00dc00d0005004600881a30005005603881c48023004400284e3002a068c04a806b003a06fa00ac03b081a06ec28f8077057a01e4548811b003500460ae83d50782068c102815d0996079c0208085006203240088afb035e026403d80cd013e026c07a86a8802305742288559010601ac02b80cd0022188c274841301021362006c015001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20210 : (runProg 6 (evenMask 217) (s20210,get4 s20210 0) p20210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h31 h48 h63 h64 h74 h76 h84 h90 h91 h93 h94 h102 h104 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u94 94) u122 122)
  have u82 := (R (R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94) u122 122)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s20210 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5117 u84 84) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1139 7),(R Z6869 u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u62 Z2367 62),Z3645⟩,⟨⟨(R Z270 u38 38),Z5281,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u102 Z1744 102),(R Z7154 u74 74),(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2632,Z3877⟩,⟨⟨(R Z515 u12 12),(R (R Z5645 u96 96) u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1893 u38 38),(R Z7618 u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R Z2877 u127 127),(R Z4422 u96 96)⟩,⟨⟨(R u48 Z774 48),(R Z6741 u74 74),(R u48 Z774 48),(R u48 Z774 48)⟩,(R (R Z2186 u74 74) u122 122),Z3353,Z4928⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5151 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1193,(R Z6886 u74 74),Z1193,Z1193⟩,Z2438,Z3735⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5441 u91 91) u96 96) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1782,(R Z7267 u104 104),Z1782,Z1782⟩,Z2661,Z4098⟩,⟨⟨(R Z620 u29 29),Z5694,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z7723 u104 104),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,(R u57 Z2945 57),Z4474⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z6771,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,Z2224,Z3415,(R Z4981 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5209 u91 91) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z6928,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,(R (R u48 Z2480 48) u64 64),Z3784⟩,⟨⟨(R u7 Z335 7),(R Z5484 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1819,Z7377,Z1819,Z1819⟩,(R u120 Z2693 120),(R Z4165 u84 84)⟩,⟨⟨Z657,(R Z5781 u124 124),Z657,Z657⟩,⟨(R u71 Z2021 71),Z7828,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u63 (R u57 Z3029 57) 63),Z4603⟩,⟨⟨Z977,Z6811,Z977,Z977⟩,(R u48 Z2247 48),Z3498,Z5015⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5245 u96 96) u124 124),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u65 Z1689 65),Z7020,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2560,Z3835⟩,⟨⟨(R u1 Z389 1),(R Z5611 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1836,Z7471,Z1836,Z1836⟩,(R u62 Z2777 62),Z4231⟩,⟨⟨(R u7 Z714 7),(R Z5855 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u121 Z2117 121),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R Z4716 u124 124)⟩,⟨⟨(R u93 Z1067 93),(R (R Z6851 u31 31) u104 104),(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R Z2319 u61 61),Z3534,(R (R Z5060 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5122 u84 84) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1161 71),Z6873,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u126 (R u102 Z2391 102) 126),Z3663⟩,⟨⟨(R u102 Z289 102),Z5288,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u102 Z1751 102),(R (R Z7165 u74 74) u104 104),(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2642,Z3881⟩,⟨⟨Z532,Z5666,Z532,Z532⟩,⟨(R u102 Z1902 102),Z7628,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u120 Z2922 120),(R Z4439 u96 96)⟩,⟨⟨Z811,(R Z6746 u74 74),Z811,Z811⟩,Z2194,Z3372,Z4933⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5160 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1205 u56 56),(R (R Z6892 u31 31) u74 74),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R (R Z2450 u112 112) u127 127),Z3756⟩,⟨⟨(R u71 Z322 71),(R Z5449 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1791,Z7275,Z1791,Z1791⟩,Z2665,Z4103⟩,⟨⟨(R u93 Z628 93),(R Z5703 u124 124),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u7 Z1981 7),(R Z7798 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2955 121),Z4492⟩,⟨⟨Z919,Z6777,Z919,Z919⟩,Z2233,Z3425,(R Z4986 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5214 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u62 Z1515 62),Z6964,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u57 Z2516 57),Z3801⟩,⟨⟨(R u7 Z340 7),(R (R Z5497 u91 91) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1823,Z7412,Z1823,Z1823⟩,(R (R Z2716 u84 84) u124 124),(R Z4171 u84 84)⟩,⟨⟨Z675,Z5792,Z675,Z675⟩,(R u48 Z2048 48),(R u121 Z3058 121),Z4628⟩,⟨⟨(R (R Z994 u18 18) u28 28),Z6815,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,Z2256,Z3508,Z5023⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5252,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z1698 65),(R Z7069 u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2584 u18 18),Z3859⟩,⟨⟨(R u65 Z428 65),(R Z5617 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1847,Z7581,Z1847,Z1847⟩,Z2825,(R Z4247 u124 124)⟩,⟨⟨(R u71 Z739 71),Z6529,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u121 Z2125 121),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z4909 u84 84)⟩,⟨⟨Z1080,Z6856,Z1080,Z1080⟩,Z2334,Z3574,(R Z5065 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5129 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1169 71),(R Z6877 u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u48 Z2402 48),Z3707⟩,⟨⟨Z294,(R Z5305 u124 124),Z294,Z294⟩,⟨(R u102 Z1756 102),(R Z7197 u104 104),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2647,Z3885⟩,⟨⟨(R u92 (R u76 Z580 76) 92),Z5674,(R u92 (R u76 Z580 76) 92),(R u92 (R u76 Z580 76) 92)⟩,⟨Z1914,(R Z7698 u31 31),Z1914,Z1914⟩,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z4450 u96 96)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z6757,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,Z2210,Z3382,(R Z4956 u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5168 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1251 57),(R (R Z6896 u74 74) u104 104),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u48 Z2458 48),Z3762⟩,⟨⟨(R u71 Z327 71),(R Z5468 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1799,(R Z7284 u104 104),Z1799,Z1799⟩,Z2670,(R Z4115 u124 124)⟩,⟨⟨(R u93 Z637 93),(R Z5759 u124 124),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u7 Z1990 7),(R Z7808 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4506 u124 124)⟩,⟨⟨Z928,Z6786,Z928,Z928⟩,Z2238,Z3443,Z4993⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5220 u91 91) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z6985,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,(R u121 Z2538 121),Z3811⟩,⟨⟨(R u7 Z344 7),(R Z5589 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1827,Z7427,Z1827,Z1827⟩,(R Z2741 u61 61),(R Z4203 u96 96)⟩,⟨⟨Z682,(R Z5805 u124 124),Z682,Z682⟩,(R u57 Z2089 57),(R (R Z3094 u28 28) u64 64),(R Z4643 u124 124)⟩,⟨⟨Z1046,(R Z6824 u104 104),Z1046,Z1046⟩,(R u76 Z2277 76),Z3517,Z5032⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5268,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z1704 65),(R Z7096 u74 74),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u82 Z2590 82),Z3863⟩,⟨⟨Z458,(R Z5626 u96 96),Z458,Z458⟩,⟨(R Z1865 u104 104),(R Z7603 u31 31),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u63 Z2843 63),(R Z4332 u91 91)⟩,⟨⟨(R u71 Z746 71),Z6720,(R u71 Z746 71),(R u71 Z746 71)⟩,Z2145,Z3322,(R Z4915 u84 84)⟩,⟨⟨(R Z1101 u18 18),Z6860,(R Z1101 u18 18),(R Z1101 u18 18)⟩,(R Z2345 u125 125),Z3615,(R (R (R Z5089 u84 84) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5134 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1175 71),Z6881,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u63 (R u48 Z2409 48) 63),Z3716⟩,⟨⟨(R u7 Z310 7),(R (R Z5435 u91 91) u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1765,Z7241,Z1765,Z1765⟩,Z2657,(R Z4064 u91 91)⟩,⟨⟨(R u92 (R u76 Z591 76) 92),Z5681,(R u92 (R u76 Z591 76) 92),(R u92 (R u76 Z591 76) 92)⟩,⟨(R u102 Z1959 102),(R Z7713 u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u57 Z2937 57),(R Z4455 u96 96)⟩,⟨⟨(R u65 Z856 65),Z6761,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2217,Z3388,(R Z4961 u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5181 u84 84) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z6900 u74 74),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,(R u48 Z2467 48),Z3778⟩,⟨⟨(R u71 Z331 71),(R Z5475 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1815,Z7325,Z1815,Z1815⟩,Z2680,(R Z4142 u84 84)⟩,⟨⟨Z652,(R Z5766 u124 124),Z652,Z652⟩,⟨(R u7 Z1997 7),Z7822,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 (R u57 Z3019 57) 63),Z4571⟩,⟨⟨(R Z966 u84 84),Z6791,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2242,Z3451,Z4998⟩⟩,⟨⟨⟨Z157,(R Z5239 u96 96),Z157,Z157⟩,⟨(R (R Z1632 u28 28) u64 64),Z7009,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u121 Z2547 121),Z3823⟩,⟨⟨(R u71 Z366 71),(R Z5594 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1831,(R Z7454 u31 31),Z1831,Z1831⟩,(R (R Z2766 u118 118) u125 125),Z4215⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5824,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,(R u57 Z2097 57),(R u62 Z3192 62),(R Z4702 u124 124)⟩,⟨⟨(R u93 Z1054 93),(R Z6834 u104 104),(R u93 Z1054 93),(R u93 Z1054 93)⟩,Z2306,Z3525,(R Z5045 u124 124)⟩⟩,⟨⟨⟨Z247,Z5273,Z247,Z247⟩,⟨Z1732,(R Z7126 u74 74),Z1732,Z1732⟩,Z2613,Z3873⟩,⟨⟨Z493,(R Z5638 u96 96),Z493,Z493⟩,⟨(R Z1869 u104 104),(R Z7613 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u120 Z2855 120),(R Z4345 u91 91)⟩,⟨⟨(R u48 Z762 48),(R Z6733 u74 74),(R u48 Z762 48),(R u48 Z762 48)⟩,Z2164,Z3337,(R Z4922 u91 91)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z6864 u104 104),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u62 (R u48 Z2351 48) 62),Z3620,(R (R Z5096 u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5118 u84 84) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1141 7),Z6870,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2380 126),Z3649⟩,⟨⟨(R u102 Z286 102),(R Z5283 u124 124),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1746,(R Z7155 u74 74),Z1746,Z1746⟩,Z2635,Z3878⟩,⟨⟨(R u76 Z520 76),(R (R Z5648 u96 96) u124 124),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1897,(R Z7623 u104 104),Z1897,Z1897⟩,(R u120 Z2909 120),(R Z4423 u96 96)⟩,⟨⟨(R u76 Z785 76),(R (R Z6743 u74 74) u104 104),(R u76 Z785 76),(R u76 Z785 76)⟩,(R (R Z2187 u74 74) u122 122),Z3355,Z4929⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5152 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1194,(R Z6888 u74 74),Z1194,Z1194⟩,Z2440,Z3737⟩,⟨⟨(R u71 Z319 71),(R Z5444 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1787,Z7272,Z1787,Z1787⟩,Z2662,Z4099⟩,⟨⟨Z621,(R Z5696 u124 124),Z621,Z621⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z7725 u104 104),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R u57 Z2946 57),Z4478⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z6772,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,Z2226,Z3417,(R Z4982 u96 96)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5210 u91 91),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z6939,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,Z2507,Z3786⟩,⟨⟨(R u7 Z336 7),(R (R Z5486 u91 91) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1820,(R Z7378 u104 104),Z1820,Z1820⟩,Z2695,(R Z4166 u84 84)⟩,⟨⟨Z658,(R Z5784 u124 124),Z658,Z658⟩,⟨(R u71 Z2022 71),Z7830,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4614 u124 124)⟩,⟨⟨Z980,Z6812,Z980,Z980⟩,(R u48 Z2248 48),Z3501,Z5017⟩⟩,⟨⟨⟨(R u76 Z185 76),Z5248,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u65 Z1692 65),(R Z7029 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2566,Z3839⟩,⟨⟨(R u1 Z392 1),(R Z5612 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1837,Z7472,Z1837,Z1837⟩,(R u62 Z2781 62),Z4234⟩,⟨⟨(R u7 Z716 7),(R Z5858 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u121 Z2119 121),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4904 u84 84)⟩,⟨⟨Z1072,(R Z6852 u31 31),Z1072,Z1072⟩,(R Z2320 u61 61),Z3545,(R Z5061 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5123 u84 84) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1163 71),(R Z6874 u104 104),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u126 Z2393 126),Z3670⟩,⟨⟨(R u102 Z291 102),(R Z5290 u124 124),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1752,(R (R Z7166 u74 74) u104 104),Z1752,Z1752⟩,Z2643,Z3882⟩,⟨⟨(R Z545 u91 91),Z5667,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u102 Z1903 102),Z7636,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u120 (R (R Z2925 u104 104) u118 118) 120),(R Z4446 u96 96)⟩,⟨⟨(R u1 Z823 1),Z6749,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2196,Z3373,(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5161 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u120 Z1212 120),(R Z6893 u74 74),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R (R Z2451 u112 112) u127 127),Z3758⟩,⟨⟨(R u71 Z324 71),(R (R Z5452 u91 91) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1793,Z7276,Z1793,Z1793⟩,Z2666,Z4105⟩,⟨⟨(R u93 Z631 93),Z5753,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u7 Z1984 7),Z7799,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2956 121),Z4494⟩,⟨⟨Z922,Z6780,Z922,Z922⟩,Z2234,Z3427,(R Z4987 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5216 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u62 Z1516 62),(R Z6966 u104 104),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u57 Z2518 57),Z3803⟩,⟨⟨(R u7 Z341 7),(R (R Z5501 u91 91) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1824,Z7416,Z1824,Z1824⟩,Z2719,(R (R Z4182 u84 84) u124 124)⟩,⟨⟨Z676,(R Z5794 u124 124),Z676,Z676⟩,(R (R Z2053 u38 38) u56 56),(R (R (R Z3069 u91 91) u124 124) u127 127),Z4631⟩,⟨⟨(R (R Z996 u18 18) u28 28),Z6816,(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,(R u48 Z2259 48),Z3510,Z5025⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5253,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z1700 65),(R Z7075 u74 74),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2585 u18 18),Z3860⟩,⟨⟨(R u65 Z431 65),(R Z5619 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1852,(R Z7583 u104 104),Z1852,Z1852⟩,(R u63 Z2836 63),(R Z4248 u124 124)⟩,⟨⟨(R u71 Z740 71),(R Z6713 u74 74),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u121 Z2126 121),Z3318,(R Z4911 u84 84)⟩,⟨⟨Z1092,Z6857,Z1092,Z1092⟩,Z2336,Z3575,(R Z5067 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5130 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1171 71),Z6878,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u63 (R u48 Z2404 48) 63),Z3708⟩,⟨⟨(R u7 Z304 7),(R Z5308 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u102 Z1757 102),Z7220,(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2648,Z3886⟩,⟨⟨(R u92 (R u76 Z582 76) 92),Z5675,(R u92 (R u76 Z582 76) 92),(R u92 (R u76 Z582 76) 92)⟩,⟨Z1923,(R Z7703 u31 31),Z1923,Z1923⟩,(R u120 (R (R Z2930 u104 104) u118 118) 120),(R Z4451 u96 96)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z6758,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,Z2212,Z3384,(R Z4957 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5170 u84 84) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1355,(R Z6897 u74 74),Z1355,Z1355⟩,(R u48 Z2459 48),Z3763⟩,⟨⟨(R u71 Z328 71),(R Z5469 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1805,(R Z7285 u104 104),Z1805,Z1805⟩,Z2674,(R Z4123 u84 84)⟩,⟨⟨(R u93 Z641 93),Z5762,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u7 Z1993 7),(R Z7810 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2970 57) 62),Z4559⟩,⟨⟨Z938,Z6787,Z938,Z938⟩,Z2239,Z3445,Z4994⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5235 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z6987 u104 104),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,(R u121 Z2541 121),Z3817⟩,⟨⟨(R u71 Z361 71),(R Z5590 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1828,Z7437,Z1828,Z1828⟩,(R Z2744 u61 61),(R Z4204 u96 96)⟩,⟨⟨Z687,(R Z5809 u124 124),Z687,Z687⟩,(R u57 Z2091 57),(R (R Z3097 u28 28) u64 64),Z4675⟩,⟨⟨(R Z1049 u29 29),Z6826,(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R u76 Z2283 76),Z3519,(R Z5034 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5269,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1712,(R (R Z7102 u74 74) u104 104),Z1712,Z1712⟩,(R u82 Z2596 82),Z3864⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5627 u96 96),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1866 u104 104),Z7605,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R Z2848 u56 56),(R Z4334 u91 91)⟩,⟨⟨(R u71 Z751 71),Z6724,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2157,Z3324,(R Z4916 u84 84)⟩,⟨⟨(R u82 Z1103 82),Z6861,(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R Z2346 u125 125),Z3616,(R (R Z5090 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5136 u84 84) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1182,Z6882,Z1182,Z1182⟩,(R u63 (R u48 Z2411 48) 63),Z3719⟩,⟨⟨(R u7 Z315 7),(R (R Z5437 u91 91) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1767,(R Z7243 u104 104),Z1767,Z1767⟩,Z2658,(R Z4071 u96 96)⟩,⟨⟨(R u92 (R u76 Z592 76) 92),Z5683,(R u92 (R u76 Z592 76) 92),(R u92 (R u76 Z592 76) 92)⟩,⟨(R u102 Z1968 102),Z7714,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u57 Z2939 57),(R Z4456 u96 96)⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z6762,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,Z2220,Z3390,(R Z4962 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5183 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z6910,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R u48 Z2472 48),Z3780⟩,⟨⟨(R u71 Z332 71),(R Z5477 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1816,Z7346,Z1816,Z1816⟩,Z2681,(R Z4150 u84 84)⟩,⟨⟨Z653,Z5774,Z653,Z653⟩,⟨(R u71 Z2016 71),(R Z7823 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3020 57),Z4574⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z6792,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,(R u48 Z2243 48),Z3452,(R Z5000 u124 124)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5241 u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u1 Z1663 1),(R Z7011 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2548 121),Z3824⟩,⟨⟨(R u71 Z368 71),(R (R Z5596 u96 96) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1832,Z7461,Z1832,Z1832⟩,(R (R Z2767 u118 118) u125 125),Z4218⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z5826 u124 124),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,(R u57 Z2099 57),(R u62 Z3193 62),(R Z4703 u124 124)⟩,⟨⟨Z1056,Z6836,Z1056,Z1056⟩,Z2310,Z3527,Z5047⟩⟩,⟨⟨⟨Z258,(R Z5275 u124 124),Z258,Z258⟩,⟨(R u102 Z1739 102),(R Z7145 u74 74),(R u102 Z1739 102),(R u102 Z1739 102)⟩,Z2619,Z3874⟩,⟨⟨Z505,(R Z5639 u96 96),Z505,Z505⟩,⟨(R Z1870 u104 104),Z7614,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u120 Z2857 120),(R Z4350 u91 91)⟩,⟨⟨(R u48 Z768 48),(R Z6735 u74 74),(R u48 Z768 48),(R u48 Z768 48)⟩,Z2173,Z3341,(R Z4924 u96 96)⟩,⟨⟨Z1129,Z6865,Z1129,Z1129⟩,(R u62 Z2354 62),Z3627,(R (R Z5097 u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5119 u84 84) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1148 7),Z6871,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 (R u102 Z2382 102) 126),Z3651⟩,⟨⟨Z287,Z5286,Z287,Z287⟩,⟨(R u102 Z1749 102),(R (R Z7158 u74 74) u104 104),(R u102 Z1749 102),(R u102 Z1749 102)⟩,Z2637,Z3879⟩,⟨⟨(R u76 Z523 76),Z5663,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u102 Z1899 102),(R Z7624 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u120 Z2911 120),(R Z4434 u96 96)⟩,⟨⟨(R u76 Z795 76),(R Z6744 u74 74),(R u76 Z795 76),(R u76 Z795 76)⟩,(R (R Z2188 u74 74) u122 122),Z3357,Z4931⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5155 u84 84) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1199,(R Z6889 u74 74),Z1199,Z1199⟩,(R (R Z2448 u112 112) u127 127),Z3738⟩,⟨⟨(R u71 Z320 71),(R Z5445 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1788,(R Z7273 u104 104),Z1788,Z1788⟩,Z2663,Z4100⟩,⟨⟨(R Z625 u29 29),Z5698,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z7776 u31 31),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,(R u57 Z2947 57),Z4482⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z6774 u104 104),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,Z2228,Z3422,(R Z4983 u96 96)⟩⟩,⟨⟨⟨Z88,(R Z5212 u91 91),Z88,Z88⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6942,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u57 Z2509 57),Z3787⟩,⟨⟨(R u7 Z337 7),(R Z5494 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1821,Z7380,Z1821,Z1821⟩,(R u120 Z2698 120),(R Z4167 u84 84)⟩,⟨⟨Z663,Z5790,Z663,Z663⟩,⟨(R u71 Z2023 71),(R Z7844 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4615 u124 124)⟩,⟨⟨Z989,(R Z6813 u104 104),Z989,Z989⟩,(R u48 Z2253 48),Z3505,(R Z5019 u124 124)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5249,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u65 Z1694 65),(R (R Z7048 u74 74) u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2581,Z3854⟩,⟨⟨(R u1 Z398 1),(R Z5613 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1838,(R Z7481 u104 104),Z1838,Z1838⟩,(R u62 Z2790 62),Z4235⟩,⟨⟨(R u7 Z720 7),(R Z5864 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u121 Z2121 121),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z4906 u84 84) u91 91)⟩,⟨⟨Z1076,(R Z6853 u31 31),Z1076,Z1076⟩,(R Z2321 u61 61),Z3550,(R Z5063 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5125 u84 84) u96 96) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1165 71),(R Z6875 u104 104),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u126 (R u102 Z2394 102) 126),Z3691⟩,⟨⟨(R u102 Z292 102),Z5299,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1754,Z7181,Z1754,Z1754⟩,Z2644,Z3883⟩,⟨⟨(R u92 (R u76 Z578 76) 92),Z5668,(R u92 (R u76 Z578 76) 92),(R u92 (R u76 Z578 76) 92)⟩,⟨(R u102 Z1905 102),Z7667,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u120 (R Z2926 u118 118) 120),(R Z4447 u96 96)⟩,⟨⟨(R Z833 u18 18),Z6751,(R Z833 u18 18),(R Z833 u18 18)⟩,Z2198,Z3375,(R (R Z4953 u91 91) u96 96)⟩⟩,⟨⟨⟨Z35,(R (R Z5163 u84 84) u124 124),Z35,Z35⟩,⟨(R u120 Z1224 120),(R Z6894 u74 74),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R (R Z2452 u112 112) u127 127),Z3759⟩,⟨⟨(R u71 Z325 71),(R Z5464 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1796,(R Z7278 u104 104),Z1796,Z1796⟩,Z2668,Z4107⟩,⟨⟨Z632,Z5755,Z632,Z632⟩,⟨(R u7 Z1986 7),Z7800,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2961 121),Z4495⟩,⟨⟨Z924,Z6782,Z924,Z924⟩,Z2236,Z3428,(R (R Z4989 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5217 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u62 Z1520 62),Z6969,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u57 Z2524 57),Z3805⟩,⟨⟨(R u7 Z342 7),(R (R Z5504 u91 91) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1825,(R Z7418 u104 104),Z1825,Z1825⟩,Z2735,(R (R Z4183 u84 84) u124 124)⟩,⟨⟨Z677,Z5802,Z677,Z677⟩,Z2083,(R Z3092 u64 64),(R Z4641 u124 124)⟩,⟨⟨Z1023,Z6817,Z1023,Z1023⟩,Z2270,Z3512,(R Z5027 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5254,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z1701 65),(R (R Z7077 u74 74) u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2586 u18 18),Z3861⟩,⟨⟨(R (R Z436 u74 74) u89 89),(R Z5621 u96 96),(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,⟨Z1853,(R Z7598 u31 31),Z1853,Z1853⟩,(R u63 Z2840 63),(R Z4322 u91 91)⟩,⟨⟨(R u71 Z742 71),Z6716,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u121 Z2128 121),Z3319,(R Z4912 u84 84)⟩,⟨⟨(R Z1097 u18 18),(R Z6858 u104 104),(R Z1097 u18 18),(R Z1097 u18 18)⟩,(R Z2342 u125 125),Z3613,(R Z5068 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5132 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1172 71),Z6879,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u48 Z2406 48),Z3710⟩,⟨⟨(R u7 Z308 7),(R (R Z5433 u91 91) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1758,(R Z7222 u104 104),Z1758,Z1758⟩,Z2652,(R Z3903 u84 84)⟩,⟨⟨(R u92 (R u76 Z589 76) 92),Z5676,(R u92 (R u76 Z589 76) 92),(R u92 (R u76 Z589 76) 92)⟩,⟨(R u102 Z1955 102),Z7705,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u57 Z2933 57),(R Z4453 u96 96)⟩,⟨⟨(R u65 Z849 65),(R Z6759 u104 104),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2213,Z3385,(R Z4958 u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5178 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1361,(R Z6898 u74 74),Z1361,Z1361⟩,(R u48 Z2461 48),Z3775⟩,⟨⟨(R u71 Z329 71),(R (R Z5471 u91 91) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1813,Z7300,Z1813,Z1813⟩,Z2675,(R (R Z4131 u84 84) u91 91)⟩,⟨⟨(R u93 Z644 93),Z5763,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u7 Z1995 7),Z7813,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z2971 57) 62),Z4566⟩,⟨⟨Z940,(R Z6788 u104 104),Z940,Z940⟩,Z2240,Z3446,Z4996⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5237 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1630 u31 31) u64 64),Z6990,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,(R u121 Z2542 121),Z3820⟩,⟨⟨(R u71 Z362 71),(R Z5592 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1829,(R Z7439 u104 104),Z1829,Z1829⟩,(R Z2745 u61 61),Z4206⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z5812 u124 124),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,(R u57 Z2093 57),(R u62 Z3190 62),Z4694⟩,⟨⟨(R u93 Z1051 93),Z6831,(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R (R Z2289 u112 112) u124 124),Z3521,Z5042⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5271,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1720,(R Z7105 u74 74),Z1720,Z1720⟩,(R u82 Z2602 82),Z3866⟩,⟨⟨(R Z462 u12 12),(R Z5628 u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1867 u104 104),(R Z7607 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u120 Z2852 120),(R Z4335 u91 91)⟩,⟨⟨Z758,(R Z6726 u104 104),Z758,Z758⟩,Z2159,Z3326,(R Z4917 u84 84)⟩,⟨⟨(R u82 Z1108 82),Z6862,(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R Z2347 u125 125),Z3618,(R (R Z5092 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5148 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1183,(R Z6884 u74 74),Z1183,Z1183⟩,(R u63 Z2413 63),Z3722⟩,⟨⟨(R u7 Z316 7),(R (R Z5438 u91 91) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1770,(R Z7258 u31 31),Z1770,Z1770⟩,Z2659,Z4082⟩,⟨⟨(R u76 (R Z594 u74 74) 76),(R Z5685 u124 124),(R u76 (R Z594 u74 74) 76),(R u76 (R Z594 u74 74) 76)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z7715,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,(R u57 Z2940 57),(R (R Z4462 u96 96) u124 124)⟩,⟨⟨(R u82 Z897 82),Z6763,(R u82 Z897 82),(R u82 Z897 82)⟩,Z2221,Z3412,(R (R Z4964 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z5185 u84 84) u124 124),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z6912 u104 104),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,(R (R u48 Z2475 48) u64 64),Z3782⟩,⟨⟨(R u71 Z333 71),(R (R Z5479 u91 91) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1817,Z7370,Z1817,Z1817⟩,Z2682,(R Z4151 u84 84)⟩,⟨⟨Z654,Z5775,Z654,Z654⟩,⟨(R u71 Z2018 71),(R Z7825 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3021 57),(R Z4582 u124 124)⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z6807,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,Z2244,Z3458,Z5012⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5242 u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u1 Z1672 1),(R Z7017 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2550 121),Z3825⟩,⟨⟨(R Z386 u104 104),(R Z5608 u96 96),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1833,(R Z7463 u104 104),Z1833,Z1833⟩,(R (R Z2769 u118 118) u125 125),Z4222⟩,⟨⟨(R u7 Z707 7),(R Z5830 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u121 Z2112 121),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z4704 u124 124)⟩,⟨⟨(R u93 Z1058 93),Z6838,(R u93 Z1058 93),(R u93 Z1058 93)⟩,(R Z2316 u61 61),Z3528,(R Z5049 u124 124)⟩⟩,⟨⟨⟨Z268,Z5277,Z268,Z268⟩,⟨Z1741,(R (R Z7147 u74 74) u104 104),Z1741,Z1741⟩,Z2620,Z3875⟩,⟨⟨Z512,(R (R Z5641 u96 96) u124 124),Z512,Z512⟩,⟨Z1871,Z7615,Z1871,Z1871⟩,(R u120 Z2858 120),(R (R Z4362 u91 91) u124 124)⟩,⟨⟨Z772,(R Z6737 u74 74),Z772,Z772⟩,(R Z2183 u122 122),Z3351,Z4925⟩,⟨⟨(R u7 Z1132 7),Z6866,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u62 (R u48 Z2360 48) 62),Z3642,(R (R (R Z5100 u84 84) u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5121 u84 84) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1158 71),Z6872,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u126 Z2384 126),Z3661⟩,⟨⟨(R u102 Z288 102),Z5287,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u102 Z1750 102),(R (R Z7163 u74 74) u104 104),(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2640,Z3880⟩,⟨⟨(R u76 Z526 76),Z5664,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u102 Z1900 102),(R Z7625 u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u120 Z2913 120),(R Z4437 u96 96)⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z6745 u74 74),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,Z2189,Z3359,Z4932⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5159 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1203,(R Z6890 u74 74),Z1203,Z1203⟩,(R Z2449 u112 112),Z3739⟩,⟨⟨(R u71 Z321 71),(R Z5448 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1790,Z7274,Z1790,Z1790⟩,Z2664,Z4102⟩,⟨⟨Z626,(R Z5700 u124 124),Z626,Z626⟩,⟨Z1977,(R (R Z7777 u31 31) u104 104),Z1977,Z1977⟩,(R (R u57 Z2948 57) u61 61),Z4490⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z6776,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,Z2230,Z3424,(R Z4985 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5213 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z6960,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,(R u57 Z2512 57),Z3789⟩,⟨⟨(R u7 Z339 7),(R Z5495 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1822,Z7381,Z1822,Z1822⟩,(R u120 Z2704 120),(R Z4170 u84 84)⟩,⟨⟨Z664,Z5791,Z664,Z664⟩,(R u48 Z2035 48),(R u57 Z3034 57),Z4627⟩,⟨⟨(R (R Z992 u18 18) u28 28),Z6814,(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,(R u48 Z2254 48),Z3506,Z5021⟩⟩,⟨⟨⟨Z194,Z5250,Z194,Z194⟩,⟨(R u65 Z1695 65),(R Z7064 u74 74),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2582 u18 18),Z3858⟩,⟨⟨(R u65 Z424 65),(R (R Z5615 u96 96) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1846,Z7571,Z1846,Z1846⟩,(R (R Z2795 u38 38) u56 56),(R Z4246 u124 124)⟩,⟨⟨(R u7 Z723 7),Z6073,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u121 Z2123 121),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z4908 u84 84) u96 96)⟩,⟨⟨Z1079,(R Z6854 u31 31),Z1079,Z1079⟩,Z2325,Z3572,(R Z5064 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5128 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1167 71),(R Z6876 u104 104),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2401,Z3696⟩,⟨⟨(R u102 Z293 102),(R Z5301 u124 124),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u102 Z1755 102),Z7195,(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2645,Z3884⟩,⟨⟨(R u76 Z579 76),(R Z5670 u124 124),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1911,(R Z7668 u104 104),Z1911,Z1911⟩,(R u120 (R (R Z2927 u104 104) u118 118) 120),(R Z4448 u96 96)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z6756,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,Z2207,Z3378,(R Z4954 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5166 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z6895 u74 74),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R u48 Z2455 48),Z3760⟩,⟨⟨(R u71 Z326 71),(R Z5467 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1797,(R Z7283 u104 104),Z1797,Z1797⟩,Z2669,(R Z4114 u124 124)⟩,⟨⟨(R u93 Z635 93),Z5757,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u7 Z1987 7),Z7801,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z4498⟩,⟨⟨Z926,Z6785,Z926,Z926⟩,Z2237,Z3430,Z4992⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5218 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),Z6975,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,(R u121 Z2535 121),Z3806⟩,⟨⟨(R u7 Z343 7),(R Z5588 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1826,Z7421,Z1826,Z1826⟩,(R Z2740 u61 61),(R Z4193 u91 91)⟩,⟨⟨Z680,Z5803,Z680,Z680⟩,(R u57 Z2086 57),(R (R Z3093 u28 28) u64 64),(R Z4642 u124 124)⟩,⟨⟨(R Z1044 u29 29),Z6822,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u76 Z2272 76),Z3515,Z5030⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5256 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z1703 65),(R Z7078 u74 74),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2589,Z3862⟩,⟨⟨Z447,(R (R Z5623 u96 96) u124 124),Z447,Z447⟩,⟨Z1854,(R Z7602 u31 31),Z1854,Z1854⟩,(R u63 Z2842 63),(R Z4330 u91 91)⟩,⟨⟨(R u71 Z745 71),Z6718,(R u71 Z745 71),(R u71 Z745 71)⟩,Z2136,Z3321,(R Z4913 u84 84)⟩,⟨⟨(R Z1098 u18 18),Z6859,(R Z1098 u18 18),(R Z1098 u18 18)⟩,(R Z2344 u125 125),Z3614,(R (R Z5071 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5133 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1174 71),Z6880,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u63 (R u48 Z2407 48) 63),Z3713⟩,⟨⟨(R u7 Z309 7),(R (R Z5434 u91 91) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1762,Z7225,Z1762,Z1762⟩,Z2655,Z4055⟩,⟨⟨(R u76 Z590 76),(R Z5678 u124 124),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u102 Z1957 102),(R Z7707 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u57 Z2936 57),(R Z4454 u96 96)⟩,⟨⟨(R u65 Z853 65),Z6760,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2216,Z3386,(R Z4960 u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5179 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z6899 u74 74),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,(R u48 Z2463 48),Z3776⟩,⟨⟨(R u71 Z330 71),(R Z5473 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1814,Z7303,Z1814,Z1814⟩,Z2676,(R (R Z4139 u84 84) u96 96)⟩,⟨⟨Z647,Z5764,Z647,Z647⟩,⟨(R u7 Z1996 7),Z7821,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3018,Z4570⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z6790,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,Z2241,Z3449,Z4997⟩⟩,⟨⟨⟨Z141,(R Z5238 u96 96),Z141,Z141⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z7002 u31 31),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,(R u121 Z2544 121),Z3821⟩,⟨⟨(R u71 Z363 71),(R Z5593 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1830,Z7442,Z1830,Z1830⟩,Z2758,Z4207⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z5823,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,(R u57 Z2095 57),(R u62 Z3191 62),Z4695⟩,⟨⟨Z1053,Z6832,Z1053,Z1053⟩,Z2295,Z3524,Z5043⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5272,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1726,(R (R Z7123 u74 74) u104 104),Z1726,Z1726⟩,(R (R Z2607 u118 118) u122 122),Z3868⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z5630 u96 96) u124 124),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1868,Z7612,Z1868,Z1868⟩,(R u120 Z2854 120),(R Z4338 u91 91)⟩,⟨⟨Z761,Z6729,Z761,Z761⟩,Z2162,Z3333,(R (R Z4919 u84 84) u124 124)⟩,⟨⟨(R u82 Z1114 82),Z6863,(R u82 Z1114 82),(R u82 Z1114 82)⟩,Z2348,Z3619,(R (R Z5094 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5149 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1187,(R Z6885 u74 74),Z1187,Z1187⟩,(R u63 Z2417 63),Z3733⟩,⟨⟨(R u7 Z317 7),(R (R Z5439 u91 91) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1773,Z7265,Z1773,Z1773⟩,Z2660,Z4086⟩,⟨⟨Z599,Z5693,Z599,Z599⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z7718 u104 104),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R u57 Z2941 57),(R (R Z4463 u96 96) u124 124)⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z6764,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,Z2223,Z3413,(R Z4979 u96 96)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z5188 u84 84) u124 124),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u93 Z1487 93),Z6925,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R u48 Z2477 48) u64 64),Z3783⟩,⟨⟨Z334,(R Z5482 u91 91),Z334,Z334⟩,⟨Z1818,(R Z7372 u104 104),Z1818,Z1818⟩,Z2686,(R Z4159 u84 84)⟩,⟨⟨Z655,(R Z5777 u124 124),Z655,Z655⟩,⟨(R u71 Z2019 71),Z7827,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3022 57),Z4598⟩,⟨⟨Z976,Z6810,Z976,Z976⟩,Z2245,Z3479,Z5013⟩⟩,⟨⟨⟨Z164,(R Z5243 u96 96),Z164,Z164⟩,⟨Z1680,Z7019,Z1680,Z1680⟩,(R u121 Z2551 121),Z3830⟩,⟨⟨Z387,(R Z5609 u96 96),Z387,Z387⟩,⟨Z1835,(R Z7469 u104 104),Z1835,Z1835⟩,(R (R Z2770 u118 118) u125 125),Z4223⟩,⟨⟨(R u7 Z710 7),(R Z5833 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u121 Z2115 121),(R u126 Z3202 126),(R Z4714 u124 124)⟩,⟨⟨(R u93 Z1064 93),(R Z6849 u31 31),(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R Z2318 u61 61),Z3531,(R Z5052 u124 124)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5279,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u102 Z1743 102),(R (R Z7153 u74 74) u104 104),(R u102 Z1743 102),(R u102 Z1743 102)⟩,Z2623,Z3876⟩,⟨⟨(R Z514 u12 12),(R Z5643 u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1883,Z7616,Z1883,Z1883⟩,Z2863,(R (R Z4363 u91 91) u124 124)⟩,⟨⟨(R u48 Z773 48),(R Z6740 u74 74),(R u48 Z773 48),(R u48 Z773 48)⟩,(R (R Z2185 u74 74) u122 122),Z3352,Z4927⟩,⟨⟨(R u7 Z1135 7),Z6867,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u62 (R u48 Z2364 48) 62),Z3644,(R (R Z5115 u84 84) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20210 ok20210)
