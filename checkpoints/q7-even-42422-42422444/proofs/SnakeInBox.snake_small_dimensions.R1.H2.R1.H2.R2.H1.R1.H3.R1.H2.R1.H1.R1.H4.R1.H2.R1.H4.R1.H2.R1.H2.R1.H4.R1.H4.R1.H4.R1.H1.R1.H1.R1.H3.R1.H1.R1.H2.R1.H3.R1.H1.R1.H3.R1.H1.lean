import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s36554 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424615) (lf 855785095008075808) (lf 90117)) (node (lf 1318945) (lf 981883685282676764) (lf 1318945) (lf 1318945)) (node (lf 141300197744825) (lf 119860458258504) (lf 141300197744825) (lf 141300197744825)) (node (lf 2040039) (lf 8191029985643268849676) (lf 2040039) (lf 2040039))) (node (node (lf 9731907717) (lf 139648446816284) (lf 7305766430581369323562) (lf 9731907717)) (node (lf 12282290339) (lf 15704883244) (lf 12282290339) (lf 12282290339)) (node (lf 126457663250566) (lf 111060070252556) (lf 126457663250566) (lf 126457663250566)) (node (lf 2040053) (lf 6493947549655459119124) (lf 2040053) (lf 2040053))) (node (node (lf 11879456909) (lf 125353654517846) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 119858847727668) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 5460866824533992112136) (lf 16040714439) (lf 16040714439)) (node (lf 3293449) (lf 7453367392674450538516) (lf 3293449) (lf 3293449))) (node (node (lf 18143619768329) (lf 15435874328) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107957911) (lf 136353133035596) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 7305649318299359805448) (lf 1826911) (lf 1826911)) (node (lf 3473717) (lf 7453376400973216923670) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204359) (lf 3449251) (lf 8781559994178788212768) (lf 1204359)) (node (lf 864779649745649808) (lf 8412580074508629049372) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9445602263833815416992) (lf 139652608131148) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1648379043718479918) (lf 7674566187574735667212) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 81000834017453136398098442) (lf 918833289358835764) (lf 7453340386469849055280) (lf 81000834017453136398098442)) (node (lf 1515657) (lf 981901278542725164) (lf 1515657) (lf 1515657)) (node (lf 120410282221763) (lf 1103492969447112726) (lf 120410282221763) (lf 120410282221763)) (node (lf 2040055) (lf 7453205263087864905748) (lf 2040055) (lf 2040055))) (node (node (lf 14161191059) (lf 139653278367755) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 15704965174) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353741) (lf 6051198663690790535176) (lf 132506252353741) (lf 132506252353741)) (node (lf 3293461) (lf 7453178242589612261398) (lf 3293461) (lf 3293461))) (node (node (lf 981871590655615114) (lf 123151745351704) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 9076653869361651826838) (lf 15034171488) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520556818512) (lf 7453250292487068925960) (lf 193520556818512) (lf 193520556818512)) (node (lf 3547567) (lf 828752501724708890) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 85770966892568) (lf 7305793448880598712356) (lf 2483134469)) (node (lf 15235080355) (lf 1026906483659030556) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 17047568470) (lf 1613893) (lf 1613893)) (node (lf 9372026984762366017742) (lf 7453277316283856453644) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 385055) (lf 14227767307) (lf 999906881764573252) (lf 385055)) (node (lf 1417261) (lf 139653681610796) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 114359947362336) (lf 44535388872717) (lf 44535388872717)) (node (lf 140204310257855) (lf 7231871355800711905300) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 83418980840616371656237060) (lf 1035913683047514136) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16174686353) (lf 8486511180285328752694) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 6493929528659879837704) (lf 1744981) (lf 1744981)) (node (lf 3440925) (lf 7453223278585886048278) (lf 3440925) (lf 3440925))) (node (node (lf 103914386186381) (lf 14630436888) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058205) (lf 15705358438) (lf 12685058205) (lf 12685058205)) (node (lf 15772475619) (lf 7231979435594699227144) (lf 15772475619) (lf 15772475619)) (node (lf 3391821) (lf 7453277323980437848090) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1105927) (lf 131950455947288) (lf 7305793449980110340134) (lf 1105927)) (node (lf 11611185285) (lf 7527082324569524437036) (lf 11611185285) (lf 11611185285)) (node (lf 1026932878448541828) (lf 1103463281693196296) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132507191877809) (lf 5903633724897170210836) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1695903) (lf 2080907) (lf 8191264200311683235902) (lf 1695903)) (node (lf 103915460010125) (lf 17047126068) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 13154844740) (lf 6376005711) (lf 6376005711)) (node (lf 9482770504547611443392) (lf 7453277320681902964756) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 47830433718291) (lf 139649519812632) (lf 47830433718291) (lf 47830433718291)) (node (lf 103915996995733) (lf 14227767368) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711950549) (lf 7453178234893030866952) (lf 16711950549) (lf 16711950549)) (node (lf 3260711) (lf 7305703369191469744150) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 1117019159478976536) (lf 4228112411) (lf 4228112411)) (node (lf 1144019871287656622) (lf 8855392024062220468288) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1892455) (lf 7231790286609372577804) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 7453223284083444187168) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3309935) (lf 936849888300892192) (lf 548871)) (node (lf 35736342700049) (lf 9150395794262824747036) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115557171377) (lf 139652204494920) (lf 106115557171377) (lf 106115557171377)) (node (lf 136355549855972) (lf 828747003226963980) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 221195) (lf 918828891043889196) (lf 7453376411968333201450) (lf 221195)) (node (lf 12416508069) (lf 981890283426283564) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453641) (lf 12349243412) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114800375) (lf 7305604288900155785236) (lf 17114800375) (lf 17114800375))) (node (node (lf 14026940553) (lf 17046757462) (lf 14026940553) (lf 14026940553)) (node (lf 11745452199) (lf 1026940573888315444) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412361) (lf 6051162634893771505672) (lf 53331750412361) (lf 53331750412361)) (node (lf 3244301) (lf 7453376399873705295892) (lf 3244301) (lf 3244301))) (node (node (lf 1261025489527668744) (lf 2080792) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 135802102669463) (lf 125358553464916) (lf 135802102669463) (lf 135802102669463)) (node (lf 123710025195727) (lf 6494001586253917896712) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506487) (lf 8191264178321450680342) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335435) (lf 3187075) (lf 7453232293481722200100) (lf 1335435)) (node (lf 1008911880453079184) (lf 1144019868937879580) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5033746499) (lf 139653681872972) (lf 5033746499) (lf 5033746499)) (node (lf 132507192090831) (lf 6272640659568023879692) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 95118293049477) (lf 139650056749067) (lf 8191237171017337569328) (lf 95118293049477)) (node (lf 10994466657705893576714) (lf 1080958476085805100) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 129206509461699) (lf 1103490770692259866) (lf 129206509461699) (lf 129206509461699)) (node (lf 2105589) (lf 6125057704176870785044) (lf 2105589) (lf 2105589))) (node (node (lf 12013756563) (lf 17047568395) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849709) (lf 981890284097372214) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080987069898670284) (lf 7010429355525432049672) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3277079) (lf 6493974572352735019030) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236565) (lf 17046241304) (lf 18143888236565) (lf 18143888236565)) (node (lf 136901614297269) (lf 16644784248) (lf 136901614297269) (lf 136901614297269)) (node (lf 17248821471) (lf 7231916385199915925512) (lf 17248821471) (lf 17248821471)) (node (lf 3227975) (lf 7305658335394219212826) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630814725) (lf 100064618266648) (lf 828755801064947750) (lf 4630814725)) (node (lf 1351717) (lf 8855446047466539712540) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 1035953273251348580) (lf 55531042054213) (lf 55531042054213)) (node (lf 9372026984762097385646) (lf 909828289194442764) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1187979) (lf 1785995) (lf 999907981276201030) (lf 1187979)) (node (lf 26941055082509) (lf 8855256909476329340980) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 114360215797796) (lf 114912724082885) (lf 114912724082885)) (node (lf 1153061708849987774) (lf 8191102047635353419796) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 99516339626117) (lf 139648445939736) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170915) (lf 1144046258962169910) (lf 12148170915) (lf 12148170915)) (node (lf 186922681532436) (lf 7305586267904576503816) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211553) (lf 7231871356900223533078) (lf 3211553) (lf 3211553))) (node (node (lf 103914386137229) (lf 17046355992) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356211743) (lf 16108044400) (lf 35738356211743) (lf 35738356211743)) (node (lf 15772442787) (lf 7305793433487435923464) (lf 15772442787) (lf 15772442787)) (node (lf 3342673) (lf 936849887898239002) (lf 3342673) (lf 3342673)))) (node (node (node (lf 581639) (lf 810733703893778460) (lf 7674737338654227218470) (lf 581639)) (node (lf 15369281669) (lf 9150395803058917769260) (lf 15369281669) (lf 15369281669)) (node (lf 43435608825923) (lf 90169080578056) (lf 43435608825923) (lf 43435608825923)) (node (lf 1153054011731607728) (lf 6493929535256949604372) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1140957193) (lf 1008911876090232843) (lf 8191291226307494019142) (lf 1140957193)) (node (lf 846771849111306380) (lf 1080962874132201524) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731147) (lf 134704134553680) (lf 7449731147) (lf 7449731147)) (node (lf 3227907) (lf 855785094202769428) (lf 3227907) (lf 3227907))) (node (node (lf 84022336846697872777953286) (lf 128654940471320) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103915996881045) (lf 15301640264) (lf 103915996881045) (lf 103915996881045)) (node (lf 2031828) (lf 6125039683181291503624) (lf 2031828) (lf 2031828)) (node (lf 3195179) (lf 891813891356016662) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 139654083772440) (lf 6375858207) (lf 6375858207)) (node (lf 1144019320927797406) (lf 1080969471202082880) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16040911075) (lf 8191020978444014092300) (lf 16040911075) (lf 16040911075)) (node (lf 3473761) (lf 7453232291282698944544) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 286739) (lf 3457393) (lf 7305793446681575456800) (lf 286739)) (node (lf 87046201075363972919820304) (lf 116558702215196) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 141300197695665) (lf 17047568456) (lf 141300197695665) (lf 141300197695665)) (node (lf 129207851638955) (lf 7453178237092054122508) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1269899) (lf 1008900880973791243) (lf 8781559999676346351658) (lf 1269899)) (node (lf 1368201) (lf 139649520042028) (lf 1368201) (lf 1368201)) (node (lf 1477224663142154248) (lf 1103492969312894996) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 17114783927) (lf 8781343814799604269076) (lf 17114783927) (lf 17114783927))) (node (node (lf 7674638256168252833928) (lf 131956026204272) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452263) (lf 1144040761269731380) (lf 16040452263) (lf 16040452263)) (node (lf 62127843418185) (lf 828739306377019400) (lf 62127843418185) (lf 62127843418185)) (node (lf 3162383) (lf 8191264177221939052564) (lf 3162383) (lf 3162383))) (node (node (lf 1270031589472165898) (lf 1026926274868150296) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 105015642742935) (lf 136353669906516) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202833862815) (lf 7305658325498614562824) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277119) (lf 6125039693076896153626) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597603) (lf 9059893259) (lf 7305703376888051138596) (lf 1597603)) (node (lf 2885984291) (lf 1026906483658915868) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 8855464092651374805076) (lf 14161584323) (lf 14161584323)) (node (lf 140203907735727) (lf 7453232280287582666764) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 6346382602072256233604) (lf 1035927978913873974) (lf 7674755358550294872112) (lf 6346382602072256233604)) (node (lf 129204361732267) (lf 1026940573351444524) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634004080183119200394) (lf 96767761055776) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 141304358953199) (lf 7305649324896429572116) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 29138736029715) (lf 10469212184) (lf 29138736029715) (lf 29138736029715)) (node (lf 12953460909) (lf 1080963973643829302) (lf 12953460909) (lf 12953460909)) (node (lf 1080987069898670224) (lf 7674512142180183867400) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3490073) (lf 7674566193072293806102) (lf 3490073) (lf 3490073))) (node (node (lf 1279039888305635340) (lf 1080976068271767576) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953526453) (lf 15705309280) (lf 12953526453) (lf 12953526453)) (node (lf 15101206689) (lf 8191147077034557440008) (lf 15101206689) (lf 15101206689)) (node (lf 3424585) (lf 7010528444612839030810) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221568645) (lf 105562176487448) (lf 855785095410728998) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 8855464061865049227292) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311491) (lf 139654621511800) (lf 125907840311491) (lf 125907840311491)) (node (lf 202317723713616) (lf 7305766414088694906892) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1695889) (lf 1916939) (lf 1071967774337515594) (lf 1695889)) (node (lf 103915728511147) (lf 112162266251316) (lf 103915728511147) (lf 103915728511147)) (node (lf 114362968260804) (lf 12349423658) (lf 114362968260804) (lf 114362968260804)) (node (lf 17249067249) (lf 7231889370199221420052) (lf 17249067249) (lf 17249067249))) (node (node (lf 810733704834072708) (lf 954857684640038936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 819754100241744018) (lf 12885606464) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 117112149942421) (lf 8781325793804024987656) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326241) (lf 8191102048734865047574) (lf 3326241) (lf 3326241))) (node (node (lf 846763051944411276) (lf 1026943867054456856) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691372719) (lf 17047617648) (lf 106115691372719) (lf 106115691372719)) (node (lf 23891583012) (lf 8191291192222633558024) (lf 23891583012) (lf 23891583012)) (node (lf 3473749) (lf 7305793443383040573466) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1630343) (lf 10470121500) (lf 828759099868315690) (lf 1630343)) (node (lf 8412526040113556504708) (lf 8855256905078282829868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630151028807) (lf 12349145096) (lf 56630151028807) (lf 56630151028807)) (node (lf 2007219) (lf 7305586274501646270484) (lf 2007219) (lf 2007219))) (node (node (lf 2214731785) (lf 17046757448) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 8412634130898297126964) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 1103490773510832196) (lf 14027448523) (lf 14027448523)) (node (lf 3350935) (lf 936849887495585812) (lf 3350935) (lf 3350935))) (node (node (lf 100615985488019) (lf 12885426200) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857884217955877012) (lf 16643981384) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245066907) (lf 7305631303900850290696) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391789) (lf 1071957876451164182) (lf 3391789) (lf 3391789))) (node (node (lf 14966595743) (lf 7822194192156302082076) (lf 14966595743) (lf 14966595743)) (node (lf 175926223028256) (lf 8412724209487914467392) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040911015) (lf 6124994649384040972300) (lf 16040911015) (lf 16040911015)) (node (lf 3375461) (lf 7305676353091263610912) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 7674737335355692335136) (lf 1138821)) (node (lf 123708011454623) (lf 15704752156) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933595545776) (lf 1144030867275546700) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 129207784521898) (lf 7010483400919983849484) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 42334217805837) (lf 1116987274648551468) (lf 936849889374634032) (lf 42334217805837)) (node (lf 1515685) (lf 8486421102795223040044) (lf 1515685) (lf 1515685)) (node (lf 1486230763019452426) (lf 12349259798) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 3080313) (lf 828750302298767380) (lf 3080313) (lf 3080313))) (node (node (lf 1812127763) (lf 1117015861950873696) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446957) (lf 12214403126) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901350691461298487312) (lf 8190984947447971807240) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3293455) (lf 6272586621870053474326) (lf 3293455) (lf 3293455))) (node (node (lf 120407060603027) (lf 139650862153752) (lf 120407060603027) (lf 120407060603027)) (node (lf 7010591510958326464662) (lf 15435874390) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1144037465621381278) (lf 6494019600652427411464) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3440961) (lf 7231844337501482516506) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 9060401163) (lf 909828290805055524) (lf 1409359877)) (node (lf 12013838499) (lf 8412670146501176623132) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 131956025983062) (lf 15235342531) (lf 15235342531)) (node (lf 140203773485263) (lf 7453250294686092181516) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7527046286980775231620) (lf 1105992) (lf 1071961177267748926) (lf 7527046286980775231620)) (node (lf 8633859947400709554314) (lf 8855464070661142249516) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 1103490771094913056) (lf 1679437) (lf 1679437)) (node (lf 141304358887615) (lf 6272640663966070390804) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 46732801155093) (lf 954848888546885656) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607917) (lf 1035947773277290550) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916691) (lf 5903633718300100444168) (lf 14295916691) (lf 14295916691)) (node (lf 3244315) (lf 6493992586751244533782) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397517) (lf 128657088217112) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559221) (lf 15705342052) (lf 12953559221) (lf 12953559221)) (node (lf 15504023779) (lf 909828288926007304) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 8191120065332397817882) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074183301) (lf 9060401176) (lf 936849888703545382) (lf 11074183301)) (node (lf 15369281699) (lf 139653681479708) (lf 15369281699) (lf 15369281699)) (node (lf 125907840311429) (lf 139653682085990) (lf 125907840311429) (lf 125907840311429)) (node (lf 202317723467824) (lf 7674755338759085572108) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1302663) (lf 16643981323) (lf 7674728344649111994430) (lf 1302663)) (node (lf 103915460059277) (lf 125356405981236) (lf 103915460059277) (lf 103915460059277)) (node (lf 114362968211596) (lf 111062486171696) (lf 114362968211596) (lf 114362968211596)) (node (lf 17249018049) (lf 828759098391920660) (lf 17249018049) (lf 17249018049))) (node (node (lf 7822230220957683957892) (lf 1035922479140667416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 169328347742228) (lf 15705047104) (lf 169328347742228) (lf 169328347742228)) (node (lf 188022797295686) (lf 828747002958528520) (lf 188022797295686) (lf 188022797295686)) (node (lf 3309861) (lf 7305676347593705472022) (lf 3309861) (lf 3309861))) (node (node (lf 2214846487) (lf 1035953265466703896) (lf 2214846487) (lf 2214846487)) (node (lf 140200686117023) (lf 8412634137495366893632) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369789605) (lf 6124985642184786214924) (lf 15369789605) (lf 15369789605)) (node (lf 3424599) (lf 7674755346455666966554) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9739988966106397196292) (lf 85771235803164) (lf 909828291207708714) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 116559775957036) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768159698950) (lf 1103503963624030216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859795) (lf 8781325800401094754324) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 1080976069815566412) (lf 5436088337) (lf 5436088337)) (node (lf 4228243499) (lf 981901279079596084) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 114362497499206) (lf 13893198023) (lf 13893198023)) (node (lf 3178761) (lf 7453340371076686266388) (lf 3178761) (lf 3178761))) (node (node (lf 100066162565254) (lf 704536) (lf 100066162565254) (lf 100066162565254)) (node (lf 170428463505446) (lf 123158993305676) (lf 170428463505446) (lf 170428463505446)) (node (lf 122060489244826) (lf 6272631650169745866760) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260721) (lf 7305793441184017317910) (lf 3260721) (lf 3260721))) (node (node (lf 12819095703) (lf 9150359765465805717532) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421873) (lf 1053967670015983680) (lf 106115691421873) (lf 106115691421873)) (node (lf 16175128805) (lf 7231799293808627335180) (lf 16175128805) (lf 16175128805)) (node (lf 3506533) (lf 7305703374689027883040) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 882806692772347936) (lf 155653)) (node (lf 35736342732825) (lf 8412526031313100505116) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691323553) (lf 1080976068271767624) (lf 106115691323553) (lf 106115691323553)) (node (lf 1974501) (lf 8781325796003048243212) (lf 1974501) (lf 1974501))) (node (node (lf 79174032212100) (lf 139648446849052) (lf 7453340383171314171946) (lf 79174032212100)) (node (lf 12282355879) (lf 136350985551916) (lf 12282355879) (lf 12282355879)) (node (lf 1035941177349128326) (lf 82473304375316) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007269) (lf 828747003763834900) (lf 2007269) (lf 2007269))) (node (node (lf 14026940557) (lf 126452897726550) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 1080962874132316212) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 5534653800828964536328) (lf 16040845519) (lf 16040845519)) (node (lf 3326217) (lf 7674728321559367811092) (lf 3326217) (lf 3326217))) (node (node (lf 18143619751945) (lf 1916952) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015777091751) (lf 17047322700) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913153249393488019486) (lf 7674584199774221926408) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3506485) (lf 7674737329858134196246) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335431) (lf 3473785) (lf 8191291205416773091360) (lf 1335431)) (node (lf 1008894837821505680) (lf 1053947876390469660) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1597507) (lf 8855446073854818779212) (lf 1597507) (lf 1597507)) (node (lf 13503521126143398363182) (lf 8191075021639542636556) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 95118293082253) (lf 954862082686615563) (lf 7305793455477668479024) (lf 95118293082253)) (node (lf 828759099600830600) (lf 8412670155297269645356) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129206375243971) (lf 111060741341206) (lf 129206375243971) (lf 129206375243971)) (node (lf 2105593) (lf 7674566191972782178324) (lf 2105593) (lf 2105593))) (node (node (lf 10403111059) (lf 139653278687332) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 131953610063926) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709085556881) (lf 6124985639985762959368) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162391) (lf 7674539171474529533974) (lf 3162391) (lf 3162391))) (node (node (lf 981870491076804746) (lf 125351037042712) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 9076653868811560468630) (lf 15302606948) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556818464) (lf 7674611221371986198536) (lf 193520556818464) (lf 193520556818464)) (node (lf 3391811) (lf 7305649328194964455450) (lf 3391811) (lf 3391811)))) (node (node (node (lf 4630618117) (lf 85763786211339) (lf 7674728330355460833316) (lf 4630618117)) (node (lf 12013887651) (lf 139648446414876) (lf 12013887651) (lf 12013887651)) (node (lf 42336097181763) (lf 1117024657037197398) (lf 42336097181763) (lf 42336097181763)) (node (lf 9372026984762366017710) (lf 8781442889593360089100) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 647199) (lf 14228217940) (lf 1071964475802632260) (lf 647199)) (node (lf 26941055131685) (lf 1144046258291081260) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920104516) (lf 130852622024736) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 140203773386943) (lf 7305658332095684329492) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 99516339626131) (lf 128653329661976) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607889) (lf 8855464076158700388406) (lf 132504104607889) (lf 132504104607889)) (node (lf 22817710148) (lf 828744803935240200) (lf 22817710148) (lf 22817710148)) (node (lf 3490077) (lf 7674584207470803320854) (lf 3490077) (lf 3490077))) (node (node (lf 88521223348365) (lf 125351037157400) (lf 88521223348365) (lf 88521223348365)) (node (lf 12684992669) (lf 131956831289446) (lf 12684992669) (lf 12684992669)) (node (lf 15504007363) (lf 7305766411889671651336) (lf 15504007363) (lf 15504007363)) (node (lf 3490125) (lf 855785094605422618) (lf 3490125) (lf 3490125)))) (node (node (node (lf 73735) (lf 136348502523928) (lf 7674728331454972461094) (lf 73735)) (node (lf 15369347237) (lf 7822230229749414133804) (lf 15369347237) (lf 15369347237)) (node (lf 1026937276495052932) (lf 81372987424776) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17248952529) (lf 6051207677487115059220) (lf 17248952529) (lf 17248952529))) (node (node (lf 1695919) (lf 918839886160166976) (lf 7453376426261984362564) (lf 1695919)) (node (lf 846773498580123812) (lf 981890283963154484) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449747535) (lf 134703463465030) (lf 7449747535) (lf 7449747535)) (node (lf 3162371) (lf 7674638249566820237332) (lf 3162371) (lf 3162371))) (node (node (lf 30238650343447) (lf 12080021528) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517816152213) (lf 704584) (lf 99517816152213) (lf 99517816152213)) (node (lf 16644833492) (lf 7674539163777948139528) (lf 16644833492) (lf 16644833492)) (node (lf 3309863) (lf 7453277321781414592534) (lf 3309863) (lf 3309863))) (node (node (lf 6375596059) (lf 139653412601880) (lf 6375596059) (lf 6375596059)) (node (lf 1144019871287656606) (lf 1144030866470240320) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 61029808136231) (lf 7305577262904345001996) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342687) (lf 7674584212968361459744) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 155659) (lf 3342703) (lf 999900283084193824) (lf 155659)) (node (lf 53330676293657) (lf 105563585773596) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557171361) (lf 125358956118088) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407411962059) (lf 7010456379322219577356) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 352267) (lf 94567060389932) (lf 7674737340853250474026) (lf 352267)) (node (lf 1368229) (lf 9150449846254446313516) (lf 1368229) (lf 1368229)) (node (lf 44535120437257) (lf 1103489670777962516) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712130791) (lf 7453178241490100633620) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879587985) (lf 123159933182048) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 1080983769416859700) (lf 12819226795) (lf 12819226795)) (node (lf 62127843434569) (lf 6124949611188743929864) (lf 62127843434569) (lf 62127843434569)) (node (lf 3260685) (lf 7674737328758622568468) (lf 3260685) (lf 3260685))) (node (node (lf 1269787) (lf 918839882200645656) (lf 1269787) (lf 1269787)) (node (lf 105015642841255) (lf 126458065109076) (lf 105015642841255) (lf 105015642841255)) (node (lf 140202833862875) (lf 828753600028393480) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522871) (lf 8781559988681230073878) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3219847) (lf 828755800930730020) (lf 1597579)) (node (lf 1008911880453062800) (lf 954848888547246108) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1450199766641705027) (lf 139652204511316) (lf 1450199766641705027) (lf 1450199766641705027)) (node (lf 132507192090799) (lf 6494001588452941152268) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112710479093893) (lf 12214951990) (lf 7453376415266868084784) (lf 112710479093893)) (node (lf 10994466657705893576714) (lf 1116987273641639980) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 129207314800843) (lf 1103492969715548186) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105533) (lf 6272631656766815633428) (lf 2105533) (lf 2105533))) (node (node (lf 14161240211) (lf 139654620708875) (lf 14161240211) (lf 14161240211)) (node (lf 12953460911) (lf 8486367065097252634678) (lf 12953460911) (lf 12953460911)) (node (lf 1008921229322190992) (lf 7231790284410349322248) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293463) (lf 828750302432985110) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236557) (lf 954875276826345496) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526455) (lf 2080986) (lf 12953526455) (lf 12953526455)) (node (lf 15101321377) (lf 7305703361494888349704) (lf 15101321377) (lf 15101321377)) (node (lf 3293511) (lf 7453232287984164061210) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9463472261) (lf 1105944) (lf 7453250308979743342630) (lf 9463472261)) (node (lf 29140078338083) (lf 9150593952646429409308) (lf 29140078338083) (lf 29140078338083)) (node (lf 55531042086981) (lf 139653279334500) (lf 55531042086981) (lf 55531042086981)) (node (lf 9372022478413690945710) (lf 936849886958714892) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1187975) (lf 15033524320) (lf 1071965575314260038) (lf 1187975)) (node (lf 1351106279510458404) (lf 1144014372990271540) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724082829) (lf 12349390886) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153061708313116862) (lf 8781397857995132813332) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 117108525670533) (lf 810742494416699416) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170899) (lf 12885491776) (lf 12148170899) (lf 12148170899)) (node (lf 186922681532436) (lf 7453160220494521352200) (lf 186922681532436) (lf 186922681532436)) (node (lf 3244321) (lf 7305658333195195957270) (lf 3244321) (lf 3244321))) (node (node (lf 720662262378037388) (lf 125358956118040) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11732417495893667069982) (lf 16644915320) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 8634112179769926238370) (lf 8191237149027105013768) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375445) (lf 999900282681540634) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122439) (lf 810733698323546123) (lf 8191246172719034187814) (lf 1122439)) (node (lf 125906229502117) (lf 1144013272941756460) (lf 125906229502117) (lf 125906229502117)) (node (lf 47833655337027) (lf 1103473177297993736) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023669) (lf 828744804740546580) (lf 2023669) (lf 2023669))) (node (node (lf 2214731789) (lf 1026926277485690944) (lf 2214731789) (lf 2214731789)) (node (lf 846773498580074636) (lf 139650056912948) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989319) (lf 13960151120) (lf 6375989319) (lf 6375989319)) (node (lf 3285391) (lf 882806691967041556) (lf 3285391) (lf 3285391))) (node (node (lf 84023517438318590189256710) (lf 1116991671687872536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759972) (lf 15435874376) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2031840) (lf 6493974564656153624584) (lf 2031840) (lf 2031840)) (node (lf 3244331) (lf 909828289865531414) (lf 3244331) (lf 3244331))) (node (node (lf 10805829787) (lf 6641602571436743295004) (lf 10805829787) (lf 10805829787)) (node (lf 1581121) (lf 1116998268757917760) (lf 1581121) (lf 1581121)) (node (lf 15504007335) (lf 8781316788803793485836) (lf 15504007335) (lf 15504007335)) (node (lf 3490145) (lf 7674593220167616217120) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 7674728328156437577760) (lf 548883)) (node (lf 87046201075363972919787536) (lf 14631010332) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 141300197695649) (lf 981901280690208844) (lf 141300197695649) (lf 141300197695649)) (node (lf 130857656139978) (lf 7674539165976971395084) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1400971) (lf 1026915279751708683) (lf 882806693846089776) (lf 1400971)) (node (lf 12416589989) (lf 918828887755554860) (lf 12416589989) (lf 12416589989)) (node (lf 1477224663142137864) (lf 114359142055956) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16577781943) (lf 6051252713483388846100) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 136354072682616) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 1144046258827952180) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192781) (lf 7231754255613330292744) (lf 62128917192781) (lf 62128917192781)) (node (lf 3211535) (lf 8781559987581718446100) (lf 3211535) (lf 3211535))) (node (node (lf 1270030489893355530) (lf 1035933474257109016) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 135802505322663) (lf 17047388244) (lf 135802505322663) (lf 135802505322663)) (node (lf 140202699612367) (lf 7453232278088559411208) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309887) (lf 6272613645666841002010) (lf 3309887) (lf 3309887)))) (node (node (node (lf 7158066364012550996100) (lf 100064618266635) (lf 7453277329477995986980) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 139648446300188) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 1144046260975435860) (lf 15235326147) (lf 15235326147)) (node (lf 140203773485287) (lf 7674593209172499939340) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7526974222789667537028) (lf 1080963975187660854) (lf 8191291214212866113584) (lf 7526974222789667537028)) (node (lf 129204227498147) (lf 128657491591212) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478226456714) (lf 134702523744288) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 141304358953183) (lf 7453223277486374420500) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 29139004465171) (lf 864776894657298456) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686289) (lf 1080963973643943990) (lf 11879686289) (lf 11879686289)) (node (lf 1080987069898653840) (lf 8191020976244990836744) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3522841) (lf 8191075027137100775446) (lf 3522841) (lf 3522841))) (node (node (lf 1279038238836817932) (lf 1117004865827602456) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16711622837) (lf 131956428636256) (lf 16711622837) (lf 16711622837)) (node (lf 17248821409) (lf 855785093397463048) (lf 17248821409) (lf 17248821409)) (node (lf 3457353) (lf 7305676349792728727578) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10000375941) (lf 9060286488) (lf 882806693175001126) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 1144039660147474460) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377182403) (lf 1144040764490956900) (lf 125908377182403) (lf 125908377182403)) (node (lf 202317723713584) (lf 7453340366678639755276) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1302667) (lf 1917067) (lf 1071971072872398928) (lf 1302667)) (node (lf 97318390292621) (lf 116560312827956) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 1103492970789290026) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17249067233) (lf 7305676346494193844244) (lf 17249067233) (lf 17249067233))) (node (node (lf 954848892909928580) (lf 94563771711512) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1482805) (lf 14631305280) (lf 1482805) (lf 1482805)) (node (lf 14295802005) (lf 5903651732698609958920) (lf 14295802005) (lf 14295802005)) (node (lf 3178789) (lf 6494019608349008805910) (lf 3178789) (lf 3178789))) (node (node (lf 846764701413179532) (lf 1080987063388209176) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691372703) (lf 17047683192) (lf 106115691372703) (lf 106115691372703)) (node (lf 195719848296484) (lf 5534689831825006821388) (lf 195719848296484) (lf 195719848296484)) (node (lf 3490133) (lf 7453367395972985421850) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122313) (lf 918820094950866972) (lf 7453277332776530870314) (lf 1122313)) (node (lf 1368103) (lf 9150404810258172526636) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 108860778528776) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023651) (lf 7453160227091591118868) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 112159246434380) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 8486421107193269551156) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 108864805060676) (lf 14027448519) (lf 14027448519)) (node (lf 3482023) (lf 999900282278887444) (lf 3482023) (lf 3482023))) (node (node (lf 819742003734659206) (lf 589848) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9002857885867424645268) (lf 2080840) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610245001371) (lf 7453205256490795139080) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178801) (lf 7305766419586253045782) (lf 3178801) (lf 3178801))) (node (node (lf 10671579287) (lf 981879287236100124) (lf 10671579287) (lf 10671579287)) (node (lf 1441187619047604256) (lf 9150593972437638709312) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16577781959) (lf 6272568601973985820684) (lf 16577781959) (lf 16577781959)) (node (lf 3391845) (lf 7453250305681208459296) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 8191246169420499304480) (lf 1204357)) (node (lf 123705863938193) (lf 131951865233436) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602264933595545760) (lf 1026940575498928204) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1071985919098699946) (lf 7231844329804901122060) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 80999653353768227677749252) (lf 12080021515) (lf 999900284157935664) (lf 80999653353768227677749252)) (node (lf 1351817) (lf 8855355984270085161004) (lf 1351817) (lf 1351817)) (node (lf 113813212455107) (lf 1103489670912180246) (lf 113813212455107) (lf 113813212455107)) (node (lf 3080313) (lf 7010483405318030360596) (lf 3080313) (lf 3080313))) (node (node (lf 10134659219) (lf 1035953267949748324) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672337) (lf 112162400469046) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085573325) (lf 5534689829625983565832) (lf 123709085573325) (lf 123709085573325)) (node (lf 3326223) (lf 828747003898052630) (lf 3326223) (lf 3326223))) (node (node (lf 120407194820755) (lf 112155286896664) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653869361651925158) (lf 1917014) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1144036915530023070) (lf 828755799051681800) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3473729) (lf 7305631313796454940698) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483101701) (lf 123154362793995) (lf 936849888569327652) (lf 2483101701)) (node (lf 15235063971) (lf 1053958871506911260) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 1080987063388209238) (lf 14161633475) (lf 14161633475)) (node (lf 140203773485231) (lf 828759097855049740) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 139275) (lf 589835) (lf 891820490707484740) (lf 139275)) (node (lf 1053937981860438154) (lf 9150611975841031946284) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 44535388921925) (lf 108862389141536) (lf 44535388921925) (lf 44535388921925)) (node (lf 141304358756543) (lf 6494001592850987663380) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 46732801187861) (lf 85767678558232) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833297) (lf 128657491673142) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 6051207670890045292552) (lf 14698569923) (lf 14698569923)) (node (lf 3277083) (lf 828752501456273430) (lf 3277083) (lf 3277083))) (node (node (lf 103914654638235) (lf 1080980466318344216) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953559213) (lf 131956697071716) (lf 12953559213) (lf 12953559213)) (node (lf 15772459235) (lf 936849886690279432) (lf 15772459235) (lf 15772459235)) (node (lf 3244363) (lf 8781415875692177211418) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221666949) (lf 123154362794008) (lf 999900283486847014) (lf 13221666949)) (node (lf 125905692565667) (lf 1144046257217339420) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182341) (lf 139654084771952) (lf 125908377182341) (lf 125908377182341)) (node (lf 17248952559) (lf 8191264172823892541452) (lf 17248952559) (lf 17248952559))) (node (node (lf 1433735) (lf 16644137080) (lf 7453376422963449479230) (lf 1433735)) (node (lf 103915728511141) (lf 15704948788) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 134702926594110) (lf 1695823) (lf 1695823)) (node (lf 17248952545) (lf 7010555462912068419604) (lf 17248952545) (lf 17248952545))) (node (node (lf 954862087519248516) (lf 128654403534872) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 103916265447603) (lf 136352327729216) (lf 103916265447603) (lf 103916265447603)) (node (lf 188022797295638) (lf 7010456377123196321800) (lf 188022797295638) (lf 188022797295638)) (node (lf 3162407) (lf 7453250300183650320406) (lf 3162407) (lf 3162407))) (node (node (lf 4228128799) (lf 1080989262411497496) (lf 4228128799) (lf 4228128799)) (node (lf 140200551833775) (lf 9150503900445091135552) (lf 140200551833775) (lf 140200551833775)) (node (lf 125909316706469) (lf 6493920523659648335884) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490135) (lf 8191264180520473935898) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205138888510980100) (lf 1008892087498440732) (lf 936849888971980842) (lf 9740205138888510980100)) (node (lf 10847144907794593103878) (lf 14631141420) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113263053914246) (lf 81373255860236) (lf 113263053914246) (lf 113263053914246)) (node (lf 1859763) (lf 6051225691885624573972) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 1080980466318344203) (lf 5436219409) (lf 5436219409)) (node (lf 7449468971) (lf 8412670159695316156468) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 1103503967784779846) (lf 14966972619) (lf 14966972619)) (node (lf 3211529) (lf 7674701299961603538964) (lf 3211529) (lf 3211529))) (node (node (lf 819742003734659206) (lf 1785880) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 170428463505430) (lf 125358016593996) (lf 170428463505430) (lf 170428463505430)) (node (lf 122060489179290) (lf 6493992579054663139336) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309873) (lf 7674728322658879438870) (lf 3309873) (lf 3309873))) (node (node (lf 14966579351) (lf 1144008873821437980) (lf 14966579351) (lf 14966579351)) (node (lf 106115691421857) (lf 8855464081656258527296) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892581) (lf 7305586270103599759372) (lf 1892581) (lf 1892581)) (node (lf 3539301) (lf 7453277327278972731424) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 286725) (lf 3162479) (lf 891813892027105312) (lf 286725)) (node (lf 53328528777241) (lf 1053941279320604700) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197744817) (lf 139651667558472) (lf 141300197744817) (lf 141300197744817)) (node (lf 2040037) (lf 6272586616372495335436) (lf 2040037) (lf 2040037))) (node (node (lf 1138699) (lf 11543085067) (lf 8781505956480817807402) (lf 1138699)) (node (lf 15503646887) (lf 17047060524) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453701) (lf 84672327663636) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007253) (lf 7010456383720266088468) (lf 2007253) (lf 2007253))) (node (node (lf 10805715081) (lf 131950455947350) (lf 10805715081) (lf 10805715081)) (node (lf 12819243183) (lf 139650057027636) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 5682227753418909384712) (lf 1712209) (lf 1712209)) (node (lf 3178765) (lf 8191237155624174780436) (lf 3178765) (lf 3178765))) (node (node (lf 1261025489527685140) (lf 16107044888) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 105015777091735) (lf 14631469140) (lf 105015777091735) (lf 105015777091735)) (node (lf 1576312652513787934) (lf 8191093033839028895752) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3522869) (lf 8191246163922941165590) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597575) (lf 3506553) (lf 828753601907441700) (lf 1597575)) (node (lf 1008911880453079196) (lf 8855301932278463594524) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4765294659) (lf 8855464088253328293964) (lf 4765294659) (lf 4765294659)) (node (lf 132507192090855) (lf 828752500785184780) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 112710479126669) (lf 119858847449099) (lf 7453367408067613327408) (lf 112710479126669)) (node (lf 1400875) (lf 1053958872580653100) (lf 1400875) (lf 1400875)) (node (lf 129207314784459) (lf 114359276273686) (lf 129207314784459) (lf 129207314784459)) (node (lf 17249018041) (lf 8191075026037589147668) (lf 17249018041) (lf 17249018041))) (node (node (lf 12013723795) (lf 1080990363466727526) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 17047142454) (lf 11879702701) (lf 11879702701)) (node (lf 132505178579089) (lf 6493920521460625080328) (lf 132505178579089) (lf 132505178579089)) (node (lf 3211543) (lf 6051252714582900473878) (lf 3211543) (lf 3211543))) (node (node (lf 981871590588432522) (lf 131948912115736) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115288719541) (lf 1917146) (lf 106115288719541) (lf 106115288719541)) (node (lf 193520556703776) (lf 8191120055436793167880) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195205) (lf 7453223280784909303834) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 85771235328024) (lf 7674737337554715590692) (lf 2483200005)) (node (lf 15235113123) (lf 1026940572277702684) (lf 15235113123) (lf 15235113123)) (node (lf 46734412161093) (lf 139654083772502) (lf 46734412161093) (lf 46734412161093)) (node (lf 8855513644349823500462) (lf 882806691430170636) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 647215) (lf 1138774) (lf 909835988728627270) (lf 647215)) (node (lf 26941055131661) (lf 1144050656337657900) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920104460) (lf 108862657576996) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1153061708850118878) (lf 7453232284685629177876) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 117108525670547) (lf 1080949679992307736) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855301943827497320592) (lf 8855473083357955145782) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 22817710100) (lf 7010438362724686807048) (lf 22817710100) (lf 22817710100)) (node (lf 3522845) (lf 8191093041535610290198) (lf 3522845) (lf 3522845))) (node (node (lf 103914654638229) (lf 131948912230424) (lf 103914654638229) (lf 103914654638229)) (node (lf 864795044384964764) (lf 136354877866086) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15504007331) (lf 7453340364479616499720) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 891813891624452122) (lf 3178833) (lf 3178833)))) (node (node (node (lf 188423) (lf 17046757400) (lf 8191237165519779430438) (lf 188423)) (node (lf 12148056197) (lf 981883686356418604) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172895966150788) (lf 1103464381204840456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17248952497) (lf 6124994653782087483412) (lf 17248952497) (lf 17248952497))) (node (node (lf 7600842271574581133446) (lf 105562176667712) (lf 8191246189211708604484) (lf 7600842271574581133446)) (node (lf 792728653582860428) (lf 1144019870548492340) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 13289062470) (lf 5302214727) (lf 5302214727)) (node (lf 3195139) (lf 8191147083631627206676) (lf 3195139) (lf 3195139))) (node (node (lf 47830836387863) (lf 98960878764056) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916265447573) (lf 1785928) (lf 103916265447573) (lf 103916265447573)) (node (lf 1835220) (lf 8191047997842755108872) (lf 1835220) (lf 1835220)) (node (lf 3326247) (lf 7674638250666331865110) (lf 3326247) (lf 3326247))) (node (node (lf 4228112407) (lf 17047568408) (lf 4228112407) (lf 4228112407)) (node (lf 1144019871287591070) (lf 119859653034048) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 196819964190790) (lf 7453151215494289850380) (lf 196819964190790) (lf 196819964190790)) (node (lf 3408225) (lf 7231871362397781671968) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286731) (lf 3408241) (lf 1071957877122252832) (lf 286731)) (node (lf 87045020344130017658339344) (lf 10469572636) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115557105825) (lf 131956025983048) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407411962027) (lf 7231817308207136849932) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 614411) (lf 119858311290924) (lf 7674755355251759988778) (lf 614411)) (node (lf 1450151) (lf 918828887084433452) (lf 1450151) (lf 1450151)) (node (lf 1477224663142154308) (lf 1103490770289606676) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16712130743) (lf 7674539170375017906196) (lf 16712130743) (lf 16712130743))) (node (node (lf 14027071633) (lf 125358956118027) (lf 14027071633) (lf 14027071633)) (node (lf 16040452267) (lf 139652607934516) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192783) (lf 6272523563778688778248) (lf 62128917192783) (lf 62128917192783)) (node (lf 3293453) (lf 8191246162823429537812) (lf 3293453) (lf 3293453))) (node (node (lf 10404098780955983101962) (lf 954868679756480536) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015642841239) (lf 15705210964) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195679) (lf 7010510420318724866056) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211583) (lf 8191291199919214952470) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1335443) (lf 3416479) (lf 7453250307880231714852) (lf 1335443)) (node (lf 1335331) (lf 85767678918684) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 1080983771564343380) (lf 13356277955) (lf 13356277955)) (node (lf 140203907735783) (lf 828753600296828940) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112711552835717) (lf 100064618414134) (lf 7674737344151785357360) (lf 112711552835717)) (node (lf 1342097980676988938) (lf 139649520156716) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 129207314768067) (lf 111061009776666) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007229) (lf 6493992585651732906004) (lf 2007229) (lf 2007229))) (node (node (lf 7748434236364146507923) (lf 774704900767711256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686383) (lf 9150449851752004452406) (lf 16174686383) (lf 16174686383)) (node (lf 1080978823360118928) (lf 7305577260705321746440) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3326231) (lf 7231844335302459260950) (lf 3326231) (lf 3326231))) (node (node (lf 15944730714125) (lf 1008918473160097816) (lf 15944730714125) (lf 15944730714125)) (node (lf 136902151184567) (lf 125359358771296) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025113761) (lf 7453277314084833198088) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342663) (lf 6494019610548032061466) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000343173) (lf 196619) (lf 7305703377987562766374) (lf 10000343173)) (node (lf 55528894341157) (lf 1144037461124186140) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943859833552900) (lf 17047568602) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1974385) (lf 999900281742016524) (lf 1974385) (lf 1974385))) (node (node (lf 1302673) (lf 15301640203) (lf 936859785516154954) (lf 1302673)) (node (lf 1351106279510458380) (lf 105565196386356) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 112713566560397) (lf 1103490771497566246) (lf 112713566560397) (lf 112713566560397)) (node (lf 1148553160883421374) (lf 6494019607249497178132) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 117110136348821) (lf 11543085080) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388643) (lf 112163071557696) (lf 12282388643) (lf 12282388643)) (node (lf 14295916741) (lf 7674521149379438624776) (lf 14295916741) (lf 14295916741)) (node (lf 3277089) (lf 7453232285785140805654) (lf 3277089) (lf 3277089))) (node (node (lf 846764701413228692) (lf 131956025983000) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1432179870104141854) (lf 2081002) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 1876069) (lf 7674737322161552801800) (lf 1876069) (lf 1876069)) (node (lf 3391829) (lf 1071957876719599642) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1237127) (lf 810733704162213916) (lf 8781541983078813581350) (lf 1237127)) (node (lf 125905692565637) (lf 7527091331768779194412) (lf 125905692565637) (lf 125905692565637)) (node (lf 56629748359235) (lf 1103478674856214536) (lf 56629748359235) (lf 56629748359235)) (node (lf 2007267) (lf 7010438369321756573716) (lf 2007267) (lf 2007267))) (node (node (lf 3288473613) (lf 128655745875979) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 918833285802065972) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 134706147819630) (lf 7449731143) (lf 7449731143)) (node (lf 3293443) (lf 891813891221798932) (lf 3293443) (lf 3293443))) (node (node (lf 84023517546408279848181766) (lf 139650056749080) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857885867424759956) (lf 1917000) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16644833492) (lf 828750301493461000) (lf 16644833492) (lf 16644833492)) (node (lf 3260715) (lf 936849887629803542) (lf 3260715) (lf 3260715))) (node (node (lf 10805829783) (lf 94568469331996) (lf 10805829783) (lf 10805829783)) (node (lf 35738356162593) (lf 1026940574693621824) (lf 35738356162593) (lf 35738356162593)) (node (lf 16577847527) (lf 5903633720499123699724) (lf 16577847527) (lf 16577847527)) (node (lf 3514795) (lf 8191102054232423186464) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 8191237162221244547104) (lf 77978150488493595035746308)) (node (lf 87046201075363972785569808) (lf 123155772080156) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 141300197630113) (lf 8412670172889455689804) (lf 141300197630113) (lf 141300197630113)) (node (lf 130857656139946) (lf 8781343810401557757964) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1663115) (lf 1026915282369413164) (lf 891813893100847152) (lf 1663115)) (node (lf 1450149) (lf 981896880496148524) (lf 1450149) (lf 1450149)) (node (lf 1663051) (lf 87970996813846) (lf 1663051) (lf 1663051)) (node (lf 1144050661371723958) (lf 6125039689778361270292) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1543675923) (lf 136354072559627) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 1144050656874528820) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 7305541231908302716936) (lf 62128917192777) (lf 62128917192777)) (node (lf 3244303) (lf 8191291198819703324692) (lf 3244303) (lf 3244303))) (node (node (lf 1270031589404983306) (lf 1080969471201902616) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 135802505322647) (lf 1785942) (lf 135802505322647) (lf 135802505322647)) (node (lf 140202699612319) (lf 7674593206973476683784) (lf 140202699612319) (lf 140202699612319)) (node (lf 3350935) (lf 828750302701420570) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 105562176487435) (lf 882806693040783396) (lf 1089541)) (node (lf 11208532131) (lf 1144026466007744540) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 123159932829782) (lf 13624729795) (lf 13624729795)) (node (lf 131407411994831) (lf 8781397853597086302220) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7527046280383705464964) (lf 12885426187) (lf 891817192172601406) (lf 7527046280383705464964)) (node (lf 129204361715875) (lf 139652607868972) (lf 129204361715875) (lf 129204361715875)) (node (lf 8634058123378647646346) (lf 12349341728) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 141304358953151) (lf 7674584206371291693076) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 29139004497941) (lf 85766739034136) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686381) (lf 1008926175513018422) (lf 16174686381) (lf 16174686381)) (node (lf 14698586323) (lf 8781316786604770230280) (lf 14698586323) (lf 14698586323)) (node (lf 3162395) (lf 6125057705276382412822) (lf 3162395) (lf 3162395))) (node (node (lf 1279039888305586188) (lf 119860995194904) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 16711688377) (lf 136354475212896) (lf 16711688377) (lf 16711688377)) (node (lf 141302345375905) (lf 882806691161735176) (lf 141302345375905) (lf 141302345375905)) (node (lf 3490121) (lf 7453250302382673575962) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11074117765) (lf 112159246352408) (lf 891813892429758502) (lf 11074117765)) (node (lf 11611185315) (lf 1144040759659118620) (lf 11611185315) (lf 11611185315)) (node (lf 125908377247941) (lf 139653682069604) (lf 125908377247941) (lf 125908377247941)) (node (lf 1657386792661942320) (lf 7674737324360576057356) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1433739) (lf 16107044875) (lf 7305793463174249873470) (lf 1433739)) (node (lf 103915460059301) (lf 14631206964) (lf 103915460059301) (lf 103915460059301)) (node (lf 114362968260748) (lf 111062083518506) (lf 114362968260748) (lf 114362968260748)) (node (lf 17249067201) (lf 7453250299084138692628) (lf 17249067201) (lf 17249067201))) (node (node (lf 954862087519248530) (lf 1008900880973791256) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 20669964324) (lf 123158187999296) (lf 20669964324) (lf 20669964324)) (node (lf 1098995421161226388) (lf 6125012661583527231496) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195173) (lf 828755799991205910) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 1117015860944044056) (lf 1302559) (lf 1302559)) (node (lf 140200686117047) (lf 7822338327135587500096) (lf 140200686117047) (lf 140200686117047)) (node (lf 195719848296484) (lf 5682263784414951669772) (lf 195719848296484) (lf 195719848296484)) (node (lf 3539285) (lf 7453376403172240179226) (lf 3539285) (lf 3539285)))) (node (node (node (lf 40133852209157) (lf 954848888546885643) (lf 855785095679164458) (lf 40133852209157)) (node (lf 30239724199971) (lf 11543314476) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687883331) (lf 111059801817096) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023635) (lf 7674521155976508391444) (lf 2023635) (lf 2023635))) (node (node (lf 5435957257) (lf 1026932871938015243) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 8855355988668131672116) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 114362363281476) (lf 14966989007) (lf 14966989007)) (node (lf 3514795) (lf 1071957876316946452) (lf 3514795) (lf 3514795))) (node (node (lf 86871553228934) (lf 13690830872) (lf 86871553228934) (lf 86871553228934)) (node (lf 1499191) (lf 116561923440716) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 7674566185375712411656) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211569) (lf 7453340372176197894166) (lf 3211569) (lf 3211569))) (node (node (lf 12819095707) (lf 1053936881274028060) (lf 12819095707) (lf 12819095707)) (node (lf 175926222913568) (lf 1144037463540105280) (lf 175926222913568) (lf 175926222913568)) (node (lf 16577781927) (lf 6493929530858903093260) (lf 16577781927) (lf 16577781927)) (node (lf 3424613) (lf 828759099197227040) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 7674755349754201849888) (lf 1335429)) (node (lf 123708011454621) (lf 136349911810076) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595480224) (lf 1080983771027472460) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1957999) (lf 7305631306099873546252) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 12080734260) (lf 1071957878195994672) (lf 81000833945388945089052676)) (node (lf 1515697) (lf 9150503889449974857772) (lf 1515697) (lf 1515697)) (node (lf 120410416455883) (lf 107762206408726) (lf 120410416455883) (lf 120410416455883)) (node (lf 3080313) (lf 7231844334202947633172) (lf 3080313) (lf 3080313))) (node (node (lf 10403094675) (lf 1080989262411497483) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446929) (lf 14631223350) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178595533) (lf 5682263782215928414216) (lf 132505178595533) (lf 132505178595533)) (node (lf 3195157) (lf 7231817313704694988822) (lf 3195157) (lf 3195157))) (node (node (lf 711654513434574986) (lf 116553870278680) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 9076653869361651925142) (lf 16107044950) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 7231889363602151653384) (lf 1843297) (lf 1843297)) (node (lf 3506497) (lf 7453205266386399789082) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 126452897726475) (lf 7305766427282834440228) (lf 4630585349)) (node (lf 11476983971) (lf 9150539909450900865052) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 1080989262411497558) (lf 15235375299) (lf 15235375299)) (node (lf 140203773452495) (lf 7231916387398939181068) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 253969) (lf 1138760) (lf 909834889216999492) (lf 253969)) (node (lf 1053936882281627786) (lf 1144039661221216300) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535388921869) (lf 1103492970118201376) (lf 44535388921869) (lf 44535388921869)) (node (lf 140204310388959) (lf 828753600833699860) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 83418980732527781374738436) (lf 119857236639768) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460881) (lf 1080983769551077430) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 6124994647185017716744) (lf 14698569875) (lf 14698569875)) (node (lf 3293467) (lf 7231862349700968775702) (lf 3293467) (lf 3293467))) (node (node (lf 86322065875085) (lf 1117009263874179096) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559197) (lf 136354743648356) (lf 12953559197) (lf 12953559197)) (node (lf 15369789635) (lf 999900281473581064) (lf 15369789635) (lf 15369789635)) (node (lf 3260747) (lf 828759098794573850) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221798021) (lf 125353386082328) (lf 7305766428382346068006) (lf 13221798021)) (node (lf 125906229436579) (lf 1144050655263916060) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276964839618) (lf 139654621642872) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16175194321) (lf 8781587004781436207116) (lf 16175194321) (lf 16175194321))) (node (node (lf 1695879) (lf 2080775) (lf 7674737351848366751806) (lf 1695879)) (node (lf 97318390243469) (lf 131953475846196) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 12752191550) (lf 5436465227) (lf 5436465227)) (node (lf 17248952513) (lf 7231916391796985692180) (lf 17248952513) (lf 17248952513))) (node (node (lf 1237015) (lf 1080958476085461016) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 17047224384) (lf 101716973740181) (lf 101716973740181)) (node (lf 188022327394326) (lf 7231817306008113594376) (lf 188022327394326) (lf 188022327394326)) (node (lf 3211559) (lf 828759098526138390) (lf 3211559) (lf 3211559))) (node (node (lf 6375612447) (lf 1117018059967332376) (lf 6375612447) (lf 6375612447)) (node (lf 140200551833759) (lf 981901279884902464) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369543845) (lf 828743704692031500) (lf 15369543845) (lf 15369543845)) (node (lf 3162463) (lf 828752502127362080) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9740205143286557491204) (lf 1026906486007955484) (lf 999900283755282474) (lf 9740205143286557491204)) (node (lf 10847144912193109417990) (lf 123156845821996) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1035941177349128326) (lf 87970325725196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1728691) (lf 6125012668180596998164) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 14630838358) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 1053958873117524020) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 1103496271471706186) (lf 16040714443) (lf 16040714443)) (node (lf 3227913) (lf 8191210134026410508308) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768341) (lf 15033171992) (lf 18143619768341) (lf 18143619768341)) (node (lf 170427993604118) (lf 15705145420) (lf 170427993604118) (lf 170427993604118)) (node (lf 120410617757850) (lf 828752500516749320) (lf 120410617757850) (lf 120410617757850)) (node (lf 3391797) (lf 8191237156723686408214) (lf 3391797) (lf 3391797))) (node (node (lf 14966841503) (lf 98966515908636) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389105) (lf 1144039662563393600) (lf 106115691389105) (lf 106115691389105)) (node (lf 16712081639) (lf 7453160222693544607756) (lf 16712081639) (lf 16712081639)) (node (lf 3359079) (lf 7674638256163890004000) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 909828290536620064) (lf 155655)) (node (lf 53330676293661) (lf 8855247889082935050268) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197744801) (lf 1080980466318344264) (lf 141300197744801) (lf 141300197744801)) (node (lf 2040049) (lf 6493947545257412608012) (lf 2040049) (lf 2040049))) (node (node (lf 106507) (lf 11543863340) (lf 7674728333653995716650) (lf 106507)) (node (lf 8486322024707295297670) (lf 7527136367765052981292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 134702523645972) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007221) (lf 7231817312605183361044) (lf 2007221) (lf 2007221))) (node (node (lf 11879456905) (lf 136348502523990) (lf 11879456905) (lf 11879456905)) (node (lf 16040468655) (lf 1008926175378800692) (lf 16040468655) (lf 16040468655)) (node (lf 44535523156041) (lf 5903588682303826657288) (lf 44535523156041) (lf 44535523156041)) (node (lf 3195149) (lf 8781532965983954173972) (lf 3195149) (lf 3195149))) (node (node (lf 1261025489527685128) (lf 16643981336) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 101717107859607) (lf 123159530176596) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913153249393488019486) (lf 6272640657369000624136) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3359031) (lf 7674755344256643710998) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3539321) (lf 7305658340891777351716) (lf 1204363)) (node (lf 8265006124671624773776) (lf 9150449837458353291292) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033730115) (lf 1144039663368699980) (lf 5033730115) (lf 5033730115)) (node (lf 140203907735787) (lf 7453223273088327909388) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112711552868493) (lf 119858848161844) (lf 7674728336952530599984) (lf 112711552868493)) (node (lf 25841543503907) (lf 1144030865128063020) (lf 25841543503907) (lf 25841543503907)) (node (lf 120410416439491) (lf 12349292570) (lf 120410416439491) (lf 120410416439491)) (node (lf 2039993) (lf 8781370836397368541204) (lf 2039993) (lf 2039993))) (node (node (lf 14161207443) (lf 131957099724811) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 7527136373262611120182) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353681) (lf 828743704423596040) (lf 132506252353681) (lf 132506252353681)) (node (lf 3227927) (lf 6125039690877872898070) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 136347495497752) (lf 1286173) (lf 1286173)) (node (lf 12416639157) (lf 16107913328) (lf 12416639157) (lf 12416639157)) (node (lf 15101321425) (lf 828759097586614280) (lf 15101321425) (lf 15101321425)) (node (lf 3162439) (lf 6272640667264605274138) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 94567060045848) (lf 8191291207615796346916) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 8412724189696705167388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 1035951074228093024) (lf 55530505183301) (lf 55530505183301)) (node (lf 9372026984762365821102) (lf 891813890684928012) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 81605370723245044590002182) (lf 1785867) (lf 936857586492899398) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 981884786404933684) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495237412451287052) (lf 111061680865316) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1153061708850118846) (lf 7674593213570546450452) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 117110136283283) (lf 1116978477548142616) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282405043) (lf 9150666024534118629430) (lf 12282405043) (lf 12282405043)) (node (lf 186922681532436) (lf 7231799291609604079624) (lf 186922681532436) (lf 186922681532436)) (node (lf 3178785) (lf 828753600967917590) (lf 3178785) (lf 3178785))) (node (node (lf 103914654638221) (lf 136347495612440) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564735) (lf 17047535718) (lf 1564735) (lf 1564735)) (node (lf 15772442819) (lf 7674701293364533772296) (lf 15772442819) (lf 15772442819)) (node (lf 3211601) (lf 909828290133966874) (lf 3211601) (lf 3211601)))) (node (node (node (lf 319495) (lf 774704906874748956) (lf 7453376409769309945894) (lf 319495)) (node (lf 15369412773) (lf 8855247897879028072492) (lf 15369412773) (lf 15369412773)) (node (lf 1026937276964839556) (lf 82472499068936) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16174948529) (lf 6272568606372032331796) (lf 16174948529) (lf 16174948529))) (node (node (lf 1187857) (lf 119859653468224) (lf 8191291225207982391364) (lf 1187857)) (node (lf 846773498580123788) (lf 918833285130944564) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6375989323) (lf 13557497930) (lf 6375989323) (lf 6375989323)) (node (lf 3219847) (lf 8781442893991406600212) (lf 3219847) (lf 3219847))) (node (node (lf 47832447000599) (lf 1026919677798285336) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973625493) (lf 15033172040) (lf 101716973625493) (lf 101716973625493)) (node (lf 16644833492) (lf 6051252706886319079432) (lf 16644833492) (lf 16644833492)) (node (lf 3162411) (lf 882806692101259286) (lf 3162411) (lf 3162411))) (node (node (lf 6375596055) (lf 1117024657037197336) (lf 6375596055) (lf 6375596055)) (node (lf 9371810785588483047582) (lf 1026926274868330560) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 196819964190758) (lf 7674512144379207122956) (lf 196819964190758) (lf 196819964190758)) (node (lf 3440993) (lf 7305658338692754096160) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548875) (lf 3441009) (lf 7453340377673756033056) (lf 548875)) (node (lf 87046200935750735069642768) (lf 112160655638556) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115288670369) (lf 17047437384) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407411765419) (lf 7305604284502109274124) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1155211) (lf 1008900883591462956) (lf 8191264189316566958122) (lf 1155211)) (node (lf 1515687) (lf 1116987273641525292) (lf 1515687) (lf 1515687)) (node (lf 1477220814650114056) (lf 108861583835156) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 17114783975) (lf 8191048004439824875540) (lf 17114783975) (lf 17114783975))) (node (node (lf 14027202705) (lf 125358956437604) (lf 14027202705) (lf 14027202705)) (node (lf 12819226791) (lf 8855473082258443518004) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395977) (lf 6493884492663606050824) (lf 53331750395977) (lf 53331750395977)) (node (lf 3326221) (lf 7674755343157132083220) (lf 3326221) (lf 3326221))) (node (node (lf 10404098780955983101962) (lf 1008911876090232856) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 100617327796375) (lf 131955623329876) (lf 100617327796375) (lf 100617327796375)) (node (lf 140202833862863) (lf 7231871349203642138632) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244351) (lf 6051252716781923729434) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597587) (lf 3383707) (lf 828759099465662500) (lf 1597587)) (node (lf 2617548835) (lf 119857237000220) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 139652608196692) (lf 13624713411) (lf 13624713411)) (node (lf 140203907735759) (lf 7305658327697637818380) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 112711552966797) (lf 1008906381149601846) (lf 8191246178216592326704) (lf 112711552966797)) (node (lf 1342097980609806346) (lf 1008926174841929772) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 8043708269824413548682) (lf 91270202834976) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17181868220) (lf 828752501322055700) (lf 17181868220) (lf 17181868220))) (node (node (lf 1220629) (lf 810733698323546136) (lf 1220629) (lf 1220629)) (node (lf 132504104607919) (lf 1144019870682710070) (lf 132504104607919) (lf 132504104607919)) (node (lf 8855446076609906966672) (lf 7453151213295266594824) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3408153) (lf 7453205264187376533526) (lf 3408153) (lf 3408153))) (node (node (lf 18143888187405) (lf 1026932871938015256) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622839) (lf 126458870415456) (lf 16711622839) (lf 16711622839)) (node (lf 17248821457) (lf 7674638242969750470664) (lf 17248821457) (lf 17248821457)) (node (lf 3408201) (lf 828755800259641370) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074084997) (lf 1138712) (lf 7453277330577507614758) (lf 11074084997)) (node (lf 10773132750418740527108) (lf 8486529180390187106332) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289283) (lf 1117024663613931632) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856716849) (lf 1071957875780075532) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433745) (lf 15435874315) (lf 999910180299456586) (lf 1433745)) (node (lf 1351104630041640972) (lf 12080185396) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724033677) (lf 111061815083046) (lf 114912724033677) (lf 114912724033677)) (node (lf 17249067257) (lf 828755799856988180) (lf 17249067257) (lf 17249067257))) (node (node (lf 117110136283269) (lf 918828887084204056) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388627) (lf 116561118134336) (lf 12282388627) (lf 12282388627)) (node (lf 14295916693) (lf 8191029983444245594120) (lf 14295916693) (lf 14295916693)) (node (lf 3293473) (lf 7674593214670058078230) (lf 3293473) (lf 3293473))) (node (node (lf 846764701413228684) (lf 17047437336) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1432179319744348190) (lf 136355548954736) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 23891583044) (lf 8191246156226359771144) (lf 23891583044) (lf 23891583044)) (node (lf 3424597) (lf 7453340374375221149722) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1368199) (lf 10469212171) (lf 8191291208715307974694) (lf 1368199)) (node (lf 125906229436549) (lf 981884785868062764) (lf 125906229436549) (lf 125906229436549)) (node (lf 47834058006599) (lf 134702523547656) (lf 47834058006599) (lf 47834058006599)) (node (lf 2007251) (lf 7231799298206673846292) (lf 2007251) (lf 2007251))) (node (node (lf 5435957261) (lf 9060401224) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 981896881033019444) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 111063425695806) (lf 7449862223) (lf 7449862223)) (node (lf 3318163) (lf 909828289731313684) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279781031942) (lf 1080963973643681816) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002839869819446395028) (lf 16107044936) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245066955) (lf 7231844327605877866504) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309867) (lf 999900282413105174) (lf 3309867) (lf 3309867))) (node (node (lf 12819112095) (lf 7527046286976412385308) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028272) (lf 1035947773948379200) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911047) (lf 6051207673089068548108) (lf 16040911047) (lf 16040911047)) (node (lf 3539297) (lf 828755800662294560) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 7453376406470775062560) (lf 1106053)) (node (lf 123705863954589) (lf 125354795368476) (lf 123705863954589) (lf 123705863954589)) (node (lf 7121298999747529801888) (lf 8855392030659290234956) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 130857655943338) (lf 828750301761896460) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1155085) (lf 128654404280364) (lf 909828291610361904) (lf 1155085)) (node (lf 12416491657) (lf 8265060173910305767468) (lf 12416491657) (lf 12416491657)) (node (lf 12175202411205714526218) (lf 134702523662358) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2039929) (lf 6493974571253223391252) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 1080987063388209163) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688749) (lf 105565330604086) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843385361) (lf 7453115184498247565320) (lf 62127843385361) (lf 62127843385361)) (node (lf 3260687) (lf 5903651740395191353366) (lf 3260687) (lf 3260687))) (node (node (lf 120407194837147) (lf 1116998268757737496) (lf 120407194837147) (lf 120407194837147)) (node (lf 135801968320663) (lf 15033172054) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008928926708908190) (lf 8191102041038283653128) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408193) (lf 7010483408616565243930) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 112159246352395) (lf 891813892295540772) (lf 872488965)) (node (lf 11476967587) (lf 981901277468983324) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 125358956118102) (lf 14161600707) (lf 14161600707)) (node (lf 131407411994799) (lf 828755799320117260) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7527046286980976582794) (lf 589831) (lf 909831590682116158) (lf 7527046286980976582794)) (node (lf 783720904639398026) (lf 8855446056262632734764) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8634058124478159274122) (lf 107762877497376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 141304358887647) (lf 8191093040436098662420) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 46731190542357) (lf 918820090991050776) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766673) (lf 1026940574022533174) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 5682272789415183171592) (lf 14295916739) (lf 14295916739)) (node (lf 3195163) (lf 6272631657866327261206) (lf 3195163) (lf 3195163))) (node (node (lf 88521223397525) (lf 1026937269984591896) (lf 88521223397525) (lf 88521223397525)) (node (lf 1116998273120780468) (lf 17047486560) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1153045214564843680) (lf 891813890416492552) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3162443) (lf 7674611231267590848538) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 116553869885451) (lf 909828290939273254) (lf 13221601413)) (node (lf 12148056227) (lf 1117021360918298652) (lf 12148056227) (lf 12148056227)) (node (lf 117111747289221) (lf 1144046262049177700) (lf 117111747289221) (lf 117111747289221)) (node (lf 1657386792661942320) (lf 8781541968785162420236) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1695883) (lf 16107266160) (lf 7453367415764194721854) (lf 1695883)) (node (lf 95119232770189) (lf 123157382692916) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713499443340) (lf 134702523875376) (lf 112713499443340) (lf 112713499443340)) (node (lf 17249018081) (lf 7674611227969055965204) (lf 17249018081) (lf 17249018081))) (node (node (lf 954862087049461892) (lf 1026915279751708696) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 20669964308) (lf 125357211287616) (lf 20669964308) (lf 20669964308)) (node (lf 52232641372183) (lf 6272586614173472079880) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227941) (lf 7231889371298733047830) (lf 3227941) (lf 3227941))) (node (node (lf 2214846491) (lf 139653009899544) (lf 2214846491) (lf 2214846491)) (node (lf 140200686117039) (lf 918839882871832640) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789637) (lf 5903624713299868942348) (lf 15369789637) (lf 15369789637)) (node (lf 3359063) (lf 7674737332057157451802) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40133852274697) (lf 85770967367708) (lf 891813892698193962) (lf 40133852274697)) (node (lf 56628540203047) (lf 112161729380396) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687948871) (lf 114358336749576) (lf 56630687948871) (lf 56630687948871)) (node (lf 2023603) (lf 8191029990041315360788) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 1035940073541779532) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 1144026467618357300) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 1103496271203270726) (lf 16040730831) (lf 16040730831)) (node (lf 3547567) (lf 7305766418486741418004) (lf 3547567) (lf 3547567))) (node (node (lf 100065692762246) (lf 14227767320) (lf 100065692762246) (lf 100065692762246)) (node (lf 34638307581975) (lf 14631403596) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244874) (lf 8191075019440519381000) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244337) (lf 8191210135125922136086) (lf 3244337) (lf 3244337))) (node (node (lf 14966579355) (lf 8855211860285916020764) (lf 14966579355) (lf 14966579355)) (node (lf 106115691421881) (lf 8486529200181396406336) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076870067985174806694) (lf 828744804203675660) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457381) (lf 7231916398394055458848) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 8191264183819008819232) (lf 1597573)) (node (lf 123708011454609) (lf 17046929436) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933327044768) (lf 1117012568046501964) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13503521126143398363182) (lf 7453205258689818394636) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 81000834017446539126980612) (lf 918833285130780683) (lf 7305766433879904206896) (lf 81000834017446539126980612)) (node (lf 1450121) (lf 1144026467081486380) (lf 1450121) (lf 1450121)) (node (lf 129206509478091) (lf 1103490770423824406) (lf 129206509478091) (lf 129206509478091)) (node (lf 3080313) (lf 7305631310497920057364) (lf 3080313) (lf 3080313))) (node (node (lf 12013707411) (lf 1080989264223535204) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 123157516910646) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132506252353743) (lf 5903624711100845686792) (lf 132506252353743) (lf 132506252353743)) (node (lf 3227925) (lf 7305604289999667413014) (lf 3227925) (lf 3227925))) (node (node (lf 8043492070650799079562) (lf 14630322200) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076626847213796245654) (lf 2080854) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332689952801) (lf 7305676339897124077576) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522881) (lf 7674566195271317061658) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 17046757387) (lf 7453340379872779288612) (lf 1409392645)) (node (lf 12013854883) (lf 119857237114908) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 139653278367830) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140203773452463) (lf 7305703363693911605260) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 385041) (lf 13690830859) (lf 936856486981271620) (lf 385041)) (node (lf 1053937981793255562) (lf 8855473077860397006892) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 42336231399437) (lf 111061412429856) (lf 42336231399437) (lf 42336231399437)) (node (lf 140204310388927) (lf 7010510426915794632724) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 83418980840614172431630340) (lf 1026906483658555416) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16174817457) (lf 139652607950902) (lf 16174817457) (lf 16174817457)) (node (lf 981901281160872082) (lf 6272568599774962565128) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3391773) (lf 7305649325995941199894) (lf 3391773) (lf 3391773))) (node (node (lf 103914386186389) (lf 139652204494872) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685058221) (lf 17047519332) (lf 12685058221) (lf 12685058221)) (node (lf 15369789603) (lf 1071957875511640072) (lf 15369789603) (lf 15369789603)) (node (lf 3293515) (lf 7305703371390492999706) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7231862348606289805445) (lf 126452897726488) (lf 7453340380972290916390) (lf 7231862348606289805445)) (node (lf 12148121765) (lf 98967589650476) (lf 12148121765) (lf 12148121765)) (node (lf 954875284410613892) (lf 76974940848136) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175194289) (lf 5682272796012252938260) (lf 16175194289) (lf 16175194289))) (node (node (lf 1433759) (lf 2080779) (lf 7674755366246876266558) (lf 1433759)) (node (lf 103915728511117) (lf 136351522422836) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465223) (lf 134703329247300) (lf 5436465223) (lf 5436465223)) (node (lf 17248821441) (lf 7305703368091958116372) (lf 17248821441) (lf 17248821441))) (node (node (lf 30238247673875) (lf 1116987273641295896) (lf 30238247673875) (lf 30238247673875)) (node (lf 103915996995749) (lf 13690830920) (lf 103915996995749) (lf 103915996995749)) (node (lf 1540282755446259734) (lf 7305604282303086018568) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 3227943) (lf 7231916392896497319958) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 139653278367768) (lf 2080595991) (lf 2080595991)) (node (lf 864796144030826654) (lf 8412670166292385923136) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1099004218327990436) (lf 7010429357724455305228) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277151) (lf 7010501426313609642016) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9740205143287027277830) (lf 1116978478555529244) (lf 1071957877793341482) (lf 9740205143287027277830)) (node (lf 88859811120685952352403462) (lf 125355869110316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126457193447558) (lf 134702523580428) (lf 126457193447558) (lf 126457193447558)) (node (lf 1108019663920054450) (lf 6272586620770541846548) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10805715085) (lf 123154362794070) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 9150539922645040398388) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 114362765934666) (lf 14966972615) (lf 14966972615)) (node (lf 3260681) (lf 7305793440084505690132) (lf 3260681) (lf 3260681))) (node (node (lf 13745439023113) (lf 15301640216) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091763) (lf 131955086458956) (lf 105015777091763) (lf 105015777091763)) (node (lf 999919527894007962) (lf 7231862342004387381256) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424565) (lf 8781532967083465801750) (lf 3424565) (lf 3424565))) (node (node (lf 8191210140627843104918) (lf 810733699665920028) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691389089) (lf 8855473088855513284672) (lf 106115691389089) (lf 106115691389089)) (node (lf 1974503) (lf 7674521151578461880332) (lf 1974503) (lf 1974503)) (node (lf 3408231) (lf 8191147090228696973344) (lf 3408231) (lf 3408231)))))))
set_option maxRecDepth 524288 in
private def p36554 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80c26d864d0a1612e47978f87021a14b259fcfc7216e498c59f90568f271f843c9478f85fa019c0f083cb0f1e45da59fc2fd00ce078404490791ed604643b1d177032a48243b1478f8ebe20643c7441f8af62cfa20bc41f0d56105a931d05724c30ddc7b5525f90521cd290fc2f101da45dc162921ea4bb021c07682c90082026a376c0150dda1d8a92dc11502fa05a292cc02f08c9495e04881f724894956017801b08c5494e0f680e4a3cf479c15750fd812643f2928c051220d493e186864a8ee7031c3278772a49b0b240769174a497019c13d524981f6138406347178e2e031a923c10f09e60392922c10f248713d407251bba376027a920c32b01c948fe19680e4a47b05fc03c523b8dd61be240bc8170f421e7c1fa5239834e08828fcd1f9042512662148498a33b4674063523785ee45da3dcc82b0f7148d6049830301c912ce04a84b286770cec072519f818e467c0b5523387220fa225bc095096d48c61bb9186a45f0abc008818ca45b00dc04f522b851a19a2914d1db0ed51c6e38d80c6a44f031c38888290df201ea912c063030205aa911c711018d1dce3b98322a44345ec13d521f813628165028762a437018c90d447b885a11ea90ec06300fd486e01d8078a433060407882f1230d46b61f68322a30f018c8d687e10ec609e40088005230d46b603187010e5646b28ced19d04f91e4640387908dcf005406386e70dc9485e3f0876ea42b07e41cd52138236483a908c0e30a61483e03681fb02e948360f08089241947ae08d91ea8f5b1e543d6520d87960634905c79324131f8439e51bba376031a903c713018d48164b483f4a40747741065201a3b61c228ffc11902d147f618283e48553022c15451fb83ea0e8a8fcd1a10e9547de403876c95fb026c51dc76f140b1f8438649b9811e040416e91c892d3207c3cc46f18de21f224a1c94312d22bf409b8a049287250c09a81391475250e4dc813b12851bb63f086eca313462410846f58dea1f4a40fc821103d1c6638c80c68f9b20b43e6513b8ece44ec18f51f58a4219a28f9c1f507d147c607f88108e3b1c7441586faa3df13dc07251ed81fa46e28f5c06d03f20e140b951e987fe041411051e7818e1b9c3b451e590521d9a8f1c1fd01c947860c08078a3bf20643af51dd8e96476e40c86fca39b019c8e651d980ca031c8cf816ea3af04348eac5b10451474e07083e8a3a30d548b6d16d0d35469e3b491a70641473e0269120a39b00e403c470790561c1a8b9d1730641472e08191c980aa02c28e3c08b00ce08cc8d882ab238b1d748e1c82b0ed146768ce875ea383087421051bf80ce46c28dec1d70356031c04e91bb8e2220a438251b9811e012c05846f1818e1bc438d51b78e2a031a3d4c8190f5146d60fc91b380da0e140bc475b8eb646c6119827aa35f10a42ab8478a35b01e40018168a357026c18f91a98e0e469e4158774a34b025427880e4a347467c063477b8ef6031a8d0c8190e4d467e393919d90321c523bdc717226205a2377c6ef0ef5204604781c310211c8e4148722a337019401d80f10302466603c9171818e45c437c5197900e1cea8cac6eb0e8d460e8c1875aa327077c0b4519190521d6a3dec82b0e6d1e9e27d859a8dd720a43d346e790561c4a004c18f0e6e1cec37386eb0e261ef40638009092d463e20183e4a31b1cec40387bca3171d1c1075189818e45c43a341a1812206823b0c11b02e51ca639488070ec1461e0b48079230b1c8c8c1c8290df146063a4917f90561c728bcc09322f144b604a912ca2fb1bbc3b1517b8ec6031c3778718a2f30c2c15d5177846609e28bac31f22e7031c3b9c77322e320a4388481180a602c2379c0cd019e0fa21f1c6f31021069604881a487c30f8c06f83e08f1703841f246f78dee1e2a11fc23f048219fa37ac6f5104945be05284d8a2db20743bec82d0ef9459e3439166a2d70c541f7516988e615628b3c34706d945960fe83e501c616628b1c20b07e11e1e4178786a2c3059c1bd515f8a4a19a28aec7410f9f20843e7515b8d121b1a8acc1290cfd1cc637a8730a2af15643e5c7cb0faf20bc3eb5155a2a619fa3bfc741068720843bf432f86860cbc0725153805a00bc2e55151848a0c3415c514f82ce156a8a6c66d21fd0c7618582b684130c7410483f4a29711542685149894a13428a3c699228b1684299c81f10421f9a294c52901a214ca8a1c01b005e117a8a0c23705aa0ada89fc363023e0542888c435222144f63ad913b90521dca89cc6d5226f0eec357513581a20384111513380e211ea041c105010544c640387288477035c06e8032847308e411d867ea25f01c427c847aa25b13ec25b512b86ce0542894c6a70ad9449e28180e48a7f048429f512589ea448e0f88596a243041488fc06b01051f7641487dca23b046c0a9422b81960364113422584560334112511b89ea14c288cc0df044d445e206810b06894456344868f0c11444e1838648a223025427c84aea21f16d4357510d8dbe1aba882c095085e4412885c4f3221301c4216847ca20f01ac0848082a20b132427884aea2070f0c35751018cde43fe1de86aea1fb0c3415d50fb847a0ada87cc69b0ba243de40e87f3905a1fca87ac66f0d5d43ce29b8539006543c618c8658a1df08f41848286a1db143c87542cb86320b2a875c4730919) (ReplayFast.packedGroup 6 0x31e1f681db01e608cc033808b05e6023c0c191cd0df21bf441488190e221d9c3a58777018e0aac109820d235a0b04161850d034e3e948e58fd8879b01b423e912b079911f6179808b04660abc3b4882b0e261dac40c875f0dfa1ba40f08067022e1d6c0d48d7301e600e406391b1002a01ec26d85e1084611b423e9016879b0bcc0458233055e1da4415878d03c23a841f683cca2770bcc0368d931f563fa407981e107da1cdc762912b823605da39bc18303521cdc106512581e64732241c0ff011e02c4110848321b70eec17150d781fe023c3ad81a70162088c11086df07761abc34386850cda324430c8942a12f01fc59ec1ed02f301b40bc448381fe023c058822304420b8488640838106120a39ac0890226046c0c681ad1dc1120e1509096810701fc39a8083090506461df82e281070bcc04582330106064459e8e111f3a0b1459fc2ab0ed220ac3ba8b3a967b08cc1798b3d1c92401c07682c503562cfa841c2c51c913716089811b0eb637140d581a91bc9371670f81ad1d412cf61198b3d058a0b0c14b8e26967b0bcc04582af0ed220ac3ba876b10321d5c59d8e1f01da2cfc0d68b3d009a3a8259fc08b055e1dbc3f0870d0eb6000c04d4b3b85e62cea59ec1a71c3e06b4750811b02a20d4c1b38fe10082093a0c8c19105423f1a0c8c23301160bcc0f082af0ede1f8439e819101fa069c8dc82c105421da4415877505e6401c59dc0f707da0c7a57ec2ab0ed21dbc41587e10eea1c3418f809b07d648e23b1c2c50586389a3adc08b03c21d8c0c64735a096020c7f483ed01ee0bcc39a90568e6f022c3a68749100e20ac3b68737245d1cd60458297205208c41618727a2760aba041c06d03da05cc00d80828e2b2bf4156408380da020a23dc6df226d01fe03f847b054242da23dc47b1f82413c8398f6303c2046417e823308d111ee0ca847b09070a8483c447b8466022c17982af0ed620643af806705e645dc1509262883f0784033837723fd09ee2d69124832b0a8482b407f883e065482f90a11f9e420c6e28f75216e077c079823301120bc40338735201e060439381a703523be413d91c7055617843b58769103220ac37e87130eea01e403f80c7064200f42388b3e84f70604079823305e2019c04782c1058640fc02a80b10172032c068810306ce437c13d88190e2a031c26f90db1022019c23d84830df21784414875a902300c401782712296056223dc079007a11ec86b427b8302019c37e875f00fe09ec24485e10902436a39cd24909c2167c38888290e8e1f1410983190a311c9e0c0811903be0224033818f0e721cdc40c882b0dfa1c9c3af87130e9201e403f922504f6031c107803d08de17842848b3a8e6b077c079823301120bc403380ff0e6a05fc77c81c31022110c16090e105561da441587130eea492418f90df07d61cee2d882248e6b04640ef80f30466022417880670e6a471c15585e10ed61da43b7881910561f8437e87270e261cf48e6921b00f201fc0b580c7031e3be481f803508de136c0d3912b21b60084017847c8e6b03fc0798089011e0b0416191f1207e3be402a91cd01621be40d388290e6a063a234c0891679065620f8469209e412c6c98fab1e9a022c0f081190e7606528e4c08b011e0abc156823105824724814473b81e6018c04582f30e721cec40c88070dfa1db415782ad000a0b0491e91e11fd148f603191f1247a3b1258bc11903c2022c1798b1703291e4e3c983ce962f018c04587390e76206440387270eda47fc156818102fe0b047f491f11d8911a620f82fd08d2498c1bb8f211ec63d6c04481e104660abc3b5876f10321f843ab873d162d461e04481a70386063408b8e72962f02240ca81910226000c08b81a71ce6014c0a8835306ce3d04161824e88d30bf403384691ac23f047da8f2101e6022c11981e5243245dc8c38f9d0ebe05fc40c8e8b0ed647c416082aa88d30bf4033808908d2078417e90731eb6368490c80f31fe6461c07f817f1daa070c58b844383e216ac111441f883e110a935c5ab04494996855920980e2120a234c233055e1dac40c875f22ed110e82f90a11f9e420c6e28f751ca6019c1788089046603cc0ef8119006e0b1415591c70ed61da43b785e1103220ac3f086e90dfa1c4c3ba870d002a01ec0638321013e110c2348b3f8a162cee86b90db2216437a20fd209083e3eac7e08e111f6a019c17e80871675107e9048b3f0112078493281e101120bf420f90731ec608cc08c8b3d832a1d8e8fb82ae883f0bf40f0841f07d61d8c3c78b3d24323fcc58b85ab24171a9c2b551c58b5607c42cc4b178af62c723b1c1e10112352c1e581192416065220fc41f162e0bf403381e101120fb459e81190ec6368471c8ff301e600dc0f885ab044a08a40d3810d031e423439c87370e6a206441588290dfa1c4c382807b018e141c04e476385fa019c0f080890ec52cf617e806701123d6c6fe8b3ba2ee0b148e282ac883f107c2bd8b3b165249a459e831914de186417386730d561b22934c62724cf1b443655209a4123eac1bb8f20a41302240f0920924cb413c8258f4d1c620bcc08c82c5032a0ab48fbd1f70e7548260f0808900ce0bf41bb8f631a963d6c6fe80f3046600dc16282af0ed61da43b7881910561f8437e87130eea1c3403c807b018e0c8418f809b013e)) (q (ReplayFast.packedGroup 6 0x3acc1f34cbd992201fc667917723d247fc75091eb1e5e04640ef805304660bbc65e83750ede1d743de91c305520b048d680b0997b47ac7978cbd034e40848ddc2c323c1408608c81df04660bbc8dd4cbd80a632f40798233011602c481082c10e4e0b8c1f583bf24071a9c1db51ff82fe3cbc8da9006a3ef07e40bc51e9992245dc803912f23c30a647f051cd831e47dc15751bb855244ee3b69197031d40861b3913f05c244ec3574eb389c24084361901e992345dc667807f237632446734ca1847209c2648c0ff03de0ffc11482210386071c8d98c9102fe32848dc47ffa3b601ea215c0f31d66045c01c817f00f633fc245842b058646cc7a0442b8466019c177808b10060aa48d3876b002a11b432785e508561ffa759c0f304663acc78782c30076200c8d3807b0bc2193c24584891e263c0478491cb8a0244228ddd1bb19cd44be07982ef058644ba8ddc1ef04660bbc1ff91bb23931be48e3d1e5055d46f63438681076d46ee07f8221038e070c1149125192332448dcc5b30d5d46c68d882c3198d46c6079823305de44bc1548eb30ed6476c89251af86261b128d6c1a7031d46ae1f590830e4d256e0f7895b2326185a8d3c2ef234e0aa28bbd17718e91ae618986b907c9467602a80ff05c2466e0e380b08ed31dbc3948768a3270c4c1ef51778542339a8a8c5dd08c545068ed8078a27f014c0ad8151016202e40168103229609c289dc401076e1b3c1f0512f846200ec895c2a9245201e284bc2c505de022c84b80050e4d43ee02082311477026c51d82a8a1df022c16182310e4d42868c28078902310cc218867e832b01e48c2876880ff01fc0ca881120e6428411982f90559417e0d68b16a05b03b402082c9212d20464088cd4a05304342954fe9a2e244927d5c11b02e93d363b591df0edd38c614c902c9b27443c298448380a6070c241478d855e470c3c642ad86ea0ab258bc1170eb51cde17c87368743477c13c4399873219dc1d04811832a0bc403f879386ea1cde11982ad8ede1d748e182ae832b01fc1ba8fab20be412c82782f903c2065471882c5055a1db43c883ce832b3eac82f81e120960be4827807f06ea023c0ca8d9301e62c5c7a6806d0f263fa41f683cb0e6e1e3476291c300a6046c15782ad045a004411882c10066483481481a7239202e4081881106ce415a3c9cfab162e3d340f681e121de1e4c0e18ec48f273eac0f08b171e9a07b43c990ef81fe0be411091c907d61db43c883ca8f273eac08b81e105f2069c0c787930e791ce607d87388e6f075c39b4009811a0022393c2ef0e4d204600f8810a12f021c8d54e41810e487a6e2c087249933be04391ba905f019c910482d80ce4672415c0eb237920a60ec919a8eb70be43ad482185e646b224cc08d0931206627391ae9027076492d480b80e2491a404c1d92449201e0ec9218900b021c916480385ee471a03dc06300f501e6031807880fb018c03e427980ce09e204fc087013d063e044818e8137021c04d447980d211e213fc06704fd09f6033827c82df01940b7416b80ca05aa0b6c06502d905a60328168892f023424b409d810e0272050c0870141200628984c2855f022c15742ad81160ab20c9c08903251ff641088008fb320843ec47b190421ec23fac8210fe910ae416842a8f8320b43e04771905a1dc239fc82d0e7d005640c80148eaf20643ab471f90321c7a3f6c82924451b8e41486e28f6f20a440247a190521eda3cfc7a10f3d1e163d087848e8b1e843a247338f421cca3f5c7ed0fd51f6e3f687da8fa71fb43e947c38fda1f0a3dac7ed0f691d0e3f687428fef204c40147b390261eca3f1c8130fed1f8641787fc8f2b1e5440547df8f2a1f8a3e4c7950f911e963f088088eb31f843ac47a3900e1f7a3a6c8070e991b9641586e48eab20ac3d246e990561d52215c7a30855005637480148dcb1b9400a46e38dc600523afc0f100c61d7a59fc1e105f20f2a3b7c067246d1da608c8065232506360eb818c8ecf07bc8f447618126454218ec09306391cd602c913e8e2b024c8a044af812a12ba05cc08f017102d604780b486df1a1c1b743718d0e0dc2258c095096112d604a84b4850f01bc14342bf81260afa15bc093056d0ae604982b88577024c15d4711812643ea15ec093057905ee036817a8167023c05940b1811e02c205bc08f016d05d603681748bbf1a0c2ef45558d0a15521b6c68706d90dce343837286d71a1c1b5419f8122067a0cec0910339068e04881a288ff01c423f448180e21202155c435225d05de028912082e701bc87740c78da61aba041c31323dd01fe677807f0106031c0bb8fc1209e41cc720808903c20bf411982af0ede1f8439e87350e2201b40f6817282ef0bcc59e81771f5638447da8f9d010e0b141198b3e82ef078438a8177055636823afd20300f105de179806d046637140bb471581120bcc8258d931fd238c407981ab006e0b1438a471383da01b43b040c780fe031c7e0904f20e602240f082fd04660abc3b787e10e7a1bf4388cffb031a11f4770418d8112045c0d4818c8dfb01b40f681730036044c08d90d6818f020c03f80c71f6a412c6d081e1167a0aae7f983ed055611f476a450d8b8e00ca23ec11b079b01b40bb42ab81e6060c0d492032399031e041807f212e01b489d83cd1ac23e74063912b1d15) (q (ReplayFast.packedGroup 6 0x3f1a204c4090d5d417e82f8e48a2ef07b42078220a0bf417c777512ba25601fa897c6390d8944ae14f8c74a24f189c30b510b83ae077c79750fb85ee08cc045806723cd433e0f190cea1c708cc858c1df235542963b7909186ea0f32759d1df1d65423e3ad81171ddd42360369252a11307840eb900ea0e712e404e505781d200dc03c504f8b5a089a59fc3eb081e2cfc1ba871324c5412e0fe83dea06716c48944ffb83c2063a7f9d0571fd30a7403f4fc1860a07f49224cd983fa33627dac15302b6047c1b54fa58c92191c7b1c5c10c313d6e31480e4810707e403680829d670dd43b74e31841e02746d6c7070e91364e40884628907140c2414ce7872a0e3433f44ff89fe482266cc313224d335627f8480999f16ec30c4cbf8e3e1c22640c1f91f551d9e8ee820e8ec710b427f913280ff01fc67344838d86396a03fc07f19b10a5e16390fa80ff120c03f8ccf05e20a5c07b87631f6a384411982c505521dac8ed87671d1647ac79082a11ac200dc0c080788ecf03dc0d7803f08551d8e3b38cd505e208cc64080370ec52bf6279913e8ecf1d9c1508da094770dd41ef476794761d9c1508d171a9600fc8f58d2e947708cc17882a10232345c16281ab197e0aa23b3c23305e21d8c1508d168ec703dc0d5842b858a28ea14bcccf05e2120c03f842b1f6a38447ce8233058a03b40f782a90ed6485c8ed870d052e358401b807b100a469c2888afd021a3f6214bc2970ece3e940d390fa885710ac66a448380fe0a84241904f1f8241cc6d68d931ff638c43b18eb321613b5627991329d6738c407881d701120bdc1198eb3239201e2759c10305ee08cc0338035007a429426780b505820aa4401876b238617848ed92072216487423890aa9c63060c0c08ee123d63d8a3b1c0f103ae38c47b191eb1dc200e43b14e3182320224718803b053240ca718c2f70466019c03c86f923221fb437191bf09b6137c2118e309b273f048398cc71ec6077c08c82f70466364a718c5e124c9364e1ff81ef19fe364a669ccad19a5364e07f822099a703fc6c94cad8cc61aba3b1c0f505ee462c03c4483854201fc3b1904b19a63ed46d082f1011203cc6568ed523d63d6c0ef811909063fcc718818100ce08bc90d803b10521be437d86e509b61c8c8c8842302d6492c23a85e124124222241c1ef090532b67da8eb3195a423408180391f6a045c079808905e2019c04781ef07fe331c7ad81df02fe065489283750df2497c3f68fe9212213bc84785ad235a089a7f4c4db062603941f380710d864224275908e995b3ed46568eb39fe6060c89286f924be0632656c0f31f6a02241788067011e03fc6568cc71eb6077c0bf8fe8998f07bc8d94cad9d66137c038908899230b843574763995a331c89580f7199e01fc3b18c9123d6438c0c086a7225e0b0c8bb512f84660bbc1548803234e1dac2f0864d0eae18242e682991e8200ec12850e3a3d6014c0eb8103225e438c16080b1034e45dc0eb823305de46ae08c91cca1c703dc081823300ce0bbc04582a91006469c3b591c30bc219348ed920700f2487426d803d08e214b4267848121c5100620086aea3173f8437c513f885a44ca841c03108c1331e66782a100fe44ac6638d6121063a2c8f58f21030244bc14c8fa4a10708cc17781832105331e8958ccf00fe1d8c0eb80f70466019c64891eb198e06047c3913f22ef0a647a0513f85de022c161803b0552469c3b591c323b6481c285807a998f0a648978cc6a2771a9c2b44c919922060c0c091b51ce544ae667823305de0a8403f842b195635847ce81ef09063a2c8d98f2102fe420e8e49124a0431fb48c54eb389c23acc0fe908e9d67136c27180e50626424272dc3130c91389e016827082b3069c0ac4cff834e473265fc1d72275256e0fe85968ed346bc1ef4763854231d2393c2c1016910ae65f872722ee333c03f8763021a03cc11982ef0ed210ac8668e49058a00dc15491a70ed6485c8ed870d00f61444402442b885603cc11982ef07fe47ac7f087050df2256c1628037100a469c03d851119fd256e11980671cb237f40ef811901160abc3b691c3232e481c0c784e1034e49ac72d442b84660bbc2158e49058a256c8f282a8885707bc11982ef0855256e37c870501e60b1401b88050136469c03d81ad0a223c3a3b4c0f304660bbc759912f01e60bbc1ff8fe10df201e44ad803723d637f4713876906ce0dd49014fe18466471a4adc0f3224a01e401b8de48ec71c9c8bb8ccf00fe256c3b14eb39c920b1401b912a92b707bc079823305de2bf472481ef0466019c04583ff23d608a46fe81df0b6216ac72c8e5b09c2479a3b1c07f03de1c9c8bb8ccf04662bf46f2876306ea1dbc8be8701224a39240bf83851bf91d8e667823322ee01fc0f78afd0e4e256c3b18e4895fb03cc177808b058a00dc57e476383de08cc17783ff045208840e886ab07820f841ef83b706261a2436285ad08570a643b18cbd0855256e03f81ef199e3244759822103a20f0c841895a9d6703cc119808b235532f691482a899230a648d84727a2ee03cc667823305de01fc64891e923fe3a8480391eb197a3cbc06780cd0206077c08c901d0e4e0dd43b7875d0f7a470c15482c105863f841b391ad227d1c9e8f58f2f03be46ec119806705de022c1548727234e470c1f5864f240e) (ReplayFast.packedGroup 6 0x14c16f82dd044a3ed4342910e87030ab486b8e4903da0e0485b83cb23a90e0604781ed00da0c1420180831f82088411481c707ca16d4362866b221d0ab620782ad1c220e24745817f1fa63c82156c40f05ee08cc1c0838907fa37f4156871287fb04642d88229044a07bc0d3875b1ca50e2617b823323e2070c16082df05523d3467f438184663f4c2d88229044a07bc0d38ef91ce62c5c7ba42939cb2433467e840f05263e1c0bf8f0f23e2070c16f91b904490a4e7ec82f7198e1bf486f40bf9fe60bdc033808b00fa44ac14980bf19563e740c181811f8e3a2c790811b23d6483c7e78fdb03b60e247ec83811faa13ac80f4381879a0e0476a43899f8e060c74581811e4247ac7e781db0236483c7ed82f700ce022c81f40bf852644ac03e807f071202fc6408f2e855f07e40ba40bf80fe01f47f9912b05260ff41c48621017e07fc08d82f704660abc3b591df214902fe7d59089021e0bdc11980670f1a02fc15784db242e1c347f081811f1213bc2758f8b1f020c1c330880b011e14b46fe84b9006e06ac04e46218526422403f807d1fe644ac1c48ca303f63f840c081fb0c4114362e4850c8e6f13d42cc43fd8e6e0ff40fc8f2fa35e0604310c29d1ed50ff61c483fd1f56442c3108181236a43ea310c62121f50ff61c492130e6e0bdc119910b21f60c1479781811ed6417c1fe900f8d860f92797d10b1e5d1cde1c482f700ce022c8448ca3201e046c0fd873721be438481fc4e1203f1c648be90a48e6f424439b500f8712328c070908905ee08cc033878d017e0abc3b591df1fc206047c384df1f020bdc8df85e10901328e7d590891fc206046514fe184660bdc797c4691e5d1e3680781811ee90e2614e83888c434074270901e87133bbc0c19006852701fc8d3807f021644ac7f9807d0c420a4c3c690d100fe01f47f9912b0c421e3414e838903aa07b417b823308d23daa1c4c10b07113d0611982f7055e1dac8ef91b28f1b0bdc11984030f190a4e03f807d1fe644ac31082f704660a4c0f78f411fc23eac7b54fe18216100c0f78221034e42c27a0c62103de100c17b810b0442069c0e191eb21c63d02149c10b1fc20a4c1c481d503da07c484790b6871308840d390b704661d6c089811902ea3daa149c2f70466019c045838903aa07b40f8908f21be43842708719242e0aa416091f11ca60a4c163903ea11f0bdc1198067017e0abc3b591df236646d21c4c10b05ee08840d381c307120bdc119875b055e04643b591df235a3d066fe829705263d0282fcf8709c63e2a7f0c2f704661e36207878d216d1db6206840f23e2070c02982dd1f6a1a1420a46218216188484790d703da1db41828403044208a41f285ad0b6a433c0e883c3222e0f7c33083950d891db684790d703da46f4310810b05ee08cc03390b703c202fc15784db0eda465c1e58fe1230e417a1e5c2330796417a847c6210216103c84790d183de4752847c40f211e08cc0ea81ed21a2045c0bf8f750eb616c40d38224a1a30bdc11984691ce5423e08591d49fc3042c06f91d48c43042c17b829d211e0c1420181ef044208a40d383e5219e39240e880370786445c1ef864d06ea3f843b787050df21d9404e807b0f2a433428386210cbe4342867d0d7060a023c8d584db0b1e433c87d50d7a37a3daa847c29d046642dc82f829d216e042c1e5908f01be46ea847c29d216e0f2c119810b0442069c84743cb84660bdc157876d0f2207841f583cb06ea498477781ed02f6045c00d90d6a37b05fc777438985260e228ddc2f70466019c0f080bf055e136c3b5876d23be465c8d9918703da07c48dacf8709c23e228c3c08f044203940369186a3670ddc3b74ef9823205fc3ad8ef8a2ef06ac14b5079860a0d12234c11908d12cfe34886c48f1b1e3459f43899ca60a5c81f438187020e247f4c439086e19fa7e9c1ed23a91ca61e0836a817f022c17c91e680fb01fc03e80bb853a41e203ecfe9017a02fc0738ff300fe44ac07880f501d202ec6558f9d1fb2384403e8e8b23e2070c16f910f082a089203ec08f00721ca418281ef10163f847ea86f900fa121c7e98667099e16c429447299f9e1ca47908fc703da32ac20791770452071c887472986ee04543b7872902d102ee7f4912b01d201fc05d841f853a392205dcfe9225603c4073807f0176107c8d7840303de070c110441f81763fa489580f501e23fcc05f807f235e08cc8f881c305820b7c154876b2342477c3b783750e26107c67f9263216d33fe2078225237a443a20fd0df083e3e1a05dcfe922563fcc03f80bb01e233fc8d7c29d200d33fe07a829d1dde433405f8117046602f467f81ef0806039c2d88226a02f204422f40bb9fd244ac07a80f11fe608cc05d80bf00ce46bc750901d022e00e4157876b23b6477c00a842300fa46fc23685e12362405a8d7cfe9225603d405d80bf01ce3fcc03f91af053a3bbc08b80392365105620a840d0d5d46ce1198067055e1dac8ed91df002a01f48df842308da17848d890c48dfb08cc15686fca36313cc90451af8466437c7878117055e1d6c3b581a72342107c7c39177219946b63b783750e253d361ba8f4ca07318bc3624fe9a0723fa483c5183845e486c8c18278a3170d1c1b550399fe601fc89582f7231640e28d5c06d03f2039281cd21b053a0a5481c51a7853a)))) (q (q (ReplayFast.packedGroup 6 0xbec11882c7002a1dac154521785ea03b48db45718ae206923dfc4970c3e1e943df470b858a1c2c0c78003002210aa385c73d232e485c38582a9000a026a215c2ef08554aa60ef811902dd1c6603281e70e31200e21e867e8f2b06f40ad476583ca05ba18dc5e3011a08cc417924b10061d9418d87950c3d4a9e22d80590bbd4a960df815aa547087c29185b6a5430f0c0e781d3023a069257dc4fd0c1610f42584a039df216da4b3c967140624fc09c8a38940704d409d89b692cf259c501813715f54a7e871881c8a9302642a452738d1e1b12931c69107aa49ca92cc4470b9d45760f791f0a2571124871510b8b76333c89586129ec7129426b47c38b9e130c3e187f89e8316bc26c4cdd8696051c1b84cd1878602bc1734549836a45742a44ca78036496246bc0570171232604a80931ec523168618dbf090e432a461cd8b20a6121c82a47f58fea203a455c5d1110f442c3fd47cb8f960de2438c08f012609ac17447cb811e024c198878384be0b92234c25f06e50de63e588db0f0622ac9368871078e1a6c049809110361e1c6688c99194e0de417b823303be11a2438c8e10f06498c93680d5012600a4438828719a2332c64c8f4119b921c634786c70c66234a3e5c7830f96181c44388d71196035c06488bd0a62145404780931c9641ec16282c721320a5481d47cb91560254048889d10e223142b088c3109e1f2c2c0857b11914a7609b8544a5370f1c3635299859238da94bc095012215ea94ac2f70fd94a4e32e85309f4338241638fa0a51302540498ccf011e00ac00c9288a523112c2e7528f8b2e1b2a946ce991d0606ac6ee528b827245b2944c46309ad4a1e09d916da2da0d5a942c8270d311e063f18780a507098c172527f8776023c049833905cd49d609a83568f070ed43c188da913b0ef4047809124e91e0e1d8884f113a49fc438813506ae1e0c3e9854511864a063ea88c8a4ff22740478091077a1a7440e877d06ae04bc0e8527d849a43e293dc095011e148426a5279812a02442c5857aa4eb08740e747d5812a024493a47cb82ce04dc2ad87cb0a891e161ab87850fa949de0478091039d49d629a857ca4e71b5436452718bd219fa6efc3bf1bbd3e5e1f186509c170eec04780931c153a6e3f185ce9c33025404991269c170cc41734ddf84be0ba237bc6f71bbe3a6c0d68e188def382c7cb437b86f61a6437b8826a1231a1c848526f8a621352936c02701a605ea935c6f50a8949960d781a91c25498e36a88e0a3570eec8d552618c4e19a2705ce85035e382a6efc1a90356377a92fc0570169496e12182450cfd494e88b83c3016549362d58598a493019c11786e2a48f13a421485e308f1490e08c919ea47b023427387ec83d30bf40f491b6a47303b407b8d06a46f08bc127522f83ea0672916c10b245307bc07252258af24412911c10b244307c4072521f9de2122c775521d8a0212028ecc237056d207e8029095216a11d60f7830508060f7a207c40f07fe427a13fc11903be019490391b723b21b948ef847504fd1e6640f8798809f013c88f52198baa43de87b869aa427194c906c3e310453b2e17882f51d9538a617782f11c51480e02c8156a3ff077c08c818ea3e745043845073a402026a3b6c0e9006e1db42d6852b034e41ca8f8c093061603926eac115023237528f5c129034947a637286faa33f01948cf51e784660aa28f0c05d0065477636986c4a3ab1a4c33f51cd884e109485551c985de08c416182a8a35346a419051c78c9e0c8a8dec1f3024605ea233c4f908cd468e0ec91a302d946ee1a383c106d946d60fa830b07bd46ce05781d2a35f14b42db51ad8fe617428d5c3310841469e12f836aa30f1b64357415b823a06720aac15b00360552895c30d0e2914be081852e88cf10d4904445d88ba007c2335117820602d2887c057099a10bc22f510b8f0a0d5287dc441098d438e3f985cea1c3112c26350df8f9a150a86bc5350aa943461358370a19f197430950b788aa1552858c33f082d429636d86aea1230ee4357508f868e0dba844c4550bbd417e7f08544a09f16ec309503f843a106a80fc4a50aed3fce29986989fc31f4c41286989fb71b7419f84209fb30c2c1f24fd3903a1a627e7c6830d5d3e7636e86ae9f1711042e74f75829615527b5c5bf0b7a00ca7a6c5050b493cbe29a8576867719d42bb432986520cea790c6310c5e039477c85270b6d3c3e31880e492d31a644b483f09df3086c10b80e49d1705341b842cd86320b3272cc13b0365394e133836a9c3f0f1c1f84d17811a021c68b4dad8662106268bc513098933fe044808719fb081c0d8481f903e1a62663c4f50a4e0392655c4fd0c89328e18591f28f57019c3d587a922fa00368db800d2495320604684e90fd92c5e04780ff01c9202e02b80b28f1b12cc25b842f09b11db6086904e8eb707c408692428e2706bc04d470d8b82184a37ec6fd1ae603a470f46fd81e203ac68b46ed809602ca310c3070cc216d627b864487fb02442c7858b01ca00840cf43cb83e6048c0ce43898cbe0d121c0c09b1b5a083a16ec12903390ab60f2837702d10a4e2ee8460817704740f581b7033901fe0ce81a1025615da03ec07f00fa02ea05fc6ed249501f603e807f1fe602fc073912b01e203d407491af05260ab47e382ad070239243b691f10386) (ReplayFast.packedGroup 6 0x40dc01d822f24361bec37f86e90e9a094c107835302b13e363dd92ed1f1a212a809d00909124012808d0110912404a981c5531d714b3e87385b1202942a614e90a8a0474b743574fe18ece486a7c6c07100da009401080171fc2154c231815702a61a0c96185b30b5e16a481181811f0a12247c65023a046122480d4fe180e201b47f0848921ca3de42d593029fc33f848738f7b0b5606048094fe18b4e16c47be818120293c5685f85a721813c161b286ae9df70f0c4474eb78c0614c2752c441123312343d988ff90461a623ddcf070f7601c477686a71d4a24647cd88fe9d4b1eec03580711a5a01b47388f0d0b563a7c0c08eed0d4e37a64318f9b10b122be4598025002e118442a85110c06218243ec0711d123a7c0e58fe11bc51eee43e84871e0e1eec45787bf0df922be24480d9019601bc0368e751de23b1c42d81811d4608a41ff83ab1df60ddc45747bb90fa121c24487bb0b4e324a3ddc06d1e2a39dc78285b11d4a4b3c0789305097213246f48f111d1e139421492f70aee125c2a687bb22a2476c90d8eb6a60b03740658025002e14b423085f910bd37a607884b9099e37a48ccc1ab26093f860d588409f2301ac0378d2305e23d6614e8d249e273f842a34f078b3a4bb2780c021002e1b74773c6af21220ef40a84ed18d3e218a762c24900de01ac1514eb98042005c0ab81531d6b1a1c9614ea18f6a209263bc06b18ed322e038806d00c2322c6fd8f611c823d62645c0f10302201c0ca8fbe940b0a6475a489781b2032c11447bf804a005c342868308c6322a37ec0dd019614ac29892b90dfa01bc7608f070bc60bfc27684b90c9a1efc98b8f008f7f01bc76086671dba03cc78382ff0972193406d8023099632b46f08087112e0adc76882c5237e281440246fd8972199c32684c9099e32b43df92d50df9225e06c80cb00c2008416083c30776067411388971d2e376c7738e81006e0bfc415489780da018407982f122e60c843ba8707100a375c0ec8dd28f7f0364065806f00da01840108ebb1cca3b146ec80f31d96139401b87bf05820f0c1dd8cef033a089c0ef81d91f211efe03780db00460adc30b8eb9058a225a37ec06d00c21bf473c8ee71d4e3c4c6f580f305e206040ec808d09ca00dc8cc46fd80da01ac03084ed0f7e1bf47508e731dc237940c081d9010e00dc03c91db242d1efe272842905fe178c3df531788521efa98acf67262706048015311897201c4037806d00c2121c01e90551ed2401484a82ff01e2076403c86f90df61c0464087070dde431419184cb040e0274723530fa18e4c3624390bea2a3009400b9150a6170724058530981b24a92983d077058a4252982c03723e6027265fc1af197d3e6e34f881b0fae1562707ce0f1f3606b470e4e0f835e06a470746f58d3e1bd42a1530383024042980c4a50c25468e1bb82fd234531ce035807118e54bfe05784d8a5fb08bc95852fb8aa615b297cc429092d188e2f18622a5ef036401081a4a5eb07040ce52f3853a19a2978c365077a0eda6a9c06b18d123de3be835490ff23cc23988f690fb01ac63148678d0a1abc06c80cb00d6008400b909108160eec1de80b1033a219c439c8691a3e34040d58d1c90d321a468381ad1aa521a60d781a91a09219e43f886910ce21cc34f8455103a21f43f992ef849a1752976c5fd0ad54aee06c80cb045222c265fc09d197e04f295bc1c70d5d20de0358087011a20dc68884cd1b713bfe035806d1a86077c0ec8d591ada06ec115485385fe0bc46df865f1b4d17f606c80cb00d64afc95b86a711723bfc1148853091212146da855311624b8c2fe885e90a71a9c96088529dff01c40358025002e3bfc6db92bb25c93bfe0358025002e12242428efea5d74b946db52e9a5d222ba973c3bb0672108296fc5471d373a6c3e852c989163de295bc8ad257e214e30392e310a53bfe95d8db491df01ac6da48b380e222cc244848b1dfd22ce038806b1a5a121469548b180da01ac96f48ad8d4e22b495b92bf01ba03642cc88f1259201ac2448dbc915b1a9c95f8565115a22e4244848b00e201b47b490bb02fe154c77648ad916222b497588ee91631a9c95f807100d64b9c28a92ed25d622cc2fe88b108e636da975c16725d54bb63038904a5d71a9c036806b1a854b9e45792e711fd4ba628a88b2a5cf01b403581671a85057e0b1815f0dcd4b96244848b21754b8e42d851510c109de90d86f904ee1fb296fd2db25be349c036806b25c305f46a152df80da4b6c0358d6ca5bb008400b81530782055a96dd2db0302060c73552db9d3205fc79552d982fe3db296bc18120154b5606c80cb04520ef411152d381b2032c1148223077a0374968ccad0a614b3e0bf81811d494b36036806b1a9e35dc0be8d32a59736f47b7817f1de54b2603890c8a57f1a9c95f51b3878646ca963c77d06ad4b160c081831ce90d0e1a187e68e3b04f438e8078a5870f0435752c180e201b40358f691b6e0604802485f90be214c2398858a57f181c06e80cb0a6233aa95ec06d00d63db46dd818120114aee3028462a57303740659292a56f01bc03683d507314ad609c8544a56746140b652b185e220ba957c22f05fe492a025c04b01fa447a956c501241140e63689038a4670c3c91952ab899a1dae21784ae85f7045c0d6818e85531a4436342318082)) (q (ReplayFast.packedGroup 6 0x34c468d86eb0992133c0f38d2f1a020374065853100d601bc69180612572199c69a8d25248e1ea490b400f800200ec275800b00da01ac2448d1b0aae003c22a85170b3a44a228bc06b0dd63e440368d1b03ce12e403085170de203ec7ac46f18de2146228bc51702b11bae043808d1a021334697415980d63e440368d1b03ce01842c3871a801f00ec244800b00d63e44353800100da346c2ab81e700de348c25c84eb02b21bac32685170c12178414c87ab1a4211e4117800f105d1bae03586a700da346c0f382531a3e03e428c87c50d4b1f742c142538402216448381890e664a120acc025002e118c005803b00d6122435384b90882000406c80cb0b3a167c68f82290826219a01dc00b000a000406c80cb00e205643528f0b007616742cf8e9f04524b5420986ae807701c40358d2d10fa1a9c0368e7103ce138407a806f1d86018401280170e721bac8db871b0eae477c3e4803b08c212e428c864d0c12178414c924b045e3ac201dc5cd0bba3ac401d822f04a620a413c83531d3e0dd41bb83b707fe3bda39cc07100d634b40368e7118e23a7c0c088af00e201b4738806b1a5a060443e81e701ea160403084b90e72378c2668f090aee48f429a86f922a2486c758473980e201b4738806b1a5a060443e81e709c203d40308087006e33bc39c87de98e31a9c002858101b2032c2b4856b0a9a16cc489c5790d5e102c0dd822091fb08bc13c487d80de01c476182f10fbf0a7476f46eb81ba01c4043808d1bc64aac78446a58016154c98186a50ad10566005800102b216bc981807100d600142d786af0b62167406c80cb00da009401080171a5a39c474f81e703021bac929845f0ac221f40ce806b00e234b40368e71030203c40378ec301b6008c0d383c3077a0f0410782b7076e1d2c7598ed28dd701ac0388d2d00da39c40c080f103ce16742c080d9097213242678de3006e1bac744807f034e38c2375c181233d0566000858100160374065852b02b213242b280050a9a15dc26786eb0a0a110448c89128dd701c40368e7100d634b435286af25ee4b5443e81811d3d056697d86a52605002e00280dd019601c401280170016056422f84630972133c3758eed1c8e3adc03580711b6e03a42d885af25824014357930923323f12375c00b004a005c0ac845f099201ac00280010b0201b43758d271a86155c3ef85af0d5e4c242bd88fc8fbf01ac06e80cb0a6245443338ec51af91bae375800b004a005c0ac84630fbe03740658eb68fbf16bc75c46eb8016009400b815908be133c25c800101ba032c037806d00c239ac75e8ddd03ce155c01b80e922a23abc2388ed90cce14c42d888b110b105660058005000201c403685531dda39ac2ab81591d3205b62d892d282b301b4735806b1a4e060442c400b80e201ac00585530027349c77684891de1002e035800100de01b4030815909d61f7c7788dbb1eda41640f3855722a24b7481d92bd201200ec07880790df21bac391816d1012002c009827708f11f7e0ac806b091231c22c3c7df0b0d056600080711dda431c96e90050b3e056296ed3030b661a8c2b6415980d601c46db92c102b240128f9c55711f9467e0789198a2f7036c06c86df0da60f9a811c4eb00c2079c2ab8839000703cc17887ed233e1be4001807892131abc369890899ef0a640208d20920701ac0378d2300e234b401280170a4219742308d350bf2178c4814cf199ee122c678501b8042005c1df83c302a13f862f192ae9f1b08cc4174781849a0d643c085d49b4b0b246d284709e0f0bdc8df4f0581b603641ef4ee781e601c403790271c5e00ec16491f3100936964238165111520d617881d900c20ddc1f68279106a45ea0e2c021002e0d940e281509b0f032c00b92530d5d11c6178822f059211c268cc0cb002e4c2a238ccef013e11c438491df249533ee037806b05e20bbc6c34c7981b601ac01182c1056e31e468482c31a1931e616282c91af131de48288e50632222a3ddc57d0b350d9e1638d98800b009400b86850d06118a000d2ed0f7601ac1b380010b4e16bc6de806b000a0a746d8400580d631e401080171dce0012636c375010e20b2002c6a700d601bc6cb8c7901b60184010801700464c0c6e586af06ca05441db81a7078607241ba8d19056e010c7208da480030d9c3dd806b19f600046e88dbd090a1a9c6e585530ad100063dd92ed06ce33ec2d585a918ee1214035800500024c0c6da400580de01ac9818d8e8003137c6368001000a4c0c6f4806d00d6018401080171a8e35bc35786a703b203e41b28d9d02a20bdc97891b706ea0e82636cde90d5e1a9c6368d9c9bd3008400b86871bd1367606d806b0042005c011836525ba05442a983c3056e3672636cf05053a31b2782c4df01f635766ae86871e09357611982f7011601b40358021002e055c0a886850aa61abc6a381bf25e235741ba827e9bd31a140ab4c6d80d636a46368553204531de1b38c7699f731cc1b3d2ed0f763c1c038806d1f1a122c24383670ac237a48748f830b5633ec80c4de980e201b42d385b11f0a406c67dc1811bd10d9e243848b088201c41b385a70b5e33ec811436780e201b40108017261e43a47c185ab02ae054c80c8367034e03c40c081d91fc241120acc025002e118c2e680f100e201bc036802109123da482a81d922a2) (q (ReplayFast.packedGroup 6 0x35d22c3c5870e37021c17880ed0e351c3e0ac800f001601c40358db71b6a35b424285b11b75056603a859d001e002c000807100d607740ac8c6f1a4e36dc6da84eb090a36ec414870f1a221eac40c470f8e1e0374065806b00c2008404380eb00861c6c42982fd0a5a36cc25c809d034e06ac41ad22f1ab120a603580711b6e01b46a1855709d6161a0acc075001e002c00080db00e201ac030802304fe05646e48d2d0d4e20a468a8043106a0d9480d883b053a069c9788dab056e0dd47208d9e906b20a41008581103201ac0388d151b9216dc6e686df0db6130414c84d9053a23e447182eb1b560c64444482980d601c40368d49040216043d588190b6e373436f84e101f20a6414e8d811b5608bc17888351b8645ec1ba83a704f220ec3ae81a70f7a06f48ff8d5e903316bc35747aba03634620acc0010016003c03a815904fe1abc2d787df0aae1eaa3efc06d00d6351c3e2c4851a991eae005800f04fe000403a815912110d9e03588b31a6109fe0358021002e1a1c342815718c1056606d806d00d6018401181591a8e346c1b2883b0d4e0a6480d81a703924bc469d829d056e340c1ba80491a82390469f41598532155c2c082010d5616dc27581dd0b3a032c00b827f053a494c265815906ca072441d415980d6349469780f7011a056213fc6a704fe0a7406d806b004634946bd8d0f2036222c15b836684ff1aac03580f705e231e40af8d2b1a2635fc6ce80411ab9057e06c806b00c20084212888b07860efc41d819d1a42340468e822f0092021c13f815f248501d6007800b000201c4037806d00d636446c58d3d1a46363c2ab84851b2a16bc03a901b0532346414e888b18f2362203ac06b00de31ac357400f80e201bc036800f00ea122c3d590551d863d2c8348ccd241616c42d78fe703021abc037807120360a6468c829d108e409c71782c920991eae03a803d001e000406c807100da1eac3e2859d0b6216bc3ef80f103ba20647768f6919c61abc414883b077e4a9468c87a91f8a06ac723483b8042005c0a8482980da01c47b480f1034e1ea240cc0f10b5e036c06c807100da20646468e7110fa1abc0c08829191a10441fb8edf0f7e3bda414c29d1dbe201c918837507be3bda40cc6a701b6008400b80231bd21abc1b2901b02a2346414e81a7037e4bc415b837519151f7e06d807100c2008400b80231d3e401465c86a70d5e0d9480d81511a320a740d392f11c3a3fe415b83751c823fc23e2c7ab0f8a482c007807119c64b4c80247c581ba1eac06585310c9a14ac03a803d001e00040388061040203c40ee920b25824ae4333807921964c4437c84ef05fe20ec3f647ab80ea122c007800b00021604038806d218e3c2c7c18cf103ce1a9c14e90ad0f5615aa3dfc377100d1eae17880f300da01c47c180db01b2071480c85b70302201c36f86d324620dd41f390dc838b07148dc47a983021d9e3b380788e731be403c46fd8592027a03ac00b001e01c4679403b8f6623fc431400f801601c40368487091200ec39c800f261e1bf47b3400f8912121c0058cf50e7200ec243800b00da16c40078e6f03023a72007c7390b5e16c4007803b00ea121c00580010f52121c00587390b6200ec0c08cb68f5312e4275806d1e5a01b40378f491bd2018401080170d5e0d9480d81511a320a740df8df91ebe3c7404382f110551ce601d8489090e002c905807100da4c3c66f8f6725a64c4a01dc0010016121c01d87338aae2162331c29d214d00ee0368c9c801f1224243800b00020374065806d001e216442f85571ef617fc296400f8002002c2438489001e00ec353856b1bd213ac06e80cb00de01b403b87331ef63d2429686630cba16c47808cad1b0e3dfc79683651bf20bfc2f181dd18da0eda399c03b0d4e15ac24484870016060467a85b1196d00ee244848700160374065807100da4c3c7b3803b0a561bf60c082538b62400a007c06d1cde155c007403b8912121c005800101ba032c038806f00da4c3c7b390530a5a408c3339092801f13ac06e80cb00de01b403087bf1e0639bc76086fd0a5a198c0f385b10cce361c74e8edd1bc2060404380028017009400b800f08be154c230803b01ba032c00584890c0614b4649400b80161a9c2b58017004a003c035845f0aa600ec000858100da346c2ab87330db6240c12985b68e6723cc06e80cb00d614b448285111a61145e17885e3107a20ba007c00b001e154c89d427780da01ac0ee81e71a71003e000803b0016003c28b87330aae1104353827709261ecc41186eb8d3e241a13bc00b000200ec00785170e66155c0f384eb053a09dc37584cf19251bae03780611bce37646ed84c90b6237946eb808d0302000a13bc4eb09721ccc0f3829d0aae01bc030808701d21bac26485b105321ea475d8e971d5a1ce40c0921b04ee4aca3d4c0e9006e021c03780610f52060400180791d521bec1648707013d1ea603780611d2a11c4749473980c23a5c7708ead0302206491d921a8dd71bac7714733897201b473a84cf0b62374c73081dd0e660a74734473380da01ac68d80e9006e01bc732806108e21bc614c8e628a2f003c035803b000a1104000806d0a2e155c68d86fd1ce9145e00780010076001422085170dfa324a208c41108111bae074803700de3b1c03084711409145e03584eb00da) (ReplayFast.packedGroup 6 0x1c47b480dd01b2032c03085b103ca14ac29892b91c8e132432686672196021c07490c500f2425417a84e90df21bec38087ed0e0e1bbc0f3832321920fac3b641e98196009400b80b308be069c4dc41e5800a0374065801719a6133c929407786f600140008c7301860a7401c807100da05b4353829903ca05fc03b8f831ec23cfc2078f7303d237ec42487030372045c78f41e980da01c4037817f1e9600e40658061010e0b2413c81a7026a110c91b8f850eae13840f44279859208bc178902d07920fac384875723be48dc13c835306ea0eda381c06d00e201bc7a582f1000a05b47c180cb00c2005c42481b90e063c7c39e91970112078437787170a1613741908f810582133405a484981b2032c00b8221044611ec058470380da01c40d381b91ff63c7a207c06d00e201bc7a582991e7e08bc178800501b2032c1ff884b04420dd40d382790eba1c1c1e482d31bf50f26164809a83cb31cc00080c3053a01c41bd86a7007201b438180f500f21be439181e507923d8408a82ad081e427c44b884b0b560dd485781e702d107960388299053a00e4037806d1e96413408a806d00e201bc7a580f51062018403c86f90e46212482e82f303ca1fb428384dd10aa3b9c2669066909301b4038806f1e960ffc425889706ea16ac0b481e720d50f2607a886304020bc489286f90e021c8c8c886ef053221241ba86991046209c3fb879f10962144117924b079217941f891c687934644178822f249620c403085e5238e138c1e487ec90a301c40368f3f207a0454156484b81b603641ff83de909301c40368849230609e41d58f3f0022214415689688e070dec3538ea510c50dee639800101860dec381817f10951ea618c83f48e0701c403692c91f050dee0b6868520650b4e06c80cb112e08842d992b68187030c0388cba841b1b3c35740c3800231cc01c807100de01b40788183041a0b4c48487a90182030c0ec81db1ed23d2c7c18f61091620f48928f790df21bec37f87030d4e46448bf86e90e9a1f2410a8a3b0a8204f4008827906f6218a51dc06d00e201bc7a58025002e454422f84631e7e12e42e6822f0a320c6412847a998e600040c180f1007201c4037806d147641a47c190ad022a449437d87a922fe167409e85410ac928ee6398001030603c401c883d0ecd26e62a0813c92130b4c63980f1000200e4038806d137220f414e89091ed120f62ce883c93730834038829d218d0b4e1068c730002060c07880cb00e201bc0368017034e06bc0d48a3b20d23e0c72a8fd703b202c41608c6113720b4c822908b243608bc17b8cbc98c3008403680711f0601bc8348c61246248bc86e4a3b8042069c06c800118e6122c0ce8a3a98c301c401082f105fa48bc84f4a3b8352069c0c180f100e2032c037806d00c2005c7078fa91f8a3c7c7e880b303b213347ea829d011a13747df8a05a24a0bc48b8490983b21ea2481c83d10f5238e0ec80f10f51219e06c802125e90836639800101ba036c06c80cb00e201bc0368021041a07640eb81db03ba3da47a58f1f1ee63e1447192f707ee0f940ce858b038214ac29884b910cd238e10681d900da01c40ee8f850b4e01b40388c9f10fb037406592d0841b21f410688e291ff1eac47cd2012249238e06e80cb0a6232b4459c6850d02158a106c0dd019621f429584b90a6231cc000818300e201bc106866710ce415482682991dcd219e333864d030603c401c80db01b201c4036806100f21be437d87010e461c1c37787ab1bf638fc409882105e20c8c1ba8e5107d60f7a106c0dd019621f4298852b18e600040c180f10072005c01184cf0996219c03c86f90dfe1c043a686ef041a22cc17080b10782180c13848b38cce1934078803900e201bc030865d1166238c833906d05ea3202471c0f101b6008c178832105820adc47148b380e242ac04688b291c70fac0c180f100e20fb41788321198a0bc406d80d900e20b0c8c18a3b210122ce038806f00da41347b090a3206204548e6924890fb31cc000818301e200e443e88afa2821d2a43ec59d18e600040c180f101b201c4010820f034e21f40ce8e0e90fb06a40d380d90196008400b80b3099e132c433887d033e032c00b80b30996206433785a70aed21f60388ca91031219e06581a7002e02c40d4818301e200e406c807100de01b4030802105b20b840ce8fd51f463ecc7e88fa91e3e109c90d811504661bea41ec59f25d920ee17b91e68f5706bc3d547ad8196005c16b80b08467022c11986e48f5703ac04e471b807e06b409e470f81b200840dd819c88f34a5438241c5835e38c203ac03f01d632fa007c6790aa9002e34c8ea1091d000603a920b01ba01d406581c50a6214ac007800b000201c4037806d00d601846378d271b6e362c6a18db509d6079c2ab84252572199c42988c51b4e178c23c87ad0e3634442658cad1b72346418d82d91b350716007800b00e201ac0e28db71b6a12146dd436780e201ac13fcd6f1aea12146b841c580ea482a0afc4851b290566043806105e203b463c917480eb003c005800100e201ac03a81590e1e09fc0af8d71038a34b20afc27f00d6057c69581c51add057e03583670b62057c14e8d6a82bf01ac03683670b6234e42ab8d1f04ee16bc275827f05e21abc14c87ab18f248e40af4367890a09fc0358367038a))))) (q (q (q (ReplayFast.packedGroup 6 0x31bc0b68dbb044e01dc26f806f1b1616ac10e8dbd1092079c688841502b2369a0f4c0c3000204bc45892d500d605fc63781e8844f01ac061800102fe089c6888087045601bc6c5812f1162080403b80d901960184012801709be03bc2ee915108c212e411992bb044216ac2b081a71b7a2394483809d03ce1a7c38288270fda1e7c17882fd07e508ce2ee806b018600040bf8c6f025e22c411992d503d33e740f44233802e008c2d9847b212209c20f4c06f00d6030c000817f1b1631bc09788b100da4b54357840703d1089e037806b018600040bf8d8b18de04bc45880d9019601b4113422b80de01ac061800102fe362c637812f11620364065806d007e011c0228d111b6a35f4113d19d03ca1abc6dd85b30452101c36e81e9873236cc1bb92e8818701ac061806d1a8601dc39981e9018601ac6de85ab25d907a6061806b03d236ec03b84df000201b46a1811500de362c06d80d9019601846b6883103b203e441e885b044e4684156881302d636cc1ba846b0aae36f411587170e9a084c10783eb034e06a41f383fd1ab108ae418806b00da350c08a806f1b16018417882751b4e005402282951af9089e035806d1a8607640378d8b00c200843a591b7041e0bf40d381a9106a36ca0f4c06b00da030c6a1823303d21cac39691310f4a089c6b6883103b208ac2ce85a7105236f2115c06b00da350c0ec807700de362c06e80cb00e2018429892b910a6199c4628da709da03dc38b422780ee01ac0378d8b01ba032c03885b10a624ae43268853118a13b431141e981ba032c0f485b10a5601dc03580710466030c0f485b12572231427680dd019614c43338da700de362c429806d1a86000408a82ad1b6636d40238c6f01b2018425c822b1a22021c0768cad07f63bfc11387ed034e1c1404e41e980d6030c03b800100da350c08a8d6d03b205ac2ab81e925d908ae06e85b119a6071c1fd822a84670004035806d0186350c0378d8b18de01dc06e80cb00c207946888233097213246dc84e5085207a429882531ada0dec392827b03be35643878cac86f71ee424b427b818601ac030800100de362c0368d4318de07946888233097201dc2648db909ca10a41298d6d03d2141408a80dd01b20ab40b58db30aae36f495f827b249a158c29a857d0d761c3c3574253807e021c08a81d90f5603ac3848705234200543f6827502d108ce06e80cb0a5607a6035806d0186350c03b88590aae169c6de41e581ba032c00b84cf0a5614b492990a48187030c07880f301d201dc244848703d242648498e3b03ca3fd20f4c0c301e203a403b848701ba032c0f486670a5a14c411984cf04a508ce2d88e1683d3030c07880e900ee12240658071002e33a4725901303d2199435782df233507a6038807709124c3c06180e91c9600040368f6d022a03c4809806f20b233a401c80db01960a5481d822f027e10541a280af05be46e4115413f8196009400b8461016a07a42e682c10e421d6412840c3800200e403c86fb06f6030c09f800100ee12240368f6d022a45fc383803901b200940108017081e117c0f485411c9604f438d81a70465103e06c802109721334725809d034e06b4119c19d1f9104fe0008077091201b47b6811500de416437d917f0df200e40308025002e43340468429249208cc81d907b22a217742a08461027a069c3d684d481870dec20786f90f6e01dc06e80cb00de01b409f8f470b6214c495c864d0cce3dc40618f5c827f001437d917f01ba032c2d8852b0a62199c6568001022a01dc244803900de01ac00b8023257e158c2a08455027a04fc0d3835304560eec13882a2881f110c000806d10621be439186fb00ee122401c806f00c240247b690591026076408a816b08d611bc20786e48887000403680050df61c1c03b84890072037406586ff0a56216c25c84cf0e02110c2c092bf228a3b42380cf2b0f5637da37fc6ff0e9a0004036859d0b5e169c35784431e563dbc0ee820f035e06a46fb88671e35110e00088310df21c8c03b81150886402c30fc1e70aae05aa221c001022a1be439186fb007201dc03780611012204c0ec846b0aae11bc372905b081f09d43f6437b8df21c8c03b8489090e000403690bf1ece04541bd85b11e2a400c2ab880886f701dc243806f20a6122485f86f90f6e0374065807100d614c495c864d0cce231484980c389da178c17a861e80ef000406e80d9019601c4037806d18e600e4061807719c641547b4817f06f64b9486385b10a5614c495c84b90c9a199c865909505ea03cc89286fb0e021c1c377832307d6089c0d38cad013a071c723437b800201b403880771ed231cc0bf80c300720dec86380f50e7201dc639800100da01c47b4817f022a00e4061837b218e03d420785ab2192079c2708443078e0804391816906ea207c038806f20aa01ac0308023062a0bc439e440f98e601dc03880010072030c0368f6902fe0dec86380f5022a01bc82a806b00c2008c20790c903ce1384221871d212a0bc489286f90e7b1fb4045808720ee391c15182d706391c7603b8c73000201b40388f6902fe045401c80c306f6431c07a840f2192079c270844301b2032c2018227034e1cf42a0871c8e7b009400b84630e0718142b1444380da01c47b4806f20aa01841cc90b505fa0ddc419877a881f1604976437b80da) (ReplayFast.packedGroup 6 0x58e2d5806b23e637420afc06b0b62169c8f98d76817f01dc05f813f838a15aa05fc0c3017e1a9c43140bf906200ec03b8001025e0374038806f00d6009434b885910be15a423585570aaa1a6433a86790a6a208c2fb83e30c3a2194316863310c212dc32886530a0a1214288815f1b9609d42d58d6e807700ec00080c30d4e05f4431844100ee217c34c881d0fe617ec2e7885c8077030c353800100ee02fc13d8163088204fc01d8492827f000403b80c3017e09ec0b1806f027e079414e822710b2169c982855709723fb47ff8e2301e608aa113c00100ee030c05f827b02c61a9c113427b81861a9c05f800500ee00040b6829904f605fc1698227844e14cc76842d382fe20c401c811500de16ac42c846b0aae41bc82392490df2449414e90b284f7030c002816d0d4e02fc220807700d6124c3d9882304f600141f992d50d5d09ee2d58dd10aae1baa113c5a510b5058e09780dd019601bc035806102fe35a46ba81e5053a341c6b5803f2472089c29584b902c5089e035806f1ad201842ce85a7259a079c27585570b0d071639985fc817f01dc0008025002e02fc0be81c508c2215442f85110bf221820e2c001017e05f441e80f903b212e40e2822684eb05f424482f104e9071601f81c4844f000405f817d01861a9c431883d10b620c407c81d900ee137c244811500c22164239846b0aae1a64413879f0532354c022822704f6492420a874705fa0fbc109427b80de01ac23c422783b205f400280db00de01ac01192fd1a16365c13d85a90d5e33ec0b7c2d9056d02fe061920b02de01dc0618001017e16cc06180770912001403586af08160b4c62f40bf89be122400280cb00de01ac01280171ad2341c14e8d6b01f60bc405f8461016a02cc2e685dd05820f0c6b386af008a08bc2d482511aee1d642ab88390e3102fe244806b017e01141f340bf80d6122468384cd1ae610a425c86a709be141408a80bf229615a205fc08d00d601bc6b4829d1ad60bc407d859d017e193428c837b0f8d02fe035806f1ad2018430485e1053202fc6b3416f80ee05bc0128017044e118430185fb10fe144448284731249089e04b850509a905be0008077018603bc01f8489000a01bc035816f044e12e420992d51ad20a7414c8d6b1ace0bc41d082c90dfa19348d4441381de122435783f3053a0a640358d6b00de35a404b80611ace0bac6d243a1891201ac0378d6901de0184971816382c60f9a113c16f004a000403b80c3007e12240028115002e118411386af07420fce20988968743005c0128461012e01ac2ee829d1ace0bac6b582c9111e143c44442278b9a021c244806f00d64b546b485dd053a359c6b5822f05e20b24128875323224924236924a82df000403b80c3227615842a680ef007e1224002811501b2032c037806b00c2089c14c85b30b560e8425c86af02de102c14e8557044236c46cb8d85078636921d0c02501ba001406c80cb122612ba113c00100ee030c01280dd012e12240358017044e118425785dd07421aac36f85a90db60a743118d76874301dc244806b0002025c282812f0b6e15cc2c5886903962202113c48900d601bc6b480ef007e025c2828061097219942db829d1ad60a646b3816307e6089a0b1c22f05e21bf4238870902c60e82332c06b0d561b7c2d486db053a35dc14c862385d635ac2ab8c7682df12e406c80cb00d616cc2d586af081608840d381bb258602741db870906ea4684954816f03ce359223cc29d1b1109ee0ec811500de01ac030827b0ef6084c1ba83eb07da3c146c6427581f2076426f811500d6018413a87b9092e31d2221d2130d31105607c81d909be09ec3bd821306ee0fba05fc22f017d103e3d584e508521c141fec7a1092d0fce2b992f6833f15cc0cf43e78532359a156c089010e022c06d80d900d6008401182ad1a0a343415b83c303390ab6044808d019601ac00b886724a6132c6b042758e4a09d4903427b8e961d1c8d087ed04eb11bc0b5415f80de01ac0af8d8e8457045489286f90e460ab437d870700720184010822b013a069c0d682991fbe48bc7c7423383b2045411991a10e96083c0d7829d1c79094e07881e5214208ce30f90a883cb00140f2400d83b203c408a912505e21be48ed872323222024239846f001908ae043822a827f121c2448039022a01c4037806120223fac09f8e21010e03a414c8fe3045708bc115921b08d647a209fc13f05323f8a09fc06f1fd600e4030822f027e133414e901d1ffa023421491e9224908ae117808701d2486c37c8723232249240b5846d0182492a113c12f00d621a40e5884083d31fac3ce41598cea19f41d140c3800204bc06188b100d601dc03681591a86325c244816d25b10566000812f018622c403b80d9019601ac0bf81e902b2155c6de85ab045222b42b541e980d631bc000812f018622c403b88ef090a05b46dd4159845601ac061800102fe31bc09788b100ee0364065816d1b76137c1138d7d02b24aec11085b30b5636f40f381e9097220dc35781a700de01ac6c580db00c2008c0e383c31a220adc077809d08f2366a0f4c5ab0b6601ac63780dd01b6009400b802308be153447986af038e06ec1e18d110af2222c15b84bd095e0b1c6d0415980d6030c000817f025e22c4637816d1b7607a41f5806b018600040bf812f1162)) (q (ReplayFast.packedGroup 6 0xe02259c0671c8110ae076842a8933111c3e1447981f6471a238c0ed212d11b608b871a88d70c149164425807e1c4a20ac0f71041104e2728498833f07dc0cf440f807e1eaa1fec6dd25cd0fce0f6817487cf07e491943c981e648e21d0c10324a50dee074880483cb1b540f240f983ee03e21b3c30b0e290b4e1df8870855b18343b0427b8d9e456a13cc3090e2109de8459087090e368a13ac05504e1094e25984b10a6a09462178554849f140c18680e484671dfc1ab422f8a261682115c24d059d089e10e85b683cb0f5415441c5a41a1a7a0c3c67d073d05be08180b682db13f4186860f0c89057e36986c880e300dc038412b8baa1fd432940f9825615c206ec0fd0dd9036e026911c81b314d42bc40cb83ee056a061c67f102202fe2e28032817b425457e909880ef1b74334407181d241cc03c406f87ca2cfc1ef40618b8e128c3094047846a0a1a01dc64101c6190a012c0570161008e028911e802f088c23d8220801b007c8994005a53e1a6a000c06d00d60034061807700e2008c000800518ca005c69c4005890e001406e80cb25a2121c244800500da3cc400bc3f30d5d0006011807100da00340618077000201bc0238039090e12240c18005002e12e4012887d1e9e37fc14e87ab11f23d92012c017090e001406e80cb25a212e40c1848900da01bc01d8f4f099a0a747c38f6509ca10a489283fd0df1005e0c180f1091200e403680dd019601bc01280170a5600ec7a784610b9a177414e8f431eca08bc90d86fb0e0e1ba406c82510e4e37fa023c06b001a01b4633402380e20034061807700020374065806f00da01ac96a80bd0882121c02387df1a7a34e4295829d257212e46a08d5101ee0bc4276802310ce132c69b8d4b022e06a40eb8008804701ac036806f1a7a0a746a082f11a7203dc25c802300c2340c26b81af1056057c69b827725ee15cc6a740bd818601c496a806d00d6003403b800101ba032c05e8d391a8e02fc6a6852b03ca12e42648d031a9600fc20740bf80d60034036806f1a7a030c03b800109be20f407c82991a760114117829d1a820bc405f8d0310ce05bc69b83c3035221ea05fc83d000206bc1648efb120502f696a806d025e00e424480bd05323d0c79892c501e2486c37c86fb0e0e02fc8c8806d00de3d3c11782f1249611b406c8dff10ce3c8c0448117249103660d783c8817b00e4356806d01ba032c03785310a5605b432684b9017a079406c8f271bda0a7414c80e91e523c9416482f123521bf206cc1e501ba032c29584b9053a0a6495c80d9030603c401c806f00da01e437c86fb23221c1c3d58df11fc2380a06cc183007201bc0368def1e6a23fc79c40bd80da1ab40b680db00de3cb47a48183053a4ae47af8f7f05e244942f186f9232246fc9578f570e2a3cf2038c00d018601dc0008071030e121c05e8819000b01b40028c9a817b121c01c85a70b62036c06c806f00da071406080bd044e060c0ed81dd1eee3d4414c83f707be3d141ba9182844f02f403680d900de00847968f271e660794353829d0532078c6f68f291e4a3c5c0ce81a704f1071624380390b4e16c4036806f00c207147968f271e66079414e84eb1bda3ca404380e905e2481c3f687070dd21be403c82991e4a08bc16483c9026a093a0e2c4870b4e01bc036806101e2060c0e2822704563df47a48df909d60a744338f5f1e3a0bc4892808922e108ae036806f00c207942648df11c0237f414e84eb011a28146fa4227819601b400b9253260a37e20e2c18301e200e42ce81af0ecd061e03885a70b6201b4035800d00ee00046328d391a9e09dc40c81c5055a061c68141c589d601b403580cb002e079492988671a8e12e42658d37084a352c08b81a9092e46340c7418780da01ac006807100ee030c2d885a71a9e09dc2758d39000200fc07581af02bf01ac036806f1a7a018414e8d4105e2481c38383c9053234ea038c06d001a01ac0388d4d018601dc01d80050d4e000414e8d4101f601bc69e82f109be03640658021053234ec11781870d5e008c0af847b07860efc110819d076e34e469b83750352075c416847310ed057e006807100ee00ec002806d00d6353406186a700020a746a0806f1a7a0a6469d822f030e1abc011804501f60bc426f816f1a060b2444c884702be222a0b7c023019601b40358061002e219c05a80b11a6e13340e381171a9634e421481d70dcd008e06d806d00d6008c04580871a7e05bc681418781f6137c035806d00de34f42d986db0da616a46a78277030e178441f92b0830f01ac036806f1a7a037406d86490a2e35420afc47325621a6440d88250fae1cc40c381dd0ab504fe27292f8817f0a747b24071801a01b403b8489194900ee03687df090e12247bd400d80ee01c401d80bf090e12240af813f001a40442d581c5259d00360618077017e121c244803b02be01bc831800102fe01840068662827f01dc05f800102fe04fa0afc15f02da16c4459415f800202fc0bf8077027e000405f817f106201dc243803900760454061806f00c216742d3815f01e20714832800d04a608ca0e2c001017e05fc399807682bf01bc03090151fca079c2758557053a000c7fb40bf807600040618077025e02fc0be815f2415058e2428dd082bf1a9c03585690aaa14d40af83670b56058c24291f31b95) (q (ReplayFast.packedGroup 6 0x46c42684289873a0a241d14f058cea19dc0964f03877a08747ed4f019c7a15f228bc0ed0a2d35060c1817d1a813bfe33d867307393bee14082469dcf1ef437d4ee381a61662770c3bd043a074a76ec1fd07c936e622d8db89da707ac0d24ed183a6073c08e92029d8f016c0ab4ec5869e0692760c1ef03953ae63158e610cd13ade96d8d6d25c2349a759c5350afa06fc2aa4eb1a30204f2754c1110b1a0392753c50521d53a9622985370aa93a8635581d29d2b41c494c902a9c7b025471e4d69833235a2749c303057539be2cc857a9cc30c0c18386149ca30c0c15b4cdf819a337a0f9c1f302e939060fa81a49c7b10bc0194e31885e20c4257400983c20022711c0e3056d387619c82ea9c070c2c15f4e01887612ba11ac5550cea19f429c90f3046a0abe1cf82af07352bd62dd8af49a73033469c4dff8626192a6d7cdaf214e121c8564dfda02635b26fcc53d033237e46fdcca90af937e62bb85790962066411d4df1832e15e26f6c6931b9a19fa6f4c39f1bcb049c33f4de1819e03341f24dd98c3218ac15b4dd7828600ca6e9c349069600ca6dcc3c108a636e26e6c34d1b99374606780d10c952bd657a86149b9b0d3c0194dc989ea14aa001c067000536e60a68da49b63416c6de909b1ede201c8054da599ba0dc41a480329b4705341b94da1815e13526cfc67d073536265b98bc71b1243ac5cf4d9d8a2243aa6cbc3510cfd363634a867e9b132dcc5c1851117a1361e3468d74823f047c090867e9b0b45640e84d7781a203841144d75869e0e6a6b9c1ef07c92bd62dd861909fa0f0c13182e30cbe2bd26b8c6a7217d35be77c80e501464a826b4c53d0af12bd61e182e30bf6444a574caf50a1e2ba2600c51511fe30026b3c53b0961126e26a878d093644b26aec4412431354e3c684d49a8f3dec6a384891ef13546216847e9a7f059c239855c9a7b49f45614d3b8882001269cc0d10b3534d63698f210d8934ae291851b01c9348e0b38c988b871fcc92c40bf8b8602fa68fc44f0aa9219636e88649a33095c13280329a2b1e843824d1381f6193c17a91729a1709242e84d078da21aba65ec4470009300e225844918051fee3fd87f30f3e20341f78cbd0ca533ee36785f919f6165a682c7b50ff1340e145839e902f205c32c4d018efa1cba67dc6cf04f6140c2fc4cf5803a00b40ab4cf389f6165a678c4fd100612da677c7f90f6a124a674cfe924111cc639885d499c714442614b3f967e15f266fc0e10a55334e071830d0daa4a3a666c127079932fe34786c6997b18741e3827a902b1fac40a4cb99936015c0e8478582721e1265bc0d10b3132a627d84b0994b11142a14c9f8a0a16042d04c9d8b021b2264dc1cd03a203fc05a4c8d803a00c422f4c8b8c8a320634185b923a931e622885de98ef007c05584590fbd31d62f192b098e713d424e84d098e3023c04a80c901ae49ba636c52509a931ae086916e98cf05d41cc4c658b7e09642ef4c618bf61a52573c5130a2a2b9a62fc4fb09fa214a59fc4fb0b3128ee0f781cc9463140c8914a058192034c114927693a3024404781d0937316fc12349258a2a43c2489c1cd03a203fc11447df8fbe135a484c4d7020614c2483c43f0065083e09e9181041d241622a8903885e12c247fc5130a1e303247cc8230a223e5a479c13b06ad23c604c84c491df0c6432948e591ca23bc24584851b0123be7a185572089239682085571e7912d621784b490a71b3c42948b38aaa04bc8b648b180a602c2456d0e721d2121c6e84899840e168a2e2c6930b8a19fa44bc053020202c2447c0ab08ae1362119c135046606ca445c05b08c1222623981671ed1221e220812f0aa9220607b92fc81871a4c061487f8a6a21f602e887b80b2155242cc31510b121c607f80b090d311cc34c88230fee1792433c3c722d5219619f841890c70a0c1cc48618d260e7a42fc0df04411e163c292b490bb0cfc03b485b8a4216da42cc20107e921561a0923e90a71a243624851849a22aa425c24d110e174a424c5050c3a19a2423c0550171200e21d8802907f0264263483d8cea15e241cc055016520de08180b2906b10f42e548339d223a9c0d58dea906313c427e8668905713c4258482988960012410c44b25bd207e2fb8608902713c42984809840e080c4e846e787761b9a402c51520111f7e25b84f109b1094604a803302a20942321c64314411f1e22b8f748f870eac1cc47b787761bf23d6c11d02a11eae36785f88f4b0004478477f81c612da393c0df01c21c9a3bdc1f507c907a60f483f48edb00bc00f81568ecf04bc1ab47618d021b5c3574759a40a1a623abc33505d51d4e21e84b68e7b1b4c93947138a421b6c3894739865219a2399c6d50d891cc63e987f88e5b13f41868727857e00c425b4723821a14c2390c24923a11c763538d6c8e37487c6934713866a19a2388c53f0cfd1c3e224929e836b08cc0da470b8db616da380c66b0d5d1bfe28e84fd00ed1bf634091868ddb3fcc2d246eb8892150a374d1330bed1b9e19882ea8dcb18045e546bb88b2199613685de8cc707ac0724643840a2642320c3990d2918b62398a30861308f418482be8c47033c06682bf0bfb00b40ce45f98d121b222c3c13512ed15c619982ea8a670c34323431b85de0c6a28bc2f30e1508c6043823085270174149438181d6) (ReplayFast.packedGroup 6 0x334070852c920713c4481492f8e9e269a419c09912bd20be0c092c50eeb122473844e384021b7c2a985b70ec606bc0d580eb000e1d3c2714773833a030e00d80c28e9f318c642818103e6320a271c1af0402138a2f4ce891d1a122468e44e39926323c631848913523c7c4cf44dd823207cc741447183ee0672212c1fb02f10c7e7c88d411a490c6e72f81811a3904661008eb68183017401984531fcd001e10086df07d6167434280510046033408480fd020e16dc3b1854d0aa6001c0f98a2902ea0dd41d5834f005a00bc0898421082e0eec1ea839507220c7469c8de90afa175c23084a5106a17842f484710232030418d8faf05de0c7a060c1d71f5e075c060831f858a0c7c3bb877523be1c1c78384251cf9046671484790232075c7044479811602247024119823238d472e8e5709be20b208cc479105a38cc7178069023111e627184ed1ca911c62388e071c7e390c715808903ae13b417f882c88e33ef40eb831b83560946108818f0f7a1d22003c2a1000d046617a8772822f045408c40c3805e1182008c031005e2522003c2010dbe008c084805101fa154c770854d0ac216dc08380cd019e167434285410842105c1dc8471000e004436184dd07d20d3c096401187d637dc0ec8ddd1baa084c3a5874f0e3e1bbc06180111bb6379c23c8dea802306a400840c39c26381c23c8e148023251c497813d008a4742003c54100a2008c08480fd020e1b7c10085b70ec615342a9847108420eec1dc84171dc2158406880cd019e01ac1f5859d01860dd41f48f1f0d821b0c03b8007022e0adc417876b04a20044739425180ca076408c825104221d3c3778ed91de211e477a4251810e08040d588331d023a3473f84e32029045e100859d0d0a1504116823f24b6045c0ec8119105e1dac12881ab106639f47408e8d1cfe3a247e384e3063509460ec8211232a0942417c4d51902126a128c23f0ed609440b38eef1dda3bd49238ebc84a3251c8b6892e823307640be81af007e3ac41094117810e20bc008c1af1e36075c108874f0dde3d747b88f6d0c9e3ff2003c0870402105c34281130022094411f8239000e20bc08b8f1a800f001c043811884a303243428251006615f469c86c107aa25261a888108233076408a81191d023a347488e7b09c60b2468944dd819a033c064805100d61b0c69c83e90afa10bc71e8dcd05023d7c1cf867318e9030e0288023021203f408386df040216dc2a6855308e2105c06880cd019e0324035868509ba10bc4a486c307d237340968e3d01860a047af8dff0c1631d614d82469293008c08480fd020e080436f854d0aa601442db876308e21374043842107760ee420b8ee101a2033406780c900d61a14809831d04f208b492d86c112923d7478d8f691ee23db47a381d709be31d2417ce751ce239a472f8e791cca137c76581d7105d252604381d912923b647788eed1dea3af476584df105f178c4175013885e021c640878d1fda0fa46e6812d1c7a0a04809806503b2252476c8ecf1de23bb477a82c509be344a809c087202639d47388e691cbe399c73c806909be075c80ac2c51a25404e0d7803f1eba3d542598f469903185433d85c9025a094226ec2010dbe10841dd84170b6e033c2be8d390d860f541228617164111c610086df08420eec20b8ee1019a033c1f5859d0342067478f8573005a00bc089812907d2135415b846106ea32046678dd100ee404c043847100ca07644a48ed91d9e3bc47778ef5058a1374689494982fa2522238ce73035e3d742388f549ce739d47398e691cce39e425e864f058a2a6a4a4c1af1291404e6fb81d91bba47e40b44ddd82fa37727ffc08b05de0b0c8ba4ffd9eba3d5417783229ff70f0c3b04ff9922607b40e641f3824607ca5fac04d02ad29360828228945305e41e680cd0036447a4ebc9d717ea26641028a2893af3fe4526820313ad3fe6105820712913fde2178ca89fe7012c1514ff1894a15f27f6c58b0af13fae09c92c6808f0c440234fe780ba09c27f2c14d23753f8e33c85790afa10f46544fe189f612ba3fac6510fea173a7efc8310c52184a7ebc52523c53f561e984169f7f0ee47df4fd1895a15da7dfc3a523153ea61dd83390dba10727d1c05d1c7914be265852e837307ac0ce4021837207ac0ce8021162d3e760f7918e9f2f018c91342bb822e075c0c7424585760adc1228612880f101c1fd86ae8a67183c2994f91830606047344f8f8b7618527c3c8670cd13e1631386149f031f343d74f7f800222e264ec3c719393df67b792d71b793dee1de819c9ef319ec339839e9eef362c2f18db69eeb13ac2c24f738da20aa27b2c6850cfe153c1b84f61801e177a7afc60f0a0600c41a68245096e15bc33f85c50d7a493a23cc2f508f13d6605784d6844f1b7c113472d8c1e1cb2212c0eb084917e636785f89eaf046c1f94f5180ce468a1c4c30707113d3e19b832701c93c7e3698f1e9e97016c8a181528bf31a2436283130bf13d26026911e9e8b0efc8d34f438d1e18fc3634f3f8c421b2a79ec3bf0d5d0cbe19786689e6b016c22f4f338b2216da798c7bd23fd3cb610f8f209e4f04d48b64f0f8c5e3c3a792c49d0aed3c8e18392229e430f641eb80e49e3f162c2db464781be03843234f1d8c2a09e42fb4f17811e025426b4f15812202542be4f0b88ce)))) (q (q (ReplayFast.packedGroup 6 0x10405080eb000e000c2a0859d07d6045c03680870d0a00542d38763027a07cc21281191abe35646b1806909be0e141c38d5b1aaa076c17e9188827b080436f83eb0b3a353475b813d03b635141fb86ae827b00fc07582110e921ef4383809d097212f46a584fb0ed615cc17d8d36802b01040758007000615042ce83eb022e01b410086df0b6e2bf400a8d4f1a92077427584dc826307d403f40158dbe08042db8afd0a9a010407580030b3a0fac0f99225002a04660eb82110e921ef415d401581d6001c0f98041014201b401f80971dc2000c04383eb0b3a35946af8d591ac20774034842904221d2c3a487470e0e48f404d82ed0582046400a822d054e0adc6ab4119822604c41e683a513f9028607580070006025c7708041007e15042ce83eb022e01b410086df042a1d2c3a4871f0e0e04f4236809d022612e405085b715fa04640ba83cd03f225241d590b082330fac07582150e8e1f746a78d4903ba3dd2050c5a7241e353469b84bd033e352a036c59d07d603ac020803f0006060c4578214808303ac003800300da05ac02086df040216dc3b180a103ae07642f481f30eea39d2050c0370dbe08042db876301d60fac2ce82110e921ef4050882f03e6483c2f48113031d02861f5875e80831a1407580070006080403686df02d616dc3b180971dc2021c1f5859d1a6234b403484df0142346c0ec8041042224ec43b88790e8e04643f682ed063612e425e8d2f09f61dac2088ea881431d8c07583eb03e6483c12885e8808303ac0038003040201b436f816b0b6e1d8c69684731a62137c03480971dc2021c1f5859d03b208443a487470ea21c1c3f687c902c225041978519013a028402083171a420a54692432f812e3b8442288411a621b7c2db84b9097a14446978945085e13ec654876b0c4a1634197416187d603ac0ec82110e921ef40ae8d310ec6058408c831b097212f469784fb0ed615cc0c785e886371d243838cf7013905ae04b8ee102d5094608981d704a1084e27d876a82d708045198f1f145d01b62d3806d03ae077437881f31d1d01b607580070006025c770806d02d600dc1f5859d04221ffc3a5416b8b4e34cc57e8a2d1a5a155c68d81f301b228ba036c0eb000e025c77080030dbe0fac2ce868500da07cc2a685a704261bc4108816b0e8e346c69987dd09d632120b5c213006e01a40f980eb010e0fac10887490e8e1c1c04d82c102d624ec0c08e7709d6160c27187ec82d701a40f980eb010e11bc0b587ed09c6155c18d8efc89c70c6c736421383e62bf46968e71006e238a036cafd01d6001c00183eb0b3a1a1410981d704221d1c3ee806d0b4e036478691051e12139c2c2406d89c60fac07580030b3a1a14003821303ae08443a387dd0e921ef42d391ff00da075c7ba8e7689c703ac0018685000e084c2d3806907d603ac001859d03ae08443a487070e8e001c04380d9220a138c6998efd1e2200dc272809b0fda0b0418d44e389d60fac07581d709bb08443a387dd0b090c6e17982fd05f20c6c14e8ebb04f23b3218dc201082e0a3475e421395fa025c77080eb010e0fac2ce8d1d1d12018c01b85a71d1e077427582110e921d1c38387ed01360b04109806d1d0a0bf417c8e7d04f239fa109c31b1cbe155c49d40038426138c2a98003035606bc36f83eb0b3a1a142a685a70d4a3a3c0ee806d09ba397a036c06d03f247dc0ba838507220e341ca83d1004e006c0178de91a56175c23046a5835e07cc35286f183ba076473b46a583e62bf40d381af02d61a9473b84eb1ce11a9601b80eb07d61bc20b5c1f3006e03ac1f586f103ea018c1f581a10aee1324217890302d60a4c7348e631b8a3ffc352458383ea07cc03180eb010e0fac26e8e77034215dc2c184c912061e8c0b587171cd20bbc352c2f51cce183c73c44dd806e03ac378421389c6154c57e80eb000e000c0d581af07d616743428d2d1a3a07cc68d81d90b4e34cc27585570e9e137410986a50e8d1d3e1fb88188c3f17747f34409a4b60c720b5c3f90d5d000e2a98201000606bc0d580eb000e025c1f5859d09ba05ac68e86f7006e076c631416b840203ac00381f309c61d3c57e81ab035e000c26e86df08360eec20b81a707d615342d384090f7e05ac0ce81a30aee13244cf416b81d6021c2ce801b005e044c23084c900fe0754109874b0e8e468477680690c3e05ac3f682f91d9d05ae23784e509d605ac7c4461f9dfa187c73647bf834e138c1008003082e1b7c20d83bb0a9a169c20484550f7e01fc4cfc33f12911efe08784f1120614b42dd86610c29102608783031d260adc016819d034603842bb84a50cce14b2001c6df0d0a10244cf80eb000e138c2a98afd18ea06bc1f580028de30604631400383e62bf42a980870b3a0a3c3788efd1db634a477b8e6d1d7e077427585570302000a378c0eb010e320464186f109d634cc73b87bf1d911bc6179806903b603ac0438c8f1b8a1bc2647c06903b61fb438b87470f46084c0c08d33190b155c2c14c83863e39a475d8ee50aae13ac7a84c819a5a39c476f87bf1d8531d60d581af012e08041f58e8f1a3a1bdc74481dd09d6018c63a829d1d02371414c8e7a98eb0bcc14e8e8098c722bc109499f8b4e138a3a7c5530e9d24be08d81508e9f06bc0d580eb000e1b7c2b09091125e45b43a789649293) (q (ReplayFast.packedGroup 6 0x4dc82f4f478d0a429242dc6db10b53cf6053849a9e73162c4294e2f87761b747174f018cfa0d340ce8f009e6f1174231805709a93c8e8068f71030236fa788c4a108a2135a6aac4f71aa93c3609481b89e13129430c86170cf21adc2bb4f078b2a15ec2bb81f50cea1b3277ec0e50b263bde03f857a9deb3b94072859503ad3b962c986390e653b8e319870c8de31a441cd86f1073d3b7e25285190a7a054c02d80531ec53b6e30c8613061a1922756c6df21213aa62a98eac9be716c48144a2d80b628b24a5cea9129637ca765c10b045106160b381849d93016c2a9914302ad1e8e3d183989d87483c3d54ec185463afe187828687530ea48c54ebb844a3ada20dc41b0d913ac612688f6982f382433c8ff0980f143430c47a59d7e1aa43d28eb11d760ef436181fd06260fa41d58ebc9807300c6038447182d3afe3618ebb077a140c8868e0c9d7b0cf421049078296154c48347a58d861e9275dc31303fa403a758c6c303fa0c4c66c8091002a0f926a5ce570b96454c00e815085af14d425285190aa90ae62dd8e091b3e3d8c11b805505ae0ae231ec68f0b1e18f4362441b8daa106c20c84110d8d13a62748d4a9d5b016c3b684629d53025c4a58f3705923d4a749c097058a3a52748c01d005a054a747c30f2095217e067885e9d1b016c6c94e8b81fe02da744c62703c93a1634786c88ed31da43644e8396ce082c5a544e789e212ba24bc4e7092d07360e7805303993a0602c805503a139fe1dd83a49a033dac13585de906f014c41b40b381fe014c0594185826a0614680835698033fa423f48ff980223fc60e4e7d8b1a37c273dc66b08f539e601882b7057a0c340304e77894a449a73ac5c91c1139ce28986508eaf09843ab4e6f8c4e1b1a736c62b1eb539a61df8dd306e1399e22b85549ccb0f0c0e64e63877e434272fc3bf04be0cba72ec2e50e5a135272bc02f003e054272ac09509f64882721cf6d1de205fc6dd4cf383ee33ca71fc6750cfa0e7271ac6df077a40fa719c1f30ad61a341ce4e2f86721062715c5c10b761822714c08705de0b148b9490385ee240a70dc10f223538563438f3c9c2718747c74e0f87823a2a706c1fd0b3138262528618857302c4067810322920ae2703c03321e6347a702c103016137fe055845709ad37d633d8673073537be18992289bd7055475b4de7877a10726f2c1f51d81378e18386610689377e2659117003e20aa6eec0571c79376e01d864909fa18620b4c169230a486a6eac5ef243936b6264852c80f7122403d4415a27a10526cfc5bb0bbd357e0878d5e9b3317c43244d7b89ea35e62d385969acb182c6b1c579096d358636286730c25357e18391ee9ab7007c88f4d558cc214c26a7d25b057d10ee30a843a82f707e40bd4d4d821642326a5c427092d351634b856a9a8304946f247bb83fa1b0c30787ba820f01ac08380e481eb20448f0407b81ea01ea59dc30d09fa183c2588031057d240e0458f8c83b71324481413d96760fb40ed813c94c70f0c18e45ed8bda49c24f8c3c30146074a4f5c6d101ca3c3c81c84f50cd105ae0b5928c9297252c16382c31be9252e6f782c51e7124b6496894b13e204e44f5494b826a04dc531492d92a224b409d894a8def1bdc6a0816b1d3135061f6816b1db134de98a8db495e304e45784d3385ee460a698c58f207134be0fa812c9a5b10bc2314d2982123d220f4c20b03d2168a692d091077a0552690c01d0062118a4e8c14d0782274268ec5130b49346e04780931bbd344e22a8f169a1f3bc47578ed91d9e03ec8774d0d81ae034c04a80911cdd34263558a0499ef023c04986ab05d1324e16382c51d59323e047809305cd32161dd83789907035c06987d50ac2165a640d3071c8d067e707819e915f22bc6408d090586343a640c2c5058e35ea63ac33106f128f606a80d306f20f7a517c09501261862516c55308c5282606b8ee2933f0eec6d648af9a1a35e41648d9890f300c40178350801f1154007908890ef1a9c7954845805e14ec238c57d08e215da420c49d0b1215da193c3271e9e34ac24e84d4905f024c04a8cce8ccb116c33247ff820202ca3f6c5bf04b642223eec3bf04be0b8a099c13306ad0dee900837a8f93041402747bf84e60a8a3d1c2730bcd1de614286088eeb49fc1bc47638996040c278852c899f133c405475f850e0a8a3a8ca3d027228223a7c69307451d362e086148e970ed46d647498b8218cc30a47478d0a440a38fc38b0cfd1bc61ee8174887710ec2b784b68d4b047c01946258ade165a2f4c6850b0b0e6c1cf81f91bd205d22c1c6d507760f546d645198afa032c2bb44f38632194c1f7861d2535139600e908289c703cc90d44dd80a602e2236c105044510462818f2280cb018c03280691a910e9634286ae85f7214c7e0827a841f04540ec820e831f455c2a1416b85f605ac0c74387823a04842bc432f874e462a18dc52109a10c5e312870c85f706bc0c742bb8d0e19fa153c6751b3d094601d86450a061b2210ac30d057d0846279848083af1b5479086c8838b07140d681a91c35071670681af1f31067e6f18e9f03563a220c7ce17035238220b5c1ad1f2905860e286588007154c001413d84221d343bc4119805a0c7208bc02d02a10286015846080db00dc04d4041823e054200ac3bd039d001e92d82b68007) (ReplayFast.packedGroup 6 0xf3c1018972879f0f3c5b88b7316ca11dc5b392850f3e1b4c2c58165159e2db43ac831507e20f1c36492690d9619d45b78577203e0c6459d87dd14e9130e7bf8b6f079e2dc40b28acf16da2d9445e86990eb2209418a83190fd629d42d185a504be1f742c0850511720bac159901f2292015c8a844778b3a0f3c2b543ef884a46f406c43cf96e61b3c0b28acf0d0e4b0c4b983cf07d63a0c0b28acf044a0ecc65a43cf96e61b3c0b28acf079e385453a43cf96ca2dcc2c58f3916da189c5b787ab078e187418c83ef04131e6c1f188ee83d3059475a8ace82cb387c0b28b6123622dc4104877d06aa0d5c09d8a0d03d209343028b6883d32dcc367868103d1082670f8b6716e646c45b886cf16da2d9445e87970fca08242c085930b2a22642d08a0d0a0a0f3c13d83c707de0c543348b7323622dc4367868116de0c640f443cf9efe141431d862701ca22e425280a509a9082670f8b6716e646c45b886cf0d022db43d58853078e189c1f883ef16de081c18c8a0d03d346a4357416592e605945b38b7323622dc434486cf193905965b285350efa25cc1ab812f0aaa11043e08b6716ca14d48d88b7107d62db45b98e8316c605942c084c3203e214c3ce8b5f0c4e1fac68e8b6e82cb2dcc8d88b710d122db445b88bb0b4607a43f387ef0fb21e7c2ac855b229e458c0b283c705e609ec73783cf0c662dbc3c88b6b041211dc38b51b18d2e387c2b54f878c3a189c3288b6e89872d9429a8b6d16e63cbc80f849516be130c28288b90da2189c7c392689c3f3dfc8d88b7116ca2dcc369858b16da22f44b9928b16c214d4797901f092a12ac34e8b5f250a45b440e879f025e41bc3e085550882130c2828a030b6e18ec1008e1f0d9546c62b089730f0a2d828d4c3c314e9469e76981d282d303cc0b44dd79efe05246eb48f991f21a626a0cd4102e9418e2439062a3471df493a51a184d60baa8cfc6df077a47028cdd18d06e1463e0a6918e9b7b35b46de859f1b75466609b8820a32f1a140635019890e40627adc4491eb546560a68554a32319143624c9582ce32528c7ce0f231b19f42aa518b816a072a8c4c3c3015e0baa65fc6d3197d461e1e39268a30b05341e091838aaa19f41b65181a60219e480f517b9e42106a40fc28b103d3a8e3098619061a001a710c30b0ce122e645c8b5f0a262dba45cc50f0a2a2dfa000c033000222e40194427884a47dc3d541a9835206b40d58ea2835331ec0d48e208463109c11846638122198a0f0c1ab03c103be0778e4b01f638ea077c0ed01de4262354c6a90d5a1082161c2c31c4945ce1ef873307d13846043808d1c2145c62b784fb1c0145ae06983e4a2b743cc2aa5145a28a165a8acc6d31e85455e33f91518a7a14ec01951458b361b4c36351418216100c1a2513d8b0208ba89dc5bb20a63b6a2f2c61d0bc944c607084aea253111c67150a18b764282892c5270cd142c606680cf0b1601bc3654ee788e6067a0c6c18d1dce42c2877c5c905661852874c5a70a5111a61df8468a1cf14f4096424f8126093a86dc1f505b9327e06680e10a611a968a48c9f203d01ae035804d0d49434625590b29927324c63d50c581ae12ac2bd857d19b219e430d50b38b1215ea208c6c708221b22858c03901e2060c03c50af821e14c2856c3a7237542ae33e85370a72346470750a989aa009426850a78a863e0424650a184c6177a84fc5051e3d426e1e18a1ca12f0acc2e48efaa1171a442c5815e90930f6c7a147e188e61aac3f887f90fc21ed42f2884921d5421e2e48246a107029c172508183ee0682839c5130cb1397672e8668a0e3160444c40a18032028264ec7e50f2e082c8b18c9d0b4541be506813512e541b62a184411b3d41ae27e84aea0cf07bc3b45065811e0b9278cc3bb23fa3c6282ec02702a1414e31b870c95ff2b8450f813b172526f612a82610065161e4de858712c526f609a813715a51d464de8751026e04d457f49bd937a251c09d896a9fb33c9c4c44f199fb20b926abc2dd22aa0672403cfad1f263e9c78c88071aad413625284d4a08f177c6cf8fe28b0f161c50881391261161e09d8586a07f07d43b4503d822a01d281cc28d06120b92819c0c30aa940c6061847085f30bf417c9048a05b188c172502b90160b92814c9d3132a081c4a2502782e60a1c1888f8ea0472bec2bb46718cee19c433e8d4e91ff23fc675417b824a05ea7dec129034537e63e087ae908b1284422474b87761d2a669c02d1bf1145e06f8cd283c3078428b4f9d8cda3ef26aac10f1aa939be3688e6e9bc7043c6f145838756160a6f4c33921b518f61828f9c8a5f13c4297453389fa14ca0e1c6d30c7902ce0e180b288f3021c23c44cf8206133a374c34f1bd11a2e34586e89bf3006c6fc4cd387ae334a70ec3bb1c3917161a685c4a03b1b7c951501b885a10dc2aa501585562bf426a501381fe202a679c57319e50e3e01783cd071e0e5c7f4406d858a01b2807c057085e13342304dad89e236b27fec1f523e110161fc84050d5d026e07691a90135061e33a81869f834bac8634fbd8ce619ec6004d059a0a43b27ccc57d1f23070426a4f8d98be19127c4c3ab08371b5420d4f75a2563f4a677d259088e33ba74dce9b0a853dc61de86dd07493d7e35390089eb73a6c37544438c3a110a2dcc5b921113d4e14287c29ea3))) (q (ReplayFast.packedGroup 6 0x470605781cea37f0cc47f986e69bcf1b7c10e8de6a3770ec423451b18c6a18dc0724cc399861c3263ec2070133026463e51a99b9219a2152c6d10c4e0a9473751a78b2a1eac0fa80d896c71a1487f4a0d8b1e2d8a152ca0d054906161028184a34b0944363517b84061ea28b8cd410731458e0968e670001457e192833301c945764a485b6a2b71b4c2db89490ed14466342867f19e2153426850cd819e446285ec6cb03de01ba7aac0d101c2088279dc38b0545130612786c6897f37dc79d82c71ea912f6286861a897712fc26084bd09763912260d0bd0982392225fce4b219a12fc85f515987aa28f479051578b22454632286caa29f39040d2859102bd07468d381d094631b2451886c6a25f069400a50f390223dfa7c6c8530bf23e34797506f8d121b3c42985f920de1da23fdc7fb0b9d43161ed9158a15712947714859a36621648c44ea1862a462253ac3c314e9379675087691bca1b2284fc02305453fe60f98ff8a123280c77c80e50206074a51dc1f5147541be07086449e7b0cf479e506d820202da7bfcf7f22b5093e7bf824e8cc73dfc331504d9efe45ea7fecf7f22ad3f5e7bf91509fa33dfc85549bd9efe26f27d1cf7f21893c067bf8f009f133dfc7fe4ef59efe3bd220dcf7f083521567bf8854980f3dfc60349079efe241a734cf7f1cd134067bf8d009cab3dfc72a4a039efe280a05fcf7f017d39b67bf8e6c9f0f3dfc8d24ddd9efe377207acf7f01e93dae7bf8fa29abf3dfc6af4def9efe37ba703cf7f1c0d27ae7bf89ea864f3dfc1934ded9efe37b27a7cf7f1ed53cf67bf924083af3dfc0eb42fb9efe0bea060cf7f01813cde7bf8f4e9e433dfc7904f2d9efe3cb2787cf7f1e1d38f67bf8e3c846b3dfc11a4d359efe34d26e9cf7f1ba536e67bf8db89a573dfc6954da59efe36926e6cf7f1b9935be7bf8d6e9a333dfc68c4f1d9efe4572783cf7f246911ae7bf846a962f3dfc58b4ef99efe3be2663cf7f198d1d6e7bf875a99b33dfc66c4efd9efe495a772cf7f248903967bf80e49d073dfc8794e77852a19a270fc2070f51112e225899a9acf162c80f43cf8b163fb46b3857a86533dfc36886271c32129473b83cf1c263c1c158832922be3bf2709c627094a39dc98082450ce634c61858e6e99870aac2fb43cf9efe038c06880e1079d330631386d124d21b1433a86730d2215e48da8f8486770cec2624cbb9efe1a440af83dd1a6932c6313858b098a1e4493486750d223e148da8fec995f14148784c9d894a15ea567c691159d2db684f865096d73dfc34781c303ad2da61248b65825e423a5b1cf7f24f614843688591065219a43138f3d1e1d2d8633b867b069239bc18e8f8496971b44881866b066a4624668823716960afe15f821506161b1a5a5cf7f07861b448818335191e3344336866b0c4e39bc7ef82b10cd23f5c3624b3b8b823c7258cc3bd0df92b3e7bf83d51f1129d605782e88e733dfc3688d31198e1ce2506c30b048a25cc20442a5a24e0a947c249738cea38048b8912e917b1704319861a91773b8c30448b788b64a9c2aa48158172235c02985548ffb02e446b80551b3d1f9e730810106891f663e6906c8f473cdc8a4479b894a382430b85c10905195640a865482631294098857a80673dfc8a88fd100651e462c586790ce615dc30584c48e2f1a2429a868510a61eac06c8f2f0c16436c33f45a38cfe14367bf850c898b162c8ee44119efe095c68c85c722ad0f3e2558efc841308243d442a58b8e3f820f4c6d50d5d05961528e1280072dcc5b28b6d02ca2d2c36a83cf040210445b3858b1e3e14142d18b710d3220743e087170d961ccc1ec86750f223fb42bb8b5f092a13143cd81e90006056c2aa479b8b4615a238bcb7316ca10445b383cf0402168c5b8869910460f8c78f85051f0e2db22d1cf7f02ca2d2c5b98b6508222d9c2c59263079e080478f86d516da22f434485f90f5615843538ef512e647dc08781091d6e349421044c38c6649ca208c3cf02ca2d2c26186fd077a1042261c3cf16e207a4208ca0d040a25ca1e7cb7302ca2d2c36a8b6d16ca0f3c5b884c308221eac1ec85a316ce1e4429488b90e2e0ffc6754797902a39ca3c8c4a5203e15ec880853d03391c5e29488b91981168e7bf816516962dcc2089263163222f45b28b6d079e2dc43448ee503ae1eac10f897316c647dc64a44119efe130c5b28b7302ca2d2c5b683cf16e21a2477286d5117a162c2ca8b670b4642bc38b827b082218ec66080e51172040482647179efe3c8420181011982413445c45a38e2e2d945b98b630b162d9c2c0816516962db41e78b710c3a18cc3618b6b12e6168c3f387d90ffa453c2ad8b1902ba0eb43d1471796ca2dcc2c584c316de05945a58b6d079e2dc413d81e50ab232c4661864f198214a4252870d16ca2dcc0b28b4b16da0f3c5b886891dca2dac2408cbb0bc632bc0b98e751d7d1566340840689870f3c3038b70879f05945a58b730daa424456781e920de45b20f4cb7302ca2d2c36a83bd03d23f3c5b441e996e605945a581e9159e1b5434d90f924fa20741248a750fe61d1c1988b6123124a445af41e982ca2d2c5b986d5212105960b28acf0d0e0f3c1e086af03d2059456783cf07822dcc36986d109862d9a0f4c3eb16e607a43698e8312e507a60f483ce88ef1a1c35743cf941a) (q (ReplayFast.packedGroup 6 0x363a6c1c02f003e054a6c0cfb506e5088e06780df044535fe6c08d83090a35fa6c7cd951b1e12146c84dab9b56122c24490609b57418c8344039807200dc63d4da99b5212146d54f838916121c7c152e59d8210627e0cfc125ca4c346dd5125889e4492978c4550a514bb633d843ea5d747bc1b652e999aa48744294cef8a2233ba972d2e5090a36d28e9c0e323a54b9e047809509a544761b5836d00b24472971c4490e621baa2a5c5110a9528b602d8a2d005e054a970d1350e453e062a7867e8a97111409b84931f02152a853c473214d4b7622d814b21ad48a6689845524514b5e96b800ea5b31484506870aa5af344c22a8ea50fbe01547bf87ed0162034408184b722954b5670886910b16131477b84fd09620f3c969c02f03394b4634884c49bf714d46fd842f0af94b3e961929ea59b09241674aa586221b1a4fac9f502762a92964c4490005250e4a1916ca58f1a6c40e87cd0a864a3e222800298f3003c22a87ed04da3dfa169c093011e0ba2135c26b06e20b4c33d8c7885a709ac16983711cd219ec35d519b85ba4a3a731c26b1cc6150a710d1b50d95085633b82151c421b1a6d2cea52336116c6d248b996f22dfc53b88b921e14b1642a8668a587110486b52c18d1e4afe8a0867e9cc71514220812f1cc6177a95ec58b0e79398e33d8e62a577115486b4a4785a609ac5238e631d4a116c6e952b98ae607dc3d35125a24a0db26fdc5351bf60362512c20314494ad62298dd2a5430f3475b5295829605147a752738cea057a91ad2ff1c7a36823d4c7a91509489e9138152a44b145454b51bb8da238528cac3351781462e34b856895031a5c54085689fe71b443344d3f81460392680c179237a11f406681ed231533767e8919484bb099c12e4bf18da21d1a5e0c2e305d605cc7f94b9ba112344c91a800e95032c8454089830d32206c3eb8003178234fc5cd4a4999aa16da512ca2504162922523c3bf19ba34040a7919a90131a5c3044643948e20243218bf0a24b19f494a4a03a4f2280a506c58b141915c636d912480db03a4036443b89f610ea21ec679087909762b8825ca28319dc939425d93a20972780c52109b13a4e18291408e971b643a54cd3805e334a708c6d324490e360448e1082f70e340bd4d1f8a6e347a483c54f120d38a61a78f0081db03b471447bb8a061eea6b2c3151d2504f607b813c887b10f46b24d258d563492680c2d31a01291e510893f0416291a81cc51121e136e6124870f8d3e20743be835515b519c68b68ada8ae327446dc43b1855613420c8c0a70ae1049e09386970e1e097c1d891bb066219c41df81911f6a467c2b6467180a6013481c82a283230cc48dd83b1029e097c0c883090ce11e0e33e835d254119c67a2825f0546012c88f8783019e19c2387c5fb00061c3c0938e5f15032f3434786970ad62a045d2521ba41a12c4070815b243549ce33e92731fd94ace02d8464a563112422389aaa55f038490952ab8cfe20442a88f34824f17fc09352a98cfa14e429b8d1906dd110e224844716e90fd622183f4a2d702ac02f44438886262275ecd2b0b6d049e0938bc89b470f046d147cb81aa45aa221c203143d049e5e6868f088635141a383a7050a0e7c37881f3024e3fb45d2444388861f2c1dc86971d7a15aa953c26500b60dca951c67d2543347c94a529b9f16435a221c68f08863512540c6d30a6a162c7f6903f02bd13ce413879f10460f8c279444395022e945ac831908861312387cbb90d321c3c5c65299a3de34641b95295869247bc7338dd2a31f1b4c2c58f1f20cf419c0af500194322e347a889829e7f0874770811d002909be35582e284bb05348c7855504de097275ec6d31d79280e2c581c30da61cf431f8a029d7b0ec434781c31d79107679f841c9f8708142d24ee989ea13dc8b94de9840e34720c6cfc31b6640040c68ee890730eec41c8de88aff14f42ca819b0afd48a633c92291e9d4a3e0ad836ca51b4a3c132825725194a3e1e0872906e605246e9528d8782375c6e9836ca45b086491650238ce6408a12ec25d1d0549ce2c59272a4ef34e42db5273a1b6057a938c453069247ba2ccc1f70b3149be34180c6a29f453c0cb858b0ed141367eb819b0af93af620d904d1e5a3af26e4c0cf1b91495e2228c24a4a7111461350238cf2162c81184c4a49f0f0c7e7524d9bea350227fd2ad09fe1b12925cf8f199e18e42575249823e054a923c0a709a9491679b821f07761072921c69107460a0c8d24f7387b618c47b952418a6e48fe29c9238a47b1b7c87f523b84ce0cba91cc26904b2000291bc3d1073148d62de85bf23dd48ce26c8eb5016110061fb8400a4633d542db522f81c2140c11085b6a45b16342db5229828a155241cc83905cd1496292851d01c9489e8a9811ea44b1a441ee85910d911d661018758a44732dc8545221803602d290dc0d909f6483290ccd4b008107360e680b50029485e1228616a427435c3b980d8a41b14d428c4cb7819a32da905c6850a6a19fa902c04d0aa948063428e831bd947fe1ed80e4a3df053c8f751f981ca149c38551f383fa03928f8d2630a0607928f7c147000147a610f83ab23cf0cf420b51e38b1215dc4208227094e12ac41551e18f8e051400051dd828a3dfa8eac11b073d47361ab8ada841f05f410751c7895a184a7e8c9d11fa1) (ReplayFast.packedGroup 6 0x171c99245ef877e099c1dc86010bdd196e5e68317077e207c32d836f0d0e19dc33e867b1d462fae2528baa965b18145e948139026135a4c6d1ed1a52136232dc3b9062e0f0432d498b912e0d1408784d8903f207c5e648b9943e2dcc5cf8ee7178d207e18b83b907820efc2b58601143e2dcc5cf8bc708e6196c1b7867b06920d2c7119257019e037c86680b7033a067a32dc47d192a262225ac4b51fee4abc12945ef97a62dcc5df869910464a7c1f184470b3322e45a6423d81c603446e78345047a0a8a11dcfe9047633a21b9c59903a10c5e18b8687214a0dca2a3c991131a20844c5442d9ada4c648014373979a310c1b9836d029a1ca41338249025e2e4c5df8b730892151a1b9cc43085a19ec517928d003e0d2418b837304be099c2f79303095a196c2b08e2308ba4cc232dc37304ce428a1b9cc43085a19ec517928d003e0d2418b8da306e63fec30293031c46117497d933086e70dcc0978c431b46196c9978d9e8cb710b430446379ca20a8a31acb2d132e2a2c4d08bea8bdf0d8c12f834b03a24c0c64d8599816a03340d2442d988610b41b6814d25ed10b66218601085a4a344e88568885b18046218599085a46142b445998c0217ec33d8677062e310c2cc83730536207c98e834b079a00ac31a86371df24c5a2cccc430c02053499044bd897a3f0218bcc43062e4a341dc8a0488ef19d4339843e887319f49764317979a0c5c2e392fb0c250c5e62183b9062e28149464317988611dc32d8031087217bc18b860707722a0421b8598862f0c5c6ec825f232917be23b85ef0a02180424045ef988611dc21b865b077217bc54085998b3231422f7c477085a17bc398c2671b3d17be23b85ef0c11196e04a8435251911de621865b26461cc462184771b8e180401d4dc78c0a4ce49538dc708c600c4017843320c2097c91a8d5523114ce678b8f59251a4cde2e393339cf24372991cc430e624c8c32dc65b1d694c8e6218095251a128c01d860107721b8475a47318ad6181c99145998aee15f428185988a8f2efc5c987310a8d4c9676d80e324ad4c8e2b58605264a310c300803b26463d1412f93311b461172991c56b0c024cd4302932518860ee499192a708ba030c92f814d1fa2326c99981d2a6474c8c6215335819e034432453339aee3b4c8e28576a66319f433d843f145e4a3223bc3b90dc211da997c4411e254cb62e38dd8a6570c1c1a25329977e4c9e0028bd2a64b4c9c6218607012a4a343009324a64f310c04a928d085e46142b15325a5f600ea991d1850ac94c761dc931ea61f12b421f4f1397a63c4c5c952718ce637623e9cb73177e49c43fc87d30dd62e4a975c4ad1fae11c2830c61920c2184a94ccd9f1c7a3a8a253cd1f262611c42538252a4db2eac8cdc7d526264a625f9c20504062fca8c1ca1f17a63d445c94c95844a275c5cf8c95164941a606f80cd261d411633c8a2f1d05360686b8baa9887460c822808120d20a6c6c04b47968e059c6215069a306411434380cd23364bac35785a920d1301625d8fc11809460e8c1802b01ae006401383b901a60324110926d02a644cc2a98095011e000c98e8fc109ae14b2990c12f17a64c2e82f8b92a307460c97586d708ed49c622185cea307460c2b44e53a4e2394a8c1d30b06e60db48c1825704ca19f41a58e3d08e22eaa98fca8117a54c76975868721494c2e97585530a9e051c2b0800326160d8c68c931d0b5e0e9298ec6871f8210e433f85f30d294c2e97580030aa6053c343836b1ba64c2c5d2920d086a4c6e40c8fc0a633121c80252eb91c24baa936d26d262f3adc4c452eba5d62f32986c0cf050d4c0e6e98e7926054bae9758564a55b4824956846701c6485a6eccdd90c254bae986825704ca4bac7418bab262700bc892531181be03341a2530da61a1592987c3450ebd36666cc82a2a61b0dac1b9930b869247bc984d3051755388e2408e231d594c1e31c86caa60b12b490653038cf643746e952fda1f22e8a422c8451a1a000297dc4ad1755495e15b8dcea24b12b423844f989f2186a7e5c1e71f9543762518618a1b30a5420b50d58b8e186a59fcb3f0af1428e5df8249235a207434c8bd2a0d303645d55045809e447c02683729f07495c6184e9d98e21432743c4872089370e2448f689b83154c7a5487390e6370c243848b21b921ce86c8dc1091243520e2ccd900ed06ae0cf8873090e071463d8e9d03563a1a790c76b1db53a7e245848921453a7674e84871d3d371e4e8814d2249269605285309343059c4a5441d9e4210724cdc95712ba44a44a74513934a266c28989a09b87370c2428dc693a74a9c04a842f25d517c62f882a2935b4bec4e9851113593ab615590689bb70aac90e904e9a933f046084d479bb6362a3e2c17f1ed11bf66a38f830f890ee675683b90dfa15aa3e2c7c51a914bae6e992eaa5f7143c28a89b0a5f31174231842f00c2171c8308618a5ef18042b452f59b3e38f4667509385563f02842cfc1181d3e1e25480e4897b14b427b8f8701ae12f2834d21d0c35418e7e080029bb7415424490589b9f376c30a4dcb855617bc82741639b96058c6e75061861a0ada824c6150c2e0254286502580b649227dac6bf0d2938b6303856881e303a40788e169b57409471682c72091365684a9093090e369a6c8c2f705fe0bf48424d8f9b56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x423c139812f0d32208c82f87f70bce2e2a414c5031db50c5e34c881d169a2efc5c9831710522e0a5b4c7f30f9a2e8c2e88b691e251d263a488bc99bb337c1b98b659fa62d363f98bb90ba22e341248b6520bd292e34c8823104a0f8c3f58a4b062e33745ab8bbb14fe160486688ee9497292c77d8b4d1a122d5a525ca4b17753bee40e88250fd60d1c77d905f025e0dbc12491ad16f62eb46f48a169df72e1c5088de916e938c65e691830d3d123e7eb848e99571a7c5d38b5309e629ea45ed08b1c22162c96883db19563bda3cdc4090f351d2634883470d0e38442c592d124f21e4477b8ffd02da095c77d473d8d1e18cc2e0873d197e1d242c885f707be0aac18588bc8e9309e43a443178d32129487c929f049211048a48f631c0a0074029831720c1387e3cc8ba714f62d4c5098e1f1741337e1dc8a8106ee2fac40448ff8a5223fc5d04cdd975a285c44c8b568bdf19dc751437387720e9c54085ef06e635144e8c3a706ee1b4431383b90d0e32c48528b8906ca0a9433a86730aaa3e1430984e51ca238c2295c6d10c4e0a94339829d0cd23f7c66f852b0b2e033c037926686e71a5c2b585ef074e0ddc369901107722a043438f510782053466e89d109ca030c65c914f0cee383c13283730b1600ca7a8ca810d2e3d448bdc7910a6a4b04304501982b602ec4a48f1ea02335141dc83a715020ddc3698eb514163d467a88b5297d71a3c3198beb0e193d4634c88270f3e2e9c509897b22f629ea789c54517090a963688627054a1b122f7c69d07720e9c54083770bde1b443138cb117122e8c5c2882916ed2e2629092f28bdf0e9c1dc83770d3a17bc7898b7b258e2e22789c6d315023ad45058ba29a1320a45a745ef8da63ad42f74a0b8b16359c09892728bdf282c34c8b8f0bde49aa505d2850d3e1e7c40e8a0b1a1225dc508917b14f1282e50589711ea22d3a684d12b00052fae1558b3a94972dfc4148b8e8d3b1a5c2b3437786ee180c34e47838416080c525469d86ee1a740cf83b317a62efc002844117d63d1c3c18baa8fa7110416b478386ca435a34ec3b9033e0ecc98f819f07661e0c3e945c38d3a20742e180028f070ee48088eb51a12067c14c8f130f06383a808c19f076640443e9c7d3000540460cf83b317562fac47082d69e27067c1d98bea9cc737442b84c2f8a8630ba6e3d25300052fce286920a8f53265c5f98a2684ff09fc808848b20310dde0cf83b307720ddc98f43f58b76091c97a437797a2067c1d98bd306ee1cc40cf826707661a6c40e87cd231a0fd412e87a91cc62e4a3d4c3c10d36209c3cf84410b761a1c789812f06e219f433b834906964a6402b81d304021ea21fad18d033e0ecc1bb85fb0d36209c3cf882f0b761cc48ca8f751b8e291c1fa5195a31a067c1bb85fb0d36209c3cf829d0b761cc41fa83bf2342443c8278edb01c2140c77b8baa9b8f1a1c6e3518d87722d721faca8506320fd28c1c81d10461fcc1f18bab150a2f445c98b5d177e00148789291088214148a48b82a19b18748c05031840627e27cece7d01c93d960f785b686ef067c1d983770c1128b62a98a2c9d5b119c8e586129b033e747564377833e0a841bb45f3877e0baa1bbc377033e0ecc470437786ee33742f94c21929605fc4574377833e0ecc5e983770be61a7c40e87f3177e3e2c6c045f3833e0ecc2b445ef94362e3c09b898486ef067c147829920620ee41d9835d06ca15a498f85c11eca17cc5e985ef0d3e20743f9800307c211f42a98687184220646c786fd06ee2c92610c55310e630842d3894902b603622f7c553097217ba5a3cb4713cd30866109259189540c60cf83b30ad512d625a9030a14739b49624e239e2e31423e9c7d317a534b669684d4862f19ec1b7419f862e11040cf86070c064ca23dfc68701ea0dba18bc19f0c0e0c5a225c99d0896268a18bc31721461efc1dc9053263d1efe0cf8607033e180c3df88e188824ca23dfc31707821efc0cf86071c451efe1dc819f0c0e4c7c0cf860717a6067c18b860300060efc1e087bf131a1f4e34c881d0fe62efc92c8b828f7f053c0a3831711c214343e9819f06d2000c34c88230fee0efc5e387bf2092184c13c84670546199c7e047bf8c3a197c3df85e6a1470f047115053992a155412b82652089388e8c1898899d339841a2419f800633a4133819f1c45364e4e1847313b11ed66c987b508b9067e67482670fa6067c7fbc5610c1133a60cf8ce90c0a1584711cbbf1eb62e4a674c3b919d2388c98f4f7588b64ad2711c5690fa61a1c7158609145e116c2298dd306de371e2a88d8c99d30ee498f87d30e62182264ad18d06dd1f4e1dc86010fa64c7a628d2a90aa91f4e2fd87d30c022fae0018bbf17263dd45e9498b8b82414c8ec86188fa71f4c5df8601264d1f4e18b800307822efc22084470bdd196e4c5898d054517be5d582d71705067e5e6865b04ce067c2f747b588c619cc99945ef84922dcc5df92e31725067e18b83bf0cb6095c2f787d318a20994133836904920ee41e08c430882067a247c4a5203e413439b9222833f287c5b98bbf178e17443fc8b9f044a26243da8473091e4b6c8de8179033e033405847d384ae0efc2e08beb20c117be5e68317077e196c133826504ae0da42f7881f18861f4a628d2ad0b8e388a621d0450aa9207e23080c31c7a) (ReplayFast.packedGroup 6 0x16ec955869100b6180c417872907723d2c808845323de3c84068911f047933261338cc5973615a20d8c0f504ce06c4634cb9b231529de2a18aa0848b114c8f741b181ea1a5c0d8825d0ad106c607a83b915021cc46e080f507722a041338245051e1cc4301882f06ee1a5c2b48f7508b6369435581b107ea21a453b897311f323e48274a778d2e0ddc1dc8a8101ea099c12287310b760a3c2b4882f1b4a1aac0d8845b1eea0fd4434845300020ad4343867f0e2215ac53b8613217a139c2db4a77877203d41338a810c061cc434b8245051e15a422d882f1eea06c41fa83771b4a1aac43488f98c3a2e9c00188f916ed21a629a856b08e2162c7f6860f033a07d436541b181ea0ee4540882f04ce1a5c39885bb0c063ab412282a10ad2369435584531eea0ddc343802d0a7219fc0d8871124960c7415b863b0d9506c634f882307c61a5c2b58a8107de162c8738f2f0316066c25581b10a0a14b4858861d0443000c328886883631a7c41183e3103a1cfc34b856b1e3e080411090b10c3a06c453b4b6599263aaa53bccc5000633242448c688363000c43488f914ee06c45074869973a21a45e14a778ca623e41648a7684271b4c33e86771d4610bc8a084af042603843b4424581ea099c1dc8a810e6220bc1228f75169b154c1b747118d7a3f843094667895e084c983424581ea099c1dc8a810e620ddc6469143048a0dbc02d92f51c7a18de15b863b209d09161dc8a8101ea099c3988c8d204e450c30185bb105e0ddc34b86870cfa19dc7519299085e4a9c02886ab20d20a8c3b48e611dca3f848c7856a81eb03d42ff82448aa31a1c0a781470aa10dce7088f0e848f0d0473142458c6e09143438373068e091c32f828b048e0dcc1228347169a0dcc122824716c9197e34886f122a6161231bc247179914762e58710848f18dc123826504ae147412283730772462c33381470cbd199e5178ede8cbf1a6428e82470492462c31b83731c46110440e87f30baa2efa31bc24704ae1474132918b208a09141b98fe501ea17a46218369028e49b22f4c461018638f499643179fae4c3a123c5e9048a0cbc355834706e61ca4847851d01ea0ee418b814f028e28bc8088edf0a1a0a0412386670e5a197c32e82a323da135206dc3470e520e7c90a80da8bd309141b9908f0a3a03d41a383b9062e053c0a38a2f0a1a17a4808905f0c6e00c473b46379a5218dc7a8505f84f219748245011a11e051c0a7850d068e1ca41dc8535262647bc1408247056a417a2f4c24506e6423c18b8147029e0ee428e8a2f0a1a0d1c394832f0d5603d475c9011050217a433a8bab20bf38c4633839903f60f2c06c5011848a0dcc8478317028e053c1dc851d145e0d1c394930900013f7e33c8e311dfe0f2c90785789ea30abc15186730cbe185218bc51d062e2eaa789c6ab24553bee1418e30862f09141b983470e52147418b4edf8a1a4ccc0004e7789ce433a718c77b1dba15e266fd049012614348e380008a3b03d412286970d223dcc31386d11c3239bc36283dd0a3a39dc663856a8a3b03d470c8373048a0d1c343908f0e5214744adc14f028e2fca28ec6911cde0f7436886270d8a38647b98e91056e449c27d80e510aa15c42b2424587722a0407a83770c4e1b4466f8e7704ae0dcc34382450a3a0a944ad8673265a12a47c291d9063a037c6bc9268848b0ddc3688687048a37261b486ae848b0ddc70983b919622d8431386d11cee099470c836d078233043a4842521ce15cc8938dc90489337e07a837707722a0470c86d10c4e0dcc5b0836f0e52462c0a781472092143413c86131a12337c333ce31112e199c2a984d899bf09e436886271c620cb4728803119bd38c63348d29054534263138e19029e051c286861320921b441dc9305198212ac8f78595056a2154072866902120a8a4adc6d10c4e342415286690ce639447c2451d8da2189c290851d1c623e143398e6f12b61b12718d1d9063a037c2cb92689a130a94273927099bf1b447f084af24ce03840374a2f81a61f2c51781751dfd337614582ae81b70d1c1cd83b9211e47f406d48358b2e46423acc69107b60a0c1cd474984ae3f5c8928d188bcf2e0c4108b9281b70e7c06d82a2824f143400088030c26186431d82b681eb337c1a383730bce03d43498285024e17042f444338576155421985ca8aa32da42e580010cfe154478b40f599be179c1b980f51fca0ee45428a1f16ba26245e883190eb103d666f869106e6179c7f283470d0e1d2466e824904ae03d497e47bfa5523dfc15d91530f7d03d629a920b01ea20d428c40f58faa482c86b915301e933763a4837319be0d1c2f38b4d9fca423c0a38b4d17492da6227880309ae38142684b4d8d22482c90686f1050220d23a4c749169a2da23a4cb6904ca337c1b985e71fca1a5c3a4856a96d3337c1b985e7068e0ee4847832f029e051c3558b6897e71a445c5c50d0cfe17a41408e8296d31a446558a4b8faa2fca2f3c5e714952d3612492fc8bcf337c1a383730bce1ca4856814305161bc23cdc3470d0e3b7c252836f04ae418433c86731fe2407c1e5879b1dfd179e2f38a4b877238c22f3ccdf068e0dcc34386910bce0a144308127073607e42e08d408bcf337c1b985e716d23f4a2f3ccdd0772337c348834706e61a1c52592d10e921e4430e82650b0a)) (q (ReplayFast.packedGroup 6 0x11961328ca708ca00ac3a4420984ce1cc47a5836e813302840d88f4501ea0ee4343853526261f54366875309ba051c0a78d1914962fcc286868901323e140b98d08813345ec112820915061f7450e809917011d4e0508535262606c41b7829321ad1b360d88267169a1cc22a5c54b1eb62f522a5ccef088e4c52122cfc10477169c8ad40a1814209146c1812f0d9a08ea25eca8717ae268459344a997be306c2a58a2084772e8c5bb88211709028612281b11e8a1a1c0a3814f09521d4c348875917e61bc4152802901260324069823b0522000c05084bc8ea709140a7814703623d14343852b0d12153c2b0867f0a1a034c51e8cfa895309142a98730848b06c41b78267048a2e8c509897b16ee46645c24245848a06c41b7826705161bc401380c318a109160d88f4506de211c132826706da0ee4343829b095214ac303868925d21ed42b280030d560d6c122835d03563adc49e44a983620dbc14d836d0d56099c1dc8f45095208942958689084e252c75b884f024f0dbc13282571e8a1a1c954812d024d12a634384a9054a3fda254c7530951261e4c38b8117222ef48cc8a1c8f53162c6b4867d0cee1ea23c1c2871d7e2a922a4c2030a9102663c18098906f1af479741a983523e7a1aec5ab06b91f764af89b3128e31f44ea4209844a0822254c6d30cea19cc62785550c321184254876a8ea71b4c33a8673189e155406184e51c7a0adc31d8612836303d41d981b117951ace2c883de8d6343f48bc86c686e30f7c8d2435d8ed207bc364435b8d5610940bc81ed22b9091635581a103d607dc8ae41b1853a0a641d38377076606c41df8c8f0fba17cc15982b1048a028c054835b06ba02cc0de814d0286375c8dd8e150a1a11f435989d086b70ecc14e8299036203d41d38377077e0dc433e82450fba0ac464785f3014619ec0548e690ea603945c78ba8848b0a7414c81b10be60e9c1bb835b106e091431ac6271fe509161ad829d03620efc64787dd0566091454544c18ce61ac4309435b83620e9c1bb91bb053206c41df8371074e0ddc31a914107660d6c1d9856c86b7291c304426b87be13043b442458e6209147a541b186b60d740d8828f05320e9c1bb83b30d0e289c7078149028609ac6838608944f06c41d383770d0e341c5138a8b87661822104c2091515289e1ad8dc10e611ea6369914f1fd90d6e14c83a706ee06c41b88b610cee0ecc1ad86088d9b3cd43984637856e0c7406f80e30c764514366436588121cb4363435b83621a1c39885bb06b60d74955435b853220bc1d98da50ad109ae39883f51e6a323421786368413289c5ed87a9013106c61d38377076603d41dc8ba906ca06c413583a706ee0ecc355801d04121b1c18e8f8f0c1108260d8826b00360f0434380f507662ea41ad8209054314d42b442098cfe2bec23841b1877203d41d383b306ee0a6414e82a10d560f041358ba90036007433a86730412185421a82b70b16033c8d4826b05320a841e0801d0ce60ee407a83a707660ddc14e801b1752082430a82b7019e02dc0d842098cea189c35e82090af202dc066819c989f007c3398711179e358430a836b0d952f3e00f801d0c7618e415b84af0c3109ae1d3837707661a1c1358bcf0c4e0a94262856a979f09ac1ad83b30c6a2f3c715920a979f0d6c1d989d193a218225adc6150c2e171c2574b47884a1b224e8c687202e1cc24a5c1a103ea07dc3644635876614ae07a8ba8886b1aac7108578841319d435e85790aee46f4104436b863a0c2c1ef8031226109ae1d38377078202e41d983b9036209ac1b2ccb10ad509ae1d383770c060ecc1dc86870a5627442b441b1874e0ddc339867506ca0f0435582a1053a0a641d980f50772445439885691d4a15ac0d88fed0b1615dc1f782091c421852104c61d02da18d4104836b115e252c0c0898684132a0c4a58209168d06c63398711249606c482786cb220a0c2c7b283de8363187431d82b7005a0f340d88201179e09ac545836ba062257a135cb5b063209ac4c341b195062d6c1048c4e81eb03d41dc8e5f15020ddc0d885c10d1e18cc1b5828d19850dae07a825f0772397c54081b10bf6346c1bb85ff00060efc634836b08d218cc77185c10d1e0bac3b1900f00a6374c21a85f705223f02634c0f50772397c540837703622f062e0868f0c660a3c6614b8f8b2a37c23a9c4a90d6b18e430946b38d621acc35a861303fe3e1a18fd04b0d8909ae18f8e971ad605fc79441b181ea397c1bb91bb0d2e182407a83b91cbe2a0468d8377077e097c34387310b7606c41358b9b08a211646e98f45053a46848c484cd171e49220d8c3b901ea397c5408731077e097c0d88c6906d60d2402d834b1c7a413c30e8d1b1ca611043018bc1062a1a6440e88230f9a0f8c329875298d30ee407a8e5f150216ec3988d1b06ee0efc343829d06ba46843ee92ab056609148878b8fa09e1ac47e741b1836203d2289c9ad0a251d4e2a18b8e8363291c8c540f581ea17ec07a826718d206c2394c7df00a6381405884d101a21d4a0d8ccc5179a331407a826703620e9c847923b0d560d1c34887590e52180c8d283dd254a411c5d24e778a5a3f02394c1b1068e03d434386911022099c1d3908f00b63314394845f0d0e204490d8ba4998b03d413381b10d2e331411ec687068e099c1d3908f0e62) (q (ReplayFast.packedGroup 6 0xd841af8ea3012a317c252836525464c0c30a85650c7608341ef931120d247b415d897a862f24fc4ec8ee713850aee53d8b9513422c72106c6cf0d120d7421387ab0b2203940408eb712f5049e0ae86070132181409380191e2e31c42b08462824f05741bb86890c0e0264343820d0aca049c0a3814f0a9e3a7433f412782ba0ecc1bb85650772089421386890d9e02643028e2325520dbc093844104920a6c4a58eb7203e1604001897f0baa1fc43eb898122d225e2106c15d06ee1a24367809907661814343856114160aec1b48e8d1d2214fc106898d0f0619fc26b84d90546182c17d42bb86ee057436786890132282c4a583b907660d742b084270c0a000c974836f04ae099414d8d1925f218dc75b812d0cf2185431d82bb07be033405881ab12610aee3d585a71f810a2669584d484bf029426b415d82ba0d2a0d4c1711a5e0a220aec1a90da238540ae425d8da2189c70c8525258909161b782570865057607a81a901320574295423d88e63da2106d1ed112e014c151930d016106a60d48608836311642ef41a9999202620cfc6d10d6234c4122415d9c262f2a06dd0790d95026604c83c1036205740cf8347215a0cbc0a181a901b5057604c83c10d0e083406d414d8bf219120a4c0c9223d036e07a8bcb01b605342b240db829a02641e081b107721a1c0ae819f068e48ec856832f0292050c12b8a2f251a2eac0198411095a036a0d4c68d19b9057604c83c10d0e031a0a6c099078206c43438da3029a46147e8825d04ae097c132836d13a602e42f740db88ba335423b4099836202640cf83530d1a181418b83470d0e057411e81a901b6099491340db8d0e0c5c0d88099033e0d4c346834702ba08f40d486070c0a0ee419780db0d560a0414192271b06159400d85cb0cfe0c7c71f8f571a82483c8ae423d833e1a341a383b9211e095c132828b06660e7c15d83cb1fc505760d88099033e0d4c18b815d047a0d8c1b4832486c708f40cf868d0c0e0d1c72f83b901b60a0c13586791c620e7408d8fde847b067c29a87d52626051c68c901082bb1a1c18b81b10132067c1a383530d1a300472f86050772459c847823d0492095c132884708ca0a2c14d8333073e0e6c0ae83cb1bc20d9c7d185790b0247141b185d10fe21f5c2ad8b9e86c7000c0d58a5286a702641a5c0f517a50cce7eb87cb054d099e1a3908f04ae099c13287be82831a3430283470d0e3a440a043258d1a0d1c88e8d02863f35cc76e915d07c90c5e04c8baa85d3495c0718f2084d70a041419256847b06c40cf8e5f047a423c12b826520a617a440f42458da2189c18f8e6e841313f43624153862e000205cc6790b8e11842aa40a18c32184c31d91d881331a1c04c80a102a60d1c34892d5017215940d4d21b1006483205cc09902a60d1c0d880b882a7028404c83b90d0e08240a986070d9e1a240d48565243648342a48802847707d432e92668413028404c83b902a6181430386cf0d1206a42b290d7234e1dcc6fd41a98b161d220a9c09901ea2f2a05cc687211e099c05c41419b06147205cc28b0cbd02865d280998132028405c83610d0e05041068566828302641a381b101720d8c1a580a102a6013402981410be60ccc192836105d21d5c6c186870cf619dc81283b90da609ac07092091cee000a0a0c0990142050404c80b903620ee41a3836306920d2c0508153009a2d8483486870cf619dc81280f517521b3c97480030aca1da42c78d791f8102e60508099017205068a085648173028405c8564820f492c2178cce817302640d8846916c202841a3867707721b4c05c82670a564ba414d845d00060d7412240b981320d241a386770da606c423486371f7a2d84050834b079a19ec33e80f507721a1c75182130c2a02548888d9f0c7618e45e780b91752000c1ae8749047616442418fc1020e01cc5d3814102d624fc67789368283050425484bd088e14446b841418dee283c2888cea814302641a58347079a0d2433d86770cfa06c41dc83530a8202848a0919b26261f5411286ab077e0d7c1b08c9508e200043c18b610882235c7ba8495006a014400185291d6e41a415189ad033a0c547288ce90a8e1854073861d0cae203440782090f821ec44cd849300f21bec8bf814118f60b1c76b4141828249940d440a181321a1c29586cf014215261b086ae81430ee40d8852b0ac2089404c8349068e19dc30280030c0e14a49748fbd06960f3433d867d08d218dc050824904ca211c1af829b1d6e26b47e0844113a6118486a861d041219442a3c225205206a44a24209901a203c3f987b10baa364c24640a18d0e3a8c30a8c950c721daa04cc1b107721a1c7a280a101320824398812f1d22360c95986cd0c0e1b3c34492e90aca000c811858b24f2406479c806b0af6187424a87491c223eac2a485471f8214142d8854b17c22fec5f48bff0892429a2a5c54b17be1d4c5f38bf717b211143d78d9c8a9315942c5857b092a000c2a487b51376276c41089b08f6b1ed428889af1eb626aa2a4c5650b1615ec24a80031f8214142d887b50a92300c69b4549984a30c45288f830a922ae23dac651101a1d4c3e0912b22522dd23a9c7cd0f8215145518c1511e228e23a4c35d22b51cc604c80a103621a1c1b7825704ca1b343448565204649e47fe46cd81ea06c404c8209130d) (ReplayFast.packedGroup 6 0x14b489d856f0546102c2db43a98c0616ec08c8d9f06ca32342fd82e886cb17ec34b8d9f0c0604641d486830d2a16ec29a8ea3092a11041b243a98d0616ec1d483be8233462c1fa85fb0c061a5c08c856a844310340bb82a28233037436a86970b1608847c786cb023221a2110c0dd0c3a0fdc78f85050d32208c1f1822088d3253c09a8a6087eb0da434180dd0daa1abc06e8d9f0bf6041c0b9860307ea23fc6cf845b08a6041c36a86030b761a0c22f83d7080a101c151910708cb16dc2a68711000d117e08386d50cce413c31c83f7082e0cf4783852d1e650fde10c821f06bd0fd622986d507ee199c47c43a1894a4c0476d850301c23bda06ec0dd1502367c22a918a86f713542db849f0b2203921b6c37b20ad04ae8a18c8d25d6117a06ec0dd1502367c1b6869f103a1f342208543172503761d085351502367c2dd812b0d2e02641b6882f0d06180c2fd8ead0d2a482c1fa802d023e04a481380d901ba2cfc65b81f1101622e206ec0d921a20edc2c691c522be0a8c06e88b887eb14d41a88471056643bc2559335222640aa1d0cbab06db462c2fd8a8102560db46a286030a6a16ec3328d9f105e1a0c06391410b163fb4797814f095605b41d082e5051a457c0cd83f487430e848098f1e86db17ec301836d11fe1a5c1d9c099076d0db60958a811b3e114c9258603013205cc3418697018e0edc16882a3004603443b588f8825717ec3018a811b3e11042dd812b07660db4247849286db0ecc34c882307c620743e68a811b3e1104095836c87670ecc33b867d01322a042dd868308ca0f1475180c7094a387a232c12b07661a7c40e87cd08ca11dc2348c2c88cb04ac5408d9f076611042328477a2821a72232c69f10460f8c40e87cd0a86000c6098aa120722f72095c3b30cee19f45408d9f088216ec34190891d461254095836487533c8417480e30486373a095c68315020ecc33e86770b76367c751849521121104095869f10461ecc1d443b39502367c22085bb07661194249848f08ed124e34c881d0f9a30ba247c4a526023b6c99a848389ee42a223bc46507662a046cf869910460f8c40e87cd08820db2234cc1d194a30321b6c54306d9119634b84650766158a232c099086b0f1493743699b3e16ec646914306d218ec5e782b725e90e6e4008e73092a0e6a219c837209d1046549847315190efe2a68d8c87671a5c54085bb07661a549058baa876702645408d9f0b76422434183c51502031c34f88230f6611042dd854d0cfe1abc260849507530ea45bf8bb3173a2f0c8768b6e87531a7c41183e3103a1f040018ce30b310e9e1598af4873718748274377879647ec0ad436d97c630cc5538c1920723022122c0b71ba209121b5c02f005a376430a84e71d720ada1b4cf8f209e0adc071876a86cb1a6440e87c1143e2a1441f8b8286a71a441a943638c6e0af21b0c69101be0f748d2435f905e0c921aec5a71a560f6c0af435387ba05c41d1434ba41e0e8a1a4c4f709ea1b2a1a3c5c119850cce05384cd064a185a197ce8119350c9631d863901c90c7e08081ca84cf1b541eb8f4284cb14d481192c084af12947f8857b0cf21adc9804213a5764b5a095c67b0426367a065c6d502b6032c0954245a0da05bc33441a99132081c2c0918707e1067e31391270c2619cc0cf415d86d6199a0a7c4351f1d051e1ec819c82871b5406f80e107b2455a095c0df01c20f648a841278f2e347207ac51723b1026604c86010ad602640938693068e04ac14280f50d0e16142e08bca824f0ee404c837701ea049c5e581418da618cc3a684c3197e0ac4359412781ea0ee404c812706ed04ae07a8bcb01320e9c5e08376824f1cf45e5409982ba0ecc04c83c1024e0d1c34690ad0752050c66e4127813205741bb86cf1d690266093812b029e02640a085648133057434683471cbe0ecc3028099028e0abc1408550829f05040ae812b0d1a181c09383b3013231c413385648283049c5e6815d0766181409586070ac20d1c09386870cbe22f41458141211d04ae0958565024e0ddc1dc815d0c0e41bc2c58ba48257049c1bb815d0d120ee40d4812b02ba0ecc2a78605145a053c04c86cf1c2a1584344860707721a1c1d2898d06d20d842a8867f16d20904394865b05463e340678e1b246506a634486cf01a6320c3b4412b813205741d9860525464aa41224127824e06a42b24127813206a40ae81270d1a181c1a383b30d0e31c40958147029e2e2a095c15d024e181c04c81a918e2397c99b812b0766423c12b82651a32123c5d541a9825602640938e5f02ba181c1d985610f362eaa095c31f0aca0c7c0ae83b3024e181c1a380990d0e31c44ad815d024e181c04c831f18e20ecc3028003068e1d6472f933707721a348478e232552092414a828b1a324764220839f03520f2c7f8832f0c3a2d4c192822506663fd40958a2520510cce2e987f3101a2e9c18c86510a2a2aba197c8530c2e317c2cb4325844a190c5dd8ff517da0c64558431f813205741d98127068e1d642b092891c2234ac302800325d21a3472f8687063e423c746898d1f810c7e0ae83b30c0a095c132829b25f23f0215dcdaf1d3e36a2093c15d06ee1b3c70a8126841b145432a85a0824f05741bb86cf0d0e1abc04c933702ba0ecc1bb86890d9e181c1dc8687084e049c33e867b0692)))) (q (q (ReplayFast.packedGroup 6 0x145e36f922c887719e421d443d89fa10f2281c5c721b913769059118898302448fc44bd9a3e458a25ac145120d12a6064924489270344917449181323282247c339107111de069904c80674a5c019446581c644ea21ac7f3086a3ac45489259153d117e0618c42886b2bdc92c8aea88670364952921288574b4c415441b907a1cca206ceb11039102e3198cbe86fb22748f18f9c823314d408c84b506f9100e342847a87ff235c0b78e8b09ba02dc86b839a877f111c00142a59afa121c81b422d90f2200a0f3c7d50a6a37b2083c5fb000f041c15281e7000e08b446983f50d222e94229845b0faa37346698f4f24150a96152869c85d3154c0e542a5a316001c1168691020e1b4c927812b054a079c1748caa87531b4c36285b50b6d0ba63ea853525a2422c2c582e90aee0f6c27e8ef8854b079c083822d000e384434882a517490ba6968908b1e3e0f6c2da42a5a4f2162c69a422d979a079e00386830d2e20bc6cf85bb03ce1a442b4845b08a637342a6867e83cf367c22086030d36208c3d98d88826716242558f2e820f04ac30181330d3e20943f5810716fa2d645e48bb11bd22862099c10702660ba40034107800e04cc34883a902560264341882f1b3e16ec22d84531b9a19fc9058e83020e0acc15284351c3d04ce1168c290132001c116860306ea1a7c40d87d710460f8c3d9881d0efa2b6c6208a5918b2304462d847302663c9c28884910aba3e6c8e8865903ce05a2116cd9f0c061a6c41187b3088202641168bd11fb22bdc5758b111b3a2c121d4c3a901322b4c8b6858714210ea604c83a915b64a1c50c43a99b3e110437a43a781c61e2a1b4c679252a1552174d2d517490b7629a82dd2415074600d814b03a109469108272839b08741de81cc825717ec174812b000e09441b441ed83da0e62128c6d507aa1a440f28307067e09421cdc6df24ed0df608c90d685d317ec095800705d20da493183d5082e07c40f286910daa1a0c30191a5062237d48b8436982562f321adcd75241e0e62174c3ab000d09ce10e8f3f225d08861d586730cf60f543ac91a482571a5c095856a841f07ec06c412b800e04ac1078220845b295452d8a33148628d42888473123108861d585fb0c06367c22986830dbe1abc23d85bb045a09ac79082e90442038401683f918cd08b61d583d508bd08861d5826b1e420a8c0688022841f001c1d585fb0c06367c095845b105e114c6e686830dbe1abc23d923d0b76482c348826b0442083c73083f9067a1f0c1e580d921a21634072420f8b76367c22d882f000e114c6e6920b0d32208c3d985fb0c061a441d587fd088202647ea841707a2495c016819d02a205ac52a8a5b1466290c6ce8a3482bb105c1cc821902e904ae341923d0dbe367c003812b06620eac1dd82eb20261082095c683247a16ec6cf882f000e180c2fd812b07aa422c1b4412b991a0eac13582e924ae04ac1958051054500461ea86910835002e4a4819c800f004459080111b3e001c30184411646002c34f414f8daa2d8a005cb1b07362c7a003d18b1b3e114c22085bb105e001c00880990d061a5c301923d076e053c36980c707521d1c756835b0d36208c1f1800b041e041c0ae904f0c3a18ec31c86511df21414232420f8d06031c91e858b0a6a0ffc06c400b95922cc44b78b33168a45b423987c50015053e59280119a8a1a0c0a7801108f62a02008c011029e1a0c00383c3018e180c34b8d9f0b76493c1fb85fb1e4203848b6812f0b6639940d291eb077e450a008c14f000e0f0c34180c7221a2a041fb8d9f1f9e33dc1d38699103a1df404c869706ae04bc2fd85b3078639940e9819901521a540088000829f053c5d2820f000e053c5408699103a026434b822d025e1df48e6422d843a3c7c770856925ba445a107cbcd029f180c00380990d061a5c4178d9f0b7648f40a7820f0da6041c13c836908a60edc0ae904f0c7218ec77c8465129249446af82a2841f2eac0a7c0070d0648f42dd8d9f105e1a6440d8787103a1df4301859d034e026434b840306ae0d54022840b0da6031c3d4858b1ad21d2433a918b086622dc73e8fed029e15041db8e3d038206ec3078325045a3c7c4dc80e7021e09cc1be820f1c2e3fbc2158ff48817180c5e88d9f08821a6441187b30bf62f1c5c18b9f1b3a2dca201c683000e48f434c882307c6180c04c918b0a6a2b741fb80c70b163fb41ffc14f037618745b643f781322b821fac5df252a3d821cdc82307c620743e0839a8753070c319868f1dc613143b5436588823a9a132c21f1cd9046672b921a81bb1a0c89c400781ba001c341809902322b6c89c8a591e4e279208cc68301ba001c2fd86e7012e180c2dd8d9f1016034422091391db6125434f881d0f82131c5c140cb8d0611ea003d18b0c06351408c80cb000e316a08cc5fb0196001c6268c290232110486b812f013219c208cc69910461ecc62c80031b3a3102065c0070d06032c1328ba48197001c06e8ba502861b7c29a858b1fda067479780cb005a006c0178253105613f40688f1f0d96447c1fd83ff08064b92003c6030bf60d9434b81190d2a0ea42b185bb0d0614d490582dd01be001c6e742dd85ba2cfa1b2c0dd0dbe17ec34b81190d2a180c6cf85bb105e02643418365191a450c81383a9221a495c1a8812b019e038c195867f00a2) (q (ReplayFast.packedGroup 6 0x157626a86130c32029412740ab8b9219ec33c80ab038207240968ede8ab708dc138454b9052184a15ac6e12205095e04c8097002a0ad434b8a810a9615b425287471bfe3cbc37082571e121adc0cc82b319bd152e04b8015056a0f0c50280af15021a5c2b686850e8e1b8419485c11dc618cc34784a303a243bc0008e83028a361215ac69d002a1a5c1db8097150212a43ea8535094a15243e38ff1203e1b840cc83a51dbe3a747598f991cea0ad4980925109ea386c38a8d988a931a1429a84a50f8e3fc480f81990a1a4c0435e8ea289531a7c338881c802b026400a40339ad200ca1f4c67523c50c2e29a830a864f038c24f8273242d0c2e2c98f2484e7127c128c4f709a1005600a8d45012e0826342923c83c73954104418b83163f2c78d418b83be078c7b740f381f603cc6dd4015802a1a720b0c4a5032e15ea00ac097031608740b08327015e39ec00a825103ee0c2c1394327812e0fa4254858b064d12a644e821d0dbe0ef4113901d16d6146c20e43e98dbe0ef435791010cd6359c12883278b1e16442a48de722b202941394251913a089c80e851b03ad058604b818b04a20582185c21d015e00540fb889d064e15cc6688de706160a22128c0af043a0ef476886e682c32f340c581610d3e207475880970dbe453412880970dbe440480f8a7a82c3025c36f914d0d32208c1f1816104a309440fe83e906160c4c30a4161812e1b7c0c59101229a12a410e83bd044e407480f85050a362c2c0b08651062a18746f386150c263e243b181ce8953025c0c5821d10b6148444e833f10ba379c66c80a50f49062e0c58097029e10d62b785c316ea4a2c4ba422f8a22000a0c5cb83031610d45e8869f104a1fac41183e3103a1f0416083eb095208bc68e90731a2e39cc27781dd05ea03dc46e9174895312a45db454789ca030c6ee44a9886a100c8c544778b9a1822194c5cd1011094671a829d1bcd07360e682510349062e04b8f712315025e04c80970952062c23b8a810b0e0ca48b6813512f50ca634d88250fd645b409d812f1416151c002844122920ca42da4547800a110416b8b4e812f062c04b84771502161c50d8a1314161a6c41183e30cca141450a86510c3a1a1c8a344a988ee062c540858713fa2b5434d88250fd6282c002844115ae2b348a48329840e3d320c5c4771502161c570916d09522bfa04bc58708ee2a0404b83290a8e062c5d0869b104a209c3f5879f0a9606a4509454b88ee2a042c3832916a5062e36892d9141a1484934847524c1025e5d584770ab6161c54084a50d36207439f854b0a6a3cbc7f8818b03ee1cdc26a809716ba287c67e8bb68ab711dc2c38a810a8e2eac0cdd27b0a421b6c25286b32292135402b80a705be0b643348c17180e066c73645478a8e156c2ae869b08ee161c5408329104e1e7c41287eb155e27cc0d48a888abb11dc54085870a8e156c194927d0d3620943cc87eb15c62c1c0d48a008ab7151c23b855b078a465a2adc5470b0e11dc54085ff1962156c31380030d3220743e6855c8ab732c4001927d000a112457c454788ee2a042c3855b0a8e18dc53545478d3620743f986770a8d1a1e2c091808bab0f141d2457f8a8e2ad22aec5210db601843348b8908fe0a7c7e0844114ed11de04c84768aa340740eb44778aa211dc34291390afe2b6c8b6812f0ab915fe2a884770d0a161c89c84a9800a1f4c5d544778aa21a944a184770b0e1a6c2548a13250e2e12254c81d0fe61b541dd84a50d0e1abc220866f0cda1754238901f26023824124857f0322093a23bc3bb0b0e12a45d58d0d094a474412483310dce0b8c0c880ad05620acc4228fd708ee407c0728d3b18e512a6366858725122eac23d866d07761b7c87a84a508e23fc442083a1260238240168477194612a48d846cd8b0e0eec36e927f17561ace25286af0cde19b42bb857d260207dc3158e6d0a4a491a352c55115b62b842c3800508822b54343c6d5077612943578f631c1619ac33680a70c320ac477a45518aa21a1c352927d22da04bc00292c315651a9693e858714f643dc33b46878aa22b6c2c3869b103a1fcc33886779f160b5a2a8c55124fa45b44f6813b14f115462a88adb0b0e0014220869b104a2b543f58ad7094a45247b186a51c0a19e400e90608aa3161c33b927d0aa229ec50589f522d919de2c38adb15c2282c56a4671a35a2b54126c24d14f5199e25287a28ccb4a7c22091491431197e28b8ef684cb0864132465b80b2389c0a8465989ca3f9a154c6d31c221a4419286c50552163c8ff46558d2218cc14283468bd31b6c3488e110c4e38642f4444388862d7a31bc005088245b409790d724fa2ad22f9c6850a6a408c95f45ef8b8237b22f4cf730e721b122e9c1070b0e026456c85d192fe3c9c50b45878b0e170c5078f2712e916d65d090d7170d16661ea856724c5163693e8a7c8b0f02642b7c699253e000c2238ad0888b26bc4db84451345112e958844a8ab7156c570422187aa1a44931856703ca0eac31d8283044245c22b3c3ab050a3d4c6ba920e886b10d47e9455d8d364b3c626455ba4fa15468b68aa7027627ea2a5caff2615152619e832b18ea03922a3d27d161914fe88f8023009a435a03bc57100ee147c8ac452b823215a228ed0d70ad1090e29a9312842b090c10a4477803611da1a9c34f06a5) (ReplayFast.packedGroup 6 0x7c72b90f28ffb172c33f89cf0a9e3ada35bc5350d6d15662ac875882630f4c706856507561b642ac8421175604c42194759979a181c30083ab0e9615943ac8baa8fef317c072414d829a214a0b1c8ad02c6122424590e48fe326f417243b18d020ec21fac45507e90ec6367910285770ec415d41c581ca147c0e2870a8737149c1cd47e187e638fc2aa47dd8536177a3ebccd508ce11fc21b85768d7b119c1088d5109a1100e1ae8f1e848f19dc2ff833f07c23c0c20182470d7a179c1e880b08f8705447d5802d0f851f4e104815d0ad11f4622a8c650cee16ec6cf92570f8609a406f8fab04691f2e2dd8d9f094a02823e1c26b246e495a3dfc5bb1b9d015602a88708f6b0ef400847a9888243aa3d3c5bb26011e962eb8368848714d42dd920b048622dc6e647a38cf2083c77f8efb1ef11e1e346819f0b0a09c47f3887a8eff114422c8dcc8dff38f426a4525902614a2269c5250dfe134a164cc7b19260b2476641ed83da1d4a27cc5c12362039427c85f68ccf395c80d46659dfe1862153c399054e40cc0ba45e784aa1484854878b0efd15fe4fc813512bd04667818685067e0f8430386df0cee02642e685ff06d642941e884070f0e149c1cd824321ae110408c840313c2257c4e389a70fc24bbc4b5411987fe1184028811081630264058811886d70cfc1f08f030dbe47a420b8e6d0f0e19a414185210b5a0e641538df5079605d42bc836a8a3319dc5e685610cee17342f383f98d1a067c30086810cee146436f83f90d5d146630086770e920f84346819f0ac2026499b86670a32166c2bf901d0036039413886648907034424f8483242d04c6252901f0af619d433e81f302620e723cdcd4122a605d235bcd570d6d0b7616e86b702b6067400d80b88f33030c76481750f2f3adc4e7474d8e9a0b723c5ce571a3d1e1e0728e6d1062485a3b9d1f10b2e498a3acc20f0eae0e62127c34d049d1d5e77f826a8ea7361c633415d8d0248f2058c6df133e47a404c875301ca3cf4141841707320a9c0ae83cb005a006c2bc80b104e216b484f84d88ea7162424e8ef68e9b19e47bc81f3167d1cce10f839a8c8f0a1434991e91ea60a9c6fa8d7502ea038432385f70dea44fc45885548ccb447c332466781a2127c28d90a88aff05d42cd901d0e9a03921fcc32b07f20a346fa92568a331ccc33344038dbe0824201833f0a4219a4132841710b615fc66c8535094a3fc428c8c6d03e603f475b457f8dbe105c7ea83d11a5616dc1cd857e8e9b0f4443147498c0e19e4135858488930d34140823924b6421a0c7c449031d1cf64d48f5b137d161634686810cf219f42c2420f83e6083c35b47398aca14d430092e90d1a067c30380990e6e3fc47548457089e07cc1a08dcd073e06641488eba8e6f054c38b91491ec6040c88d4153a1ae052c0a2850d02a51cce2d3901e8e6314d40fb901f1fe219ec0f9916507391c562518f588e23111c68292588e1b4cdc33345e5962e0b9a0c7c4730a86063c3e885810fee179436246f79ec60c9c4d291488deb0aac80a84d68887410482184891afd0efe1df84428d9b4cd499544938db6147c24986688d7b149412a8dd110b9095629280e50dfe42a2127c255212d07de80f93011c123fc465b81f7049d1ade29a8b3e8d67164c07246a588ae45aa343d01f094a152a33bc0110d5a0882338c1f31fe1088636f81e507aa47c470891e906e60884072466d850a2182332c283054518de02c82708c67127c90b45f18a4e029424d45c38d2617040cf90608aff1e9c854456f82021f9c83c8df489530acc0194477815a3dfa1aece110d220d7221cc4d909ae127c85741d1815207421f0c2191fa90dee00c802b08c63c5a1a0ce830d0a00042d1844f00c2128c90e8438865b1b4431392611cde1b140fe852486033c5442080e484af024c832419f805a0d3414082ae8137025c0cf80af07860b0412b8015034e0cd48c48b4b07c20cb4326865d195a0a6414d8ced19ae31bc63f8cdb060200dc04d432d833e095c04b8335231209246ae92fe833f00545408257033e1a6c40e87f3012e0cb4252865d260219e4336857d195a07047c58f62865b0264254419f84ae351404c80151502025c34b85cd076e067c1968f470006085c1a084a50a6a3e6210bc217043611da1a0c88f10b634e488f88e10b690cb62e680151502351434b809704ae026499b86670afe067e04c83b724f61b6c9308003065a0d0414f85b5033e127c2668ef906f5156e22784a309a111de35581c709aa025424f90a286530acc53a4257812e11dc05783c30132095c2e683290d0a1d1c40c85b30add0ca604b8477015e0f0c04c8257002a2a0434b92890ab646cc0e7811d237a0ca40a083b717ea3b1c97f88191966325c63781811311156e10b85b11b42127c77c915f0562334223bc257231600545408697012e173400184770b82232404c83b717d618cc44785c30be2448426c9015042e086c8d88ce90ab518ce04b801515021a5c12b85cd08ee462c5f593370b8202641db85050a463b5467486330c3a2cec2ad86750f8e447a319c69910460f8c3288d3d15b9156e2e080990c2a2cec13c867505461f1c2ad45f18132170c26a84d90ade127c2528ea90d56072c2db81f70b35170e2e0804b0fce16d4807898b0be21c322dad09309a115be26c8ea903a5))) (q (ReplayFast.packedGroup 6 0xa0415b82850aaa030c122824724be377402b93350172186a123c2850506072c0f9877b0ead09166bb8d7307e619243b58eff0c3508d61428609000e0f1435183a48327001c0c98bcc832b0d3c8aa4193850a182434687311755032e3bd8e32800f004430286030ad20eac0c980110196091c0ca82450bf608d40ef800704ea34a422a804b09b108d61d5824904d20a542ec85dd233e0f8411a87c3025e09e634c881d0efa0d6456d42758d060eac1518007211210146fa419383260042123c3ab0022065459682458d220f541ad9262832b0a4400886050ad2004430286830ad61b7c87f8011050a09140ca8e5708fe0eac30282850ad6032c33b82830c060a3414583e1000e1f4422a8d2b1a9109160088193041200440ca83ab0326032c3028677050a180c146828b07c2091422d85d70f863172122cd9f18b906560088605032a15a20f6c33104c646220cac2850022065414581df801e001a0e2c05f1efd06561d580110326032c13c82850cee0a0c30286030f7e31720c9c6050ad5046657f8c888163174c5d4407d89762e0a008c3ab00fa1a441ea926306b60a341d5807d0d22160c1ea926306b609e4141856723e212040f2861d00221ab40cf80030f6a19dc1f584170402448c0f8875b162e11b40778fc10c3e02c471f839d1e1a38a401a805b1a1e049c4968e670ad6181c08c412786ea22bc74a84bf184206547d0411981da11a44f740ed81da2aa455b8abf0e222ae2076c511024e390c4aa40b183e60e5c0ba8c17018501f60e2829f038a02c41d580ed0d26067c0f686df023246ac18e828507a601f40c98861030e15a41d5919f05ba0d3c04081090e6637340a884a683271b7c1d5919f009646ac349819f050a0dd40f981751f5605ac00d811304e227ec6d58e951f421dbc3ae87bd032507161d580ed03da1b7c08c91ab050a02c41e983d10d26067c18e81c5067a13e45e641c587561b7c8d58693033e0a14210919f054609c413a801b00b205d47bd8eb702d624c208cc0b103da01f41fd86df074a15a2076c0b103da01f412280ed053e03b4025811907561b7c8d583d307a2467c30481c501a2039c73180810ae20424240870b0ad234e414d8535048e077c18e85fd0f75077e1d5919f1ef219341f583750c3238242b985d308f22a0c6d58e95097e019c3b782f71f42477c0ef8777236e0c8c84c84df2129091e29a81f3072a05d47d58ff1033e117a076c11907a60f441d580ed0dbe46ac210919f05460d9c30481c51cc6149c38581110ad234e41ff8e7504e90466148828d0ad20eac36f91ab07260e2c1e983d1233e18240e28e63073615c4293920b0222182c1ff920d048e258408c869913be10344b64119875604644ee424583da02c403e83fb046318247a38568818b00b400d8270816307b436f83ab133e38d403e83eb0ad202c420b833f065608c42f08693050a159c7a9819f1aea16dc0f982b702ea252407081d50f16191c76f85c3226600d422b8763053e11e415380f1048a031417c879320fa13ac83b42f9a0aa13ac82d42a786ea362c6d98d590f1e366a122c375048a20b448182f920e909164618d8b20a20be47cb4231875603b420b40b180fa15a434281ed23d20eac10c85ab0b6208c40588693050a49347a94231a39e447c0bb801b0fc102c603e80b101db0cfc30440b183da086434286df0756267c71a91e900fa1824326836b10ba02c487e921d0342179c12280ef01da0e647d582a681db0eac1f58283051603942e984db04620e5c076902f1c760b1c5624397872e1e6a076c065031603b2118ce95158903b67ff80ed1c4907b603e856a82df0bc46e241318c1e192a041cef11dd61214776407d979a181c1d581310fa615840aa868d033e18040f683d107a61edc18e83f91b02117403e804b0522020c6e78f7903e605ac0b789671482293c3168eec82df0eac2b083bf19c1020e2418baa80fb04c40f683ab0d1a067c3db831d07a60f440b785850ab23cf403e8589095615da03ec3ab0f6e181c3e983f903da0f441e9868d033e0c740b786011b020f9c2ac906d052a3cf419e856108ba05540d0816b0a323f0403e8d5f09e23de430d407d9186019c7e0815502ea00bc089808309ce231403e8aff1dd63b3c63d82311d5d14661d586070f6e1584605865f145627fc09c85188ab30eac346819f0c0e180415182711b9e006c0ba8f7887cf0eac2b086070f6e0fe422e83d307a216c42418fc10ab105be30081ed07561a340cf87b7063a36041c583e7051607b41e983d107561f4c2b0815502de120c75b8bbf0ac21cf232fc3ab0ac2181c49a89651346267409d85188907087c2d585b101ca12ac32f416f8756158430387d307f211740f683d302aa1804346868103421adc7e0816f00be1d2424146b787561584303855998162bfc28c4483825a168a0f6c3ab0c0e1f4c3a583f909061b64346875303da0d6c8ae44838e960eac2b0815507d60a2c1468279082e16c457f8d0e82631b642b28b6302621d641e9856507561a343a68baa85bb447c01192048263159436c8b630d1a1a0430087590716300414883e707a60f442b283ab026244d416e86b70f2e352c7c042dd8db20eac89a91ab0aca181c346848305ba14a43cc908482631a3434086010eb20e2c146829107ce0f4c2b283ab033e04c435b85590ffa) (q (ReplayFast.packedGroup 6 0x12c69491cf053e0a6c065806702a60afc7c682e5008633cc0938dab097e3a543b78fa11e621d72033c1a706ea39042cb81cf03160f0c53184790086049c6d58e9500ce1dbc17b91df236e1424283850b1845010e1ba9059213242fc725907b008612ca065c0010682128441a40b980063f0485783b10c6e0a8a02dc6910ad602e49748059009a016c1518fc11aaa0bea022c0ab0d22067c0018009000e0dd42b585650d02181c2c292e902d20f7406581a70aaa03b4025829f0536293416e805124a2072c0e989f103e6298c7bc86e91c0e38f40228513024e36ac25f8e950ede324c3ae817d0f7240142099006808b0dd482c90991de240ec725907b008a12ca076c0090ad616142b280cb0aaa05a41ed83dd25d21b3c3408691033e000c00380ed018605d408881930383070435741938c0e14a46a381930e8e1e1a0c9c52906ea0a8c76581d31d6e0f0c5318513068a36ec81d907b01ce34ca088c60712260f0c3c382a3068a3a4c18f40ed82d2161430386810d22067c00383b11a3e399c70387871b9a0654151839f0ade3a4c0f981ca819700242b5816907ba161434085650d22067c07680cb21ae044402880c31c521bc2065c0ed000e032a0b4c69106b61eaa065c22500961a44065856a81db002400382250ad64ba42c286070d021594348819f000615540768441234e044429480c31bfa129c238819d02ea0a4c75b82a3062a05a42a3816a82d3190c4a287fb126504463c58e67000237340ca8671073d03b62b586cf0012161434085650d22067c003855501da015c08887ff102a3244151411180ae1a443c58001074a0d4c0ca83c505b20cca076c56b000e089434880cb8d9e252c0b58a128173395c0a88dcd23a902ae2b58601001215ac2c28007015615942b582dd019a37843a940ab800e00242b58565015602e408886a30e8d02e6346819f0b0a1a042aa80b907863fe41cc8f79073e28ec374891322ca47f47628f2f1ed60a8a05cc6070f0e03b2055c007001215ac2c280ab0c0e1a342b280cb01723aa472b811102d226f439a91d482d315942b582a30d4605a41d282df08721f7a088c68d033e181c31b80ed85464c448fe875281971a341078399073e436c8b285788173001c004856b0b0a02ac346819f0c0e1594076878b1cce00046e68d87073e07e46f083e501c614c405c40ab8902038c07083e50ea501d666a921d0d89002600480718c0e15aa004c285000e1824340807100121b3c00192e905220a3414580750a523f040618ea901560444881822480eb0a14304800905160a34148856525d2000c367868d0d020a0c140800707621e2c03a8a2d0a9e3f0411a8c9f0e6e33ec6bd838b10a619fc192860d210501d61428609076208942b284b905160a4436782c10d1a1a041418281019611042a6823500ea469c18587170e7203942c080a70326190c2e787f90fd624c44b8889912f9064e6b6836d1c2d01d6367868d1296115c2a680011b9a09d40964009800e0a14304800900ea06361e186810d461aba03ac28b051a0a4414280751cae11fc72b888b0a52418a0b4c529210901d62b282250c121a0403a846719aa11fc1c78f2f0f2d01d611280ed041e044403a40ed8a5202e2004c2850c121a34141800705220a3414591890012395c23f8a2d01da327c7d5816900a637341f2839c82d33eac8c482eb1e324a9471f8b3f032503b60038281050a0a44146828b231200245168e5708fe0554304868d0d0213647e080531d0605440ca8731181d00262b2828b05220a0400480cb88ee0712004c285051a0a2c8c4878b08fe001c112829109721824346868105060a0422b8e830002373408981950cfe1cc4065812d072203b426784c905ca05ac0c6860d001103b68c480b9981e08944eb8dfc80eb3adc4d440718aca1a1414282830502001c148828d0516182405c800325d201d42948fc1018615347548013015604446bb8225034e0adc07691a7162e01c47218c21024f049c2878511156d049e9128a9a80e314a42898dbb2132392c6b2807081db0804055868d22463b4c42987ab029a32e430e8def0716071c07385a3006a049c0768a94822314a400983751bfa3adc2898dbb213240ec7b6811503b205a2055c3911d8501d697480030d9e1a3434284b9048e069c1228e83056e01d42aa8fc11b2a051464f8edf00020e5c8eb91a5085a0e2c07b880301563e342be86c3037a231417a82a502220a5c0c0d3150302121c7b442a5854a40d2088c2f50222138c14bcd11052e366a088c6f90df61e84383925d1c9213a472240ab8d9e35ec41a84f710a501d615b82451d06069c25c86cf0d1a1a142a08375089e3aa40008dcd046a044c33f8549074a09d405584bd073a07d40dd8eb7022235ec429832501ce0a9c17781dd05e601d47128df71c7605a468842f386ea349c7578ed902d239aa177cff51fba3fbc70b82ef052d0a9e7798e4d00ea402a088c4d502221fda13ac39102e233ea123c6cf0ba908d68d285cb0e3d02e614286090d1a0a2c1488685050202e433e8e83180208d412285350a521534842424582961a9211ac007044a275c65a4193981e08944eb842c8013275c7fa90051f2a401c80683c905e613b400440b98326001c11a8bcd050a02e43d1826a81730a0c14082b7050a3604294829101723aa484240b98506) (ReplayFast.packedGroup 6 0x7340a787d70b16033477b852702da12541dc8103021240740a180e924c60cac0d5856901b217cc0ad86bf21ae105c09582990ba60b245e28a69155629cc547857f08e6059c738412b8882073c14c812a839f2f141ad89b3138e279c4d38d9d1bf2131a0d5c605031f162c0a781cd019a3bdc78f87d70772407481181030212450493186d300060cac0e781550ad20e3c22e86810f5619fc20085751d6e0c5c0d5893b1272063c4a041cf8b1610cc8cb41cd829e3c7c0a380e90b1649e48ac81d70f5619d42bb8fed039a037c31d815b03b615542b441cd8b16051c93c8b6b029e065c93c814701ca03a48ac858b029e3c7c4a492690475065e2c58a0b10b619120a1c14f1e3e051c2c592790cc2043c6af8b6b0286282c296414f9e3e162c369814f1bce057c3658307021e0ae20a7c3bd0da6053c38084c4829f1afc0cb814f0ad1065e1de8f1f01d2051c8ac8103039e065c2ba83b90b1640748118d6924c61a042b081d30cfe00741a841979e3e03a40a391590b16043c8cf8f2f076a15a20a3c0e90b16498c36980e301a203840a38f1f09e2146c1a484f7039a3bda0a3c6d301c20344071858b043a3bdc27e81e30d9619ac20340e98b1649e436983bb1f9e0f440cb814701d215dc11384ab18be026429542278b161b4c1e88197028e15dc93c80e907760f4c357866b0d920c4c2628ef51e5a183c19b8f1f02060b9a0cbc58b24f2089c1e88197077e0f5c1dd86d324c60f6c8488795077235a423d8685063d0f6e1f48ee881d303a489c43d38b161b4c1e881470aee0eec258802f033a06e4066851716d610720a3c6750a7a051c36443d18da63fb43379136877f1b4c6f383491e6d0ec62c984fd1e5d0e868448106873714d42bc90d710fe1eb212dc25b07410e5e1a082a887233d8c29a90d706723fc21c7c6890ad108ee2c5851f079e08ec03fc42b00fd05ee364817b0cfd0df62c88f73198d0dae2de85de8157019c05581ad00250d6e4d98833128d099e10f821904ce070c0724353a3ee2d1a1a2c099159107368b981cd057319d41be4251821a0942123c24705710d06291916e8673014c08e81bd02a107ee7bb8dbe83e30ce41dd83d523e2498c3488f731d123ea40f881fb0bc90cce0f7846c865746f42128ccd0af10ca677c83138b161314189815e83a70ef40ab81d28247048c1f943038132001c0bc42fb8916000a15fc09902a90ad6367868910a6412c363425b894a4c04343854b1db619bc2bd84f71f221aba128c263020d08a60cc853d1fe107b60e2822881530f0c17582e3015212a2061c02f0186435c257412d9eaa217c331908d0259069624d92311aa5003e30281a50b762f2c0d285d70b7a16fc2dd867b0c0a098c08686030bf61a0c0f6800f074a15ac23d8a81179a384445e8fab0fbe490c16f836107b6096c037864509fa094212dc25703fa0f6c70182e5014e0bec07284fb09a107b63028568834b181413190890ad104363419103057e07b408691b30786470408e8329012202bc34181a504b611447888f5910061c9c8f541a58c0604348d983c32382047419481a523120c0c1e1810d238202448d9811d07ea07b419480af0d06065c6a7857505121c0a0f6c10d078647040488675057e098c8c4830303da065c15a849d22bd0ad66d08efd0aed07b630182bf078604348e091b3023a0ca40d2c1a5019a03843938da10b5e0caa086c10d03da0ad419481450e050ca619985bb0d7620bc12d832900010cce2288714856b04344178c7903da1c0a11aca811795043608681ed8d060f0c8dc410d8c0607b46388d77021a0ad41d88333096e08d42b64333815e00c4017801f08a248d46358524856b180c0f686830c0a0ad2086cda1021a0cae2988da08613143434342bf84c629d20dac135040a06d210ac683247907ee36e83091ee608548f89263057e1ac41d181fb046e3ea458b8e1c863f1b9c3b689bc86171324294856108b90c065e9809b177d03a6505858b0da619bc356866b0af2131436481f506260c0469580a70c463c7c08582e6813b15cc7f04037806e03a424b8d1501390bee27a91f285f3154c76342f78a9a118a164cc2104e30b245b24117803a045a069c099105e001a014c099000e034c04c80290032009c44e882f02a20be4185827105f6181c17b430b8776323a17dc0d307a20f5406b809501263e9490b42f9811e02441ea83ab0c7a05ac44142f7a4f6174c46d40d3875602640038093004e025406981750cc907a61de868303d10bd622c8d9f18ed0bce0e18e11218a03920a4c019029109b61bf83b684b709b412d8000825319fc11c81291ed50bbe17888fc854f074c0e7811d17e90a5e047809509a909d634287c70bdd091e2528f590f950916667846523b108d60578f110a6a31e43f691e0841f033c06683de83b31a442cd41c583de07c43d541939fd213fa0b4c5ab037215e2093c803105504466bb872281db120423f80d11ab5032e7238d11090e391205cc66708fd02ae6ac8fc909123f12033ce471a221224725406380c601a46db405b89de13b486440459dda349c2438eea8013351400440439352278c23989c8801302ac00486550dc9002605580030012011402d856b034e1a440cf800300120dd430385850d9e4ba40b485651d520f741ed814b028a3eac0008f79087e317c07280e70172))))) (q (q (q (ReplayFast.packedGroup 6 0x1c841d040458c0a00d64be8099175a00d45da804715ae01145aa927d0d3e29f440e88270efa1e7c8e8824900ca1d9c42c40659e4e2852022c06501322eb401a8bb515ae16345d68035176a01140f88bb680cb00d45da8099175a011456b927d14fa0eac8e882490ef246fa01ac099006a0ebc4658008808f011c5da8099119601941d7800880cb011c01a8bb4808f2d9c5bc8cbd175900d63538034808b2d9c04d8cbd16f100d64be8047172e2c7c0b38035084a2edc022827a808f25f458f8b9702ce0f1c8fb91610f121f6c0238bb7172e214c022cb671baa01147b44047972e16042af8b67008b11cc3008bae806b1eac5db400b80164af401a914100ca011a01ac045006a002c2c586d30986280c036867d0aee076c28e406d808a002c347927903860ca4501807f0b1601b405d835d0996379205dc06d0016280c02292bd0c7e162c36984c31d0a070c3479279079e049c0fa86ad212101b62c580351e5e15a2032c6850a6a17b2022c045006a0a84005858b0da63a14347807f207e3fb2022c045008f00d42b440458b161b4c00584c3257a18fc7089279008e34ac96a81a70006408c1798103021216c402280e706ea00d404c8e850d1e178403f86850a6a3cbc2a9920b02f6353c155826d071610b46658d95019636c4178808703ba09f4416875d09d61c1c6db806d20ed011e04c858b00163c7c50180bb01b20552022c10b021e3c7a01ac601001749e42c580c31e3e00d40ab80470d121eac2fc800b0cc2149c4f581f501b5002e02386a7008e1a0436986af0186011c2c5807f1e3e002c2b09279006a053405e87ab025217e469580e50212181422e81030d021a246a086d30ed2067c022839f1ffa0a2c02f40458016030c78f9279006a162c02385f90f56053409480e5021201fc2b080bd02ae357c695860500064ba422e86890da61da40228103019600fc21681af010e36540cf83750d02350475b806501ce16748a0838b14c6332c6d882f109660774810907708de25e2094c1f5193a252205ec0c31e3e00d433987910285011e04c815701863c7c01a800b00fe49e42c580471c221a4484584031abe0c4c81180e5021215a4342853501b23cbc86b920b025209b479d404782da055c18882870482011c0b9809900fe0edc0618f1f006a002c282865d051a0a4430486450ad2333c1d08d9f07de1d8c5e28eb705ca265c4e389e7134e257c2398319017905b604c807f076e055c00580c31e3e49e42c5865d0c1215a40b68ea51e5e435c6af84c924a20a4c151416d819a15a406c8f2f21ae07d40ed92691b59055e0ab858b098a19d42bb885301863c7c01a800b00fe18242b48cb110b6094a0abc58b10a64b4403f86d30d96131433a8fed236a15dc0618f1f006a002c7c781470ad1053e54e8499157504ae42d8608806b162c27884f70675002e2c580c31e3e0e1c01a807f0256330450582bf00160362095c03501863c7c2c586d30256216c28d81430cea3fb40a786cb03ea056a0a7c0c31e3e04ac2c5885b0a36050c33a857703b6053404c927906ba00d4694807f0c42065c1888569076e0e6c151414386261914262412b806a030c78f8143098a13dc09583ce82873c7c2c586750aee026472b882a8257030c2c586d30d920c4c26281f50982191201ac6d3006a19d47f681bf0e0100d60618f1f0b160c4c26284f7006a3fb473e81bf0982031c3b086830c1100d6369866f006a06fc35740358cfa1b4c33781930a6a19e40618f1f098a13dc189858b0d92069c1c3807f0b3a15ec06d83a902da129406383c1078607246f1812b019a083c9558d291a82055c9018569006a000c1d7818b085a365406582a51aca49741c08705030247948e48d9a8257162c2bd84c501860c4c78f84f701b60ea425286d3235d036e03f858b1962216c1e740c3a4f2162c36980c301b6086c0db8fed0af619d418981e30651036e2c580c3070e01fc36980db20ce19d40b440db8b16030c708815b01b20afa061d27901861a4406d812b065245042b485350be6482c0b48a0b0426454a095c0c301b64b441d8856881b7030c348831321164b442c58e1100fe49e434080db0f2218e4313832908d62c5c8a08ef70cfe05b429e87610d4e0abc145836f05ca0f1206dc0c30d220c4c968858b0c0e22f432284fd0af606ec3b040c380fe162c36980c30d1207143b440c380fe030c65882348187036c2c587ab018503a63a8809712cd036e0f7807f2326162c42980c38c1201fc2c586d30c06030c08580db08ea1b2c183924f1eaa03a206dd32b01b5030e03f858b0da6030c2bd857703d619d43b440c38b16030c36986cb00fe131433a8fed236a3e3c0a1812b028f241486b414381c642f2095c58b0186214c2b440c38c0649e427e816d01863be407480ff013201fc34186d30d5e4a0c1e240e9a4f2162c3318def24e63fb2061c4fd0da60c4c31d86751fda030c92781b9005e003c25840c3862619d47f6809900fe49bc0dd83c480ff49e42c586d3028e01fc10e82191e5a099c10f8ef701ca1eac0af86cb0c6218ec33a8fed017606e401784b1043a15a4109860880ff051c074858b0da63c7c0a7812b10a6131420d86cb0cea0f648ac8577033a056c80e802d00fe0c747c780c30ad104ae0a78f1f028e162c36981cd019a407409584c300fe0f3a095c18f1e3e) (ReplayFast.packedGroup 6 0x197428f852100ce041415186591be6169c7ed841706ce18545ad8679073615e41e58dea80cf00a40b986150b923afc6f984168057055408c40198c0e03ec303856b1c5a17fc03b80b300ce180c2d885ab000e02e493180190056023c04a927b08c23012033c60700ee02cc0778603020a019c34280e9190d019e08286070c06000c3ba8077016603bc2ff833f0dba0fac3268071043e086418181130b6216ac079847b1c864b2c270812301723f040128067010e050417683230dde1c646e18d4282830cfc12a84e50cb21d7a091c0e90e36004c22e91090a0247d2089ced91eba05fc6d341058c0e03ea077c0ef020a0fec0898f0302461a142b64123880e0412089c6dd074a0552082c5ff0c060cfc36e88651c5e0ef408b863705460a1c071831104463c4c8fa8df281df1b7407790ff000e03fe00c905c81df1a140aa8f030ad902ce03b85ff0c060cfc36e86a91fb646ac20b83bd0166045c6928d4b0c6e0a8c75f839307163e02059ceb703f247dc1ca879a80ef17fc3018607067e1b7414d804b1c3a03bc03b80ff0d523f6c20b83bd22f204142e98a57022602cc54141139a963d24694804d00821bcc35f8668820b012c08292510046354c379810b801615aa082c04b021503fe0258607020a008c07f810b9e0215aa07fc29b00963874082911f003a0af401191cf0c0e180c001833f01f6174c52b80b314d22a7455d857f088e3baa059c271026a2b7a03bc60701de0a6c02580d1004601dc07d80d1223e006c07180e10096052419f84d30dba11b40dc851f106242cc25d80b280ef387419f841723a618bc03b856a81f73c0c2b540ef8292001a059c5d3183d02c60bb8e42806300c42e482b300f5027e2218d7f09163a1a03dc61520d61862037c001140a054201fc0cf2421008628a8fc2802f1aac70a8747077608947aa80210ac2005a010c6672265005e1dd86ab0e8e005c010803e802f005c037862700f501be355809f001e005c01088bb00dd027e00b802100de3b8c04f910b0c11027e03786ab0e8e0eec112800b016101ee1dd86ab0e8e089442f85ab217901be01083bb0d561d1c01fc2250b563cbc5d54021802e1aac3a383bb00424284061800f044a3d543b5800b17a500861dd86ab0e8e089400b803f0c1e0b44010806f00f60a140a083010ba62f4a03dc6ab0e8e0eec112807b0c1101be1dd86ab0e8e08947aa80170c1e0b6403782d105460ecc055809f0c1102ae3498346813f0b4400b860f0d561d1c1dd822500f716c4334406f820a0b7414880230cea14d4700834700bb3c04304403f804200fc025829f05c900fe01f8021012a0eec355874710be017417280ff201e3954037828f20c501be1dd805d05ca1aac3a3885f1eaa2c5c0f780ff211a385415183b306ea05642aa8e570166014c0a881ab0226193400182c10dfa21cc6c782bb02c60bf403d876511ca0bbc3ae91df23861ddc037407b8e4a1cac8e186ef00df20ec19080fb04ed01761dd80170d561d1c42f8f55044a042c16f8d4d08d60cd414e828d0cc618241cc840b00063f040cb8097177d00fe355874707761cea010c3bb0d561d1c11282c1233a0b6c16a87c9053216c407780031f82019c02e8553085e118400984b9007e027c384870523b647941458ccb107641dc6cd807b20f5005e355874707763d5411280210b56158400b806f0a6a002c0b480d91e5e00bc08e81230962051c14c828b07320c02037c6ab0e8e00840378263077608947aa85b10d5646740d2829922661f242d8826108c2418a037c021233a0eec3558747044a16c400b87c90ac238540178e570a6e406c0d183f30aaa01bc055828505320e62055c3bb0d561d1c11285ab002e00848ce85b10ac21f247aa8e151cae406c01781a30a6e155403780ab1d4a0b6c42f864b0cd21822055c69102bd01be1dd8a810766067200bc3bb0d561d1c11280210f9216ac2d8919d10be3d5470a868504020f1c0f78d7300de1afc00b83df0016252c06481b7137a395c29b901b0aaa000c408837f033a02ac4b48a22836f1a1429c834f036e180c64541b7869e17b40ca40218d561d1c1dd885f1eaa08940108ba50b5603620d7c29d1f8106ae1cc8dcd0e9e0ebc304419d8ac22dc40cbc5610aa602ac84d40218cc60084085902c83271e2c394418f8532367a0bdcf0f01ca1b1c182866882db3db4088887682af0b840e488b0824f262405ec1571306049c05e860512fd02f605e89750006049c4bd90ab12f21af44c084730d4e339205ec00302f626140b68127088e02f43f4897b1d3625dc89e871682f7181c093416d824e181c09386cf0d02440c4bc8003130a14540b6898108e6049c367868900ea260c2ce817b0a5233e20bdc985129a000c28a859d024e2c644b88925101e25ec3d887a90ded05b63008127824e26220b2c721020d049e093856a82af25ec0a6c00b0069050e1d7812981320022093c00b12f5043e21882f682070f0c0e840e79a2631e206dc68503cd030e131800f020d02f63f19258817739bc433832c80ff1a6c40e88230ee20f8c165816511dd01b629a90d71ec60b5c0de8ff0808f038c25740458b62044201ac035008a2ed404c91d115ad00d61248047170e00d40228bb5020e1a7c40e87cd0a862edc5d88441048e2e82032c6a71de1011e0228bb501322b5c01a8bb10b76)) (q (ReplayFast.packedGroup 6 0x3240518b948193431c0889004816f173409440b39756000c06480d711ce242c0f6853104162012054cbab0ac2173405492631906050a054c6a7172a2eac2138c9902ce2c72051c16708e62ce204ad1d11615023606780d11add022604c8ad4810f041c17a92290741016e74a8d65058e40ba01ec6850d0215a2008c099002100ee7a085a906720362007c0850b4e34a42d785610112003c14a828b0bb2146c2fd848108aa319402c854f1a2616c434185230b3a20640ab8087034e48f40a281bf00023b7c6658e79007600f41ba835d011a3eac67381d51b22028c608805b012a36541e4882c8147393c84e907f217240340f08fcc812b30442f18d95085a320409e90b4811b021466580630316000c6ca842d118a0f24178805b105a40840c081fa807b021421185611996146c2408d2900c611542a085a70b62173425c847d1502062c5e2812703f634dc7be8f2301e200f427782ff089a1d54903403b8a3612042d88d290a4200ec1ae812708fa2a045418b711b2a10b40658181058a366a043c45502ae003c14585d90bf6016468986830f1601041cd81510fbe047408d808b010e001c1e24087810e1a52045c61506ce1b2c32040898d0637245cd4087864a3ed40ff4085812a3f4c05180850112234447b8249010e233422a8d9e810f022404287f31f16234403688c6810b02548e88089117e022c44280950f822344042808d010e09242e9803121f622cc04a408b8ee2234404a8087011608ac07988cd049216ec1d040a5893e09cc3094089918202a405280dd117e231c468808d010e129404c889b011202bc20f9188814b029405b80b2814b03a43b888d1014a0254043808b110a019c11582cd0132227c4528add0a421c32059c8850ee20294043808b059a02cc3ec88d081d31dc446880a5010e022c44988f5059a243448e8e13124102a605484b901d2037612480dc81d303bc04a40dd8efa02641aa889a81531f0406e88c0814b025434d88b5014a02a446a88cd012a00544688e8911bd0376046808721c1022639f8089010e03e205bc8850ee2021c04592cc814b22d404a80a5002a03a405b80dd119902de04a80151242026445480fb01d220743e080b7103a1df439f80950112021c43783551cb209241d088c081f716ec49440f99cb221ba079c08701160b3a074c8d101d22212077c107119903a640e87710116021c1678249012a00544668095103a16ec1d085df0882437c46040a5814a22d205cc39f061e0e72052c81d014a1fcc05c85cd010a004205ccd0b1f7d029605288cc816f1a0c086923d117e345c01a40a581a6234204ac8c7012a22d405280b711b2237c67f82070e8a1d0c3f7879d07e20f1c83887aa816f053446f40a5814a21ba054c60311a9029646c809501520292059c60311f5029646f818d010a022404586890d9e02cc62f80b7014a1eac42985f9087a03a423c8fb90172083c6f78f9301de377c7db859f006903be23c80890116189c29787e71f6e3eb42cf88e911220c6448b40b987ba02e2074c60f0d6102e604280e506ea022404584791f5e2c5c07e8101070a0e0c40340a5816e02cc62f818d0d9e1a243408089011602e4074827b1f6203cc07780a481e7022c0448fb108f239bc30592b70fce3e4c7d683ed1169029604c822d0112022c23c808501e6165465492b7014a3e4c07283071f5a0fb447640f399e221e489640ef875e3eba074c089011602dc0c680b3017211e40748ddf1f6e1b0c7dd81fd18be1b3c3448099010a165c0778fe3014a03940bd83051f5a193c49340ef88761a04044808b0cfe03bc1bf8fae81df022c0448fbb10f23a3c7d3868b119e119c2f18fb281d302cc0c680b701721b0c04580891f761854044808b0b82233c2338fb30bc63e9c1478fae8173317c36786890d021ac4307827b03fa189420440b781661b3c344818d0d0202dc358860f10a609ec07c8408816f02cc05b8cf3010e022c3d585f903ea0f7c1d78e3681671b3c0c686810166070404680890d4e3f1a05bc6cf0d020702059c6cf0d121a040468087011638e41c686b101661eac13d80f9055a3a8a059c087011a022c71c838d236a0ebc72440a9918e002c46f4095812a02a41dc85610112021c05988a310ae0574119887481670ee434080b3016e48f443540b7877202cc3c2815d108502ce05987410f9e02dc09d8544816f4a744b140b38112021c72c81b3026e258a054c92b012a002c48a409591be00d446c80950147026444d4095812a21bc04381b51099025634086d521fd00c629c85350a6e00c40818000811f02a415880a30b2a1aca03bc44100d901c6071863280cf026493e8ae124fa026456a809900ce2b3403380350d3e208c1f180050882026456d8071104a1fac03b8add198238642c085950b26168428288550c6901de57390f080e3026416091491c262b346578adc80cf1a6c04c801503ca187401a927d00ce2b7441183e315b619442828e73000a110456a914915a1019e00a927d01323a2456d4019867e00640828071005201dc303851f0a42149c0338e2f07fa3c7424740778eea1b7431a866904ca105c2db86f319b1019e00c80710c0600a4082833f0a0a197428f85210a4e019c14d8df3223e00742e98f49016e000c20b831d0c2e2d6c24a853f01d209c40a74067867e00642ff80710c06) (q (ReplayFast.packedGroup 6 0xf8c04583590c3a194456e40b384a20032052c00d0166026a030c4551a260da405281230ab6128c0308503193e046c76d40b39a2611541b4810d266e048a051cdcb1bb5025604a809b80b62f3204ac00d0b760e848c540758c06003604c800d00ea026c21a400d801a02260238d44801b00140068a8100ea025c6a285351cfa04cc3ea869f103a00f404b8a8115c23ac4542910307864744124915f04de0bac1588d3e80eb01d46a24083807a21f42484075977e011e0058004801b005400c8bbe800b003400280c9174500363028005808e180c5d18ba9001a011c5d5918b17e2026403a8005151249f4571400580062ea4002800d008e2eac8c58bf10da2180c04c869b103a1fcc92c808302822bbc56388a71c2232ec1be858f02261a440bd408380062ea434d881d0fe64964413879f000a00340238bab23162fc493e888d14de2acc54a8f730d2202ea002cba906ea000c041809b000a111c5bb4083808e180c5d1407f807a0f0c852856a808f2e940448ba9008e49f40068bab14f600f41e180c71a89011e5d1809900ea2ea40238ae30e422ea400680872315011e5d4800d04a202648c580870492011c03f91d114c9011e0068ba9010e092404a40218b7601ec30191d9008e0912006c127001a000a009c0411efd00360068ba914263c9c044400d814600342b08013040628dc3028f5b1489004e05186070c0a02da006c0b30146158409e809902aa00843538e991eaa1cec0098d2702ee44840068082802701cc90f913f002502ce30380b28147050c30380a2828700845a9803517522e9434d88270f3e20943f580a3142606a45d540a3974e00845a980351426081c051800302862ea43028ba28147028c10380030a2a1bb45d440b3813202ca0a1c5150dd905065328067161102a605692008043008403ac075175100860108607174d008605480350152000c01083ad175647c493181e507aa448c2c0861d082e0c5410640fda4c6320c07e40a98c0e02a209ec135027228da010c07500422ea203ac0191755008604c8141004201d44b14021828204f43c281410042158404c89b501f630b20a0c0210c9a02a2059c0a30c0a2c2203ac0fb161500860108bab084e032405980c900ea181459b40759756032434480030db2059c30083b50c0a312403a823c8043000c04c8b01186a28fc4e0802101f630e209ec607139904de09b8188827704242d3911a826f3fac3974131821213dc9494129890e000a003c099000d032e06580348247422422a826904b2477491c4021a4ea0d0c01040ef84d203ba08dc3250c1e097a08ccb7b177641cc53f8bbb06322d5a047c3c305c6023c175408d9c22002c04682a882273dcc708800b04ba17c207ac0bd15aa09345d140d5813202f68e88ad48143070c36988491c22002c1798d2b014e1e34144405b80322a0202ac515000500a674a805b058638ea00cc0190daa030c0508019005207a40898055023216f405e85db20021ca410940bd813203d480040558142015400c86830daa0f5430185fb017a03548d24119805200640f480a100aa400434180990742084c12c811f0a9e365a05ec0a10032044c36a8603017903d62dc83a103be11540c940a18032034c04c811315aa006405081e90b760e840898a130d3620743be811311e62e12050c01904b200a499b8019105e03d491f8029003216ec050849f105e015434e85510032044c02a83631f1e1b0c2c8835f043e04c207ac01900aa044c36a83631f1e03d436181310b5628c207ac055003200a434185bb013219fc1a8811f216e028424f882f0d2e075c80e85628053015400c868302261b5404c8107005204642dd80a112e608b411c8363249500a600c80f50bf60f5430180550d061b5401480d581aa088207ac1190226006408380f500aa1a0c04c85bb0142492c069822c80ab046402a8019020e046c09882590d7e0c747c7411b9a8a087400c80990236395c752838e8237006402a810704d209646a28691043205e410f821d02261b54091919707f6046c0978107049202642d586cb06be09e2091c01900aa041c13482591a8a1a4410c8179043a044c04c815502370de40d08f050001015600c8d450d2219cc08986d503d23f3c642811b04320fec09185df00aa13642d68d2b0d9618ec5d2411b8d221b546a280191f9e3214339811b0252177c098c29921b104a600c812388aa0e3a08dc6d507ae0f643608ebc8233044c5d240198226046434d882307c6079430e801907aa0ef408986d507562b3c4328419062a194c48840bd86c21dca014c0292349006600c868f0b32046a00cc113013200641d58015161200542e8401981321a5c30480190179046e0898119802a2e8a089c6970215041617c92a082070c34418813081fb0ebc2b0800881f70ed400c40f98f4a0e82079c45306d503be0d88106810b021444040e9810a1c6206ec0850dc5035e75b812681a3216c66c91f481972b9c57440c98c0e028a05bc0a317da02a605180a9016718144e540a980062eac34480a30d9e1a04302890f186e0ed4300822118924ba459b83531111028e0518b851eb6000a051c97b1756000c5d386a70ac202a405980b7084e180497480c901462f94594888917dd032661a8b351112311a051cba700062eac3538561015202cc05b84270c024ba428a820b02da) (ReplayFast.packedGroup 6 0x54404918b0026014c1278cf70d56006434b85ff0caa1704370918b0026003c04c808b09b21e2c0544053801e462c04c8053055613443c58ed480a7462c0098021050a178400786ab0266005401380530aaa3514355918b0006003c04c808b0b5216cc72b812309a206bc04f81631b1e09fc25b82bb03ba136c0424053a316004c14286930cf219f42fb85ff09ba13dc0458530804f462c7a48d1f21ae012c3ef4021802a1a5c2b5918b0d561a5c7a38608802b462c0098375001e000c04c86970bf6030c22a80e701e611fc35590a10ad6153c099808b0b5216cc16e8f41229609fc7e081af013e0aec0b18053067203dc147892f1ac6363c37e84db05e20bbc8be80e8801f003c0068bb92316004c00a86750ce61a44030802103ee009a030d18b00260054349800f0d2e08c400a918b00260084349800f0d2e01842d882170c11018633a918b00261a4c03080772316004c033802080ef008400786970255019e33985a70aba129424f81d880c339f40024027801e019a00ad18b002200848c58015089e003c00980190d2e009c1e18061140a09d403f860880c31d1c2a985b32365009e8c580130042005422b802702820182013c021001e1a6c41183e300320034049802711d6225414b90490a0a43c432e891e80c3043476f40158d2e00542b5403d878602bc8c492ff03220cd42924015804200f41e18014807b462c0108013000600f403086db0a423c0418d8f470682223c02581c9038e0aac7bf81af0aaa034442d802d05020d3433a834a80c3003c0068bbb00c2003c0068a7e80c3003c00c800d007a462c01080130d36018434883970da613cc5fc4061801e01ba01ec00f00421a6c41183e30032003497388eb112a49ec28290f1123d005604592fe801f00848c58099002a17ec22a824904b209a4301812d025e003c0308278801f462c010801504d2096422a812d05360a64001800f0b6900ce25680048043022401040318d36208c1f18019001a0462010c0312316000c04c8d45006601bc12880150b7617ec12c80211bb6063c3ee803c806701bc8c58d45078600c400180150b76180c2fd80ef04b2442c92b8ddb019e038c05a852d223e00cc790818f1f8100ce8c5801504b200c4301882f006612b40a9809d0b560ba2018c077006102360068bba80ef462c00a80991b71006603b8019001a02340698bbe811b00645e64087813203d203bc013231501be0068bbe806735a494b82510b760854077803304b231942fd8107012a1dfc12d830904d61e9c25281610cea15ec35c81f30745019e0068c4a80b305945704031801a2ee200ac0870faa03e2008c53500090036001869b103a1fcc92c80670b9a003400a869b103a1fcc685833104ae0042006c0770b0e1734006807716fa001403383c32316050c8cb8a05006219ec33e869b103a1fcc5c7805922be342c047405989561ad2018c69b103a1fcc8c580670786025c32680770d2e02345028b7d016e00c437080990d2201642e385c90b9e11042aa814b028a01ba046c07716fa019c03b83c3013205348e8824905a602345c1414d95b622840468af6812f35140a180772316019c5bf8bf1012e17a45be4143970601de34d881d0f9a000c375814d00ee050c3f98b8d22da04bc94d414d80ee2e92096cf171efd0396252800481830cd412b91890bfe093c00185210182066c389814705b218a4315921d015a029c025850301ca3f040008dcd0ad23aa40b88539097a04b4840885a828f0bac3558e5c8287026456d80778d3620743f9918b0b9e01dc00241418452001209ec5770009036606c800480cf050409e8067008e0fda0a0d27d027b026434d881d0fe61df48c58a5f000a14d42e7888706ad04ce0c885d2824728b401d411f8bd617d402c40818096020469684d8807b00f498d411b807a4862089c03d0329043601e8448819700f42f740c9807a341a035c03d00d5031e01e8404818300f485240bb807a102205bc03d220502ce01e92b6814b00f408f40a3807a33c204dc03d0b89022e01e881880f700f411f4075807a324202dc03d0d5d016601e867e8083435c002401380260a6c04a4013807a022c04a8099001a1a5c00985bb00b20064134805b18c2010202dc00d012a028c00980990116029413485bb105e01ea02cc00d0132022c02d80a5012a1a5c1d980750036116c02c83cd013616c406b40a59cae3a9203ac00d002616ec41780a3012a01d403dc5dd1efe435c11b807a80eb00f4045800d0132004c2dd804100ea1a5c00680990116016c1e2919718c101d600682630129016e05180750a520254124809923a2032c14c8cea802700f404a800d04b2098c134805b1502022c04c86970bba17642fd869506f2004a051c08b012a026400686970f1611546898003053209a412c85fb1efe3c2c7e0800f0ad5026e0068a81012a000c05182991f81022e00680950bba022a010c453105e03040a2832f03320082045c0a500ea003404d808b042a14a404a8003053202ca045c00d0136029404a80750d2e000c1d9808b0a521774059c29b01463f02045c00d012a1774006809504b2003404d882f012a490401e800d0136028c34b83b3016616ec41780a5012a092403a8099000621f42aa8d01025e051414d84b50bf60a2c91c931b1f821a7c355850521d22074411822d0efa)))) (q (q (ReplayFast.packedGroup 6 0x224003802500ae21c4080841711ae115402586a10106021436c83d50031001e3db800a8007002c36c8e7f00160004001925115fa018c2a9854d01120ee42b0854101024bc49708529193e0c2c25c8c7106063adc4b186a10106001c38e8e9910ee40147ee8e17200e00e408a905706da10a437c824b01b9001e75b80071a4e344481e8d42800f00e407880790df21bec3d08707000e3bb409f8eee800f103c723813f1c91000e00580890772004400180130c0e001c4ae8a67026a27da009c00b0026181c4ae4013801602241dc8561006229c45548ab714ce06144fb40038016004430080130c0a002c00084410ac200ec4ac895712a625540338055000500ee00580010aa6158401a800b00aa019401d8b3d084a28a47af81831b79004e008808900d2001c4b08061026a27ea008c00b01120ee4026860700d2001c0098a1b002227a2003c00b000218046a885531de23bb4003806d0292349a034c00b0c0a0ee407e4061801600042a980890772158401a80550076001c0f9806910d9013600586050016049c01883b9000218046a88441011215840098035009a281c1a28b0f160608140338167200a2cf47b4404d90962d0c52881851879010602a80348077002c03280b100c1004e0058561006a01546754011826a2c4a000c00b01120ee42b086a70d421804046814900960a7c14d80ed011e0eec04980090522181c008804105ba395c08b91cf1a52013406691e700d60c7426c811b02b6000430580290026332c03782ff0075004e00980950a25004e009822f156d00ee8048fc91c9640ec01d907a812b29b45308a97152606144f740938c0a002a047c00b011a0a7c35380890ac21b64210833308310236046804080330064151408d801618041dc80891cae11fc3538561011a181c9709062811b0ee404480ff000e002c1dc80890db21a9c8d586050cb6181c3008e5708fe045c2b0808d067a225c2929062811b3b0420b408b921214a2037d0c321a601bc86540899632002a043c139026d0216300800a8103181c005c00b0ad5000e001805fa1c61eba02ec0110279014e072805d00be19e42a5403381ca3b6a000c03300be014c000407f80ce000a03dc06d0f8a3bb203bc0771b6a01b485d407780de0bec6db400580be32a400240699c963f240d68ef080b304e43c0403380b200cc02f400d801a002e023800a80430084222400d8c0a0ed4006919f018e38d2007c129200a238c7b4400d8ac218041da8099001a1b7c1f58155001e3bac03b80650b4e16c41088ef323563a6477684eb03ba01a40948d2723da0a7c14d829118f63b64757816f199501de03782fb1dda03b4693400f8ac202640aa83b5001a180422e8d511dda003c032806d1a4e0204011400f8ac2495422e83b5001a02640aa83eb0b3a169c2d89251099e3bcc74c8d2718f60dec07581dd0072001c0828c62801b02643e9800d008e2bfa006c2090ac2049c04c8047001a04d400740619eda05f4804405d81ca018200ac639002a01746b04003891a000a037c485000501b6244800280cf11cc00140058af20012030c57b0009017e2be800480bb164c00240598a760012029c53d000900ee07591768063026407d40278b761f72010c5cd0895006e3539004803301ec3c140178c0e011c2b5401589560012009c50f0005002e0058bd2801f002c52e400d962a002e6a2918b001e0264005801500320f147a3400ba316004c0078019002a02641e2918b0d2e002c0068455000a3f3c2b5918b21ae026401d400d80421a5c085806e8017003400b801b0042002c5df4021802a021a00dc017001e174c12480990036016200bc00f0ba6092400a918b013200d401880d500b24a0438786910485005634b856b001e00542e980170492026400dc00b0179005e00780150ba6098c0374015802a098c124869b103a1df41aa800d01322b6200ad18b002a1a6c41187b30006003434b801b0042005c22b80ad00ba15aa010cf1712020a5c1b2891a802f005400d86970c12005c8c580130132003c3c58dcd0d2e15ac00d8021002a0cd4389805f00a6009a02fd18b0d2e004c2b580150e26148426a80a706e601ba029c521201e0b940a3800b0205009e8c580131efe155486b831b049e19d40514017804e462c00986970ad6003c00d86bd004200541ba8003145a182432683350a423d1c78080a70096005c0688d8f0576027c13f8873082a0bba013d18b00261a5c2b58099001e1e2c00d82811d060004146918b00260a0c00a800f0032026434b8609051e1c4c24980c102261a44325401ba316004c007809900c2006c013878b1b99009e8c5801300360d3c33d869b002a17fc03082850d26208c1f18697003e115c056856b0dea135c26c85f70a0a0d74046861d0a66195c18a87f08037462c0098061050a1a4c04c869700a6006c00f8457015a0abc2b584d7004e02ac1c8872d053a1fc2013d18b08ae13642d38523003e004c1428693001e009c3ef805f0a6a0ddc2bc40619192234a029d18b00260264007878b00a602fc06d800480a7462c00986970ad60264007878b002a003429c80cb01422efa010d18b0d2e15ac2d4802103e60362010d18b002633dc0298457089e37343558021002a043c04d80cb050a19b43a78e03053a0b8a029c6ab002a462c006805300c203240368c4a80c3) (q (ReplayFast.packedGroup 5 0x1c02a88ab19d6004c12486bd015a110401e809f2009007e00a8011010a001404c8acb12c600d404c820b160a007603381671ed23cac04e8480802b049c0428bc7002202145cc8005002a348c5a04015802e00141058bc300aa33ac0568cb48023020c008806b010a019400b800500da01bc03c805519d6004c220800c8027017c03f400d800a005c01f8c9f011e022404280ab002e14a404780e5001900460428d2300c60174052800f80ce3392003c5290a2633aa002c0990076005401d8047011a026404280070126348405b8fe7001e02cc002828d02e6004a002c099011a011c00785b119d6024c0028085000e3544018803b1a4202dc7f3821b054602544c48bc700f607ea007c005000e026401880d6800f021400e8007011a08445244007811a02dc023801d000a003c75b809313be0074002800f1d6e021404c804712da00ec00f8851000d003e0428005003a024c83185a7034e00ec023808d0b3a026467a801f017e3df405b8637002201240078db71a86155c61f92c91855007e0238d37008642ea00ec5b1000a0214831847f086e02f2002c005009600ec928809300721172002c29f008e012c039803b013200142d385b102120a9c88f804f0786007400f8ed5173e2a1401482bd004e02c47b390c10aae008a002c047009600ec04c807d1e922fd48e78cf50eda033c08e8121054e0f0c26c8005056e009c062801280fb012c26c804b017e01f43e48086817f011c4c44087809601f41009121003a028404c8ceb008e012c039803b011a2e4c5428b83005208bc25d82b7057a18440438eb9162501f6023808d0b6e072c95c807c80a3014402586fe804742ec0118db6817b0aac66a813c816b1fd44e140b197264b245df400180020e9a022c0010089002e185800a815f000415a800a815b000408840ab80020dc2054c0010d99029e0009310814b4ba400540a3884e002a050cffb0015027e00089d6813b00046bb409b9b0e002a04bc853001502560008388811f1b3c005408d8dae002a045c68d00150226344800a810700045a8407980022642037c001132901b6000898e80d700044cc406980022b92032c0011325018e0008b2a80c31a9c005405d80022cba02bc00117f90136351800a80771584005403989b20144696403185f23aa400586a10bae0292015cfab019a3d2200dc00b0d4e006c38e8129200500962d291a30fc900660238b92802b011c015401380522a12008d037206a04a46be400d802a022a003d2c912a10006000800d0ac9000e693806d1dd9000600583b50016000404485610006001c46b8025099a004465b805c8023002c000854d0006) (ReplayFast.packedGroup 4 0x21425c86bd002a3bb4775804324aa005c693800319d6169c02284cf00163bcc75b8c7b1dde07cc214816b006d005e9288050802b026401d815501264b244b38c888023001c01d8018801f012c14f829b052200a4007802b191100060008e5a801f0014045818701760e62006c005011602e2003c00f0b9a001c006400f8126001404c8923001100362b28005013203640488008800f001404c8a09001100160408005199a05e41e680df005a0494003811f050d001e00280a302f203841e6802f167a11f48de8007001a00448998085001e029c16f88b8801f021400283cd005e05e40709133009a2cf423e80a3237a003c15180751171004600383c3014e003e04c8093018a0a8a006c04d00b5001e51480058126021400280990022001c00b800f014a007c675801d015a003461d89c504163adc018801a801b001400a8007002e003c00f8ceb015a007401f80af001a187422085531d6e02d200fc041002e2e7200ac0050ac9003e0038085014a003c00a401d802e04ec0988096800f00540088085000a00d4003820b003e019c00e8081006a2d2402a8ceb042202b4802401f987e00140408011000e007c01a820b188a214402a88ab155a33ac0128817049214a47508a42800f272400f8005006a0054042806713be21444b0808113d2))) (q (ReplayFast.packedGroup 3 0x4a3c578400b800e024c01d800108ba002c00840018006004400a84412592005c193800d000a0214000864901be0a0c1cc809b02e9005e0498c54802b000c0088093013200544f48c571586016458940158006004404280150152375400c80170272049a00bc0850032024c00b92df1579005e04980850f0230fc629801700ad006604c8069162229ac58280178632019c84a4015802a00360018071010a03940198053242e19ec0f9800c802b000c008809318aa026456d8ac100b22792001c007014200440038093007602640aa8aff00061174005ceeb2592371a001c005000e00ec04c8aff02aa0044045819f0126) (q (ReplayFast.packedGroup 2 0x22001c001008e1592000c081000e00ec04c808501260044001800108ba0034005876d08fe005400b92c92176003c2088a98801f024c01d845d010a0264007878100ee2bb40098af2802f00540498001184d00560038093000200ec22e8011251e3382006c0070126000401d845d0022026467080212592) (ReplayFast.packedGroup 0 0x6100024a0400140018002011c00280990126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36554 : (runProg 6 (evenMask 217) (s36554,get4 s36554 0) p36554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h76 h84 h93 h100 h107 h108 h110 h116 h118
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s36554 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3787,(R Z7444 u28 28),(R u1 Z4 1)⟩,⟨Z758,(R Z4944 u45 45),Z758,Z758⟩,⟨Z1639,(R (R Z5655 u45 45) u100 100),Z1639,Z1639⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6914,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4118 u63 63),Z7653,(R u84 Z179 84)⟩,⟨(R u84 Z945 84),(R (R (R Z5231 u29 29) u53 53) u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R u61 Z6079 61),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7057,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4600 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),(R (R Z5382 u45 45) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),Z6713,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3357,Z7146,Z3357,Z3357⟩⟩,⟨⟨Z551,(R (R (R Z4821 u29 29) u76 76) u93 93),Z551,Z551⟩,⟨Z1370,(R (R Z5540 u29 29) u93 93),Z1370,Z1370⟩,⟨Z2401,Z6799,Z2401,Z2401⟩,⟨Z3568,Z7272,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3861,Z7478,(R u65 Z25 65)⟩,⟨(R Z805 u76 76),Z4985,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1658,(R (R Z5731 u45 45) u63 63),Z1658,Z1658⟩,⟨(R (R Z2849 u53 53) u63 63),Z6941,(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨Z271,Z4272,Z7699,Z271⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5269 u45 45),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1902,Z6210,Z1902,Z1902⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7076,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4691 u63 63),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u20 20),(R (R (R Z5427 u29 29) u53 53) u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2070,Z6734,Z2070,Z2070⟩,⟨Z3418,Z7182,Z3418,Z3418⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4842 u76 76) u100 100),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1392,(R (R (R Z5559 u29 29) u45 45) u93 93),Z1392,Z1392⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6823,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3620,(R Z7310 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3974 u76 76),Z7539,(R u1 Z41 1)⟩,⟨(R u65 Z853 65),(R Z5023 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,(R (R (R Z5813 u53 53) u63 63) u107 107),Z1712,Z1712⟩,⟨Z2872,Z6986,Z2872,Z2872⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4383 u29 29) u93 93),(R Z7745 u28 28),(R u7 Z314 7)⟩,⟨Z1076,(R (R Z5309 u53 53) u63 63),Z1076,Z1076⟩,⟨Z1937,(R u61 Z6331 61),Z1937,Z1937⟩,⟨Z3256,Z7099,Z3256,Z3256⟩⟩,⟨⟨Z466,(R Z4746 u76 76),Z466,Z466⟩,⟨(R u84 Z1227 84),Z5489,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2136,Z6753,Z2136,Z2136⟩,⟨Z3454,Z7209,Z3454,Z3454⟩⟩,⟨⟨Z686,(R (R (R Z4868 u45 45) u76 76) u107 107),Z686,Z686⟩,⟨(R u126 Z1545 126),(R (R (R Z5577 u29 29) u53 53) u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2544 121),Z6848,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3672,Z7347,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z88,(R Z4038 u76 76),Z7605,Z88⟩,⟨(R u84 Z902 84),Z5197,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1761 u100 100),Z5958,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2914,Z7038,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4420 u29 29) u63 63) u93 93),Z7784,(R u71 Z331 71)⟩,⟨Z1119,(R (R (R Z5339 u29 29) u63 63) u93 93),Z1119,Z1119⟩,⟨(R u7 Z1986 7),(R u61 (R Z6539 u28 28) 61),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3315,Z7122,Z3315,Z3315⟩⟩,⟨⟨Z497,(R (R Z4783 u63 63) u76 76),Z497,Z497⟩,⟨Z1320,(R (R (R Z5522 u29 29) u93 93) u100 100),Z1320,Z1320⟩,⟨(R u108 Z2280 108),Z6773,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3503,Z7241,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),(R Z4896 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1601 u93 93),Z5614,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2613,Z6893,Z2613,Z2613⟩,⟨Z3756,Z7405,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3824,(R Z7448 u28 28),(R u1 Z11 1)⟩,⟨Z775,Z4950,Z775,Z775⟩,⟨Z1643,(R (R Z5671 u63 63) u100 100),Z1643,Z1643⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6922 u28 28),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4210,Z7667,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),(R Z5239 u45 45),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1825,(R u61 (R Z6131 u28 28) 61),Z1825,Z1825⟩,⟨(R u121 Z3045 121),Z7061,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4618 u63 63) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1167 71),(R Z5391 u45 45),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2035,Z6717,Z2035,Z2035⟩,⟨Z3375,Z7152,Z3375,Z3375⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R (R Z4825 u29 29) u63 63) u76 76) u93 93),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1377,(R (R Z5545 u29 29) u93 93),Z1377,Z1377⟩,⟨Z2429,Z6807,Z2429,Z2429⟩,⟨Z3578,Z7280,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,Z7495,(R u65 Z29 65)⟩,⟨(R Z809 u76 76),(R Z4990 u63 63),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u1 Z1672 1),(R (R Z5749 u53 53) u63 63),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2854,Z6959,Z2854,Z2854⟩⟩,⟨⟨Z290,(R Z4311 u63 63),Z7709,Z290⟩,⟨(R Z1044 u29 29),(R Z5282 u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1909,Z6266,Z1909,Z1909⟩,⟨(R u126 Z3200 126),Z7082,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4719 u53 53) u63 63),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1212,(R Z5435 u45 45),Z1212,Z1212⟩,⟨(R Z2077 u100 100),Z6739,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3427,Z7191,Z3427,Z3427⟩⟩,⟨⟨Z653,(R (R (R Z4848 u63 63) u76 76) u100 100),Z653,Z653⟩,⟨Z1424,(R (R (R Z5564 u29 29) u45 45) u93 93),Z1424,Z1424⟩,⟨(R u108 Z2486 108),Z6831,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3645,Z7325,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3990 u76 76),(R Z7568 u28 28),(R u1 Z45 1)⟩,⟨Z864,Z5039,Z864,Z864⟩,⟨Z1726,(R Z5823 u45 45),Z1726,Z1726⟩,⟨Z2876,(R Z6995 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4392 u29 29) u45 45) u93 93),(R Z7751 u28 28),(R u71 Z318 71)⟩,⟨Z1088,Z5324,Z1088,Z1088⟩,⟨Z1951,(R u61 Z6383 61),Z1951,Z1951⟩,⟨(R Z3260 u125 125),Z7104,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z483,(R (R Z4750 u63 63) u76 76),Z483,Z483⟩,⟨(R u121 Z1270 121),(R Z5507 u63 63),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6757,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3470,Z7219,Z3470,Z3470⟩⟩,⟨⟨Z695,(R (R (R Z4875 u63 63) u76 76) u107 107),Z695,Z695⟩,⟨Z1559,(R (R (R Z5581 u29 29) u53 53) u93 93),Z1559,Z1559⟩,⟨(R u121 Z2551 121),Z6856,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3696,(R Z7357 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4058,Z7613,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z906 84),Z5206,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1766,(R u61 Z5975 61),Z1766,Z1766⟩,⟨(R Z2928 u118 118),Z7042,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨(R u7 Z335 7),Z4443,Z7824,(R u7 Z335 7)⟩,⟨(R Z1127 u118 118),(R Z5360 u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1993 7),(R Z6550 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3321,(R Z7128 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z514,(R (R Z4795 u53 53) u76 76),Z514,Z514⟩,⟨Z1331,(R (R (R Z5526 u29 29) u93 93) u100 100),Z1331,Z1331⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),Z6780,(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,⟨Z3519,(R Z7250 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4902 u63 63) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1605 u93 93),(R Z5622 u107 107),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u116 Z2640 116),Z6898,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3761,Z7417,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3829,Z7461,(R u1 Z15 1)⟩,⟨Z782,(R (R Z4969 u29 29) u93 93),Z782,Z782⟩,⟨Z1650,(R (R (R Z5704 u53 53) u63 63) u100 100),Z1650,Z1650⟩,⟨Z2764,Z6926,Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4227,Z7677,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5257 u63 63) u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6146,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u121 Z3057 121),Z7067,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z386,(R Z4640 u45 45),Z386,Z386⟩,⟨(R u71 Z1174 71),(R Z5411 u63 63),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2042,(R Z6721 u28 28),Z2042,Z2042⟩,⟨Z3382,Z7160,Z3382,Z3382⟩⟩,⟨⟨(R (R Z623 u29 29) u45 45),(R Z4832 u76 76),(R (R Z623 u29 29) u45 45),(R (R Z623 u29 29) u45 45)⟩,⟨Z1384,(R (R Z5549 u29 29) u93 93),Z1384,Z1384⟩,⟨Z2437,Z6811,Z2437,Z2437⟩,⟨Z3610,Z7294,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3895 u76 76),Z7515,(R u65 Z33 65)⟩,⟨(R u1 Z817 1),(R Z4996 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),Z5776,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2860,Z6965,Z2860,Z2860⟩⟩,⟨⟨Z294,Z4350,Z7718,Z294⟩,⟨Z1053,(R Z5286 u45 45),Z1053,Z1053⟩,⟨Z1920,(R u61 Z6307 61),Z1920,Z1920⟩,⟨Z3242,Z7088,Z3242,Z3242⟩⟩,⟨⟨Z443,(R (R (R Z4737 u29 29) u76 76) u93 93),Z443,Z443⟩,⟨(R u84 Z1219 84),(R Z5451 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2081 u100 100),Z6743,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3437,Z7197,Z3437,Z3437⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4856 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 Z1431 84),(R (R (R Z5568 u29 29) u53 53) u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2498 108),Z6836,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3654,Z7334,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3998 u76 76),(R Z7588 u28 28),(R u65 Z65 65)⟩,⟨(R Z887 u20 20),Z5044,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1744,(R (R Z5837 u45 45) u63 63),Z1744,Z1744⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7002,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4407 u29 29) u53 53) u93 93),(R Z7758 u28 28),(R u71 Z322 71)⟩,⟨Z1104,(R (R Z5329 u29 29) u93 93),Z1104,Z1104⟩,⟨(R (R Z1971 u110 110) u118 118),(R u61 (R Z6455 u28 28) 61),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u126 Z3292 126),Z7110,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4774 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1282 u93 93),(R (R (R Z5512 u29 29) u93 93) u107 107),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2171,Z6763,Z2171,Z2171⟩,⟨Z3475,Z7224,Z3475,Z3475⟩⟩,⟨⟨(R Z703 u110 110),(R Z4883 u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1584,(R (R (R Z5585 u29 29) u63 63) u93 93),Z1584,Z1584⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z6875,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,⟨Z3712,Z7370,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4068 u29 29) u93 93),(R Z7633 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z915,Z5219,Z915,Z915⟩,⟨Z1771,(R u61 (R Z5991 u28 28) 61),Z1771,Z1771⟩,⟨(R u121 Z2953 121),Z7046,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4510 u63 63) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),Z5367,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),Z6602,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3328,(R Z7132 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z531,(R (R (R Z4813 u29 29) u76 76) u93 93),Z531,Z531⟩,⟨Z1339,(R (R (R Z5530 u29 29) u93 93) u100 100),Z1339,Z1339⟩,⟨Z2334,Z6786,Z2334,Z2334⟩,⟨Z3528,(R Z7256 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z740 71),Z4927,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5632,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2646 116),Z6904,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3775,Z7427,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,Z7469,(R u65 Z20 65)⟩,⟨Z794,(R (R (R Z4975 u29 29) u53 53) u93 93),Z794,Z794⟩,⟨Z1654,(R Z5716 u63 63),Z1654,Z1654⟩,⟨(R (R Z2770 u118 118) u125 125),Z6937,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z267,Z4246,(R Z7692 u28 28),Z267⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5263,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R Z1897 u45 45) u53 53),(R u61 (R Z6195 u28 28) 61),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z7072 u28 28),(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4666,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1197,(R (R (R Z5419 u29 29) u93 93) u100 100),Z1197,Z1197⟩,⟨Z2054,Z6728,Z2054,Z2054⟩,⟨Z3388,Z7176,Z3388,Z3388⟩⟩,⟨⟨Z632,(R (R Z4837 u63 63) u76 76),Z632,Z632⟩,⟨Z1388,(R (R (R Z5554 u29 29) u93 93) u107 107),Z1388,Z1388⟩,⟨(R Z2452 u107 107),Z6818,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3616,Z7299,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3939 u107 107),(R Z7525 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),Z5015,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),(R (R Z5793 u45 45) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2865,Z6976,Z2865,Z2865⟩⟩,⟨⟨Z298,(R (R (R Z4374 u29 29) u93 93) u100 100),(R Z7740 u28 28),Z298⟩,⟨Z1072,Z5300,Z1072,Z1072⟩,⟨Z1924,Z6322,Z1924,Z1924⟩,⟨Z3246,Z7095,Z3246,Z3246⟩⟩,⟨⟨Z456,(R Z4741 u76 76),Z456,Z456⟩,⟨Z1223,(R Z5483 u45 45),Z1223,Z1223⟩,⟨(R u121 Z2119 121),Z6749,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3445,Z7204,Z3445,Z3445⟩⟩,⟨⟨Z680,(R (R Z4864 u53 53) u76 76),Z680,Z680⟩,⟨(R u126 Z1539 126),(R (R (R Z5573 u29 29) u53 53) u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2535 121),(R Z6842 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,Z7340,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4014 u76 76) u107 107),(R Z7592 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z894 84),(R (R Z5053 u53 53) u63 63),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1757,(R (R Z5865 u53 53) u63 63),Z1757,Z1757⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7022,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4415 u29 29) u93 93),Z7771,(R u71 Z327 71)⟩,⟨Z1110,(R (R Z5334 u29 29) u93 93),Z1110,Z1110⟩,⟨(R (R Z1976 u110 110) u118 118),(R u61 Z6511 61),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u126 Z3303 126),(R Z7118 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z491,(R Z4779 u76 76),Z491,Z491⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5517 u29 29) u53 53) u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2210 u41 41) u44 44) u59 59),(R Z6769 u28 28),(R (R (R Z2210 u41 41) u44 44) u59 59),(R (R (R Z2210 u41 41) u44 44) u59 59)⟩,⟨Z3495,Z7231,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z710 7),(R Z4889 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1589,Z5602,Z1589,Z1589⟩,⟨(R u116 Z2590 116),Z6888,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3719,Z7383,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4088 u107 107),(R Z7646 u28 28),(R Z162 u20 20)⟩,⟨(R Z938 u20 20),(R (R Z5225 u29 29) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1791,Z6018,Z1791,Z1791⟩,⟨(R u121 Z2961 121),Z7052,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4542,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),(R Z5374 u45 45),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),(R u61 Z6635 61),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3351,Z7139,Z3351,Z3351⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R (R Z4817 u29 29) u76 76) u93 93) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z5535 u29 29) u93 93),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6794,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3548,Z7265,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z748 71),Z4935,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1634,(R Z5639 u53 53),Z1634,Z1634⟩,⟨(R u116 Z2693 116),Z6909,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3782,Z7437,Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R Z7445 u28 28),(R u1 Z5 1)⟩,⟨Z770,Z4946,Z770,Z770⟩,⟨Z1640,(R Z5660 u100 100),Z1640,Z1640⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6916,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4120 u63 63),Z7654,(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z948 84),(R (R Z5233 u29 29) u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1817 u107 107),(R u61 Z6103 61),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7058 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4602 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),(R Z5387 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),Z6714,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3359,Z7147,Z3359,Z3359⟩⟩,⟨⟨Z557,(R (R (R (R Z4822 u29 29) u53 53) u76 76) u93 93),Z557,Z557⟩,⟨Z1372,(R (R (R Z5541 u29 29) u63 63) u93 93),Z1372,Z1372⟩,⟨(R Z2423 u45 45),Z6801,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3569,Z7273,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3862,Z7480,(R u65 Z26 65)⟩,⟨(R Z806 u76 76),(R Z4987 u53 53),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1659,Z5735,Z1659,Z1659⟩,⟨(R Z2850 u63 63),Z6943,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z287,Z4275,Z7705,Z287⟩,⟨(R u84 Z1017 84),Z5271,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1903,(R u61 Z6211 61),Z1903,Z1903⟩,⟨(R u116 (R u108 Z3114 108) 116),Z7077,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4692 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u20 20),(R (R Z5428 u29 29) u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2071,Z6735,Z2071,Z2071⟩,⟨Z3422,Z7183,Z3422,Z3422⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4843 u76 76) u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1393,(R (R (R Z5560 u29 29) u45 45) u93 93),Z1393,Z1393⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6824,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3623,Z7313,Z3623,Z3623⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3975 u76 76),Z7541,(R u1 Z42 1)⟩,⟨(R u65 Z854 65),(R (R Z5028 u63 63) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1713,(R Z5814 u107 107),Z1713,Z1713⟩,⟨Z2873,Z6991,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4384 u29 29) u93 93),(R Z7747 u28 28),(R u7 Z315 7)⟩,⟨Z1077,(R Z5311 u63 63),Z1077,Z1077⟩,⟨(R (R Z1945 u46 46) u54 54),(R u61 Z6347 61),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3257,Z7100,Z3257,Z3257⟩⟩,⟨⟨Z472,(R (R Z4747 u53 53) u76 76),Z472,Z472⟩,⟨Z1228,Z5496,Z1228,Z1228⟩,⟨(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R Z6754 u28 28),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3456,Z7210,Z3456,Z3456⟩⟩,⟨⟨Z689,(R (R Z4870 u76 76) u107 107),Z689,Z689⟩,⟨(R u126 Z1546 126),(R (R Z5578 u29 29) u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2547 121),Z6849,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3677,(R Z7353 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4042 u76 76),Z7607,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z903 84),Z5198,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1762 u100 100),(R u61 Z5959 61),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2921 116),Z7039,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4426,Z7797,(R u71 Z332 71)⟩,⟨(R Z1124 u118 118),(R Z5344 u45 45),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1987 7),(R Z6542 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3317,Z7123,Z3317,Z3317⟩⟩,⟨⟨Z499,(R (R (R Z4785 u29 29) u76 76) u93 93),Z499,Z499⟩,⟨Z1322,(R (R (R (R Z5523 u29 29) u93 93) u100 100) u107 107),Z1322,Z1322⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),Z6774,(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3505,Z7242,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4897 u63 63) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1602 u93 93),(R Z5616 u63 63),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2632,Z6894,Z2632,Z2632⟩,⟨Z3757,Z7406,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3825,(R Z7450 u28 28),(R u1 Z12 1)⟩,⟨Z777,(R (R Z4966 u29 29) u93 93),Z777,Z777⟩,⟨Z1644,(R (R Z5681 u45 45) u100 100),Z1644,Z1644⟩,⟨Z2757,Z6923,Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4218 u107 107),Z7668,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5245,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1831,Z6138,Z1831,Z1831⟩,⟨(R u121 Z3046 121),Z7062,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4624 u45 45),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),(R Z5394 u45 45),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2036,Z6718,Z2036,Z2036⟩,⟨Z3376,Z7153,Z3376,Z3376⟩⟩,⟨⟨Z599,(R Z4827 u76 76),Z599,Z599⟩,⟨Z1378,(R (R Z5546 u29 29) u93 93),Z1378,Z1378⟩,⟨Z2430,(R Z6808 u28 28),Z2430,Z2430⟩,⟨Z3579,Z7282,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R Z7502 u28 28),(R u65 Z30 65)⟩,⟨(R Z810 u76 76),(R Z4992 u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1680 u41 41) u49 49),(R (R Z5760 u63 63) u107 107),(R (R Z1680 u41 41) u49 49),(R (R Z1680 u41 41) u49 49)⟩,⟨Z2855,Z6960,Z2855,Z2855⟩⟩,⟨⟨Z291,(R (R Z4316 u29 29) u93 93),Z7712,Z291⟩,⟨(R Z1046 u53 53),(R Z5283 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1911,Z6270,Z1911,Z1911⟩,⟨(R u126 Z3203 126),Z7083,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4731 u63 63),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1213 84),Z5438,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2078 u100 100),Z6740,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3428,(R Z7192 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z654,(R Z4849 u76 76),Z654,Z654⟩,⟨(R u84 Z1425 84),(R (R (R (R Z5565 u29 29) u45 45) u63 63) u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 Z2487 108),Z6832,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3649,Z7326,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z3994 u29 29) u76 76) u93 93),Z7572,(R u65 Z62 65)⟩,⟨Z869,Z5040,Z869,Z869⟩,⟨Z1729,(R (R Z5827 u45 45) u63 63),Z1729,Z1729⟩,⟨Z2877,(R Z6996 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4396 u29 29) u93 93),(R Z7753 u28 28),(R u71 Z319 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5326 u63 63),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1954,(R u61 (R Z6411 u28 28) 61),Z1954,Z1954⟩,⟨(R Z3261 u125 125),Z7106,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z484,(R Z4768 u76 76),Z484,Z484⟩,⟨(R u121 Z1271 121),(R (R (R Z5509 u29 29) u93 93) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6758,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3471,Z7220,Z3471,Z3471⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4877 u45 45) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1574 u29 29),(R (R (R Z5582 u29 29) u53 53) u93 93),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2556,Z6860,Z2556,Z2556⟩,⟨Z3707,(R Z7359 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4059,Z7615,(R u71 (R u65 Z115 65) 71)⟩,⟨Z908,(R Z5207 u63 63),Z908,Z908⟩,⟨Z1767,Z5978,Z1767,Z1767⟩,⟨(R u121 Z2949 121),(R Z7043 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4448,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1128 u118 118),(R (R Z5362 u63 63) u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1995 7),(R u61 (R Z6551 u28 28) 61),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3324,(R Z7129 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z515,(R Z4797 u76 76),Z515,Z515⟩,⟨Z1336,(R (R (R Z5527 u29 29) u93 93) u100 100),Z1336,Z1336⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),Z6782,(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,⟨Z3521,(R Z7251 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z733 71),Z4921,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1606,(R Z5623 u107 107),Z1606,Z1606⟩,⟨(R u116 Z2643 116),Z6900,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3762,Z7418,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,Z7463,(R u1 Z16 1)⟩,⟨Z783,(R (R (R Z4971 u29 29) u45 45) u93 93),Z783,Z783⟩,⟨Z1651,(R Z5709 u45 45),Z1651,Z1651⟩,⟨(R (R Z2766 u118 118) u125 125),Z6927,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4231,(R Z7689 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5259 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R u61 Z6151 61),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z3059 121),Z7068,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z387,(R Z4642 u45 45),Z387,Z387⟩,⟨(R u71 Z1175 71),(R Z5416 u63 63),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2044,Z6723,Z2044,Z2044⟩,⟨Z3384,Z7162,Z3384,Z3384⟩⟩,⟨⟨(R (R Z624 u29 29) u45 45),(R Z4833 u76 76),(R (R Z624 u29 29) u45 45),(R (R Z624 u29 29) u45 45)⟩,⟨Z1385,(R (R (R Z5550 u29 29) u63 63) u93 93),Z1385,Z1385⟩,⟨Z2441,Z6812,Z2441,Z2441⟩,⟨Z3611,Z7295,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3915,Z7516,(R u65 Z34 65)⟩,⟨(R u1 Z823 1),(R (R Z5001 u63 63) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z5787 u63 63),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2862,Z6966,Z2862,Z2862⟩⟩,⟨⟨Z295,Z4358,Z7724,Z295⟩,⟨Z1056,(R (R Z5288 u45 45) u53 53),Z1056,Z1056⟩,⟨Z1921,(R Z6310 u28 28),Z1921,Z1921⟩,⟨Z3243,Z7089,Z3243,Z3243⟩⟩,⟨⟨Z446,(R Z4738 u76 76),Z446,Z446⟩,⟨(R u84 Z1220 84),(R Z5478 u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2082 u100 100),Z6745,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3439,Z7199,Z3439,Z3439⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4857 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 Z1435 84),(R (R Z5569 u29 29) u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2499 108),(R Z6839 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3656,Z7336,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4002 u76 76) u100 100),(R Z7589 u28 28),(R u65 Z66 65)⟩,⟨(R Z888 u20 20),(R Z5046 u63 63),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1746,(R Z5856 u63 63),Z1746,Z1746⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7003,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4408 u29 29) u53 53) u93 93),(R Z7762 u28 28),(R u71 Z324 71)⟩,⟨Z1105,(R (R Z5330 u29 29) u93 93),Z1105,Z1105⟩,⟨(R Z1972 u110 110),Z6470,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z3293 126),Z7111,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4775 u76 76) u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1288,(R (R (R Z5513 u29 29) u45 45) u93 93),Z1288,Z1288⟩,⟨(R u108 Z2177 108),Z6764,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3488,Z7227,Z3488,Z3488⟩⟩,⟨⟨(R Z704 u110 110),(R Z4886 u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1585,(R (R (R Z5586 u29 29) u63 63) u93 93),Z1585,Z1585⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6884,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,⟨Z3713,Z7371,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z141,Z4078,Z7637,Z141⟩,⟨Z917,Z5220,Z917,Z917⟩,⟨Z1773,(R u61 Z6003 61),Z1773,Z1773⟩,⟨(R u121 Z2955 121),Z7047,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4518 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),Z5368,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),(R u61 Z6603 61),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3335,(R Z7134 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R (R Z4814 u29 29) u76 76) u93 93) u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1340,(R (R (R (R Z5531 u29 29) u63 63) u93 93) u100 100),Z1340,Z1340⟩,⟨Z2336,Z6787,Z2336,Z2336⟩,⟨Z3545,Z7258,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z742 71),(R Z4929 u45 45),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5636,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u116 Z2647 116),Z6905,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3776,Z7428,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,Z7471,(R u65 Z21 65)⟩,⟨Z799,(R (R Z4976 u29 29) u93 93),Z799,Z799⟩,⟨Z1655,(R Z5726 u45 45),Z1655,Z1655⟩,⟨(R Z2771 u125 125),Z6938,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z268,(R (R Z4259 u29 29) u93 93),(R Z7694 u28 28),Z268⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5265,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1898,Z6202,Z1898,Z1898⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z7073,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4676,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1198,(R (R Z5420 u29 29) u93 93),Z1198,Z1198⟩,⟨Z2058,Z6731,Z2058,Z2058⟩,⟨Z3390,(R Z7178 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z638,(R (R Z4838 u76 76) u100 100),Z638,Z638⟩,⟨Z1389,(R (R (R (R Z5555 u29 29) u53 53) u93 93) u107 107),Z1389,Z1389⟩,⟨(R Z2453 u107 107),(R Z6819 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3617,Z7300,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3947,(R Z7526 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R Z5017 u53 53),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),(R Z5799 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2866,(R Z6982 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4375 u29 29) u93 93) u100 100),(R Z7741 u28 28),(R u7 Z302 7)⟩,⟨(R Z1073 u93 93),Z5301,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1925,(R u61 Z6323 61),Z1925,Z1925⟩,⟨Z3247,Z7096,Z3247,Z3247⟩⟩,⟨⟨Z459,(R (R Z4742 u76 76) u107 107),Z459,Z459⟩,⟨Z1224,(R (R Z5484 u45 45) u53 53),Z1224,Z1224⟩,⟨(R u121 Z2126 121),Z6750,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3446,(R Z7205 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z681,(R Z4865 u76 76),Z681,Z681⟩,⟨(R u126 Z1541 126),(R (R Z5574 u29 29) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2538 121),(R Z6843 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3665,Z7342,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4022 u76 76),(R Z7594 u28 28),(R u65 Z70 65)⟩,⟨Z897,(R Z5055 u63 63),Z897,Z897⟩,⟨Z1758,(R (R Z5870 u53 53) u63 63),Z1758,Z1758⟩,⟨(R u116 Z2909 116),Z7024,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4416 u29 29) u93 93),Z7776,(R u71 Z328 71)⟩,⟨Z1113,(R (R (R Z5336 u29 29) u53 53) u93 93),Z1113,Z1113⟩,⟨Z1977,(R Z6534 u28 28),Z1977,Z1977⟩,⟨(R u126 Z3304 126),Z7119,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4780 u53 53) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1315,(R (R Z5519 u29 29) u93 93),Z1315,Z1315⟩,⟨(R (R (R Z2212 u41 41) u44 44) u59 59),Z6770,(R (R (R Z2212 u41 41) u44 44) u59 59),(R (R (R Z2212 u41 41) u44 44) u59 59)⟩,⟨Z3498,Z7232,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z713 7),(R Z4891 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1597,Z5606,Z1597,Z1597⟩,⟨Z2596,Z6890,Z2596,Z2596⟩,⟨Z3722,Z7385,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4094,(R Z7647 u28 28),(R Z164 u20 20)⟩,⟨(R Z940 u20 20),(R (R (R Z5227 u29 29) u45 45) u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1813 u100 100) u107 107),(R u61 Z6031 61),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z2962 121),Z7054,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4579,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),Z5376,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),Z6642,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3352,Z7140,Z3352,Z3352⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R (R Z4818 u29 29) u45 45) u76 76) u93 93),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z5536 u29 29) u93 93),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6795,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3550,Z7267,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z749 71),(R Z4936 u63 63),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1635,Z5640,Z1635,Z1635⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6910,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3783,Z7438,Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3818,(R Z7446 u28 28),(R u1 Z6 1)⟩,⟨Z771,(R Z4948 u53 53),Z771,Z771⟩,⟨Z1641,(R (R Z5662 u63 63) u100 100),Z1641,Z1641⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6920,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z194,(R (R Z4199 u29 29) u93 93),Z7659,Z194⟩,⟨(R u84 Z952 84),(R (R (R Z5234 u29 29) u63 63) u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1819,(R u61 Z6107 61),Z1819,Z1819⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7059,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4610 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),(R (R Z5389 u63 63) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,Z6715,Z2030,Z2030⟩,⟨Z3372,Z7149,Z3372,Z3372⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z4823 u29 29) u76 76) u93 93),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1373,(R (R (R Z5543 u29 29) u45 45) u93 93),Z1373,Z1373⟩,⟨(R (R Z2425 u45 45) u63 63),Z6803,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3570,Z7275,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,(R Z7491 u28 28),(R u65 Z27 65)⟩,⟨(R Z807 u76 76),Z4988,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u1 Z1663 1),Z5740,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2852,(R Z6949 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z288,(R Z4283 u45 45),Z7706,Z288⟩,⟨Z1023,(R Z5273 u53 53),Z1023,Z1023⟩,⟨Z1905,(R u61 Z6215 61),Z1905,Z1905⟩,⟨(R u108 Z3116 108),Z7079,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z427 65),Z4698,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1209 84),(R (R (R Z5430 u29 29) u63 63) u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2072,Z6737,Z2072,Z2072⟩,⟨Z3424,Z7188,Z3424,Z3424⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4846 u76 76) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1421,(R (R (R (R Z5562 u29 29) u45 45) u53 53) u93 93),Z1421,Z1421⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6826,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3633,Z7314,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3976 u76 76),Z7547,(R u1 Z43 1)⟩,⟨(R u65 Z856 65),(R Z5030 u45 45),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1723,(R (R Z5815 u63 63) u107 107),Z1723,Z1723⟩,⟨Z2874,(R Z6993 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4388 u29 29) u93 93) u107 107),(R Z7748 u28 28),(R u7 Z316 7)⟩,⟨Z1079,(R Z5312 u63 63),Z1079,Z1079⟩,⟨(R (R Z1948 u46 46) u54 54),(R u61 Z6375 61),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z3258 u125 125),Z7101,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z473,(R Z4748 u76 76),Z473,Z473⟩,⟨Z1232,Z5500,Z1232,Z1232⟩,⟨(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),Z6755,(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3458,Z7212,Z3458,Z3458⟩⟩,⟨⟨Z690,(R (R Z4873 u76 76) u107 107),Z690,Z690⟩,⟨(R Z1547 u93 93),(R (R Z5579 u29 29) u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2548 121),Z6850,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,(R Z7355 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4046 u63 63) u76 76),Z7609,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z904 84),(R Z5200 u45 45),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1763,Z5962,Z1763,Z1763⟩,⟨(R u116 Z2922 116),Z7040,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4434 u107 107),Z7800,(R u71 Z333 71)⟩,⟨(R Z1125 u118 118),(R Z5351 u63 63),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1990 7),(R u61 (R Z6543 u28 28) 61),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3319,Z7125,Z3319,Z3319⟩⟩,⟨⟨Z500,(R (R Z4787 u76 76) u100 100),Z500,Z500⟩,⟨Z1326,(R (R (R (R Z5524 u29 29) u45 45) u93 93) u100 100),Z1326,Z1326⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),Z6776,(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,⟨Z3506,Z7243,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4900 u53 53) u63 63) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1603 u93 93),(R (R Z5617 u45 45) u107 107),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z6895,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩,⟨Z3759,Z7415,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3827,(R Z7452 u28 28),(R u1 Z13 1)⟩,⟨Z779,(R (R (R Z4967 u29 29) u93 93) u100 100),Z779,Z779⟩,⟨Z1646,(R (R Z5684 u45 45) u100 100),Z1646,Z1646⟩,⟨Z2758,Z6924,Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4224 u45 45),Z7673,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5247 u100 100),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6142,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z3048 121),Z7063,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4627 u45 45),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),(R (R Z5396 u45 45) u63 63),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2038,Z6719,Z2038,Z2038⟩,⟨Z3378,Z7155,Z3378,Z3378⟩⟩,⟨⟨(R Z620 u29 29),(R Z4828 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1379,(R (R (R Z5547 u29 29) u53 53) u93 93),Z1379,Z1379⟩,⟨Z2431,Z6809,Z2431,Z2431⟩,⟨Z3608,Z7284,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,Z7506,(R u65 Z31 65)⟩,⟨Z811,(R (R Z4993 u100 100) u107 107),Z811,Z811⟩,⟨(R u65 Z1689 65),(R Z5765 u45 45),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2856,(R Z6961 u28 28),Z2856,Z2856⟩⟩,⟨⟨Z292,(R Z4322 u100 100),Z7713,Z292⟩,⟨(R (R Z1047 u29 29) u53 53),(R (R Z5284 u63 63) u107 107),(R (R Z1047 u29 29) u53 53),(R (R Z1047 u29 29) u53 53)⟩,⟨Z1914,(R u61 Z6271 61),Z1914,Z1914⟩,⟨(R u126 Z3206 126),Z7084,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z436,(R Z4734 u76 76),Z436,Z436⟩,⟨(R u84 Z1215 84),Z5441,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2079 u100 100),Z6741,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3430,Z7194,Z3430,Z3430⟩⟩,⟨⟨Z657,(R Z4852 u76 76),Z657,Z657⟩,⟨Z1427,(R (R Z5566 u29 29) u93 93),Z1427,Z1427⟩,⟨Z2489,Z6833,Z2489,Z2489⟩,⟨Z3651,Z7332,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z3995 u29 29) u76 76) u93 93),Z7581,(R u65 Z63 65)⟩,⟨Z882,(R Z5041 u63 63),Z882,Z882⟩,⟨Z1737,(R (R (R Z5834 u45 45) u53 53) u63 63),Z1737,Z1737⟩,⟨Z2878,(R Z6998 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4399 u29 29) u93 93),(R Z7754 u28 28),(R u71 Z320 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5327 u29 29) u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1957,Z6422,Z1957,Z1957⟩,⟨(R Z3263 u125 125),Z7107,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z485,(R (R (R Z4770 u29 29) u76 76) u93 93),Z485,Z485⟩,⟨(R u121 Z1276 121),(R (R Z5510 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2164 108),Z6759,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3472,Z7221,Z3472,Z3472⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4880 u45 45) u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1577 u29 29) u63 63),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u93 93),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨Z2560,Z6864,Z2560,Z2560⟩,⟨Z3708,(R Z7361 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4060,Z7617,(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,Z5211,Z909,Z909⟩,⟨Z1768,Z5986,Z1768,Z1768⟩,⟨(R u121 Z2951 121),Z7044,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4455 u53 53),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,(R Z5364 u107 107),Z1129,Z1129⟩,⟨(R u7 Z1996 7),(R Z6566 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3325,(R Z7130 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z518,(R (R Z4798 u63 63) u76 76),Z518,Z518⟩,⟨Z1337,(R (R (R (R Z5528 u29 29) u53 53) u93 93) u100 100),Z1337,Z1337⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6783 u28 28),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3522,(R Z7252 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4923 u29 29) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1614,(R Z5626 u45 45),Z1614,Z1614⟩,⟨(R u116 Z2644 116),Z6902,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3763,Z7420,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,Z7465,(R u1 Z18 1)⟩,⟨Z784,(R (R Z4972 u29 29) u93 93),Z784,Z784⟩,⟨Z1652,Z5711,Z1652,Z1652⟩,⟨(R (R Z2767 u118 118) u125 125),Z6931,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4232,(R Z7690 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5260 u45 45),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1871,(R u61 Z6175 61),Z1871,Z1871⟩,⟨(R Z3069 u107 107),Z7069,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4643 u45 45),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,(R Z5417 u63 63),Z1182,Z1182⟩,⟨Z2047,Z6724,Z2047,Z2047⟩,⟨Z3385,Z7164,Z3385,Z3385⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4835 u76 76),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1386,(R (R (R (R Z5551 u29 29) u45 45) u93 93) u107 107),Z1386,Z1386⟩,⟨Z2443,Z6813,Z2443,Z2443⟩,⟨Z3613,(R Z7297 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3923,(R Z7523 u28 28),Z35⟩,⟨(R u65 Z840 65),(R Z5011 u63 63),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R (R Z5789 u45 45) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2863,Z6970,Z2863,Z2863⟩⟩,⟨⟨Z296,(R (R Z4371 u29 29) u93 93),(R Z7734 u28 28),Z296⟩,⟨Z1062,(R (R Z5291 u45 45) u63 63),Z1062,Z1062⟩,⟨Z1922,(R u61 (R Z6311 u28 28) 61),Z1922,Z1922⟩,⟨Z3244,Z7090,Z3244,Z3244⟩⟩,⟨⟨Z452,(R (R Z4739 u76 76) u100 100),Z452,Z452⟩,⟨(R u84 Z1221 84),(R Z5481 u45 45),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2115 121),Z6747,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3441,Z7202,Z3441,Z3441⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4860 u45 45) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1438 84),(R (R Z5570 u29 29) u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2500,(R Z6840 u28 28),Z2500,Z2500⟩,⟨Z3658,Z7337,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4006 u76 76),(R Z7590 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z891 84),(R Z5050 u63 63),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1755,(R (R Z5859 u53 53) u63 63),Z1755,Z1755⟩,⟨(R (R Z2902 u54 54) u64 64),Z7017,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4411 u29 29) u93 93),Z7769,(R u71 Z325 71)⟩,⟨Z1107,(R (R (R Z5332 u29 29) u45 45) u93 93),Z1107,Z1107⟩,⟨(R (R Z1974 u110 110) u118 118),(R u61 Z6471 61),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u126 Z3294 126),Z7112,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4777 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R Z5514 u29 29) u93 93),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R Z2187 u110 110),Z6766,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3489,(R Z7228 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z705,(R Z4887 u76 76),Z705,Z705⟩,⟨Z1586,Z5598,Z1586,Z1586⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6885,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3715,Z7377,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z156,Z4083,(R Z7643 u28 28),Z156⟩,⟨Z928,(R (R (R Z5223 u29 29) u93 93) u100 100),Z928,Z928⟩,⟨Z1779,(R u61 Z6007 61),Z1779,Z1779⟩,⟨(R u121 Z2956 121),Z7048,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4531,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),Z5370,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),(R u61 Z6611 61),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3337,(R Z7136 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4815 u29 29) u76 76) u93 93),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1341,(R (R Z5532 u29 29) u93 93),Z1341,Z1341⟩,⟨Z2339,Z6788,Z2339,Z2339⟩,⟨Z3546,Z7259,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z745 71),(R Z4933 u53 53),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5637 u63 63),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2648 116),Z6906,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3778,(R Z7434 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,Z7474,(R u65 Z22 65)⟩,⟨Z800,(R (R Z4977 u29 29) u93 93),Z800,Z800⟩,⟨Z1656,(R Z5729 u45 45),Z1656,Z1656⟩,⟨Z2825,Z6939,Z2825,Z2825⟩⟩,⟨⟨Z269,(R (R Z4260 u29 29) u93 93),(R Z7696 u28 28),Z269⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5266,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1899,(R u61 Z6203 61),Z1899,Z1899⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),Z7074,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4683,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1202,(R (R (R Z5423 u29 29) u45 45) u93 93),Z1202,Z1202⟩,⟨Z2059,Z6732,Z2059,Z2059⟩,⟨Z3413,Z7180,Z3413,Z3413⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4839 u76 76) u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1390,(R (R (R Z5556 u29 29) u93 93) u107 107),Z1390,Z1390⟩,⟨Z2454,Z6821,Z2454,Z2454⟩,⟨Z3618,Z7301,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3955,Z7532,(R u1 Z39 1)⟩,⟨(R u65 Z849 65),Z5019,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),(R Z5804 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2868,Z6984,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4376 u29 29) u93 93) u100 100),(R Z7742 u28 28),(R u7 Z304 7)⟩,⟨(R Z1074 u93 93),(R Z5302 u63 63),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1928,Z6326,Z1928,Z1928⟩,⟨Z3254,(R Z7097 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z462,(R (R Z4743 u45 45) u76 76),Z462,Z462⟩,⟨(R u84 Z1225 84),(R Z5485 u45 45),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2128 121),Z6751,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3447,Z7207,Z3447,Z3447⟩⟩,⟨⟨Z683,(R Z4866 u76 76),Z683,Z683⟩,⟨(R u126 Z1542 126),(R (R Z5575 u29 29) u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2541 121),(R Z6845 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3666,(R Z7343 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4026 u76 76),Z7598,(R u65 Z71 65)⟩,⟨Z899,(R Z5056 u63 63),Z899,Z899⟩,⟨(R Z1759 u100 100),(R (R Z5871 u53 53) u63 63),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2910 116),Z7030,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4417 u29 29) u63 63) u93 93),Z7777,(R u71 Z329 71)⟩,⟨Z1114,(R (R Z5337 u29 29) u93 93),Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R u61 (R Z6535 u28 28) 61),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3305 126),Z7120,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z493,(R Z4781 u76 76),Z493,Z493⟩,⟨Z1317,(R (R (R Z5520 u29 29) u63 63) u93 93),Z1317,Z1317⟩,⟨(R (R (R Z2213 u41 41) u44 44) u59 59),Z6771,(R (R (R Z2213 u41 41) u44 44) u59 59),(R (R (R Z2213 u41 41) u44 44) u59 59)⟩,⟨Z3500,(R Z7238 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z714 7),(R Z4892 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1598,(R Z5609 u45 45),Z1598,Z1598⟩,⟨(R u116 Z2602 116),(R Z6891 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3750,(R Z7401 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4098,(R Z7649 u28 28),(R Z165 u20 20)⟩,⟨(R Z942 u20 20),(R (R Z5228 u29 29) u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1814 u100 100),(R u61 Z6043 61),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2963 121),Z7055,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4590 u45 45) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),(R Z5378 u53 53),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z6654,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3353,Z7142,Z3353,Z3353⟩⟩,⟨⟨Z547,(R (R (R Z4819 u29 29) u76 76) u93 93),Z547,Z547⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z5538 u29 29) u53 53) u93 93),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6796 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3564,Z7269,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4938 u29 29) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1637,(R Z5642 u63 63),Z1637,Z1637⟩,⟨(R u116 Z2697 116),Z6911,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3784,Z7439,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R Z7447 u28 28),(R u1 Z9 1)⟩,⟨Z774,Z4949,Z774,Z774⟩,⟨Z1642,(R Z5669 u100 100),Z1642,Z1642⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6921,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4200 u29 29) u93 93),Z7662,(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,Z5236,Z969,Z969⟩,⟨Z1822,(R Z6130 u28 28),Z1822,Z1822⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7060,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4614 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),(R Z5390 u45 45),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2031,Z6716,Z2031,Z2031⟩,⟨Z3373,Z7151,Z3373,Z3373⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R (R Z4824 u29 29) u76 76) u93 93),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1375,(R (R Z5544 u29 29) u93 93),Z1375,Z1375⟩,⟨(R Z2426 u63 63),Z6806,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3572,Z7278,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,Z7494,(R u65 Z28 65)⟩,⟨Z808,Z4989,Z808,Z808⟩,⟨(R u1 Z1666 1),(R Z5742 u63 63),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2853,Z6953,Z2853,Z2853⟩⟩,⟨⟨Z289,(R Z4284 u45 45),Z7707,Z289⟩,⟨Z1024,(R Z5276 u63 63),Z1024,Z1024⟩,⟨Z1908,(R u61 (R Z6255 u28 28) 61),Z1908,Z1908⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7081,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4711 u53 53),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1210,Z5432,Z1210,Z1210⟩,⟨Z2076,(R Z6738 u28 28),Z2076,Z2076⟩,⟨Z3425,Z7189,Z3425,Z3425⟩⟩,⟨⟨Z652,(R (R Z4847 u76 76) u100 100),Z652,Z652⟩,⟨(R u84 Z1422 84),(R (R (R Z5563 u29 29) u45 45) u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2485 108),(R Z6829 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3642,Z7320,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3982 u76 76),Z7558,(R u1 Z44 1)⟩,⟨Z859,Z5036,Z859,Z859⟩,⟨Z1724,(R Z5818 u45 45),Z1724,Z1724⟩,⟨Z2875,(R Z6994 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4391 u29 29) u45 45) u93 93),(R Z7749 u28 28),(R u7 Z317 7)⟩,⟨Z1082,(R Z5319 u45 45),Z1082,Z1082⟩,⟨(R (R Z1949 u46 46) u54 54),(R u61 Z6379 61),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z3259 u125 125),Z7102,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z476,(R Z4749 u76 76),Z476,Z476⟩,⟨(R u121 Z1265 121),Z5506,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2160 u41 41) u44 44) u58 58),Z6756,(R (R (R Z2160 u41 41) u44 44) u58 58),(R (R (R Z2160 u41 41) u44 44) u58 58)⟩,⟨Z3469,(R Z7217 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z692,(R (R Z4874 u76 76) u107 107),Z692,Z692⟩,⟨Z1553,(R (R (R Z5580 u29 29) u63 63) u93 93),Z1553,Z1553⟩,⟨(R u121 Z2550 121),Z6851,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3690,(R Z7356 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4054,Z7612,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z905 84),Z5205,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1764 u100 100),(R u61 Z5963 61),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2923 116),Z7041,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z334,(R Z4440 u45 45),Z7809,Z334⟩,⟨(R Z1126 u118 118),(R Z5352 u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1992 7),(R u61 (R Z6547 u28 28) 61),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3320,Z7127,Z3320,Z3320⟩⟩,⟨⟨Z503,(R Z4793 u76 76),Z503,Z503⟩,⟨Z1328,(R (R (R Z5525 u29 29) u93 93) u100 100),Z1328,Z1328⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z6779,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3517,(R Z7249 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z723 7),(R Z4901 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1604,(R Z5619 u107 107),Z1604,Z1604⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),Z6896,(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩,⟨Z3760,Z7416,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3828,Z7455,(R u1 Z14 1)⟩,⟨Z780,(R (R Z4968 u29 29) u93 93),Z780,Z780⟩,⟨Z1649,(R (R (R Z5686 u45 45) u63 63) u100 100),Z1649,Z1649⟩,⟨Z2761,Z6925,Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4226,Z7675,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5256 u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1842 u44 44) u52 52),(R u61 Z6143 61),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u121 Z3055 121),Z7065,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4628 u45 45),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),Z5409,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2041,Z6720,Z2041,Z2041⟩,⟨Z3380,Z7158,Z3380,Z3380⟩⟩,⟨⟨(R Z621 u45 45),(R Z4831 u76 76),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1381,(R (R Z5548 u29 29) u93 93),Z1381,Z1381⟩,⟨Z2435,Z6810,Z2435,Z2435⟩,⟨Z3609,Z7293,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R Z7512 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),(R (R Z4994 u45 45) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R (R Z5767 u45 45) u63 63),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2859,Z6964,Z2859,Z2859⟩⟩,⟨⟨Z293,Z4342,Z7715,Z293⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z5285 u45 45),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1919,(R u61 Z6299 61),Z1919,Z1919⟩,⟨(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R Z7085 u28 28),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨Z440,(R Z4735 u76 76),Z440,Z440⟩,⟨Z1217,(R Z5442 u63 63),Z1217,Z1217⟩,⟨Z2080,Z6742,Z2080,Z2080⟩,⟨Z3433,Z7196,Z3433,Z3433⟩⟩,⟨⟨Z663,(R Z4853 u76 76),Z663,Z663⟩,⟨(R u84 Z1429 84),(R (R Z5567 u29 29) u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2497 108),Z6834,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3653,(R Z7333 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z3996 u29 29) u76 76) u93 93),Z7582,(R u65 Z64 65)⟩,⟨(R Z885 u20 20),Z5042,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1743,(R Z5835 u45 45),Z1743,Z1743⟩,⟨Z2888,(R Z7000 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4403 u29 29) u93 93),(R Z7756 u28 28),(R u71 Z321 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5328 u29 29) u93 93) u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1963,(R u61 Z6427 61),Z1963,Z1963⟩,⟨(R u126 Z3291 126),(R Z7108 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z486,(R Z4773 u76 76),Z486,Z486⟩,⟨(R u121 Z1277 121),(R (R Z5511 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2166 108),Z6761,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3473,Z7222,Z3473,Z3473⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z4882 u45 45) u63 63) u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5584 u29 29) u93 93),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),Z6866,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,⟨Z3710,Z7364,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4067 u29 29) u93 93),Z7624,(R u71 (R u65 Z126 65) 71)⟩,⟨Z910,(R Z5214 u45 45),Z910,Z910⟩,⟨Z1770,(R Z5990 u28 28),Z1770,Z1770⟩,⟨(R u121 Z2952 121),Z7045,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4478 u100 100) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),(R Z5365 u45 45),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),(R u61 Z6579 61),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3326,(R Z7131 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z519,(R Z4810 u76 76),Z519,Z519⟩,⟨Z1338,(R (R (R Z5529 u29 29) u93 93) u100 100),Z1338,Z1338⟩,⟨Z2332,Z6785,Z2332,Z2332⟩,⟨Z3524,(R Z7254 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z739 71),Z4926,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5627 u45 45),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2645 116),Z6903,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3764,(R Z7424 u28 28),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,Z7468,(R u65 Z19 65)⟩,⟨Z788,(R (R Z4973 u29 29) u93 93),Z788,Z788⟩,⟨Z1653,Z5714,Z1653,Z1653⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6936 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z247,(R Z4238 u53 53),(R Z7691 u28 28),Z247⟩,⟨(R u84 Z1010 84),Z5261,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1893 u45 45),(R Z6194 u28 28),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z3071,Z7071,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),Z4663,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1186,(R (R Z5418 u29 29) u93 93),Z1186,Z1186⟩,⟨Z2049,Z6725,Z2049,Z2049⟩,⟨Z3386,Z7173,Z3386,Z3386⟩⟩,⟨⟨Z629,(R Z4836 u76 76),Z629,Z629⟩,⟨Z1387,(R (R (R Z5552 u29 29) u93 93) u107 107),Z1387,Z1387⟩,⟨(R Z2449 u107 107),Z6815,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3615,Z7298,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3931,(R Z7524 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),(R Z5013 u45 45),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R (R Z5790 u45 45) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2864,(R Z6972 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z297,(R (R (R Z4373 u29 29) u93 93) u100 100),(R Z7735 u28 28),Z297⟩,⟨(R Z1070 u93 93),Z5295,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1923,(R u61 Z6319 61),Z1923,Z1923⟩,⟨Z3245,Z7092,Z3245,Z3245⟩⟩,⟨⟨Z453,(R Z4740 u76 76),Z453,Z453⟩,⟨Z1222,(R Z5482 u45 45),Z1222,Z1222⟩,⟨(R u121 Z2117 121),Z6748,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3443,Z7203,Z3443,Z3443⟩⟩,⟨⟨Z679,(R Z4862 u76 76),Z679,Z679⟩,⟨(R Z1443 u76 76),(R (R (R Z5571 u29 29) u63 63) u93 93),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2504 u110 110),(R Z6841 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3661,Z7338,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4011 u76 76),(R Z7591 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z892 84),(R Z5052 u53 53),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1756,(R Z5861 u63 63),Z1756,Z1756⟩,⟨(R (R Z2903 u52 52) u64 64),Z7021,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4412 u29 29) u93 93),Z7770,(R u71 Z326 71)⟩,⟨Z1108,(R (R Z5333 u29 29) u93 93),Z1108,Z1108⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6494 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u126 Z3302 126),Z7113,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4778 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z5515 u29 29) u93 93),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2207,Z6767,Z2207,Z2207⟩,⟨Z3491,Z7230,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4888 u63 63) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1588,(R Z5599 u107 107),Z1588,Z1588⟩,⟨(R u116 Z2589 116),Z6886,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3716,Z7378,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z159,(R Z4086 u107 107),(R Z7645 u28 28),Z159⟩,⟨Z935,(R (R Z5224 u29 29) u93 93),Z935,Z935⟩,⟨Z1782,(R u61 Z6011 61),Z1782,Z1782⟩,⟨(R u121 Z2957 121),Z7050,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4534,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),(R Z5372 u63 63),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),Z6634,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3339,Z7138,Z3339,Z3339⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4816 u29 29) u76 76) u93 93),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1358,(R (R (R Z5534 u29 29) u45 45) u93 93),Z1358,Z1358⟩,⟨(R (R Z2342 u110 110) u125 125),Z6790,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3547,Z7262,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z746 71),Z4934,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1633,Z5638,Z1633,Z1633⟩,⟨Z2665,(R Z6907 u28 28),Z2665,Z2665⟩,⟨Z3780,Z7436,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,Z7476,(R u65 Z23 65)⟩,⟨Z804,(R (R (R Z4978 u29 29) u63 63) u93 93),Z804,Z804⟩,⟨Z1657,(R Z5730 u45 45),Z1657,Z1657⟩,⟨(R Z2848 u53 53),Z6940,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z270,Z4271,Z7698,Z270⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5267 u63 63),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1900,Z6206,Z1900,Z1900⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7075,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4684,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u20 20),(R (R Z5424 u29 29) u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2064,Z6733,Z2064,Z2064⟩,⟨Z3415,Z7181,Z3415,Z3415⟩⟩,⟨⟨Z647,(R (R (R Z4841 u45 45) u76 76) u100 100),Z647,Z647⟩,⟨Z1391,(R (R (R (R Z5558 u29 29) u63 63) u93 93) u107 107),Z1391,Z1391⟩,⟨Z2463,Z6822,Z2463,Z2463⟩,⟨Z3619,Z7302,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3971 u63 63),Z7533,(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R (R Z5021 u45 45) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,(R (R Z5806 u63 63) u107 107),Z1706,Z1706⟩,⟨Z2869,Z6985,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4379 u29 29) u93 93),(R Z7743 u28 28),(R u7 Z305 7)⟩,⟨(R Z1075 u93 93),Z5304,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1931,(R u61 Z6327 61),Z1931,Z1931⟩,⟨Z3255,Z7098,Z3255,Z3255⟩⟩,⟨⟨Z464,(R Z4745 u76 76),Z464,Z464⟩,⟨(R u84 Z1226 84),(R (R Z5487 u45 45) u63 63),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2131 u107 107),Z6752,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3452,Z7208,Z3452,Z3452⟩⟩,⟨⟨Z684,(R (R Z4867 u63 63) u76 76),Z684,Z684⟩,⟨(R u126 Z1544 126),(R (R (R Z5576 u29 29) u63 63) u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2542 121),(R Z6847 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3668,Z7346,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z87,(R Z4030 u76 76),Z7599,Z87⟩,⟨(R u84 Z901 84),(R (R Z5194 u29 29) u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1760 u100 100),(R u61 Z5955 61),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2911 116),Z7037,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4419 u29 29) u63 63) u93 93),Z7782,(R u71 Z330 71)⟩,⟨Z1116,(R (R Z5338 u29 29) u93 93),Z1116,Z1116⟩,⟨(R u7 Z1984 7),(R Z6538 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3306 126),Z7121,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z496,(R Z4782 u76 76),Z496,Z496⟩,⟨Z1319,(R (R (R Z5521 u29 29) u93 93) u100 100),Z1319,Z1319⟩,⟨(R (R Z2214 u44 44) u59 59),Z6772,(R (R Z2214 u44 44) u59 59),(R (R Z2214 u44 44) u59 59)⟩,⟨Z3501,Z7240,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4893 u63 63) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1600 u93 93),Z5611,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2611 u118 118),Z6892,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3754,Z7402,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4114,(R Z7651 u28 28),(R Z166 u20 20)⟩,⟨Z943,(R (R Z5229 u29 29) u93 93),Z943,Z943⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6062 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7056,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4594 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),Z5380,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),(R u61 Z6655 61),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3355,Z7145,Z3355,Z3355⟩⟩,⟨⟨Z548,(R (R (R Z4820 u29 29) u76 76) u93 93),Z548,Z548⟩,⟨Z1368,(R (R Z5539 u29 29) u93 93),Z1368,Z1368⟩,⟨(R Z2347 u125 125),Z6798,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3566,Z7271,Z3566,Z3566⟩⟩,⟨⟨Z754,(R Z4940 u100 100),Z754,Z754⟩,⟨Z1638,Z5644,Z1638,Z1638⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6912,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3786,Z7441,Z3786,Z3786⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36554 ok36554)
