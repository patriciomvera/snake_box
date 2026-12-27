import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s20021 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 828744803935240200) (lf 155653) (lf 155653)) (node (lf 106113677861009) (lf 7674737338654227218470) (lf 106113677861009) (lf 106113677861009)) (lf 48933703852101) (lf 3293453)) (node (node (lf 1663115) (lf 7305586270103599759372) (lf 1663115) (lf 1663115)) (node (lf 10994520702001000833034) (lf 8191291221909447508030) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 8855446076609906966728) (lf 3342703)) (node (node (lf 1220629) (lf 7674755343157132083220) (lf 1220629) (lf 1220629)) (lf 6863008549520194945170) (lf 140752589553824) (lf 136351522684952)) (node (node (lf 85232590957989897410068490) (lf 7453340374375221149722) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 175926223028272) (lf 7449927759) (lf 1117002671636152384))) (node (node (node (lf 1204363) (lf 828750301493461000) (lf 1204363) (lf 1204363)) (node (lf 12013854883) (lf 909820589123387434) (lf 12013854883) (lf 12013854883)) (lf 14698537163) (lf 3244315)) (node (node (lf 81605370723245044590002182) (lf 765688908372852748) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 95119232770189) (lf 14295908548) (lf 105562176487435)) (node (node (lf 117108525670533) (lf 747680007421476886) (lf 117108525670533) (lf 117108525670533)) (lf 9076653869361651925142) (lf 16040911075) (lf 136351522717724)) (node (node (lf 18143888187405) (lf 7453277327278972731424) (lf 18143888187405) (lf 18143888187405)) (lf 13356277955) (lf 16175177937) (lf 136354475966560))) (node (node (node (lf 9463472261) (lf 7674638242969750470664) (lf 9463472261) (lf 9463472261)) (node (lf 12148056197) (lf 8191264192615101841456) (lf 12148056197) (lf 12148056197)) (lf 1695823) (lf 3244331)) (node (node (lf 1187857) (lf 891789697939456012) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 122610245066907) (lf 14228553863)) (node (node (lf 12282159251) (lf 7453376400973216923670) (lf 12282159251) (lf 12282159251)) (lf 16711688377) (lf 16711983305) (lf 1117019162968637484)) (node (node (lf 4228112407) (lf 8191291205416773091360) (lf 4228112407) (lf 4228112407)) (lf 125908377182403) (lf 16577781943) (lf 104463939911706))) (node (node (node (lf 1368199) (lf 7674728314962298044424) (lf 1368199) (lf 1368199)) (node (lf 11879637157) (lf 111063023157322) (lf 11879637157) (lf 11879637157)) (lf 16040714443) (lf 3408193)) (node (node (lf 14026940553) (lf 7305631310497920057364) (lf 14026940553) (lf 14026940553)) (lf 11879686289) (lf 14967070879) (lf 125357748478024)) (node (node (lf 88520954929289) (lf 7674566195271317061658) (lf 88520954929289) (lf 88520954929289)) (lf 4362592315) (lf 129757540335786) (lf 7379535399074901999670)) (node (node (lf 53328528777241) (lf 7674755351953225105444) (lf 53328528777241) (lf 53328528777241)) (lf 56630151012419) (lf 3195139) (lf 5682227753418909384712)))) (node (node (node (node (lf 286739) (lf 7453160220494521352200) (lf 286739) (lf 286739)) (node (lf 8264866511433774596240) (lf 909818390100131878) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 114912455614661) (lf 3260687)) (node (node (lf 81000834017446539126980612) (lf 7231817308207136849932) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234467) (lf 8191246189211708604484) (lf 11611234467) (lf 11611234467)) (lf 8855446076609906933904) (lf 3449251)) (node (node (lf 86321931657363) (lf 999880487445659668) (lf 86321931657363) (lf 86321931657363)) (lf 101167217918116) (lf 15369789603) (lf 1116992773347000344)) (node (node (lf 120407060603027) (lf 7453376403172240179226) (lf 120407060603027) (lf 120407060603027)) (lf 141300197744825) (lf 16175194287) (lf 136354744238144))) (node (node (node (lf 1597587) (lf 720650713075810312) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 936849889374634032) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 114912724082885) (lf 3211553)) (node (node (lf 1433745) (lf 7674638245168773726220) (lf 1433745) (lf 1433745)) (lf 1062946280693907620) (lf 14161600663) (lf 702645114081869848)) (node (node (lf 7822122132367603810436) (lf 792716003695263766) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106115288719541) (lf 16040911015) (lf 1116998271173656604)) (node (node (lf 88521223348365) (lf 909828290536620064) (lf 88521223348365) (lf 88521223348365)) (lf 13624729795) (lf 141303419117745) (lf 136354744451162))) (node (node (node (lf 11074117765) (lf 891813890416492552) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 891817192172601406) (lf 125905692565637) (lf 125905692565637)) (lf 7449747535) (lf 3211569)) (node (node (lf 2214731785) (lf 936825694213242892) (lf 2214731785) (lf 2214731785)) (lf 16040452267) (lf 122060489179290) (lf 864791193341919286)) (node (node (lf 18143619768341) (lf 7674755344256643710998) (lf 18143619768341) (lf 18143619768341)) (lf 1531963) (lf 1974473) (lf 125357748813896)) (node (node (lf 10805829783) (lf 7305676355290286866468) (lf 10805829783) (lf 10805829783)) (lf 125908377247941) (lf 2097388) (lf 111061680865316))) (node (node (node (lf 9740205143286557491204) (lf 891787498916200456) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416589989) (lf 130854232637528) (lf 12416589989) (lf 12416589989)) (lf 44535523156041) (lf 3227973)) (node (node (lf 1204243) (lf 7453250299084138692628) (lf 1204243) (lf 1204243)) (lf 16174817457) (lf 53332689952801) (lf 16644735111)) (node (node (lf 101715631349909) (lf 7305658335394219212826) (lf 101715631349909) (lf 101715631349909)) (lf 4228341815) (lf 1941709) (lf 7379562420672666271798)) (node (node (lf 87046200935750735069642768) (lf 7453250308979743342630) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 13490512067) (lf 3350935) (lf 7453115184498247565320)))) (node (node (node (node (lf 1138821) (lf 5903651732698609958920) (lf 1138821) (lf 1138821)) (node (lf 8265006124671490523280) (lf 7305703380186586021930) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 13490495625) (lf 3195157)) (node (node (lf 112711552868493) (lf 7231844329804901122060) (lf 112711552868493) (lf 112711552868493)) (node (lf 6862972516324592599178) (lf 936857580050448454) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 14295916739) (lf 3359103)) (node (node (lf 117108525670547) (lf 7305631311597431685142) (lf 117108525670547) (lf 117108525670547)) (lf 1499191) (lf 1859779) (lf 1026932875427676184)) (node (node (lf 8043492070650799079562) (lf 909811793030365210) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 141300197695665) (lf 202317723713616) (lf 1008922878186094664))) (node (node (node (lf 872488965) (lf 7453232278088559411208) (lf 872488965) (lf 872488965)) (node (lf 11611185315) (lf 7305793455477668479024) (lf 11611185315) (lf 11611185315)) (lf 114912724033677) (lf 3227941)) (node (node (lf 1695883) (lf 909828289194442764) (lf 1695883) (lf 1695883)) (lf 3288719403) (lf 122059885166742) (lf 116558434197528)) (node (node (lf 7822230220957885309060) (lf 936849887629803542) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12416639129) (lf 9076870067985174806694) (lf 837768498280611884)) (node (node (lf 86321998758028) (lf 7453340377673756033056) (lf 86321998758028) (lf 86321998758028)) (lf 15235375299) (lf 2023603) (lf 136355549839472))) (node (node (node (lf 13221798021) (lf 999900281473581064) (lf 13221798021) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 999903583229689918) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 6375989319) (lf 3359035)) (node (node (lf 5436088337) (lf 7453160227091591118868) (lf 5436088337) (lf 5436088337)) (lf 62126769446957) (lf 6510338139) (lf 136351656796214)) (node (node (lf 48930482233367) (lf 936831191771381782) (lf 48930482233367) (lf 48930482233367)) (lf 105015911211163) (lf 16040960171) (lf 16644735156)) (node (node (lf 12819095707) (lf 7453277329477995986980) (lf 12819095707) (lf 12819095707)) (lf 8412670172896167502018) (lf 17249018097) (lf 111062486171696))) (node (node (node (lf 7379382255801213173892) (lf 8191264170624869285896) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1351817) (lf 882809986475393086) (lf 1351817) (lf 1351817)) (lf 53331750395977) (lf 3293511)) (node (node (lf 10134659219) (lf 7453340371076686266388) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 12986944728738332016672) (lf 16644866187)) (node (node (lf 828750302635278484) (lf 7674611231267590848538) (lf 828750302635278484) (lf 828750302635278484)) (lf 7084410014100092207262) (lf 16175177901) (lf 136354744156214)) (node (node (lf 123705863954589) (lf 891813892429758502) (lf 123705863954589) (lf 123705863954589)) (lf 8486430125394151096454) (lf 3211529) (lf 828743704423596040)))) (node (node (node (node (lf 1138823) (lf 7453178234893030866952) (lf 1138823) (lf 1138823)) (node (lf 2886000675) (lf 7453340383171314171946) (lf 2886000675) (lf 2886000675)) (lf 120410282221763) (lf 3227927)) (node (node (lf 7527046280383705464964) (lf 738667310608580620) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 1071971067906162768) (lf 24741897609229) (lf 24741897609229)) (lf 1728659) (lf 3506559)) (node (node (lf 99516071190661) (lf 738672808166719510) (lf 99516071190661) (lf 99516071190661)) (lf 105015777091735) (lf 15369543845) (lf 1117015863091527704)) (node (node (lf 1286173) (lf 7453223284083444187168) (lf 1286173) (lf 1286173)) (lf 1153027620231119008) (lf 17248952559) (lf 136354744303688))) (node (node (node (lf 1409392645) (lf 7453250292487068925960) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565667) (lf 891809489148756016) (lf 125905692565667) (lf 125905692565667)) (lf 936861435992506508) (lf 3260711)) (node (node (lf 1433759) (lf 7674701295563557027852) (lf 1433759) (lf 1433759)) (lf 4228243499) (lf 1108007568218308758) (lf 1035911486239457304)) (node (node (lf 10256632915856673923078) (lf 7453340372176197894166) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 106115288703129) (lf 1974503) (lf 1117002670293975084)) (node (node (lf 4228128799) (lf 7674755349754201849888) (lf 4228128799) (lf 4228128799)) (lf 112713432342723) (lf 135255098540210) (lf 111060070252556))) (node (node (node (lf 319495) (lf 7674701293364533772296) (lf 319495) (lf 319495)) (node (lf 15503581351) (lf 936857586492899398) (lf 15503581351) (lf 15503581351)) (lf 14966989007) (lf 3277119)) (node (node (lf 11879456909) (lf 7453178241490100633620) (lf 11879456909) (lf 11879456909)) (lf 11879702701) (lf 123710025195727) (lf 136351925231674)) (node (node (lf 48930482233353) (lf 7010483408616565243930) (lf 48930482233353) (lf 48930482233353)) (lf 102816283967642) (lf 15235375275) (lf 136354475704416)) (node (node (lf 14966841503) (lf 7453340379872779288612) (lf 14966841503) (lf 14966841503)) (lf 8412670172896167501956) (lf 17248952513) (lf 13288276038))) (node (node (node (lf 614411) (lf 8781650052977196253192) (lf 614411) (lf 614411)) (node (lf 828759099600830600) (lf 8191246185913173721150) (lf 828759099600830600) (lf 828759099600830600)) (lf 53331750363153) (lf 3490145)) (node (node (lf 10403111059) (lf 7453376399873705295892) (lf 10403111059) (lf 10403111059)) (lf 12282388643) (lf 141302345375905) (lf 1116978479695626264)) (node (node (lf 50031738724379) (lf 891813891624452122) (lf 50031738724379) (lf 50031738724379)) (lf 864796144030826654) (lf 1957999) (lf 1026926280639512634)) (node (node (lf 123705863938201) (lf 7453340380972290916390) (lf 123705863938201) (lf 123705863938201)) (lf 40136939708425) (lf 3326217) (lf 7674512142180183867400))))) (node (node (node (node (node (lf 286725) (lf 7010438362724686807048) (lf 286725) (lf 286725)) (node (lf 123708011454617) (lf 891803991590617126) (lf 123708011454617) (lf 123708011454617)) (lf 44535120437257) (lf 3162383)) (node (node (lf 42334217805837) (lf 7453160222693544607756) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994520702000933650442) (lf 999903577189843006) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 8265082710607389065360) (lf 3375473)) (node (node (lf 15944596496403) (lf 909808494495481876) (lf 15944596496403) (lf 15944596496403)) (lf 101716973740181) (lf 15504023779) (lf 6863008534118911098904)) (node (node (lf 102815008792731) (lf 855768597501820954) (lf 102815008792731) (lf 102815008792731)) (lf 175926223028256) (lf 13503521126143398363182) (lf 1117004870659440704))) (node (node (node (lf 1335435) (lf 7305631303900850290696) (lf 1335435) (lf 1335435)) (node (lf 15235080355) (lf 8191291210914331230250) (lf 15235080355) (lf 15235080355)) (lf 14698504387) (lf 3277083)) (node (node (lf 1187979) (lf 828759097855049740) (lf 1187979) (lf 1187979)) (lf 97318390243469) (lf 14295908500) (lf 123154362793995)) (node (node (lf 117110136348821) (lf 7453250300183650320406) (lf 117110136348821) (lf 117110136348821)) (lf 9076626847213796245654) (lf 15504007367) (lf 6863008536317934354460)) (node (node (lf 88521223397525) (lf 855785095008075808) (lf 88521223397525) (lf 88521223397525)) (lf 13624713411) (lf 132507057660081) (lf 16644866260))) (node (node (node (lf 10000343173) (lf 792708307113869320) (lf 10000343173) (lf 10000343173)) (node (lf 15369412773) (lf 8781560002974881234992) (lf 15369412773) (lf 15369412773)) (lf 5436465227) (lf 3260715)) (node (node (lf 1140957193) (lf 8191246158425383026700) (lf 1140957193) (lf 1140957193)) (lf 16040468655) (lf 122610245001371) (lf 16644472967)) (node (node (lf 12282224791) (lf 7674737329858134196246) (lf 12282224791) (lf 12282224791)) (lf 136902151184537) (lf 2040037) (lf 136351657132086)) (node (node (lf 6375596055) (lf 999887084515426336) (lf 6375596055) (lf 6375596055)) (lf 125907840344261) (lf 2023607) (lf 111061009776666))) (node (node (node (lf 1630343) (lf 882780299661443080) (lf 1630343) (lf 1630343)) (node (lf 1368229) (lf 999910180299456586) (lf 1368229) (lf 1368229)) (lf 14966972615) (lf 3473729)) (node (node (lf 14027071633) (lf 7453205263087864905748) (lf 14027071633) (lf 14027071633)) (lf 16174686381) (lf 1008928926708908190) (lf 136352864723016)) (node (node (lf 101715631349911) (lf 720660608680460314) (lf 101715631349911) (lf 101715631349911)) (lf 35738356211743) (lf 130857051963562) (lf 8264979114614571089974)) (node (node (lf 53330676293661) (lf 909817290588504100) (lf 53330676293661) (lf 53330676293661)) (lf 12027628456416746422278) (lf 3227907) (lf 5903588682303826657288)))) (node (node (node (node (lf 548899) (lf 7674521149379438624776) (lf 548899) (lf 548899)) (node (lf 8265006124671624773784) (lf 8191264187117543702566) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 13490512069) (lf 3293455)) (node (node (lf 112709673787525) (lf 7305604284502109274124) (lf 112709673787525) (lf 112709673787525)) (node (lf 12550774955) (lf 936856480538820676) (lf 12550774955) (lf 12550774955)) (lf 8855446076609772716176) (lf 3187075)) (node (node (lf 99516071190675) (lf 7305604289999667413014) (lf 99516071190675) (lf 99516071190675)) (lf 101167217918100) (lf 1892579) (lf 7084387477402337886232)) (node (node (lf 120409073885339) (lf 7674737332057157451802) (lf 120409073885339) (lf 120409073885339)) (lf 106115691323553) (lf 16040911023) (lf 1117019164310814784))) (node (node (node (lf 1597603) (lf 7305649318299359805448) (lf 1597603) (lf 1597603)) (node (lf 1315075282931302404) (lf 101166881636400) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 114912724082829) (lf 3244321)) (node (node (lf 1695889) (lf 792710506137124876) (lf 1695889) (lf 1695889)) (lf 1062946280693907596) (lf 14966907031) (lf 774702707851493400)) (node (node (lf 7822230220957885309074) (lf 855785094336987158) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12416639157) (lf 16577781959) (lf 1117015863359963164)) (node (node (lf 720662262378037388) (lf 936849888300892192) (lf 720662262378037388) (lf 720662262378037388)) (lf 14161600707) (lf 9445818464107209818288) (lf 136354744500320))) (node (node (node (lf 13221601413) (lf 909828288926007304) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 909831590682116158) (lf 125906229436549) (lf 125906229436549)) (lf 5302214727) (lf 3244337)) (node (node (lf 3288473609) (lf 999876089399148556) (lf 3288473609) (lf 3288473609)) (lf 12819226791) (lf 120410617757850) (lf 1008906381149601846)) (node (node (lf 13745439023113) (lf 909809594007109654) (lf 13745439023113) (lf 13745439023113)) (lf 34638576050203) (lf 2040009) (lf 136352865091656)) (node (node (lf 12819112095) (lf 7453250307880231714852) (lf 12819112095) (lf 12819112095)) (lf 117111747289221) (lf 25636487262) (lf 111061815083046))) (node (node (node (lf 9740205143287027277830) (lf 8191246156226359771144) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1450149) (lf 7305793463174249873470) (lf 1450149) (lf 1450149)) (lf 53331750412361) (lf 3162439)) (node (node (lf 1543675923) (lf 7453277320681902964756) (lf 1543675923) (lf 1543675923)) (lf 16174686353) (lf 53332287299617) (lf 16644735115)) (node (node (lf 101715631349897) (lf 7453232287984164061210) (lf 101715631349897) (lf 101715631349897)) (lf 96111964126363120197550110) (lf 1941677) (lf 8265006136212335362102)) (node (node (lf 87046201075363972919820304) (lf 7010555472807673069606) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 13893165251) (lf 3482023) (lf 630578720528236552)))) (node (node (node (node (lf 1204357) (lf 828747002958528520) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 7453277332776530870314) (lf 1335331) (lf 1335331)) (lf 936859236700815496) (lf 3227925)) (node (node (lf 112711552966797) (lf 7305631306099873546252) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 999907975236354118) (lf 1417261) (lf 1417261)) (lf 14295916691) (lf 3383707)) (node (node (lf 117110136283283) (lf 7453205264187376533526) (lf 117110136283283) (lf 117110136283283)) (lf 34638307581975) (lf 1859747) (lf 8855355973274968883224)) (node (node (lf 8043618172539944263818) (lf 8191264180520473935898) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 141300197695649) (lf 202317723713584) (lf 125358554284104))) (node (node (node (lf 1409359877) (lf 747672310840082440) (lf 1409359877) (lf 1409359877)) (node (lf 12148056227) (lf 7453367408067613327408) (lf 12148056227) (lf 12148056227)) (lf 130306155323533) (lf 3162407)) (node (node (lf 1302663) (lf 936849886958714892) (lf 1302663) (lf 1302663)) (lf 3288719399) (lf 135254830104726) (lf 981868290979348504)) (node (node (lf 84022336846697872777953286) (lf 101165136805910) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16711622839) (lf 16711999717) (lf 136351522848812)) (node (node (lf 87971467526284) (lf 7453367399271520305184) (lf 87971467526284) (lf 87971467526284)) (lf 8338874188302428700867) (lf 1859795) (lf 111059801817096))) (node (node (node (lf 1105927) (lf 7231979435594699227144) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 891820490707484740) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 7449731143) (lf 3391803)) (node (node (lf 5436219409) (lf 7010456383720266088468) (lf 5436219409) (lf 5436219409)) (lf 11215908654132681342992) (lf 6510338127) (lf 864793392365174842)) (node (node (lf 48929945346057) (lf 8781587010278994346006) (lf 48929945346057) (lf 48929945346057)) (lf 104466155454634) (lf 16040878283) (lf 125358956773466)) (node (node (lf 14966579355) (lf 792723700276658212) (lf 14966579355) (lf 14966579355)) (lf 7822338331541218279556) (lf 17249018081) (lf 13557497930))) (node (node (node (lf 106507) (lf 936823495189987336) (lf 106507) (lf 106507)) (node (lf 1515697) (lf 7453376422963449479230) (lf 1515697) (lf 1515697)) (lf 62127843418185) (lf 3342663)) (node (node (lf 10403094675) (lf 7305793440084505690132) (lf 10403094675) (lf 10403094675)) (lf 12148170915) (lf 141302345490641) (lf 136354877988966)) (node (node (lf 828750302635278472) (lf 7305703371390492999706) (lf 828750302635278472) (lf 828750302635278472)) (lf 864796144299327662) (lf 15906676941) (lf 1117024661197946934)) (node (node (lf 106113677910169) (lf 909828290939273254) (lf 106113677910169) (lf 106113677910169)) (lf 1646665) (lf 3227913) (lf 7231790284410349322248)))) (node (node (node (node (lf 1204359) (lf 7674539163777948139528) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 7453376411968333201450) (lf 12013838499) (lf 12013838499)) (lf 13758980291) (lf 3277079)) (node (node (lf 7527046286980775231620) (lf 7305658327697637818380) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 26941055082509) (lf 14698569923) (lf 3539327)) (node (node (lf 117108257235077) (lf 7305658333195195957270) (lf 117108257235077) (lf 117108257235077)) (lf 135802505339063) (lf 1062975421309026468) (lf 136354743910424)) (node (node (lf 18143888236565) (lf 7453232291282698944544) (lf 18143888236565) (lf 18143888236565)) (lf 1153027619828400288) (lf 16175194321) (lf 1117024662405906504))) (node (node (node (lf 2483134469) (lf 7010555456314998652936) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436579) (lf 8191246178216592326704) (lf 125906229436579) (lf 125906229436579)) (lf 1062963875027697804) (lf 3309863)) (node (node (lf 1695903) (lf 7305793435686459179020) (lf 1695903) (lf 1695903)) (lf 4228243495) (lf 53332287234073) (lf 136349643497496)) (node (node (lf 10256632915856606773254) (lf 7305793441184017317910) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12416622745) (lf 2040039) (lf 1117004869317263404)) (node (node (lf 6375612447) (lf 909815091565248544) (lf 6375612447) (lf 6375612447)) (lf 117111478853827) (lf 2040055) (lf 114358605185036))) (node (node (node (lf 581639) (lf 855758701897170952) (lf 581639) (lf 581639)) (node (lf 15503646887) (lf 108863999901766) (lf 15503646887) (lf 15503646887)) (lf 16040730831) (lf 3309887)) (node (node (lf 14026940557) (lf 828750302298767380) (lf 14026940557) (lf 14026940557)) (lf 106114751783085) (lf 15101321423) (lf 1080969472745799744)) (node (node (lf 88520954929301) (lf 7231844337501482516506) (lf 88520954929301) (lf 88520954929301)) (lf 855786745484361882) (lf 130857723248842) (lf 16644866228)) (node (node (lf 1318945) (lf 7453367401470543560740) (lf 1318945) (lf 1318945)) (lf 43435608825923) (lf 17248821441) (lf 114362765934666))) (node (node (node (lf 1155211) (lf 7010429357724455305228) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 7674755366246876266558) (lf 1400875) (lf 1400875)) (lf 123709085556937) (lf 3514795)) (node (node (lf 12013723795) (lf 7674737328758622568468) (lf 12013723795) (lf 12013723795)) (lf 12282388627) (lf 140752589668560) (lf 1026915283241369624)) (node (node (lf 85231410240267290920763402) (lf 909828290133966874) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 860289795624386718) (lf 7584211047) (lf 1116998273186922554)) (node (node (lf 106113677893777) (lf 7305793449980110340134) (lf 106113677893777) (lf 106113677893777)) (lf 48933703852103) (lf 3178765) (lf 666607517547266056))))) (node (node (node (node (node (lf 548869) (lf 7231799291609604079624) (lf 548869) (lf 548869)) (node (lf 123708011454609) (lf 8191246172719034187814) (lf 123708011454609) (lf 123708011454609)) (lf 48933166948361) (lf 3211535)) (node (node (lf 80999653353768227677749252) (lf 675616915825278988) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745468587) (lf 7674737355146901635140) (lf 11745468587) (lf 11745468587)) (lf 8855378520966094717072) (lf 3457393)) (node (node (lf 10182728842672787832836) (lf 8781559987581718446100) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 99517816152213) (lf 1876195) (lf 7084369463003828371480)) (node (node (lf 120407194837147) (lf 8191210137324945391642) (lf 120407194837147) (lf 120407194837147)) (lf 175926222913568) (lf 16175194343) (lf 136353670496320))) (node (node (node (lf 1597579) (lf 7453205256490795139080) (lf 1597579) (lf 1597579)) (node (lf 12013887651) (lf 999892582073565226) (lf 12013887651) (lf 12013887651)) (lf 8043708269824413548682) (lf 3293467)) (node (node (lf 1187975) (lf 7305703363693911605260) (lf 1187975) (lf 1187975)) (lf 130303739076749) (lf 117112082825364) (lf 16644104203)) (node (node (lf 117110136283269) (lf 7305703369191469744150) (lf 117110136283269) (lf 117110136283269)) (lf 9076653869361651826838) (lf 16577847527) (lf 7084369465202851627036)) (node (node (lf 88521223397517) (lf 882806692772347936) (lf 88521223397517) (lf 88521223397517)) (lf 14161584323) (lf 17248952529) (lf 136354878619750))) (node (node (node (lf 11074084997) (lf 855785093397463048) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 936845485422542896) (lf 99517413499013) (lf 99517413499013)) (lf 5436465223) (lf 3309867)) (node (node (lf 2214731789) (lf 7674755338759085572108) (lf 2214731789) (lf 2214731789)) (lf 11745452199) (lf 122060489244874) (lf 16644472971)) (node (node (lf 6715326495144419672198) (lf 891795195497594902) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16711622809) (lf 1876169) (lf 136351925567546)) (node (node (lf 6375858207) (lf 7305658340891777351716) (lf 6375858207) (lf 6375858207)) (lf 125908377215173) (lf 140754200477880) (lf 108862389141536))) (node (node (node (lf 9739988966106397196292) (lf 7453376393276635529224) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1515687) (lf 114361558040656) (lf 1515687) (lf 1515687)) (lf 16040714439) (lf 3522881)) (node (node (lf 14027202705) (lf 7453223277486374420500) (lf 14027202705) (lf 14027202705)) (lf 106114751766673) (lf 1843297) (lf 136352864755784)) (node (node (lf 101715094462601) (lf 7305649328194964455450) (lf 101715094462601) (lf 101715094462601)) (lf 4362592311) (lf 1974509) (lf 1026922981836144694)) (node (node (lf 53330676293657) (lf 936838888352776228) (lf 53330676293657) (lf 53330676293657)) (lf 98531217785703672605851654) (lf 3252619) (lf 828739306377019400)))) (node (node (node (node (lf 77978150488493595035746308) (lf 675614716802023432) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671624773776) (lf 936839987864404006) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 114912455614601) (lf 3326223)) (node (node (lf 95118293082253) (lf 7453178237092054122508) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550791339) (lf 999906875724726340) (lf 12550791339) (lf 12550791339)) (lf 1745107) (lf 3219847)) (node (node (lf 117108257235091) (lf 7453178242589612261398) (lf 117108257235091) (lf 117108257235091)) (lf 99517749035156) (lf 15504007363) (lf 1116998270905221144)) (node (node (lf 120409073868947) (lf 891797394520850458) (lf 120409073868947) (lf 120409073868947)) (lf 141300197744817) (lf 1080995317645164718) (lf 1117024661869035584))) (node (node (node (lf 7158066364012550996100) (lf 738665111585325064) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1315075282931302404) (lf 7305766433879904206896) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 112713566560397) (lf 3277089)) (node (node (lf 1302667) (lf 855785093665898508) (lf 1302667) (lf 1302667)) (lf 1062944631225090188) (lf 16577716375) (lf 819738704393715736)) (node (node (lf 7822230218758660702340) (lf 891813891356016662) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 101717107974297) (lf 15503777959) (lf 136354743943196)) (node (node (lf 87971467575444) (lf 101165807894560) (lf 87971467575444) (lf 87971467575444)) (lf 15235342531) (lf 2023651) (lf 1117024664016519264))) (node (node (node (lf 11074183301) (lf 936849886690279432) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 936853188446388286) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6375989323) (lf 3309873)) (node (node (lf 5435957257) (lf 828744804740546580) (lf 5435957257) (lf 5435957257)) (lf 16040452263) (lf 1826911) (lf 1035927978913873974)) (node (node (lf 48929945346069) (lf 8191264178321450680342) (lf 48929945346069) (lf 48929945346069)) (lf 172627486793770) (lf 1117024664420122824) (lf 136353133527116)) (node (node (lf 14966595743) (lf 765702102512386084) (lf 14966595743) (lf 14966595743)) (lf 125907840311429) (lf 25636487230) (lf 111062083518506))) (node (node (node (lf 9731907717) (lf 7674755336560062316552) (lf 9731907717) (lf 9731907717)) (node (lf 12416491657) (lf 7453367415764194721854) (lf 12416491657) (lf 12416491657)) (lf 62127843434569) (lf 3211591)) (node (node (lf 1812111379) (lf 855785094202769428) (lf 1812111379) (lf 1812111379)) (lf 8855301943827497320592) (lf 1585320401457315920) (lf 136354475335776)) (node (node (lf 6789122479188201341064) (lf 7674593216869081333786) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115691405487) (lf 16175177957) (lf 1026926280371077174)) (node (node (lf 87046201075363972919787536) (lf 7305703377987562766374) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 15503777987) (lf 3383707) (lf 5682263782215928414216)))) (node (node (node (node (lf 1335429) (lf 7010456377123196321800) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 792726998811541546) (lf 2617548835) (lf 2617548835)) (lf 99739700883462732043010058) (lf 3162391)) (node (node (lf 6346382602072256233604) (lf 7453205258689818394636) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 8781650089261079969866) (lf 26941055131685) (lf 26941055131685)) (lf 1794259) (lf 3408255)) (node (node (lf 99516339658901) (lf 7305649325995941199894) (lf 99516339658901) (lf 99516339658901)) (lf 170428463505430) (lf 125909316706469) (lf 136353670168600)) (node (node (lf 8043618171440365453450) (lf 936833390794637338) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 869299194036617376) (lf 202317723467824) (lf 136353670561864))) (node (node (node (lf 2483101701) (lf 8191102041038283653128) (lf 2483101701) (lf 2483101701)) (node (lf 15369281699) (lf 7453376415266868084784) (lf 15369281699) (lf 15369281699)) (lf 130305886822541) (lf 3211559)) (node (node (lf 1433735) (lf 101164465717260) (lf 1433735) (lf 1433735)) (lf 4228259887) (lf 135254024700054) (lf 1008889888743620632)) (node (node (lf 10256524826167014998022) (lf 999900282413105174) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 136901614297241) (lf 15504023753) (lf 7084369473998944649260)) (node (node (lf 2214846491) (lf 7453376406470775062560) (lf 2214846491) (lf 2214846491)) (lf 42336097181763) (lf 1859763) (lf 81373255860236))) (node (node (node (lf 73735) (lf 7305766411889671651336) (lf 73735) (lf 73735)) (node (lf 11745419427) (lf 936856486981271620) (lf 11745419427) (lf 11745419427)) (lf 14027448523) (lf 3440955)) (node (node (lf 9731940489) (lf 7231817312605183361044) (lf 9731940489) (lf 9731940489)) (lf 11216124826914795126800) (lf 6376087631) (lf 981886982677020730)) (node (node (lf 18143619751945) (lf 999881586957287446) (lf 18143619751945) (lf 18143619751945)) (lf 104466155454618) (lf 16040878251) (lf 136354073051226)) (node (node (lf 12819095703) (lf 909828290805055524) (lf 12819095703) (lf 12819095703)) (lf 8412634141899923931268) (lf 17249018049) (lf 111063425695806))) (node (node (node (lf 221195) (lf 999873890375893000) (lf 221195) (lf 221195)) (node (lf 1450121) (lf 7674737351848366751806) (lf 1450121) (lf 1450121)) (lf 62128917192781) (lf 3195211)) (node (node (lf 12013707411) (lf 7453367392674450538516) (lf 12013707411) (lf 12013707411)) (lf 12148170899) (lf 123710025113761) (lf 136355549077616)) (node (node (lf 828750302635262088) (lf 7453277323980437848090) (lf 828750302635262088) (lf 828750302635262088)) (lf 864796144299327646) (lf 15906676909) (lf 7379562422871689527354)) (node (node (lf 123708011454623) (lf 101166210547750) (lf 123708011454623) (lf 123708011454623)) (lf 44535120453701) (lf 3260681) (lf 7305577260705321746440)))) (node (node (node (node (lf 1335431) (lf 693629115311538184) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 7674737340853250474026) (lf 15235063971) (lf 15235063971)) (lf 14698520779) (lf 3293463)) (node (node (lf 253969) (lf 7453232280287582666764) (lf 253969) (lf 253969)) (lf 97318390292645) (lf 14698569875) (lf 83571943604235)) (node (node (lf 117110136316053) (lf 7453232285785140805654) (lf 117110136316053) (lf 117110136316053)) (lf 7010591510958326464662) (lf 1892455) (lf 1117024659184680984)) (node (node (lf 18143888236557) (lf 7453250305681208459296) (lf 18143888236557) (lf 18143888236557)) (lf 1597507) (lf 141303419363537) (lf 1117015866581188684))) (node (node (node (lf 2483200005) (lf 7305703361494888349704) (lf 2483200005) (lf 2483200005)) (node (lf 12148121765) (lf 7674755358550294872112) (lf 12148121765) (lf 12148121765)) (lf 1062962225558880396) (lf 3162411)) (node (node (lf 1695919) (lf 7453376395475658784780) (lf 1695919) (lf 1695919)) (lf 7449468967) (lf 1794139) (lf 837755301926486044)) (node (node (lf 10671562903) (lf 7453367393773962166294) (lf 10671562903) (lf 10671562903)) (lf 16711622837) (lf 1892553) (lf 136353670332460)) (node (node (lf 2080595991) (lf 8191264183819008819232) (lf 2080595991) (lf 2080595991)) (lf 117111747289283) (lf 16712130743) (lf 104463537258516))) (node (node (node (lf 1122439) (lf 8191210127429340741640) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 999907981276201030) (lf 127005338427555) (lf 127005338427555)) (lf 13893198023) (lf 3350935)) (node (node (lf 10805715081) (lf 7010483405318030360596) (lf 10805715081) (lf 10805715081)) (lf 12953460911) (lf 15101321375) (lf 136352327852096)) (node (node (lf 84122774184073) (lf 7305631313796454940698) (lf 84122774184073) (lf 84122774184073)) (lf 1564735) (lf 130857723248810) (lf 136354878357606)) (node (node (lf 35736342749213) (lf 7674737337554715590692) (lf 35736342749213) (lf 35736342749213)) (lf 56629748359235) (lf 1157561459784024256) (lf 13959364688))) (node (node (node (lf 1269899) (lf 7305577262904345001996) (lf 1269899) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 909831584239665214) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 132505178579089) (lf 3539297)) (node (node (lf 12013756563) (lf 891794095985967124) (lf 12013756563) (lf 12013756563)) (lf 12550824099) (lf 123709957996704) (lf 1116987275788779544)) (node (node (lf 85232590831888008332066826) (lf 936849887898239002) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1581121) (lf 62129856897103) (lf 136354744188986)) (node (node (lf 123705863938193) (lf 7453367402570055188518) (lf 123705863938193) (lf 123705863938193)) (lf 44535120453641) (lf 3195149) (lf 8191020976244990836744))))) (node (node (node (node (node (lf 155659) (lf 7305586267904576503816) (lf 155659) (lf 155659)) (node (lf 7084274890716363292816) (lf 7674755353052736733222) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 48933703852041) (lf 3244303)) (node (node (lf 81000833945388945089052676) (lf 7010456379322219577356) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102815948431523) (lf 891820484265033796) (lf 102815948431523) (lf 102815948431523)) (lf 8855446076609906966672) (lf 3252619)) (node (node (lf 10182728842672787832836) (lf 936830092259754004) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 101716973625493) (lf 15369789635) (lf 1026920780799590424)) (node (node (lf 102814874558611) (lf 7305793443383040573466) (lf 102814874558611) (lf 102814874558611)) (lf 106115691389089) (lf 16175194319) (lf 1117015865775882304))) (node (node (node (lf 1335443) (lf 7674566185375712411656) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 909828291610361904) (lf 15235113123) (lf 15235113123)) (lf 1679437) (lf 3178785)) (node (node (lf 1302673) (lf 7453277316283856453644) (lf 1302673) (lf 1302673)) (lf 792728653582860428) (lf 14295793812) (lf 702645113813434392)) (node (node (lf 6641530511650192507012) (lf 7453277321781414592534) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9076653868811560468630) (lf 16040911047) (lf 7084387479601361141788)) (node (node (lf 86322065875085) (lf 891813892027105312) (lf 86322065875085) (lf 86322065875085)) (lf 15235326147) (lf 16174948529) (lf 136355549708400))) (node (node (node (lf 10000375941) (lf 882806691161735176) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 999895880608448560) (lf 125906229502117) (lf 125906229502117)) (lf 6376005711) (lf 3178801)) (node (node (lf 3288473613) (lf 909804096448970764) (lf 3288473613) (lf 3288473613)) (lf 12819226795) (lf 122060489244826) (lf 837769595577647158)) (node (node (lf 1253401) (lf 8191246163922941165590) (lf 1253401) (lf 1253401)) (lf 9150449853405433594008) (lf 2040049) (lf 136352328220736)) (node (node (lf 10805829787) (lf 7453232293481722200100) (lf 10805829787) (lf 10805829787)) (lf 117111478853765) (lf 2105581) (lf 111061412429856))) (node (node (node (lf 9740205138888510980100) (lf 7674737322161552801800) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368201) (lf 122058139484248) (lf 1368201) (lf 1368201)) (lf 16040845519) (lf 3547567)) (node (node (lf 7674638256168252833928) (lf 7453232284685629177876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460881) (lf 53332690018337) (lf 1080976069815566412)) (node (node (lf 88520954912905) (lf 7453223280784909303834) (lf 88520954912905) (lf 88520954912905)) (lf 34638576148511) (lf 1941733) (lf 1116994974383554614)) (node (node (lf 87045020344130017658339344) (lf 999889283538681892) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 12027736546106338197510) (lf 3318163) (lf 7305541231908302716936)))) (node (node (node (node (lf 1106053) (lf 8191029983444245594120) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624741008) (lf 999890383050309670) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 13490512009) (lf 3178773)) (node (node (lf 112710479126669) (lf 7010483400919983849484) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550758563) (lf 909835982286176326) (lf 12550758563) (lf 12550758563)) (lf 14698586323) (lf 3416479)) (node (node (lf 99516339626131) (lf 828750302432985110) (lf 99516339626131) (lf 99516339626131)) (lf 101167217803412) (lf 15504007331) (lf 8265060162915189489688)) (node (node (lf 6862900449933387776138) (lf 7674755346455666966554) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 106115288670369) (lf 1974385) (lf 1117004871196311624))) (node (node (node (lf 1089541) (lf 7305658325498614562824) (lf 1089541) (lf 1089541)) (node (lf 160531180961796) (lf 7453340386469849055280) (lf 160531180961796) (lf 160531180961796)) (lf 130306155323589) (lf 3195173)) (node (node (lf 1433739) (lf 891813890684928012) (lf 1433739) (lf 1433739)) (lf 1062946280693858444) (lf 135254830104774) (lf 837753102903230488)) (node (node (lf 7822230220957683957892) (lf 909828289865531414) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115288719513) (lf 131407143297191) (lf 1117024659453116444)) (node (node (lf 87971467575436) (lf 999900283084193824) (lf 87971467575436) (lf 87971467575436)) (lf 14161633475) (lf 2023635) (lf 136354878750822))) (node (node (node (lf 13221666949) (lf 101164197281800) (lf 13221666949) (lf 13221666949)) (node (lf 30239724199971) (lf 104465953390654) (lf 30239724199971) (lf 30239724199971)) (lf 7449731147) (lf 3424567)) (node (node (lf 3288604689) (lf 7305586274501646270484) (lf 3288604689) (lf 3288604689)) (lf 16040583343) (lf 53332690034767) (lf 1080963975187660854)) (node (node (lf 18143619768329) (lf 8781559988681230073878) (lf 18143619768329) (lf 18143619768329)) (lf 172627486793754) (lf 16040960227) (lf 15302557876)) (node (node (lf 10671579287) (lf 7305703376888051138596) (lf 10671579287) (lf 10671579287)) (lf 125908377182341) (lf 25636356158) (lf 104465416306736))) (node (node (node (lf 10268844169) (lf 909801897425715208) (lf 10268844169) (lf 10268844169)) (node (lf 1515685) (lf 7674728344649111994430) (lf 1515685) (lf 1515685)) (lf 62128917192783) (lf 3260743)) (node (node (lf 1812127763) (lf 909828289731313684) (lf 1812127763) (lf 1812127763)) (lf 12282405043) (lf 1585320401457315872) (lf 16644866183)) (node (node (lf 720660063086346376) (lf 7453250302382673575962) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115691405471) (lf 16175177933) (lf 1116998272918487094)) (node (node (lf 106113677910173) (lf 7453277330577507614758) (lf 106113677910173) (lf 106113677910173)) (lf 15503843527) (lf 3178761) (lf 5903624711100845686792)))) (node (node (node (node (lf 1597573) (lf 7305604282303086018568) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 909828291207708714) (lf 2885984291) (lf 2885984291)) (lf 13893214411) (lf 3211543)) (node (node (lf 7526974222789667537028) (lf 7453223273088327909388) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 999913472794493008) (lf 26941055131661) (lf 26941055131661)) (lf 1728707) (lf 3473791)) (node (node (lf 117108525703317) (lf 7453223278585886048278) (lf 117108525703317) (lf 117108525703317)) (lf 101717107957911) (lf 15906676933) (lf 8855446045267516456984)) (node (node (lf 8043618172539877081226) (lf 999883785980543002) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1153027620231119024) (lf 16175194349) (lf 1117015866312753224))) (node (node (node (lf 4630585349) (lf 7305676339897124077576) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499043) (lf 7674737344151785357360) (lf 99517413499043) (lf 99517413499043)) (lf 1062963875027697860) (lf 3227943)) (node (node (lf 1695879) (lf 7453340366678639755276) (lf 1695879) (lf 1695879)) (lf 3154468903) (lf 135254830006422) (lf 125354527252504)) (node (node (lf 10256632912558071889926) (lf 7305766419586253045782) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12953526453) (lf 1892581) (lf 1116992774689177644)) (node (node (lf 2214846487) (lf 891800693055733792) (lf 2214846487) (lf 2214846487)) (lf 11953832472922519257092) (lf 1728691) (lf 104463000387596))) (node (node (node (lf 188423) (lf 7453340364479616499720) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 107764488273988) (lf 15503515811) (lf 15503515811)) (lf 14027448519) (lf 3211583)) (node (node (lf 10805715085) (lf 7305604288900155785236) (lf 10805715085) (lf 10805715085)) (lf 11216124835161333678096) (lf 15101321435) (lf 1008908580441292858)) (node (node (lf 48929945329673) (lf 1071939182068957206) (lf 48929945329673) (lf 48929945329673)) (lf 104466155389082) (lf 16040681643) (lf 125359359426656)) (node (node (lf 14966579351) (lf 7305766427282834440228) (lf 14966579351) (lf 14966579351)) (lf 8412670170696942895236) (lf 17248952545) (lf 114361960628286))) (node (node (node (lf 352267) (lf 1071931485487562760) (lf 352267) (lf 352267)) (node (lf 1515657) (lf 891817185730150462) (lf 1515657) (lf 1515657)) (lf 62128917192777) (lf 3318163)) (node (node (lf 14161191059) (lf 882786896731209748) (lf 14161191059) (lf 14161191059)) (lf 12550856883) (lf 141302345490593) (lf 1026906487148216344)) (node (node (lf 1269787) (lf 855785094605422618) (lf 1269787) (lf 1269787)) (lf 864796144299262110) (lf 15906480301) (lf 8265006138411358617658)) (node (node (lf 106113677893785) (lf 7305766428382346068006) (lf 106113677893785) (lf 106113677893785)) (lf 48933166964805) (lf 3293449) (lf 7453151213295266594824)))) (node (node (node (node (lf 1597575) (lf 8191047997842755108872) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 891806190613872682) (lf 11476983971) (lf 11476983971)) (lf 13893198019) (lf 3195163)) (node (node (lf 647199) (lf 7453250294686092181516) (lf 647199) (lf 647199)) (lf 97318390292621) (lf 117112149942421) (lf 100064618266635)) (node (node (lf 99516339626117) (lf 7674593214670058078230) (lf 99516339626117) (lf 99516339626117)) (lf 9076653869361651925158) (lf 61029808136231) (lf 1116987276057215004)) (node (node (lf 15944730714125) (lf 828759099197227040) (lf 15944730714125) (lf 15944730714125)) (lf 5033746499) (lf 132507191877809) (lf 1117024662674341964))) (node (node (node (lf 4630683653) (lf 7453277314084833198088) (lf 4630683653) (lf 4630683653)) (node (lf 15369347237) (lf 909823887658270768) (lf 15369347237) (lf 15369347237)) (lf 1062963875027648652) (lf 3195179)) (node (node (lf 7600842271574581133446) (lf 7674737324360576057356) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 11879702699) (lf 52232909840411) (lf 136349911965724)) (node (node (lf 12282175639) (lf 882787996242837526) (lf 12282175639) (lf 12282175639)) (lf 12953526425) (lf 1974501) (lf 136354744074284)) (node (node (lf 4228112411) (lf 936836689329520672) (lf 4228112411) (lf 4228112411)) (lf 125907840311491) (lf 2023655) (lf 108861583835156))) (node (node (node (lf 1237127) (lf 7305793433487435923464) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 936859785516154954) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14966972619) (lf 3375425)) (node (node (lf 11879456905) (lf 7231844334202947633172) (lf 11879456905) (lf 11879456905)) (lf 12953460909) (lf 14967070927) (lf 125357748445256)) (node (node (lf 101715094462613) (lf 7453205266386399789082) (lf 101715094462613) (lf 101715094462613)) (lf 35738356244535) (lf 130857723052202) (lf 136355549446256)) (node (node (lf 35736342732825) (lf 891802892078989348) (lf 35736342732825) (lf 35736342732825)) (lf 56630151028807) (lf 3187075) (lf 5460866824533992112136))) (node (node (node (lf 1400971) (lf 7453151215494289850380) (lf 1400971) (lf 1400971)) (node (lf 10994466657705893576714) (lf 936853182003937342) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 132506252353737) (lf 3285391)) (node (node (lf 14161240211) (lf 8191246162823429537812) (lf 14161240211) (lf 14161240211)) (lf 12550824083) (lf 140752589668512) (lf 125356406407192)) (node (node (lf 85232590957989897477251082) (lf 101165405241370) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 35738356162593) (lf 7584211023) (lf 1117024661466382394)) (node (node (lf 123708011454621) (lf 7453376409769309945894) (lf 123708011454621) (lf 123708011454621)) (lf 48933166964745) (lf 3244301) (lf 6493929528659879837704))))))
set_option maxRecDepth 524288 in
private def p20021 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa4c5a788d11296055c59b45e5819602845cc845112922504557893d006e019c202894a8303032c03a818102fe03a400080ed033201944688147008e049c1838917052a08aa1edc2bb00b20f6c40c897512de24340658077043207045b68af715fe257c31b814b0d0e23643208b4f052609fa1dac3b50bca2cbc4f789e9106225ac48e889d056a01dc1a581bf01de0a5c14086410d0e186402a8baf826a2e7e0a98a08965f0c4c5cf890c8bcb0ed459783b500ea06fc1ed89ef13d220c448e889d056a0d2c02a80ef052e179414043db837e01d402c82bb07b6284c493834b043203bc5d4c2830bcb179432043db8576016403a83db0696086414186410d0e18dc57b43db857606fc5d48922876b27e451789811432215c49c88b700b20acc03a8219019606f40778031052e09fc59886410c7e191428e86870d1a19dc2f185f30c0a1924300800d00ce028416a8089076a0f6c5d6c46d14da29cc5578a7a965f25ac4ba888d12de016415d8073052e2cba5d5cb5d05052ea641c80cb15fe2e9e0a98a20974b138c5d1c49509952e862b582aa96bb2d743114b9f837e01d402c82bb0626249c40489231106032c1a5821900620a5c14186410c7e1914343868d0cee17cc30286490c02019403380a105aa0b4c042808903be0fcc220858f08da109c489894901c61212497c9f3062624ba5cec0eb029204ca583cb0705052e6e02c82529733034c22380a0972f09b41544b95833205ea5c9c0e508ae02fa393c0e508b202fa338c67101111c8e39183650e4d2e4610a825096fb052c032466b8cd617ba2efc05500f2177c5be4b8f8332081a5c6c29305a52e2e2f7806a9713000c0324675856e2bda336c66d0d1a19d25c3c07f057e02fa303c1bf00ea181a5c2c31315fd181e07783130c0d2e0e141800902f52e06018808896ff2cfc3204b7d888601541cf83fd07c9183630680a096f71904343861916f301540a7813496e7029c0568b7296ef180c050463b8c7619dc30e813a96af2d5c31d4b6f80aa2dba581cb030c812dd62f7868b0c2a04d25b9c431012d2dc602a806a96df00d40324b6d829e03241598afe96d70dfc16b4aff80aa2c8c33b863b04a200240018afe964701542fb861d16452da60cc81e88cb319fc32c4b678cee191232dc1bf00ea196a5b2c0f1169519ce32e86728cb70dac0bd865b0cee1892338c67101412d8e30280a096c32d040f34b5f81de04ca13ec07704f91a3e1b083808ca71a3c3294b5d8cfe190a5adc08516b319145abc6770c010a8e03d80d905462cca328c2030a0117b62f6865096ab09bc15746478c7a191c1694b2f84322cbc57b4b5384c20c7a5a8c1d106f52d3e06b8b16969b119c2714af3814e02b45794b4b80be075418c814482d705ac1c380dd040d2d2613f8b0781422c1c31f4b478d1618f25a2c14f00c92d0e3438636968318ac59fc6870be52cde02c8b36967b13940f5460780ae181a349c6930ca12cee05d837a8c0f028430385e58bca186409d4b3984de0aa258fc63f163e0b5256ac04315a92cde01980648bfb1a342fe4b3581b62cce0248094966301dc02c8219164a2cbe13f8635165b1a3431f4b2b80b22c92338c6030d1617ea2f4c07b008202522f3c041008606c22efc673014217a430640058c6618ec2ef85e70bde19c40024b298c0e0282002c00500cd2c9e27184ae964b08641294b2380ca00040994b21810a0b4c2fe8b1f8d1a192258ec08108aa02fa58ccb190141182630480a096371a1c30c4b198c321a1c30346098c122b4c099464d8bce1932002c00507c92c5e03d81a915e52c5634586149627015c01a80c9029e2c460328af581422bd42f74b0f86220dca57ecafd0c652c360de813296171a2c3194b098d1a187a335c68b0cd52c1e3468604832701f40c94b058142181c581c5e50c3204d2580c0f10289186e30d867f0c712bfe09980650c2a2bf634585ee95f71a343084af98bce18ea305c63b0142179c305419780fa065a57bc21904a1065e07c819695eb1a2c3014af3808e0252578c0a70d0b02a41bd45eb8bd61a12577c24315bd0dd603e819686e70dd405c83728447088411185b895db0bbc1854aeb843a00b232fc48d0246128a2f6c5ed0cbe0e0a08bc11703592ba62468ae7822e128a572c2f1023a0c2a2cbc5970b912b8e16382908d2315cc1e484368917172c2c886910d261a0a240c4810156122a570c30501ea049a55dc3a915752b7e19b830895bb056c56dc0f1024d2b6629185b88c8f1a2c3234ad7814e02ac2714ad580ba03740b3807095a719fc30d4ad187e214ae291852b0b712b3e1788308959b07342714acb816202dc016421d843608742dc44b18b7e12c4031845d07e12b2606e81c902c2081a563c467017d2b162d685b309652b0e06e81c902c20822560c0f10251084605280b30419082e10880a704152afe27a845909112af6161858c9577020422e8424896f12dc2d784b0957313e42e44ab789e6172255ac4590912029c2714ab38bb61722558c4b3096216fc5574aab81020e8c5554aaf88ae018c20483a107e12ab60e684f508b2138a555c42908aa1092554c497093216dc1848aa7849608ec0164aa5843e0a42551c5770b912a863498690953f03fc0c84a9d8922124c016459585a216521a6c35f06992a6e10f82c504bd1e7623984770f39) (ReplayFast.packedGroup 6 0x8641a582830c7e1a3432486050c821a1c31b81bf00b2017c3fb88e301960dfc0508b2516d6110428e858f0afa24142c680a9017206040a2461f80ee0ad402f883112d6266c06581bf06960dfc2f288e701e2051405381d7141624e4346861f0c7e0a0c2bf8009172924e602a86050c52028426981ed02b228222f2c155033617940f341c580ee0ad40b0806b127208640e2814702c6056c31986870c820a0c1a5897a8c6717cc42588ef06cf032c59b41c58432072415a805f028a004c01480e901e20edc40c88d9019600cc0e289d912f5071610c805900ee07144c984ab131226441ff80670bde1a2c319863d15ee0d9c14149d9903200cc065821900ee0ad402f894f04fe0a544d8c26f12cd26062198ab8929f086402c80770c8218fc343868d0bc617cc31b8605001a019c59280a107ba0fcc28e844107e226221dbc0d700f6188c0cc83b692730584035883112d624e44a6c16313e524e60e4805f028a03c449c88e68c4300cc0658055039201dc1be8621040d24e601980e900260d2c0df80cb00aa01dc3988621833205ec31086870be601940ab8a088e63035c03d83b7812e025410483b7040d06060748013069601dc15a807b0506188c31f81990d1a02543248b8c82c305840c0463b80ea03a4078817b033e23aa0c0c277144d0586035818102c205920f5c5770551059613b8a1682c30ad403b821902c207ac0b2888d12be0a5c318c27f0c7e1a3432482a682cb086415a8165116226a42f4c0c7052e0674206435b86b60a5c458422b81d203c4311822b033a066c43f422b912a067c47141658432059414b829504da225a0b2c165056a01dc1a582830c7e1a3432486410d0e18c41538895018e10340cf822b0086238a206c07706960a0c32286770c02188c0008084854f0ad4153422b833222540cf88e301e2049c1838999007608aa0f5c63b043201dc02c82b5037e0d2c141863f0c8a1a3433b86050c521894206862302fe03a40768277056a017c47789a902ba033c1bf81eb028a02840eb84cf14c5103606a81990bd20a4c13b835b8c7e1a3432482b513520a9e067837f05a5058610c8077056a017c06e81c902c2051407480fb01e20d6c20682a7111a23640638297007219a613f863f0c8a1a3433b86490c020b4c042837d171d0a9e10c82b50696188c0cc8ac9054e22c40cf88ee854f09b419b82a70e620a5c14a8896881b017c0b081c9028a004c074802104320ad420681990c4618ee13b897a8c4701dc0df834b175605ea206c0dd15922b0c2f480970bb615dc5cb839683030ad44f4896b037e0d2c0c0899b06fe033c1a582b5081a27ca2f2c0770c5a18a433f868d0c86187c5c1440d80ee09b44e38217052a191c141418180ee017c0e48161028a009c010801301d203ec07888e70302227406382970072067c1e1cb5b0501060602f816101ba01c40c08ac9158617a404b83b78bb62a8a0c0c3f301ba01dc0cc817b0c42188c343867f0cd2190c14182810016000c10b8293138e02641368427061609341e183b713f901ae035818107b709dc5254181830225d44f78a13124e01d40df834b01de016415d821906262ea20b3c2b513d225ac48e889d00ee06fc1a5805701de031c14b82810c7e191434686770c0a192431280a102f606640ce819f1336239c06e816715aa0b4c1be8207039a282c5cc8451140e10344ff4181856a023c0c0896f124606fc1898a1701de016431d805904da2e444e54181856a06044868313043201dc02c8af70c6e1a1c320827f052a0ed64b3826d12f5060610c8077056a0d2c14186410d0e18dc02c82b515ee09dc497408f84ee27ca035c3b5030227e451789811432215c49c806b02a629f2035c0ef037a032c10c80750566016434888f100d6023c2f289b0811f035c58b829307b501ae34888f1008e06f4065821900ea0acc02c8199035226c430a8b6f00ca01ac4a689d9006e0fcc06d808f14da29ec1fe8a73074214641ea461581de06f42f7868b0c2a2de24a6c0cb00d60fcc4a6827f0c7e1a3430286290c9202840f482d508821394235858f091229ea4a6c0cb00ca00dc536806b00f60a4c04c843114f6101c53e469181de06f430cc0cb00b22dd459b45e58bca2cc413f851d0c8218fc343868d0be61814324806500d6028416a803707be2eb22f2c14f0196016403d8293052a2764024809501b629ec09a8a7d0c2a101c3458b8a825f00ac014824d0d2204ba1edcb0304fd06061da818113de27a4418896b123a01dc1a581bf01de094c49783db02f617944cd8b7b00ee0ad4141821704de271a2f2c19900aa0ad406b857f0c821a1c30c8bae8aff01dc03d82830502085c1498b33138d0f6e0658055069601dc15a86210c461a1c33f85f30c860a0c140800305260f6c5a2899a87b701545a78b7d11cd094e5cf81bf019601541a582b516be185434585ef00aa01dc59186770c8a2e241414181876a01ec02c82bb07b624bc189890d124e20244918075037e032c1a582190506190431f86450d0e1a3433b85f30c6218dc30286290c92189412980a10a3a11040c084bd0bca2534597891306fe2dac169858f0afe0a4c14a894f122e163402480a901720254271819916792cbe06581bf01ae0734597837d1762081c0a38169166e23425d8c075033206a40bd80ed11a12cbe06582bb05a6)) (q (ReplayFast.packedGroup 6 0x38c50382d508e6019a097c0ef0275023e44e80c713d20a5c4b5816704da2b244e38199042e1032004c96b13f206fc4f482b9069627bc035831100f6023c41880cb04a6247402f862113360dfc1b585e50cae239c596804701e20a0c14082130012085c149802d0cb6271c0cc857f0136036c097830713e518864b58253123a25344b58253123a07240df834b0c6e18840d488e68c4325ac1a581bf04a624740e486210c6f035c15c82070afe0df4321865906d518864b580ed01ae094c48e81bf05720d2c0cc86210cb517960da85e482c30ac40b0440d85721032097c017025d18ce0398b208c6301cc33845df80c62b4202dc44b0bbd001602d80048c5f06dc58944b1896212ca303c2bb0c0d18b60db8b9c8c53018c5c94627836e2de2312c1b716d9188e0398b808c3f0adc598406780aa019a032c05500c901a602a806882f701d40bd425180b20942044c073011109fe03b827e82fb01d40be43e580b60f92042c07301090f8e02d83e287cf016c1f3413b80ae04ea09ac057026904de02b81368273015c09c413380ae04ca20ac0790829021e0398086850701dc141428180ee0a02309c6890c9d184634386128c0b1a2c5bb46038cce19922f9c67b0cf117a632e86808bc719fc316400d8d1a00322f0c68d0c5d00362f0800c8457032402a822a8afb0d2c0df82b906d5133e02a81b501960554019819b045511a602c8674884b03bc02b8b0c82d7072c0b543f18b7617121f0c07f15c50f0e0268ae0873b038c55f43638102109204dc07b0135026603d809884bf018412f429180fe0a421adc07f15490a9e03183f0828b017c0a2407180ba01c204bc07b012d025603d809483db01f454f419180fa06420c7c07d031d065603e81948303057c5b2417f80c22a6a035c06b0fa90586323827e81d317c43468611020902860ab8a7c80d701ac02f8161030203a44ba883f13de284c4538075037e015415d834b0432030c141863f0c8a1a3433b86050c521894050863b144e07b44d0819d0afa05fc475815f028a075c2678a4083db017c0e48163028903a615a80e903da25ac446896f12be01cc14b82190c6107b60df836300b207b441c889f133a032c018837f033a134c115cb6100c907b602c81bf00ea0ad402f834b04320e740f6822b05060514320863f0c8a029c05d86870d1a19dc2f986050c9218041f080cb01420d6c15384690c46000403283c30bd111a6065805900ea06642f185e900620a5c0ce806717020b541f9842708d2163c24289b88bd322540ac88c68bc701645b78065005e00c40938307112d0a9e471887f052e0a9a1f0c2b5104a17a43f443c3852e10321b1c075056a27a4418899b113a0d2c065819d00620a5c1e140e981d21f32081c215139609bc50b40e9876e072415a805f00ee03a446c896b1032223401980590432032c14b827f0c8218fc32286870d1a19dc2f986370c9218041b38af705a602140a3810306c60514014894e81d301dc1db81c9056a017c0df834b0b02086414186410d0e03a40a2814702c618ca074c2b500ee0d2c10c82830c7e1a3430286410d0e18dc2f985e300b206fc01480e90c46180c06580a1164a110428e861f033e00cc006806707c20fcc1f888bc8c3f1474220887f0062003403383e107e60fc447c46038fee067c3f4458180ee2274473829701da067c1408b5d02f50ede0e4805f02b62c020c0c16100d606044ba883f13de284c03a81bf0696015415d8219050618fc322868d0cee18143148625144e0edc4d080c9014215f4475815f0afa23ac07880c900ea017c0a281d703d629040cc817f099f133c0f48159147d15f603a80ed033605ea1dbc05f0392058c0a2801301d20eda0c0c1810f99139e0af8a1689ab144401644d382b22882245c431090911460b18a16838b055c510418182c201ac0e2818108a207b440c895f05ae2364237c15f12f507b610c8059028e01dc15a805f037e0d2c1ce82830c8218fc343868d0c6e1814314864909a6057c53089a9109603241bf81ed16d62c94050846f09ce15f424544d3837e01640a38077056a1fdc47180cb06fe07b45b580a1164a11bc2be84d30915114615a883112d6266c06581bf06960dfc2f288e702be27ca0c0c05f0c3e016410c81811032257c16b88d901e205144bd81d71326029c078804706fe06e40658077056a01ec0f5819908a21a3431f827f05260a5404c8967060e04b426a80a10c061a2c31383dc89ab1234223898f08621282228c62907bb079c0ac899083d7029c023807b024e2bcc04b830703d50b5e1bf81b90196086402c8077056a01ec0aa8b370bde17cc34586870c0618f4315864b014209fc0f681e716d60a4c14a846f0332259c59a898e8303086402c8077056a017c0df834b0506190431f86450d0e1a3433b85f30c6e18143248625073a0604078814503ae0f7406580a1164a147416b837f137a2e6422889b9136a2abc4dd89b3006e101403342d78a3a02ec05c81bf056a0b4c16b85810526163c579858d03322a5426a817e87bb075c0788047037e0ad44128871019e2e64050886d08a21354432817f095206640948b7309410e7615a807704320d2c141863f0d1a181432086870c6e17cc2f181bf00b203b4311819b104a032c01980a1164a003403384410a3a0e741ee83f307e226d20c0c2b500ee) (ReplayFast.packedGroup 6 0x17d404a85e316d10c6618a81050f96002414081470632060430a4319828e0c62082c1470f9609dc0b0881912be085c0b4816312ce23644868621009200cc1b380eb052617c404a8afb0332041218ac7cb04ee00241ae85fb0c7e206414188d9030224340a7821713610a0e10c82b102aa00cc1b382170bde17c44b38b0b168e2bec024825104fe0a0c1498095069e066432a81050c2603ac18a463f8bf61f2c0048281036a033c31dc21900b218cc0c08615029e252431d863d84de245a31dc2b100ee0a5401a827f09da19045968b3f16c611b4033461584de085c06789e1122e18545b8840713c518e6158807704fe13b43208b2d167e2d8c2368b708c670c640aa815912050c6613783188bf71f2c13b800902c220644af81cb070e081c0b3819911b20594019890d029603ac074c0e906cd1126223844903b22902224c441089202fc1678a42899f043c119802c87870b3c2c641e7836a190c2f181e706fa0dca035c06b0c1d0a0613b87b282c31f1c0b084cf0f96002414080a901c6032c10c82b1078617ec52f88b1052e00c413f84ed0c822d9c59f860100ce11cc31145fb8c72072c065821905620e1c0c085df0bf617bc31982970062188c276806708e61f6a31cc219056218ec45882970c722d1c13f463b8396086415883870bbe18e443f8157118d18e62f785fb01960a5c0188623010a13b4033819f08e624021e1c0cb04320ac41e181cb01960ac41c385df0bde01945b88031118a101c46345df84322c2c5a3825105060c441a483708503058426780cb0f96086415880090502177c0a38169078722c414b80310785177e0e582190c6e177c45881810c67220c0a988c68bbf08640e58637042e225c13788b0895312a42ef428182c2133c3e58633028e0a040a381630c420a5c43f86911105188610c82b10c3e09fc28e8641167e1882319c7cb0432133c00481cb0c6e058431988b08c6f032c1588077052e00c4334463383960e1c0d882068503086415888b111de0a5c1b38b7f04fd05860b089a902c2002426782810c66238c0c0891302a626ea319c15713750a060b084cf1352085c137899882f705ec5ae828282c3133c06587cb043201dc00481cb01ae0a040a386330c6e2d3c0d48293040e0df40b0463791de055c5304635843a0932319c14701ae072c1c3820703520594319814b02ae252a319c8d102a6240a30dc46509a70e84153428185021f4c30d804901ae032c10c82b102d2058c319863515f22cb42fb827f06ce2dc426982931206101c04c8431120118ce06b821905622cac28e86210bde17c45a38afb04fe0a4c04a81990c6603b401981048c672c542be88d08c43032c1b38b7109a6240c20383ff12022abc47c461b842e275410b816902c62394348891685030a043e944d381960d9c032803711e9085e06582b1052a085a140c0d7039608641588387040e06a418c82810bde2c2c5a3825109a60a0a140c0d7040e06a4065836716e20a04480840712050c6618c82950f910c6606582190562085c13f88e50c822cfc1b3416586320592140c2811572083a2f2c349017a0dc22c0c1d50aff03c40a2457d837a03bc09a44ed85622c7c13f44cf899e1eca273c5690b91134e1a48b0e81f7009c07d830b049911a6234861b0849133e13b87d288df2cfc032422b836a066c019822a88a30e841eb440d81de0f7603283db8bde2c543134217842e00d41e1c27f16fe019201dc03b042e0ed60428b5904fd0dae58d8134864b038c104431d8c060e0a183c3a7074a16e2152c049054a10d404c428180920a942b4809883d70b3c1bc416782d207aa0b2cb4b01f60d641b9413b80ca023e2f7806b962a04d2004c06b0012023c4ba8a13145e086415c834b06220592097c5f309d9040e063803b053618ca047c08f0f9902860718482811f002410c82b3011e01ac18880a1111a0a5c13f8641168611a2050c219056604ec141827f06960a5c45b408f801201ac1888167011e00240358311014225bc50c8839037e040c4ce837f0c4a133c49188e909ce134c097425384de272a097c3110c4a248c50c837f0566094c1288003042a04bc1154253862218944918a1906fe032c31c8af90bc617dc0f38b6f025f066412989ca8207032c159812f08a20acc065812f0622040c14042d7891226042424281839207ac47482b304a22be42fb81c5050107ae02381ea8503032c1b3806511d200bc0f5c1a90e6104be50c81bf062204bc4918aff028e052c474804703521cc40f582fb0b860c9a050c009011e01ac05087d504320acc18884690c6a18e459685e3050609fc1a582951032257c4b380cb05ae0dfc31281b911b22434237825303320f72129c0f100920f0c09383070b860c7a050c21905660c44129885708d218d457c8b2d0bee09fc1498b4f11e202841b342538622086415984690c6a2be459685f7050609fc1a5829310322d3c46c836702ae2642047c00900d60c440478167945e25d450982b9069608640b2c283027719045a18250825f0c742d88324811f059400482b300d60c4410c84690c6a2cb4141827f052a0f6c1a583b4801301ac188896b13f227a44f7834b057206fc004889d0b020a5c06382810c82190c5968b67167e2c6c32c86490c0215f41be837f133627cc0b4808f106200c43118085033204bc48e81c9040e))) (q (q (ReplayFast.packedGroup 6 0x58c0af87b88d7b1af436886c88fa30d141f846d18d7a1f442ea86d08fa31af40568021028a1f44368c3690da11f461a183f08d930da41b086c88f9b140c2dc47b380f601f43d947cb847a0ab23dcc07b00fa1c9e3dc872711ba067c44747b98f7225623e4c48908751b66040807d17451b1e03d807d0f8e0edc0d846bd8d8e1af436c83b70f8f01ec03e81ae8db31b1c35e86d580f601f40d846c78daa1b1c36c87c38b7617542e246d58daa1b623dcc8d30342221a393c19b033a21ea36ac021015a0d140a246d389a21b52363c6d30d8e02b405783710e4e1b4c36380ad015e0dc403d807d076e0d943d9c977115a067c476472780f61c9c1b28731915a06744d1472780fa0d944bb444f844a089c2dc42538742094a1f3c44f073e147c1f3444d80f21134302433986721a4608c830e8d1b07441a8818e8d17073405f468994ae100c5324045808a01c233fc05f0cfd1a1e2b1856906c51a060a58157125119fe03184b68a5f14bc12f467b833e041a33cc46f0bfd19de03f82c7017d19d655d85690ab90b06160837880af015c582427d96fe09f210cc21904f919c6028802c8cd714342e085b88c9f0b942bb80910555117622e864e8cd306dc58c813887c30d441f045f38be60e6a333c46715790f6610183d88be703a428044ef89de17cc34c4665822a0c2a32ec23d0611196e08e8339061504c6079818e825704c4009812a8cb30b1c1bc46578aca172232ac0db090d193e1d482a687b3140427f839b01d20e621e8c3d1002e0f62325c0db01311926025842d07460f4a323c5b50a35191624784a28c8710741da464185e20d6231fc247061918f6178830c8643170c190463b84860c3a31cc5d70b9111fe2eb847f0a0118de24684a28c670f2428d462185160d6230fc5050ab518660ff83988c2b107426246138b8604fc25946018bb20ba41cd45fb8bb217222fac5090a0e00b22f2c18b0bc7125426341fd83fa07c405f45df82460c322d4c28b0ab9168e14583528b0f0b1c1a88b508a3b012c04b43e5819a030c06588a880cf0f94335806689db142c2ad44df8082025a26ac4df092a1312234c1cf01f2063a224c577087910960e7840d82be0512099c1c1062604ca1dac49509ae13121d5c0f3038e068c0c740318ace00c20c9c18f032603fc262434b817a121218cc46507650c5604981ae85af144c26a42b9875a0eac2dc42b180ee0ae41a58b06850724bc525428188ae0a9a13fc48d094105ae0d4816a84db08545b78afd04a108ae1778308800308ac000425388160a9a115c2730fa507160af81268303075c0a2417b8ad215820b5c15b040d059e2d485a30b9105961bb816186f204ee17b8358820b0dbc05f40e985820764393403783b200da060c129026203d4184408f8b1a142c2b040698b0e02fa02cc30707ad00ee23383c2806f0b3c56340318a0a1582017c5650ac1000600087d280132d040f440018fa2000400487cb056600bc067803b12de223410c829704fe190459f803711b206044868277103200c40a78064806f033c0d08039006d00ee02c87cd056608643dc80310075016602c8277107101660348059011e054413b886e80d301a402c808f84ee1fa4404803903021fda034c219056609dc07781b5019e1fa414b819d04fe05ec1a480c080b30864159803b04ee1fa201dc0cf033a00de14b83b4805f1f2c1598001001200bc4b7888d12be086414b80c7039609fc3208b67167e180401b881900620194033862309da051c239863701c6263a01bc26d02d6259c0cc803a805f00040048161113e09dc41c802f174e248c0c081c511d100be13b88390062031c03285f10bfa00bc491818111d2067c042829b04a500be01880650bde2c542be4001801209dc00089ef12ea284c41f8069134203a40478a3d01d203240da8075005e01942f88afb006e249c0c088eb01da066c083403781de04ea017c0db056e086402c802f006e28cc2188099052609fc30f8641165a147459f8b63155e2dc41ef8a3481d305540a788eb0302249a047c0c9036a01ec047892703aa06044758033019206d403a82b7045601941be85ef01d202a42ef408f81de04ec01a826f13a101a64ba8a13020a059449388eb029600cc03a81bd02ce03bc15b821908d20c44140808f00d10a061c381cb07e60a040cc817b0bca085a140c28300960a0210bc1e7042d0a0e06b809708620a0651f84051465085e06b82d683cf16942d085c882cf0e1c06b81cb00f628f4074c0cd056e016403285ef0bbe181405a8448800309dc004800113d225bc41c80cb01d223a40c08923037a03bc0b2899d04a6053c0478b6e82cb072c0b340e992de03b40198165133a066c0aa80e882cb25bc0768105124606f40a58618820b0e1c0b18164818319040f38b1b06221092000c7c30182036c08287cb00120a043198181000205640a7894a8003060402381b501b6085c0008293013210c431e8217019e0c6413789da8003033c06d821900b20ac403b827f09da1904596858f167e2c6c5b1806516e21104000803707e6121421886271279041608285fa81831f0c14180d7062a1f2c00480c105010c6601b840c818306d4060863a862b05844af4283862a051c3e5821900b209dc004835d020a033c18c8819131e0a0c46c8047030224344c881b7080e13ac31c8b710526) (ReplayFast.packedGroup 6 0x40e081860d91b21bb22d2c5a507e6183445b83ff07fa241a306c3f30b4a0fe41ff83fd0c19122e05b80b3014a006c0c881b303ce122a306c9090c6e241c279856d11ed172e0ce86a68b4b01743fe85a511b21fec1fd83f70ff2172c3f945a5820601743fe805d0b4a0fec1fb87f90fe61bb42e5c3f30c6e13cc2b645a580ba1fea2b6c8ef0b91040e02e84e5020616943fd84e50ad9169627288d9016e02cc031805f0dd212dc27186990c8915b608188d9000e1a641f980b7014a01742b6887287cf16cc2d684b486fb09cc522412f97360c4446e41038cda0ffc30685a5000e0fcc46c80b7014a01840978489141a09bc4f28035042a09cc52280cb0566040c35d806504da0cfc19885ef11ba2c2c5cd410380c22834159805f12a202cc0528147029e26fc104820f033206a41be8103119104be33683ff000e236429c86f307ce04bc2e543e787fe0fcc030851f07ce2832336c60d11b219b434cc4bb0dd21aec08e86c28cdb001c1f980b7014a018c42e8a908cd316fc46d46278bf6083a306c60d00c61efa306c00707fe0fcc45b89068c0f1ee42e445a5800e0fcc05b80a50b4a15b453245a580c6001c1f980b7014a0ffc52c856d89120f9e3dc83e688f30fe452a43e78b4a1722003c06300ba0f9c0038849080e296a235c46b12ba067c449446b8342066c44541398a7e0f52003c5e90806101c1f3846b08e211e423b83f3000e051c30688e911b202cc052806300c2017c00f800f0412083c0d18393070e15b42e4813907aa24ec4fd8a6b0c0e261a2b6c5c90ae615b4373460d800e17a420383e700c6017c306814b128918361f385e9080e018c47e41398ade1bd2003c5e90806101c1f3847108f20fcc031801f001e001c077860d02720f5c543460d816e017c02e887502de191456641398272100c2038063150d04e6203851900c6018402f805d001e251450188fd02de277c01980eb042a2dbc2f785f1162a17f42f08135026608b40de8a77052626341c3887b042223040cc808681df236435d40078bd2100c20383e708d611e41f988d90d76018c00f800f02d22a1c4db80070c1a0f5a003c05f00c625140db80611406007428c89df006a2dbc10a85ef0be22c542f08627027208b400380ef06260a4c317898d14ee0adc1f08a1e8c1b018c0308a0300be251405a80b311b6170c334833f06f229da2f4c3e711b2018c02e85e9097613ac37486bb104605a431b45e987ce017403188688b07130c27144158aee024c21f43e788ee0f9c46c86f487cf11e4238846b07f60ff43f085d90b3211dc2e385830bd20f9c030805d10650f9e24a84bd00ba1054261887707ce21ba20ac0b50166018c02f805d10f212e428f85c30b7e0de434c86cc87cf0e7c1f3866d082917a623b847908d60fec1fe87e10b8e17642cc85830bc602cc05a806100be0174406883311a620742e1860706f2216a2c1c0b70166018402f805d00a6138c41a880f10f20af428f87e3103e01d40de860d0bd2160a3f1c0b70166138c02e8061106a21e428f806300be1f8c34c87ed0972170c2df86cc8fdb018c030805f0b5e16cc2db8531064e1b323f1c01b01660dd405a806300be0d441bc85c3097216cc2ae47e18fc201741fa83fd07f6218a3f0c3f30d9e1722334c05306260aec34f86688fbf1f843f787df033a1fb23f0c7e10fc6067c40847e18342066c3f046cf803e003c2b7851707a9019e478884880171b3c36540038016000c03346cf88ee1b3a478c3fd0806294a477c01f001e145c1eb48eb8aea172243ac06300ba21d41fe8a9291d3018c02f83fd128a053c4db48e78b76236a472c06300c201741fd8407105d238e031805d10ee147c43448dd8166018c02f895115220c4c28f8a7f03d62a62469c0b70166018c02f88d309c5236e031805f091a12d246cc67f016e02cc031805f09c616ec469c495096923464278151100123360a48800918f231c0a781551199231e46d814b121d23160a789ae8f7302dc05287b8916f029405b885d83ce122234cc05f00ba203c189885c825f04bc34c48b186ca173c1c088ad8c061a6a454c575048e191e3238308914f150c1eb47c1816e02943e04005800a2e6a44fc215057a2e6a44ec4a10259225e02080d500e1225600b801f004a00ac54e84a4911f2b2c153488d88ca0a9a443c50b0ac5220e216887f87460d8a260c4c106e921ee06b81a501290ec624b83b10b7121c60498577087521b60d781b301e60dd242bc08d035d212e24685c30b7120fe2e184b2865b0cb45764839835e06b402380989063107421e48258b8612ba20bc5c7082e10ea40cc2f502260c32404c57701260aaa3fbc36507051fa6025809a8fb701ec03f8575048e0ab23eac23d061d0dc61b8808100fe00c437847d388e616423e0c59b09111ee62d0848886e317541b883f08f6f080c1cd47b395421732398c56d0b911b1e2b085630aca16321b8c34106e11afe03d807d03fe06ba35ec08100fa123c2654371866e1b120b1c371015e02b436386bd06f60084056814502c61f0c35f807b00fa1ecc4bb83b70e61058e1a181630d7d0dc635e86c7004202b40a280af06e21edc0b183450d7d148629085b88f6f1ee43db86be8f7b05e44bb47b780f601f43db87c10dd61b140cf811d0f791ee605880af010201fc1f885c70ba21b46047855e82c7)) (q (ReplayFast.packedGroup 6 0x85415b827c810b006c059818f0692017c031894300c2280451b82a506ce2e142f78a75168e1a3410c8a1c80f3027c0d08199007a05540648063014a018402f8053001e100c0f48085125a246c440893b012e0254216829304e6250449282a500f2110c1b385ef0bee181432681dd05a5021600d81990166027c01e840303d2063c0d08063014a0184007821113e2226c4fd8097012a09cc216843513da27fc03c844307b602141a889c513ee0ad431743db84e62ce2108c09f01d6066401e840303d206840aa8063042222bc13988a506230f6c1b34211818a00f404f821104e60d32108c433054a02940078097012a15dc059801b032206dc20181550192018c21684c314622a242e4862509d2111c5c28311042229ac27c86a288670a94059801b036e063c20381550192018c219821108862a3a219c07700f2286c1a88b8514e50a96031801b05660aec15b8a2d0d1a2842108c1b702aa03240198053162107a60cd819902aa032403180a500c2017c029800f08d625a44bc890b130e025c0db842d131209cc03c844312e60d9c1598af4820f06dc34c40c5820e06dc02f80630376251c01e809f02aa017408083f3037a2adc062816f086606cc3534107820e06f605b80a507e62172083c03d013e05540648033020e11bc315410789ca00f404f8155019207a4062c063013e00f406281a107e619b413d88bb080a2302062c19b033202cc052801b001e025c218842b018a0ed40c840c580c6261c202898c807b018c02e809f109200f4434400789d2001a035c1a100d50216052800f05420252035c0c5010d00fe27b867e807b0174031805f100e053408080b300361b3403587e7007a205c0c881a5013900f602e806300be201c0a681010d9a01ac3f380a5001e00f404b8095007e15dc031805f096e17241c984f7042100fe02e806300be201c0a68101104605bc0cd86a6807b0174031805f100e053407581bd026a185c57d8b0900d61f9c08080b70332041c0be803f007a217c415888310ca12fc4358085013b05bc31b86b0810b029415280b70166172427b84e280d70174031805f100e03ac0428817037a01ac33d408580720174031805f100e03ac030882f0166006c0c883750332041c3078611162a17fc099813510aa02741a880850d4220da366c06300be191425b84d70d572364374467b807219ea352c5b309491a8614b8299107a09a441544338b8e02dc05284330d9a121234cc14f00130024032467985360222318c57b0c470d942e645cb87fe0fdc423409f813e145e266867e89f302d405985db06f10d3603186ed02d305a41ff81ab87fa29920b4ca5b0207101c52c40d184f6172204fc0d102d2040c04f81ab07e602dc05285c903ce15a424241ab87fe0fe41fe83f30b962a2a0b4c1ab0206034404f83f300c6017c00f800f0d320d342028407150a29644a1826f02a614044ee81690b9209cc28b8a3707aa15dc21a86ab053622fa1a6c06307e62a4420185cb150d04e609c848484f702dc052842f0d9e121201ac0cb00c601844e2889b006a0a6c33c862284a309ec1a6409f80c6027c236825109f213cc1398a3a89f3018c1398a37080e28e2236c3fd07fe11b4279837d14c911b65338273148d027e2eb83f3016e0294030805f00a6032c04f83fd07f20ffc236860b14ce2a3454b895504de13e424289e71386109c2188035036e18c4465460b8bb602d4059805f09ee13cc4df89510c4a0c44189837914fd11b650784f31419027e031806104a2027c50284f30b49094652d8a5d080e13cc52c409f813e0acc12880cb00c611b413789de88db054c203846d03822e12236c5d30bb602d4059806308da0de419886ba813f0acc12880cb0ba6176c05a80b300c6027c30586db02a6101c136831106260de4236460b85661a94317425180c6017c4a28947080e13cc4a1409f8566032c2e985db013e0944350860b0db91a862ed80b50166018c35086db02a62e14136846d0de70c441bc46db952613dc4db46a180c6017c48884f7128d182e15980cb0bb602d4059806300be0dfc2368379062218941368159128911b653a84f314f1094603184070fb1034608183f300c6017c02e867f0d321bb412888690b4a219c403840110be09bc41582150b96176c2eb85d309ee09cc411883d02a2034435d86a106fe182c23686da8d43017403180b501662154198837884a31bb402e867f07e61bcc43983f5088a218c137882d0b96018402e8833042a017c40680b50166014c2ed85d309ee09cc4148843036e0344159860b10b60de4188825116861a94594460b856606dc029831306fe0944350860a8de71bb402e867f07e602d4059805f07f60fdc40588610b96176c2e984f704e6209c42081510d761b741bf833106f221622e5c56d0b921b3c28b85ca8ddb018c02e8849109e0fec42646998d3202941f980b703ce1212373c0a507e602dc242801f001e04e2366c00f0c961b0e2b885c88c630acc10a829b0c6202241ef85ff16862e6a34cc1030cfe15a455b466d956e19fa2e5c66911ce15322d2c06300c2280c4728a008917277c20389dc83571694031805d0fea06ac47d840711f906ae02e80630b4a1fd447f83f3020623f420288f300ba018c3fa805f119e23f40a984f502de238400f800f0c6e135c1e9848b0862235c0d585cb10f9) (ReplayFast.packedGroup 6 0xe28f8002814b062c264409f898e16dc1ac409d88ce0b2405f4089904a0eda043c0f1002600a431b83d6810b1a1c2ae400585e20d52001c003000901e623381d909c501d607f84c080e7035426f406b891e131a030c1d30261017e287802c80af17642d540538a4e223201fc1c901ae05aa01ec45f0b0500e62b485110836156a01ac5d70d85003600b83a307620bbc44e400b81e20c5c206400985160aa2003c0b7014a018402f83f3013e001c004800b006a0ffc01983f907fa248449f8951001a09cc4428929018600e424187c1084e255c28f826f123219e45ab889e8073017c0058007013e00d41ff83f307fa25441fc893f04f6145c55b8954806b017c02e810107e620341fd83f71016201413d866d0069006e2df854c801f130c0c8400b801e001c00583fd07fe006c0308a0d013e002428b8a97007214041be8061141a052c07580cb06ce0acc2f78b15161609bc09989e514fe09b410a8387025d00e600383fd07fe182c236401b813e002c0a5810100be017404e8085001f145c003860d00160ffc04f814b07fa03ac004810100c2017c02e88d90d7605bc0ed84f10cfa180c0de8a0d067e1b741398a4506ce17bc58a81330705002e04f8101006a001c00583f707f6017400d8861013e053408083f30072007c0078637114d00e602e810100c6017c35d816f096e18dc27b856c8037027c00581010036021401ac6370d55006e0a6810107e6018c02f805d02de12dc07784f301a2040425386b08017027c003810100be0174005801b02de00d41ef86b90cd21ac201ac00b00ba027c080805f003605bc34e8829001206dc030805d106603ac13988430566033c02b401b87e60174003801b10e60fd44318039013e040401a40398166017404f800901d6002c003801b10e61114039885b007202d43798009000e006c02e8873013e03ac0058445007201ac05980a5041a00f4107803f00a618240e185e906621b2a01fc06100ba20cc159803e80d70174035407380ba02cc0528039041a00f4030883300a60aec18981c10c1201ae069803f84e6210a01ec07300ea1fac0d2881c8073018402e883300a60e3c1c3884310b60acc06983130382182434e832f0d3d006e1f980b7014a0214244801b0bb2181a00dc3f3016e029404f800b010a120c213848900c2017441980eb001202cc106819900361fac01c803d0c2e18742fe8af9010e031c421859f10ee238c134889f105900f602e8061106602d40598133026e1bcc42d401b87e607a2005c05d0012001c04f80b3014a051c0a488290016218c1fa887300360214107401b8202129c03c400b80ba027c0a48829028e0184419800902020fcc05980a5003621cc01e820f07260e1c42d83130b920fcc030805f11de1b3c251800b0b5e16dc193403d87e6017404f8101029220a401ac0350c6e23ba01ac03f0b91006e042827b016e02cc052801a8013027c02e8009006a052c0a6884e806b001c02f805d10020ffc499401b8c4e1222004c34d00ba0024003801b0b96213a00dc3f3016e029442e86e7084e027c02e800907e600343f2803900be20040758085104206dc035836b0bfd003613d80b7014a10c424186390909002600480c90196030c00383fd07e6003451488a303d2267a006c0090186001c1fc83ff07e602dc052834d0b4e121445a843114ad002604f803300ca0d3400480c50bde2c542f8809f0066001c1ff810107e6018402f805d00a605b434e801b135a24cc4fa81dd0c5a06dc0758a6108960e7c006401b813e017c2f78b15000e0ff44d58931036e03ac09a400d801a093c3024009800e0fe41ff8a56800f00f40318009000e0fcc0b48085116d0026003803d013e0fcc05b80a500c6017c00f800f04e6002401a86811472101c51b813900c607a445280c30066109c00d85f100c9006e061806300be249403089ed0066006c2fe8087011209bc0cc819f139e25cc14c82a5142209b43468313145900d61f98009000e027c01e803300c6055c0a5803503d216941b385f10bc209bc2458215045d077600f800f08522aac32283d2806b055c0a5803307e6018c01a85a506ce17c42f0826f0916077445f84071181077610a829b045900d605b80a5003e003c09c8429084e052c065803300ca17bc2f88b150bfa09bc01a82b303ba08440f3839c83bb018c00e80870112067c33c8293052e07744b283e1139108460318053118622f40e1844c82af032c019806307e6017c4a2840702ae250c03285f10bee17f432681e9110208442138089053609bc48a421180be018c030891b056602dc052801f001e12141ea858f0a320b5414d891483d302dc10b41dd80c6017c48a89d701d604ca004c03d00c6001c0628008820f0b441c240c5837a021627a867e80f30cdc36040098012101c2028a8480132a1c2018a90800f001c03187c4800f00f4031805f018a01e40428007036e250c2038944800f00f404f815500c6018402f80071402250c51b80eb0621001e01e809f02aa032401980070011021603c803d0192027c019806300be02140038273020e24b2003c4e5000d0216062803d013e017c031894301d60554064803307b901e6062803d013e055406480b3014a018c030805f0036003c0cc81a1033601e45008943117e262c0db8095031e0a4c1a4808505460a7c4ee8a1d16de)))) (q (q (q (ReplayFast.packedGroup 6 0xb2052c41d0149074e0e98296803b00ac011801d002a0c5a309c48d027f170c09f84b48083010430b40498092192a2c2c48d0c25114e31b822b809e12820ddc50b0b0906e6195822a836b06d40dd81b91309000e2298002834322b43fb419f8342067c0cd8890834322240d0895a8d831b0443e46cb84ea0e6a360c8e1033a235a35dc8d102b2053c49946b98d7205640a789288d731ffc0a888428d6310fc09346ab889e0a420c9c1d106a2064a0e2c0f103891a9e05380bb09091a8600986a08d47074c0c746a180520f5234fc02b00520c04183431393e20c4c524469d80862b6a334c5670cd11a6644b82788d1b10742654689898e132c22f83a3020a0b52343c13f02e51a0608e830e8cff164c016810b061519f60918aec8cf716dc2d884b28cf3090c225466d88461312335c499096919561948aec88970ca4115442b80a20a6a1f1c42b0ca90e7e296825282fb112c1cf83e281db03b40da817c844f0a44113855a8cd314142ae465993ea0c4c527464d8a1616a2322c5b706a918ee49a88c510a118ce19f81728b5315ac2d445858aca1612224c0930891051e2bb81468b7b15cc31943db8ad220c21d7c5bd0ba60f6a006c3af00190f662ed83d885cb0b9416d80be8c73010c03843d3809e0f4a317c2f50615134626885ce829302340a4443d80f6020421e462d80fa0204265462b8282189e25a85e1096518960a083228b4f15b42d3461f863616e2190c13f0c2616dc190461d8b620e7218ec07d00fe02b405781650639185e06a80988be32c242f8461186c21c0a307c4c5099613540e980be8a5f0f3c29741c7838e0dd2306c02d030e0b52305c49707650dae2e1836a8b97092c2e54605836606bc08786048c13231c41088cd0fe1181e1e088948b0b16142ae41578b7e055a302c07d0059180603e807f06b106660cc82908bd30dd40d7429b810217a214cc4e3007a0a5e0ec8354852b0a5450a88ab0532274a14ac297052a0a6c450429791320a5c4e64189822a083a04fc189013d17fe5d284c88bfb0afc161855c8bf70afc1484385814e0e122fbc2f1061503e60e780f9028917be0e883748bd30e8c01645e5875e0d8a2f0c463054d0e0e1b083828b9b106421b4185830a131a2e5caa70b26172a29ac5c10ada16e2278c4f10a69172e087830a8b5f0d843b045ab8742164a2d3c5c302ad16962b0858905211656087802c8b270bcc17a802c8a5f0f04297456d85f215b22c1c0bb054d15b617d802c8a5f048c29745358ef60da43b7438f828a12da0dfc715071e1e8202dca6514c227d45278a5b109e29a44bf82bd0a3e06fc02d452f90320c34179802c8a2f048c18744f9953a00b408884a289e70454187437f949e28ac1bf89ac89e30d941b08766887f03d407b85b886db0d8409b413583fa02fc046886c813f1274263401f8a0a15ac145855d003e04d40c5809f06ae0b3c0ec8164826b04d42b5828b012608fc156401f8a0a15ac145855d0ac2118404084f1003e16c415984f3026a0acc14585050ad615842ae846109e2024c404829f055a2af429a8519091210fa09ac28b0a0a15ac2b0855d08c204d41b1410586da0412279c4f10316027c1ab88d3006d0ace2b58ab2803f02041ac83530306062c1b680bf003e0d8c159838d101113c604682e5055513be135830886830d0406244e58742137e25a8181095d07c60f881a306b5133e1db84b4885f10bc28044c38152029c1bc44c1866e1802245c429061111be24b83b107650cce19980c488db098c191444d915a1732223c36503ba188a222c5bf0b72017e286805e88870ef42524435828a0e72219c18b0bca13841ad4429846609040164427892e14341164425892e19aa206c7b30d050f861a087c287bf13bc2e743dd85a222c21edc3350b890f361688595070e0e021cec4b3096a118c271438f89761e521c3c5eb0cc50e1605d848286fb0bc4577436b892e16e21b3c04b03610d6e1ac865906a90d362e3839a86930cfc0ba40d7835a06c406b809886870efc28d432f876e2ac2196c53f0bb90c9e03d8081014602c43e4431d80fa006416a4317856a0d4a188c1cb03590b561aa835700fe0ad2169c07d00fe0d5a162c0a3015a083c3e342b585fa0bfc01642b38ae61722158c2d10b2505b6246816c845f151c11742a58b82143c2dc4095808e036404a429f8ade17ea13ec3c904fd09ee2da835284db123c250864504d30e8c127c04f07a908be29f875a845b16fc2dc421985ee16f42dc421786f20d4a0b0c19102c20d5a10ac5c10645015e1748056842316fc3e6420d8092025a0f4c0db012d077618e869a838708fc1544135874604d20b0c19102c1022604484b68383020454e84a109460e8c088802c837b02ec1bc41b7879212820d2c0070dc50666013837482df125c016412f85be04ba0b6c5bb095d05ae2dd85b882d300b417f8157893216e20a6c27101cd052e344884e82930b941574147879a04e6124851a826f15ec2e64135847e146a099c2df072904be11f82ae82030b8415740ff8482133a07dc1bf056103be07880fa80b7033402d40098ad6002201ec1d30079003e0e9800e81d70b3429740d386ca173a068c0f90849033e19b863a81970bc41a940c78ace187a03ac1d300e903162e983f08187045419640b786861f0a05ac2c506b502ce29c8549054d) (ReplayFast.packedGroup 6 0x17d600385f4831f001c0c74169800e05a218bc007062d0b9600382e48cef001c3444615800e19fa306c0070c190a6e003829a8c0b001c30245cb800e172a082c007020913e600384f88b27001c2c9452f800e14ba2b6c0070ad904d600381348853001c21442b5800e0ad216ac00705a9070600381c08aa3001c5c3447d800e19da1ecc00707b107f600381fc81ff001c07f40e9800e03a21a8c007155102fe00380be805b001c016418d800e2a72049c57701260ab2045c5510b9100de003868d031a185420e856506a21fdc2af803708fa022c21d427b851609ec1bc466d8ab20d620c9c33b159d00ee01d83510d1900ee2b4841d0e16157c285803a814b185405285b3083a1c2c0c984c88be3001c2f8866d0059210e2dc82d7800e0b5a245c10b070f001c2454107820e0e1c15848418ad617220e3c1c7036520fe1de84a08b2b001c08f8594907b2bbc2a64837848e0aba0d2c123034a177a41ac56b0ab920ce411830c9063159c2e446ef824612921b1c4bd06c506962db84a4800f069400386ee834b15142a181a48f97024c3e546598cb224ca417c5b70db520b609184a50b6e0c2a36fc24304f1001e2a1854b000e1b7a189c313126d20ae0fd885690530a3c1ac4367809e0d9a32dc11d0cb6208e2db84a28dbb098c36e481f8ab6158416486aa86ef10fc24f876c86d702b43208376852f0dac14b481d8556171c28045f1893a126c01640ed86f211842d4403381da17c401948178ad6144c144855c813b01fc04e4723814e02ec244464b8e462b1202ec05d0086192a407c5f715da0dca30fc373056a0d6a0aac56d0c3d01960ea8144806700cc064815500c92036138830e8eef039424441dd8b6e124424984290bbd01d60ee813680c301d403084a28bdb0a9c25c435f86be17b43bb4585891a1284309858507421782405c48d0c6e184c36783a1094120262b6802d0a26212a403caab0ab51ee623083628e4b13743dc432186ee0c82391c5e107cd179655d85e509690d86391836106d21c92402caad0ef3123455884a08eef0d7c1a74703892a131424a85e308d212c237ac17f04be0b3433446db8b6212d2367c10d023600b220cc4190de9167e072859e8d3b176c36d445586761c0a1f1c15d0d39066e22a83e281db066c0764011804a00422d2c48d08a5065e0e7819681b7036c367400d8b86003214cc45f05310c762b285a481df004c077401180220c72152c2f905491db60268aea880b0d14062419986a2029c05485ef033203cc3bc43f7880a1db41ff83fb07ee2182202c777100a10142008866900b2a14203885e8eef1ddc543406780ce29620ebc1d707e118660f180d28be7176c2f98618900318dc246832f09411dde3bb8a90838715d416f81c2829f053c422459f88b6167a307c5bf096916463078421017e0616270818487b7107430b849d0252013c02383da89f715842ad82c90b191036206859080ef01dc5a4432f89f60cbc27f47ff896a03c426f47fd851e08a23fdc27905970b2c12f47f9861216c42e241d7891a18dc250804f07aa00a41d383a1095e12d40eb815f028a002c42542538ace094a3fbc2d7005d1a56173839a8b571a54329834e80c7018c2d54015802a009c09447f5835e011c0d6416f81ee05ba3f9c4db09fa115c25b45d18ba20fc23f8c5f5048e0e223f7c0f3032107a602381e8812f011c04b47ed8bae195a3f5c5930b711f9e2b082ad08c2220a3f2c02b05220b2401c47e3867613ca2c4c56b05160ab2034c58900d11f862c9830c8fb30f2c25247cd8896013432a47cb8aee0aba194c2ef08960ca45a983968f9300a400b81268d17020422f868a8f8f171c1cb46198bb618623bbc76d080621a235dc6bb0eed1f1617a810f0c7d0e262ba851a86f315ac145856086370c6c1c483788e1710740bd4245848a049418646118c220d941b4870a8f831634230856089db15a427645978b32165a3dfc5870729094e282851a80a7149c12980530a9a0eb42b3851a8ce3146413c45298a5216322cfc59f0911149618386708a4314942904779811a06ca3b6c76d10c60ff4545476d87ea0fe443947658eca1db41b487788ecb0d941b087648eef26b44108153121d1dae3b583690eed1ee60a1883e825b04b4156476386b207441a946118c221c122ffc36106ca1d8a0c7c4e30bfe02fa07ec0fd031d1ece07086388b5f0d942d746d5891a08b2347c1230da9180e301868e8f43045436a47678ae61d9a3bdc07b00fe1f2a3b3c3c9087904be2ba812e834301fc30085b503761b1a096c01100461d9a069c1a101a5006635e801900f600940108011004604a4302812c8edf01ec03f8ba08ecf0b8c1264761878a09fa2ffc0b1015a020403e85fe8e2b01ec03f85c705591b06040807f110d053e4d1814f125504ee03f807d027511ae23586c08d8f02c4057808100fe1b1a320c07f00fa1902381c23d09e51a961e486a50b791bd6014849b0d47132c35184c485ff1414014828b05fe16a4018835908c206341b146f380fe020401841398aea0f3c09c46ed8516002406cc2ad01b2025a374c509047216f2226c361089a0e0a373c2cf0ab91b8e23083c281bb037402246dd8a62153236dc1ff09fd1b3e218851c8d9b097c13c434983ee0d22325c43f0059185e265806109890a1e14383588b4f011c04d42978b4e)) (q (ReplayFast.packedGroup 6 0x1e61b8848100f20134182823302de111408583f880f30cdc13c85370a5a0f441fb879880cb059c19b825f019e1534187824106e208cc2f9826306160bd42da85b10bee0c3c246865b094e10ac07e80650f8e207a032c59305ea019403c425f8cb6059c19b865705e60c1413c87b504130b2c104825e8f6b059c32b812506e2164c2d88113091a196c3b34657822604941b88aef10ae153202fc5bf00be14c2317c88700c5140e0dd845c89ff0edc317814482cf176432b40e58a0213fc072816708b21212201ca7f080629c21fcc5bf15b21ffa1fac50307ea0fe42018a748a0729bc42983fd14d511ae2858872847708ec2818872833f11ac3ef83f9033e1ed442a819d11a921ce0ab8693005921c622e888d018d216643f84fa90ab237c1fc88e08b4302ec2bf40798b620f4c1f680790c2d037606e85a08f2f112c567837a8d1f1a3c09188708f1f197c1e84349822a0d2238bc79b0f1e11d43cb43f590aa0fd442c470f910e02041d184768357040c0d5447188e21c5c239870e8e27019c3cc420984120e5223bc59310e511c623884770e25226e040841b049519fe1e8814a89db1204391859f0cfe13b21cbc5d50a760e5a44cc253053600c2427c3d1053605ea0e3c48508b619fc05881c687cb0f945b841ab94b606ac42748958f821572164c2c90521224e2ae855f01020b5a2d0cad5061d0c962d08ab90649211e18482f3072d15ce2b983948ff700a400b81288d0b03041874209815208222b9c8330e461a142444209817208221dfc573077e191a22bc4570eed0e5e3fd83968c0701140388125061d11e62ed860280cf019c4238479109921c61de88708927124c25084a3077a044c444c725070d040e081884d07f62122081c3ff020521f624980cf0c7e128243ac3c90901143e24083f68a1b16d4286850f10e71a54185479f88e21e7a423c8f107ea211a419c0bd16751f86184830b009a2b0231fc51910020c222b6c8a9048e0d0e444830e861b17d42b6884a83fb07f43fa42ab848e15dc18682ab0b6a0d0a155c2470fb60c343f085b5028d04b62b8807f00f604b415541938486064a303c0a3015e0bb2122c7db048e091431f8607079e164a11bc4a710ea08dc41948718e4a0c2a2e6c3bf0b99218628186d48ecf0fb426f46a5824204442fa45bd8d4a16f409081110ece17d220ac415053621c21c4c537047e15d42a283888fcf16c443d47d98b6221ec1f485928ddf16fc24688728d330b8c2b883888a1305fc13c41dd83ba1bba0d2c24303490e2615482af02fe1a6218bc5bd0ece1424352424590320c5c1c485b504891c962db87d889170bc4245452f8a062182116c64104590696297868f03491bb6347887c898b1c9426244438922110a346c7e70ab919de3168676801b00a400641d78b76075a029c46500a5164624a8590857b15ac3764003857a000a18bc7db0d190b4e16983168b97172c43c4889809e0302297c68f0a5d127e2bb80910201085e3b1821687a716fc2da88890b250c1e2dc8307093e0f4a448c8750941222e32082f10bee044c42b436b815e0daa444c3ed0a61170617785c10656096c1918141084a10a2443c241009e0c3a442c69508520c3a441c3ed10f51f6617986950fb2164a125c33b0b26092a249c3370b6e124c440c491070d21d61e383bb0d2a0634251424b8c2a009c1c341a582460694252824b10e9122e19d848b0bed0ce612083388ca3176c32841eb9256054c42241d1877609fa0c1c1d103d5032e00280cb03060a3405f403392ee292c4228a51134623b425f803290fb048c416830b078e0eec2c9459590f20904119859490f716dc17a84de90f30c24187811f0b2516562ca8593061521de0ec81d5096d083610682a890eb08ec0c6485d878200b23f1c2430fc520061e082f30d29131626e880081fb123426284cb10ba138407e48738c6e1a741f687fe90db0f0427c486b887e04a2434c2430371219e2ba8ab281d30e6427f80e90a0120de2ba88368a13141c284869490cb02a405e84868e4b1234392462b8b8618aa106c20d0555218e1e785f490c3141c3254711850210e237dc6f70e22020c37d485f889e0aa230bc48d0971061624a8184844f089c2af448f891e185a42ec48f0b711ede229802c8eeb011c1574695824a1a521e5c3cb094612841de86ce879712440c686cf0796129a3b4c50f0b66143436784a28d3b16941ea827e8d2b044c016422d866e17dc1788adf04660904285816f04591a4e24b84448c07081434a45cf81e604a22d5c50b0da910ce178843289a30da426881790b55077634781dc896312dc25883ed08b90d3e1b48aa10d26173c266834f02ee01aa2f9c3370fa907fe2ed87b683f30b44301419783fe1afc2f9869c82e304540fc81ad032e05c22d7c5af0ed216bc1b4877490af1234222434b81520d2a405c2d905c202fa404c0ab0176081a0e3c2d70ac506c60e381b08fef048c2fb43778d3e0f52188c1d10621001e0038376813b001c04e4297800e0a5a3f8c00710151fae00388088edb001c3b641dd800e0772367c0070d9d055600381548c3f001c30f4591800e16422f9c0070be51f8600387e08d1b001c3f8468b800e1a2a0b7c00702dd017e003805e888b001c2224689800e1faa034c00700d119fe0038b1c8a4b001c292442b800e10aa29ac0070a69) (ReplayFast.packedGroup 6 0x16d42d885b7159e07d41d483ed103e07fe2a685c707e107d63f3830883b7108c247405d8b6a10642c9405780ae008c2a5865b0a8a1e8a02cc2911129015e19b805d0616016432a83710482015a0e8c271082506663638296832f14444498acb0b19047e288856280bb0164121802300ba033e2a587a28187108426a405d80b20dc4119805c80d3090c3d1405d866e008c08981d111090166011854b066e008c1b88545061e016409287a280b30c2422580578fb2008a022c04500e2010c1874023866e008a029c56b055d008e011805304e2112a029c05700a6008c02c827109e501661b88595002e00a402b8023112e037403880a9014e0b9c1cd83950b8e0dec0d7822d0316066416b889480af13040118ad51019014e029802306e22bbc12180cf06a216c42da82f315aa017402b815d096a18bc28d85c70d95015e56a804310d601c41e082e7069a146a029c02304e21f0c1b8830900460c3c021859315aa2b3c13382750a9a0f4c1ca83ed059e21dc1bd4023866e014c0cb80690a7e0cdc02980570caa01a408785c30cfa0bbc3e680590186008c01280a3016214e4447829f09060fdc37040c380d2151c02b85c300d21764194835d00a6015c06183370cfa06fc3e682ef0b86016403486550b2a130424b82b903b602240f384cd07ee0f7c3c8406980ae19e402b8053066e19f417787cd089601a43e185c300b2028c0588489004a1b941fb85c304c612a4191406980ae1f341778053066e195408787c30129015e0298337032e014c19b805700f201a412387c511521f6c1a884f3061221e41d085b109bd01e62ec86c280d30dc402b805308aa015c02983370b2a08f432e82df005600a424b85b100f1015e02b853f00ae0df41b88053066e015c2e5802b06a201a40fb80ff023e090c37a8278823f014c19b805706e207dc0f784ff03f60b7457780bf0b6219ec231887a80d30dc4029833700ae172c00b802906a201a41ca839b0ae6171c08f81b3062206b41bd85ef0152173404c411f8056045407f82cb0dbd01a602b80cf06e2014c19b80570b9600ac2fd8507002e00a403440ff805216fc3b340698ace226433485fd060a08ec3e0405780ae151c19b805300d2015c2ec839b03ee0dc43cc80ff061616dc2d882f50cbe06fc26f862f03ce052a07fc33700a617641cd81f7024606fc14f81e70cfd015e029833700ae0c2c08f810f06120dc404a85bb01fe125c072c5110b7102562a686930b29015e029834905ea16c42db837100a60cdc2ca87c300ad01e61cb827909be14b42a6406984d60ba419b805306120dc42798879061e043c3e185b10b6e015e12f84de80a7015c22585c3066e0bbc029806908da07fc22585c305de03140a087e1091a09fc425821d0a4a1454378406980ae170c02985db00d20e2c194406980ae014c2ed833700d21a1c2e182ef08961f84130832280d309fc072842f0b91015e19b805304b207fc2ed839b03ea081403c8371064a1594034805680f301e402985db066e0dc412c81ff073607d427f8095061616dc2d882f5096a0cdc06282430852097e1f6854c812b014c12c837100f2013419b81ff0bb60e6c0fa84ff018a090c119816f0a9a16fc04a425984d601e20b3c27f07421a7203cc053066e01e41b883090b6216dc18785db0736211c1db809584b212d203cc07905ba014c19b83090f2e13740ea867a80f30b7419b830f0612014c23c83710b6216dc2ed8399076e07d425a80bf07de0fac032c5e10cf5014e19b87c300a500c620d803080a7014c14f806500f221a42a6406580ca01e603c829f00a501e604a807906e2059c19b83ed04be0c3c18582f50851097e0b38095066e0966104804d060a08cc2918872841314b413c409582ce014c19b845706e20254187830b05460bd43178439075210a204ac05304be059c1b8820908ba0b7416f809504b2090c120845108721c8c314425988ba0cdc18482590c5e1c42104c16707de1ddc0b383ef066e0b7417382df017e0254277822d00a6059c1f685bf066e16dc2da862f0d5610e429383f90ce9059e029829f06e2059c029883d0b6e16c417a84df0672092c1048259866e0efc2a641678a72097c029833702ce08cc1208259061616d42c9822d047a10ae3f28419883605ea12cc5bf060a05bc222810b0ffd059e29b822d0f3216fc19b830f061216dc2da82f505e6133c26f8119049612bc20c8ab502ce0b7c2fd884f00cd059e13c839504b2059a12fc053066e0dc4249416783b20dea029c3370f86014c0b388690a9a0196434844b0de21702029c3370f86019416e82e700a610ac12f826b06e20cdc18783090b6e16c417984e1023218541f580bf027a07cc31944e18182005c253c5e1054e1684259442b80a6019416f82dd06e2059c19b826b0a9a2b3c187830906a216c417a82f30d56137c08c889884bf014c0b3833706e221f42a6405380ca059c19b825f06e20fb416e82e707de02fc11685bf05be09ac2918053061216dc355808507f31384381425f82ce097c24083370a6e0f44389425f86e20cdc28686d50b7e196c43d406582ce019403cc079019e153203cc0790413090c2a6407986e20cdc18482790b6e16c4179854d059608243e383950232092c32383a1099d01961b8806502ce120419b8079061e0c2c067824107a21e642c983ed00cd))) (q (q (ReplayFast.packedGroup 6 0x904348406980d2005429d85470fa216ec2e380ef020608cc120861500fe008405781970d8d040e1878309021604642da82f30d8e00b2077c02b0052005c288849700b2040c40f80b9017a0ea4593406981de01a4094416d8ad205ec164855a829714fc3d1412986120bcc2da85b10b6e00541878119021603bc07b87a282071a8c0408423049503f63ce871681ef094c2b3829b103d03be00a80cf823a040a032c1eb149d00be0f081df0f0d005601780150a8a033a017c015005e08cc12080df0c82019206fc18d1121019600a802f048608cc02b8271091a224405180ad02c6081c35d86b6805f005402b8309103216dc2d882f300ca00bc2508891014602b438a82070a02102426f409b8e32078c386406586120bcc2db801500ae00bc2508891014602b4057820708fe14f4208822c805f2b3c00a8309061e04942d885b70fb202b40b186bd0739005600a804500da00bc00a804500da028c1388309103216dc2d8809b094100be1388684803303bc0a24015805e031400a82f10bee018c56782410c8200bc02b801902521fec079835b06aa074c0e581c909f9006601787ed002a17dc3208acf046609040c68695107e090c377854c802b005402b80ad0146081c1b980fd0032058c03e86bb0c221abc35487bd0d65005601780df002a08f42b6814b0f4500560178015061616c403285d30b89019600a830f061609042c9823301be05b412180f6802b037c3fd819f04860c2429f85b70b6214dc00a80650ffd067e01780c5033d072633d8ac5096e0e1c0ab8280833f037c3d1414f839213fa0a5c5d30ff1037e06f810390460c2a06fc02f00ae044c092819f0942052c31f83d50742053c1db80df06e60314402879909e2040c0ddca7f10b60ff453b414f8226067c250863f029d067e2db8880829f044c01780c504fe052c073857f0302131427e85d70d4d052e1de8888805f015c105802f014619041b5804501fa00640b180b1015a082c271814b029e18ec36486d30dad052e35686b50d5e1aa426886b281fb058c03d807d0c12184439386a881ef03042a640df84da123a060c5b11105005600a80570fc215fc2d8830510f6029c05c80fd041208b204dc4e50b25021613886ba80a716dc40084a0805f015c017865d047a1f542b585b70b620bd41788043010a014c06083430ada005c02382ad055e0a1417080df0f26082c35d861106e616c42db809b00ca137a04dc53b09da06fc04d40df8afe1ffc05d8723054e14ec0df814b0f31026e201885a810b08f429c869880a700bc32e85b705e61f5409284770b6216d42b580328087011444b80df00a500ce3ff83a907d60fb427d402f805e151c042402f8086090404d805d061600bc09480f3005215a402b80330a7603dc0cf835481ef14ec120812901ee00a40dd85bb0ffd017617885930fca017204dc0850a8e026a07fc5af149d026e0218241005e021407f853b0466015c2dd83f10136171c2c9802d0616126407981db03761ffa07fc7e101fe16c42e385c483b70d6c05d81d30bd906ee153888d08ba02f4113409b84861e4c02b8241005204a440785f70136090c13884810416182430884710df622e2042c043048200bc019856501fe06fc1198057041605b42c9802d061611ac0798085033f187c2c18876810b09c435d826b04c602120b6c0290a2204a418585f70b6206541d4887a81ff1f842db85b10b6a0bc42c9887b0752207a019c04304860904119854d0066164c2354033892e03fc2a6402f808609c40198043005e151c2fb805705e2018c121820b01cf1aec38d402f806617440218233048211dc288824300ae082c3cc802f032a1c3c20d809b046614440ca83a90836015c12185d10f3215940148241031a05b405482eb0522039c2cd889282db0dcc35d861102d906562b2831d0ab505b628883b307ea107c241402f8a2200a40a280b9014e02ec1488419005e140c241870f07ed02161bf86590e0900ce02b80430466090423b8511031a090c01982f11116021207ec0b9014e0bb2031c0f90b020d52019c4770052082c0dd830b088616c404d803301fa018c30480450152029c0558291040903f6288842301f9018e30883730416065439386f6806711dc221809b09020c2c014818d028a03e40c080a70c0600cc03184a480670dcc105816d0f32067c14d87650065067e1b9819f06c20fd20ddc4770a220634182846b010b16e42dd854c80870c3c1848acf01ea16dc2d882f303b60214060804309be138410485fb037502160ed834304a60c3c0608043002e015c567837306120bcc2da85b10b6e03d41058085014e02ac0a2839d07b612040fa82a70476184412c423b89020dcc11d41f580ae094c567837304161aec308853b048d02161298373041602141ed848103ea1aec30882470a7608b405e82a704b30fd43c9424789021e640df847114fd08ee03385af029d08b617686cc83eb03e40c085e2810b10d405c80bb05220bb4042852904f1076e184830f03b6200412941db86120c3c56782f30d2a076c2da85b10b6e07d42b2881f083e106c18485b70b6a16c45678565103e2aec18780f50ba21e6411d80a7045908ee0a284e30c2d08b618482f30b6e16d42d88acf0aca207c38786030906019a102c4e30b6a16c430b83a907da16342b141f5861e0c2417986950612) (ReplayFast.packedGroup 6 0xe40218595159601f403d81630d8e06bc2d985ad099e0a9c27886b7081e0192021c057002a005c185810f0612090411986650cba006401284970a2200cc02183f307d20114278804903a20e8c00a8019002e197418486650616043c02482410486015c1b9803904d609c4131805d0ab6171c1978501030206a40d180650e0e017c141405d822a026402e84b700ca137404e870706ea000402fc977062605f4337867315a617e42be83e510050126024805d096e137427a85e880bb03e40a781ae8087005400b830904820c2c087802504860252019c4d70be1005e00a80390b6a1b1c2ca80170b6216dc00c804300ba13cc1878015003216dc2d880c5007216d43638595002e1f642a6856700650176182823d05ea06c402e80d70132029c1ba4045877215a420d847b086d00e600a80390c820bc456785f70b2a090408786928073005401c830b021e0c2412082330a6e16fc00c865f018a14f404a807f004a01ec04080a3015a02bc058860507ae011429386c0808b03143cc8271099e16cc36e808f0ad2071c0334039802a00642df85b70072010e31683b509ae16541d484ae8073006400a81710032031400a865f01821bac2ca401980320bc400a86410b2a19942fb80630a2200e402185650ab6011414c83a9096d01160c5849b0846132a021c019002a0bc432085950a2201140214059817a06f2022c49702d5010e00c8acf0486190417880150cca08cc12085f70b2a144413888730a9a015c03183e9086612dc0e98ad7041e039a01cc0390a9600e400c82f100ae152429e85dd008a022c1a94039802a006401c854705e217dc32080570a76045402283550196010c0d3845b082e139a022c3c3059e06f2021c01500321fdc01c8547159e090c1e8853b022a19042ca82f10a220d4c065855708ca182a01cc01500320bc43fb8acf048619042ca805704e2165c2a685dd0a4e148427383a50a1e1e5200cc01500ae052c00a804300b2015c00c8017005200ac01c856501ee224c211804480b314e40754045852202a405c809900b1010e02180190071010e02183e9002a0064021806d07da0eb406381ff0ab5010e00c85110086156c2e383f100321444021855b0ad6047c05a8015018e011437687a280b30dd403440458a9a005c014802500bd010e28880dd0a760e8c0a2802b002a152c07f827109e61fe402280430b8e02a402c40ff89020054416812881bb00541d181450232037407f84f281bb005400c80dd02320e8c0a2854d002e00940e887d90611046620f84230052066c24380a701c617a206ec3a30a2214f424085370f3216fc298826707ed006602b8015003201b406e81190b2a0e840bd40dd802a015c06e814b8b2a04663d082c481bb005400c83a1105a03742a3814a81d708f422a85490d31037600c802b01d6005408c854b075a005c036846500ae0fb408a858d157a13ec05c85c70ad61f442dd8099008a083c15c80dd04f1046600c83a10232051612182528233006429383e90a9901b604083a90b29006600c811900da006400a81450a8605ec443868f02da152c1eb416d805600a41d383b902da08f420a859f0f9505ee2b4843d089216540bac5110855051602b80190bba139a036c06d003104662b785990b9101b600a808108361652034c1af031206c200cc0690a8e01a42a580690a8600543c780690a7600640368014822b02a4055858c80db01b4184830b0466090408780ef0d8e04642ca40ef85ae15542a780af032d01b62db85b500d901a600a80690fc619942db8ae70f4501b61d986c70b2901a60778057002a0dcc034806c81ef14440ca40698cbe15242cd853f037e0f443cc83f701fe011418783090152029c08785b70b621aac0a2806881cb0b0c17640dd860a06ca036c06d0a8a028600a806f8cbe1e8a036c057002a197c00c81bf090203740378271008a0c3c18480a3015201b408785b70b6216d41798595052203dc42783b280df015c1b984f10375006600a808108c2165401480170032115408a806f0a8e14ec2c680b908460dd406b406f802a006427981150fc602042ca83a308c203fc037854901c901be24180a100de05d200cc01901df1f9c32e40198aa6005404085950fce0ec41848243074603bc2df80190b3603fe0e8879904e20fda00cc4610b1a02e42118019169a12da077c3a302310396432853d0b1901a6034859b090103761b980fe80d3015c1fb889701ba09d4133827106fe196414a8734802b01a4320801501de122c0c98ae501ca16ec3d140e58c8217dc015816f05e20392007c02907ce12dc30581d3001e0d6a094c3f70f2504662dd846e80d3005407780690cba16dc2d885b5023214fc29b85750fb622a412583a30742031c09484fa823300540778069033e15dc3bd824b0cba08f408c86810b62151c2a585b50b6e226c20c8039050a14ec0bd84fb08a204a20cfc1190a9600540778069047a15ac06c865d0b6216d434081190ef6092c29d817f050a151c1e8817b0ab6108c20f819f00e609d4157419f84f20b842a8813d0bc905ee2da85b70aae0c642c6412988ce12ba06cc0d90551046600a8069047a1a043d1410b80e61422067c4d70e0501a600a80ef00d2090c1878309021616dc2d885b505e603da034c069018a033a081c77d0f621e241b687ae819f005406787a281df)) (q (ReplayFast.packedGroup 6 0x19ac01c8463073d04e65488a990a3e283209bc91f0a3e250a028c48d0ffd00ee028803a8207000c3ad40e78a0a20d407381150205047e001834681ff000c08f408b8a8209fc04580fe805f174c01740e5866a039203ac5bf00e9022e1e2808a81d303a41cd405d8ad60172019c6d90065005e2858016825f000c3a441298eae150c3ac402f8baa00ba092c69f049d047e37f85430e010466001874a822f293c52483ff1089044e283851a821f02843db40d987960362025c23f0095042e27889a2812f10b404b4109811213f2023c0030ea100fe02381a9007e008c56e4107897a21fa082c0030e9d00c600f8030820717f410640c581420d5406282d4817b000c3ae40b9859a05fc44a40b583f602fa034c537038604bc16f823f00d2042a01bc1d908f900c62828147006e0a2c2d4837900620b4c15a86e30c4202f43b180b903da02d202fc53b0bc1012e2ba8505003e0a2c129805f0e16012a07fc48d0b7609fc25183c1094e1ffa07ec249047200b207bc851097e204a079c6210b6a0de2077c45b0b1903b62b380e681d716cc09c818c8197087406540dd8b860372073c5051129037e06f8584811f218c04740e5875e02c405780ad010201f45d2813b0641037e24682a50fe1037617d862481b31f2422140d782420d9c25240d3822a0392066c0fd0f5a1e7c3cd40cb889e0362026c04d049903162db8452802b00542ad40c3883600b2060c187021206b201bc41d06f209ec2d98036817b0a2c2d180ed0c9e041205cc28b0c9a162c10b40a585fa029205ac50b0a6902a60708484814b144c3fe40a1892220fa01dc0030c6900de01b803b0149018e2b58062813715ec3e9409590b2202426d84fd08b6201a047c5b30d4a1292045c48d078218ac042c3cf07820c3203ac873005a16dc1f684b880df18dc2d2848d0f9218ac093406d8ace2aca034c1c305be0e240fb87bf022d019e09c886c80c706140a480c30b220b9414282a880bf0a2c346404b857a012c2c4405d85121a3202bc5b30ab5003e3d5872d03c61e22001c00306560bbc007825b0b7e0c7c02b836b001e0bbc195825b042a10940a0838680930a2406c4039805a05bc07884b2801f00e4001800f0092090411982ef00ae170c0cc8323063e14440a0836b0851012613180398372000a00ac46709f5003e1958003800614fc00a800f067a01ba007c015067a1dc40248039002a003c19e877d0e5a077c1af80d302ee05e426685e30f51012600a833b067a1c6a01cc057002a0cf43c4402f8bfe1daa00cc02f00920794395400f800614fc007865f00b9003e00785970005003e00c8057002a0cec001854904de1fb42b2863d05e201a432080391032049444982d7051e156c34a83a90536003a024c70d005e1ca201cc0690ff6192c2ad845d096e074c01e835a803314e4001400986b621dc1aa40038032015c00a833d06760024001871d0f1a1dcc3bf803903be019a021c5050452226201cc383089a19842bc865304a219a2001c057002a0cf400484f106e600642a28537028a14142b3805f048609dc13282730676012403181a5079e0f041e48043048a000c01c4063809213c41b985050ace017c031806d106e1f1432480c709f602ec233838e80db1cf4001c2d1079a0e044f5883b145a198c06683fd0bd6000c1584063809213c41b985050ace018c41b8649018e13ec08a80bb1012147415585c90afe1fcc2ee406380720b443e740398e821c7c2bd8038809313c43c0878b0af604dc34b85eb0fa60122021c05f0226010c2e485dd096e033c26d8858801300640a285050486015c00a833d06760bc431e806d00121c743c6877300c6019e39781a50f4d018e02781df088e15e4063829b02261e9a004c057002a0cf419d80190a6e0514121863d0a0a0bc4036806904ee09cc031806700120b4415881070d062a8431186b90e11002602b8015067a006429b81450012090c31e850505e201b42a2806300ce1ce43a087370c621a5c2f587d30e760c5c39e4067809e15e42bd80c70536044c3d2406380ae005419e833b003214dc0a2854504861414178806d0de61e043c5857b00c606943c240638c7a013c178806306ba0d54079885d0b9d018e206847300931e0c18b87848073012438480390e6d01261b2863100ea1a5c0ef85eb05621bf201cc1df020d0066033804900ae005419e806300ba00e42b5877b047a206400c40398f62040c3be873f0f1207e434d4019846e0c0c092803905ae205c144801880c7012432082f100c601740ee85df07760f1c11984f880130bc402b823d0516002416c821680db1ff41478255042d01a607c835b03aa0d52031c2f10c82012400a833b067a015c13782650c7a018c3d18819024a0b5c3fe869500d20fa4007406987761a52033c53d0093005419e80490a99017e22e861b0ab5017600a833d0f45012600a833d009218dc3d14049802a0cf418185ab0f45011604d86f8808703e40b1857f030201ac16b80bb10b100e609280de802f144c00b40198f820954114401785ae03bc03f8892802b006406280150486028200ac0150032005c2eb87310a2e151c3d14017802e2b3c1218015003200e42a5805705e217dc332806303e2021438d4039802e2b3c01c8019048603142a640178032031402b8015002e0c2c08783090482090c119866506e6) (q (ReplayFast.packedGroup 6 0x1c624e8028805712540144013809e004a012c0250055012e05b80e4806b176c074400d806a003200dc75b0a7e1d7c29b804b0aea163c00d404b8ea2001c03c812900ea1d3409580710ebe11d402585750b921d1401087610e860124240834f06d21a0c04d87d7017a0e344198af104fe16fc10680370d3e1c0a03cc57515660022025c0290ea2012c09488670096002409440758d8a1d4437480eb036d012e025874300421d42025c04b000e1d42025c721009613443a2404b8096040a00ec01d0f7501c629f8102805700ac06c406f813e00a2035c2f70b7101a6264802880cf01ac014406387ee104c024405d8976012202cc473009100a602c8003005101660018754803f0cfc034401b801e007c00d404d8b8e075a024c12f0a860462022c2fd105100fe09b8952807b08d412a827880770f040894035892e0ea409f4031843a00ec02684a48053150c3a9401d8e9a1c84041873280370a2c01880e6802f0a2c2b5827b01e6060c2af400f80fe020405780b10da1002606e800704fe18dc2d280090aea09f41e0853f0a0a003c17f80f5021a055c0678094801f1bcc2ba80fd009200b2004c7ed001e020400480a10c86169431b827f0042123400b85bf0a1616ac02e843f02d21c94180401781ba1532007c02101ba001c00486430c6e003c00b84dd0fde1694050807b0c3e03143cc84db012209fc218857709e2153400d8769023e18e45278845080e293200dc5bf0b4a18dc246843f0d12202c0224017801209fc218863701ba123427e803f003612ca007c0090aee10ec55b80090aee10ec003864304fe03740108779010e003c03f80ad015e05840b1400f801215dc06e848d021e15342df821d0119002631b80dd0042123400783b704fe00e4307801d0c6e003c00380090415003e13f800f004218dc08f815f002e037424680390c1e15342b882e316a9007601a854c801f18dc00b800701ba0084246801d04fe1a8401c8269001e00d402c803d00521e6201ec3b5007a04ba02cc059098621dc242847d0582207201ec03d0d4e0644002875a807b06ac08484dd032200141ad83e30db500a61b984f11492045c52783fb00522932007c007001d007631b80dd003a26ac097803d134e0fec4d6403d935600e44d28401135900e61d0824e803b037400e8167134d007606e801d0c6e037401a89ad005220841ff879880531ecc0ae80e10fe6121200ec1e70901005e31b8017000e07a403980dd04fe093c1d0806e802f008408f8009823a1d6a003c48d094600a4246801d01ae2ba406e8021022200f403880090ad6210400b8075000e022c1c981af007208c415081c10ac100e600e8841004203745748029091a035c01e84a100e200242b58111002e01d4003808b07260c541b880630072019c2a640078042002406e8ae9003a00a4091848d01ae00f425080710ad6044400b807506e216fc03c869f000e018a045c0dd005201c42a6802100120374574801d0052123406b803d00ea09f40344079804212342df85ab00ba0c0203ac11f01fe0dcc2788a4f108a01940ac83b702010026038848d09420444014801d01ae2ba406e8021001220ac33b807505aa02742c0836f0d7e18743004075891a1284574811107820e8400d84de8013004404e83a109be16c40044071891a128406e8ae9003a035c01e8123022200a4010853f00f200d4096811f0e9601c404e80a10742137c0d585b1070a0d6a038c37309e2293c422840703ce2932022c021091a16fc36a83010436217a01ecad500e203540d7402984fe2ba431b8021091a16ec3ff83a102220f8432f801d01ae037408585d3058a00a404e876d089e024c0928533011500765748021091a01f407c8637024204440d3801d0b7609fc25a83a1021600b43b685c7011900ce35d80fe803b04d431b81a70ad6210400e85dd007a0e445aa401d8c6e044403e812105ae15ac09a812303462ba401080f904fe1fcc00e828b05120c0401680450066109c42c401d95d2008407c863703461fcc159811100fa048416b856b034e03742468ba10ac2224c2fe81c10962060c00e84dd018500f631b811100fa048416b88410ad604d40d38ae9004203e424685dd02662e842b082ad11260b6c01e87c10b7e087403a4133908204d42ee8637034600842c38132826b18dc091822e82570cb4475405d843a144c02e410b9546037447581d682030dcc08540dd8a9609fc1e28102807300ac2b58513051200e204ec02d056a0a1a046c44f0559004e009812680df06ac0974021891a000c01082f905f618dc2d2806f01020a6c01683a90c262272037c003004216d417c82fb0c6e169402282f70ad6170c246855b0ac201fc142802d04fe0e841dd813f1082209425a812708ce050c04e808d018604042b585b50ab6158404e829d00dd030e26b813480df119c17b806f174a0eac0a6406f8b3a1202022c56b008a158403f802d07961f241de8448808b020406140398aba1ee42b04021804218da014c02d058a049a010c5c30006212c2898511004e00842b582e3002e12341154021891a1dbc367884302420082013c48d0222004c25040218ad61dbc3e4876d0eea049a009c0130282170c010401980320112009c0130932050417d85c3000604ac335852b00dd0086205866a80270cc40a080dd0052004c01380210b86) (ReplayFast.packedGroup 6 0x4082854300061d44000c001020618dc13f85190a7e09f400380010016003c00280dd001a002424080cd0022047433d84cd0002003409487430e4218643a34009800e00040058005001a002433d84cd00061d0c399874707ba1d7a003c00501ba004c13f83c110c2001c3bc834b08b203bc03d8363018d001e003800101ba000c02c40078016001406e8001001a005407f811f000d00560008013001609fc00780090fd2047400e40138002002c2ee88308023047c10580191355002e00880ff067e000400880ff04fe0f0408d80dd0046003c0028013002a19ec4178463002e2b540398021056a01840054017800a004407f80150cf620bc231848d01ba09fc1e085b10c4e004c297810d023605cc0f98201078200840c7802d04ba005a00ac0dd000a004407f801304fe0f04297810d0236123400a817303e60804108801b003e008405f802d0ace17f401e401f88ce117c063401b84fe0f0406e848d10e2022200ac001000a037400880ff002603342408023001e0034039801f0039004e10186510fe602a40b94011813e000406e8023019a1204094805d0fb9003e00280dd00021234574853f0222048407f85bd0a0a159c007803b002601b42e48481019a00441c9827704ca14dc05e862710e216c425b8043002a155c09c803f02a2054c4134013800203fc06e800d023e0dcc278892b00ca293c56a81511345004624080cd000f24c4532815302a2213456a89aa800b0004003800f000e03c4006848d000a046c13f83c10de600b415a80a5051e084412a853f01d9001607880f90b02001409383cf04a5002e04d80cd00221c844be819d1355001e000800b04fe0f241e780130612006c005827f07920f3c0098309000e2ba4234853f001a058c07885f501ba123401280ab060e0844256811500ce041c0634025800214fc13f83c9079e002c0098309000e2ba42d3815d001a058c07885f5078200b406e8025045219c415f82ed07b2026c066801c804b0f3c006816301e20f04016821f04ae09540764007801a0edc07880f90afe049c0538006802700341db815f01a215fc0538003000e0712005c53f091a09fc1e483cf001a058c07883c1005a16c42fa80130afe2ba4013815d0016088411283b7004a00d429b867101a619a2013c5750195009600080dd04fe0f24066809b001a058c02983cf078203c42fa80130afe2ba42d3801c802f159c2fe8670802716c400683b7091a029c0e7813d013a001e0038838800318dc2a185bb001a152c000805104fe00e424684a1001a16ec00080510a96004c259857f017614ec2694013814200342dd800100a2152c02f4001880a151c29d80270526043408d848d15ce152c00185bb07c2003400b802504fe15dc3138327038a04f40ad815d021e0fc41098231089e127c15682a90446025c06d880b058211041698131011a00a425580130056000401889951306258c4cb84e9005d00c602a84bf13862a0c5128a0f036a032415d8076805703dc43740138056004c40a881b102213ac017401380aa0244009896d12e206d406482b700ed00ae01580550122004c0648001097e2a0407d8a22805703dc00040298a9616ec24684af0cce016c0148a5901222122014c0490126213200bc00d0a86123457385bb0fa209fc01383e10236152c0018377021a171c065829b002d009e08d848d0a96000c2a185bb001a1f441a285470a76171c018827f004e00a401c83d504d212d41d3815d04f202e42ad4029804e123400185430b761f4401885c70a7610142a38345021a2b9c2a58025064e189c087815d044609e2013c7d10b76171c29d8547091a0f84086811b0c0e034c013810f089e224a013c53b07c2151c06987d104fe171c08d854b0a860f5413483a70ab5008603e8081015a2e92006c00d0c6d004e4e089b9097e2582006c027001a12343798085094100360018637020609fc0108013001a0ccc1f082c4801b18dc081827f0042004c246804f022200ac0064021809600a2006c111009e170c010848d0fd60b5c0ba800d0776013440f402b85ae0862014c6130816037a008c0cd090222ca007c1030ace011c04a8637001e040c088808f0242004401483c104fd00a6016828f112615842308362802301e4008400f8342003a008c0290102028c05680af016200440348ab3031d00a62e48037156600ac0228075005216dc038835506b200b416381fc8053015c03a8045016e00a404684f7011606bc0d687f500820264306802d098603c406081550065015e2d985b50cda0232015c07f005500de2e48063006e021c034808d08ce015a031c28d06b20d5c2da86e6806f01d40228063035e06b43fa860d056a00b41ac806f00e203c4060803703b2023407f80d50ab210fc18d86ba80c7020c2ee806300d207345d24063810601d402280b5014e038c031860d005a130c0b280710ab201aa031c3670bce02cc03140b5817e1a2c0e586450051020e0f780b480eb01d4041808c80d301e403440b78006006a04fc06d0682040a02cc75f00b21d3204ec6890d61026e1e2887480d7170c035409584fa040a015c02b005101261fd804881270ffc0244091880e0122014c4c7005102362658028811710740144087884200a2041c423005101fe26c802880f7135c0144079831600a203ac49b0051))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20021 : (runProg 6 (evenMask 217) (s20021,get4 s20021 0) p20021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h84 h94 h107 h108 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s20021 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6754 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z801,Z7613,Z801,Z801⟩,Z1829,Z3378⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z6910,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1047 u53 53),Z7788,(R Z1047 u53 53),(R Z1047 u53 53)⟩,Z2077,Z3825⟩,⟨⟨Z440,Z7158,Z440,Z440⟩,Z1282,(R (R Z2506 u108 108) u110 110),(R (R Z4797 u26 26) u60 60)⟩,⟨⟨Z625,Z7364,Z625,Z625⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u63 Z2842 63),(R Z5596 u60 60)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z6783 u28 28),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z7674 u108 108),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u117 Z1911 117),Z3445⟩,⟨⟨(R u7 Z317 7),(R Z6978 u108 108),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1108,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3923⟩,⟨⟨Z484,(R Z7223 u108 108),Z484,Z484⟩,Z1390,(R u116 Z2640 116),(R (R Z4950 u26 26) u60 60)⟩,⟨⟨Z663,Z7438,Z663,Z663⟩,(R u65 Z1689 65),(R u116 Z2916 116),(R (R Z5772 u42 42) u60 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6834,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z904 84),Z7720,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1977,Z3521⟩,⟨⟨Z334,(R Z7018 u108 108),Z334,Z334⟩,(R u71 Z1163 71),Z2334,(R (R Z4274 u26 26) u42 42)⟩,⟨⟨(R u107 Z535 107),Z7272,(R u107 Z535 107),(R u107 Z535 107)⟩,(R u84 Z1438 84),(R u116 Z2706 116),(R Z5305 u60 60)⟩,⟨⟨(R u7 Z722 7),Z7480,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1746,(R u121 Z3059 121),(R u58 Z6257 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z997 84),(R (R Z7755 u28 28) u108 108),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u71 Z2019 71),Z3615⟩,⟨⟨(R u71 Z367 71),Z7075,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1220 84),(R u107 Z2440 107),(R Z4492 u50 50)⟩,⟨⟨Z577,Z7302,Z577,Z577⟩,(R u63 Z1557 63),(R (R u117 Z2770 117) u125 125),Z5419⟩,⟨⟨Z771,Z7552,Z771,Z771⟩,Z1777,Z3319,Z6715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6758,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z806,(R Z7619 u108 108),Z806,Z806⟩,Z1845,Z3386⟩,⟨⟨Z270,Z6924,Z270,Z270⟩,⟨(R u117 Z1056 117),Z7800,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2081,Z3861⟩,⟨⟨Z467,(R Z7167 u108 108),Z467,Z467⟩,(R (R Z1336 u94 94) u122 122),(R u121 Z2542 121),(R Z4811 u60 60)⟩,⟨⟨Z632,Z7377,Z632,Z632⟩,Z1639,(R u117 Z2855 117),(R (R Z5641 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6789 u108 108),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,(R Z7692 u28 28),Z859,Z859⟩,Z1951,Z3470⟩,⟨⟨(R u71 Z321 71),Z6987,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1124 u94 94),(R u107 Z2230 107),Z3976⟩,⟨⟨Z488,(R Z7244 u108 108),Z488,Z488⟩,Z1421,(R u116 Z2646 116),(R Z4989 u60 60)⟩,⟨⟨Z689,(R Z7447 u28 28),Z689,Z689⟩,(R u65 Z1698 65),Z2924,(R (R Z5826 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6841 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,(R Z7734 u28 28),Z909,Z909⟩,(R u7 Z1987 7),Z3546⟩,⟨⟨(R u7 Z339 7),(R Z7027 u108 108),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1171 71),(R (R Z2345 u110 110) u125 125),Z4320⟩,⟨⟨Z547,Z7278,Z547,Z547⟩,Z1447,(R u116 (R u84 Z2711 84) 116),(R (R Z5357 u26 26) u50 50)⟩,⟨⟨(R u71 Z736 71),Z7505,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1755,(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R u58 Z6377 58)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z6865 u108 108),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1007 84),(R (R Z7765 u28 28) u108 108),(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2031,Z3635⟩,⟨⟨Z387,Z7112,Z387,Z387⟩,(R u84 Z1226 84),Z2463,(R (R Z4582 u42 42) u60 60)⟩,⟨⟨Z584,Z7325,Z584,Z584⟩,(R u63 Z1566 63),(R u126 (R u117 Z2806 117) 126),Z5431⟩,⟨⟨Z780,Z7572,Z780,Z780⟩,(R u107 Z1793 107),Z3328,Z6725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6764,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z810,Z7636,Z810,Z810⟩,(R u116 Z1860 116),Z3413⟩,⟨⟨Z289,Z6938,Z289,Z289⟩,⟨Z1070,(R Z7823 u108 108),Z1070,Z1070⟩,(R u121 Z2117 121),Z3880⟩,⟨⟨Z473,Z7195,Z473,Z473⟩,Z1341,(R u121 (R u117 Z2550 117) 121),(R Z4853 u50 50)⟩,⟨⟨Z647,(R Z7384 u108 108),Z647,Z647⟩,Z1650,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5665 u42 42)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6812,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z891 84),Z7705,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1963,Z3491⟩,⟨⟨(R u71 Z326 71),(R Z6995 u28 28),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u7 Z1132 7),(R (R u107 Z2237 107) u108 108),(R Z4010 u42 42)⟩,⟨⟨Z492,(R Z7252 u28 28),Z492,Z492⟩,(R u84 Z1428 84),Z2665,(R Z5194 u26 26)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z7455,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u65 Z1704 65),(R u121 Z2957 121),(R (R Z5860 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6845 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),(R Z7738 u28 28),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u7 Z1995 7),Z3589⟩,⟨⟨(R u7 Z343 7),Z7047,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1197,(R u63 Z2404 63),(R Z4364 u60 60)⟩,⟨⟨Z553,(R Z7283 u108 108),Z553,Z553⟩,Z1487,(R u117 Z2749 117),(R (R (R Z5380 u26 26) u42 42) u60 60)⟩,⟨⟨(R u71 Z745 71),Z7516,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1759,(R u126 Z3301 126),(R u58 Z6509 58)⟩⟩,⟨⟨⟨Z189,Z6871,Z189,Z189⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z7772 u108 108),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,Z2041,Z3649⟩,⟨⟨(R u65 Z415 65),Z7139,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1268 121),(R Z2479 u64 64),(R (R Z4688 u50 50) u60 60)⟩,⟨⟨(R Z595 u108 108),Z7338,(R Z595 u108 108),(R Z595 u108 108)⟩,Z1600,(R u126 Z2813 126),(R (R Z5497 u50 50) u60 60)⟩,⟨⟨Z788,(R Z7590 u28 28),Z788,Z788⟩,Z1814,Z3352,(R Z6738 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6773,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z823 1),Z7654,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1902,Z3425⟩,⟨⟨Z296,(R Z6955 u108 108),Z296,Z296⟩,⟨Z1082,(R Z7845 u108 108),Z1082,Z1082⟩,(R u121 (R u107 Z2125 107) 121),Z3885⟩,⟨⟨Z480,(R Z7211 u108 108),Z480,Z480⟩,Z1373,(R u116 Z2602 116),(R Z4887 u60 60)⟩,⟨⟨Z652,Z7405,Z652,Z652⟩,(R Z1655 u94 94),(R u116 Z2909 116),(R (R Z5696 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z897,(R Z7714 u108 108),Z897,Z897⟩,(R Z1972 u110 110),Z3503⟩,⟨⟨(R u71 Z330 71),Z7004,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1143 7),(R u107 Z2241 107),Z4030⟩,⟨⟨(R Z518 u43 43),Z7259,(R Z518 u43 43),(R Z518 u43 43)⟩,Z1432,(R u116 (R u84 Z2699 84) 116),(R Z5256 u60 60)⟩,⟨⟨(R u7 Z713 7),Z7474,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1739,(R (R (R u121 Z2964 121) u122 122) u125 125),(R u58 Z6077 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6851,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z950 84),(R Z7749 u28 28),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u71 Z2012 71),Z3610⟩,⟨⟨(R u71 Z363 71),Z7062,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u84 Z1209 84),Z2429,(R Z4416 u60 60)⟩,⟨⟨Z564,Z7298,Z564,Z564⟩,(R (R Z1498 u94 94) u125 125),(R u117 Z2764 117),(R (R Z5401 u26 26) u60 60)⟩,⟨⟨(R u71 Z751 71),Z7533,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1764,(R u126 Z3305 126),(R (R u58 Z6637 58) u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6882,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1017 84),Z7779,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2048,Z3762⟩,⟨⟨(R u65 Z424 65),Z7152,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1276 121),Z2500,(R Z4749 u60 60)⟩,⟨⟨Z609,(R Z7355 u28 28),Z609,Z609⟩,(R Z1604 u127 127),Z2825,(R Z5515 u50 50)⟩,⟨⟨Z797,Z7599,Z797,Z797⟩,Z1822,Z3359,Z6743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6755,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z803,(R Z7614 u108 108),Z803,Z803⟩,Z1831,Z3382⟩,⟨⟨Z267,Z6911,Z267,Z267⟩,⟨(R Z1049 u53 53),(R Z7791 u108 108),(R Z1049 u53 53),(R Z1049 u53 53)⟩,Z2078,Z3826⟩,⟨⟨Z441,(R Z7159 u108 108),Z441,Z441⟩,Z1317,(R u121 Z2535 121),Z4799⟩,⟨⟨Z628,(R Z7366 u108 108),Z628,Z628⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2848 u53 53),(R Z5606 u60 60)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6786,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),Z7679,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u117 Z1914 117),Z3446⟩,⟨⟨(R u71 Z318 71),(R Z6982 u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1114,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3947⟩,⟨⟨Z485,Z7232,Z485,Z485⟩,Z1391,(R u116 Z2642 116),Z4952⟩,⟨⟨Z679,(R Z7444 u28 28),Z679,Z679⟩,(R u65 Z1692 65),Z2920,(R (R (R Z5777 u42 42) u50 50) u60 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6835 u108 108),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z905 84),Z7722,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u7 Z1981 7),Z3522⟩,⟨⟨(R u7 Z335 7),Z7019,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1165 71),Z2336,(R (R Z4306 u26 26) u60 60)⟩,⟨⟨(R u107 Z538 107),Z7273,(R u107 Z538 107),(R u107 Z538 107)⟩,Z1439,(R u116 (R u84 Z2707 84) 116),(R (R Z5325 u26 26) u60 60)⟩,⟨⟨(R u7 Z723 7),(R Z7483 u108 108),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1750,(R u121 (R u107 Z3060 107) 121),(R u58 Z6269 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6859 u108 108),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z7756 u28 28),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R u71 Z2021 71),Z3617⟩,⟨⟨(R u71 Z369 71),Z7076,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1221 84),(R Z2451 u127 127),(R Z4506 u60 60)⟩,⟨⟨Z578,(R Z7303 u108 108),Z578,Z578⟩,Z1559,(R (R u117 Z2771 117) u125 125),Z5424⟩,⟨⟨Z774,(R Z7553 u108 108),Z774,Z774⟩,(R Z1787 u43 43),Z3321,Z6716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6759,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z807,Z7620,Z807,Z807⟩,(R u116 Z1847 116),Z3388⟩,⟨⟨Z286,Z6925,Z286,Z286⟩,⟨(R u117 Z1058 117),(R Z7808 u108 108),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2082,Z3866⟩,⟨⟨Z469,Z7181,Z469,Z469⟩,(R (R Z1337 u94 94) u122 122),(R u121 (R u117 Z2544 117) 121),Z4813⟩,⟨⟨Z635,Z7378,Z635,Z635⟩,Z1640,(R u117 Z2864 117),(R Z5645 u60 60)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6799,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z7693 u28 28) u108 108),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,Z1954,Z3471⟩,⟨⟨(R u71 Z322 71),(R Z6988 u108 108),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1126 u94 94),(R u107 Z2233 107),Z3982⟩,⟨⟨Z489,(R Z7248 u28 28),Z489,Z489⟩,(R u84 Z1422 84),(R u116 Z2647 116),(R Z5040 u60 60)⟩,⟨⟨(R Z699 u94 94),(R Z7448 u28 28),(R Z699 u94 94),(R Z699 u94 94)⟩,(R u65 Z1700 65),Z2928,(R (R Z5841 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6842 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z910,(R Z7735 u28 28),Z910,Z910⟩,(R u7 Z1990 7),Z3547⟩,⟨⟨(R u7 Z340 7),(R Z7031 u108 108),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1172 71),(R (R Z2346 u110 110) u125 125),Z4342⟩,⟨⟨Z548,(R Z7279 u108 108),Z548,Z548⟩,Z1461,(R u116 (R u84 Z2712 84) 116),(R (R Z5361 u26 26) u60 60)⟩,⟨⟨(R u71 Z739 71),Z7506,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1756,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u58 Z6425 58)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z6866,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z7769,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,Z2035,Z3642⟩,⟨⟨(R u1 Z389 1),Z7122,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1227 84),Z2472,(R (R Z4584 u42 42) u60 60)⟩,⟨⟨Z589,Z7326,Z589,Z589⟩,Z1574,(R u126 (R u117 Z2807 117) 126),Z5436⟩,⟨⟨Z782,Z7579,Z782,Z782⟩,(R u107 Z1802 107),Z3335,(R Z6727 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6769 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,Z7637,Z811,Z811⟩,(R Z1866 u108 108),Z3415⟩,⟨⟨Z293,Z6939,Z293,Z293⟩,⟨Z1076,(R Z7827 u108 108),Z1076,Z1076⟩,(R u121 Z2119 121),Z3881⟩,⟨⟨Z476,Z7196,Z476,Z476⟩,Z1358,(R u121 (R u117 Z2551 117) 121),Z4856⟩,⟨⟨Z649,Z7385,Z649,Z649⟩,Z1651,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5666 u42 42) u50 50)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6814 u108 108),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z892 84),Z7706,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1966,Z3498⟩,⟨⟨(R u71 Z327 71),(R Z6996 u28 28),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1135 7),(R (R u107 Z2238 107) u108 108),Z4020⟩,⟨⟨Z514,(R (R Z7253 u28 28) u108 108),Z514,Z514⟩,(R u84 Z1429 84),(R u116 Z2694 116),(R (R Z5206 u26 26) u60 60)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z7462,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1706,(R u121 Z2961 121),(R u58 Z6005 58)⟩⟩,⟨⟨⟨Z88,Z6848,Z88,Z88⟩,⟨(R Z940 u20 20),(R Z7741 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u7 Z1996 7),Z3591⟩,⟨⟨(R u7 Z344 7),Z7059,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1203 u20 20),(R u63 Z2409 63),Z4372⟩,⟨⟨Z555,Z7286,Z555,Z555⟩,(R (R Z1495 u94 94) u125 125),(R u117 Z2757 117),(R (R Z5391 u26 26) u50 50)⟩,⟨⟨(R u71 Z746 71),(R Z7518 u108 108),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1760,(R u126 Z3302 126),(R u58 (R Z6545 u28 28) 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6874 u108 108),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z7776,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,Z2042,Z3651⟩,⟨⟨(R u65 Z418 65),Z7145,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1270 121),Z2488,(R Z4702 u60 60)⟩,⟨⟨(R Z597 u108 108),Z7346,(R Z597 u108 108),(R Z597 u108 108)⟩,(R Z1601 u127 127),(R u126 Z2815 126),(R Z5506 u60 60)⟩,⟨⟨Z790,(R Z7591 u28 28),Z790,Z790⟩,Z1818,Z3353,Z6740⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6774,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z7667,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u117 Z1903 117),Z3427⟩,⟨⟨Z298,Z6964,Z298,Z298⟩,Z1088,(R u121 Z2126 121),Z3886⟩,⟨⟨Z481,Z7220,Z481,Z481⟩,Z1374,(R Z2611 u122 122),(R (R Z4892 u50 50) u60 60)⟩,⟨⟨Z653,Z7417,Z653,Z653⟩,(R Z1658 u94 94),(R u116 Z2910 116),(R Z5705 u60 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z899,Z7715,Z899,Z899⟩,(R Z1974 u110 110),Z3505⟩,⟨⟨(R u71 Z331 71),Z7009,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1146 7),Z2260,(R Z4042 u60 60)⟩,⟨⟨(R Z519 u43 43),Z7265,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u84 Z1434 84),(R u116 (R u84 Z2701 84) 116),(R Z5266 u60 60)⟩,⟨⟨(R u7 Z714 7),(R Z7475 u108 108),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1740,(R u121 (R u107 Z3047 107) 121),(R u58 Z6081 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6852 u108 108),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z7750 u28 28) u108 108),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u71 Z2013 71),Z3611⟩,⟨⟨(R u71 Z364 71),(R Z7072 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1210,(R u107 Z2432 107),Z4458⟩,⟨⟨Z573,Z7299,Z573,Z573⟩,(R Z1499 u125 125),(R (R u117 Z2766 117) u125 125),(R (R (R Z5406 u26 26) u50 50) u60 60)⟩,⟨⟨Z758,Z7540,Z758,Z758⟩,Z1766,(R u126 Z3306 126),(R u58 Z6653 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6892,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,Z7782,Z1023,Z1023⟩,Z2067,Z3763⟩,⟨⟨(R u65 Z427 65),Z7153,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1277 121),(R (R Z2501 u108 108) u110 110),(R Z4778 u50 50)⟩,⟨⟨Z620,(R Z7356 u28 28),Z620,Z620⟩,(R Z1605 u127 127),(R u63 Z2830 63),(R Z5519 u60 60)⟩,⟨⟨Z798,Z7605,Z798,Z798⟩,Z1823,Z3372,(R Z6744 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z804,Z7615,Z804,Z804⟩,Z1833,Z3384⟩,⟨⟨Z268,(R Z6913 u108 108),Z268,Z268⟩,⟨(R u117 Z1053 117),Z7798,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2079,Z3829⟩,⟨⟨(R Z461 u26 26),Z7162,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1322,(R u121 (R u117 Z2538 117) 121),Z4800⟩,⟨⟨Z629,Z7367,Z629,Z629⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u117 Z2852 117),(R (R Z5615 u42 42) u60 60)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6787,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z7682 u108 108),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1919,Z3447⟩,⟨⟨(R u71 Z319 71),Z6985,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1121,(R (R Z2187 u110 110) u122 122),(R Z3967 u60 60)⟩,⟨⟨Z486,Z7241,Z486,Z486⟩,Z1392,(R u116 Z2644 116),Z4953⟩,⟨⟨Z680,(R Z7445 u28 28),Z680,Z680⟩,(R u65 Z1694 65),(R u116 Z2921 116),(R (R Z5781 u42 42) u60 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6839 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,(R Z7723 u108 108),Z907,Z907⟩,(R u7 Z1984 7),Z3524⟩,⟨⟨(R u7 Z336 7),Z7022,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1167 71),(R (R Z2342 u110 110) u125 125),(R (R Z4308 u26 26) u60 60)⟩,⟨⟨Z540,(R Z7274 u108 108),Z540,Z540⟩,(R u84 Z1440 84),(R u116 (R u84 Z2708 84) 116),(R (R Z5338 u26 26) u60 60)⟩,⟨⟨(R u7 Z725 7),Z7494,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1752,(R (R Z3120 u108 108) u122 122),(R u58 Z6321 58)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z6863,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z7759 u28 28) u108 108),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R u71 Z2022 71),Z3619⟩,⟨⟨(R u71 Z370 71),Z7089,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1222,Z2454,(R Z4508 u60 60)⟩,⟨⟨Z580,Z7313,Z580,Z580⟩,(R u63 Z1560 63),(R u126 (R u117 Z2800 117) 126),(R Z5425 u50 50)⟩,⟨⟨Z777,(R Z7557 u108 108),Z777,Z777⟩,Z1788,Z3322,(R Z6721 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6760 u108 108),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z808,(R Z7623 u108 108),Z808,Z808⟩,Z1851,Z3390⟩,⟨⟨Z287,Z6926,Z287,Z287⟩,⟨(R u117 Z1064 117),(R Z7812 u108 108),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u121 (R u107 Z2112 107) 121),Z3868⟩,⟨⟨Z470,Z7182,Z470,Z470⟩,(R (R Z1339 u94 94) u122 122),(R u121 Z2547 121),(R Z4836 u60 60)⟩,⟨⟨Z644,(R Z7379 u108 108),Z644,Z644⟩,Z1641,(R Z2876 u127 127),(R Z5650 u60 60)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6802 u108 108),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z887 u20 20) u50 50),Z7698,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,Z1957,Z3472⟩,⟨⟨(R u71 Z324 71),(R Z6992 u28 28),(R u71 Z324 71),(R u71 Z324 71)⟩,(R Z1127 u94 94),(R u107 Z2234 107),Z3992⟩,⟨⟨Z490,(R Z7250 u28 28),Z490,Z490⟩,Z1423,(R u116 Z2649 116),(R (R Z5045 u50 50) u60 60)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z7449 u28 28) u108 108),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u65 Z1701 65),(R u121 Z2955 121),(R Z5850 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6843 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z915,(R Z7736 u28 28),Z915,Z915⟩,(R u7 Z1992 7),Z3550⟩,⟨⟨(R u7 Z341 7),(R Z7043 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1174 71),Z2401,Z4350⟩,⟨⟨Z550,Z7280,Z550,Z550⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),(R u116 Z2713 116),(R (R Z5371 u26 26) u60 60)⟩,⟨⟨(R u71 Z740 71),(R Z7508 u108 108),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1757,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u58 Z6469 58)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z6869,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1010 84),Z7770,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2036,Z3644⟩,⟨⟨(R u1 Z392 1),(R Z7128 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1232,(R (R Z2475 u46 46) u64 64),(R Z4666 u60 60)⟩,⟨⟨Z593,Z7327,Z593,Z593⟩,Z1581,(R u126 Z2809 126),(R Z5437 u50 50)⟩,⟨⟨Z783,Z7581,Z783,Z783⟩,(R u107 Z1805 107),Z3341,Z6732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6770,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R Z7639 u108 108),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1893,Z3422⟩,⟨⟨Z294,Z6940,Z294,Z294⟩,⟨Z1077,Z7841,Z1077,Z1077⟩,(R u121 (R u107 Z2121 107) 121),Z3882⟩,⟨⟨Z478,Z7208,Z478,Z478⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2596,(R (R Z4866 u42 42) u60 60)⟩,⟨⟨Z650,(R Z7388 u108 108),Z650,Z650⟩,(R Z1653 u94 94),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z5670 u42 42) u60 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6815,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),Z7712,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1969,Z3500⟩,⟨⟨(R u71 Z328 71),(R (R Z6997 u28 28) u108 108),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1137 7),(R (R u107 Z2239 107) u108 108),Z4024⟩,⟨⟨(R Z515 u43 43),(R Z7254 u28 28),(R Z515 u43 43),(R Z515 u43 43)⟩,Z1430,(R u116 Z2695 116),Z5209⟩,⟨⟨(R u7 Z707 7),Z7468,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1713,(R u121 Z2962 121),(R u58 Z6029 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6849,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z944 84),(R Z7743 u28 28),(R u84 Z944 84),(R u84 Z944 84)⟩,(R u71 Z2007 71),Z3593⟩,⟨⟨(R u71 Z361 71),Z7060,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1205 u20 20),(R u63 Z2415 63),Z4392⟩,⟨⟨Z557,(R Z7287 u108 108),Z557,Z557⟩,(R (R Z1496 u94 94) u125 125),(R u117 Z2758 117),(R (R Z5395 u26 26) u60 60)⟩,⟨⟨(R u71 Z748 71),(R Z7525 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1761,(R u126 Z3303 126),(R u58 Z6577 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6878 u108 108),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z7777,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,Z2044,Z3663⟩,⟨⟨(R u65 Z421 65),Z7146,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1271 121),Z2489,(R Z4722 u60 60)⟩,⟨⟨(R Z598 u108 108),Z7347,(R Z598 u108 108),(R Z598 u108 108)⟩,(R Z1602 u127 127),(R u126 Z2816 126),Z5509⟩,⟨⟨Z794,(R (R Z7593 u28 28) u108 108),Z794,Z794⟩,Z1819,Z3355,Z6741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6775 u108 108),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z7668,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u117 Z1905 117),Z3428⟩,⟨⟨(R u7 Z304 7),Z6965,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1103,(R u121 Z2128 121),Z3895⟩,⟨⟨Z482,Z7221,Z482,Z482⟩,Z1388,Z2613,(R Z4901 u60 60)⟩,⟨⟨Z654,Z7428,Z654,Z654⟩,Z1659,Z2912,(R Z5736 u60 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6832,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z901 84),Z7718,(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z1975 u110 110),Z3517⟩,⟨⟨(R u71 Z332 71),Z7016,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1148 7),Z2295,Z4068⟩,⟨⟨(R u107 Z526 107),Z7266,(R u107 Z526 107),(R u107 Z526 107)⟩,(R u84 Z1435 84),(R u116 (R u84 Z2702 84) 116),(R (R Z5275 u42 42) u60 60)⟩,⟨⟨(R u7 Z716 7),Z7476,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1743,(R u121 Z3048 121),(R u58 Z6133 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6853,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z956,(R Z7751 u28 28),Z956,Z956⟩,(R u71 Z2016 71),Z3613⟩,⟨⟨(R u71 Z365 71),Z7073,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1213 84),(R u107 Z2434 107),(R Z4462 u60 60)⟩,⟨⟨Z574,Z7300,Z574,Z574⟩,Z1553,(R (R u117 Z2767 117) u125 125),(R (R Z5410 u26 26) u60 60)⟩,⟨⟨Z761,Z7547,Z761,Z761⟩,Z1768,(R Z3315 u127 127),(R (R u58 Z6673 58) u108 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6894,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R Z7783 u108 108),Z1044,Z1044⟩,Z2072,Z3764⟩,⟨⟨(R u65 Z430 65),(R Z7154 u108 108),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1279 121),(R (R Z2502 u108 108) u110 110),(R Z4782 u60 60)⟩,⟨⟨Z621,(R Z7357 u28 28),Z621,Z621⟩,Z1606,Z2831,(R (R Z5575 u50 50) u60 60)⟩,⟨⟨Z799,Z7606,Z799,Z799⟩,Z1825,Z3373,Z6745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6757,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z805,Z7618,Z805,Z805⟩,Z1836,Z3385⟩,⟨⟨Z269,Z6923,Z269,Z269⟩,⟨Z1054,(R Z7799 u108 108),Z1054,Z1054⟩,Z2080,Z3854⟩,⟨⟨(R Z462 u42 42),(R Z7163 u108 108),(R Z462 u42 42),(R Z462 u42 42)⟩,Z1328,(R u121 Z2541 121),(R Z4807 u50 50)⟩,⟨⟨Z631,Z7370,Z631,Z631⟩,Z1638,(R u117 Z2854 117),(R Z5636 u60 60)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6788,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z7691 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1924,Z3469⟩,⟨⟨(R u71 Z320 71),Z6986,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1123 u94 94),(R (R (R Z2188 u108 108) u110 110) u122 122),Z3974⟩,⟨⟨Z487,Z7242,Z487,Z487⟩,Z1393,(R u116 Z2645 116),Z4966⟩,⟨⟨Z683,(R Z7446 u28 28),Z683,Z683⟩,(R u65 Z1695 65),(R u116 Z2923 116),(R (R Z5786 u42 42) u60 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6840 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z908,(R Z7727 u108 108),Z908,Z908⟩,(R u7 Z1986 7),Z3545⟩,⟨⟨(R u7 Z337 7),(R Z7023 u108 108),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1169 71),(R (R Z2344 u110 110) u125 125),Z4316⟩,⟨⟨Z546,Z7275,Z546,Z546⟩,Z1443,(R u116 (R u84 Z2710 84) 116),(R (R Z5350 u26 26) u60 60)⟩,⟨⟨(R u71 Z733 71),Z7495,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1753,(R u126 Z3201 126),(R u58 Z6325 58)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6864,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z7763 u28 28) u108 108),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R u71 Z2023 71),Z3620⟩,⟨⟨Z386,Z7101,Z386,Z386⟩,(R u84 Z1225 84),Z2461,Z4542⟩,⟨⟨Z583,Z7314,Z583,Z583⟩,Z1565,(R u126 (R u117 Z2803 117) 126),(R Z5429 u60 60)⟩,⟨⟨Z779,(R Z7561 u108 108),Z779,Z779⟩,(R Z1791 u43 43),Z3326,Z6724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6761,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z809,(R Z7627 u108 108),Z809,Z809⟩,(R u116 Z1854 116),Z3412⟩,⟨⟨Z288,Z6937,Z288,Z288⟩,⟨(R u117 Z1067 117),(R Z7819 u108 108),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u121 Z2115 121),Z3875⟩,⟨⟨Z472,(R Z7192 u28 28),Z472,Z472⟩,(R (R Z1340 u94 94) u122 122),(R u121 Z2548 121),Z4852⟩,⟨⟨Z646,Z7383,Z646,Z646⟩,Z1649,Z2878,(R Z5661 u60 60)⟩⟩,⟨⟨⟨Z35,Z6811,Z35,Z35⟩,⟨(R (R (R Z888 u20 20) u26 26) u50 50),Z7699,(R (R (R Z888 u20 20) u26 26) u50 50),(R (R (R Z888 u20 20) u26 26) u50 50)⟩,Z1962,Z3489⟩,⟨⟨(R u71 Z325 71),(R Z6994 u28 28),(R u71 Z325 71),(R u71 Z325 71)⟩,(R Z1128 u94 94),(R (R u107 Z2236 107) u108 108),Z3996⟩,⟨⟨Z491,(R Z7251 u28 28),Z491,Z491⟩,Z1426,Z2658,(R Z5054 u60 60)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z7450 u28 28),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u65 Z1703 65),(R u121 Z2956 121),(R (R Z5855 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6844 u28 28) u108 108),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z928,(R (R Z7737 u28 28) u108 108),Z928,Z928⟩,(R u7 Z1993 7),Z3575⟩,⟨⟨(R u7 Z342 7),Z7046,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1175 71),Z2403,Z4358⟩,⟨⟨Z551,Z7282,Z551,Z551⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),(R u117 Z2746 117),(R (R (R Z5376 u26 26) u42 42) u50 50)⟩,⟨⟨(R u71 Z742 71),Z7515,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1758,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u58 Z6497 58)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z6870 u108 108),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z7771,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,Z2038,Z3647⟩,⟨⟨(R u1 Z398 1),(R Z7131 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1265 121),(R (R Z2477 u46 46) u64 64),(R (R Z4686 u50 50) u60 60)⟩,⟨⟨(R Z594 u108 108),Z7337,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1582,(R u126 Z2812 126),(R Z5441 u60 60)⟩,⟨⟨Z787,Z7582,Z787,Z787⟩,(R u107 Z1808 107),Z3351,Z6733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6772,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R Z7646 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u117 Z1900 117),Z3424⟩,⟨⟨Z295,Z6953,Z295,Z295⟩,⟨Z1079,(R Z7843 u108 108),Z1079,Z1079⟩,(R u121 (R u107 Z2123 107) 121),Z3884⟩,⟨⟨Z479,Z7209,Z479,Z479⟩,Z1370,(R u116 Z2598 116),Z4886⟩,⟨⟨Z651,(R Z7392 u108 108),Z651,Z651⟩,(R Z1654 u94 94),(R u116 Z2905 116),(R Z5691 u60 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6822,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z895,Z7713,Z895,Z895⟩,(R Z1971 u110 110),Z3501⟩,⟨⟨(R u71 Z329 71),Z7003,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u7 Z1141 7),(R (R u107 Z2240 107) u108 108),(R Z4028 u50 50)⟩,⟨⟨(R Z517 u43 43),Z7258,(R Z517 u43 43),(R Z517 u43 43)⟩,(R u84 Z1431 84),(R u116 (R u84 Z2696 84) 116),(R Z5220 u60 60)⟩,⟨⟨(R u7 Z710 7),(R Z7470 u108 108),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1735 u50 50),(R u121 Z2963 121),(R u58 Z6065 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6850,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),(R (R Z7744 u28 28) u108 108),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u71 Z2010 71),Z3608⟩,⟨⟨(R u71 Z362 71),Z7061,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1207 u20 20),(R u107 Z2428 107),Z4396⟩,⟨⟨Z561,(R Z7289 u108 108),Z561,Z561⟩,(R (R Z1497 u94 94) u125 125),(R u117 Z2761 117),(R (R Z5397 u26 26) u50 50)⟩,⟨⟨(R u71 Z749 71),Z7532,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1762,(R u126 Z3304 126),(R u58 Z6581 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6880 u108 108),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z7778 u108 108),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,Z2047,Z3756⟩,⟨⟨(R u65 Z422 65),(R Z7148 u108 108),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1274 121),Z2490,(R Z4745 u50 50)⟩,⟨⟨Z599,(R Z7353 u28 28),Z599,Z599⟩,(R Z1603 u127 127),(R u126 Z2818 126),Z5514⟩,⟨⟨Z796,Z7598,Z796,Z796⟩,Z1820,Z3357,Z6742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6776,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z7669 u108 108),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u117 Z1909 117),Z3443⟩,⟨⟨(R u7 Z315 7),Z6976,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1105,Z2171,Z3915⟩,⟨⟨Z483,Z7222,Z483,Z483⟩,Z1389,Z2632,(R Z4935 u60 60)⟩,⟨⟨Z657,(R Z7434 u28 28),Z657,Z657⟩,(R u1 Z1672 1),Z2914,(R Z5750 u60 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6833,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z903 84),(R Z7719 u108 108),(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z1976 u110 110),Z3519⟩,⟨⟨(R u71 Z333 71),Z7017,(R u71 Z333 71),(R u71 Z333 71)⟩,(R u71 Z1158 71),Z2310,(R Z4116 u60 60)⟩,⟨⟨(R u107 Z529 107),(R Z7268 u108 108),(R u107 Z529 107),(R u107 Z529 107)⟩,(R u84 Z1437 84),(R u116 (R u84 Z2705 84) 116),(R (R Z5301 u50 50) u60 60)⟩,⟨⟨(R u7 Z719 7),(R Z7479 u108 108),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1744,(R u121 (R u107 Z3058 107) 121),(R u58 Z6141 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6856,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,(R Z7754 u28 28),Z969,Z969⟩,(R u71 Z2018 71),Z3614⟩,⟨⟨(R u71 Z366 71),Z7074,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1219 84),(R u107 Z2438 107),(R Z4490 u50 50)⟩,⟨⟨Z575,Z7301,Z575,Z575⟩,Z1554,(R (R u117 Z2769 117) u125 125),(R (R Z5415 u26 26) u60 60)⟩,⟨⟨Z770,(R Z7548 u108 108),Z770,Z770⟩,Z1771,Z3318,Z6713⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6895,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1046 u53 53),(R Z7787 u108 108),(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z2073,Z3823⟩,⟨⟨(R u65 Z431 65),Z7155,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1280 121),(R (R Z2503 u108 108) u110 110),(R (R Z4793 u26 26) u50 50)⟩,⟨⟨Z623,(R (R Z7358 u28 28) u108 108),Z623,Z623⟩,Z1614,(R u63 Z2833 63),(R Z5584 u60 60)⟩,⟨⟨Z800,Z7612,Z800,Z800⟩,Z1827,Z3375,Z6753⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20021 ok20021)
