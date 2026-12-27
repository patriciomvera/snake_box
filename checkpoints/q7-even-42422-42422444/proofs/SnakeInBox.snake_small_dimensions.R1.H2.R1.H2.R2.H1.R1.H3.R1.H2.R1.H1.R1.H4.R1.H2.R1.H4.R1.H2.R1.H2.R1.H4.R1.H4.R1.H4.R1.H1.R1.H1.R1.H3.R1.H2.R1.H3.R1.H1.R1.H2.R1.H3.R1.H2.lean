import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s39108 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981883680853491723) (lf 90117) (lf 90117)) (node (lf 26941055131661) (lf 1026915280154820652) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175328513094792527882) (lf 8265105225299742343240) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147479) (lf 16845979722) (lf 8121147479) (lf 8121147479))) (node (node (lf 9961593105863934033926) (lf 119853881704459) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 169328347742228) (lf 9150548929844295155764) (lf 169328347742228) (lf 169328347742228)) (node (lf 1098995421161226388) (lf 1026938369899003990) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3187075) (lf 828755799856988180) (lf 3187075) (lf 3187075))) (node (node (lf 153933305790484) (lf 9150422813661565763608) (lf 153933305790484) (lf 153933305790484)) (node (lf 102816351084699) (lf 963870382929657910) (lf 102816351084699) (lf 102816351084699)) (node (lf 1144037465621479638) (lf 1130507969470382092) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3424565) (lf 12349390886) (lf 3424565) (lf 3424565))) (node (node (lf 10773132750418740527108) (lf 7084369473998944649260) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1613893) (lf 9371954898024021098554) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 1130496975964553252) (lf 66527500755045) (lf 66527500755045)) (lf 3424615))) (node (node (node (lf 106663500726404) (lf 100062672109575) (lf 106663500726404) (lf 106663500726404)) (node (lf 846773498580123812) (lf 8412535051706494795828) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120960239353996) (lf 8486529204579442917448) (lf 120960239353996) (lf 120960239353996)) (node (lf 16577781943) (lf 891800696276959240) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111059) (lf 126450951569419) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 9371972909123995729972) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108003719927611542) (lf 9371972930014716657754) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326217) (lf 104463671476246) (lf 3326217) (lf 3326217))) (node (node (lf 10404369013426299748362) (lf 8412616101106624823320) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 69823350956091) (lf 9150611981338590085174) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181475939) (lf 1130525562193559572) (lf 7181475939) (lf 7181475939)) (node (lf 3309887) (lf 122057602613296) (lf 3309887) (lf 3309887))) (node (node (lf 99517413499013) (lf 8412553061706957799468) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369674949) (lf 8486403099391829803072) (lf 15369674949) (lf 15369674949)) (node (lf 1957999) (lf 1130500274902138922) (lf 1957999) (lf 1957999)) (lf 3424627))) (node (node (node (lf 10000375941) (lf 981890277923356683) (lf 10000375941) (lf 10000375941)) (node (lf 35737416622125) (lf 7379562419573154644020) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513254010252492816) (lf 9371909876321398472788) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2056413) (lf 10738565132) (lf 2056413) (lf 2056413))) (node (node (lf 99516071190675) (lf 8412490000317058220056) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107974297) (lf 9150422830154240180278) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224362949183415074970) (lf 1035953265735155812) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408153) (lf 855775199403425830) (lf 3408153) (lf 3408153))) (node (node (lf 1269911) (lf 9371909843336049639448) (lf 1269911) (lf 1269911)) (node (lf 17114325179) (lf 9371810782835944980538) (lf 17114325179) (lf 17114325179)) (node (lf 57731139018789) (lf 1130534358420930582) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457353) (lf 108864805060676) (lf 3457353) (lf 3457353))) (node (node (lf 126456052375714) (lf 7896107278036934131756) (lf 126456052375714) (lf 126456052375714)) (node (lf 127008023044291) (lf 9150548936441364922432) (lf 127008023044291) (lf 127008023044291)) (node (lf 140753461969072) (lf 138000521297968) (lf 140753461969072) (lf 140753461969072)) (lf 3408255))) (node (node (node (lf 9740205143286557491204) (lf 116555346771979) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3959873587) (lf 900818888634728500) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 1035944469642133588) (lf 14295916691) (lf 14295916691)) (node (lf 141304358953199) (lf 747685509006147604) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10256777027746147745798) (lf 9371756720948718764056) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16711622809) (lf 8486403093894271664182) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451415) (lf 1130500272620437512) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162407) (lf 936857584882286662) (lf 3162407) (lf 3162407))) (node (node (lf 3422871587) (lf 1143997876692402200) (lf 3422871587) (lf 3422871587)) (node (lf 9445602263833815416992) (lf 8043744288718243676218) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 108203214782563847118798918) (lf 137999850668070) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359067) (lf 130856782774366) (lf 3359067) (lf 3359067))) (node (node (lf 101166882259080) (lf 8265105209906579554348) (lf 101166882259080) (lf 101166882259080)) (node (lf 57729796874249) (lf 9371972915721065496640) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023635) (lf 1130525565012131902) (lf 2023635) (lf 2023635)) (lf 900814488306286599)))) (node (node (node (node (lf 286727) (lf 98963160465419) (lf 286727) (lf 286727)) (node (lf 26941055082509) (lf 9150620983040286703660) (lf 26941055082509) (lf 26941055082509)) (node (lf 14631395522) (lf 9150548940839411433544) (lf 14631395522) (lf 14631395522)) (node (lf 8523800631) (lf 1130525566220091472) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473609) (lf 1026943867054456843) (lf 3288473609) (lf 3288473609)) (node (lf 103916265447573) (lf 8486484157588052852788) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641470535) (lf 9150621006130030886998) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260675) (lf 101165002719252) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462601) (lf 7896071238244798824472) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224218816401005428890) (lf 8412697182392592056374) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 193520556818512) (lf 1130525561656688652) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359031) (lf 11140923430) (lf 3359031) (lf 3359031))) (node (node (lf 11611185315) (lf 8043600165833586163756) (lf 11611185315) (lf 11611185315)) (node (lf 11953940559313576148996) (lf 9371972912422530613306) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1621353597059760200) (lf 1130517866685792292) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3391851))) (node (node (node (lf 2483101701) (lf 864793387331960843) (lf 2483101701) (lf 2483101701)) (node (lf 846773498580074636) (lf 9371765743541136310324) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465223) (lf 1035937872572366920) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161192) (lf 828753600028393480) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7748434236364146507923) (lf 136347495776263) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 1116991671688314932) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 1144034160576118874) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 101165808435226) (lf 3162383) (lf 3162383))) (node (node (lf 120409073868947) (lf 8043735262827291246616) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705591) (lf 1116992771199942710) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504023779) (lf 137999447932950) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 13289062470) (lf 3440961) (lf 3440961))) (node (node (lf 8412526040113556504708) (lf 9371783753541599313964) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 7896161332227578953792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438291535) (lf 1130512369530224682) (lf 69826438291535) (lf 69826438291535)) (lf 3375481))) (node (node (node (lf 13221666949) (lf 1035933474257109003) (lf 13221666949) (lf 13221666949)) (node (lf 1369121227842879504) (lf 8265006135112823734324) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1843409) (lf 981901274113589332) (lf 1843409) (lf 1843409)) (node (lf 2105533) (lf 93467883945996) (lf 2105533) (lf 2105533))) (node (node (lf 117108257235077) (lf 9371720692151699734552) (lf 117108257235077) (lf 117108257235077)) (node (lf 136902151184567) (lf 7896071254737473241142) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810651) (lf 1144039658134257764) (lf 1810651) (lf 1810651)) (node (lf 3195163) (lf 11812470832) (lf 3195163) (lf 3195163))) (node (node (lf 1826967) (lf 9371927857734559154200) (lf 1826967) (lf 1826967)) (node (lf 175926223028272) (lf 8265042167208377647162) (lf 175926223028272) (lf 175926223028272)) (node (lf 134155788370116) (lf 1130496975293464602) (lf 134155788370116) (lf 134155788370116)) (node (lf 3293515) (lf 7674755370644922777670) (lf 3293515) (lf 3293515))) (node (node (lf 12416589991) (lf 8486403088396713525292) (lf 12416589991) (lf 12416589991)) (node (lf 126458200129735) (lf 8486484164185122619456) (lf 126458200129735) (lf 126458200129735)) (node (lf 974899) (lf 138002266783818) (lf 974899) (lf 974899)) (lf 774702701744422923))) (node (node (node (lf 13490135177) (lf 1008923970718318603) (lf 13490135177) (lf 13490135177)) (node (lf 12148170915) (lf 8043735278220454035508) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 1144030862041235540) (lf 14698569923) (lf 14698569923)) (node (lf 9445881521099197104318) (lf 882793497827508244) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 100615582834835) (lf 8412535036313332006936) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638576050203) (lf 7896161326730020814902) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357932669026390) (lf 1130514566271811592) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3309863) (lf 114359947558992) (lf 3309863) (lf 3309863))) (node (node (lf 15235063971) (lf 7084360466799689891884) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 963872581952913466) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 138001461280830) (lf 131407143526567) (lf 131407143526567)) (lf 3539291)) (node (node (lf 58827831861283) (lf 9150548925446248644652) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912455614661) (lf 1116998268758081600) (lf 114912455614661) (lf 114912455614661)) (node (lf 2056371) (lf 1130517868833275972) (lf 2056371) (lf 2056371)) (lf 1035922479140667403)))) (node (node (node (node (lf 548899) (lf 837769590141796363) (lf 548899) (lf 548899)) (node (lf 97318390292645) (lf 9372062976718496792620) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832722117) (lf 981894677043822664) (lf 14832722117) (lf 14832722117)) (node (lf 17114800375) (lf 2007144) (lf 17114800375) (lf 17114800375))) (node (node (lf 1543675923) (lf 1144037459110920203) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 8412724202890844700724) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672278) (lf 9372062999808240975958) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3449251) (lf 8191237155624174780436) (lf 3449251) (lf 3449251))) (node (node (lf 101715631349897) (lf 8486367048604578218008) (lf 101715631349897) (lf 101715631349897)) (node (lf 12685107373) (lf 9371927874227233570870) (lf 12685107373) (lf 12685107373)) (node (lf 1153045214564942032) (lf 137999447916564) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359035) (lf 1071957877793341482) (lf 3359035) (lf 3359035))) (node (node (lf 125905692565667) (lf 819749697295401004) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295802051) (lf 1116994970223198266) (lf 14295802051) (lf 14295802051)) (node (lf 7181459531) (lf 1130500274633703462) (lf 7181459531) (lf 7181459531)) (lf 3539307))) (node (node (node (lf 4630618117) (lf 1035930175722176523) (lf 4630618117) (lf 4630618117)) (node (lf 7449485359) (lf 7896044232040197341236) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 1144024264971468872) (lf 6375989323) (lf 6375989323)) (node (lf 140754200477940) (lf 108860778528776) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 46732801122323) (lf 6641602569237720039448) (lf 46732801122323) (lf 46732801122323)) (node (lf 7010591510958326464662) (lf 7379535399074901999670) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558295504352788506) (lf 9150612004428334268512) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293455) (lf 104463939911706) (lf 3293455) (lf 3293455))) (node (node (lf 19059130388) (lf 954846691000483864) (lf 19059130388) (lf 19059130388)) (node (lf 106115691405495) (lf 7822284280641524072506) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504007331) (lf 138001058545686) (lf 15504007331) (lf 15504007331)) (node (lf 3178821) (lf 107764890763326) (lf 3178821) (lf 3178821))) (node (node (lf 10846928735012479320070) (lf 8043645201829859950636) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687899719) (lf 8486457142587358347328) (lf 56630687899719) (lf 56630687899719)) (node (lf 17047609574) (lf 1130525563669954602) (lf 17047609574) (lf 17047609574)) (lf 3473785))) (node (node (node (lf 319495) (lf 954873077803057163) (lf 319495) (lf 319495)) (node (lf 1450157) (lf 9150449850652492824628) (lf 1450157) (lf 1450157)) (node (lf 6107603027) (lf 8486511196778003169364) (lf 6107603027) (lf 6107603027)) (node (lf 1153058959936684220) (lf 12349177868) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 954846693886673028) (lf 7822230218754297856024) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953526453) (lf 8486367065097252634678) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 1144050653250650218) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 12349341800) (lf 3391773) (lf 3391773))) (node (node (lf 15100813465) (lf 9371954879332323426328) (lf 15100813465) (lf 15100813465)) (node (lf 21475369008) (lf 9371846811632964010042) (lf 21475369008) (lf 21475369008)) (node (lf 1892455) (lf 1130511268944838682) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 13288407110) (lf 3375445) (lf 3375445))) (node (node (lf 11879620745) (lf 7896161321232462676012) (lf 11879620745) (lf 11879620745)) (node (lf 57729259987013) (lf 8412724209487914467392) (lf 57729259987013) (lf 57729259987013)) (node (lf 1666396739890462770) (lf 16443179112) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1026904284635267083))) (node (node (node (lf 352267) (lf 1035945568885194763) (lf 352267) (lf 352267)) (node (lf 12282388627) (lf 954862084163272756) (lf 12282388627) (lf 12282388627)) (node (lf 186922681647124) (lf 981902373625217110) (lf 186922681647124) (lf 186922681647124)) (node (lf 17249067201) (lf 999887088139354132) (lf 17249067201) (lf 17249067201))) (node (node (lf 118209782161559) (lf 9371765728147973521432) (lf 118209782161559) (lf 118209782161559)) (node (lf 1414162721943142426) (lf 8486457137089800208438) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321435) (lf 1130534357481406472) (lf 15101321435) (lf 15101321435)) (node (lf 3326251) (lf 1071978767843180638) (lf 3326251) (lf 3326251))) (node (node (lf 12013887651) (lf 8043591158634331406380) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 8486484160886587736122) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 138002669240400) (lf 131407143297191) (lf 131407143297191)) (lf 3375457)) (node (node (lf 102815948431523) (lf 9150566939844758159404) (lf 102815948431523) (lf 102815948431523)) (node (lf 936859236700815496) (lf 8043735289215570313288) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9224480056518695862450) (lf 1130534361507938372) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1116987273641295883)))) (node (node (node (node (lf 1597573) (lf 1008906378532012043) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 7822239241346715402292) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027366541) (lf 8486511190180933402696) (lf 14027366541) (lf 14027366541)) (node (lf 17114783975) (lf 1130534363252768862) (lf 17114783975) (lf 17114783975))) (node (node (lf 10134659219) (lf 125351439925259) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 9371954894725486215220) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976533143) (lf 9150593986731289870426) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 130851816718356) (lf 3178761) (lf 3178761))) (node (node (lf 828750302635278472) (lf 7822320290746845429784) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 864795044787683500) (lf 9150593966940080570422) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1153045214564843680) (lf 138001058529300) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3506491) (lf 122057199960106) (lf 3506491) (lf 3506491))) (node (node (lf 15369347237) (lf 7379535393577343860780) (lf 15369347237) (lf 15369347237)) (node (lf 15369576645) (lf 7896107289032050409536) (lf 15369576645) (lf 15369576645)) (node (lf 13355938164155175485482) (lf 1130514568285077542) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3342703))) (node (node (node (lf 9463472261) (lf 1116994970222805003) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 8486340042399976734772) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 8412679184486756958292) (lf 7449862223) (lf 7449862223)) (node (lf 2089211) (lf 81373255860236) (lf 2089211) (lf 2089211))) (node (node (lf 3556941829) (lf 7379472332187444281368) (lf 3556941829) (lf 3556941829)) (node (lf 9076653869361651826838) (lf 8264979114614571089974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 9371981940512506298464) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227927) (lf 855774099891798052) (lf 3227927) (lf 3227927))) (node (node (lf 1319067) (lf 8265105198911463276568) (lf 1319067) (lf 1319067)) (node (lf 140200686117047) (lf 8412580091001303466042) (lf 140200686117047) (lf 140200686117047)) (node (lf 6778806341) (lf 1130514567211335702) (lf 6778806341) (lf 6778806341)) (node (lf 3227975) (lf 114361960628286) (lf 3227975) (lf 3227975))) (node (node (lf 88859811120685952352403462) (lf 864785693569187884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768226848774) (lf 8043744292016778559552) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17248690353) (lf 1130512369932877872) (lf 17248690353) (lf 17248690353)) (lf 3219847))) (node (node (node (lf 40133852274697) (lf 109958276907015) (lf 40133852274697) (lf 40133852274697)) (node (lf 3691421747) (lf 8043681235024925491252) (lf 3691421747) (lf 3691421747)) (node (lf 6107586627) (lf 8486529211176512684116) (lf 6107586627) (lf 6107586627)) (node (lf 1720444884563640414) (lf 130851279847436) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 954862087250813060) (lf 8412526029114077249560) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 136901614280857) (lf 7896107283534492270646) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332690001999) (lf 137999447818248) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522845) (lf 891820489096872004) (lf 3522845) (lf 3522845))) (node (node (lf 1335331) (lf 9371972893730832941080) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595545776) (lf 8486457139288823463994) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029942616103) (lf 1130525562596212762) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539285) (lf 130855440597066) (lf 3539285) (lf 3539285))) (node (node (lf 101166882275492) (lf 8486457131592242069548) (lf 101166882275492) (lf 101166882275492)) (node (lf 57729259986953) (lf 9371954901322555981888) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007251) (lf 1130512370872401982) (lf 2007251) (lf 2007251)) (lf 1143997876691730443))) (node (node (node (lf 9887652990688889487364) (lf 1144031961552699403) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1482805) (lf 8265105214304626065460) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 8486511197877514797142) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105569) (lf 828752501322055700) (lf 2105569) (lf 2105569))) (node (node (lf 14429905047) (lf 7896044216647034552344) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648939) (lf 8043744286519220420662) (lf 103916399648939) (lf 103916399648939)) (node (lf 140202699612375) (lf 1130493675819008012) (lf 140202699612375) (lf 140202699612375)) (node (lf 3309873) (lf 792723701350400036) (lf 3309873) (lf 3309873))) (node (node (lf 55528894275619) (lf 810742498040643628) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235342531) (lf 8412724206189379584058) (lf 15235342531) (lf 15235342531)) (node (lf 1071983720075411622) (lf 16442982504) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3514795)) (node (node (lf 102266125508770) (lf 1008900881645305900) (lf 102266125508770) (lf 102266125508770)) (node (lf 1663051) (lf 954873079279550536) (lf 1663051) (lf 1663051)) (node (lf 2007221) (lf 1130525565549002822) (lf 2007221) (lf 2007221)) (lf 819754091852234763))))) (node (node (node (node (node (lf 155653) (lf 1026919677798285319) (lf 155653) (lf 155653)) (node (lf 3288703019) (lf 9150611975841031946284) (lf 3288703019) (lf 3288703019)) (node (lf 12175328519692063694858) (lf 8412679177889687191624) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8121147447) (lf 1130525565817438282) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 1117012562409111563) (lf 1140957193) (lf 1140957193)) (node (lf 101716973740181) (lf 9371909858729212428340) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002017000365523092) (lf 9150611998930776129622) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195139) (lf 828759098391920660) (lf 3195139) (lf 3195139))) (node (node (lf 153933305790472) (lf 9371783742546483036184) (lf 153933305790472) (lf 153933305790472)) (node (lf 9224227824150620029098) (lf 9150548930943806783542) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 1130512367516958732) (lf 1843297) (lf 1843297)) (node (lf 3473717) (lf 8191210143922015158310) (lf 3473717) (lf 3473717))) (node (node (lf 10773348927599370608674) (lf 7379517379178834346028) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 46734143692867) (lf 8486529196882861523002) (lf 46734143692867) (lf 46734143692867)) (node (lf 57731273498697) (lf 1130500274499485732) (lf 57731273498697) (lf 57731273498697)) (lf 3457383))) (node (node (node (lf 1089541) (lf 100062672109579) (lf 1089541) (lf 1089541)) (node (lf 792728653582860428) (lf 8486322028001467220020) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120959836651660) (lf 1026930673317609544) (lf 120959836651660) (lf 120959836651660)) (node (lf 16577650871) (lf 936836692550746120) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 1117019159478976523) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 1035926877456089140) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108007568553853078) (lf 9150621008329054142554) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178765) (lf 108861718052886) (lf 3178765) (lf 3178765))) (node (node (lf 12550627475) (lf 900803495471939608) (lf 12550627475) (lf 12550627475)) (node (lf 35738356211759) (lf 9371972910223507357750) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181492323) (lf 134700107366420) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 11812012080) (lf 3350935) (lf 3350935))) (node (node (lf 125906229502117) (lf 8486340038001930223660) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295801989) (lf 900825485704495168) (lf 14295801989) (lf 14295801989)) (node (lf 69826438324327) (lf 138001058709546) (lf 69826438324327) (lf 69826438324327)) (lf 3506547))) (node (node (node (lf 11074117765) (lf 1008911876090232843) (lf 11074117765) (lf 11074117765)) (node (lf 35737416605713) (lf 7822284277342989189172) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396644407632502259728) (lf 8265123246295321624660) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056381) (lf 999887087602483212) (lf 2056381) (lf 2056381))) (node (node (lf 117108257235091) (lf 8486276976612030644248) (lf 117108257235091) (lf 117108257235091)) (node (lf 136901614297269) (lf 9371783759039157452854) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956382669815962) (lf 9150621013826612281444) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3424537) (lf 11141382182) (lf 3424537) (lf 3424537))) (node (node (lf 1564827) (lf 8265123213309972791320) (lf 1564827) (lf 1564827)) (node (lf 17114325175) (lf 7822320309438543102010) (lf 17114325175) (lf 17114325175)) (node (lf 6778560549) (lf 137999447965722) (lf 6778560549) (lf 6778560549)) (node (lf 3490121) (lf 114362363281476) (lf 3490121) (lf 3490121))) (node (node (lf 11879637157) (lf 8043681230626878980140) (lf 11879637157) (lf 11879637157)) (node (lf 117661167575234) (lf 9371909865326282195008) (lf 117661167575234) (lf 117661167575234)) (node (lf 17181573296) (lf 1130534360165761072) (lf 17181573296) (lf 17181573296)) (lf 3441023))) (node (node (node (lf 9740205143287027277830) (lf 1117009263874179083) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3691405347) (lf 9150485879449511854132) (lf 3691405347) (lf 3691405347)) (node (lf 14698602707) (lf 9150621005030519259220) (lf 14698602707) (lf 14698602707)) (node (lf 9445881521099734106334) (lf 792721505279934484) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 84023517546404981246148614) (lf 6863008534118911098904) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9150449853405433594008) (lf 900819988146356278) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 69825364451407) (lf 138001058430984) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211559) (lf 13288865862) (lf 3211559) (lf 3211559))) (node (node (lf 11208532131) (lf 9372062965723380514840) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 8265105217603160948794) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 138000119103530) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391835) (lf 15972810856) (lf 3391835) (lf 3391835))) (node (node (lf 1400875) (lf 8412679162496524402732) (lf 1400875) (lf 1400875)) (node (lf 12101532530700077023300) (lf 1035933474525855808) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 2023603) (lf 138001460822078) (lf 2023603) (lf 2023603)) (lf 900814488306286603)))) (node (node (node (node (lf 286731) (lf 1116991671687872523) (lf 286731) (lf 286731)) (node (lf 3288703013) (lf 9371981911925203976236) (lf 3288703013) (lf 3288703013)) (node (lf 14027415749) (lf 9371909869724328706120) (lf 14027415749) (lf 14027415749)) (node (lf 7986798679) (lf 138002668781648) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957257) (lf 1035951066443415563) (lf 5435957257) (lf 5435957257)) (node (lf 101716973625493) (lf 981883681927544884) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641470487) (lf 9371981935014948159574) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293443) (lf 7231979442191768993812) (lf 3293443) (lf 3293443))) (node (node (lf 88520954912905) (lf 8043645190834743672856) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227823600260169882) (lf 8486484158687564480566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 193520556818512) (lf 1130534357749841932) (lf 193520556818512) (lf 193520556818512)) (node (lf 3408183) (lf 96768432144426) (lf 3408183) (lf 3408183))) (node (node (lf 12148056227) (lf 8264961094718503436332) (lf 12148056227) (lf 12148056227)) (node (lf 13490495683) (lf 1035930175990972474) (lf 13490495683) (lf 13490495683)) (node (lf 7449960547) (lf 1130525563267301412) (lf 7449960547) (lf 7449960547)) (lf 3441003))) (node (node (node (lf 4630585349) (lf 981886979388424203) (lf 4630585349) (lf 4630585349)) (node (lf 3288719403) (lf 7084387492795500675124) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 9150620998433449492552) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161192) (lf 12349145096) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1220629) (lf 136347495776267) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 1144013269855191092) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275530) (lf 9372063002007264231514) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211535) (lf 10738679834) (lf 3211535) (lf 3211535))) (node (node (lf 119859250946194) (lf 8265096191712208519192) (lf 119859250946194) (lf 119859250946194)) (node (lf 69823216705583) (lf 1144014369366818870) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369789635) (lf 1130494776001740822) (lf 15369789635) (lf 15369789635)) (node (lf 3506497) (lf 108864000032838) (lf 3506497) (lf 3506497))) (node (node (lf 1368103) (lf 7379562415175108132908) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 8043735284817523802176) (lf 1630279) (lf 1630279)) (node (lf 69826438291503) (lf 1130514568553513002) (lf 69826438291503) (lf 69826438291503)) (lf 3408249))) (node (node (node (lf 13221798021) (lf 105560230330379) (lf 13221798021) (lf 13221798021)) (node (lf 1369129474381430800) (lf 8412580087702768582708) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 15101206729) (lf 9150566961834990714964) (lf 15101206729) (lf 15101206729)) (node (lf 2007261) (lf 765688909446594572) (lf 2007261) (lf 2007261))) (node (node (lf 117110136316053) (lf 6862999526919656341528) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639129) (lf 8043645207327418089526) (lf 12416639129) (lf 12416639129)) (node (lf 15101305045) (lf 9372063007504822370404) (lf 15101305045) (lf 15101305045)) (node (lf 3244315) (lf 104465953980478) (lf 3244315) (lf 3244315))) (node (node (lf 1827007) (lf 8412724187497681911832) (lf 1827007) (lf 1827007)) (node (lf 21475369022) (lf 8412616119798322495546) (lf 21475369022) (lf 21475369022)) (node (lf 134155788370084) (lf 1130500273828397082) (lf 134155788370084) (lf 134155788370084)) (node (lf 3178833) (lf 8191264204709729747014) (lf 3178833) (lf 3178833))) (node (node (lf 11879637129) (lf 900814490588217388) (lf 11879637129) (lf 11879637129)) (node (lf 126458200121538) (lf 981890278997311552) (lf 126458200121538) (lf 126458200121538)) (node (lf 811091) (lf 2007224) (lf 811091) (lf 811091)) (lf 864774695634010123))) (node (node (node (lf 109961364447364) (lf 1026938369496236039) (lf 109961364447364) (lf 109961364447364)) (node (lf 12148170899) (lf 8265096207105371308084) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 9372062998708729348180) (lf 14698569875) (lf 14698569875)) (node (lf 17249067257) (lf 891800697082265620) (lf 17249067257) (lf 17249067257))) (node (node (lf 118207768879251) (lf 8486322012608304431128) (lf 118207768879251) (lf 118207768879251)) (node (lf 1414164371814629418) (lf 8043735279319965663286) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12913288357382577635406) (lf 16442785800) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3195179) (lf 14899478622) (lf 3195179) (lf 3195179))) (node (node (lf 11476983971) (lf 7379508371979579588652) (lf 11476983971) (lf 11476983971)) (node (lf 5570617411) (lf 9371909862027747311674) (lf 5570617411) (lf 5570617411)) (node (lf 127008828350631) (lf 138001863934020) (lf 127008828350631) (lf 127008828350631)) (lf 3277151)) (node (node (lf 90067113590792198824411146) (lf 9371909854331165917228) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614601) (lf 1144019866924957760) (lf 114912455614601) (lf 114912455614601)) (node (lf 1859795) (lf 16443277380) (lf 1859795) (lf 1859795)) (lf 94565113888775)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864791188308672523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511147) (lf 6863008549512073887796) (lf 103915728511147) (lf 103915728511147)) (node (lf 13624713357) (lf 9150566955237920948296) (lf 13624713357) (lf 13624713357)) (node (lf 16712130791) (lf 2056296) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 1035953265466703879) (lf 1812111379) (lf 1812111379)) (node (lf 9002857884217955877012) (lf 8486511179185817124916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104419007622332438) (lf 8412724223781565628506) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3514795) (lf 111060607123476) (lf 3514795) (lf 3514795))) (node (node (lf 6789122479188201341064) (lf 864774698452910104) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953559221) (lf 8412724203990356328502) (lf 12953559221) (lf 12953559221)) (node (lf 1013431976714698912) (lf 1103472078591655956) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391803) (lf 104465013653546) (lf 3391803) (lf 3391803))) (node (node (lf 125906229436579) (lf 9150404810258172526636) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369543875) (lf 1144016568390074426) (lf 15369543875) (lf 15369543875)) (node (lf 7181459499) (lf 138001058676774) (lf 7181459499) (lf 7181459499)) (lf 3244399))) (node (node (node (lf 2483200005) (lf 102261695397895) (lf 2483200005) (lf 2483200005)) (node (lf 3154468903) (lf 8043618184630142189620) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 9372062992111659581512) (lf 7449731147) (lf 7449731147)) (node (lf 1153058410315284664) (lf 114358336749576) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3556974613) (lf 6715389545532692463640) (lf 3556974613) (lf 3556974613)) (node (lf 9076653869361651925158) (lf 7822257256844736544822) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287405265141786) (lf 9371972933313251541088) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326223) (lf 122056126218266) (lf 3326223) (lf 3326223))) (node (node (lf 19059130380) (lf 9150539907251877609496) (lf 19059130380) (lf 19059130380)) (node (lf 12953575611) (lf 7896071256936496496698) (lf 12953575611) (lf 12953575611)) (node (lf 1035953273856082082) (lf 1130507970141470742) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227973) (lf 108864402407486) (lf 3227973) (lf 3227973))) (node (node (lf 10847144907794593103878) (lf 8265006130714777223212) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687883331) (lf 954868681233039424) (lf 56630687883331) (lf 56630687883331)) (node (lf 17248936145) (lf 1130534359763107882) (lf 17248936145) (lf 17248936145)) (lf 3506553))) (node (node (node (lf 581639) (lf 1026930672914726919) (lf 581639) (lf 581639)) (node (lf 12953460909) (lf 9371810779537410097204) (lf 12953460909) (lf 12953460909)) (node (lf 6107619411) (lf 1008922871877861460) (lf 6107619411) (lf 6107619411)) (node (lf 2089087) (lf 1071957875780075532) (lf 2089087) (lf 2089087))) (node (node (lf 954862087250813074) (lf 7896017195049270280216) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 106115288703129) (lf 864791191127326774) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332690034775) (lf 1130480481410842632) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440925) (lf 891817190561988670) (lf 3440925) (lf 3440925))) (node (node (lf 15101075617) (lf 8486529178191163850776) (lf 15101075617) (lf 15101075617)) (node (lf 106115691389105) (lf 8043735281518988918842) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273482311) (lf 1130512368456482842) (lf 57731273482311) (lf 57731273482311)) (node (lf 3391829) (lf 8191291228506517274698) (lf 3391829) (lf 3391829))) (node (node (lf 12416491657) (lf 8043735273822407524396) (lf 12416491657) (lf 12416491657)) (node (lf 40136939708425) (lf 8486511185782886891584) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023669) (lf 16845832296) (lf 2023669) (lf 2023669)) (lf 1035911484024225803))) (node (node (node (lf 614411) (lf 117654858416135) (lf 614411) (lf 614411)) (node (lf 12550824099) (lf 9150539922645040398388) (lf 12550824099) (lf 12550824099)) (node (lf 1531270608053633044) (lf 9150566962934502342742) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105593) (lf 87970863185940) (lf 2105593) (lf 2105593))) (node (node (lf 12282159251) (lf 7084387477402337886232) (lf 12282159251) (lf 12282159251)) (node (lf 105016045559987) (lf 954863183674900534) (lf 105016045559987) (lf 105016045559987)) (node (lf 140202833862871) (lf 1130485979237498892) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178801) (lf 93469494558756) (lf 3178801) (lf 3178801))) (node (node (lf 15235113123) (lf 8264952087519248678956) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 981886980462428218) (lf 15235326147) (lf 15235326147)) (node (lf 135805189808295) (lf 2007200) (lf 135805189808295) (lf 135805189808295)) (lf 3408225)) (node (node (lf 102266125508770) (lf 9371927868729675431980) (lf 102266125508770) (lf 102266125508770)) (node (lf 110514207752328) (lf 8265096218100487585864) (lf 110514207752328) (lf 110514207752328)) (node (lf 2040053) (lf 1130514570432561222) (lf 2040053) (lf 2040053)) (lf 1144008871808172039)))) (node (node (node (node (lf 1335443) (lf 1026920777309929479) (lf 1335443) (lf 1335443)) (node (lf 103915460059277) (lf 7896026217641687826484) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832771213) (lf 1008916274808094792) (lf 14832771213) (lf 14832771213)) (node (lf 17114783959) (lf 138004682096744) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403094675) (lf 1117018059967332359) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 8486529193584326639668) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568553951430) (lf 8486529214475047567450) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3211529) (lf 101165808402454) (lf 3211529) (lf 3211529))) (node (node (lf 828750302635262088) (lf 7896107267041817853976) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564735) (lf 9371954895824997842998) (lf 1564735) (lf 1564735)) (node (lf 1153045214430625952) (lf 1130507970007253012) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3522875) (lf 11409358890) (lf 3522875) (lf 3522875))) (node (node (lf 12148056197) (lf 7822257251347178405932) (lf 12148056197) (lf 12148056197)) (node (lf 125908377215173) (lf 8043681241621995257920) (lf 125908377215173) (lf 125908377215173)) (node (lf 876645) (lf 1130525563401519142) (lf 876645) (lf 876645)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 1144016568389681163) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 837768493851426868) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 8486466160781729382484) (lf 1712209) (lf 1712209)) (node (lf 2056411) (lf 84671790792716) (lf 2056411) (lf 2056411))) (node (node (lf 5704425477) (lf 7822194189957278826520) (lf 5704425477) (lf 5704425477)) (node (lf 9076653868811560468630) (lf 8412553067204515938358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 1117015860944126048) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277079) (lf 11007164452) (lf 3277079) (lf 3277079))) (node (node (lf 1319063) (lf 8412679151501408124952) (lf 1319063) (lf 1319063)) (node (lf 17114341567) (lf 8486367067296275890234) (lf 17114341567) (lf 17114341567)) (node (lf 6778806309) (lf 1130517865746268182) (lf 6778806309) (lf 6778806309)) (node (lf 3260743) (lf 122058542137406) (lf 3260743) (lf 3260743))) (node (node (lf 12282290339) (lf 9150449846254446313516) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768159698950) (lf 8412679173491640680512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17181819088) (lf 1130514568956166192) (lf 17181819088) (lf 17181819088)) (lf 3416479))) (node (node (node (lf 9739988966106397196292) (lf 109958276907019) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3959857203) (lf 8265042163909842763828) (lf 3959857203) (lf 3959857203)) (node (lf 14430150867) (lf 1026937270387376212) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884563640382) (lf 720658413683654676) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1237015) (lf 8486313005409049673752) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 8043681236124437119030) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 1130493675550572552) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178789) (lf 13154648132) (lf 3178789) (lf 3178789))) (node (node (lf 2617548835) (lf 1035911484293300248) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933595545760) (lf 954865382698156090) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731273252903) (lf 137999044902938) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359063) (lf 122059750096976) (lf 3359063) (lf 3359063))) (node (node (lf 96768164659336) (lf 954857686116761644) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729796874309) (lf 8486529200181396406336) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007219) (lf 1130514569895690302) (lf 2007219) (lf 2007219)) (lf 810742494416699403))) (node (node (node (lf 11610988677) (lf 1008926169741606923) (lf 11610988677) (lf 11610988677)) (node (lf 169328347856932) (lf 8412679166894570913844) (lf 169328347856932) (lf 169328347856932)) (node (lf 121510330671253) (lf 1008923971389489238) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105537) (lf 8191093040436098662420) (lf 2105537) (lf 2105537))) (node (node (lf 963870386017198226) (lf 8264979098121896673304) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 103916399583387) (lf 8265105215404137693238) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967070935) (lf 1130494775330652172) (lf 14967070935) (lf 14967070935)) (node (lf 3326257) (lf 104464611000356) (lf 3326257) (lf 3326257))) (node (node (lf 29140078338053) (lf 9150395803058917769260) (lf 29140078338053) (lf 29140078338053)) (node (lf 14161633475) (lf 8486511182484352008250) (lf 14161633475) (lf 14161633475)) (node (lf 1108012517094375590) (lf 16845635688) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539297)) (node (node (lf 12483649698) (lf 9150593961442522431532) (lf 12483649698) (lf 12483649698)) (node (lf 50033081278531) (lf 9150539933640156676168) (lf 50033081278531) (lf 50033081278531)) (node (lf 2023543) (lf 138001997692998) (lf 2023543) (lf 2023543)) (lf 837768490630152203))))) (node (node (node (node (node (lf 286725) (lf 1026919677798285323) (lf 286725) (lf 286725)) (node (lf 24741897609229) (lf 9371972904725949218860) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385788735498) (lf 8486466154184659615816) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523800679) (lf 138002266128458) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473613) (lf 1144034160575987723) (lf 3288473613) (lf 3288473613)) (node (lf 99517816152213) (lf 8265123228703135580212) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653250196) (lf 9371972927815693402198) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227907) (lf 882806691967041556) (lf 3227907) (lf 3227907))) (node (node (lf 153933305774088) (lf 7379562404179991855128) (lf 153933305774088) (lf 153933305774088)) (node (lf 9224227824150620029082) (lf 9371909859828724056118) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 193520556818512) (lf 1130517865075179532) (lf 193520556818512) (lf 193520556818512)) (node (lf 3506485) (lf 108862791794726) (lf 3506485) (lf 3506485))) (node (node (lf 10773348923200854310916) (lf 7822239236948668891180) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042054213) (lf 1026922976736215098) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755017) (lf 138001058660388) (lf 66527500755017) (lf 66527500755017)) (lf 3178857))) (node (node (node (lf 872488965) (lf 1116992771199516683) (lf 872488965) (lf 872488965)) (node (lf 846773498580123788) (lf 819754095341912116) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 120960239304844) (lf 9150611991234194735176) (lf 120960239304844) (lf 120960239304844)) (node (lf 9372063017957162926262) (lf 10738532360) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12013756563) (lf 1144040757645852679) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503480342) (lf 9150620987438333214772) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798001593970114710) (lf 9371981937213971415130) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 10067181590) (lf 3195149) (lf 3195149))) (node (node (lf 14698111123) (lf 9150485864056349065240) (lf 14698111123) (lf 14698111123)) (node (lf 69823350956087) (lf 1035927976967716918) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913024067) (lf 137998642249748) (lf 6913024067) (lf 6913024067)) (node (lf 3375425) (lf 12752191550) (lf 3375425) (lf 3375425))) (node (node (lf 125905692565637) (lf 837764095804915756) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543813) (lf 9150485886046581620800) (lf 15369543813) (lf 15369543813)) (node (lf 61030076833839) (lf 1130507971483648042) (lf 61030076833839) (lf 61030076833839)) (lf 3539315))) (node (node (node (lf 13221601413) (lf 1026926274868150283) (lf 13221601413) (lf 13221601413)) (node (lf 11215908654132681342992) (lf 7896071253637961613364) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101206729) (lf 8412697198885266473044) (lf 15101206729) (lf 15101206729)) (node (lf 2105589) (lf 90169349013516) (lf 2105589) (lf 2105589))) (node (node (lf 117110136283283) (lf 774702705905336344) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526455) (lf 7379562420672666271798) (lf 12953526455) (lf 12953526455)) (node (lf 15101305051) (lf 9371981942711529554020) (lf 15101305051) (lf 15101305051)) (node (lf 3490073) (lf 11409817642) (lf 3490073) (lf 3490073))) (node (node (lf 1826971) (lf 8412697165899917639704) (lf 1826971) (lf 1826971)) (node (lf 1144019871287689398) (lf 7896107285733515526202) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 13134550210374361710628) (lf 1130493676758532122) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3195211) (lf 122058944790596) (lf 3195211) (lf 3195211))) (node (node (lf 12416508069) (lf 8265042159511796252716) (lf 12416508069) (lf 12416508069)) (node (lf 126457260597442) (lf 8265123235300205346880) (lf 126457260597442) (lf 126457260597442)) (node (lf 974947) (lf 138001461477438) (lf 974947) (lf 974947)) (lf 3506559))) (node (node (node (lf 10268778629) (lf 1144030862041055239) (lf 10268778629) (lf 10268778629)) (node (lf 12282405043) (lf 9371846808334429126708) (lf 12282405043) (lf 12282405043)) (node (lf 14430134467) (lf 9371981933915436531796) (lf 14430134467) (lf 14430134467)) (node (lf 9445881521099734106302) (lf 101165808386068) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10256777044238822162438) (lf 7084369463003828371480) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1531963) (lf 9150485880549023481910) (lf 1531963) (lf 1531963)) (node (lf 69825364418639) (lf 1130507969201946632) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227943) (lf 108862389420102) (lf 3227943) (lf 3227943))) (node (node (lf 11476967587) (lf 6715425585324827770924) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 8412679170193105797178) (lf 4765294659) (lf 4765294659)) (node (lf 108203214755541699262988326) (lf 138000521756720) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3440987)) (node (node (lf 32438747504683) (lf 8486466138791496826924) (lf 32438747504683) (lf 32438747504683)) (node (lf 12101532526851584983048) (lf 9150620994035402981440) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 2056419) (lf 1130534361105285182) (lf 2056419) (lf 2056419)) (lf 1026915279751708679)))) (node (node (node (node (lf 286739) (lf 1144013269854748679) (lf 286739) (lf 286739)) (node (lf 3288702989) (lf 1116987273641803820) (lf 3288702989) (lf 3288702989)) (node (lf 14832771275) (lf 8265123239698251857992) (lf 14832771275) (lf 14832771275)) (node (lf 7986798647) (lf 1130534362313244752) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436219409) (lf 123152416636939) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424759972) (lf 9150566944242804670516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641372183) (lf 1117010363385987158) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 104463537258516) (lf 3318163) (lf 3318163))) (node (node (lf 101715631349909) (lf 8265006119719660945432) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953559227) (lf 981884781439172662) (lf 12953559227) (lf 12953559227)) (node (lf 23623114832) (lf 1130485979774369812) (lf 23623114832) (lf 23623114832)) (node (lf 3424567) (lf 792726999885283370) (lf 3424567) (lf 3424567))) (node (node (lf 15369281699) (lf 8412535047308448284716) (lf 15369281699) (lf 15369281699)) (node (lf 117111478853827) (lf 9150620990736868098106) (lf 117111478853827) (lf 117111478853827)) (node (lf 7449960523) (lf 1130534359360454692) (lf 7449960523) (lf 7449960523)) (lf 3457387))) (node (node (node (lf 1409392645) (lf 1026922976333217799) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 7379535397975390371892) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 9371981927318366765128) (lf 7449747535) (lf 7449747535)) (node (lf 25233924214) (lf 104462731952136) (lf 25233924214) (lf 25233924214))) (node (node (lf 3556941843) (lf 139646433312779) (lf 3556941843) (lf 3556941843)) (node (lf 101717107859607) (lf 9372062981116543303732) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275482) (lf 8486529217773582450784) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244303) (lf 999887088542007322) (lf 3244303) (lf 3244303))) (node (node (lf 1812111373) (lf 8412670144302153367576) (lf 1812111373) (lf 1812111373)) (node (lf 11732696719620923899950) (lf 9372062982216054931510) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 15369789603) (lf 1130496975025029142) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 111063023288394) (lf 3522881) (lf 3522881))) (node (node (lf 56628540137507) (lf 7822284272944942678060) (lf 56628540137507) (lf 56628540137507)) (node (lf 47833655337027) (lf 8265096213702441074752) (lf 47833655337027) (lf 47833655337027)) (node (lf 13503516619794991923246) (lf 1130517867088445482) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3424633))) (node (node (node (lf 73735) (lf 1144019866924613643) (lf 73735) (lf 73735)) (node (lf 1369129474381414416) (lf 8486367063997741006900) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1728595) (lf 9371927890719907987540) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 96766418878476) (lf 2007229) (lf 2007229))) (node (node (lf 117110136283269) (lf 7084360455804573614104) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711622839) (lf 8265006136212335362102) (lf 16711622839) (lf 16711622839)) (node (lf 1843421) (lf 1117019159479009382) (lf 1843421) (lf 1843421)) (node (lf 3277083) (lf 107764488863812) (lf 3277083) (lf 3277083))) (node (node (lf 999903581619568790) (lf 8486511163792654336024) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 175926223028272) (lf 900822187169611834) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099004218327990436) (lf 138001058578458) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244369) (lf 114362497499206) (lf 3244369) (lf 3244369))) (node (node (lf 12416508041) (lf 9150485875051465343020) (lf 12416508041) (lf 12416508041)) (node (lf 1646665) (lf 9150566950839874437184) (lf 1646665) (lf 1646665)) (node (lf 811059) (lf 2056376) (lf 811059) (lf 811059)) (lf 900803493189844999))) (node (node (node (lf 106507) (lf 1026938369496236043) (lf 106507) (lf 106507)) (node (lf 12550856883) (lf 8412670159695316156468) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 8412697199984778100822) (lf 1744981) (lf 1744981)) (node (lf 2105599) (lf 936836693356052500) (lf 2105599) (lf 2105599))) (node (node (lf 12282175639) (lf 819738702179123224) (lf 12282175639) (lf 12282175639)) (node (lf 1414164371814629402) (lf 8265096208204882935862) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195735) (lf 16845438984) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244331) (lf 1310824) (lf 3244331) (lf 3244331))) (node (node (lf 12013854883) (lf 7822230229749414133804) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 8265123232001670463546) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941383) (lf 138001998151750) (lf 135805726941383) (lf 135805726941383)) (lf 3318163)) (node (node (lf 90068884478223274941366282) (lf 8412697176895033917484) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455598217) (lf 9372062987713613070400) (lf 114912455598217) (lf 114912455598217)) (node (lf 1859763) (lf 16845930564) (lf 1859763) (lf 1859763)) (lf 94565113888779)))) (node (node (node (node (lf 1204357) (lf 954863182198259719) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 7084369478396991160372) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832722061) (lf 9371927884122838220872) (lf 14832722061) (lf 14832722061)) (node (lf 16712130775) (lf 16846274670) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812127763) (lf 1035953265466703883) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424645268) (lf 1008905279691817012) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856248573974) (lf 8486511200076538052698) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3547567) (lf 122055723565076) (lf 3547567) (lf 3547567))) (node (node (lf 828750302635278484) (lf 9150449835259330035736) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953559213) (lf 8486511180285328752694) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564941984) (lf 1103478675661520916) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440955) (lf 111062083518506) (lf 3440955) (lf 3440955))) (node (node (lf 12148121765) (lf 9371765739143089799212) (lf 12148121765) (lf 12148121765)) (node (lf 125908377182403) (lf 9372062984415078187066) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181262891) (lf 1130507971215212582) (lf 7181262891) (lf 7181262891)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 102261695397899) (lf 4630683653) (lf 4630683653)) (node (lf 4228243499) (lf 8264979113515059462196) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 8043744303011894837332) (lf 6375989319) (lf 6375989319)) (node (lf 1153058410315284664) (lf 122054918258696) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5704458261) (lf 6862963498122637312024) (lf 5704458261) (lf 5704458261)) (node (lf 9076653869361651925142) (lf 7896044233139708969014) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 1035951066711900256) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 10335617050) (lf 3162391) (lf 3162391))) (node (node (lf 156132396138508) (lf 9371900836136794882072) (lf 156132396138508) (lf 156132396138508)) (node (lf 140200686117051) (lf 8043645209526441345082) (lf 140200686117051) (lf 140200686117051)) (node (lf 1876069) (lf 1130511268676403222) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 8191246185913173721150) (lf 3162439) (lf 3162439))) (node (node (lf 10847144912192639614982) (lf 8412580083304722071596) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98530627489893313900199942) (lf 9150539929242110165056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17248936113) (lf 138001058758704) (lf 17248936113) (lf 17248936113)) (lf 3539321))) (node (node (node (lf 1122313) (lf 1026930672914726923) (lf 1122313) (lf 1122313)) (node (lf 1581233) (lf 7822320306140008218676) (lf 1581233) (lf 1581233)) (node (lf 5839151171) (lf 9150593983432754987092) (lf 5839151171) (lf 5839151171)) (node (lf 69826975096895) (lf 104463000387596) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 7822230218758660702340) (lf 8043591147639215128600) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622745) (lf 9150449851752004452406) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034767) (lf 1130485978969063432) (lf 53332690034767) (lf 53332690034767)) (node (lf 3473693) (lf 12751994942) (lf 3473693) (lf 3473693))) (node (node (lf 123708011454617) (lf 1026904285038542872) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115288670369) (lf 8265096210403906191418) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273482279) (lf 1130514567479771162) (lf 57731273482279) (lf 57731273482279)) (node (lf 3424597) (lf 122059347443786) (lf 3424597) (lf 3424597))) (node (node (lf 12416589961) (lf 8265096202707324796972) (lf 12416589961) (lf 12416589961)) (node (lf 57729796874311) (lf 1008911876761583680) (lf 57729796874311) (lf 57729796874311)) (node (lf 2056437) (lf 138004682702958) (lf 2056437) (lf 2056437)) (lf 83569997447179))) (node (node (node (lf 1155085) (lf 117654858416139) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 9371900851529957670964) (lf 12550824083) (lf 12550824083)) (node (lf 1531270608053633044) (lf 9371927891819419615318) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249018081) (lf 6272631656766815633428) (lf 17249018081) (lf 17249018081))) (node (node (lf 14429642899) (lf 7379535382582227583000) (lf 14429642899) (lf 14429642899)) (node (lf 105016045559979) (lf 9150539923744552026166) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101321431) (lf 1130488178260787212) (lf 15101321431) (lf 15101321431)) (node (lf 3211569) (lf 765702103586127908) (lf 3211569) (lf 3211569))) (node (node (lf 8338730055520019054755) (lf 8412526040109193527340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 9150566947541339553850) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846534) (lf 2056352) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3440993)) (node (node (lf 11544125602) (lf 8412724198492798189612) (lf 11544125602) (lf 11544125602)) (node (lf 114362699792520) (lf 8412670170690432434248) (lf 114362699792520) (lf 114362699792520)) (node (lf 2007269) (lf 1130517868967493702) (lf 2007269) (lf 2007269)) (lf 1144008871808172043)))) (node (node (node (node (lf 1597587) (lf 1026920777309929483) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 8043600170231632674868) (lf 97318390243469) (lf 97318390243469)) (node (lf 120960239354052) (lf 9150593976835685220424) (lf 120960239354052) (lf 120960239354052)) (node (lf 17114783927) (lf 81372987424776) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013707411) (lf 1144039658134208519) (lf 12013707411) (lf 12013707411)) (node (lf 11437260579116744491030) (lf 1026919678201331764) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 999917328870719638) (lf 1026940568922259546) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3227913) (lf 10738647062) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 8043681219631762702360) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 8486529194683838267446) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 1103489670777962516) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 130853293113386) (lf 3244351) (lf 3244351))) (node (node (lf 15369412773) (lf 8043618180232095678508) (lf 15369412773) (lf 15369412773)) (node (lf 117111478853765) (lf 8265042170506912530496) (lf 117111478853765) (lf 117111478853765)) (node (lf 876589) (lf 137999850209318) (lf 876589) (lf 876589)) (lf 3359091))) (node (node (node (lf 11074084997) (lf 954868679756480519) (lf 11074084997) (lf 11074084997)) (node (lf 7449600047) (lf 9150422829054728552500) (lf 7449600047) (lf 7449600047)) (node (lf 53331750412361) (lf 963886875604074580) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056379) (lf 101165808320524) (lf 2056379) (lf 2056379))) (node (node (lf 5704687637) (lf 7895981166252251250712) (lf 5704687637) (lf 5704687637)) (node (lf 106115288719541) (lf 8486340043499488362550) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956933029675162) (lf 1144037459111002208) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293463) (lf 999889287967916068) (lf 3293463) (lf 3293463))) (node (node (lf 1564833) (lf 8486466127796380549144) (lf 1564833) (lf 1564833)) (node (lf 12819325111) (lf 864793390150582330) (lf 12819325111) (lf 12819325111)) (node (lf 7047258181) (lf 1130525562327777302) (lf 7047258181) (lf 7047258181)) (node (lf 3293511) (lf 12751536190) (lf 3293511) (lf 3293511))) (node (node (lf 15503515811) (lf 9371810775139363586092) (lf 15503515811) (lf 15503515811)) (node (lf 127007083520195) (lf 8486466149786613104704) (lf 127007083520195) (lf 127007083520195)) (node (lf 17181819056) (lf 16845766704) (lf 17181819056) (lf 17181819056)) (lf 3359103))) (node (node (node (lf 79791760533807327459983364) (lf 1026937269984591883) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3557187619) (lf 8412616116499787612212) (lf 3557187619) (lf 3557187619)) (node (lf 14698586323) (lf 9150611997831264501844) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563509310) (lf 82473304375316) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 47832447000599) (lf 810731502924365848) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711688377) (lf 8265042165009354391606) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701903) (lf 1130494775062216712) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195173) (lf 999906880153960516) (lf 3195173) (lf 3195173))) (node (node (lf 2885984291) (lf 9371981900930087698456) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933595480224) (lf 9150539925943575281722) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029808365607) (lf 1130534358689366042) (lf 61029808365607) (lf 61029808365607)) (node (lf 3424599) (lf 13959495760) (lf 3424599) (lf 3424599))) (node (node (lf 101166211170440) (lf 9150539918246993887276) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535120437257) (lf 1026926275271098432) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056439) (lf 1130517868430622782) (lf 2056439) (lf 2056439)) (lf 819749693805658123))) (node (node (node (lf 11543879812) (lf 1026940568519524363) (lf 11543879812) (lf 11543879812)) (node (lf 169328347856916) (lf 8486466143189543338036) (lf 169328347856916) (lf 169328347856916)) (node (lf 1098999269653364932) (lf 9150593984532266614870) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248821441) (lf 747678908983590932) (lf 17248821441) (lf 17248821441))) (node (node (lf 1253401) (lf 8412553050711841521688) (lf 1253401) (lf 1253401)) (node (lf 105015911276715) (lf 8412679167994082541622) (lf 105015911276715) (lf 105015911276715)) (node (lf 17114587355) (lf 1130496974353940492) (lf 17114587355) (lf 17114587355)) (node (lf 3375413) (lf 122056797306916) (lf 3375413) (lf 3375413))) (node (node (lf 55528894341157) (lf 9371756731943835041836) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235375299) (lf 1008908578226700346) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720617126) (lf 138004682506350) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391845)) (node (node (lf 1417261) (lf 9371954890327439704108) (lf 1417261) (lf 1417261)) (node (lf 58829979639883) (lf 9371900862525073948744) (lf 58829979639883) (lf 58829979639883)) (node (lf 8523817079) (lf 1130534361642156102) (lf 8523817079) (lf 8523817079)) (lf 864790088797028363))))) (node (node (node (node (node (lf 548869) (lf 1035926877187244043) (lf 548869) (lf 548869)) (node (lf 3020251173) (lf 1035922479409578028) (lf 3020251173) (lf 3020251173)) (node (lf 14698504387) (lf 963880278534307912) (lf 14698504387) (lf 14698504387)) (node (lf 8523800663) (lf 1130534361910591562) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957261) (lf 1026943867054456839) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447589) (lf 8412697181293080428596) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1035945569153761366) (lf 1761367) (lf 1761367)) (node (lf 3252619) (lf 12349243412) (lf 3252619) (lf 3252619))) (node (node (lf 101715094462613) (lf 7822284261949826400280) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150619963546) (lf 8265123229802647207990) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 23623114846) (lf 16845471756) (lf 23623114846) (lf 23623114846)) (node (lf 3522869) (lf 122056931524646) (lf 3522869) (lf 3522869))) (node (node (lf 10773348927598900822020) (lf 7896026213243641315372) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953868501719538221060) (lf 9150611983537613340730) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66527500738633) (lf 1130507971080994852) (lf 66527500738633) (lf 66527500738633)) (lf 3342697))) (node (node (node (lf 1409359877) (lf 1144014369366392843) (lf 1409359877) (lf 1409359877)) (node (lf 846771849111306380) (lf 9150404814656219037748) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465227) (lf 9371972920119112007752) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 87970057879560) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 1144040757645852683) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091763) (lf 9371981916323250487348) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794139) (lf 1117012562409242714) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 130851950936086) (lf 3244301) (lf 3244301))) (node (node (lf 14698373275) (lf 9371846792941266337816) (lf 14698373275) (lf 14698373275)) (node (lf 69823350956079) (lf 9371981917422762115126) (lf 69823350956079) (lf 69823350956079)) (node (lf 6913024035) (lf 1130488178931875862) (lf 6913024035) (lf 6913024035)) (node (lf 3408193) (lf 104465953521726) (lf 3408193) (lf 3408193))) (node (node (lf 125906229436549) (lf 9150422824656682041388) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182341) (lf 9371846814931498893376) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324303) (lf 1130511270018580522) (lf 69826438324303) (lf 69826438324303)) (lf 3252619))) (node (node (node (lf 11074183301) (lf 1035933474257108999) (lf 11074183301) (lf 11074183301)) (node (lf 1369129474381430828) (lf 8043645206227906461748) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1712329) (lf 8486484175180238897236) (lf 1712329) (lf 1712329)) (node (lf 2105565) (lf 738667311682322444) (lf 2105565) (lf 2105565))) (node (node (lf 99516071190661) (lf 9150359763266782461976) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719513) (lf 7822284278442500816950) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832853205) (lf 1117018059967381604) (lf 14832853205) (lf 14832853205)) (node (lf 3522841) (lf 855780696961564720) (lf 3522841) (lf 3522841))) (node (node (lf 1564823) (lf 9150566928849641881624) (lf 1564823) (lf 1564823)) (node (lf 1581121) (lf 8043681238323460374586) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 1130494776270176282) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244363) (lf 13154189380) (lf 3244363) (lf 3244363))) (node (node (lf 11208532105) (lf 8412616112101741101100) (lf 11208532105) (lf 11208532105)) (node (lf 1035945575462789314) (lf 8412697187890150195264) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 974931) (lf 138001998348358) (lf 974931) (lf 974931)) (lf 3539327))) (node (node (node (lf 13490004101) (lf 1144030862041055243) (lf 13490004101) (lf 13490004101)) (node (lf 12550840499) (lf 7896161325630509187124) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 1117009263874359380) (lf 14430134419) (lf 14430134419)) (node (lf 9445881521099733975230) (lf 855771900063236116) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10268893331) (lf 8043600154838469885976) (lf 10268893331) (lf 10268893331)) (node (lf 34638576115755) (lf 9371846809433940754486) (lf 34638576115755) (lf 34638576115755)) (node (lf 12913153249393756520526) (lf 1130512367248523272) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3260711) (lf 13959954512) (lf 3260711) (lf 3260711))) (node (node (lf 12013838499) (lf 6862999537914772619308) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 8486466146488078221370) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526599) (lf 16845832352) (lf 131407143526599) (lf 131407143526599)) (lf 3490139)) (node (node (lf 58827831877675) (lf 963864885371519020) (lf 58827831877675) (lf 58827831877675)) (node (lf 12101532530700077006856) (lf 9371981922920320254016) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 2056403) (lf 1130512371275055172) (lf 2056403) (lf 2056403)) (lf 1026915279751708683)))) (node (node (node (node (lf 548883) (lf 1144013269854748683) (lf 548883) (lf 548883)) (node (lf 3020201997) (lf 1144008871808679980) (lf 3020201997) (lf 3020201997)) (node (lf 14027415693) (lf 8412697192288196706376) (lf 14027415693) (lf 14027415693)) (node (lf 7986667575) (lf 16846143582) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 1117015860944044043) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 9371927873127721943092) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672326) (lf 1144031961552863318) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3350935) (lf 107762072190996) (lf 3350935) (lf 3350935))) (node (node (lf 101715094446217) (lf 8412580072309605793816) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685107381) (lf 9150566945342316298294) (lf 12685107381) (lf 12685107381)) (node (lf 123710025212065) (lf 134700913033236) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522871) (lf 12349423658) (lf 3522871) (lf 3522871))) (node (node (lf 99517413499043) (lf 8486322023603420708908) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907571876035) (lf 9371981919621785370682) (lf 125907571876035) (lf 125907571876035)) (node (lf 7449960491) (lf 1130496976098770982) (lf 7449960491) (lf 7449960491)) (lf 3506539))) (node (node (node (lf 2483134469) (lf 1026922976333217803) (lf 2483134469) (lf 2483134469)) (node (lf 4228259887) (lf 7822257255745224917044) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 1117002666804592712) (lf 5302214727) (lf 5302214727)) (node (lf 25233924200) (lf 107761266884616) (lf 25233924200) (lf 25233924200))) (node (node (lf 5704425491) (lf 1144050653250650123) (lf 5704425491) (lf 5704425491)) (node (lf 105015642742935) (lf 7084387493895012302902) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224209946) (lf 1026943867457142880) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260687) (lf 12349292570) (lf 3260687) (lf 3260687))) (node (node (lf 156132396138508) (lf 8486457120597125791768) (lf 156132396138508) (lf 156132396138508)) (node (lf 11732696719070832541742) (lf 7379562422871689527354) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 15504007363) (lf 1130500273559961622) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 1507432) (lf 3547567) (lf 3547567))) (node (node (lf 56628540203047) (lf 7896071249239915102252) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630151028807) (lf 8412670166292385923136) (lf 56630151028807) (lf 56630151028807)) (node (lf 17114718439) (lf 16845717546) (lf 17114718439) (lf 17114718439)) (lf 3449251))) (node (node (node (lf 188423) (lf 954873077803057159) (lf 188423) (lf 188423)) (node (lf 12953460909) (lf 864790091615698996) (lf 12953460909) (lf 12953460909)) (node (lf 5839167571) (lf 8412724220483030745172) (lf 5839167571) (lf 5839167571)) (node (lf 1810621) (lf 792710507210866700) (lf 1810621) (lf 1810621))) (node (node (lf 810731505810817156) (lf 7379508360984463310872) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 136901614297241) (lf 8412580088802280210486) (lf 136901614297241) (lf 136901614297241)) (node (lf 1810645) (lf 9372063008604333998182) (lf 1810645) (lf 1810645)) (node (lf 3375389) (lf 1507488) (lf 3375389) (lf 3375389))) (node (node (lf 12953329817) (lf 1008889886529028120) (lf 12953329817) (lf 12953329817)) (node (lf 175926223028272) (lf 9150485882748046737466) (lf 175926223028272) (lf 175926223028272)) (node (lf 134155788124324) (lf 1130507970409906202) (lf 134155788124324) (lf 134155788124324)) (node (lf 3342673) (lf 122059079008326) (lf 3342673) (lf 3342673))) (node (node (lf 12416589989) (lf 9371846803936382615596) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453701) (lf 9371927879724791709760) (lf 44535120453701) (lf 44535120453701)) (node (lf 679987) (lf 138003608961118) (lf 679987) (lf 679987)) (lf 900803493189845003))) (node (node (node (lf 221195) (lf 1035945568885194759) (lf 221195) (lf 221195)) (node (lf 12282388643) (lf 8486457135990288580660) (lf 12282388643) (lf 12282388643)) (node (lf 186922681647172) (lf 8486484176279750525014) (lf 186922681647172) (lf 186922681647172)) (node (lf 17249067233) (lf 10738630676) (lf 17249067233) (lf 17249067233))) (node (node (lf 14429659287) (lf 9150404799263056248856) (lf 14429659287) (lf 14429659287)) (node (lf 1414164371814563866) (lf 8412670160794827784246) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 140202833862875) (lf 1130525561388253192) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309867) (lf 15973220462) (lf 3309867) (lf 3309867))) (node (node (lf 15235080355) (lf 7896017206044386557996) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 8412697184591615311930) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 138002266587210) (lf 135805726941351) (lf 135805726941351)) (lf 3342687)) (node (node (lf 90068884532267569981440010) (lf 981879283881033772) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362699792580) (lf 7896161336625625464904) (lf 114362699792580) (lf 114362699792580)) (node (lf 1728691) (lf 1130525565414785092) (lf 1728691) (lf 1728691)) (lf 1116987273641295879)))) (node (node (node (node (lf 1335429) (lf 954863182198259723) (lf 1335429) (lf 1335429)) (node (lf 103915460059301) (lf 7379517383576880857140) (lf 103915460059301) (lf 103915460059301)) (node (lf 14832771269) (lf 8412724213885960978504) (lf 14832771269) (lf 14832771269)) (node (lf 16712130743) (lf 138003608305758) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570224147) (lf 125351439925255) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 9150593965840568942644) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 1008926170412744794) (lf 135804653068487) (lf 135804653068487)) (node (lf 3383707) (lf 9932963860) (lf 3383707) (lf 3383707))) (node (node (lf 828746454143238280) (lf 9371810764144247308312) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058221) (lf 1008906379203444790) (lf 12685058221) (lf 12685058221)) (node (lf 9445746397716005126304) (lf 134702523645972) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3473723) (lf 114360618450986) (lf 3473723) (lf 3473723))) (node (node (lf 11611185285) (lf 7084387488397454164012) (lf 11611185285) (lf 11611185285)) (node (lf 14295834821) (lf 7822320312737077985344) (lf 14295834821) (lf 14295834821)) (node (lf 61030076604459) (lf 1130512369261789222) (lf 61030076604459) (lf 61030076604459)) (lf 3309935))) (node (node (node (lf 4630814725) (lf 1116994970222804999) (lf 4630814725) (lf 4630814725)) (node (lf 7449468971) (lf 8412553066105004310580) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 8265105231896812109908) (lf 7449731143) (lf 7449731143)) (node (lf 140754200461496) (lf 9127657480) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 46732801155093) (lf 7084324427007554584600) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 8043618185729653817398) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 9150621011627589025888) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 130852219371546) (lf 3211543) (lf 3211543))) (node (node (lf 19059081228) (lf 8043744270026546003992) (lf 19059081228) (lf 19059081228)) (node (lf 12953575607) (lf 8265006138411358617658) (lf 12953575607) (lf 12953575607)) (node (lf 7047258211) (lf 1130512368188047382) (lf 7047258211) (lf 7047258211)) (node (lf 3211591) (lf 111063425695806) (lf 3211591) (lf 3211591))) (node (node (lf 10847144912193109417990) (lf 8486367059599694495788) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217785703672605851654) (lf 9371900858127027437632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040730801) (lf 1130507971886301232) (lf 16040730801) (lf 16040730801)) (lf 3187075))) (node (node (node (lf 40133852209157) (lf 1035937872303685643) (lf 40133852209157) (lf 40133852209157)) (node (lf 1466419) (lf 7896107282434980642868) (lf 1466419) (lf 1466419)) (node (lf 5839151123) (lf 9371954912317672259668) (lf 5839151123) (lf 5839151123)) (node (lf 69826438225983) (lf 122055186694156) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954862087049461892) (lf 8264952076524132401176) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16711622837) (lf 7822320307239519846454) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 1130488177992351752) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490077) (lf 999903581619077182) (lf 3490077) (lf 3490077))) (node (node (lf 123158188531864) (lf 9150611964845915668504) (lf 123158188531864) (lf 123158188531864)) (node (lf 7121298999747529801888) (lf 8412670162993851039802) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029942616135) (lf 1130517866014703642) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490133) (lf 13556842570) (lf 3490133) (lf 3490133))) (node (node (lf 828759099600830600) (lf 8412670155297269645356) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120453641) (lf 9150593972437638709312) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007267) (lf 1130511271360757822) (lf 2007267) (lf 2007267)) (lf 1116976278524854283))) (node (node (node (lf 3020038157) (lf 1117010363385823243) (lf 3020038157) (lf 3020038157)) (node (lf 6863008549520194945170) (lf 8043744285419708792884) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 186922681532436) (lf 8412724221582542372950) (lf 186922681532436) (lf 186922681532436)) (node (lf 17249018049) (lf 6493992585651732906004) (lf 17249018049) (lf 17249018049))) (node (node (lf 118209782145171) (lf 7822257240352062128152) (lf 118209782145171) (lf 118209782145171)) (node (lf 105016045559963) (lf 9371900852629469298742) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114603743) (lf 137999447851020) (lf 17114603743) (lf 17114603743)) (node (lf 3244337) (lf 96768029491236) (lf 3244337) (lf 3244337))) (node (node (lf 1351717) (lf 8486313016404165951532) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 9371927876426256826426) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846502) (lf 138003608764510) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490145)) (node (node (lf 12483657899) (lf 8486511174787770613804) (lf 12483657899) (lf 12483657899)) (node (lf 114362699776136) (lf 8486457146985404858440) (lf 114362699776136) (lf 114362699776136)) (node (lf 2007253) (lf 16443293766) (lf 2007253) (lf 2007253)) (lf 819754091852234759)))) (node (node (node (node (lf 1597603) (lf 1035927976698888203) (lf 1597603) (lf 1597603)) (node (lf 103915460010125) (lf 8264961099116549947444) (lf 103915460010125) (lf 103915460010125)) (node (lf 114362766885004) (lf 9371954905720602493000) (lf 114362766885004) (lf 114362766885004)) (node (lf 16577781975) (lf 882793497022201864) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 1144039658134208523) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 9150611980239078457396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568553951382) (lf 9150612001129799385178) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293449) (lf 12349259798) (lf 3293449) (lf 3293449))) (node (node (lf 6107389979) (lf 8265042148516679974936) (lf 6107389979) (lf 6107389979)) (node (lf 35738356244527) (lf 1026920777712959542) (lf 35738356244527) (lf 35738356244527)) (node (lf 6913040483) (lf 16442884116) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 1071957878195994672) (lf 3277119) (lf 3277119))) (node (node (lf 15369281669) (lf 8264979109117012951084) (lf 15369281669) (lf 15369281669)) (node (lf 125907571875973) (lf 8412616123096857378880) (lf 125907571875973) (lf 125907571875973)) (node (lf 827437) (lf 1130534359494672422) (lf 827437) (lf 827437)) (lf 3391859))) (node (node (node (lf 13221568645) (lf 954868679756480523) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 9371783757939645825076) (lf 1450033) (lf 1450033)) (node (lf 53331750363153) (lf 9150548947436481200212) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105595) (lf 855771899526365196) (lf 2105595) (lf 2105595))) (node (node (lf 46732801122309) (lf 8043555118842196099096) (lf 46732801122309) (lf 46732801122309)) (node (lf 12416639157) (lf 837769593363054646) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029609626) (lf 9372063005305799114848) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326231) (lf 90170691747876) (lf 3326231) (lf 3326231))) (node (node (lf 1826977) (lf 963853890255241240) (lf 1826977) (lf 1826977)) (node (lf 140200551866551) (lf 9150449853951027707962) (lf 140200551866551) (lf 140200551866551)) (node (lf 7047258149) (lf 137998776467478) (lf 7047258149) (lf 7047258149)) (node (lf 3342663) (lf 8781650082664010203198) (lf 3342663) (lf 3342663))) (node (node (lf 15503646887) (lf 7822320301741961707564) (lf 15503646887) (lf 15503646887)) (node (lf 127008023060679) (lf 963875880487796800) (lf 127008023060679) (lf 127008023060679)) (node (lf 15973613744) (lf 1130525564072607792) (lf 15973613744) (lf 15973613744)) (lf 3383707))) (node (node (node (lf 9740205138888510980100) (lf 1035944469373550603) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3557187603) (lf 8486403092794760036404) (lf 3557187603) (lf 3557187603)) (node (lf 14295916739) (lf 9371972926716181774420) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884026638398) (lf 84672327663636) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10256632912558071889926) (lf 9150395792063801491480) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 136902151184537) (lf 8412616117599299239990) (lf 136902151184537) (lf 136902151184537)) (node (lf 52232909938767) (lf 1130496974085505032) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227941) (lf 107762877792324) (lf 3227941) (lf 3227941))) (node (node (lf 2886000675) (lf 1116976278525526040) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933327044768) (lf 9371900854828492554298) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61029808136231) (lf 137999716450340) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490135) (lf 14899019870) (lf 3490135) (lf 3490135))) (node (node (lf 101166882275464) (lf 9371900847131911159852) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729259970569) (lf 9150611986836148224064) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023651) (lf 16845881406) (lf 2023651) (lf 2023651)) (lf 837764092583575559))) (node (node (node (lf 385041) (lf 1035947767908483083) (lf 385041) (lf 385041)) (node (lf 1387137825643986964) (lf 963869283418030132) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1098999269653364884) (lf 8486529212276024311894) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3162371) (lf 6494019607249497178132) (lf 3162371) (lf 3162371))) (node (node (lf 13745439023113) (lf 837753100688637976) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911211163) (lf 8486466144289054965814) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114587351) (lf 1130500272888872972) (lf 17114587351) (lf 17114587351)) (node (lf 3391797) (lf 11006705700) (lf 3391797) (lf 3391797))) (node (node (lf 55528894275589) (lf 6863008545114027376684) (lf 55528894275589) (lf 55528894275589)) (node (lf 8338874188302428700867) (lf 9150593969139103825978) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 1130494776941264932) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359079)) (node (node (lf 26941055131685) (lf 8486529189186280128556) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979607107) (lf 8043744296414825070664) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121147495) (lf 1130517869235929162) (lf 8121147495) (lf 8121147495)) (lf 981883680853491719))))))
set_option maxRecDepth 524288 in
private def p39108 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3322173c31b0c8618e431f82e706520c745f58139221b09541ae51018c8618fc88286430c7e073c88342e782820b9c18d86430bd2177431f90ff0642440488581c5039e0aec8838ad2a217050432185e90bba18fc88551018282190c2f485dd0c7e4404885c2b515a6441612a8358a20317a488082bf1f762b4a880c14121fe17542f29101144a2b4c16e8b290bfa4414884c17d0a962c7a883c13906b9441613d91038e0e1cbc3da862ca20317542f282c50a96167c5ee50ff8baa17a42f285dd0c722cac15a82bb038a152c2cf8cc8a1fb07540e98d4b03fe351287dd0f11a9e43e609c8d68a1ef18ec31e90f2a1eb18ec31e80271a3643ce04d812aa1e3050c877c13d1a8543b616282d1144943ae130832905d91ef63df87bd208943a612d82ed0e221efc3d4862aa1cf35242cb8d549f1f3e3c66b50e5828e0ada871c5e50bba18e4870c57b0b61435621a843121a9437e6888d43025a33da86cc23f2131433e12d90ce99f3436467c8cfca1bb18ec6d58fbd1b51436e3d386e4a1b308241008d80a1af1e9c34e50d59b323ef46cb50d3809e020484e80e4a1a3020435486818d021bcc12550cf84f6400417650cd8f7e1c423c9c5590abe37ea343c6e50d0e1e4c2d64d038c763ef4681840f1be9432e0448cd8a13f410431546a58d4a427c1244cf983fe33e2085c03b02154326821862aa18f36642af8df2a18b1ee435250c38c76351c6aa855f1f7a354a860cd970aae367285fc6a901011a5e34b87bd0cb942f602890aea1771aa43db86a2a17300e403e468f8e7e020434786b2a16f1ab4040400781021aa435686810d0e1a6439c800700bd42d604083b70d5a42ce3d387388d1b1a3412450b182b207ea857c15f036542b61b4848d077542ae31d8433086e36ec7de8db8a153165c1b484a90809429e04086a90d021bcc12450a59f7a37e2851cd531f7a3552001c05b0006037a850c5971b91427e3dc86f48df31be404046b98f4e1ae284ec6b90f4e1ab237cc6af1f56037a346c68d0df1001e00383b6a13701bc0388d488d6b1edc35a46cd8f2a1b3284cc63f0b79425e31e9092a12b0884849c16b03f5424631e863906a60aac1a25073a0de41ac839508f8f6e1b82846c7b90d91422e11290898452421e0b281faa10b1ee43555083808601f2373c6bb0f2a1b9a840c0df00b641fe35a87b70d3141f612a8360a0f718f40fb50798d1a1ba283bcfbd09491e263dd8788a0eb1ba4040868d0d6141ce09f8e18a0e3057c0d8506f848a020437987b70d5141b6020807ca0d718ec21a843120d337f47de8e06a0cf3ddc31450658bca17740df8576a0c706747dd4f7b8bfa3dea830c5b10b79417e33685af0cc91c3e2fb8397099e11f234ac6950e1d4006800871082db05b40b785f0a0bb18447f9505b88e241663ab862d0d271a4c3d95057a02640f681e87bca0ab1414829c43b20a30954807c67b0b851d8680786970e221d84827c2ed0b9e12b2826c0f1056d412e2ff85850c51412608f8130a08f1d5c12d86930e0a09f2822c5fd0cb93f967f28710a08709f4820c7ab0dff1eec37f503f8f5618b2818c5f920611d6e3ad903d8d2e1ea4316503b847e0d2281cc6810e96110281bc44f08e140d630583b1091d40ce21d85c0a0630994147502f8ce640b630b8fe2a05702ac13e42c98c2e17cc33b82c90c6918ce2f986730c6540a63de86970dfa09f2813c5f30ce618c2812c5cf04f9408e2fe862ca0433e9c010501f8d2e1c9280ec5f305b218d280dc507089e1dd480cc75508e1405e3bb86930e560d2a80ac4510959404e304865ca0231a5c807c7250695403639287098f7e1c22805c5f305c218d2804c5f304ce0b6414750078a0a40163a987bb0ee51c0622984ac8d231c041a586910e51400e3de90018f7e1bf27ffc43b0b753ff612c827c9ff701a41fa4ff9899219427fbc0dd05413fd630a8ff38cee17cc16e86348f431e842e84ff18da61d563d787549fdf1d843df86ce9fdb18e430886648d8b1a4c3624feb8ea23fa63df87609fcf1d847f2c7bf0f513f8e2f986309fc31a4438682a09fbf1efc3ad4fdd8c7a0c14183827303e93f6e3698fd98f5e1c027ebc01b003a14ca7eac17303e93f4e3078fd181ba12427e7c5051f9b1eb43d787749f9717d42a44fc98c120c9414f4fc7889e11ba7e2cfb51f8705940fa4fc1866a0c127dfc09d019d3ef61ba84089f7717e4168831305193ee677183d51dcd3ede71983d51c6118de33a8636861318f418883089f6b18f41844fb38c7219c47d8c3150ca13ebe1e2861f0785042e085806a9f5b1cec7d5c7950d753ea6187826705193e9e0b381690be1127630f83c509393e9626684209f47177c2f5849e9f4319dc31b4f9f89ae14227cec10d051603627cdc13f1f1d3e6626684249f2f26ec1888b3e9f2b17cc31b4f938be6184431a4f918c7218f45c944a38946178424e4f8f99d212a46774f8d8bf206742a74f8b893e127430f83e91f130db41e24f8787d60f127c2c3ed00d53e0e1f583c29f0305ac0f9477d8f761df27bfc5e70bb23df626686509ef718ac7bcc65b1eef1ea47bac7bf0f793dce300862c9ee317842ec8675059e18d27b7c6030c593db622f846100413cfe31685c904f53cd6130831d05d53c0e79f8f350abe3c0a7b5c16b03813da62698f6788a612aa7b2c3b107c5) (ReplayFast.packedGroup 6 0x15c487f8df2a16304e40a18d69212e04e48588d62a24b08f46d950b1a1621ce43d386ad0272013402a8071046a359c04090cb0392359287fc409003a04aa858d0b1227e04e4026863b1ade3ef42048d7b1ada0d8c24683d9076943ce2468b6aa163425c08e81e5027242c42cb8d62a16344fc09c86391afa16c40268551215a15c46b64add87a60eda001c139028234a409c805515ba000c8658d64800744dc09c81410c7618f487f8239000644948798d10a10318f483881b1000b42c46b14003809a000c3b686e903620034002908095bb04e40a28add1aed000e026869f0d7a000a8a5c43920d52b7687f91370282050c2f485dd03560aec08e81e50272452c56e82510c7218f4561907b132a079c6b14adda26e05040a185e90bba06ac15d8139028a19042f286390c7e195c27084d71afa16c42db8d7b0af635c428b83e115f60efc56e514ba1fe44dc0a081430bd217740d582bb0c76452412a8acaa29318ec31c863d16220c8455b51479ade3ef46b6514581020cb48a1c6af0e3f1e5438f51419ac6449c6af5137a26e44fe09c913d828234a289dd12f19e544e631d8431086a34e47de8d36a26f04e40a1829b1ad142160098081210a1a0a377c6b103d61db43775087828e0aca6c1c63d1b06421c6d05135a26a3572893c165224d44d61748db2a26710246dd47338f4e1cca898c6b307721cfe391873ea25f18f410a81f6a17742ec040512d8d560202895cda105d236da894d11b06a1449e31e821103f1449607f8d28a1af435c353512388a6134c256512189a632ca88fc321069144763e087138f761c4a10ec21d2105446e3d68728a233445c46e80b514e1445e05980bd1261445637780130eda1a2a887c0150255442e228905a8d271a4c3ab50f99f9a141a878c5fd0c5543be3e087638f761d8a808c6b90dd91c4680887108f5b1ebc3d64d1b8ebe1de43e247538f761d4a37ac25b04f907960f286f521e243bc87c81410c8618fc68d910b220e444a885c6430bd2177415d82b5212e07141628221221d346e32185e90bba0d1c887910105760ad484b8d1aa2030d1c31e910b22023e42889c63d2229443e31c863d134a283c19089b8a1df43c46a786f503ca190c31f910f1a8e43bc1ac835d058a444a887cd4f0c8618e431f863d212e443c88b89a5141e0c844dc82c506b1445e3219116a21f353c321910f222f08840e28d4ca22b442c59e510f8c7218f488789a4a22718ec31c813b027e054c6938d5905362cac58684d7162d4446028863d20e206c48588d48a1df43c48898d471a9e17a42ee863d1a4e0aec14d910b157d407e37281b09a37071411046f583ca1bd40a181e521de1bd61288d1b1a9e1bd431c8a0f064209544dc4d1b8dea17a42ee86390282346c0e482bb203e442c127910f941e0ca44c8510b8c72442c18e832917d5442e31c8b2b06422b4a80fc5e50baa346c0e7854b028217a42ee81c90576361c6f1910b203e14fc58f501f8dea08fc130901f05d9442e12a82511371407e1a4901f0e21346e0a086f50bd2177431c82b51a36093c507910b1321346e2f485dd056a1bd431c8d1b15a62fac885c3291b89346e2f485dd056a1bd431c8dc506420c7459546f58c7a09444d241e583ca050c87781e58dea07947c885d50bd2179431e8d1b1a9e35340e78d450a962e140be8a3b1f760afc59e9101864a2afa68dcf910bd2177431e81411a360ad455f825522162cf268dc1411f2217a42ee863d03920aec55f8d1b04aa2cf268dc32521fd1bd60f28f910baa17a42f285dd0c7a43c437a8141221e346c6db9101167a0c9455f82bb057e071451d8d830a9605f45c251018c8618fc8834d1b8c7a190c31f8d1b220e2cf287ad04104f5346e88781411f2217a42ee86390c7e18f468d8325157e0aec0df90609a37090c12081fd20f6050431e8835106634cc6d2910103fe36546c3815f03a643dc0f78ce51a361bb487a80ff0f4e1a7402d510f82823e4432185e90bba18fc31e8359056a2cf455f910b864a371237acd4d1a9643c437a8d4ea1fb11242e046f5845e18f40f2883510663e440fe81f71a9207fc87e8d4519ae07140448d4702be07bc37686eb0f4e1ee437286f520e20c9412551098c0e136c32e42e784b609ea0f2c1e521fe0b9a880c1c50392361c0ff8db6a1ff050c87c50fb9bb610cc6f250ed82ca07e2173c1e521de353a0f2c1fd0c7218f40f290ed06520c745f582e70c720c6c0fe85e90c7a44047dd8aab03ee17542f28639221e3602876c1e521f61c443df86fd03fa18f488590ff064243b40fb8da2a1ff079418d90ff02824442876c5d50bca43b416282bf149e09ec0bb854b222d43b62ea85e515a643b413d81772211442e0f2831b0bd2177488550fb8bd2177487d831b03ca0bc4130910b84b644440a090ff0642445488581c521da0aec56951158bd2177488a90ed1f760ad451251158c8617542f48a4f15a60afc146511183fa18f4173c1f71a9107960f282e72222445419091191a9a43f40e281cf19ae351c6a5804d011241c4340c6810dc144666a28d4d0baa17942a5911715a62c7c0be90eca22f0b1415f8a4f02fa2f7288ac31b21fe444e09d8d42a2230b9c18d86430c7218fc194831d17d644446a681c5039e351c1ae829b0276349a888c5d50bd2179431c8d451f762aac887c17d0a96)) (q (ReplayFast.packedGroup 6 0x165c7018fbd081237e41b1836f0abe1bce56e8dee8807000c6ac806f009a18ec31e81fb003e05640b284091b16380c01484330d0202042a8855f0d5237e43db8d2e800b024c000813b009a10e469384031b0201bc04086ad0f4e1ce439b8d610de604ec31e80048de710e4026806f01021ab43d386e50d521edc379863f0c86051c09d835d03620a5c83a865720de35bc2548d7ea0eb18f46d28db703ee07f4124506f80de10e431d8639179e43446c1c4a91b753606000813b0006350a201c0010276000c2018d429a4f10e40498003009a18ec69381e51a8e360484d8d4921ce02042cb8fbd08121ab48618d5306c60dbc3d38d510e722b726c0c003009a18f40fd912f003e056467a806d004a020434086a90aa2157c3db8d531a5f1a648b04d278872024c000813b028e013431e806f01021aa435686af0f6e1e9c3ca86990e721b943b584030e6e35846b48d6f1ac6450432b84a903f64554275801b210203f4243829701f534362bb83c8966718ec31c8da51b56195c2548ca48e6f013431d863d07f2102400f836306de07ec6d38d8f0e6e4372201c4390126013403780810d5a1e9c39c86ab0f721d14000813b028e18ec2018fbd08120d8c1b7804d1ac235b46b587378abe2b72201c06f08721cdc6ed84a90b2e100a39bc6390c7a195c174858f1725003631d863d001a35a2358c59716e5024e000813b028e092c001863b0c7a0224041808b1a8635a46bb8d7d1aca33dc6b8912f081e358c006cd6f05d2165c2548b728003092c0008003009a18f46938d2b1a7a01bc0069139012634b40fd801f0d62350411d87370d020224041913b1a5d1cde2ee85e70aa2157c69b849f07951ac600080031a4e092c69e863d012634b469581f722720034037804d0c7216c42a8810d0d0208b41288d2e8d0341d40d940938002092c69e91391a5600340018d2700de013431c8233012635042d8855103661ba43b686b101020436044808b1a5e16dc69d4093800234ac1258d3d2272000c693863b0c72024c69c84a90b2e32a432b8d33027a34a2049c00d0006349c037804d0c763ef42048d37003a00641b1836f0abe34d401583d3076e1cd439b87b70f721cc43418387002611b40498d0d1a5234c408680d0849700040a4813f1a51003631e815902be07ec69640018bd2177406d8b33001a456c18d829b05760004125906f010641dc14d831b01b6000c0a68681012a0a6c11c804d0c7a42c41749073036205640ad81fb1b06360410e8cfca0e718ec37486e50eda1e9c35e871d01ca0cb426d84e119f6054c583506f8536000404a806f04720c6c06d8003009a41dc0a68681224e056c0d886e90dca1db43d386b10d7a1c7404080e509ca0cb26bac63b086610dc8a346818636000c31e814d1b9e36fc1aa8cfb023e2aba125cb33001a456c14d80db0bd2177418d82bb000208e4026808904961a0483b8e1900de08e431d86390c7a35d46d882e9156e2b0c86a8abe9aeb18ec31e81fb03ee007c0fe840920de10cc7014681809a08e414d80890496000403780031aea42c4340865708724512370d14301011a0631e9073226a07f40fb424b8c7216c42a88681036d000611c8003203e444437486e10dca1db43db87a70d621a7c379871d065a195c6ae80011a9602241254001800601342db8d571ab6022c21583e10102000402f5127a1620ba46c1912706aa047c67d51279b46449c6c250b18c7618f48588ab6a1a308ec026808921a1459e11686390b62154434081b2a2cb07ec6b15163827e052c6b4400d801a456e8ad8ddea2c30f141e6805e8f3f1eec3cf85d0a2bf08b41198db71b4a457612881f6a2b704f46ba515984a241ea8a4cde1027a35da006cb3301b617a42ee831b0576003483b8e0ea1ab18ec86a81b70dd21db4358808107fa169c7018e191f7a438a86ac6390aa2168c2d88e18a0ef04fc6ba501f9ab204fc6a1400da2020a6c8a4823901b6177431e85e709a24354006832120ed0036001804d0c72209c006848d09be354c8ac80810d5a1e9c3729110801b18e441384d101b6000c026863b0bba179c58284a51f7a355421891590102434c356800d0f4e407a8acc63b1f7a000c04480830116352c67a8d57225e439c2db8d5ca1ab452408f90b189a2036c2ee86390c7a179c561907789c2127c55a4b3381b6000c31d85e90bba18e431e85e71a8e358409e813f057636546cd8b331afe12a46cc8fbd0812365c252801f091a07ec6c782e9156a0c945b54d7f8c7618e431e9149063a0c945bb4b339ac204fc6cd90b101b604f46ca85e90bba0aec0018d4700de013431d863d1666363c0fd81f7003e07f42048d99095233ec1298d910112435267dc63b0c7218f45658bcf06522cd2599cd61027e366c06d813d1b2a000c6a3863b0bba18e431e85e705d233ec5a08b35095213846cc9077166533ee6b0813d1b2a08d409f8d9b216233ec6c883551b2533ee0018d4700de0134044906f03fa08040ff8cfb210635fa8aac04d22a9455e1b683c280c7013403151558052016a8a9c5510b6145462d88dc2a29f08d41158db6a29b43dc6884003827205140018d76a27f18e421784331bf2386489bc5710b6143fe70c906b8b2e380a001d06b00054356117906e8007000c09c8d60a16318ec86a506b8c7618e431e90b1086210e421a906b0b62) (q (ReplayFast.packedGroup 6 0x484b909b0d76013422186f301021aa43db8699000e070c02f80291abd0ed6221805d1af60ba40018001212e426c35d804d0de6020435687a70e721aac3dc8745027604fc2a483b51bde386470183671a7d0ed60268b6b0cae37c47038d4107a60d9c24683b48a9304fc09d844300ba35ec17480030002425c84d86bb009a1bcc04086ab0f721a0c2a480230092012c022874d16d6195c7038d411b1a0da404a815d00251d36690812d1a11152609f844300ba35ec17480030002425c84d86bb009a1bcc04086ab0f721bac2a4815903de34d487f4549827e04ec221805d1af60ba43a680030002425c84d86bb009a1bcc04086ab0f721b24010808f024215245b584a90cae381a2a4c44300ba000c000909721361aec02686f301021aac3dc87450a92380c1b48d3e8e9b110c02e8d7b0006000484b909b0d76013437980810d561ee43a283630e9a34d42a48d89027e34fc7014d898006000484b909b009a020435587b90e8a34fc6b74d3585d20eac31d85dd0c7a179c2688d35027612945b586571a82381c24684a916c12dae2f384d10bba0eac252863b0c7218f45bb8b6b0952123469c4d7b8002425c0018d7583ca439c6ae4d35863600346be44058b2e10123a6c05d0006000484b909b0d76013422186f301021abc3ca876b1b6635246d587350e7f000484b8d628e6b04ec09f8d2d1b62123432b84a909d51bce11a912480bb1aec22180030002425c84d804d0c761024205840f00ba36cc6d3823d070e020202ec3630032007435d84430006000484b909b009a08d4040805d070e37c46a8865705d21bcc09d8d6a8de713441d585dd0c7218f42f384a521e634d21c3c6a90f6e1a64026838680bb000c000909721361aec026823501021aa43db869900ba04fc6f7838780560f4c02f405d8006000484b909b0d76013411a80810d521edc39886991ad600ac1e9838700ba11b486f80fd01a11aee2218437086a152670c813f1af9110e1d580070002425c00180550c82175431d85e50c7a16dc2218435085e10a47048dad1aae382c6ff814b07b210246ee836f05d20fc42a48de9084a2d2c2a0821d1b11110e00386390b6e16c42a880010006425c84d804d0d76110c70583d70e6a1102221c6bb000e18e42db85b10aa2000c00090972136013431d83d90e6a110c37983b9076e12341b18369081234e409d8d6e8de7426c39c87a70d5a020411a84411b59110e0268001212e000c84d86390b62154435d83d90e6a001c2db86f3027e36c42218e088de7013400090970006426c31c85b10aa21aec1ec8735000e16dc6b18d71088708d422180810a061acc39f86f28e77025407046f3809a18ec31c83b9076e121c1b485010de51cd631d874d0e9e1e9c39187390d660edc040836306d208d42048daa8d77001c00080030d76353c8488d4c8d771aec6f1813d1af51aee00386390b6e16c42a8804d07b21a3c6ba8d691bba04ec6998095091a0ee439a873b0f6e1e543a586bb0886038428180fd1b8a0d540ab4d75800e0004848813d1acd1a3e8b19148800f001c3478db7027a3592347c001000e1a3c8558dc3002236e421a8dbf027e3592347c001212e001c6d082350006352c84d804d0c76020435587b90d921bac3a2868f1b723ef46dd800f0022370c69fc5970801004631c9136801f08d4174800f002204841ff81ee8d1f000c00090972136001c6d08235009a020435687a70e7218ec6e083d90d1e0edc1b1836922651a3e31c85510aae45421ddc48d0cae2daa003c0030002425c84d804d0c7618e431f90990b6215442b885c308761a3c117906f027604fc6ba80810d5a1e9c39c8de7000e385c69f90ad091a38141dd83630811001e1ec80069bcf000c0009097213608bc02680810d561ee43648d531bf236a469b82e9012a048485384a90402340c6f94d758c7e170c21d8001212e000c321863d1aea354c6fc8da91bf610c41748df31a06103c2058447040208946f383df133135d631f85c30002425c00186430c7a10d4217901f1b62385c70182e907b2103c2238d09044a35d2837c68f045e18fc31c90990002170c2d885710aa2000c84b909b0c8618f46a18d631af635b417483d9000e10bc6b7840f088e089467b8d7584022662003c04d000d1a3e84c80010c7216c42b885510006425c84d804d22c61a3c6b18d691af635b46bb822b028e0f6421a8d2901021234898468fa2c6426400086390b6215c42a88003212e426c026813b027a34cc0028de31bb237841ec848d086a1a3c1dc4add88662b72379c04d0c76380c7de84091bf20d8c1b786f295bb18ec6ba8439086e04fc56e4d819f7a380a697cde1029234ca125c40f1bb500168a7822f1b490006000813b1ac2000409d824b1aee000409d8003000a350a693d09b1a92057c34040938c7610c421a90a2800b024c31c80050b621544000813b009a18ec03784030e6e1a042188435228d1cde044808b1aca16dc6b844038c7a05640af9164812700040a3863d012608e48af40938002051c31e8d95046a08bc6c7915d1b2100160008147000a024c11d823d1b29024e6cf82391bc90016000813b1afa024c00081470496000c31d80051b3637846ac84031b620ba439b8433086e2b768528e028e6f100c6d8815f00063564037804d0c76020435586ad0f721e9c375873903de) (ReplayFast.packedGroup 6 0x18e431e83690b2e2e4c32b838686d317742f2857f1bfa3864254836896e31cdc6be43698c7618f4174873706d22dc25b5c00119b12cce6d985e50bba36a42bf8b6b16651e563ca8235046636523cac7951b4933ce2548dce971f112c2e14005a29e00146d04add8bba17941d5857f1b622b745b5cdb30abe363a56ec6391b66363c696865705362c9a3cac2391b1d1aa604090390d510da61b48d9e8ed708044ce474d9afe33ea3a2c2cb05651cfe174829b156d1a7632b855f1949093634e87a70dee093239bc63b0c7218f4174865716ed1ac631d863d1bf236c470c8fbd05d21ac470146f39952325c26d8c708dd708cc83846c984a607da355c081213a0382347c29b0b2e2afa2d3c43b0b85110e09f8d6c880b11242e143bb845e08e46c843879b3638642f285dd0c7a37e42bf855f17150da62ad8e1a855f009403c410d9c0e17942ee86390c7a15fc8638b8e80ff18fc2e1400f855e15ea006c63d03f6007c003c63b0811000e2f285dd0c72425c87040018006001c0448083011600046a58cf51aae103c2db8d7a8003001c04580830112000431d863d001a04f409f800f1a0601fc0868369070e37847018e1905d21ac21c3c36900fe001c041808b001e340c006813d0c7618e431e83bb16e62ddc2028657070d101600080070112022c007810d1c290eee1b4800d027a10121b4c00103df425c6d7410d802236e42db8df480ff001c041808b001e340c700800d027e01762548e0e801f003409f813d0276001c04580830002425c31d85dd0c7218f42f383ab094a003c02e810d03de0ba45b98b6116ee092c2cb865700fe0da469e424b9c3212346a041ef8bce17741d584a50c7637846998de51bba3404246840f070e31c2086c5e70bba0eac252863b0c7236946968db11b66123432b8c7480bb003c2f3800d027e177409d83ab094a04f4003808b010602240009097021a07bc12582e906d201fc254805d1b7d0da61b483bb1a12103c70443bb8c7218f41dd43699a16103c706407f9c0e380c32b8b6a80bb000484b80070106022c006813f021a04f412582e9027607bc04a800f00fe000c84d8369095238642cb805d0386362a125cde11bba3404254824a83df34d4679840f1a7504366d88cfd1b5a12a42078daa801f179c006813f0bba04ec1d584a5027a001c04580890002425c31d863d021a003c0f785a70b6e44ac2218dbe8b4f18ec31e8ddd1c120ba4221c48d16c107be0009097000e0224045800f001a04fc09e80830886377417481ee888716dc67f8dbf081e360a0f7c00d0276001c08685e7027e17741d584a50116020c02a863d1c12341470584a9091a0f646ff8b4508260fc2007cda10b6e36b2006c007011200046b2876b000e020c67b808b1ae2103c6b7800d06ce10646b5400d800e020c67b808b1ae2103c6b78001212e358c0078d7d0b2e02246b2807f0006426c6b4800d05d235dc0a48d29012a01740e18d5e80bb0134014815d222a07ba007c737000f0004001863b00ba001c6a98fbd002235ea003c05d000e000c00090972136013422185a7027604f409f86f30e9a020435587b90d921bac3a2873f002218ec39f8fbd0f2a003c6a0868f1bc91e5631d86391b4a43746d88db30cae1634654473f9a6e36a46ec868f812a0ba409045a78d1e1e540a5844300ba18ec31c863d0e7e2b746b68fbd21f60ba45bb8b730b4e35f256ec73f0d1e000402e879502961bcc0a484430006425c84d804d0c76020435587b90d921bac3a28d7d1ada3ef4007c00f012a0484202c2e91bbd003e6998d39001e10123cac68f0002001c02e8443212e1dac6b18d7d1ad218ec31c863d05d235b45bb8b731f7a195c83546b38d660202221c05d000e000c00090972136013431d8795027a04fc22186f3076a1d3404086ab0f721b24375874515ba34847de86bb05d234bc70186570b1e3e4269acd3d095234e235dce1909521aea690c1c91b8d2b760018001212e426c02e8795027a1bcc0268007027e1d3404086a90f6e1d2c00885b71bf637d41f084408de71bcc11a82371bb200446f246f3a12e36946d480110de51e563ca868f15ba35f23cac7950296000484b868f1a6a1bcc6904d358f2a1a3c02e80030002425c84d804d0c76020435587b90d921bac3a2873f1ada3ef46be91631ade34be0078d3e8f2b35dc02e863b0952451a3a6c63b0e9a452c6fc913f1b011d3600885b71bf210ac6fa46bb8c7641a2347c05d000200446b644438c7637646f08fbd0952376a1dad0dd095236c202ec0030002425c84d804d08861aec02e8d5d1a920ed411b8080870f165c6ed405d8e9a1e5402e84430756000484b863b0bba179c09e813f0d1e36946f283871a6612942468ddb0b2e12a46384d219b4a08dc6f2479580ba1aec22180030002425c84d804d01b6051c6978da51bca08dc04086ab0f721d141c390a91bb50e1e0018001212e426c35d804d00ba110c6f28da5046e020431d8409070e0dbc6eb474d8e9a001c000876ba122359a3a6c05d1ad11ce6320863b0e6b01f400c80450812107202ec44300ba1ab631f85ba8a93020435487b70d32017a1dac443000618ec6bd8409070e0dbc6a8405d8006000484b909b0d76013422186f301021abc3ca876b00ba35ec1da8db31b561cd46b143b5876a0004003854907b207246e945498006)))) (q (q (ReplayFast.packedGroup 6 0x5042f3809b028a07ac034849f0792024c8508dd483d719042ea85e706d211f406a41b9821a04740f281410bba179c03583eb0942372431d8639088a140404985971ba9043631d863d221d024e56e8da880bb2dac2db81d503a2094483d80118c8618fc1ad8003028217a42ee82bb0f2a37242f285e902ea1d340a08005023a0794320807307fe368c69880110842107487b80391b26057c83886e90eda1a2c02e80fd00d60e2c010808f002634440198d5e80bb1af406f80911a21004614d8d92800b013c0288d2a80070004001800519ae07346a640058006000400880050006425c321805d012604340e681c70442372409f82e90c7618f46da8dcf095226740ff8d84821b024c174805d000a000c84b8001021a06e40e28ce28373000467086430c7618f466d8221037104360008f9a812707bc001405d8006072c00081c919c5001600280030002004667281cd1b8900166b7805d2132000c02e864316d6425c002909b0022024c0e681c7044207ac12590b9021a35940428cf6849710bc22141eb80a6371a086cd6519f2429a049c6390b6218fc321835d037e1cdc3a6407f877e128202ec00303962daa001c05d027e01740018d5500e6043484c8d4f00fe35346a38d4b1ab2024c0008cd7077604440e98d4503d6021467a803900d60fac87141eb82b607aa02ecd430007043402e8ddb0496426409f800283d701440f540039bc212a46e2800119ca17542f2863d0222074c03f83691bae15341c3800303f60fac1dac01700d50e1e6c38db70c8618ec6d2822103fe27b42a08de286d300fc7c2424b80ba35a20f5c63922a61a020dcc1ff133906ce04690a680bb043402e9098810301440d9405d821a017431e81fb0102056400f83bb0bd217942ee86390c7e179c09d813f0b620aec2a881b90b8615ec24f8f82837304fc09d800119ba3e3c6778cd500a235fc0d98095053641ca040c63f021a017431e81fb02b2007c00b83bb0bca177431c85b10aa202040a48b6b0b8615ec1f58f8300d6121c07e8d6100a206cc374876d0d7a1cec69440818c7e007c00b85e50bba05345b585c30af60fac7c180ef00d501762f485dd0c7216c42a8805d1b3236ac6b7813b027e0aec69c81b91c05017631c85b1021a17a42f285dd0c7e07ac09d813f05760204125873f0072170c2bd83eb00d6053c02e874c849704fc09d85510776363c6d88d2d00a212a404a829b1afe41cc0db4081821a092c0408dbc8497190c11285e90bba0aec000863b19be36846c78db11a5a12a414d83691312074c67c41eb8c7216c42a8810d077607ac6b18b6b1ac20ba4037805102be42bc37287a70dda092a0f5c10d0c7216c42a883bb00de358c1748d651ac20144857815f0dca1e9c37683b503d50206174810d077601bc321863b0c7a08943478387040202144ce87df134a12a41fe8d9b0102057c377468f800218ec31e8f8f0ed6334a2adc6af01010ed61008cf6870f190c112863b0c7a33fc68484a9133a33e40e983698c8617a42ee863f05660d643a6424b83d607f485c410d8c7a04346a7824b22ba35d2125cd47047201446aa80730c7218f42db85b11aae1544213824b225e07ec67a815906d1092e6aa85b71aae109c31c85b10aa2351c1258087070e33d2125c23900a2349a086c10d04950e1e2db855a86d3021c340410d821a000467481d51b910436364810d0bca177431e83b5027e0da40fd801f0d3a1aec5b54369876a04fc1c386c90bd2177415d868f0c8618fc31e8d6305d235f42cb910106d22cf21dac5e90bba0e1c15d86c9021a0eac2f2863d029a0ed40fd801f0d5a1ac435dc5771f0d1ac6000863b0c72337466a8cf11f1e33bc14d8cfc876b0ed41748d030d750ed66d98d8f1a5a0a6c1da43878d9204341d5863d027605241c38b6b07d61ce400b81fb0d611ce62f285dd00d603bc68646b19ac61cdc5b886b08e6f12a46bb46bb8c7618f455f8ab70b2e1aea1c3c14902761b243208387225e10821c3cd631aee12a439b838683730a6c04a823900a218ec31c863d05d2057c55b8ac30372138468286e88d9316dc34ecd210ab7094439c436983aa0d6a086c10d0497000466c410d8bba438c2f2857f0bd218e431e824b1b32381c86386c921c6381c86385dd0bca15fc31d86390292380c32b810d023e3292125d0e30bba17942bf85e90d3a0aec125813f0ab60da46b0829b1a510da61b490c10f260da631d863d06d1156e2ee85e50afe18ec31e8d9f1a8237f414d8e1b0ab60da655e811f1615092e2f485dd0d3a0aec871863d06d22ccc12581f68d3b177487186430bd218fc09d81490d3a0754159835b19e61d32364c2bb1a720a6c55e8b2705d20c846d586c915a11a3e0008cdf05d21a3a599cb331b61092e1258d011a5d092e2ee85e50afe18ec1258d9f1b2e366c6ce84a90aae2c2a125c5e70bba129431d8ce716162be43c9824b1bf9339e2548e190f2633ea34ec5dd0bca15fc000863b0c7233746788ce71f1e1a746774d2f849e1d32690c6410841342e85d80789a0b1db435e80e49a073404358874d0e6e0d546ea4d01895234d414d8d9a99b33364672468f800218f466e8cd50d1e33c21dac63b0c7236c41da8cfd8cae2c4267dc58d164933660ea8dc48e7f17a42ee82bb000218ec31e8cdd19aa33947c7873e870f2dc470c436985d2) (q (ReplayFast.packedGroup 6 0x34ac4518675085e34ac45188490fa60374166881e909334ac4518cd9114e3dc416f8849103d363e26b85069b1b131c22e847e896713842594d8b889e36263a9846e9b0f11742214d8586420bba6c1c1a3052534ae6958d818f561b4466d4d7f8b4219626bec3a1088535ee0788d778c4612926bac623056935c633d82550b7935be22d84809adb136c2834d6b8cf2112c6b4c13f0a21359e33c844b0a35359612c8d63864a0a826afc4cb1abb116c23f4d59862619426abc2650521354e1d084849aa31c547ec86f49a9f188c07882b49a9b134425e4d4b8db204d2424c3251091351e18d83049a8b188c078849e9a833f343164d3f87363f2a69ec52d0041335e26b8cd7095d34ee32485ba9a7319ec2dd4d3789ae12ba67fc06f00e6113422e8cfe9a6b01a41fb4d3380de01cc39e8d3188a234be80c87649a5b173c1784d2b99b2408c4534d278cf641f2690c67b0ca134463b987750ea61eb423885c70c5933663368cd89a17342c13e4d0d8a5a14ac0104d0b8b9218b2684c45d097534162fa865099bf01bc0388311062e337a681c4490b753406188865099ff12c443f4cfd8c5a33ee88d834a99f311242884cf78e32201c36b8cf5817a04d217bc2f70ca133860378073098a132c6704cd999b233ce38c8cf180da1b5c037813299c321fc39e885e99b333844248cdb0dae1cac3678fe919b2339e18d834a99b3339c66c806f00e6137c26884af19df132443f4ce199b201bc0398ce109be134466d86cf1fd212bc27e887e99cf339c671cce31129339e67388310c7201bc03885f50ca222843f48317100e096c66d8ced85e233a686686ce99cf18e467188950bea19441888ce58fd222862ce88a099c7166c4504ce180de01c418d82ef066a20c266fc831100e337612d82f086b3093c1ac4cdb80de01b40994cd98c22228c30e881f00de01b47b787ab0da204ca66bcb710ec933561788cd38e2a2dc63d6862c8e7b1144258400b80a21cf48599079216e002c0404b338c9e107256ec4c909812b0e204836f1f31146635a86a28a27146432385128fbf17c47d380210a5606a23dfc463098a13b425d47bb810e00c403c47b98052017a214c429085610d47a444299ea610a47a547b78ace15b42f847af8a6617c23d3c4f30a211e961bc83770be11e8e2e882ea8f43116c23e479d88a212aa3cdc5df085d1e66132828c8f2f186c33784f309bd041e08380ce8d0f40341a445b98d0e42f202dc5b90ca10096041802500b51e5626786508e9f05740f6874f03091e4e06880d9013a0a323c6c45b0e1d008e01180608f0f096c1754783899e11fa3c0c27b0dfe1c9c1a4477f81c23eac0094779843e19423bbc6490b85174638d85d08edf0db41e5476d9f4e06a23b5c6890df91d9e22385c28cd3006c051828f0351199e33486e70ccd1a7e375868a8d1b1a3434f475f8e460d2a1b8c37306e217c23aec66b1f251d5e3398f948e9f1b7c37642b98e421412158c2b10bc60ae23a6c06d1a151a0602886808e8701448b347418c0643a224ec49d093d024e0288092855f01b4157473f8c7a3f0239dc0471f39017e026805e80b7013402d4061809a01820d8c051036101e6036807883db01c40f6412180de04821dbc053076d100603984008773014c1dc41b580a206d20dbc051036d039602780e481c3013c07040e3809e038a0dcc5f303711ce63d787a08e6f1ebc3c0472f8f5e1d72386c7af0e191b0e3d786c28da31eec36846858f4e1a1236fc7a70dbd1cb63db90be8cff1edc33f47238e5e1cb238dc72f0e351c1e39787068db31cbc36c46c78e5e1b1a390c7790eed1bbe3bc87668dd71de43af46e98ef21d5a372c7790e851b5e3bc86d68dc31e6c3c646dd8f361e0a364c79b0e811a263df86888d7b1efc3bf46bb8e461e62358c7230f0d1abe391876e8d5b1c8c3a7469d8eda1e5a341c7b90d051a3e3dc86dc8ba31e942e8468b8f461742344c79d0ba1004e34480128d0b1a1400946838d06004a33fc67f002519a602886ea8ccf025406fc04f01bd199688091128cc7184c7f14637861e402231ac63920bd18c62f986368bab17cc7d0454b8bea152a148c5f905210a4e2fc82928a9f18e4334454d8c721992182c63d0609138e31c866289bf18e4333447f8bee11fa25ec63b097912fe31d84be898318ec26044bb8c7612ea261c5f50a9d12162fa854c890717dc24244818bee120223ec5f708f9110e2fb8482851f17e414742958bf20a52146c5f9051910be2f98634861718f418543078c7a0c1a181c63d06050ffe31d84c287fb184c81343bb8bf23ea21c3c375078500060008cec86bf000467043578002337a125c00119b907be0008ce483d70c5c11041b98c2a18c2086c1b921a6039427186bd021a0cba0dcc4e109be1b84197410d8eda1c82049c23905d241c419786e50f4e1c72008c35f0c920d5a002c4470839000e0028139000500166b380030272000c0088d6f021a07340e981391ad218fc321835d028200142f485dd057601cc08e81e507761d341ff913d1ac2357c14d840321021ba43b6868b229a0244049410d82722daa008c001002207240e58ce2812700cc0094011800604e4008405d8002338a008c00119b245642ea8003028217a42ee82bb16d6075402e864303a20a340088093022a06e2049c5dd0bca15dc086811d03ca) (ReplayFast.packedGroup 6 0x43b6349862ea1d31d643838280a1cf178c25250c3a1863d02871c3d307b23d1a86fc3d707b23d7286ec7bd21e10ebe10490a6810308b40ad82090e9a01e41d786a721b6020286ac60321a3427c7fe45c58b8a1582863d1030de9430e1ef8f50a1831eac85fc6ff1ff942f67a683e11ea142ee30a90b78cea3f8a859c6890f5142c63498628a15f14a42a550ad8bd6177c25046e58dca1eca855c2b90cb142a633d8f148afb1bfc14045798afa177c2bc50a5899e3572851c66d0ca142863368d04a13b173c2e4848e9afb116c2678d7ca13717f432c5099a1f218ba848c3212089420637f827a9bd337a4317507d8d221bd283dc5230d3d41e62648d58a0ef02dc23b507585c21d5a3c0c2590f0141ce30890718cd63f8a837c65d05730ae43e2506b864a404c834c34920bf1c8c3e350578dfe09f281cc177047e076a80fcfd90ee940761878650a0330cd4804c30d06b93fde170875c9fc314a42bd469f8c161a7c81a4fc1889e40d42828fdf0ee13ec605b9036801708b40054fa9a01a0d2a7d0c5eb0bde05d27cec1fb03ea3e6e1368f9986220c127c9c15b0476020201cc03900d51d1e7b684808e671ccc3a34f918c3a15327c7c6850dda07b23a4c231010a42da34ec4010b5a1a743a44f87895204827c2c09501c93e0e23285b986fa17c20b5c16b03e9157e2af85970b713dc667d862e9ec71d543944df98cde36e409d8df89e933d2438c4f4b9e963d4e05980bd12593d2e46c80b514d93d2637784ac9e7f12b478bcfef02653c5631e830d0ca139562d78e1b8c32138a70cc5ff0c51385e22d8e158c4617c2709c67d1f610fce1e583f29c1f188c24f4dd98b8e17246ec4dd38c3a0ce46e94e0d88c612ec42484a49c1714a47e54e098c46126a703c26b018a0a4a1cfc4d709550e3e1c7839f0041381609b8ff108e9380e192834a9c03065414a4dff816a40da6fec31b0c6b186431a4df988b613cc30d849e9beb05541b04df38d161ba42374df184aa170a6f7c5a10cb537b60ce854a9bd31eac37f86f49bcf02dc6f2d10304f9378e12c80b304f901fe30f807e9bc30ca47bd4ddf8f561bfc1734ddd88a211c26edc60f1fed37662388dd784fa375638387589ba719c426f4dc989a212b26e3c6e10e2d370e12882249b8314a42f84dbb8c0636ea6dfce8d025a39526decfe10f851a5634a82a09b770a8431686958d2a1ed26acc5f91ab136e627985149b6f135c2564db58c2a10ba6d9c315111536c632783609b5f04b47204dad8c36137a6d5ce871d5e04b472845c58b8a172c247420f8dfe083c1404da982e205cc2f84da79ed236962698da38ec636863b985069b3f01440ad867e9b3b10246cdc4c901b13666302865a842308448764d978696365639387290dfe1eb479f4d6b807a01aa6a5c6790b791ef63de87a8892f16147b18f090abe3d421bcc465092e0de42f84d3399f63dba152d0ef09590a7614e85c905491aee35d86f08d371a0c34d4d2b8e4e0d2a355c04f0d5533fe025802099ef14bc678c6210be10ede21b8557076d1a96352807899df3f643944ce58652415a453c44f114d338626d8cdfa212336628387210f89229e884847111471d543e1488b849e0d82438c2dd0ba9217e0ca828c9063032c169828e903f19dc3284807899619423f4c4cb08f918de2fe910a81b3118c25e40d381b2005406942d999e2337c42f8d2b11460b644458cdb0db21dec33986368fa70e647e546379a56228c66c88a7037235b443842d98e3234ac4518cd9114e01bc03686750fd21da436c8135015602f405a88070fa60b6431b842f1062185c875881e8fd31fa46708d6b1acd338e368877299bf133c67187e90736228623e88958bd63f2a43fc45d0e1d215e2f98d948fd334ac45186730fd121261ba83c48fd32124055885719b2229c037807300da339444587e919de217c263887f1a6e352c3b447e991421fa466f88571a56228c2f98cf710be225443f863b0ca133de45087e919be33dc69588a30be611f42f3865099cb33fc6724d078a2a052c1ad4cff90ae34cc6838cf71a56228c2f9865119fe179c23e885e9a67132c677885e9a0f33dc42b864f1a0e178423e885f19fe3392683cd2b1fc6228a67bccf710be0e846714cdf99e6337a67bc8a10fd2212405588571a56228c2f98cef19ee34cc43f863b1b2933fe6778d2b114617cc33a889510fe18ec67b8650912b01bc0398cff0e79212644a88571092217c6728cf719de34ac45185f300da365c2098d069b2f215c424885f19ca33dc6778d96912b215c424885f19ca33bc03980711b320e1444a8d9d1e2a366c2114d9d90ae212442f8cef19ca33dc6cc8385112a367c69588a30be601b4683840f1b39367e69588a30be60f6c3398e130ca136760388f171b3708642614d9990ae212442f8ce519ee33bc69588a30be637b46ca4d079a0e36526cbcd2b114617cc0398e011b2b19cc3284d939fc6177c2a54cf780de01b466f831719ed36462f6848499ff34ac4518cff08a21d943aa8d2b11463f1c23a8871017a02d430a8807203a1f4a677c06f00e6364439e8cee9b2333bc3b287550c8e34ac451845108de33fe1c08385112a3f2c2ef8fe29093133c6c6887f19b2229c039806d090611fc226845b19fe21c43b286ef0c0e138439787c50922197442485011eaa104c72b48498bc2))) (q (ReplayFast.packedGroup 6 0x1d643838ffca3273344595918d84b202f4821d0431edd460e555910914fd433e5278aa91a6628923a0c63b099212f42ec83110ca217bc7cc81f108d617ac06c84070cf219b43398741080e0c6c2cd8021067a3a2c5488aa1153e29ec5108e8fa2121f0c3d68f6e9d170e940d284848e830c6c54a8a71155629fc010813d114e136c03d8ead025a390a018c0310cf2132467c4517889204e428b456d84a644ca018c11d03c60fe42b680310e82192409381412126050c745867b0ce63a3c336918316aa315c5d68cdd06421c4c867872702ee0d2411f8228a30702f48c980bd16fe2e0481187ab0dfe1e2413e8ffd0b9a095c55c8599057618848c14e8b83c63a2c33d8a49152a28d40f1866d0ce62a6454b83210bfa0bbc38d87c70cb6168c54985291f96102c1084e8b99da3a3c2cd8b791d16313a747cc5316fa3a2e05e91928e8300c42b684c90c76049c3a085f50ca2084c10b85c30816130a3a0c1430992101c74787412336102c0f1811d19da462c8c2918d088e3a2c2cd8b79196632c466e919d8bfa334a745cc53197a32bc5be8c1b17aa02f41c283211d15466e8c584250752466612887668e83462c8c2811d028633b474784c90c76137c2e9861d0c32463432882130b86102c22391810b6a166c3a08cb1182e46462c28cac8e83166c5bc8cb116261d045e84e8f8286461c31d84c9097217cc32882132322184c83045b5995e306c05e83851d1d00c62b685b50061465e0cc8484a327096c6a882f0a113066426145b5824e464a108c5b50b7e08442a545b58c9216d484451958332152a8c9c64923253cee87484769db702f40988ff108ed00c62b684b9023a1324203863b024e050c8be840b0062111c8ca85d30bbe3ebc3288315042e04e4242919922fe45cc8ce8edb232e18848cd859b18be30e479d8b569db7187c311919b0b36317c62c8b5715de317476d8bf4a33b18d430e919b0b3631645ab8aef18ba2fd42c28740a3372d6c62d8c6717f22bcc2c38740a333461c30a8613232f45cc8cb859b18be316461c8b5717ea0ec41908ed2a32f2d6c6348bf918c230f419083b11e65465631d9195232709448445173975e45c62cd8bb28063049c849918b22fa102c21d9185028605042b6811d099218ec0f191930ba6177c32883150426085c09c8485231e00c28b6c0bd19c53b6e2c291729c83300c0c3c59b180d00c62f19199232e459c8b682971db639047648ebb1d863b548b8853d006208bc0c351978c3a465a8ccc617232f459c8b6c50d0ee61c4c8b65193897218ec09c9193232b193489851938c7635cc32851918be644c28c6c2532319338e2868ce30261343e05e8d0ea31f02f4737518d862a441a8c5c01703f5462610985c2a30f184426f4f3b86423cea8c2c09b01ad1d0618e8740a2fb09442e1456d8972047426484070c76078c03a82190826103c10d807b0ada45f4322812722ea12142ef9130a3072dec2d18b809b8f371c2cc517599da46048ba8cf50d9e166c8668cdd16f145f631d86510bea049c676917d2303313c2cd8c52a2fb02f40fd801b0272035c6875175a2ea2df2676ca910b362a522b6c21900ea15b48be84c319d9447619490eb223a196a676c11d03c645fc8c0859b19da2d5a8c0cb5b19db096c6768132a2ff29b42cd8a70a2fb04a48bcc1f1004115b610c84c30ad945ce2d18de08adb08542b6917322f145ee8128470a2f3035c0a181fd028204e472d4cd584b6335272dc0bd1cda39c472d8e631cce10ac02781b3845e06ca8bbcb3d22eb02f412d8ced026915b625c863b0ada45ce00d812903f545c68b4916f0bfa180c2fd82bb145115b610a856d0b7d45be8b391690c521eac389916f0b3628dc6c28aa0a2df28ec6c28aaaa2db45ac2cd8a371e6a28828b5ca3b1e6a28928b4ca9f0b362aa28b3ca4f229f166c525456d842a04e40a185c30ada3b6a330c7ad21e115b632280211b5207c433085b10ada187c31083ef229e0e142cd8a60a29f28dc5508a2114f60ca479dc4db1e751a76219869c8abf08ac2af4ce58c123392334c0990cd145062318d448e9301b43a450f78bda453a871c6012281430e01790f69c2f438c8614db98bee385a6aac66f1b7112ce22984b2971f19e45c74831862620c2157c3252025020e04182ae8e7f0c3439f4d4980de01cc6aa8071001a35228b2c63b0c7a04ac00e84090286000a8a8c26722a139563368e549fdb19ac7f65163897a17bc7da516180de01c466e515f9fb609f28aec6931ee5456e0378073089a1174258887aa2b309b415951538bc23f8a8a8c30f0605453e182830b06223f528a6c5ed0af5452e2f782b6a293099c1878304a28f13e406c51458cde137a8a1c04701ad450622784929b7f36fc7584daf9b5e3aaa89fc4cb08fd42f630586010c0e333a7dbd0bd1f6d44f685e8e36a1bf297405e8bf4a17b437c85e513b817a229a89cc45d097944de2f88371226b14c401050678bfa419c32c51338cf61702898cda903f544be0b181c0830f056c0d881870d1e1b8a895c04500f942ce859862a8d4f1a9c36f8184a24f114423751258ea644563b9850ca07b40f432c51138e421432888c7210e55443e0e7854aa2031324210475b8c021d6c24750ff8c460aea87dc5eb08851b9631486e507c943de1048078a1e719e428b46bf8d5e1afa877c75308e5) (q (ReplayFast.packedGroup 6 0x47540cc8cd69a5f113c8da4cd7a39210241b783f92366166c8e6843b081a46e46978c4f18ba311462f85fd19ad34be8b68c930e7a114405e8d2ea3bb166c5d751db8b362f428d9c6732366215a8ead1c5062208a417f811d0c7a47240bb840906de0fe48e6843b081a46e48ea8c4918a631a426b8d3723b3142c8ebcfe90ee147568b68c97017a1cf41408fd90ec9343e68785f0a3a72f545ee8beb17662f2c5d180bd09ae0e1474851c5a392102409c814105fe0c0408e836f06fa0dec88383110c7a3ef41fc91c5239a10348dc8fcb22ce47442f891cf0b36188c5438aa11522288476bc4d7064a3b5a8e8c5d3094a473e2cd8a871522369c53d51cd884a191c2e151cb816a442a8e2d1c908120dbc1fc8a7115162a5439e87630ee647128e4c449158547168e291c78c8e46ca8e2c425237210ec7cf8aaa9cb700c4204801d0272050417f8301023a006406b836f06fa0dec188863d07f207f403a8219081e1054242917f237243cc72d85c30c8a19cc2f885fb237b166c8e08c5f189e46f462251c199ea1b4c36787ad1fd21cf43168c9e9cb746e472d8c4918a631a48dec1331fde34da8dcc66d09be174c328517f8b8619b433c91bd22fe166c5438aa123722a428deca7115162a5455591b988a2135c79f51b18b362a42883c3110cf6094c88391b1236710342e151b18c7a460c19991ab8bb63e62883c2ff220d438622791aaa0f7166c5c3481f8be6207a108c66d0a9d00c62648031097a036422685d90bc217ac3a082110afd174626480d9097a11342ec85e10bd61d042bfc4c90c760fe48c185d1237247042bf86790ce641ec8de81faa0f7166c8e18c5d18be313c5ab8baf0c02136c19087bd8f7a18b22bfd1c10c76132484984070ca2084c10b821b236610148d88447078643842bf91c30b36317c6278b5718b22fd426d907aa387166c61c51c18c7613248c181e316b631a461e8bb306421e1c303871b0f8e442432d8c530b4219e422485c1042619428dcd17f03f63a3e0b2854a8ba3078c3368e550ca2137c27182170636168474791c10b36152c5ab91b90ba231628e0c54b22fd3d8e1d885609d1f29c45ad8c3d18c2096c3c3860b0e2a1ce428f854b18b508460188741099212f423585eb0bc2176422680d91d1e1e2c1088f62a35f148c2d18598a0f7096c83d4211899218ec80381fb02ca121420584130422194410991b2a00f18ec2649183200e19e4339859b235e416c8e091b519614706339905b237602f48d588a7237f0c845c351bba36a332a82dcc85190602f42fe905aa35f2f7c5dd8bd117c22ce430080bd09b6096c81b87510b173dd4344858b0cb1401e31d84c92306424c20381e307f21944109821b2362101421d8447078643842bf859b200e46bc8928b7923760c8465951af96ca321463f83210b4646e2803cbbb17a22f8405e84db200e40da7b1c407235e19ec33c8f631d1600848dec165090a102c2098210a35f132431d8651062a084c10b840523663d8e2cd8aa119da28dc5258cdf94f6136c1908cde8f171d0426484bd0bd617842ec844d01b218ec1fc878b1f66078c3368e550ca2137c2718217063616842a5859b235e3d8c8dc51bb96f2174465651b996ca31fc3c38dc78a46371a8d7cbbb16722f6c2e8c25b0f0e148c30585d08f170fe431d84c9097a11342ec85e10bd61e2a3c7c3851f8d1e2e3368e550ca2138c10b821b0b4233e42a581e319da166c54d85230b321e2c3c787550e4211bc286838108761092747c0310e82424c26484bd0bde178422680d903c63a3c8d791ada35a1e8a8dbc24f045146b633d86790ce646e48d691b716d246ec1908710a36f46f419087870e361f1c88491b6a37b46d45c851ad817a46b23d1d1af1d1e17bc2f585e10bb21134264863b0ca20c541098217043610143d151bb96d2323c19087868f47424c8dc84c9080e1e8c8d9c5c3081612123d1d0930f4646c42239033878615ea3d1c1e30b6240cc8d991bb224a1e8a8ddd12516fa0c8465e5125817a449481b51b396d2323c19091b2a3732cf45ea8bbf17d644ec26d80bd0c0e0c6c194847115a61d4415d8fdf01b612428d7ce8f0bd617842ec844d0cda46ba8dbccbb236b02f48d551af89923ecc31d81e30ca2137c2718217063616bc2a591af1ec646ca3d1cb7d196a1e8c65751b399022da405e825b05d61c547ec875504fe150c23a51af967a2efc5ee8be30f47096c305851f0f453a3e2ec8a3b1d1e46bc54a86791efe084c20251b1884a1d9c8c583a8a35f132431d916b149e460e18a8d20a2d72aac53f84db064233648c14e8f8bd617842ec844d14fe19b42648fb3149e18ec32884df09c6085c2d78aa30c16152c0f18a9d0a3e0d0c51d916b144a1c5413087388e83132425e846b0bde17ac2ec844d01b218ec1888f990ca21d0433c8e8ea35b323c66891ab8c02416a747c1f11d1d44ee5df913b17d546a65d98c67187a0d2c3008b710e51469e05e84710eb21c8c383834b1ffa2b4a8d2cbe9191a3d8e05e834b1ec640da747c67b0cda19cc203831b00423a2c19e91a10b36466c61c8c5d18be313c7478aeea33746948cd8b13231a32c28cdc0bd114e11c48cd8afca34b2f8466591a39a662c8a8d0d19f18a631a46338c3d1d1e2bca8cfd193233e32ec8c68b16a18343047b7519f817a229c2388b012337) (ReplayFast.packedGroup 6 0x166c54f8aa114ba292c51b832122de34cc2c28a210c422a6a109c45d099e12f4093870f080e17dc31d81fb1b523ebc2fd816502e6354c09c918302860844849811d03c607f432885170426086c10b8dc71c7e166c3c48cd51966476c5bc832119ba1c6c2de87c71bdd335666a8b39105a2e248b5862ca39f0c843888cdc8f1347dc83d8bdf184a226c3c44e3f9c7e3b1e7638cd5170a2cf44198b7d1726161c878916b8f561ecc3da86d10e421c8c09881330a1a141c1a58351017210ac04691ce9d8f30c45a68ba318460c848f4853f1d7138fe5c888a917d230bc6688cc706423b1c71f8ed31d723b040bf80809b8f33b42cc859b1542200c52e8a4b146e1e261908e3f1da63ae47608ec7005e020604280808b332aa45278a3b242a188c8b54217899e184c2d885c1081611f2108c45d099e12f40938143241a17dc7d9811d080e18ec0f183f91caa46e43368211042e137c09c85a10bbe17ec30d861d07961c3c6a992111b8e483c2cd862d0f561c4c3c48cdd0b32148c5c1520fa41e18b43d587b10e261b7466e8b69170a2e2c2c1851f1ec5483e5a68ba324262b8a6e3d20f20f6166c66e8dc71985483e5c88be9185e3334646920f1651484690892150b36292c51b9213144148565278a3b144a484e18e8d32a42328f45288a63154a2a04513920f87620c74769520d8cd6461a905c3a108f948261928d32a40f02ac0985205823e0792901c11f19b944468888350a3f347e4633520186360a7a8ffc465004147f611f8350a25344a4316510b816e442a8fdc59b18bd47e62cd8c5ca3ef166c66551f58b3632828f9c59b193d47c61288228a3df10241be9196a3db1824192865aa167148c2ff90b2a3d7133467cc67919f147a619090f11fca1e1a2dac6f5208243c2018c5b50062478a8f3c40923cb0df41b78fca9d1f07ec0b98e8ea3c707ec8e9c01f0811474607884a2a39f0c9c3a651cd864a3ff4801865aa38f0e6470551c387023f2a8ddc325144946d6316917b8f561bfc3a9917a9fd737542384f699ed23fac81b51a7a1ea18ba8cfd19f08a2469a8d9c6911ff946ae6988f02a34b0474098519f817a329c8608b0c99fb33f48d251938b362a8289ec615093544ee19e82b49fcf31a48928c8e986b135c26d8c349f6f15f43d54f0388a20e7a76bc0bd1b2d3ab6237848f079e141273dc02104ea39c623385f09cdb3edc89e4e6b88ce03dc6bb4e5b9942321422891ba9c8744ec5ea45b584a216d26ddcdbb1975365e7fe870399de0d422dac03108120dbc1be8fcb0c7a0c4401884092366396c1bd8fbd0e0605dc10c814d1b12471c24bc3f9220e47246388409003a006406b836f06fa07c4188863d1f7a109421d8447027a398c7cc8f9d04ae176c2f186510b6615d40e085b50b36365c6588c17092e32b22dad1d31cda16d46cbc50d21021dca6c4c13d0276439c7cc414d84324724204801902ee18f418891b3003a035c1b7837d220e3ef48e384251cc6111c0a68d890b3646d42cd8409003a006406b918f188a317c26b8e431d5a04b47384d898622398c8e98d8918a632bc60d80bd070a3cea6c4c3111cc6362418d833d1b2e31a46338c4918b639ac5fc4d979b2e464a735c4d70b0e43726cbc0bd1b2e39c46ddc4d7194d36261888e6303e218f47cc8f9d0bb6178c32885b30aea07048c78c6915e6312463084d7064a3c0a0a6c409238e472431e831123660dbc6c4910723920c44731914f236210241be837b0c7a3ef41fc814d05fa051c8e88ed70be105360f88f991f3a053412b80db1b75398e31e8341237136265388a8b152a2a7422891cd0876111c2868a610ee60e146c447038c7a0c440f88031081200648d98e5b003a035c1b7837b220e3ef41fc822900ea103c20a915f0e0604f409d8f991f3a46e412b85e3094a31c4687859b1cc239ac6274e618b3639a46228da72385343e73d8e691cd931c68e78e628e070fe40188fbd220e10241bd837d06de007400c80d71cb618f418891b30452103c20a915f03c63a4418d82fd06820cf40a38ebd18e2478c2cd8d0f189e324c6598b13017a11447fe919b0e06129430f86e1235e32b2687cd0f188a317c7f38aee9a1f343c7308f6b0ade16fa65ac59b159d31c673d8c7118a632bc64b8cbb197a2c5c68780bd08a217f412c8ffd233e1bf430f86890a3e32d2638cc7118d22bcc6248fe78696135c3928f75055d31c66879193017a39844538e711ed6135c30f8c709d7b3af48e885f11dae46c2778c4511ede3f9c1cf4ed7a39e166c30f8a87154216c454d84d70b463bc275eca8b152a2a7455584d71d7a150c76e4e9183e20c4431e8f991f3a46e42f191ab1d22478c2cd8ed7236b313c6498cb3236a32c276bd18f188a317c76b8aeea3c745cc05e859b159e43045ef4e919cf63a446298c97197632f48dac0bd0c6d3a468c78c6915e63b5c6244e7b97662fac5ea8bdd179602f426b8e7b0a863a428d5d1a90936473a6ddc59b1b7546a65458a4f152a289476b8aaaa2bf0c4431e867921e6194409e91aa9cdb31a45798325235139ae6498cb118ee11448da4e69817a457c09b4e6395162a546d38a7e9cc302f47388e6b1cd2398c7308e6d0856014c1e7822d23c302343544dbb95422a7c51083251b75396e1288e5aa3bf0d4488d862a9cb700c417f811d062218f472d8229238a))))) (q (q (q (ReplayFast.packedGroup 6 0x25cc26485f5215233f431e80430fbe055c8a091ad92d60e1c4b784db0a0e3d3c7ad877507aa19823efc26d1d763bac8a18fc509b639bc25c896f016a351445840438bea0e642128fcb098617ac2ef80430fbd46a62cf8a0ca34305f40a6c14d1edd3af62ce89b4903f00c48ba8ebd09921e2c8d0881f017a46a42cf8a0f1cc226428d4ccc91cc22c7a40fd1a90b3e18f4506881f137146a631e8cc7103e2f728d0d1a10b3e40bc50651a1a05e331a8cfc0bd05023cec38283810dae10948cdc075026d462e6eb8fb09d7b00c48ba91830b36462c05e84c90b3a28144c68e611d79462e2cd918b0b3a40b450151978eb21b1c082518b8ce646262ce8a02a30700c48bfc78b22e945de2ce89f4a2eb45648b7c9790b3e2a72867c67b219e125c527516b81ba1d643638100a2c717bc185515f888e16ea8acc59b0b3a25d2883c61109c543d64b6859d14e143ce21d85a10b75439e21d907b8b42170282dc23f0b7d41060aa8514a03705f4803c25904f516e61bd85b89f3b193c06c4ef18ce616ea76ec177215d3af631e89b51406207e186881e83031b7c0c04e918b3616744eb4e8f847e169a734c30d04da0cc41824e438c4245626c4c2591b110d36383872306220d341a88257047e390c13d4e6784a20882731c23f044138662c08e18882b094420a4e61864a46ca72dc5a323d90d3636c872306220c24181811d063604cc1a68075047e0892721c177044138ee12890609b4302f46ec8eb89b1305dc13d4d0f9a22143267ec46b025212f239fc5e30e7d335e03a822898e30cfc456c61d09bd22a681284748f47331c3c5c0bd0e810df622784db06fa36823afc4db20351d066ec91b4892f46ec555437d8ea60c1e05e8470806300c424b840906fa0c1a2e8c75f0f8d10560cc8220860f0dbc8cb403180620c4418384151b850c1e0188311060e112463890f2860f18f418888570062125c2e88fbd07f2398c204837b06de2024638878b0f461d041838143028e439c7da430786060c1c2f1814109491e8e6248c6718a62ecc62d8c6915e6135c1928edd0a7a43723c5c031092e10241b788ad06f617447de83f90f1622a43d14c71827204f418348ad8622103c6e148a98c7a0c4442b8e631012109403a88a90636050c0a38fb50bc612942cd919b08a2113c63648a986220c0c18385e3023a0504252859b2382396c2e3860720b51e8e01883111012125c3d1480984da0cf418147a388120dec1888e630c7a215c2e88fbd0f460c6c0a181471f6a178c2528e432342171c67e47a3862210241b7830304ae176c180842500ea39a23c5c4970622398c31e8857006217441fc87a306360cf43c590ce8f470c44731863d10ae17441fc8303060e09b409c91a90f1746c42cd8a87153e2a847788a208ef3114485947418e82166c62747418b3631146d38c388ba30c4431e867b04a6088411284150ef2176c2bfc30902860c0a24bc31100621324093916286030c4431e840f00b608920a6c25921e900c6018814d23c500c6018814d1d1d00c6180844903c600c4037814d00da45d41808031029a125c21d806f0ba2166c8b6885c892f01bc036880910c220d4208ccf519d24582180c031029a132417f8301082212f406c844d0bb217842f5857f092e401c2e84497889a17642f585e10afe17bc849803103c646b4404441183c6462c8c281390286125c2e884110b362172208c59b113e2114208882e8ba3166c402449780de01b4456880910c245dc41a8411817a0c847334301899205343368301097a451c2e8878b0f450c0631d84c90cda050c8c491b885ff19ec12985c2829b053422482ff029a13348af42ff829a133409c90f2829b1d040a682ff081610241be8fca85ff0bfc208874123de053217fc14d0e8210241be836f115105363a0830105fe10241bd840f081a3ef4188863d10ae09441148177029a362424b42ff8e820c0420782fe86030c040188c7100de01b420a8e3a98e30c0488387411f7a0c4431e803100de01b41fc885704a210241bd837d06de398c21282190b861914638831b05fa04f40a3833d0be23af42fd91bd233e2182638c409003a006406b83111cc60dbc1bd863d10ae3ef41fc8e911f32095c0f88f9d0812007400c80d706de0dec7de806d07f236246388d0f0b3639844444301860210543a082ff84a20bfc188863d006201bc8e28cd723a90c063a082ff06020c4431e803100de01b41fc8857237210241bd837d06de109410a917f0b8619142f885fb237a223444088ad10c202f48d54741824e1d027e6c4cf081611f422f845d0811340631e8d009f5f1bd413e825915753b4e12781d903b60b6c0354ec7862a46da760c45f08113ae67db862c9c7f41043174def899e482a040c1f1010216647b68081099e11f46e3c36f081133562838fcd0c5122a6242821908491e2626d8c6c8b330064204421786de11f2109c5fd16e1084616282b082e7026c0674081899e18ec2fb918308ba12f409381430422424c08e840703c607f40fd870f027205cc0b28da91aa617ec7d782130cf219cc10b80810b3616648ed8b79182e32c465991e919ba0c842c2871b195a1f1c6f785788b33166c66a859b23ee41ec8e78bde81033b1c5c888a917d230bc6688cc719ba0c8438c87131da63b0475c86d70e4e05fc09980810699085e67685990bf6) (ReplayFast.packedGroup 6 0xbde04080310bee117426384bd0cc2184417b46618062131c040845d0ce617dc3878d01244e166c2ce8a0507fa27d44e3884913fe44f44f184db07623d3a1cfc32522110bce0598e608103486c01882f30102133c760839e85e70bcc330921b05e600c440485f70cda133c68091e7239d20262cd921b05e600c47c180811d82370c1888301099e110c05588091b4e332c5ef8e611641456627084d718f93e0e179921b23ce4622179d21b23a60bca2ccc59d12f90bce018921b05e6020426785991eda0e7e6e1847c869b07d47da42f385e6486c8ac42f380620bcc180c5f7099e42a2179c59b243600c42fb83f9099e0bcc68086790cda02041808da71f06370c91790230f561ed43b191c1069a11341cf8bc6a45f17f4649903f0ec64704226845b095648b62708c769b870c442098dc2a3831bfc36884cf084a110c03a80ab04fa04d412b811d06113e0e1888be1069a1ed47b788091645369e188841485e700c426785f70c7a0fe48e0922d0cda479c328859d13da27d46d389e30c36102426f82f31f0548b68e091e7239a17f42ce89ed13ea135c915d0f90c5948a6296818d0a95489e1d0922588ba131c23e42f78c7a19b417b84de9f6f18b40bb8fb6a44714b40c8854aa443168490fc523219d487630f85f0a43700c4263845d024e12f290cc34b20be404a90ac0ab1b193d8e263845d0087012c02384428063010c8f380309a8f135c3b287c31a6e1e8e822811d1a8d00c63d18f6318b600c42cf89da9ec748547b151bd8b3a27728d5c5a1047e17027b1c59b1ec5460e7e790f0a2df09b41854781864a1e027b1c7a30b3a00c44eb47a38086479c8d5866d1ec646f4018916f0f46460c8d45217889e31ca90ac04323cd484605b8470a1e719648798504a41f0e14237520b84a22e3a8fec04b075147ee2d186050cb147de12c879f207d390e0df8e42a3df16744f851c9816e1d028d5c04323ce00c48de804322de02f41fc91ef238247242cf89ef235627e28f7ccc923ab167c50751c9993a46ac65751bd8086479c8e48031237a010c8e080bd23aa166c1fc91890b3a27b44fa8f690372278a8eac673239f166c8c451cd8b3a28128e4c78b2379471605a88e0a383102400c807d239146f6021803122b3479c8ac51bb887616fa8dcc44b0b7d375e6eb8476a36f136c32c40438992010c33691aca19f0ec42c290cea35b049c1a084bd0bc2137a8cfc3b1219f433c316516d82ee0e0479d50cf8f621b742b04f638682461a75ec59b1d793ab62918cf984b21834344498b8b3e25e2021c4c919f2010a25cc5230b463d8a021cead1316132475685f5215212e4018804320772ecc6e0c59d1359010e2648ead097200c467e80431fd640ec6e0859d18cd370601884c919fa010c81d863d0bfa167462992090c5a2bcc3d9826d0e42370428384db187934f6261854b074a34f281dc63d13ba27542fe862d24121ecc4c2872104da141c26d8dc113a13fae634859d13bd3f9e1a8823f0b853ab601884b91d233ab4748859f18b53ab64eb89eb8b36276a4f0d1fb18d1262e33983fd1fc6177c7e5840b0b623bc2375c7210dd61ba4303898a9367401c10583489317113c26d8eac8087132431e80428973132467c84b8903f33442ce8a108fbf2aa4330c59d12f5162e31082b6897300c4264881f0bea42a43ef84b9235a26ca25cc0310992207c2fa90a90972433c3ef86610b16262c26486730bea42a40dc80bd205e27842ce8edb177d27862ce8ad2931716745f4458b817a00c426485f5215226e44dd8673037226bc817844f0c0e136c81b89810ea209642c547dfa19e02f401884b9103e1f7c4f5898b13c219cc7f386730b3a40b458b4fe78c120c947fe91cd0dfe1684393903b0b7927862ce8cba931727ec33981b9017a40bc4f0898b1db7113c7f58ffc93d702f431e8031099233f40218e6113d63b6c33980bd1cc216743af81b9205e2c0276dc63d0b3a1d7c5948c8d04da37024f5c0bd13d602f4264875f1fce036408e8edb22da0e0421d84c302ee467a7f3d02f130d27ae31e899304da37043af89e88fbf1f7c7f389eaa28318548134fe78b3a334433981b90ce602f464791411fcd27ae5088673236e06e44f551b78ce602f48929141a06e10ec3ac85c30e4647f2867c0310992207c2fa90a913fa00c425c90cf236e45042ce8aa90ce640bc24b8ce1037229fa8dbc97b12e619cc8178965064a33840dc896ea35b16745ea466197d616744de44b98f1600c4264881f0bea42a44fe84b90cc2433a8a0c59d15291986018863d099233f40218661241216745308a2504da45046e08529215e0e1c7e5840b0b86074473646618c7a25cc4b5920912ca09b46e0838712de46b426d840b0a0e3d3c7a2877507a219826e0c5f51b81433e4be859d1555010e1cc84471f9617b402149fd92d2167452744b98f1612e23efccbd0b3a27f225cc6490c4e207c2648cfd006218f43ef859d1556433c13684b92282111c0215141a2822a5225cc26d0bea18f425c514194c22a8c424904b0f661c8428384db14fe118c7044dc188c638243118dc1109112e629490af0c423f1425c85f08fbf192440f84c919fa00c431e897d12e648244b2826d2282010c3ef8177235a42bc23191b5909238228a0c43b0816111c286896b1f961dd429487ad209625da3efc26d0062)) (q (ReplayFast.packedGroup 6 0x461c337847d070204fc288843b08963d94571534d99f618aa9a5c66f0c7219429a4c25b268f02cc6f25187827a143c26284cb15e62c343379145230e17ec59491cb268b0544476534388a202d47f8c4711fe241221adc30d06b533be677930ea68316c42dd4ded8a5237b299fc06901e2045a07fce871c5603fc74f4e3189ae404a70bce171c5e38c471b533d81ee0f14250533b9ebe3d3c1ec8e34a6730ad40e282baa66f4c0c983533581d20ada999c0f11a8a17bc6ba5331874a4952997c6cb0d723e12996c621037e40ca995c52b072a3f2a994c1e70f0d4c9e07681189ecb16147b25325874e4952991c2b10386152c990c5ed0bbe0ad296fc5fd25bd4c7e2b785f091c70c8447153118c4603c425051598c4215ea077c0ef0231035602480d4986b456461a8c98a5d34c445f652778c4649da85ed0bd25d14c760fd82269e1707fc1a44ef7872a117c2214ef383fe1e1a738c61f1ce139360a583049c9319242de4e158c763852722ce451e1639341028ef69c8b39140ff82091c91391672282011de54c6e192832112fd38569818e14a633449c5235317863a28a2934c5e124d14c562bc92e5070d38562318e14a627099c1474d418bfa3502218c4311cdd389604880e088633a7407f8e24885310c42144007800e000a843d087056d1a46348827a86ff17bc2f6837ea5bf42f496f5309a61228426b2c6091ac94c465ca831d16594c3e190834aa583101c20e4e3187a238c290bd2c1242e312a34ac5fd0d2a408a986c621260617c2639d2f318e5228e4518476a6170c84558530999a2079c5ca53078c4639c2982c26904d60082981c26f04e200827bcc5fd1ef13c6e78d8f3d05d23ad281ec5fd207931ce59f832915a930d626d8c72927330d449c53019c0e0a4c1348020a5ff188c23382710be143fe0a58501029243fa65bc65f1b32328c26b8cb6a5fb188c82652fb96be0b9c53a52f981e20ac24a1c31d120524e661b84e1188524de49b894309c224e297bc94909a6250297acb3106522b1a979c32506422b025ebcbcd09ae2f5a5b0c44f16c14bc638687c2813b027404f85f0a59717f496552ef84b6096455c52ed9bbe43c2975c46b09794ba62ff8c8aa49718ac878924a9f4b2b0c7d252e79eea47b2972c61f0aed4b8e250814909354b86569891301ba2efa96fc60519110dfe1bf9240a5bb0db41e352db83be35ac0ec4fd189c23f4296cc2d11a4d4b5e33e8d58a5ab4ab414652d3864a0d227e8c4531fa14b462798e54a59f1f0c8f652cd8cde1e9a965c6070c122c0a964d05f0cb54b1e19292c58ba247b285bc613216d0a9630384e108a60a9432c52c38b3e25ea960c45108a630fa34bc4d10d2d4afe2c38a40a57b187c2f891358a5e44d2002c397000949962989264a57713843d152b98722110a95bc60701ba0abc95acd1b09214ace22887a38f561ea43b18f750f4612b23dec5fd0f794ac61629104a55f111c82851058cf64412109d10904261f0a3b5c17d04b21daa956c18b03360082955c621037e14bc1de857aa553166c8ea52a784b2182439c52a585b6349a951c59d17b9275e4eb859d18b54a86501859d198d4a7e0a58e54a53b167c2cd8a0ca3ef180c8fb529b8b3e166c4f749eb8b3e27aa94ccfdf0f5143ce87986fc8d17183c12c868aa2ef45dc65752978c0e114c27082a50cb91dae307876b200d4a5612c80b704f925d64ba859d15394a4e8e68cc8a52309643078738a51f1344946ccd90cb94a2e13a834ca513171c256528785c218ca942c2af2006401a49bc4d709b624da941c2cf085d4a06815879e8d8f1b1c3bd527f869633be677827c8d831bfc360510781ba183c22984d32246441c248527d85ae1d7293dc4d30a0d3f5631e8fd49ef33de4316527987623d422eac7730f82175293bc4650be149d62ce8c52a4e7135c2fe8b710eca1f0c6db9045023a0c6c8a4527192d6167453050f39fd212b22eac60709b643ca16fc2df0ba93f4e22984d31fa549be1c78fcaa4db1814602518b816e462a935c381098549a62319032a4cf0efc1fa5265837a15ea398c67f0e620e22931c4d109bd498631083bf0af5497e30d9238a2671684899525b8c06496a92ec4d11ca9496e82c91269f9f3f3c3165259816e249292bc0f121fd33c62fa852919e136de2288db6a4ab067c261525387261212928d1ef194d43b68768472a49f0964301829ea49b04ec7c5524b8bfe2a9a8ded1bd18cd49269208302a48f17f430185ff164d476689184d323b149169228a8f09a62a0a922c4db09ae29da921c305248309cc13a8020a47f180c3008ac88e7f1cfc91c435b866a0d6a91ec409084548ee19a8fdc9fab0c0c7ea85f0a47319c419a84dea46f17f46f252358bea18f4139852d0be1409681284aca467136c15c909aa46318840df85290aed40ae22685cf205541a6834865aa45f138484d502ba056110a913c26d067e0c1290dc72706a1474e85c83f0a383082c80351378c7a00841399136a31302cc140513d88b644f2883c72f0ec93e0e33591069c7f17f43018b2a842f38fc14040318062486c10b4ec19902167c4f34da78f561bfc6d3859f1b8726446f188c49b4f2c7c6f18954901316842de478987423f2a17bc59f1371020601880810ce60bdc2658fcd0a210bde17b82170061198626b8788842f133c204837b042d) (q (ReplayFast.packedGroup 6 0x8241008ef4857b0c4c15e405f84ce4eca015c02b07ba017aa2bc40928ab132425e531f83f63e640fa45738ad615cc2f851558ad24c7a67fcf9902d60c2a246c69922a90ee624683b88d771e941e245ad86e233fa02fc08b00bd08de11b81ed0d7616b2a29c0ed0569514625b8408a89f35449bd544d851a40c402380d0996f196c2fe8cb696832edc5a09343179d50461289410a37f46fc5ef531b975e0c845ab49a9928626a42cf92e996462f8418e8b889353167c4cac981159e0ca459c4981864a0c8455d4943928626044cb83291379250e98d8995063a26a2478c8e31286245a471c8e311e131ce63992e8a8973dbc5914acd959a0ca459b457f862215faa24cbb5017a2942a23c42b0e995116a2280b3016a25b2a22c8bb017a22c2a21c0f91c1d510633693ee876f0d941db543f8092035aa1ec0eb0949039e07380a8a87705240a280a8a87308d43545437824e4522a1ac1510a25238e47188e4a38b02f48e24d7f9afe16f2a19c321064a2ae2a18c59f13554c2e192930aa85f2bdc5af831d176d49b6303926ca507185c9415111a222141a6accd5901a53d361ed8f4ca43b116c90e542d837e077aa15c451016a11c27f2cf6f1fca3cd26d7cdaf1cdd50a61cd87a0a0bf417c1574e77840a080473b542784a216f2a12c255171d4ca6866932899df096c677542383b642bc0e0514d8bc64532a10c33f22dd507e18a8358a83b06fc2bd85ed0565506e23183fea83319248be5417888e193c3248399084a130c10e8766876b06fc12881d903b60b2c01c8223076a07ea87dc4cf074243ec6a953f788d24fda924c311282a07c49245415804204a492154138a5a06446a95411862e0654110540f86424b26964930ea1af097c056827ca1030c849c1930e8107435c041477d8c8a170a2a2c77d210217342a240e38122038a0b0c15b02c209eaa06c603213e401a6aac64b267e3552a05c0bd17e5502619294069ba30b2c6e854078c064d32a02c151280713d428a5401923202cc52a53ff8a22146e09f851aa67f174c2ec813f0276127a97bc2cb267d254619286fa926f24dc97b8950a7fb188415d53fb85a2441239fc13f02721cfa25ac31d1e6a0d240f18e6286f70dec25a8408a7f319c418a833906b14fde56e814509754fd66d481f4861307c418453f3834642ba9f8c0ab1ab94cde99b8020a7df186c27f84dea7db07640ed806905c539360a28e4ca7d7132425d536d84ba09f2988c45b26213fb62fb863b26d93e0e7c1814b1fd94ad626b909a8e67181c95a865c8803113c303910909b64ad21c4c36708021ccc1c453e9800e0dbc00153e788b635129f2cd5f09964f8e024847ca7c30ca413082ea8f33026c04f84bc84730afc3cc41b7847206da932c61f24ca4ec401053df858a06fc0ec528989ae3dd47f492890cb14f76338833b09bd4f6e2678482a7b31c3439782a122af173c249505fa0be380a353c02f04121a9c86142458036033a070c09501c108ae100822b04890fa61f49156820f026408353d784c20bb29dcc54727714f5600f801d04ee0dc21e5c8d711a6136c470437586ea0f2a9e9c439085a1412151c04f00a20a8a9e8c315049e08829e7c03903ad1ae635c868508aa38929e6c31527970b6c88253c9898a13bc25e53c7813203ea9e2c0b720ad4f0e0788118a783032c14a468d81121a3402f53bf81663ae29dec2cb04aa4ea29ddd15d1f8d4ee602581a88f370b5c0ce93b7051a19243cd854aa76f17b42a5437385aa0dca9dad3050042030414753b3861e0a4a933c06924cd0b0e30b82c30c654ec629783c10af50dce0ce92291f1a152c14883730092030401053af8bfe168c32c538d8ee64e328cbd19708ed4eb62f785e3093d4eae0f18786a753053c19b8010a73b0c4c9ce53a78b4235c29d2c17727414e8e2d0856ca743152c294939f8b6235c215ec2bd20614e7615e8798a7370c54129867b06b941e61308133063a1b3c86682ec9b7b18ec83c4d8b9b16408a050d2430142008237dc6091b7a404a356c367006e004a2a4c04d0a910926046824908821ab437d5383a7061c9a89cc4c722714e669318506a72f1bd46ea9036a72b0c6c93153938cda137a9c8c6071b7a442285fd0bf0f814e169c282baa71f096c91b538d86a24e2e747850ca7131ed439187b30e42142c9c3c08d06a1115e0488457092106be0d78562a70b0c6c3de53838e264dea9c0c43b1a714dfe08f9122a6fb02f47fe537b84b60bb29bcc44f091d4dde267847ca6eb43e48255373817a11da9b8c5ed0bbe0ada9b7c25b0d114db626386508d371a6c02f536b8cf6094c2de4d8b9b161eaa9b4d15926cf17b415d5365862e0994160828e86b719c41ad442989a210a296cc31325b100162678004a14318e485053638ce61d9a861c08521854c4e18793129bf3132c6fc53618c2e19d4941410d809e043237cc04f0df11c0e38186f4a4370834107921aa6bf09440ca81e0a6bb00ec035485f862e217a9adc4cd0a293d962248f64a6b305dc0f18222a53f4a7c31a53579f9648a41c75355817a1bd29a9c3170ca13d967b2866f26a3133428d534f8c0240fa9a2d049230f3f6c37a4f659eca13dc09e91449ecb1844594861b160217ec7b28af3089e18b43d5875308e202d49a24f658bf61844594862d0f621b242f086111652186c5808619164a) (ReplayFast.packedGroup 6 0x171626d905e892f037498341e583ca125a2b3d1130f6507962b38a8b0a362a542e282df155607945128979153a17d433d84c91e2a172c51d8a7f0652136ca6045cb8b8a2aac0f28a250c1235c42d08979153a17d433d8f1501b228ec08e911c83cb0b2455481e51516159e28d8a951ae216842e28aab256a1f1439084d720a907962e28aab12f22a741648aa905be35c42d0851b152a079433d84c91a0a505c2b38a7f20a648ca2b3c4630c4617d406c84bb028247946bb8e0d0ace382c857804b261917166b892af253e2a8ca478a7f0c16168453083c9076241745548585233e412c2e587a91fbe171424984d11ba6289406e88dd05b63caa4bcc51b152a3fcc5548d0f14fe25e455584db2146262a4bccff31552343c53f86010a362a5433d8d7f1ba639545128aa30a3e38643d587531fea134c545859f12f23ffca3f949f14e228ec81b80b5066a4f3446e4ff58a362a547f98aa91afe395455190f91c3135fe268851b152a3fcc5548d0f29aa29fa687cd0f09fe343c30d93dc9a1f343c16d94af1315343e46e851b152a09547f98aa9155617f433d8d7f09ae2a2c4c5851b152a19eca3f82ff14e210ec05a8d0e9fe73fcc308861514fe146c54a8aab09b63fd44c54fff8cf6113c7ff4ff58a362a547fa82c90c122892851caab0a362a542fe8ff49fff29c4229947f15151dbe94f8aa285bf134455585fd05bd0fde31c90a287eb0fdc3b783f4892f21c455442df892e0b7c46e8fff1552409c30b8a250292037409f8e9c9fff146c54a8aab1ffe48645274fff8a362a54555867b1ffd0b7e24b8aab29ae2aa433982df2506293c82f8a24a9af146c54a94d5a1f23dcaa69c14509815346064839d0901530628d8a951556336482250ab873234d27fad36b05fe168421d90aa892f29fc24b867b1556146c54a8ff51ffe2aa26bfc5070ee23dd46bf4fffa04640f43d985a10e423ffc28244978a362a545558a4f2432125c5545219a982533a24bcaab205e289424b9218a99f408c81e87b30b421c842df843b0a15533606180c91a1a3f2aa65c2611bb55326266934aa98f0e648444211837e0842a62c4cd1a01530e1708630915b0c6c45654c1847e44a2926c45b249a1fa2a5fc15126b552f605a90e0a083132c82048078bee201a0f2c63d0c76079451d811f1515146e28d91eaa9773dcca5cd11b261d4d6e33c935aa96f0e847054f1f8702382a788c51f0b06158228dc679099a112428d4359862a19ec1ac4e53817a04c2100cf111ca6080478f42f78b360bda818c2c1276a031c81854b58a46168c2b154b1817a2eda155c251245206648ca84c30bda177c1b4942303c2076c15594b109bd52ce1148223062207eaa58c145263e106411154af862a4414693c13d1a4d52b616582bf01a51efe22e84ed0f7e0dbc205849d0276144a926c511249a1452943c615250d1b0606e86c0a957096c13f54a9823e0c748248ce927ad529e2cd89caa01b403414f54a5866209b46a754a386364f5aa50c329134d527e130879ea93b14ec3cf549b809e013408154998e464c3a6efcddf2045525e1678db4a92b3c342bb549386424422937c5ed04e209bc9374fd79c9e14cc7eb8017019d52463399426a30710f426e9182a91f0ceca2046bd8732130a2e2c60b1fbe1af42e2548da08a413e3e087130ec6413aa45c7a50785522600b801b01a1521ea4380b5017a236aa43c92f016629ba20fc4250992102420f54858cfa3c52a41c31d06522e9a8ffc09f23fd4136165904c911719e418b82d302aa222aa40cfcb0a5648f2a3fc3151fd951f668681a309091b0605981010d823ff2980c7a5078d37c63238df0a5f3068c6c8c64f2602364414951d782ae3b3a826c61f037e413497c80f10bde052c24f44ab8a0e475c255547b89ae368c2564cbf986a32fa7bec6791ef9201e33c8806a8f3065c8f85477863a501a9abd357245234341c79254a007401c80191eca27703b4136913aa8eb0c5c9828292a3eb0e8c2404c9584ca0b046a74b0ba3ea2c2c2ff8c950c6a180c5858b07068647d2585d1f5161617ec33784f709c547d658591f4a8e70efca02c1bf0af147d62fe91f5265332842cd8ca8a60f18bc08092318d8a1eca2bac6490c9e5012297c52f078215d28fac5fd0c062c442ff923119492c2e30085ff0c0617f42e485fb161631d45888ca528e62a3c65491f50bea14a48578e0b02ee012c0df8ef9031a4ec44f98021260603dc983827b267218f437e831b26522dda8fac5fd23e951ce30185fd16220afc2fe85ff194a180c58885fb04ca06fc8434d83862e360aa38c317032a08e28f1c2230452193c18891e308412c2e2d78b0a98df10946e38420961717fc64a85ff0c062c2c3008c6f06861e5a727c01d0032033a725c0b5016629a2723d11711b908161028e4f1c8e07fc725546f8bc217bc15a546d84b24d1aa35c45b1bdd51a605e904708ed4c061ca83a708f64c02a33c63b09924d4e2fc9352a8cb0e5c9ed5463912a1202a30c2d526bd34fe2ef8d3ea577114c95d545f8b362df2a2ec32904c2037434a545b83ce4f82a2cd023064a416e3da8f790e46168482d8348a78b0e046c5534f84b24f149a741a18342033414953b38c8e01f42114f0d8bda177c1594ef9833242ba77ac42b0e59238e47188f1064a0ca447942059dea3c341028ef89deb)))) (q (q (ReplayFast.packedGroup 6 0x392c74683210652291c5658db529f11afe4788e8d1cba1afc04a8b3502420c9499748f1816602d451746bf9d2a12a47de8e9289d3140c24e8487062e0c4418a864f0c861924a8184f50a2e144428a813b027a4fbc9d68fa311e202cca8080d31682397c7468e5d1d2a13a45af87412a0913a618e811f1f0a1afc27448f19292240c08f8eb111e236e48e28934aa0f116c3f44427884e1d32a82d0bb1729409609886d30d9e3f647f49024a30f461c098550389ea127418b8311062a193c32186490a2e145409d813d27de4eb47d18a53151e238451f9343023e29d47588db9262d540622d8f8b0fd147168e29046a9ff258c5ca93431955342e1a587270e521bfc3d68d0aa9fb2a3c9a188e0a08f411c6ee54fb89a236b2a7cd4f9179a2ed47cb9343122953e62fe94f91216241c4798ff188a202f47f854f98166431ca7bc7411661145e32786490a2d53d6a7a80b5016629caa7ac933017a237a98bd317147d53ce05592f6a4af02a489a416d82da495aa78c23f0445146628c8078a9df0c749eb54ed8b1e07b2a75c78b18d1127627d849ca9d3055ca74859b29cd53a606981e5222e39baa73c0d31e9639ba4a7c94b0b36253aa72c9210b36248aa71c59b17f15386496859b126136d61668db4a9bf2ec42d18bb2893b118c327849d01b20504707519da33a4a62a6dc64d0c8615cc15d54d78c924662a5ad4b120465122a0bd1871ca54ee62d09490a3b7476c5ea530187024222814cb5f0f162e5247bc6c50e4204141f0850c8cbf02f405988f6893b4ee418b8311062a07f432f849d2052193c960914126020964a0b94b5017a09f2a5ac707296a1ed47b78b94a82f2d7c9048b5ca60328fc9048a3ca367459c0f25029966228ac05e91410e823e5a24ec65f062a0c5c9dc849d205246cc19482610c9e118c82e8ef9282e177ca6383c5215a4c0424d5417a32a1272980c4d101b61bea8d9c64f2582294ca588bb722821d045f650298cbe127418883150c9e4b041a28317063a4174a0b91411e4a0b8c0cc8ef9232a0f1469e80eb2159197e1888315062e197c50a8a130c9e4b04514930f0e521eb48a09023144d197e18893b90c92197c559878b29b5197e9dc864f2582192432f8af70f1606e4596465f862a4ee432f8ac7017a45043a08ad48cbf4ee4190825b08c6193c67780bd21020d2c08e87270e4a12f43898f7509a22bcc175858f0cbd12761888317277246cc814849d2602166c0f28af30c921e2ca6b94db83722b02980caef1442535c55d44ed89da47aa24ed02923664c042cd94c10c9e0c449dc831701b212748a09282a6034ee423183170622193c0f28259296a09f48b3849d298212f28b3c0bd16b540a68148315062e459a814d1b30c9e0c4496093b908c60c54a6d84bd09a2537412c93010b362ecc59e80bd065240a2980c259132a4c04814d0292025536e8d9831529b65376567859b15a5536e1888315093a457e59c859b16791276304811d0c9e4174324832921d61c6c3e390130cb613442d0915f093946ce3278315258246cca6ccbe10b362faa8d9c64f06224b049dc8317062a53642cd899518be2a8459180bd23655366327831727724b040f28c6922821e2c66852c188c613e49609146a9af02f467754c189a2417aa5ac3250c12192437e86ff1eea1c9c32d834928ff16849fcc23f0b794fde9be8b56a7cb01ec06753b98c9e41743c684fb09394ec62cd81e4a75344746ae449d88c603640a0849c84ff375413f535d86421ef2983c14309bd4c0605e8baea5d31e2c62f4995932a4ba296fc649037133a60988ce925314b0630d8141093d4ae608e8d4ca5330c849bd5283946e2d5c3c58b86a49b178c2ed924ca4d3178c926c5e90bde44c291dc0a50255487622984e1091d44261949108a433180422984d30c524a6424751f3a3e6329a8dbc6030bfa2c128d6c59b1835467e2cd8c92a29730d4655511d8186032401051139926166c64b50f98996493221ac60529690ee621a83b8a17b181c8db50a38bee487282ec40727ed08ae042822a9d1f17ac7474a3b8bae28ea820c67d2081415633d947e8a5f187c29741a1862e0682829c4cf2571408616293f882d305a49dc4fff8c3e4ec27fac2c727513fce32992de9a83189c6a04d09898e34227e8c45b27c93c5630090ce9d1f11a49344d7f8c0e3f422afc4370abd19a600a86689aef13249604d418bfa42f2687c30d24752aae27e91ac955319cc8af4aa397fe305426d8c0c953b0c349214a95808e40821f5c3eb14fd2a2e0a7801094ff043c9ae4a71808e033a1d7c085075d0ede1e883b6949f17848a54a3b8bbe17b42f29300944b25543b7c59f1189172e0658d5c869f160461442df8686137a0f2c2df0cda172c554851b152a0794527834f14fe18047b987b30e424e2c894434f8b962aa428d8a9505be0d3c26885070eea1eb431685ff0edd0d3e28d8a9505be186c0f28a4f0b962aa43368e5509be2a8c18d85ff0c5a1ecc3da87210e461434747834e85bf146c54a8aab144a135c54584c90a362a540f28a4f0b962aa416f8aab144a136c53f84d71516118c25d803114762986987911b20452896555851b152a141c2e58d411551172e33985ca93170c74a6549798e1e178481348dd8c2a13e490681471c19172e0dc8a7f204e0794527851b152a184430b8aab144a) (q (ReplayFast.packedGroup 6 0x35f437686ef065a188c24e8095062a02d4466884f29fa1d3c18b871d253e236a38ec317062a233432485ff0b0244a446c823f05561dda377ca6b016a235a376d4f3065913a653a8321208e15d2196cd7d0122127418b8087062a02542748a1f1432287450a8451023e51ec514861b065a28843a78581253e288a196c08709d20c5c6be8a19093a28740488a1f012a047c228947b1452186c3248ef9144617fc91584d1232a137c0a38fa2846b188c91d8141028a38240a194db0789021e055864f1aba021a0f4d37b05e20c6c59a8f49095d021e18a8087017a2ecc04a80870122127418a80bd175a2eac7598f8f08b2171c2748ac70c4619240fe8cd3023e02b405c883d107e096c9bd82f1063608d40f48f490d0a12bc376871d0dde53b43e2909b06593e3e2e38315023e096c5d98cd30b2a0bc2759c315010e02f42748ac70c46025424e8bab023e02445d6825b0c923e3c3b987ab21e6446c38a87190dde12c45d985910e724a7c759511b823e4dec18d8f490a0d43ce3138317062a52d27c7c7130ec64dec256831b1e93134426b84df176d3ace2ff8bb0810f535c0434c4786423a9a428c7730e4e05760ae834a810f02f4043467f8cfe1b6e36d8184909f135c9ae474f8c5e1ecc39086491ee205769ca8506810f3e3c24e864f0156357404a84e90c9229840438aeb189a2fc4311815d0d4b18bc7b887b30636109e390939882bb161494f8c46810f02547c78a61015a02e424e864f0156357427483170c9207f408f8b5906360c7c879815d15ae21444278eb30c46137c26880871e920d44213813282bb047c5ac831f0b0e057417387050dfe1b5c393813306a20214352415d823e2d6418f825b0c92057431685c70e9e1c9c9c6474f8e261d8c178874f0961057612d87ab0f6a1b44389872302660bc41a8815d0d4d43ce12d862f234e1eac3da81770da21c4c391813305e20d4403a8ea09f1f193c0558d5d012a024424e8f8f017a047c6214f8f817a0254048864f015635745ac831b233a19249f78c569e93096c36986cf1fb23fa486682e7095a12bc17884590b2a05747c7474f8b2a1d3a213c23f09a212745f8811f04b601d421385090ee61bfc38982e726b20bc2213c0750c9e10ec63740878e4e1cac36887630e4204cc2578509010e109a5acd38306952cc631184de812b02ac3278d5d0129145e1888317093a024451a8a131466188c18b83110a2e28e45989111047e533c94f8a3e9663134426b8e55147d145e18b8311145a19247a4937516b23dc204ac64f062a0c4418b8b31093a024427486490b2e188c28b8a35146628bc2288095070211bc3ac87530e461dcc2838d8f09a228fc32fcce709bd025618b83110c4e025432f4b5989a2135c18d84df147d025618883170a2e28bc24e8a3308a2024451a8095145a483c2c386e90ea61ecc3b9904b21e2141c51c925d147d02561888317012a13a4a7985968a2f02f428b465fa1124a0a28bc3110c9e0c5418b8b3109d2165c32f80f10156189c97b8b430a2e16142c38b591df24a0a28bc3110cbe0b2c31383171ee20c6c8b393210b36465494144e98c9e0c54188831709d22cc405586491aba34cc904831b27de145a598c0ab145602f46ae8b309eb33be45d744e9893a0c54909831709d202f4523811f08a23d6285fc4d70ae93d6613086030c5a1eac389949f1eb20bc2274c091093a0c5490983170c9e19242744d7d8c9e4fc2274c0ab09d235745d944e98156180c31687b30e421eac389859b09d2047c5d58d7d178d13a69eb90eb063635745d684e9211b53ec283504794d6135c5344f878c9e1924a6085109eb3164c0f24f49862e19242c0858514ba3cde0cc8f1d84a23c4e26192230b861064a5946558caa28f277dc11f21013ade27a94429d672ff45328ff118293ac608f8c4b017a2a32753c34b223643c25a0cb411f953a860f194f09d330c84677834b0e4e1c943688f75208a3a568248a8c9d27047c0714e8d970e166c5c84e5d81ee02a272cc25704b2096c6dc8aae9b6b4bfc6dc80cf1b6a4c0a72bcb9f1c97166c5d14e479736161c5e34dbf878a42b26dac36d262135a605e9416968334340d284c29253047c4944b358b2a2eca494d0f30de9238e08f845111c523c632e80bd217d238e7a493d68d7f2abc356d37d145515d608f948c812315d40484655817a2d722cbca13017a2aca28bca3f017a2d7a274cbcf14a62edca589046825b06240cb802081230c5c0488d5f025a19243278fd1019e02646b4813f2a0104b632786492805024627a809081c7392c49480bd11a90256478865f1195024618b80d309d212742438311062a193c32686430c9207f428b85110a2a04ec09e8655166a01bc0488ea11b7e013c04a80e1081e086c10f84191f563cdc7898efb1e62057435640918c86193418a831109d2145c324864f0a22145409d813d03fa0c5c24e8655166a3e8c9d684a301a6194c47182970c460aec93b86bf01223d8474a812d1cae103c10d8f551e32165c7234091890e195c74c8ea7025a02440718e590d6e103c10d908d1eb23c741748f86966b3e8c9d684a30ca63acc758865711c63adc31182bb24ee1afe2b8844b0789195632786490a2a04f406986bf1d663ac472f86550cae02cc05a88f1281e290a35fc64f0c92145409d84a3027a034c24386bf023e) (ReplayFast.packedGroup 6 0x17ec585811f05da337425684b1063613442ca84df0a2e32e232fc6f50e0a1c849c5870283d3086c0048087093a197c0f486ef0e9e1bd437f87270e0a1c8436b864906964c3c824831b0f1a2b6c60a862327311d3e10d8087001207a437a87050dae197c24e90490c921d0437a86ff0e4e1c14390834b261e1c0c18d8c4d047e186c26f84d10a1210ec3bb41e98436021c18a81e90e82395c3c691728ddf096c82141e9893a0c5432f821b0012021c324946b0e821bd437e90cd1fd2096c5d586ef023e188c0f446ef8dea1c14374825b1bba410c563465f84360024048849d062a193c32f86ef173a2f14a148ff117591bbe10d800904b6021c24e86ef023e1d3a377c6ef0436021c004825b093a1d3e5858de48e3b03c41658d748ddf086c04380090dea1bf4866825b05da0c6c94c8cdd0e0a1b5c7f4865f0122192409a80750dde307c30d84df09a212bc2ca8c1a8ddf127432783992901197e10d800904b6021c048849d062a192432f8bd1182e324c08f86f50dfa3fa486682ed29de4a6418d8b131966188c26f84d1095a11443c68c4e8cbf024418a86490cbe46645ce465f8436002404380910c921bd438387b51c32197c8cc8c188cbf086c04380090dea1bf4866859b0122127428b811f192d145e12d929905da0c6c31a8cbc80130c4404880090a2e1726a2f8b788a2f51ac0488311010e086c004874116a9002624e821b010e002428b83110436021c18a94f68a2f0c4410d8087062a145c2e490c1155d172618880870436190c32783150a2e121c0fe82970b922cec2ff8eb90c5a37943d587b31cb21b4436287210a3223cc6ae80c3019234348af4519820a040409881370a1a022c01485191f091726321864d0c9e0c541888517062e116c6ae847d009236d4294915e82db4f9c0a5816c8a2f127410d8087001300241d7c35122521c9c2e490568013192411f851700120a0438287210b4e1432004cd0b045e14fc32f862d0b9209f438286d70e4204dc66d85070a1a10ac1d780090d4d197e3d586d10dfe04dc9b686a68a2f08fc31782170f561ecc0bb86d10e4204dc28680750876478a274d30b16a1109e06183170622193432193d5152a44746d482228437021c048849d062e0c4418a864f0c9a190c324821b09d228d45158a330a2e28bc22d8d5d08fa109c1a58d330e56284c39082ab27cd109e18d816d14260c947b78a3f0f66186c21345179bba34442838d8f0eb2134451f87230c36197a274c091093a0c5c04384e9150a145c53586ef0ea23772377c64f06220c5c24e8091010e0c5410d84e91492145c3778a8514d6114408f8fe9219a1cf425694ef07f2134450f871d0f561b4409a807508451c763a78d4523a2119c38e474f94b6412c8118a931caa2a6238ec3bf152638649ab8a908ddf2a145358451023e0e0423a87510eb23fa436c873d095a04d41fc84d100ea1084377871d0256397a38ec46701d63e2a377d43f08ce02647c545178122127418b84e9150a047c18a8a490436193c326864308b63574061847d0192145c37787ab0e3a36d47b78a1e8e3b343489a8a911c322a4a377c7130ec64f5c1768a1f0b9e37246a2451786360c740b68a1e89d3086c24e8317062a189c04384e9148e145c38e84d11d322a3c30d878d0dde1d3a38ed3e72426287228bc49d062e0c542748a47010e19245348a611a222a3c283861b09a2137c18d8d3306862872274c21b0122127418b8315010e1924274416d8192116c31193111b6a0db42f6816d223913a608f90490da61b3c36c86d70eaa43343bd872b1bba13a4521850709a2135c9f38a53142a186ca5184de89d34c3c1a5835106360c7427484d10a2d13a627493e71b5a28a2274ca19166213a228bc23f06df169c284421b8122127418b8315010e0c44324821b1196235446b88cd023e04c436c86d70ef61cac987834b11c20c6c84642ab89a2141a10dc317062a024424e83110c92086c51a8a2b14660aac39487750696141c6c7831b09a236b451f42ab86220c5c10d83151456127451980870f5a1b0c3aa8f6f0c5a04046ee85170bfe036c5178a3908b601fa10dc091093a0c5c18a80870c92086c5248a852952047c8248a1f0d9e1b5c3118fe9219a1cac1a5930f06362a6426f84d1095a12bc2e782f1046b16540f2421b893a0c5c18a80870c9207f410d8a4710021ffc5308a8f046a04741558137093a0c5c1b7850d0eea1eb494f862d0bfe2a221b7c0750c9e10ec212842109fe0cb61b78d9c85571b4c36c86d70d861dec39581050a0e14341a58351011610ac18f90a6846b04c467186d708761cac7f3421b823e412436986cf0db21eb43618fe9219a1dec316862f29360414283850d0b8e17241f0808b09aa12c417682f100e650e20b7c45b1aba1e84a68838d1b6a4474981816f25f9029e6d19014812b04f49f74087865a35f4048849d062e025418883150556029c04381571d263aaa043c2ab065a0c4424e80a7062e021c18a809501560b2c7578dab023e086c52386ef1e1e0ba47b840a78256029c00e82348ddf29642c38585150e3be454446eda476050c6a742ab9afa127418b86ed05561c7407142ab862e02440438d7d0dda1bbc1968623012a0c545218a6114ea1d3c155929f14dd0aae18b8315148619242ff8581225229b411f82ab0b851c7618b8091010e))) (q (ReplayFast.packedGroup 6 0x3df25ebc4cb1acd20c606588310bde1e0a5e2cc230b3a271a5aed129011204125acc3a128c522861cd8fe30c8e22825a8c5f50c7a48d473d4b418ce6364a0b1c52d02c6152a59ac34328812cc60a58e1b06892c2e849816b05ea08a2341d2450d062a1256dc6450c9a0d82557cc9f09ae32c2556c03f00d52a5602b822895130f447a64a6f9e8e3d441e78f5c94a3047c5cd4a2ba6e602f413f4a139e9e3d6c1ea8f5e928f047c94b48f386220c0a477c623094242b42f385ef086d235630091b686cb3db4221405386ca014a21bd277266d014e02984372169213e13282c1056920f631d85f1106f11ac23480208f2b17ac92b4759813e450a377c66f228a04f428a41ed82be08cc0f646ed862e380235bc12908d602a234fcfa325c91a0e54c84e114f1197e9168cb28cab135c2698c0a8a3317dc3ca44d59ede3ddc8f644ab8062342224ec12509f60362213c463093d0fee21691e0871f39dc71c432d827e137a12fc4cd089207a211acb4124460e3a10dc5e30bda15da0f4c421225610720b7d29d254105b6324942682570e84844410d9bde17ac6a9409188a6134c34f40578122002424e92df046a0c4402b8b7f0c9e043437780ab03d104367f88c9880af015c00492df093a329c2cd82ed193d015e086811d046a015c05e864f02561d643a986d90ee604dc03a85070a1a134421d8421065a1092095c057046a02f46ee410d846a015c05e8009093a4b7c1888e530da63f643aa8ddd26aa2dd202bc009093a4b7c11a831100ae312c5ae811f0e9e0c4424e800925be24cc32a8b5d021a0b2c37682350c924204754809518d504360438af480af1954004849d25be08d410d83110c9e015c086816d0f1a04aa0b6c25b01661d3c93f831d161d04ae095811f161e357418e80ab20f904ae22d8d5d015633a432f8b2d11de186c061847d02563e24250813b1d55043602b86550012127496f823504360c5c327864d0c86188c086816d128e4fc49a2416d8c9202cc3a786f519de1bfc4288caa821b0b2c0b74057893a0c4496f800916ea195411a84870c9207f40b6890100ae173c12c825d04be2b0431180b3084e0a0408684d50e5504360598427050220dc41c834b06a20c6c11785190ee61dd436886c3026204dc0808085005e3e14869810d0d6e12ac1fd86828a33141c6c784d109be2e5226ac6c50dae1c8428c44278e0a1bfc39088511b1e2e5202bc0b3106e09f493f87050dfe1b1436b87210e4e04dc1a88085045e1e345a78507020a135402b874c82db0c4496f800908b608d418b864f0c9a190c6ae847d084e09640b68ac0884f193c6ae80ab08b611f418892df0012195411a83170c9a190c41e827d15821c147308d970dae2e5411f81370c3601d4213483d88b635740b6847c82df05bc2ca4801a01a0d2a3b0c6ff10a11d3e05993448e070b3473246558caa0bb612882ec8cab002496f83150a2f2f7c2cd8be88a1337546ee44ad823e53ba11ad2df093a0c5c00483110c9e2a3451e811f046a12b436887631d2a40540558d5d14e512b60048317062a0c4424e8091046a086c552864914a228f454b8a8d023e07943e091fb155a1dcc284843b27de11d403a90790686289a23ac64f18dd08d618b8315012213443248009093a2a3454b84d7155a186c26f831b14a208d469542ed8c9206647894235862e0c4451e811f0e261d8c17682ef0b9e08d4258421b8012024424e831725be086c54b8a8d08ea134426b8e55155911d618b800925be0c4410d8a3d093a2a3408f831514a21d8451e8a5106360c8431a8aac84370244004849d25be187c18b83150c9207f410d8f97179a096c08f84ad28922ed4228851705da0c6c32a90150eca3f643aa94ab08ea05dc857854317bd19562688bd709be2fb228bc7150eaa3772256c31500124b7c10d8be90b3652dc5ef421b80124b7c188821b0caa12b45608e611ffa145c5ca44ad893a0c4496f80090caa2dd40488b7f095a086c321874f172a1c0c38287ff8e42363a381c45b0e051d3e96f800906221954256845b0c86086c28b870384fa095c6788e8c8cab086c004849d25be1c0c67786548e07086c9a246efa68a326232fcffd200253ba256c21b0122002424e92df062212b430f86490cbe2dfc5ba8b5d0dde1dcc4288d8f29fd12b610d8009093a4b7c188865f16ea2d743778727069612b4814904d25e51bbe22886ff0ea60a0423a83810a86382c5c3465f8dea1c1437f86d70e4e04c408f930f0cab32ac37a85178dfe1c9c256cdfd0695086e004849d25be0c5c18880bd1afa1954758908116b237f463541e99aba3152043c31d0e2253ba004c49d0a2e07a410d8009010e12b432f8de88b2b116c2ca465f862a16142c386ef0e06047c32f47039df22f1a377c3150c923cdc5ed465f862a192477c929f04a22f842e185bd09ae10ec2d0850525121dc2256c51703d2002410d80870122127418a8bc5023e12b42c2858717a63be45e844ad978a197c30d825b0c921bd437786fd0b8e3fa486684ad272a0bb2377d09f0de9197e2da8bd88b2b11f47c493108a2f086c004825b010e024424e86490dea1bf47f490cd0cbe145c2da90c90b8e17ec585811f05da337425684b1063613442ca84df1979145e0f485850c921274043821b0012197c37a87070f6a1bf48668fe904b6024486390230b8e) (q (ReplayFast.packedGroup 6 0x4f840f1941120f9431e2249350965f48245974ac5a4122e7a558cd33174d29660538ae71562298456249c38652408c3d5871314b2377c8d0878702ee412c4e150b59f22309a856c3291c62427e2cf850d138610ec2b650799f1e2b7a825c1e327a13e9655184d709c230027c8c59b18613e3e2cd8ae29beb0ca47ba90cd1bea404a72bc0dd272137d626893d7023a44e267fc24f279e3b1a638c0bd21912f1633e8df4973713349a94aab823e303a274c4e9158a13a4a418b2e89d313a418e930b15cd22b61368149028a33fc15d40a7a0e6029a106c1451ba5029e10680a71e151d8616d94ae841b2f14053c639014e19b410683150a310836749820d216a0c44785820d216a0c445e2420d9cae1d8433680a70c722aac1068b9b0c7219b42cd8b4d0a32015c6038c1b1ee61ed490994d50e462b8c26888ad069508361068c1389ee52fa555c7610c72029c3368a5d15562e6e18c851895572d2c33680a71d622aac02b8b9b1fda02ac9a28c0e973742940534aab982e2d2c33680a718062e6c800921309a2303c56f8f912271083610694e48ec319b405386390ec22e7c2cf8f8f0a311d86856876116962f1405380cb0cda0c5c7f68c0f023e4d940438ade8ec3029c1068921213e167c45c420d9d261d84609866d014e18e41068b9f1556167c28c8057135508368638761182619b405385f718e2186c1068f0b099e3402106c66d182e29747d280b310a2342c36886ff063604c409b827d023a083412b904a98e303f486387611826055c33680a71d9e0b8c63884d1173641e41888f0a9737305ca6a8c0295572e745cc90011736131c55550798cda41e2863c761061e42d633680a720f318e428c47618ec23a4e7498c249f2318749834761814e41e43b0866d0c723c2c7c88df980ae14623b0c0fd182619b45cf8c17169629746fc80b30c361d8437a5079a0f242b678580a7213f19b431c84cf26a541e607e8c1302ae41e456f82bf1d9d3e9689491110bfe134472a8c209bf33e945a54c13814e132c33685f7213e304c6808f0a982742b40538df914c62d3c0598c13230d37e6856909f014e37e47c8c59b169a07947c88c06a15b029c265866d0c724d4c8564f179e2e12c2856cf0b213f029c6fc84cb01fa19b42fb8b9f184a300c3008f7322521eac37f909f14ba3e940598b4b0502340410589c6a13f029c265866d0c724d4c5e2508d8c3613e426f507da0f2167c4d589cd2426266283ccb9f184a484c5a54f77823e441a609c11d023e3ddc609505785b6507a825cf99138d412622d92bca08f3db423f4fa5984a300c4908a5d1f2318049a44f7788ba4f227adc31d1f52532a759c6ff0a7e09ea70cc59d11710b4e0de8fa0814f0b4c0538cfb866a0c34338873f22193046a44829295c3297486f87408d2745747d840a79eee41cc0538ba50d261e2c5204693814e2e945cf866d05a618e42fc830f0ca213245cd9431202a51c44828ac51ede1a4ca1542c194b63034a058ddc814f41cc05382c11d663092160c0a71d663d6a053c6390cda17e4169830f0ca213247588fa50c36029c7498eb11f4a0b4c30d830f0bf219b431c86510992029c57087530b36306c608942b1bba5394055931305822b8c3018cfa95c31eac7b78e1909fe2b82053cc25182e303c82384d10a0e029c3ba811d0f5a489c7c84ae18cda39546388ae0a08f19b472a8c7118422b7c2ff8cfa9f4b3e947598fa5030e3e947498eb105a60c3c31c866d0bf219442648fa516e21dd42cd8c1b24f63042806d00524f53e96758866d05a618e47d285f9061e1944264900c97db17e45f6504392d634bc4e05029a1d23ec280bc0bd016a233a113c07b044d405613382d510bd40366128c03182e303c800d27b0eea2dc63008b709fcf40bc56c42d3a0e63ddc16984c925820b4c7f38f0b0cda519c7594fe785a619b47d2946717893e966128c0321be43827cbc0b320f914e6300844f04c214e429bc5370a7a37ca29cc601089e18a43d58753293e14e47e34f919ede2b7a7c7c31713550b4e83982d29f1740bc56f427f88a202dc13f921085a70b4c7a44f4d8b3a30ba169cf771e9a3a641698f8b181d0b4e7c782d31fe2298a169c2d3268624927c7cf911f1e166c3c581e49f1f0b4c9a194e485a70b4c7c74f91984a4d0c4908f8f05a63d6a7c7c33b06b13d367a68f77a9c62fd27a6cf491d623a647a68f771f17166c6084f778cda166c60d8c2f1746047c05384d109a639546038c290c36386463784de9e9b303c6128b9f182e3d347adc78b14b93d36336811f014e13442698c030c36137c18d8d3328e22b7a7a4cf0b17893c4e26684490e6b1cd47d24f0b8b3e529a759c59b03ca1e2c6174eb1899a112433693fe9d332d2c2cd8b4c9cbf0b44189824f032a397a74ad49f0a72449a6e4c43b1b913a4e2cd8c2e9cef18747c884e38296138a72fc6ed03c2042c1b049cf95ce46844e74e5985aa0eea70dc0ab00bd380606092d49bfb13bc33785149bab032c6c64dc9a02e14326dac39126ed36b605b90c68887110c1494dab889e37ca6d1c4d11ecd36762f7913e9b0f131c6c34d97869610ac046822f0d51110e2f784429afb09648c54d67863a3c2c79a4d2b9d860a6c74e4cfba45633a69ca8d3299c70c741a54cd3811244a2637c31b19f531ae2f7828e8a23132c2884bed861e) (ReplayFast.packedGroup 6 0x9440ec905d02590ba65d3858717c10ace1658069285a0944153c2f71f0d06de22e876c8237046c032c06501d9046e076831b059606fc034942d03ba08fc0bb83490e4e1bfc14080ab0235008e0df862108da0ba401182c504aa52bc9ef942d007a014c0d4826506260adc334944c80a709bc028c3370565008e94f802300a2014c0db82bf257e0a9a029c05100460ba420090230f561d4c0298587120a3ec45cc405380a6243a200c40117c101460118051036e0afc0f2859b054f2a845488a5d14f6408c37587b2836f008c0df862117fe37342c381b680a3008c17481bf0c4211cc81187b50e46014421c831b054e3de41a485a121b215de2bb85790bae522a21cc4730d2610e46978c76887311b47dd90230f664724375892080a30ba423990230f6a1c8c3d586ff037e154414b8f0100a205840da90db11f20c6c6ca8f790f7a0d2401c84390e92394247cc2e908e6408c3d48fdf037e1884a0e82b11c863c941d580db11f20c848718b6488e72e748e4895880474a7c0114401922e11cc5e1402380460ba420082bf276206fc31088f9067a1a4a5ced1c91e1a2502349c8f9216a38a2200c621037e36f4200826521c91006174846d29d10ba60768337253e1a4c33380ed059606fc17485871b9a01945ce8b9908022e9a6e6ca5b14ca100452b42e98d26199c165846d037e444417481b68ccf0b2c0df862121590ba631382cb0c4206fc13c8dcb00ca1d141588e431e4a49a40a092831e1e0ba475740658596372c0df8f011b9a18842a980fd052e0c6c6ca8065226a4cb48ac87a5028e09b492681431d3e3c3c3338eae91f347247868941220e23e2714d1c91e1a167c45e4d95837e50b40ee823f02ee36526dec1bf056204ec767469388da4aac0df8621059601a42a981dd255a03b48a1811b827a046a076c2cb037e03b41584023837e188401186930fa3099415f90868d27055c23694e680474aac0df862101fa0b2c03485531b7a008a029c6931775008e2a883cd0046252c49d87d1121e3dcc300844f0f561ea43a98fdf1f8e4a7c4ac8eb309b63034193848f2712014a011c551079a162435886a10f0a423c0df82cb00d250b40ee823f02ee4a7c8888023036f2a84548840114f5008e03482cb25560f340df86210aa20a5c6ca831b036e1d147148023260544465e88bbb08022f82886c2cb00d24f9c09f93c2a20f14fc6ef50ad84ca03b415b4d1b88a6188485684e10bda346a0bfc17f02fa08bc34650f9816e43be3168eb91bca1eac2a085cf21dd11ce22780b70c023dcc3d5875308e63ae2786cf730f561d4c78650f38a7a362a874c0b30a7e3ae2200c44f09b618842004f0d8a7a3f1a200cd1b0bda3c3415b831b01b6100268dc5fd0c4245642bb83ab0b42123c68d909a8a6f096c227853688e7150423941b3885606ca86ec4e10c023dd47ef909b0aae4872869c0c50041431e5508c5f12b236b45c450b584da0aec0a08f98a15b138422982b3056e0c6c06d8732a13f188422685eb0bde456415d83ab01b6124a7d5c46d04f23d2c3a0455384e24cd2293c5ff2455149618d82128027154c293852521c6004c7d580dea0fb18841098c0d0b420c6ca4a476d8bee18ec7b1876ca09f3dcc3d986c50c024aac0df9129047e076c02a806702064c0c808c0db27f93eee49d91c9187136566ca83489f0f4a8c4da4eb392b2084c7bc893b0b4251ca669d1290c5a38ac3d987b519a6018c39087230d321434283834b045e3bd274cc1bf0c422ffe1329086857b099415e8bff01320ada74ac1bf24c138c60dd818b03b936f695681dc981b136c81e4bffa55a4e725e2c4db29a92d1e62c878b15352ac68f691ab25a50b46168931304ce3eec0c5819b111617e431e91ff257a03140608ab0965f119495e4ab184ce0c347dd82d11557066c7e2931314b3026c06849c385b62f12445c26705a2217a378c3291c62135c08f904e846708cc61744e988923e1a273c0d91d2508ce2ce89cc81c313a409e92d881b3038483c823309ce036234ac4d704b238c486e8eb30f8115ee26890f889cf19ec81187ab0f521ecc38987211d320ca46728f7927ae13446fa85a1023e2aac4e18831123a51745ff90f9213e29620f6c1550d29036611990790c06038481187ab0f521c4c384888b065209846728f79053e43ac9f0811d01b207b4273815f08721344301859f0b3608dc28f949f089a5152273d0230f520ca43d5871321d6047c7bc85a10f661c847ba90ad181907b638993e10b1e308a06cd0230f561c4c9f090eb023e047413087a90e12180c194829f035633947bc843909a2140c55881ed098a036425f84bd070e11342f085eb293e15ec28f8521185107b65f8859f0a72166c0f684e70d5e1bc2558c6ff17ea2aac9be863b098a4b5c52e488b81c241e411990230f661c843d587530dfe19ec5a58b4326fa28b42cf899911162d246de8d8f168d222e33d888b11ea50aca338b4694a3114474a44e986264fea070c0a709d2038483c8a510465296608e811f22723032528d0230f561ea43898b2f1bea4f5c5308a508d2b19e48634233814e42d2070c0a709d22964301862d0f561ea4389870920fa03f45588f79165e098487593e10d2a0a7c0af8233158a48245cb859f0a7253b480880e0a0fb2964301862d0f561c4c05384e9068a2ac47928b2f05c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d6e03482cb278604f409f93328493008c2c085870cd22e8460c82491859155e2ab875a8fa3131432847b9a0461ecc362949b0f6a1c8c39085fd0a0e1434894834b09ba023419386a88493408c3da87230f661c842fe85070b3e1434894834b09ba0c9c1244785861a0cc4958476d8b3e230a334c3371ae2008c1628255002204fc6e985b08ccf116c252465f984e1614662456b8cbe324a27dd36b0b423de418d8153273513d623184fb1c11126e2fb85f10c8211fa248c6790a21037e06f90bc876f0e047e340dfa06e113c7e38457091e124406f8fad076d126649c909a855307c4110421b97a24ad45e340cd819a434a07cc4cf01da11fc23e8391223903b6267845f1eda44741d1848280cf17ac2b584a480a719e46814051a7c611fa011c621037e008c7ff8053058a09540ec942d007a4c0c0284053804606fc02980670bae041c07c85a10b5e1a4c5308f7900ca0c6c07640f9837e15e410d802300a6175c033862101f20aa494f869280cf4a7c0334493972e161c5d744038bfa135c7e742e98c8e16f215ec90f0b0e2412033c067057a008a076c26d01d90af627a91ea8553134424c938481f303e40114067804606fc03385790436188407c8499036b052c15d40f9837e4b942f59442812716fc1b481da80cf008c0df85a100ce3de418d809301db03e49fe40938046168481e84d11ef20c6c2f780ed0552383a033c053004641340df82b3239210e40da80670bee06fc14b826d24d2052c09f81451d563b0c76a80931d8906d62a881bf00463ffc029904d056606d48e48439057a0ba20dac487052e001c07c813d028634a46b08d4308063e1437381b485d3116c2fb86210f6e126a15ec023209a4eb415491d681db06fc07c82b080a7008c0df83bf28e645342d7805309ea019e27d90fe80a73a542f583bf1c11008e02980ed0046175c0338107a57e292a033c107004603b42eb86b51ee61ea47ef8693037e0af42fe86b50c4216847bc831b0642427c032863d04da42d49fe81411fba0c2c32693f480cb28b42c38a368047014c0768065020e0ba401181bf092619a481187a91fbe3dd403385fd0c423de4917831b1c8e427c26284bb097a0e1c0a0936889271344334903c80cb03b40838053004606fc03284930cce19a62d082bc8ccf40f42bbc4d123d5124e15986690166342c18d86011ee648c424942bd837e1884832821b0aed019603280ed81da041c02980232416175c8ba417f847e1012076c17f020e014c011920b01da1a8415e85fd0f162ebc4d6890702fa4efa15ecbb7122e2f0c5f089bd296205f4814417f820e014c01180ed08960af418d817f20b6408a15ec2bd0bfa06fc0838053004603b481187b30d8a1a843c2876d0926199c49d4785820e014c01180ed037e0af435090230f661b142fe8d2f0edb124ca7042bd820e014c01180ed02ff0f34350817f05791a8622586790a2204fc5eb417f9ee61ecc36286010802199c49a80b32252342c082817f1d71199e05e90ee88032564a5e8c5e857b25048e48c4081db0b2c0768069027a051c08c4053858a0954a5793df285a014c9de8d6a80a700f416281bf0c424aac15e80530351041e1a18634804706fc3108023020e199c35087d10d6a10043a446a18d421a4a333c107004606fc16586670d261ad483e874994b6161c54846b594ae161c53d46b194aa161c536469394ca161c55041078046041c2eb8cec820f008c08385d70b1307942cd8a7a820f041c01185890d264ec4350c2bf23ad1a4e55085d7857e3a622c4d2ab0c4206fc165855300d20774956919303c9019e5dd85871731008e011806702372eec2cd8bbe80cf019c01191db020f06fc2004067a9b2008e08d802300ce16242eb810718ee161c60041078bfa041c2c390e91235041e81187b50e461ecc3908279037e30e4530834b1b1e2d9418d8c6d04da390c9fe8d8d244a0e8c08345d7a0461ecc36285fd037e10042eb85872359175e0df894b01664d1c685810104ae0c6c8084401a0461ea47ef8f750bfa084c85e84db063610022c4c0670bae1624334cc850b0e302a2ebccb30b0e307a2c4c11b00ce3dcc3d98601056643a46138473816623da21ccbfd0b0e317a159c9590b0e249a033c2b30236019c81187b50e46339c1e68157087211ca249c0b3268e040412b901088e7408c3d986c50f561bfc2fe8551052e11cc874859b127d11ce2c4893b0f0a02cc86b86b501ca040221cd0230f661b143d48fdf1eea17f495583cd004618840df8551213e10e423985d70bee253c24985a10cd2001c13693fd0be2050487b44938bfa3f7c0df940504360eac9fe80db0926173c9a346699ef20c84a2f45d7a95a24ac0598e6e88e716244a586b101661a8475c810516ba1ee221cc1bf217a136c200c5a1280a086c1d593fd01b61252033c11b00ce0c6c685834b0e521eb47b980b31281019e955811b037e100402a806726064ff406d847308723dcc3d986c50206166c4b044018802046c0ab8b6b08e610e42fb81bf0c4218047b991290f561ea411f86ff1fbe076c84f817704f60b9c2e7825727fa17c406d81410922134489c90f716ee40045c0447392b23214827860101663eda21cc59b191d100601189e08567475c08dc11b05660ba420085871c95100616581bf0c42154c0118bbb175e346c5e384c71f0e) (ReplayFast.packedGroup 6 0x37c3368243088e133c0028397233209261ba91d308490396009804d01ca090c152832b014e17fc3368248854b1874336802305490cae30e866d0046161459a82a598fe09067b987b30f6a1c84391815c81cb19a402680130cda008c5ed858501ca029a06fc01301be161405385ff0cda0904124d129047e1d9a121cb350025090600980df0b0a029c02686690cda03965ee91991d79037e0268023168e51c4031c9ff0b3a3302026c0130b0e029c2c0866d00464664015c59f0b36281a009c04d005632cc0318585182e19a45e88889110e004c06f894b0f1a31dc7b994bb0f521ed45bc90dd0e46324c1a5831b005250dc54840299ee61ed4391834b064e1ecc36287a91fbe1eac37f85ff01664d1c86b810516ba3ae49b685cf00521a6c2a483b309ca123a06fc04d0056018c2c28c17085a004a015c0630bfe1614026866900562f8444f889d017f18b43da87230f661c84283850d1b2e44a2015c02b0cd2055c05f80630bfe008c31687b30f6a1c84391834b0a0e195c2d88eee817f004c0318585009a19a45cf878d178a2eea015c02301be18f4009826d04920b2c0158063009a17fc2c28bc501fa21b443580bf1805037e01582cb00c617fc2c2804d01fa29845a5882f105a02fe0348cd28057004c031804d0cd216142168b9e80270134009802b18ee313c6978a9128e245da009c02b009a004c05f8401190902fe02680630056004c05f8585178a21b43dc893a817f19a44878baf1776022e26d8dff200a141a009c04d0056004c0458c5f009a018c2c28c2700d2321413682cb1a5e2a84989830f28e238c45b880ab0da604c408e834c81170134015808b178a30e2058d14926260474903408b81fa018c2ff82970f16022c26d85070ee61dd43b887530e5e3dd406f408b809a29eca3880e4802703f4026802b00c60a5c04580b100262a84a38929281630a5c0268063005603f40458013009a02c4a38804d017e0c8467080e593c6167464040bfa8e201344d0859d170902c666f8a36802717fc0728b89113e227462f8c8504b61d042278f73017e02c43d587a90f3e3f7c00940e594c22d5c5b284db089e155c606408b8056018c026866917c22eec26d852680570134045826d005632cc62785371296039454882bf07764c4c187819b031602aca2686370486324a072d1c9189d00ae120808b04da018c2ff804d0056256462f91c90c5a2a843d582bf07760c3c3a9819b03165134a158243194100ae15282410116018c2ff8585009a0de4195826d090e0a5c239862d0f561ecc3a986c50e42143427a82bf26260c3c055944d0202041423b808f01ca41fc01544f5900a1ee2239c26d11b20afc1dd830f24e6066c0c5944d048625121bccfab065721743dc892c854b0904045826d009a19a45f08baf0f16292c15f83bb061e066c0c59273178e5134121c01d067a5052120c53701170134334808b16f232cc5308bd08117018c2ff8585009a19a404582a517c2227c44e90c7245651c43169129140a1ecc12182410e42143421586a8854b17fc2c2832b054a298441787b8854b0de447e88d9064242fc946894509a20a921bcca6116ae472447e432b8bfe19a44878b39175e36b452594711f0d0a9615f8623084e099407b81411f3a5132045c0630b0a013433480230eb6309c5a58b9f0642022c52e8c95217e050c0a58c0f2836212427a408b97ea09e45704063809a008c6628cad00c62f1463f4063811617dc026802300c62e0c136863d198a32b43348bdb05b2188c1248953054a408c54d87b3057e0eec98986c5031602ac0628157020a16b43dc83df1d990a96334802317b60b6481187b308e61ee2124c5f7221a4f9c98883790789022e026802300c62e0c136863d198a17f4656866918b21e2c54d82bf07764c4c18794710336062c055927313fe326c41b824901161d7c63f424997b617f444982d912a6408c688912924561ecc28682430482137447b86a88117188c2fc9031192a1e9418d928f1af5018e02680230cd22f6c5308cc4809b008c2c0808b0656008c2c0804d0116018c4ae82490f1a3504874406380c62572045c5810046022c026894d049215d462882a5129a17f431687b30d8a1e340598105088e00141cb805506ea0fc22bac581004617f487c82a48117013412485870b02008c045857505b21ee43c68bc5127915d616c87b9125e1e2c46d94710ed9022e02685810cd2008c488894f0bfa43a2031cc6523920caa026c2490b02008c0458537009a322c786842d18c901360118249011614dc2c0804d18f2018c628842d888e0e5c69a40639a5e0a92026c249011610b42fe80230a6e01a416580fd0b0e16042ba84db01fa0b647b98c0d1c561ef43d99389047a013403187210d324f4c396457585b221bc66945378596188c89d442d8cd2008c2c0859b17c5022e124858100461d6c0458cb900461604452866917ce350403482cb01fa0b642c38cd286572a9ca38859f1415022e124875b0046160404590230f6a1c8c3d98721065629845bd432b9ada4c3c5b342a5952651c42cf89f6811719a412482cb00d21d6c2c3858100462cec5e98bbd0a6e2ec4045813f264d022e59d84db108e0b6447c8e35179215d408f91d906560a94216808b0d5114de2fe85810cd2008c29b894f8b3e2934a3889b691f344e40a081390231)) (q (ReplayFast.packedGroup 6 0x1b9c08a8013020e0af4213c5fd125a51b453642bd820e408c12887b30e420af44518a4b09aa16842de85bf0cf210ec2868748857b408c3d587b30e421d4c30f936b05fe52bc2d0843b06a63d2c81e939b1bba134409d81530a1a109c6494107800209442fe80090c3e189c51088e915de02dc8858eb9161205dc2318229007207840ed82e306a64dac9cd8571027604fc25240138dce04542c390230f561bfc42480130d62378c48c4013909213ec90482bd020e02dc00944fba0461ecc390858705fe10ec28684fb23591b9e37384390f161a4a424c58700023e3a373c6e7113e482408a86e71092227c5d781071147408c3d586ff26f9227e000886f94421e2c577484980120b42373c115001200042c382d11f1e482481187ab0dfe124c9be810685a352bc129867b06a6053c1ae4115822a0b7c9494115822a0b7c42482d10dcd2126070800105822124437489d868a053c96c48958b0e221e00082c090df26d442ed213134121262ce8bdd06eb484c5c24115822a1a4c94980010b0e273a08ac11506ea0b7c373437586364e9c7bc42df8b0e3c2a08ac375022a3c2c16f4375822a0dd2373c001058219be9048f8686eb161c16fd17500020b0412c85fd1e96379208ac0fd0aa200041ba81151e16297416f8ade86eb03f42a880010b0e0454160917505bf408c3d487091eea1eac37f848704b2053413e8f8723da35947e48e250dce3e4a160c98d0b3a2c7a08ac2db04aa2a2a009c259246d000608a801300020a460cc866d1e39000600982910eb6000408a861d0c7217d4992932b24524c0c0108f6d108e17c416f854709020b041ba42dfa45207d4336861d098619bca1d82de8cdf11ec04d90a128420c621bac34326710a4608a866f057e004c0ce861d04ca0a441ba8f8d009214de06880990a6d19be00981150cde06340cf861d05620d0c13880f32671211e16283398672374c12a813f002119be08a83430cdd20b617684148cdf0454336861d09be004c2a585ed0bd648a499882b1287600040694553937e16144ec432b8cde0caa29bc3430569000608a801305961874416819f0002343407485532642071c29b4001905a067c91482cb0c3a17d41588271000120b6165861d0a9617b4404c34328a5201604e80d08f7314a47f0836d20651e663368e768edb119c27a475b833a04323acd229033e008234dcf6d0eb10fbe7de83ee81ab027c06a42b780be29648a441158026045434d8b8f089649bc15b867926810ade9ab8621215e06fc0e782b68eb3447489f46b7985216744e4469b8026045433c8f370026045434d8052856f03cc15b469b8c42382c29481bf07261a6c819455f8abe11ba34dd0af0cf211242e1821d1c16012c29485f51c2a2b0c12f454980d20b2c0f041158026152408a469988320892334d12708ee3f1c05586b70f1629da31bc1170abf11442278a770b9e28aa08bd05908dd000607482b7038e000404e81168aaf2edc6d08a528a930e643e984470a564224293d33100fa107a27ac6232679123e5fb878b14bd0dd6132837285830264067804705810d4e33d831b06a620247bc42c18986152c1d38d0c822b0dd4009811505820fe49149331273e055c158848f057e52b427a806b01e610c227ac4f50b0a24bc46d8d2f127913d6467891b1a5e2462247c11506ea4e7c8eb4473a88a167488c43f9874222546f742c186ea004c914933108e603dc158c0211a1a07ce1c98fca8233130c1c98d3c822b004c2938393074a4c0c91482cb004203a42a48119022e04540e38139149e02a208cc013091e13d42a481990a4e0e941c99229004203a4165930306e60dd496e838101561d648c2811903a2071c85c82b1063607cc2e185bf0c8e16840a58421097a0fe42ab8f79181630545fe8f69183d07ce0098527074a0e4c914802101d20b2c2a48119038e0ac40e884f526060dcc8c2875901560664247817706ea4b746a0840b15ba052c19e81f30b6215d47a78f551e0e3c8478c855f1ec104660098527074a0e4c914802101d20b2c1ba8119058218dc32bc5b10b7d18de09e93228583004c2a4848f09ea0b2c29383a5072648a401080e902320dd496e930306e646143ac80ab02ee350421d840b027e2b7431b82c118162ff45329125183d18de6a0933b0aeb3ae434145498026149c1d283932452008407482cb26060dcc24783750a96177c99085530a6e072c2a4813d0229152618d92dd070213d405585490b8616fc32385a102961e642ab8f79181643845fe45578c4e16145098557194a322c2698cb88aaf32dc45189388a930c6c20c8b0b044639142a48585208626fa2a4c9f71416276445389e48a6f04f408c42c1a0461eac3a983810876102c56e850108ee24e499d8fcf0581149e00984c31f9617b42ef9255059634342a980e9038e046409e82b489eb4cac1d08b591f9614b488e448f80260dd407884738bea10b47e58393074a48a41e288ee885b14ac6df42c185822fca1bac37506f2004a1bac0131c1642bc0258393260641341ba804b0a5217d40c6843686f3382c294839326590dd66b58000865718741a184f709bd0a9681187b50e461eac38983211bbe3bcc88f424388b63ada072c63d17d9037e5ed8585173d014e2d880528027146c009404d8b0e4642011c44f26dd004e009804d004603946568585014e) (q (ReplayFast.packedGroup 6 0x4a7c0098001001203d446a862d0f561ea437f8f7501ce05dc0b68eb90156084c2d082252136086c26884aa844b401c591421b9ef2426c10d83250495084e0c481971eda0944174847e82db00045108a4b0d261d241cf86b481cf029494f800102be03d400483110c7a09440098627044208a40f8806502da039c10985c30c8e0892125c661162508961c8841d1aee140401842138b661462073d11d00f63db492080e7004105b61288311044207c411482e90b7e05b422f841926ed05b688e807b08320d9207ac009014a057c009816d031203d410980a5032e004c22d861f04a2000431382e304ee116c31e85f72482455496d421388720f047ff81c5038e3ca41ec8e2a81eb187c0b6819703120c4431e82510bee0004313852f05d204b49208e7b27520b8c30f92db01ea3934033416d862209440008627044208a40f8835f00cb0b8c01c81e0801302940af85870012004c109819703123db40bb8001253e23544ca825100ca0d5c7bc87bd0b4205b417485bf044a414c82e80ab0ae908961e1911d0af20d94849869884274a7c00089950026084c2d08f7900c9084e12885f702da16f42df82210c7e49a4849857903b2076ca4583c307d6178482940658002468c5f040098b0e029494f815f04a2189c00080130012092c0c4845b0c3e0d144ca85f709260b8c1098dc50c0644c431682250f5200e438481df0356493c14f826100c9124e79281c51ffe10e688e90a486bf116c2678db527510d5e1a289950c4e055c1718eca8497088484981d903b60b8c08790a482bf004c18080a5002610e405282ff00263f3405294af26d6071412983150cf6004c1a3818903a607ec28c8357000604f4125835f02be432c3a14439a7a23b1c180807b21263b4a091c2e31d9d039e09180e6814b02941a9d4b7002509de1e092e284272b3c5918a6115750296052929f0b0e19ba052c0e1112a09548ba86030cf6161c009814d0c5a1eac389929f0b7a0c042d080a50b3a081c66493e11709029650289a106523de2009c0131df202920f3c6fd0e123f22052c013215e067400990af04ee029494f81771c1600040f388d50c5a1eac37f87130426155c1a986790926168421c455794ea053457b43538c5a1ecc39082a5029a43d2152caed1ada2ba2109c21325f607944b68a1928b628ba0f3c27700264a7c85780a502ee382c02585290bea000430f9229054a18f40f342a5a1ea084e0a68ac7156626141528af6814b004c6f680a500264a7c8578e0b06a619249148213000223540bb804b070218dc1c982b1248204a47e24213a452084a1a9c0a506a6004a21cd03d09a200c412f4353a45242bc0bb8e0b00960e0494f80010426124c2d08353022f235431687ab0ea63f1c08b8b0486a740f426880310002235421c8636842718f48578e0b009614a42fa861f03cf07cc73d40a5802648a43588679253e09dc85781771c160e04000835303ce168405288d5042605340f281171b1616744b740a5a15e382c02585290c3e4b9405281c3081616fa0f3c213029a07944438557147e079c4be46b180264a7c13b80010d61045e08b814d089e2a0a443c4d5029a27f2424c59d03c9124e2de81c309251ac618c8345215e05dc70583810bea4fa46828f7d09920d4a2ddcbf90b3a26fa249c5bb07d215e213bc0131df2004c70585f50926004c33d8001253e42bc13b82550b8610ec6b885a1033a48a40bb86b1080a13ec0a68a6714d648cc53a46b18026382c2e1840b253e42bc0bb804b0a52000430f8405014a13ec0a68a6b14ea28bc3788a6889f726142ce8af284ef004c77c80131c1617d413b8493a152105c6f842778cf6095420280131c1619ec12a85c3081642bc0ce929f02ee0e04000821304ee42bc705804b087348a41588401906e049456e4353842609de13b82df829a079213bc59d029a25f44b989710de2259a109c277157e084c0f242778b3a25fc4b2821384b628aa052c5f508c620f413b80a515b904561c9840904bd004e94f800100260b7c27d8115184e300c56f8ac526d652bc2d08353181a4e6c0a98c16822b13ec16f8013000204542008aef087230e42498251064a135410985a11a96313a200c01305be13ec3588c8508021e2c37386928d63004c16f84fb022a1ac400088d504a218b43d988490dd648241688bd0909348245dd46b180022bf412886b11ee51b9e18b82bc8d631ecc375842796260b4633c8404822b045416890230f561ecc3a987210d610b4618a82d10cf600045778e5f084d045633d87611cbe0452358c2ff087652bc18a82d106a64e6c286815318ee37fc4a544fb8b0e0b7c009800109f63e3c358843917de2e5c128832509aa084c2d08d4b17e51ac62c38f91002643cc2c3818689f7161c16f80130d62538c00086270b0e036427d8c0b1862222c227852123ee2992358c587000213ec57342df85be1ac4337c8870cde4a4a358c0e105be004c00088d5058245d431687ab0dfe4df44eb42b397c233245028b8903cf079c7f241158002321421c869305664d3c5914013a53e1ac400985f9022a002430f819504a25044114803903b606f4849909704ce017c02091ff0ae64b8a358c1150012004c15ec5f9032a405416a941124d20a32009c6e7002610e434982b3057a00040838b22857b00042c38ae7020f180c12c8de68027) (ReplayFast.packedGroup 6 0x2c0098008884319842b544158292051c26f42ff84a23be40cc9089082a00ac7b582ff07da076a200c4010e0e1ed4316841f8c0617fc58e440185ce401c55d43b996de134c5b2402ba7da3dac110400b80560024a63800b022f19b48cc400b8056094400492af022e111c2df91990c92191431f920b02ae0f342009411032a16c410d82290aa207ec03d826700be0344726809b003a026404f94570f6e45547758e9d1d923b9c7618ee308520ee4046800a8803045c000800900564abc31382e307e3482c8eb4353824e086425f85ef1c99086609384c0822f00ac1288009088e16fc2d8802b001246643238447022e0c44034946106a60fc40cb92410afe393410c803108410fc6004844700d200ac12885bf03b615c47fd42498b62392208bc249001201a422383f5049200240348353005609448cc8649091e05dc22385bf0b42191c00088d528c2482c1f8862d0f561ea43a98f75081210741c081170abe12621a9c44706a50fc601580092332192412884470b7e107c03d8069091e06240bb85a10c8e191431f800111aa518482e8837025a1004092841328ae0fc426883ab0f6e095c316903d0f561ea437f8fdf0aae09ec9bc8588891f42540ed441f84a2422a124c02b001209241288399888e195a124c44724cd084e529878b176d045e08b8556805700ac10982490011025622584f7092100ae0158009012a092e3368115888e1af41cc87d30ece0874295841e81df13cc3cb813d0a250256109800900560254a128001089619b42668767259a08fc0774095805600243368767088e092c109809502ae045418d93ef07ea0754767411580020a9c69982de812b00ac004866d0ece08fc12581150426000416a8069012a03be0319129054d025604a80ee869f0d04a2040638bfe018a124c4470f1a133c1cb8249000900ae1098009069e10e40158581252500ae0158cc4869f092c0008009088e10e41a7443d82524a2a21cc44726ae0e6400e8526880b09540f0912f03bd0fbe1ce838d26090e2e0a5814709450d4e1c583bd07e10d3e1a782a684974abc0044213842637b494f824a869f516416f424b84260004125834f061e099c16f8f6f0f561ed4368872306960c6c18183051f860ace08e920700bd092e1a7824b001200041a98f6f0f52111c7ba83eb047e16fc2d091ed25520aca1f5cf6f0f6a1c8c96983490566167c4a1435380020b7a1a7c24b054d0b7e16f898d0b36264216fc59d0b3e2c7a15bc267061e0eec15b81431f890ade133830f07763f0c181424b81c2084a10dc2691821084e00491c70012004c08ad17f1d2101364c2859f15dd004e2238397000a21fc1f74009843600240098213009a014c0ce8f8d0a96046408a81250bd64f22026c0130436013400482130d6e17fc0ce854b0bda418c125859d0fc61f844e280bf1355092e42d8859183602fc5d1421b809a002400982131e9101360048013009a084e0008109862e50440ca82511ed608a40ed81d905aa00e2031c6010c062bfa026c04d00261d6c03140dfa65648a406693251eda364423f404d8a36086c031858500260024998819d24520ac4135837320c6055c1128d331d760c6c15b824a80270134009800901be297c2c082df14b9037e00982130256084c0268013001200041f590790212000431380d9099e0c0406f410980120d3c61140df814e04242c0865f182e037c2d18c0d18064fc4730421384260fe400942139e9201360098009009a161c2c28a9b02561614109404d8026101407a8009025607f42c282d90b0e00044498b1d009a180c12c934702da0d4a202c01300c60b7e99292291eda37bc00940638b0a161c00480628213166c610401385be004c004800102122fdc56b858117ea3cdc336867b17fa48245cb43eb8cf200240538e3a82130b7c00980090002189c24785810bfe09445709223232a0bb484481990bda10541c082291ed6106402281d903b6403c15882e3021207ec21690590cd10d5e05e8dd686a7254c3b080de80270b7c00480010c4e004c8ca82ed04a242240cc84150a5608a47b583c5083207640ed900f05c604447dc42df85be49c416f878b0b750b7e2c2800904261614004878b0aa61674630421b8b0a0024000821a857b2b8c2ce89828497180c31687b50e461eac38982250496484c4d1424b8b3a359c5c5422597c616744db421b964a16744c7421383ca16744bb40138b0a161c5a340098436084c00980010012189c9f980d904ce068418b863d0bee0af41289411032a08a40f88e0700723db489a81db0be215bc17485bf083211f210dc2131df200040098009042641e410d862701b20c4431e88070496089213bc1f10afd0896301862d0f523dd411280a7184e305c5cf839f1805092e00984cf00020024109862701b20c442fb861f08b611f423f8051072244dc92080991c9a127a112c59b0a7e0b7a10dc0090002189c009830101b1084e1a980091e9105b67b787b50e461ecc390860306960c8c89480a58a1a10fc21e90a68013029407a8008801b4d4ca08800d000503d633c8251080900260528ef9014a00240ca80a500120c5c00985f701ea18f4133805f0342032c1289411045207c401c8f6d03b645542b985bf0832385a0afc5f7209103d60528009062e0944a0882bd0452424c073c03903b500260af8587014a)))) (q (q (ReplayFast.packedGroup 6 0x24014817f112900a6005802903422ea404a810911590686005923f001218a401487a91fbe1ec436e8037120e2444482844f0303148c85983b10aca0a6487140378012037401b8ea4805300240148ac900162b1c472923f0c521eac083c7531bfd00a63588028812b24240838a44805348fc00486290f561d4c00586271e5e0b8c0148f8d0702531c01b8ea5115a03747e38906806f04ec77640298012002c91f86290f561d4c44980290702166c5dd8fc7175d00a631380091e8e3cbc171923f0c521ec436e81af054e09e40fe819504a2504477f8f231ed600dc1238f090dee06b40c0400b8802002c1cd862700121ac415981570129002e0058401079a1ac403180090c521eac22184451046208459288ed16023dc418d8491162e3d945958a6100522afc0f2915105be099c42f81a103e20e3447b44918da2154a222c443001610041e686b100c6002431487ab0da217dc2cd839709221fa422285e71ef9124640d85531625111622287e90c922ccc1bd85108887002ca6e43f394962f6c291888a812b3b447c682e28017002420080950c4e1ac415981571da20b8c0ce800a85670e6c1f984c303a63cba04ac2b3012a3af404a82b308020f3435880630b36110c2ce87e50fce02fc4fa44438d42100204ac401079a1ac4031809509222f744aa8899112e110c05f8cae89230acc15386b100c610041598095079a002431487b50e461ecc362835106960c8c3b7800901ba125c08180270b3e1a32221c557001203747524095879a21cc43a8bbf241202fc647809518f50ace35884010566124418b81951c0e03ec22188a70b36243c06e85728887065418b8063099e0e5c22183f18156149a0d7c5230b4a06ba159c2b30c4e0b8c1f8840085670c5c0ca8e0701f60acc9708573801a055c74e42b38d6210040ca82b3062e018c00486290f6a1c8c3d48fdf0e121eac368800d242615cc055834b063623e22b9c05f052623fc2b98fd307de361c5b948f98012125c47f91a522910ace03180090c521eac3688bbf1ee251dc18d8b690566452247bc19511ed23be4778f6c91ef1fa41f98f6d039a23be0f88fa0915b16744d748a78b362eea452c44d08fd228e11082291ed64f3a35ac1e50d6a05360a690c1113f05dc44ec0ab21f5100600484010c4e22561718f2e91171eac37f87a9205633e2200c75b0801221e686854a8803100431b456387624862200c40105be10042b18ebd10ff166c00494770b3a03944d0456388020a9c00494771ee21994403830f134a167c5c244018d62189c128840105da0664114810900c91006313889505c6475c44a82510d62018c2fb86270cf2132c68084e70802158c443887f0b3623a243fc67900c64d249a38abd156a173443f48878cf228845118a1b0a4221fe44e8f148ac707944769349157d100631385f7099619e468084e7112a0b8c12886b100c6002431487a90e1221fc2b181770b36100451b8a7b1496262c46c45638bee132c33c8d010ac61d242cd88fd2426243a2b1c62904a21ecc36287b10dba221c29185630356075c02a80390446078c8a78fe511963dc414d81028ac719e444e8562910f2934a3b8a3890ff19e400486290f621b743d586ff03ca222c860887f110e0ec4788889d889241ea44ac6b10211224e2cd8bda801b0c5c2fb8679099634049a583450019121618b8e0728fa12142f681a0911725546f181e4910f02cc4ad487f816624fa1bbc3c706ee11f242dce1b092d15d62f785748a27099c289442d8a5210b242cc33d1159019e2ef806681b3189c06c48378c763fe23f1c60724391d0e321874281ab11e406a47e1899241723dec0a7184d07ce29581f285fb0bf492647b788be414a35cc0970d710fee31e8e7a846308c41fd47938c1e4f623a4c60328d91d0e3248d588dcf3b740a646b58012369c31746b182fe1a6631382e300123cba349c0b311d119a633c8d008baf01243c94589815604120f5c00915e6125c498417f82fe1b9c0f543bd8f2e13cc0a393ac83d705fc0f5888b0c7a0c5c2fc80091efa16ea199ce4d1f450c4e00c807b009248f2141c00916562faca3b8b92844f17bc141858883d70ccc0bf81eb032a0c5c2eb41eb82fe0c4c1998195062e07ac1138293291219a2113c3bd044d19be42f82690cd307eca0845d78dda217c11380190f25089e18b85f924d2089c982431382fe0c5c0ca8312866705fc18b819500260c4a0f5c195212607240f5431384a2123c01c822882ff37b42eb817f05aa19a4189910506664b6416a8313220a197c44e466982fe0b5415b817f05aa4a7c1a2800913523c9a0bfc0e102fd198609e91048cbf04fc72a417f8c6e039431b929f02fd0fae89c8b0c82ff19e415382df02fe0faa31bc0090b77055c7764589a0a615d22c3c0cd255a0a522bac269019a47d4982457397aa31ec4c58b7c8ae303748ab8dda87772aac1dd456b85aa4c142b5439d88be4b521c6c39d071a03347b6913e877b0ef48a6456ba76a006c96a455f8c92088226ac5a309a9155e07d93c708c244fa2a9ccdb017d149e31691290f5608fc368919b0451144e16a830f1c024c4a169c2d31ed9128e0558d8689330c5412789c289270e6c84443f387e6117c3f44491872e133c387946510fe117c23093e5247910a64ac88e9064a243a169c1f105a5002e1cd84c28013) (q (ReplayFast.packedGroup 6 0x1eac37f82a71ffa1ea42678f750b36476c5dd8b9f015a086c044422d89a2136c72a8be0844f1ecc39087b10d92141424483e28437094494f8be1217a136c0d7c5a123763f3a044c8450c0618a43d586ff200e3ff401987b10dba1b243d48bdb07e6148c1d88cf90702159422a83e30dca367c21f848c804f002c0138069888e42aa030c061229d009e0058009054e06bc01340618b361e2c5d7402783fa0f3407e806904a23a5c71b8f23004e0184044824c83d709cc13b41b1803e09440968311055106be05586030012056e31587ab0dfe056a0bfc0ab02b7166c7fe8a4a817f068c8578114814b096463840a39eda17bc47781f10356480447940638b362362015c529214500a62f09144801b1bfc12c928080170024014800d15a618bc3da87230016189c031802b13220d4411f8699033a0b440ab820b1d7d00ae02b81991df20454015406380520b7c0048029001a2b4c31787b50e461ecc39088211046002c0fe80571ee20d4433280630bf205fc59285ff01463df458b40a3845e029405f4063801a00a4476800904a218bc3d986c50c4e0b8c0f280b3042e04140bb805503c100360058637001a018c91484cd2662097c0f98021093a1022031c02905be0036031817f001618dc0148009022a00340d88cb50b362c8c7b880e51301018e313800b00ae18dc01480090c5e1eac37f80a32416018a051c1770332166c510918911d100a6051800b02b606bc01480090c0618a43da87230f523dd40728679099a112455887a7050500a601480a3035e056c00486030c521ed439187b30e42002c0ab921324120d2c18d81eb22a245240b581411a5507ae5be82830a0e186c3369262835f056c01480090c06028c31487ab0ea6244c4dc81af176602d423b83810b3e3e345ee41af8052056c3ad82a682b700a40048603014618a43d586ff03ca3ff435a91168053028c005815b0d3200a40d741b1832a015c10d94110f2e0d040fd41af832a015c00486030c521ed4391920906960c6ca208c6912c202d429340298d3205fc0ca815b0016015c301878d0052089c1f8829282b709440048603014618a43d587530dfe244c6f181e502fe04545ee815b176650ac05a8bcb08ee519c1c2866d07322e8a0adc00b00ae094405189130012180c31487ab0dfe378c0f28195045201d4368800d17aa42642688133026e0474055913900be2f2c08f8b3c81471a64051819d0a9605fc005852b006e0f140ad40ef889203ba0adc5df0bd64b8a08ad4c70211041e76e90068147028c083859b22fe05fc08a81070146166c8bf85f90012180c005861b054e16744608f7128ee472c18d89a113da0c3c13384631fa90456153859d13fe135450240a3814606542cd81150016015c083815b1ede1ed439186030a4e380c05a895882b7028c0bf8117822e0422051c59b022a3dbc3d587530dfe041c23680090c4e0b8c0698f4b1ffa377468b8a8728ee132451b92090145045608386030012166c48786290f621ea43d986dd1eea1b1408a817f17b602d40ad8be10b4610d46cc8101853604020adc1070012180c2cd86290f561d4c08a890f28562f1c3369466822b002430186290f561bfc4879295149500ae1718251005600a2083c1071d22041c34c8009022a166c0ad41a18c7219b49a9415b832a0c5c301947716ae0fc402f4115a3ba041e34c8107022a166c9099209239a17e431c859d134219b4267901c822b0a9c083c17f02121e3400540a3954201963368d0080c70944032822880530944451400b801600a40318af311da52f458040638d3205fc03180290016002431487ab0ea6028c0838c3d127e02d423b83811f19041e34c80a3033a00240bf8063005218a43d487090016041c93593ba820f067400489311766262c42d8b5a814700a40518ec10052028c51280090d3205fc031862900161eac05181071d21028e00580290d3205fc00480630c5204540ad800900c618a43d986c50f56065418b825128223dac0ed8f0900aa028c752829905363cf40d082fd127e162414941a1889e03743cf895b0a3e25520adc00900c618a43d48709032a24c461e898b16b6017c05581ea822b1eac3a98bb3122637fc5df4029801600a40ad869902fe068408a800900c618a43d587531f1a0e0496e8f51057a06bc2ce8fc7130d06be57483b115e10686004869902fe018c31487ab02b6002c3a981830b3623a46ff8afc8307166c5774181889e180c0c0415b82b63dbc3d587530d3204540c18f8d070216747e38477016a22f20c1c11502b63dbc3d587530b3616744608dff13c503ee1d890e2814703ec0a081470146006c98f415b8d3205fc0058029001204540ad8f8d25ba3d442ce89bf13a20ec44ec415b80163a4408ac69902fe0424014c00900521a640bf8115006e0b7a08ac27903fa065412894111ed63bfc7848f2302b608b40d886e30d1e166c0c140298d3200a401bc19d0d7900a634c8029006e180c1e680090b3621b44359477017e2d940728c76806f00a4005869902fe00dc7b787ab0ea6002408a81a1089e3dbc3d58603035e091c130949f216614844a942478b3623f20d7cf6f0f561d4c2cd90370156167402f8195118104562239459126a19b48cc81151d2106861db8f8c812b16744584029a47e002c00486290f561d4c0148ac711ca37fc56440298c4e) (ReplayFast.packedGroup 6 0x2ce46f0858f27c1053630180090c561eac389866d28ce166c5e38451069e2ce4130811f029a0bc2126d1dd045b133c2e542258f1a1efca83417f88b64dda040c027001202040bf946b0c0618a43d586ff0535084e004859d044a1de44d84107899a11242768734810305fc0c7817f0016009ca3586030012020414882130c561eac3d486ff0ea61d8c7ba8107045a426c268824d1c164df41c09318849b531c9989089232a0e4c1e285eb0bbe50f4686422d8b1a4df45248f03148d041e5d58bad020e4ad2040c17f004e015c26490a10012180ca35862b0f561ea437f87131eea084c040822d0cb6378435f92f4845b163c08393e10d5902062648463045a020484d422d8b42041c2d1937d149a187c70585290a5e0e945a8410794862edc08394de8103134404084ba82ff08b40048027099e116c0bf847e834f13cca1a844b0c364b443cb86391aaa0ef435d838a8327186c9c9415b88a233e2061c05705fd01a6065824c804f009c0c08068804f056c061806910fe009a0c0c0610015056e03480c30016054616a815b0bd2217a061c0c300d2009c005806102a105860ce8e5882a3054430180090c561ecc39087a91fbe3dd43d886dd0b36167474889e313ea1f9c3f28507073e3dc4894850d09a213645028323011a3954354818113fd054680a8603001218ac3d987210f523dd43d5859b02c205449098b6482a3113c0a88b79073e2e2428381a109920ee20a8c60302a105869098b5682a33f940a6c593293d046680a800a818701a400580c31baa091c78940c380d2002c06580c301be133c1d08193034e0d92061c0690016009c123859b01860c3c2ce885c8187002401380690016166c12386030c561ecc39087a91eea16744f189f50a0e0e7c2698a0513da19b47f6408f818603246864069829a01a4005818f02a10226090813280d30acc0a6802700160224034808f0c06002431587ab0ea6167487a896f06e63c7c7e3408f8c06002431587a90e121eac3688259054616743c589bf05522752044c14d004e002404780891df2465484481991e6e0bb4128851d0cda08a420984191eae51642c68a65154e3c54541408f8c0618ac3d586ff281a3ff401981770d7a42bc301862b0f521c2412c82a303fa14d43d586ff232a42241768251105a147451d82291ed604648fb8f5108263c24047836b1eae0584039867e86e7180c004862b0f523f7c3d886dd0b3a43d44bb818112d50ace00582b305060532159c2b3029a009c004800b0742382c26785f50b3a0dcc53e896f09aa484c541806514610dce1d08e0b099e17d4301862b0f661c843d58373071a25cc5498a850a4613542298a99293e019451a438d8a0e1a0c26992130cda25c46808a3286e70e84a668d8685fb141c95c813085670024a068177029a180c31587ab0dfe22747fe42418a46114c67c414d829a180c01380090c561ed439187a91eea002c12082fd0b36304c33c844905650bf630180090c561ed439187a91eea166c33c84491562304c97442b395622a82120c14d0c06009c004862b0f661c843d587530c4e09042cd8a9114f629b47e3850724261434800838109a24a0c21d8a870102132420e4241829a180c01380090c561ed439187b30e421ea47ba859b0f16189c6278c39073e0d2c2838c5f063a1344269866d04824a0c0408c450bc24faa0a6c51b004e004c0a6859b0b3a3d243f389f50fca05b20a6c1fd0026009c2cd814d18ee21ac436816d180505362cd8603001218ac3d987210f523dd40a682b31522141c909900109a228dc2558a868567133c12886030c561ea438487ab0dfe1b4412c940d1ffa0a8c0bb80ab05660c44114847f00f6028a159c59b0566484c5bc42b383fa0aa666d816c829b305c1cf87bc81db504c0768dee804f002c0a68061004d0a0e914932526561a6a013c14d004e180c004862b0f561bfc0c782830537167414d415183e6097c204815109e24d6a14dc96926fa26b2141c3f90299063e33c8f3682b717e418b8f7c829b166c5dd818f175e002430186290f561d4c81b80ab02b6002c0a682a6831f056c013800b0196132c23f848308be032c1d180ed054e063ca3a415b82b608b600486030c561eac37f859b14964df45d7415b804e0024301862b0f561d8c0ad80ab1b1a44fc226859b1776292c5e391f70b22368c8f5415b8c06056a0bfc6030c561eac37f817e80c30dcc0ce93b6804f01840138603001218a43d887a90dba3f7c116875b050622b42ce89ad13564eec0c083811c16089214cc38128f90a0e11680bf004d093697c81a3090a360c77b83a7260908b6453824d0012180c03086290f523f7c3d886dd0f561d4c2cd91db173e2ebc7e3818117b608b49bc83cf1f9d093601382a70016091e065814d85aa1bb2030c061011301a40054061804e180c005800900c2166c75e91db17762ebc227808917b608b491540898c0618ac3d58523293e405459c406181965192013c02700160024030814d0c0618a43d48fdf0f621b743d58753011229145208a431f8e06041c08e0b1499022629a86030c521ea43d886dd0f561bfc7fe900702ee00cc2ce90af26fa02b45cb8ba9107e2ec429183b1011233e20a6c061029a16741d0908912d1086e31487ab0dfe3ff444f90068113159422a8d9f02c21b6a030c06101fa453c00486030c52))) (q (ReplayFast.packedGroup 6 0x1a43018033001218ac3da87230f561b440068027001600b41a5831b063a2e1416a80b0805b00b4042c0090b3e51dc4d2402d8c06002431587b50e461ecc39087ab0da2167c3f589f906a2501c117831b229204740998131245614340168085288d020618e8f3504060d22034c603001218ac3d586ff001a009c0f28259281a4324055806901024df462d8d8d1e25020612c80090c064324055862b0f561bfc2cf937d13b6057489f4069804e003401981e504b2002430190c9015650340348a010416477a034c603001218ac3d4870904b20a8c2cf87ed13f21e2c4ed946502da272a019c2a7001b009c301800b0012003418b8033034601a4149901501560304063947d0702020431587ab0f6a1c4c3a98723096a11dc5ad408180d200245d990b1053100ce005800d02a200340fe80270016020401982470c06002431587b50e4602246718b7c8113180c004862b0f6a1c8c3d987210f561d4c3688cdb1c060d44a03831b06460c745ad883317261434915808d1dea134421586a30ab61b34044819316d1022628693bb206e49ec3dd80af01110206013800d0c06002c0048bdd00662cf40408bb30a7218a45df87ab0f521c4c7ba80a31796132423181a117d60ca4875811d1a9a1972051c75314a102065ea84cf045a2efc7b987a91eea06848848bea80670464006c603004e0024019862b0f6a1c8c3d586d103ca50340bb82592192002c00680ed017a0d2c8ef831b063a08fc5ad8311045201d403d8081026500ce005802703ca003407682590c0600240b0400d804e079412c860300160024006862b21921ea43da8f750e46028c01980bd0892304c33c8ab118d100ce0f282590c060024006862b0f521c2415187b50e461eac368940d219200cc0bb80ad017a218462d8c5302f20d2c8ef8e0306360c7411f8c6916b60c44114807500f604cc08e924306c61a14365812120020d3c61e40a38c06002431587a90e121eac0f28259219202aca068177099e51946ae81a5227e4f6c22683a30f3e028c29d8374834b079412c8603001218ac3d4870905461eac36881fd0c4e0694273921305522df20d2c603001218ac3d9872103ca06946408caf0a0e49ec26884ab19390696004940d099e096430190c9015618ac3d5853b114a1e7a006c1e504b2180c0048bdd001a05866388bb2801b003412c8603001218ac86487ab01561bfc89f900702bb1134a4e400d801a2cf426782590c0600245ea862b21921eac3d480ab0dfe3dd4a328d5d200e2e8c5df85430a7609448fb9109044e2fac21d866d253e17045f185a1219d003626782590c06002431590c90f561ea405586ff0e1235748038bbf02ee00345ea913f27b60e8c051400d8c06002426785f70c561eac37f900704b2432405587b70a7600348fb83a308a601945e58beb0a4a49220a6c4c51bf902ee87d83a1282606941b24081823a3e64159924280f302ec03c40278016053403080810c06002431587b50e46009c0a6946b02ba0584083859d049a1ecc39087ab0dfe069c30d866d04250936671899a82c305740058027029a180c04080090c561eac3a9805702c2093414c8292849b0204004814d02ba009c0b08291034f180c31587b50e461eac37f937d0696380c98b4161a8d6180c31587b50e460a441a58e03285d05760a68081004e002c0d3816102ba041c004824d0b3a0294a04897c849b180c31587b30e421eac37f861b0cda1674109d37d049a25ca0aed46b020e180c004862b0f6a1c8c0ae859d1c06277a0aec0090c561ed439187b30e42186c336859d02ba27520d3c00b004e053431e85f50c060204004862b0f523dd402b90151efa069c1098291014a2a648f685a31526187c70590af0a520e4c1d2819107f5084e004800b004e02040a68627034e4054301862b0f6a1c8c3d987210f561d4c368848701860a440528cdb0a0e0d2c1a88e030a1a0c8c4068a65011a10ac35986af09d6496c2288ddd070200d41c180af1c16421455382632165029630180a4834f17d431e80571efa4054a3586030c561ea47ba81a714d650340bb90af18a20d3c72d8c56834f40540fe946b0c0618ac3da87230f561b441488cdb1c0629d4432940d02ee1af40b68bfc829b0204013814d0c06002431587b30e42041c2cd859d13ea4824502861b0cda09320a6c6030102002431587b50e46009c005814d0426069c1a5859b1329084e0a68009004e0204109829b0b362654a03429b8c0618ac3d987210f561c4c30d866d28ce166c1268b79095a324a126cce90a0d084e31382130b3651dc94142138c0618ac3da87230f561bfc22d84cf08fe02ac7fe859b19c628da0a6c00b202a002401380810c0618ac3da87230f561bfc109824d0b360d3c9be814c849b180c004862b0f6a1c8c2cd834b1c060c6ca208c5e8427180c31587b50e461eac37f85f708b6133c23f806501563ff42cd814d9c062a82040c0090c06002c0138081045a053414d8dc10c561eac2ce8713132e0984176929f049a084a176c59d132e250c4de8f7b0b1e0baa14dc29b00160584040429b854e053600580270102015c0a68293018e0304a3e83930ad50a4e0d1829305360ace2f69252853302ac06380c1053211da14dc1a3052651d42f68e8a849b1324960414d8016009c0408603001218ac3d58713049a05342cd8be1202a) (q (ReplayFast.packedGroup 6 0xa3e0f882670afd09ae0058516845b4b2c658826b045905860ab81611d390a360b582858606050c7da426b97be2c841928cca84d302e459441619922258c06e8b2c811f0384047830f068a09a40b040c7a45201ac06342698c923e520d1c1a3141109362cd8ccc83df3ccc79c83d51e79077601c8e6c82bb166c65340c197022f6418e8b1a811f023c0ae80c08197032c537415da02a0ada065ca891e860f547a040c18cde030431880c101c20d142fc8f7d089218ec001800b158631cc85c81ee8183038406580c10f3618cc2ee8857099205744ca82df1d2207742ce89ed140a27d44d084d711c507765c28cc9195e1bc464e415d85be166c2cf89a513f227bc3788a0e818f07040ee40c181c203040ce818e81830a3413485ed011e0a5406380c101c2032c2a581b318e609340ae418f801605ba065c08f01964f04147818b04d61edc2c3408f811e063c133885f0775063e1518631031d06ce070800a831f0384159416180160aa2061d45707fd023e061808f0316066c0b0828f019a3db46da4161850a0fbc0c740c3811e0a342f7870e811f06cc047826710be0ada047d35f0546023c14785e3018619d421740c381c2023c06180ff0535030e1a2813b001631cc765408f818605840ce808f09850586061815102c21d5c070834509ce002c6398f311c5a0f7c79e40c58c761f42061c2a30186367414740c38546132c06282a5018611f2159c00b068a0aa66398f24854b17bc1ce40c38722030a151c0e123ad0a6e005811885330f141c542938282051c18241198232257a141ccbb09b63232126c7e10041091e8908ca0845b108494641a38b3a3332033c0670345084e61a8cbf2296134c64842038b36255a0f5d2470c5506ce6b5806b00760a520d3c7a5094106967c48e6c82bb473c6688b291b7605720d1ce71165e00820b6c16d03460f6c1ee8e36834738cc1ef8f5c8343231c4f88993134e27ec7bb89e883273db49bb418f98d612020c0c4cf084505b67a38f4307c238ba0b0c049075105766338b9111c6329a0a8c01d0032034208cc59d118d04167d28aa30caa307a07dc1c52065039e6418c9f09c2332a061c57525a902e62cd8b20816330245fd892515ca02be6ff80b522d502b62cd8cc28147166c4fa408f8bae0a52044c6c70209021668693031b7102063f0930280f333dc89a930c80d317fc3008bbc805b180490f40278c3a4e4a006c251037e039c114400b801a00b40058ad31eca2cac00490f10f6a1c8c33c844923d613441a891ab20cd002e005802700c2009c006802d162e002c00481e50f162bcca3583a100662c040bb9001042e128c5864027801a0b7c006802d162e002c5698b1f004e01a457981fd1042208c004862f1ee21eac3d987b506361b443a987210e4614342838351085608bc0468ef50d661a8c3a586af00f204748a48abf023e4c3c220878f09d501a658b8009045a133c580860119aa136c59581a105bd009e006802d162e2b4c0f2859f0f162bcc267878b15e6208441180090c5e3dc43d587b30f6a1b4439087230a1a141c1a8842b011a1344117912d218a009c05580b91aba1d345808133200204741f5402d805a01a4042810680d3002c0348061001a02042ce80a3010b01a40c7802c8103002c016828300d301a4016800d0016054416f4069801a01a4006802d0b360b7c005800d159e132c2fb80090cd2304c59189951d4d00ce87d808f1aa500b6005802d00c2003416f81fd006600b4006800b01fa002431787ab0f521ecc3da859b0da21d4c7ef87210e462b3c40d881d16262bbc283850d06a20d2c268842b011a0c6c117872d0d521a8c0408afd00f204748a48d9b1576047c5844079826201e40994081a06e3f1c05783cf0df2438a019c02d001a002c004822d099e18bc3d9859b05be1c845898afd034235b4591402d806600340168a1f0f162bb2016c033005a00342ce89850f162592016c08903fa00cc040800d0012189c31787b30f6a1c843918085005a1fdc3fc8507018614347b883510856285c21f822f214d00b6004800d00660204044878b010a18bc3da87230f661c843d586d103fa189c40a881701860d2c2838ad70a1a0d4411784d1085610fc2ad912d0e3e431401380b90e9a04cc08e8d9b005a2baa044c033010200340058009015a02245768a1f1a5e2bea056c59d001a00cc051c98512ca34bc4c340898c5e1ed439187b30e421ea47ef87ab0ea603f404280890fee1fe450c8a1b206e3f1c28380af070214347b883510856382c117808d14461be407d86a8811302243c58ae88113021431787b50e461ecc39087ab0ea602249808fc68113180440a8817054a2bdc1a5850723be4a7c336850d063608bc268842b15e202342a792210d51021650a878b158d0206019800d00d3166c437403387f2003400580090c5e1eac37f859b0b3a0b7c5678b13144200cc57e90a506be02ac0f58fae8067207440d862f0f6a1c8c3d987210c020d2c28391df03661432016c11f1b1e0cba013c62f0f561b4410b90c3026d00360168181004e003401681e50c0600243158259219202ac3d586ff200e05dc0198069041644a2034c78b21f6276a019c78b21f62eca016c00d004e180c00480330c561eac3da87130e4601a40168085140203940408b84810b0034013802d00d200cc0728084805b) (ReplayFast.packedGroup 6 0x1582169c44f0c1637ca0d8c1b100410a0e1418cd0856706fc2c5429b88ce3972108c011027608420ebc2212126075a118c59f1335089e08f8db684270d441188f9e81b3002c00480050b360b4c06c8213099e079418085f71f662cac71f8b930c56503486887ab015614ec6ae949f191e41542298ca8842703640f2821305a653ac19a862f0f561bfc1768ffd279a445a109c62f0f5603640f286ff0e260bb47fe940d222e46cc0bb93cd05664f4206cc2f1099e0b4c29a830103ca084c8ea859f13f226944c882610c06503431582e9268e150c29d87ab015623143cf94651aba0a6c12a80d913ce281c1138f15087644ca109c2f1089219ec10942f183ca167c3c589da85d3167c86a899085a7166c00282e903ca0b4c87887a91eea1eac38986ff0cf6094c1768ffd281a05dc9e881e327c20bc4180905516fa06845b942f1862a445c0a792a485db19ec18a878b15e60c0482a8519157e481458642e985a611242b682d78b4215dc83342d3800a43c43d586ff05a60ba4176853505ae167c2cd917505be028c4f783290d290ba687887ab0dfe0ba4176c3010a6a45d416f937d13d50ba687887ab0dfe1ea416b853522ea0b7c9be8df513d50b5e2cf82d58b362692169c44905a6168469c42d3a1e21eac37f90670b3613440f2935b0b3e05546e142d1870a449a15fc4d10636009a15bc20b06a10ace18d93aa8553015c18c42a5817a0a042a188a885330a64548429b84aa16bc724865f25490a664a58de316250a5621d93a2852710ec286428f858a52ba146ca6d1ffa2bba145c0b720510a2600e876c850f193c3a1426b9a7e2282133c60f0ae1099600293ec8473013c35c420d841a39a2116c2db151506ce19a873f2735068695a90e7080506762d08de082a3132c2ca81508337114c9b740e388ee449c07141958012062e1658f2e810b0e9c1ca8084824b17d42a585e50ca1014622d8d5d00a204920a8cd5f1fa2116c092ce4f09ea033a041c0bd1bb245ec31440258106009208bc64f045104264c1937d12d5031633e80c481bf0dc403340a3814627e2068cd0d1079019e7d387ae80c318e4898405f8bda1e5201bc0ab16b100ae2288b60800b00ac1878267000a51c40688238800b017c002402b806e00ac02f8e990009017e94f802a80a7011498e403780560afc00280e10c6a19b42d78b30805700ac817802b24fa0012015c037005651c418782390316099c1464037800a19b406f802b061e0014336863d0a32099c01b828d0366007c289403784ce0c3c068805e805700ac002947100ce05bc0158005057e0384029806123ad00ae015866f00ce00dc0b740ef8c3a202201bc03700c205447c6403780ce03bc0158067006e05ba077c06102dd031e27e812525d500de0ce80372662031a015c2bf022e00aa06fd199021102c611f8cd680570b5407080b10516066c015861b0cda03bc0ca815700fa36ba015c0b1050e073c0ce82d5057e18e403380e10bf219b41688651099200aa058c0b100ce05ba015c02b0b3e0682058c0df276e02c206fc0370c36152c7c685eb1f124b8a058c0370a9628ec03382d5006e037c99882bf0cda152c2ef84151f1a2ab429694230bd618e42fc81950162221c73680a9082e0a2402d41efa37e332a0edcc83206e31720d9d489051900ae0158bde832b050c0a284de813300848ff8099093d0586836923c82a3067415f8d570092099430e80df0a6d04561c78e7481a3062c14640678366019c0008f2e817f01f40c0408f8636191c26f406781c20afc0054005800a02fc033400581c2023c16b800500ce06740058c730a9614ac6f684c3068a0b5401b83c504663cf479981ef07b20da471640cd89d23df2033c0e1011e0b5c002800b18e6034403380cd03c65044984406781a2038404782d7000a002c639811500ce50440f1800b06961c9c38993e104d10456070808f05ae00140058e8c81a3038404782d704d503365ca8b2d0e223cd2060c0c128662b32015c95716422e1c7ad8c82800b00ac0b0811502c20a3c0ca805f01a2033401582670c7a023c16b85f902a21e34116800482a30584015810881a305840ca805f061e09441148041051e00ac133863d011e0b5416b85f902a229640688533060a027431285b103b60a62116c6250b71084e26593fe82c3099c187806724520a32015c0e1011e0b5c133830f05aa00ac0b0819504a2482c147805f04520104109801302ae002c0a88a5901a2027c726945707fe0a8a109c30f04ce0a4c30f83bf23fe393425241db888e16fa0b0cded00cf0384005808f05ae05ba015c2670c7a023c16a85f90056019c0ca8251051e52cc02f80390082076c2b791550ad20b4c402406781c20c3c13382850016023c16b8fc3215e05ba015c0e10016023c16a830f04ce0a4c31e82d70bf200ac0ca82511df20a3c02f82e9045216fc33480390082106420781db1c9a0d4c033821302c23d7c77e8f450a8208b2015c0e500550a360fa82848057099c187828d053600ac04782d505ae0a54070800b04ce0c3c1528e4d1a110a960ab85010547084c775402b811e0b5c0708267001618f4015816e8537038404782d502ae0b5c133830f051a15e4005829305360a8c14581d30862257c0ce82028547017c0a883c28537099c1878e4d0d3d0a562bc830f04ce0a4c98a8333070d))))) (q (q (q (ReplayFast.packedGroup 6 0x34609680c3031a07d40f980c3033e4904158812904e9030e09684c9018617d42a593310bda177c29681f501a204a413a8cfc8187030c264812305f2049c8b1821885f313240a58127097d048e061863b099205ac01884b702460bd601885e304eb052c18541238992030c31d816b006212dc0b890a9025a04fc42c800b0246402c0b741239fc6048a0b8c64d0bb63ed206bcfe3031d030e264827501ae030a0b5c5f92039035e31d82fb096e19442fc8030818709d420384c9018613f409682750992101c061837b03ea05c400b816b0c76035c9a0814b1c9a052454e864d27fa36a4005861302dd035e09682750992101c061840f081607d40b8801b002e035a061c63b018600c42ec901c81af39341bd813f061e36bc23e80d684eb132431d82750ca20be417a82fb15ba117423484132202108c22383ab0751104e264812d04ea18ec32882fb05ea0be403e83ab802e4c7a13ac4c90bb20862096c4c906220d4c1d58311099218ec13a812d0ca109d618885db1c9904b61288275080e04b4200c3110452157c03d917884eb0eac18882751c990eae1d584c906220d4a1d5c00500610cee12a833b00210dd60028a1a82e74e1c2864095808205ca031c1e500c607943368f37012906a68e48c5e8033007c00c81a8836708fc2d09068832306cc20a8375032206cc170927513aa10042174191868e06440028a6b1256055c06980b31ce50dd633981b28323064420e8bad03660dd48178aec86eb0dd40028a6b0366400c0bb853f1682313a1bac1b324ea4ee44ea41b398aa00b40d980d9189d08d608f90ea836706cc62a8009000a29ac0168aed281a05dc9d0800a836731540168aed0c0649d44ea800514d608d462785f503662d54004940d0c5605dc3d5871328ee2eb47d984c91886047c125d04b19b908d662a802d01b106ce0168c5524ea27540d9800a805b00b40c8cc5724ea27541489180805b00b45aa927513aa314c62a80010bfa43c43d887a923021b747ba819118a2148c2d191fb06ea1584268831b07563e6c11a8e6b056108d693a89d5186e24e425c8129046a2fca0c8c5f5000243c4136927513aa0c4431e8621215e382c2948cf1032216b41b5846b186e4aec621402d882610745d68c5318aa00040168c5723d2163c210402d8f3210745d68c550b42108462b8c5323024a7c628824b17e600b459a8c3688430c841ba441d8cf649d44ea8f37230110564388bac8827001453544018bbe46548c040a9828a02a401043ffa9a614021fdc5291ce1079e12c81e71ff90fce06980cf013e11f21f5c005019d0d8e6928d230ca10c5e0028a6c85db185c2f9863b1c16471c29483a506c617c441e81631d1d093680b94008347002c5f48b29063a2e42058c7230db20d440588136815b0bb40028aa5062e068c1268c63015a2e34188908904a206641c0822900ea38142e78dd685db093409581a2856f1b4c36b8fd90e560adc14041ff84da1c72056cccd03fe333c0d1866d015907fe0ff83ea846f137411b41ff83fe0b9c37f82ec83ff0fcc5f2832103fe1e1c38982ed8e4e0fea0ffc17707fe078c0ff8a0904f20bb43278e6307ff0fcc5f2832106921c9c37f86f504f20bb4267831687f70fcc9878be485db0fcc5f28321154a52643e38cef01560c5c6ae8c8905da13846c68ca2815b3cdc05643f38cf6068c79b824d849a330a197c0b3065e378a1f8c2c51b650fbe2d0938087d7001455243e39e960364a7a41a5834a05b21eec0bd15e90ae626d82b921790f4600281e4815317ac2f680a8879f0f341e48ea302763b921e1c4c911b90bfe00293b0822b0bfc08a4245802e09121dfc30312f50ef6309842e853f182414f92f1202503ee294861301f50ede05b8851074f1bfc3a983be86bb1d4c37f82a4830f0edc0c383bd13810cd618683350ce20d7409c8d0e830f0e9c5cc867b030d0e9e1de89c1074e302c3368187830e3cdc60143bf84fa173c90843bd8b3a301a1d3c3a7180a0ef41df900315b20e9c936818718060f0c60480010c561eac37f8281015602f45ac8bee87870efc8018fe6877f0e9c93683bf0ba2196a1dfc3bf168a0c6c1928ad9078640bc1368653074e30240009067073a1eac36883cf0622082c4e043cf89a218f40c38c030bea09e41828f7d023a041472984ab17dd0f0e1928ad9074e49b48178c090002477a1dfc3a724da0c8496483a7180a0ef62d18c068777160462343b985ba52ba1dbc00514ad0e9e7208379215e05dc705838115b252dc5f7800514ae0964515439d8c5643c42ff8c2c873752844c94399985630cc2d18c2e80a7012c0294247848e1084642438f871e0f441ef8e20872b136c1a2ccd92179000e1a28002848f1084123438f9db20f6470f438d827a3e621c5c67517350e1e2db8f828303060402080be84230b1419c82108707191c6d8437580023dea0f7cccb03de251c5c3429ba606008421b916505350cde6c790051bb90a6e138829a84230cdc10842b1a4524cc415843738b460792113c0bd1a62089a1b8ca3b25ba3f2a1b5cfcb0a96012c21b43658f7a135c607435f86be2a821b1c393074a4c0a1afc0bd18bd0cce1889226865f3f6c09b4323817a319a18bc0bd18c50c0e05e89dc85ff38e41c782091cfd0bc692c8a628493393c3db421184aa0844124910485db3fcc32e42e98b42) (ReplayFast.packedGroup 6 0x48a40fd882c8487033415e819f0432002c57240e5829e0cea066c0cd01ca2e7c0708a5d04860b2456f825904be1c14374826b169603945cf80e1019a2fd400c90df1bba303a121c7bd184a17f488180e5173e038452e824315be0964066825fa1be09f2121c0e504be2e7a072c0cd17ea090c4e3826b16961ef40728adf04da00641338c0f05163094000827f20ce1eac959859d0dfe1d4c3b1830f0f3a297486f8433050222a40bd8388851703947c5427f800243c2133c4d104d62d2c00c836523d6305a072c267019a09ac5a587bd01ca297486f8e6084cf09ac5a58c1704ce00641b242678f7a090c4e3906b041600149428a5c819b099c56f827f173e17dc1358b4b0c7a1ef414580cd182d0a2e1358b4b0032099c56f827f173e0a2c3de426784ce40bc612426784d62d2c13f8b9f0f7a214c42a800121e21ea43d987b51eea1c843918019181e099c60b821384264ad2133c26b169618f4133880684ff09ac1808b4a848709fc5cf824307723092121c7bd04d62d2c13f8b9f001243c43d586ff01c229741218adf1ffa0c0486f427f84860d1c13f800b184909fe1218adf04d609fc5a5428b86ca417a13fc3110c7a215c33987bd000a0944a488a5d0b8616848018177083608a2121d02f0485097e13587851695090e3de826b169630942fe80010c56097c3d587a906361d8c7ba8f9b023a090c33c8c1718461ef400c8c0f06ca12bc13ac58d2569090e1358b4b04be0c6c7cd811d0f7a17f4000862b0f561d8c188863d0486006428c8c17181e36dc5fa426b84d609d43de827f173e0c84a4c8f970f8e24841478adf05163d22147c6730f7a4d84a4b8c172926061a145c7bd04fe2e7ca4c87c704ea0a269dc91ec84ff21c413ac27905ca1ef461284e70bfa000431585b50f661ed4055872121be526405984cf173e24846ae81ed030e35b460b41b39a7606cc2e1426b800a2972121c26704860064607426786223d22121c0010f7a09b42fe862b2576061c19e83050c4600043de85fd0c561eac3b187530dfe1b444298855023a050c0a0824317ea1cf48e58921109e297486f90d719ea0a049b688a9005e0d9c398425f8002097c5cf8ea70f79097e33d8253066239a409c900884370b14a0f42198cf63cda0f4c083032103ee0f38a9701f619ec0c78f3715220a3c06c41e781f60ee40c741b7823e063207dc1e5236203ec5498ef9031d03ee07d818f00122a5c0db8a910b0609449b18a5a836f002454b818f033f06645a040fb81f62a5c005855101f6067c54b924b0f523dd43d886dd153229240c781e50b4610d48fd84211ef606ac0c6831b003242d4311868281f740bc0db86730372296c53c83b1143e154407d907511ad06de83a897900c6055c0c880d3016a39ca0cfcced0522063e4248972831b172406086bd0332067a0a6c35d0f5503060a680c1031e2dfa0a6c14d07fa2dea0a6c871166e053406081910aa206dc002902f146a2ae4977907511f60a2c0c6827f16c62e041e18b6c836f15445a481b7250e2d8c1e483b105c23caa0dbc5c9029a03040c888fb000a28d405b8f3b070242240cfc99f0b3a2df20a6c14d0182064405e8177033e2dfc33980c10322172426183811bae40b4977419f8182063e0c880050012020c51a40bb899e02ea060c0c116fe17245a48005146a063c55c8603033e2dec2c2821a833f00143738a34831f1724a5b80c116fe00042e48b4916f6063c5b1837124f1063e2e4810d26560a243ac40c18b9219cc0dc80c120ea23ea0c6c0b7252a079c37e855925cd05360028a3481f703741e740c196c609ac5a48673205e4cac55c80fb16f60ec40028a3501821bf46f140c1800a28d45b18ab901ba183c3848fdf04ce125418d84d1029a483416e80c081f70ef407d90ae829b2d8c55c80dd029a052409f8e9a829b2ae49068b811f2a19dc1798b36805305342778139027a00a49e441719dca3b7c1e98e2682d7339447e41698b3623fa096c0190811018e03180e2825319c480c40e391c204a428d812d01c6146c0b441298252237c9d888d90a360e84705800911b6492c3d48f7501c623841e593af03c904a6470867312f24504469851b11ae4ec446c81290f12043446d85df03ca168c21782b9039e169a0b4c06311c2450409640e383ca4ec446c946b11a2018c47088df0bfa18b43d587b50ea6167439188b100ae42241c080e3003218ec26488cb1a0a4c3c33d88cc825b234446b865311a60f2c0968169155216841a2416991be05a446d800906e6419a0b4c8df2762236446993c51c1504b646888d30ca60f2c46b88cf0dd61ecc096902311bd04b637587c5217a16841fe88db1f8210ec77841298a52184c2a58e0b0ce61ee40e283bc824f30bc1d88c8c82470f247a840d79232020c46740d1800a11ca061c3dd144d00c628791ea80330064264864906a6001409680190c92035c15886730cf6101c0688031002e5144061834c81af006c21e40d180321924018840728a2052c92140c384da063a00cc1270246030c096863b099205ac068801928a23f0c0b890a905ea035c19e916e8247049c09680d1018618ec264816b0032097c0f481230bee0c0422e8f63017e06dc27e816907fe385430a818e824f030c096863b099205ac0688019006212ac0f48123888e47f4841842281a313240688cfd0561)) (q (ReplayFast.packedGroup 6 0x4407e802e8023014412a80fd03c2077c02e8d710ade15a402991050022193409d80ff013a29c2029c13d1d9d014612a867b0b7a014420283390b61014695780fd1ad603f412a802f03b1000ea8384cb044a371c020800700ae17dc40386690005012e0cc8a94809313fc92f40438e7e04a2020c5f700ae133c1fb400f80424904184400d82ca0082003c45b0c46014c042800d0092001c007804b00821794067849a808300342fb8053010a0124003800f0c46116c7d380df00fe03dc2d6400f8f4235bc32080471b72010422d809300fd001e0038049001a0214029862308b617dc007804300ce00141244043800a05440ab804303a62daa021cd6b00b9003e00380e1001e18fc1f8813d0435003e024800d010a014c311845b0bee36e406f8fd71add001e006819700a6001c007805102fd003e02980071b72188c00781bf01ee0aec0a1805e801f001c029815e800f003422d8641008601e4003801d001e01740e280791ffe001a007c1c724c9001e2f28623000e052c007866680f30f04003814b08b6003432080430bca014c311849b03120262006c00d009303c422d878d02fe1e0c1d18078801b1e340064041800a3f5a006c04100ae0032020c05708b617dc311804900821edc04280531b7214cc6d48e668093010422d91f500ae0452020c04102c6014c0ac8db900ae02140c2804900a605646dc81630a6236fa0c2c00d0a65058e02981590092188c2fb81a682b3012403c845b0c8211f203cc0530c46116c2508e0f06da0f14028814b000d014622d85f700a201e2024c1590092033a08ac63d022905669128093099e0c4a049c0f707d50216049819902b203dc04284c282b3014c0498db9092610b2067c00500a2033a029c05302fd0456128806b091d014e029826f04e20e44010405384de09b402b80528083010402b947880a3014408a8005072e034a028c11501ee09c400e80150036188c00280d308f6026402881bf03690456165827101ee35d400e80150036188c0a5809881ab0004317402f842200ba04fc3e31a2e3464328402f805e0734882802f039a349a017c0d503820c541868f81013e072c0e68005038e21c41a3801702b2058c03590b90c9206f471c81151cf23a0c7408e89005e08ac37b86df030a15042e183ed1d0906f632783e30516120a06ac1bd013e193c0b381cd000a071c06a4167890600fc82340d5a15e21c41f18e86813f072c0e680050076059c04f838315b619ec1b08643050e087412280d506d207048aa8d3a813f00ec002827f013e033a13fc1cb04fe193c143847d05170da43bb427f839a19820b3c03b000a3efa0b2c16702ca15fa0b6ce6d25ba05b213ac59b190d09ae0028a7c83df320c0f78c9e82c309240b042678ce645f20b4c1c302d223f447f819f0b3a22d212fcb8f089618c485b81d507e9093600282e283870934481890111fe070c28d818c849b09340b488fc849b0a4445a859d11fd070e0e1859b04be167438986ff00120014031824d21e21ed4391826711fa0b9c2da930f02ee3d4c48793d120aa078c901894484cf166c002800904be1bfc2ce81c303f6093603188c1116a0b9c2da8177015643eca2241c3800a00642cd825f0b3a1d4c0e188c1049a081445d94451bb9081600c84cf04922d641d081608387018c00c859b00120c440e189450f16135c878892d20ce1eb4180858d001609b46a341c3862209440cc9089298e42bc1148393040a0f1420c81c284bf17f481f424d8b3a22fa10ec3f3090506ce10280f5099a19d485d88bd07fa230c1e48583076237ec7958857205e0b740d99073119106ce45b88b3117a182c19284490365081649182050426067c70c42138b360332102c00500c6249410e8927040a241433d8212843b029c3368f371c31084e3c5859d1232166c45c80cd062a024c28c4205801243c43da87230f661c843d48f750f9e1f34a5c88f50032247428d8213123d05c61c78170840314247fe41f9816a0cda0eec2c72949070e1e681dc834f11940d34125817a114408f8929272a513a058c31101610416059813081af395c2e792b6812718fc79b402584860334012902f01ae024c77c81990622094411484190cad024e1c083a1074a0e4c119826d0c7a17d428d8019025a0ac4133812501260fec1bc409384ce041407b80e90125049613f87a91eea1eac3a986ff000202aca5688a91e5a2fcc5fc827517e104162fa8001073a1ea47ba86b70a3617fc13381050b461e2c5fc41058036196426881051f460a6a06bc0cd0486009413680d70a5214ac2619331025a422409281cf038608749b884230282193c7e24125a766418206bcfcb0199024e13c8187012600041ce87b30e421eac3a980d71f6235b40164093983a30cc5fd82f10ebd009681781fb004a382c2618177012604944e6409380120e743d586ff05ce2d342ce8998804b00942a38177070240bc0fd878904ce024c092800925da16745a64125a05e3d32012c381245240bc0fd81f90a3609e485793a106324cc41d0826704be08fc1358419082e04942d980250596024c102820100020e62049c99928d226fa012c24d01a6055c049806b1d0e38e408a8e1d055a10c4012426ba15e195a133cc330f162ff212fc25f04ce2d3c3c58b4284cf1adc3028321297241a413f839884bf2e943c58b9683f7) (q (ReplayFast.packedGroup 6 0x11440b289f082ff0e042618177200e1bf47e5851d02b21674002802b001619b431c85f519f21144653816580320aa47fc4163800a1f7a0afc15902860e047e5851d098605dc002802b00161f7c3068259200e1bf40af859d19f2113c4f4415f991a113c344415987f200ac00591bc8287052412c8dd707f200ac005814282930014015800b0fbd050e191859d060503ce0a2830a805719b4816861d0686009c0a4802b264607249b3910e80570d0c0138149028a13f404a88472452187433681f7000a146c59a80f306f20fe42e181f326624c0c99c82b50986152c1658381083202a472280ab005601b44dd89fb12f60edc4ee402b8012050c78d802b21d903ce30e926f26ae03cc1a193390d790546271854c82970e8491291e703022d620a1c19113a227644df856313a504d60028a74825b06648de400f801e1dfa094c00f0e6104660078238822b003c35540ff801e1aa207ec00f0d0103b600790a681d70b6c03640df999632c43788b86819f167458640bb8ca641cc03c40b18f16311204ed29b13da167464e40998016025619f861d10b2009a049c78b1891021631587ab0dfe021401bc0370501021631587ab0dfe0b9c3c58b5280f301e4042907519550216049808513e5024e2ce8ca8810b001454780790f163134076932880f30014547894900f232ac0428bcf0166025431787ab0dfe378c37a80931621025603c80091955024e3c28b76810b01e4655800512922a3c0598749075e2c44000862f1bd2085c3da8b7702ee082c05889f280ff0b740084079a28231d44a48005151e40bc3608b1080e702dc1d34071a9ea00041f1406f8b9e1cca036c11912be01b448a867b1e6e080a036c95f040604640028063068e146c0ab812b1266034c8c7405f8bde095c13e80ab0f6e47d4920400f801e00246c0862e80bb4794096400f801e017403c87cb000a1ff402f806d0da63f646f1902f102501b6007805d00f21f2c00287fd00da02cc0378134801f003c0398071000a1f6a038c073001e017c02e806d04f201fc03887c902ae02cc19787dd059a01bc0368e3d1d5202547324071801e01cc66d86d70e56017c17080710fba380c3ae87f480ff01cc007805f00fe530c3e4407f80e6003c02f806f00da02cc09786d31fb2378c81787dc80f341d402f407380be41d4039859d0fa901ce002805f00e6336c81786d70ff21cac7019073101d01ce037806d01660adc0974071a05e017a007c0df00f201bc039806d00e22214007808510cd003e02f800f00e2224433a8079110a01fc037807300da37e443c84531e2d01c6007807900be0174037807300e2210c43d80930322026436986cf0e1a3fa425984af0962456c43484d10b8e173c30a8007093e206406d8d628133003c038806f00da01e409a80ab0126064405d88890b362232049c87b00de01cc036808588a23c5a038c06f00da01c43c886d9026501c602f867500f20214038806f00e6220439e84b3095e21842bd887480e301cc03891af216e0b62042c05f00e601c43b4871b0126017c2f9807f00ba01bc038884b1b0a20d41888f7c801f017403c805f00de01cc0368005010a2214426880f19b61b4c36786d71e2e3f647f480990e5611342288453095e0c44433887909a21854003913d093e209c0a0832f1ffa401c1a887d9015605dc11f8d6f01d608a41b68045001d021603c805f00de01cc66d86cf1fd234dc440859b033e21f203cc079010a033c042805f00ba001401487fd03ce336c36b872b19ce0272042c05f0ce601e406f808510760c4402f8cdb1fda1b4c4338755017a40dc0dc887881bf41cc02f408580f2017c03f80df01fa03fc4488d8d015602141c5880e81ff001401480fb242a021207ec0df00de01b407e8005005203ec208819081fb01e4037806d10ce03f438c86d719ea033a07ec07922c2033a06fc06f00e2336c36790cd22c20bbc18d807900be0274067c005101d027666d86d90ef60aac906407980ba01bc0388079013a20d44258cf31b09027603c805f00ba01bc03880cf01be19cc07e88290ffa0bbc9f082c3013903f603780711b0a519c3fd40df819e01e48b080df0b3620ba06fc05f00f2033c8b0805d105201cc0388cdb0daa1b5c370872b235e380c16c82ed1021033e02f807300e21c5c3708093a35e0ff416c40798622017c03f84c910ad017e28d888f19b61b3c7f4805f1106033c03c405f99b61b3c866809300bd033e037807322461cf469b887710c60104457409d90260c84408409980de01c48668099108222146c2882a813343347f4806f00e601c469b84b11a5a20ea03fd1651a91019e05a806280bb146c438807f00e601bc033887111060174431873d0ed21b640368cf48127458403f405d80ce21c404987d7110601bc039806d1062202c02e88af02663c5c36784531fd2433443b84af22c2186c268923910710176033805d10e2024c3eb88311016220c03780731a6e1da438d9161060220e2049c00500ba019c4388883101601b404988af065e1d3c412820d1071024e03780731a6e1da436c8104810b35448b0406790e2019c03fc0051015019e03380798fe21674455406780ce4154431406780de01b467a86cf219a458402fc01910710176438888e80a700145224051875a1a72017c1311fde1c02008c25501fa004495792da8023) (ReplayFast.packedGroup 6 0x43c43d582070e260c040aed3e116dd04ee06788710223327c438815c819f033c438821924a1033e0188109043200240c380cf131104260028871151a03645438219019b21244b8407f800a01fa05cc4db0c0e1b046b6928d0ee60c6c36886ff026204dc13e86f5023a083c12b8ab71f322622053c2970015027e0028aa080e302e46b980a71b96027c2f985f70bf204440e9810b00d600e401f94f500e21934114864b0bea19142f983631a26345468e8e390a82082450140a78012384204fcceb0172009404f8df707b2384204fc0b9004a33ac04f80a707d24cfc6b940b9888e029e038877c813f37ac1ef8e1080e317d42f985f70bf2029c04f8d7901a601c468f409f814e02e42e985db027a04ec15a809e8173029c0e485f306aa09342e985db027604f415d40a784aa029c00580091ba1029e2f985f504a205ba04fc64b0bea193432285f30bee17e4069809e804b029c1fe8024814f02e406680a70b3630a2053c179014e0ee401240a7837a029c0bc8025028e524406685a10b362b8c0848ba2814f029c61880b9042506f6817802482f300940a38f4882130c942e88d988173051c01240a7a0e6009628d8179014e033405c8297000a00ac084859d004a25aa084c02503c902e60de80cd001202e400580e10486180c31587ab0dfe04242ce81e5030f4e94a06410992d604248038ffd113e26fa0bcc0a701420332053c1bd0a6a0364053800501aa1eac3d987211e16166c60d8c3103ca0d745fc80071ada061a07fc0d50f523dd43d586ff00020b9c84891e908420eec0bc8236811b08bc04680fe837f0b1474341bd9d2602841194181829241cc62e415b829204b40ad8c67030206f41678632837b0604002815b0292319c069911902ae1c0a0c0c00503ca056c0a48c670cd62bcc0c089310d8206e461e418182923fdc633415b825a41c40c0800503ca14d40a48be9165219b49be80d106ba1bf4393834b063618d484680ad194e06c40ad4181800a07940a4812d205e32ec5f4835d0cda21420a4c005017203543d586ff0ea606040a481bd054a07920dec59b030105260188149017203543da872302be06441a8823f06960c6c3d987210cda009c268836e830300240028181037e06f453641bf82920604096878b037d07060f480fa837b00c40a4812d03d21e2c0de815e837f00c4002800901f6292c0dec66d0d49067e9fb8596830300c40ac4149865602e2096c51b0121031e24c806c8123187404880b98062002a048c6110bbe024409691f88123024405c84c90c22186405681b1018e0ac205cc1490172184430d8181191a113c34586e9064611c20c0c1490172184430d85df0b3616740cf844f0301067e641919513d102e604881490c221864056861d0c3617ec2ef8af516062ca4227852300322b0412d8df307023f2c05c41998e7e0d6a096c12d0a950246308861b242e052430c80ad0c3a067c0d881bd012206640c841bda42e30fc5818cf90ea20c1a048c6110c3202b40cf81b10c3a024413441b18a3e148c6634091829209640cf86110c36485c30c80ad0d161ba40d8809118961e3c64f41b1833e029c308866d233205ba0cfc6110c36485c0a48619015a18742fd85df0a6a1f4c0d88bfb185e067c2918259238637ca0d8c6110c36485c0a48619015a18742ef854b1f960f240968381225e11bc3a886e91fbe06c40de8b031d5a32320dec3b1206a3d4478284d30aaa1a2c58741b198fa2c6464c82411975067e59087d315c9066658c81818d161ba418341498c220014539861b150218745138619015a17ec2ef818103322a7c7e581e50702148c6d5814904c2095419a8a3c8333001430892c30303184400285df232a45a2068cb29191a0c8c76d403181a200c20b0cf571ebe12a475a41538066133c87d83a102c100c60c084f70302054c01881810ce21452018c181001200c4776418184aa060400482db1e5d060633885c3000a211c06c929f083e002431487ab0dfe0a643d987210525052e6f18aba814b00248ba82df014a3a42068c0d101cb0b6c07240d18296034400280d300123a5a068c14b043203420a5c6711e6e052a0a3c1470ce6364c0e78f94828f19cc2de83fd20e616c2011c60b004503de37f9354814307ec022c0a10622393402240a18bda4652022c181014217d4911826d0c7a0dac29585eb062242241288199045201140d880f71c1d02860c0922304323be40cf9089105a09448ca81991ed617ac2ef852b04ca0c4411483c5008a12940a380a0830346542f681af0a36067c00c81811dda002415141af8cda46542f685df035e06d61a084de835f0c4472641518cda05420c2c0d503d5060609c838c82ff187400086a482c71b5c39082fc825709ac0958c3b02c61e2c33980ac82c709d463f8f3702c504ae13a8c7f0256058e0b189e482cb407c6f141638b3a321a0afd173028305040ac9073176905663368f370056002a0a0d03b028245c40cc8bae8283146c0c88bb702c6136c5d484d7175613440af8bb502b245c40058baf0c461af42648d9b028238320b1c15f04a22ed40ac8bb1176e181428d8191035e40f20afd171175e2ecc0cf8dc082b32ecc6e0859b1eb1050e015800b015a050c4c9859d1651050e002802b001619b431c85f502b2050c1c084c31f9605dc28e815f02c6401c37e817f19f2)))) (q (q (ReplayFast.packedGroup 6 0x3f1c22b803502520974029418f9906182c22981b119621ce43ba927a831b00649508ccb170e014c02f8cee80d319ec066405f868e02ac05e8c5d00be32c4001913f1b1a132c64185e1008e054c5c381ef023e1bbc26887010ed21c6ca77832b1641017e05e8c5d0156017c38287211b1a011c852927b1905017e05e8c5d0156363405e8c5d008e017c5c3811f05ce42040bb8ccb0082320c9bf84d308a61da479f87230e3601d41a88ea119b9017e05e8c5d0166255c02f8068830f486c15b8136820b096c059827d0e0a1c8437486d719621d3c0828047023a061c1558d9a830f32c40ed8185855644e20bcd44f0dea047437e8697097905ae00c804682bb332c557816b164205743b88f75055e0c045ef416ba7ce188c42c415d999632c408dcd8f008d043667d8ccb0c7a0c3409d8019008e0c0462e8cb103f24f2c4ab40b5868e129c05a8b87062218f409d40b58ca60b9402381ef17be0c840018c5d023e014c05e944e80a7001454f403796522e441948cd08067046c0a3811b016a2f0405280d50f561bfc0028a4500a624240198177006d02d60028a4517821e2c0af4053821a05245e190230f561bfc0af80b50ea611c42e7827d00a50436052800500022914059821702ee043408d407180e20a6a030c07100c1056603881a680cb01c4032415380e219a20a5c071299104ee0388f7c81f301c4680405b80e2016a067c0711f650336038865081932a7c9a28b86818b01c41fb40bf814e23a2054c07100364bfc0548fa2817729d49018b5e8163132402340a58062146c0528009001600140509051016210ec00485670c5d02c60f4818e814b0fe4018c00b01c202c405280bb01b200c406487ab0dfe3d2c3a0828c8177029405880bb01b200c406240bb80e2033426580bf008e036405280bb0162408c3d587a90dfe1c4c7ef80cf2182401c0558d5f290a03e46bf84e102d503e64f1809316c9033e37f80d900e2132ca4286931f5d033607080d90162029405f8047006203243d586ff053200c406c80c90f661c846c780c4817f0364058803101921eac37f80bf0dea430400c8aba817f00c406c80c90f56006405f40c9a046512a05fc0b101b2029401886ff018a02fc3d49022817f189c05f86931bea031205fc14b0385029605f80a5019213c482040c981b202ec0189293017e029401880cd11aa032431687a91bea03e40678019031903e606c801916c9033e26d8c0d07de3f3a064c0d900622c8c5898afd09b60322066c0d9017e029426480bb0162357405590c10581029607080bb0149032612a867b0062036459180c9063608b2064c5fd0b4e41ba05fc03101b202c405f81ed25d2032402384d708060fbc81e40bf83da133c05880bf1aba0c0405580d900624304591938f157502fe01880d90176235418082df048e011c31687ab0f661d8c39080bf0e0249ec0db40bf990a33945b240bb8062036405d80b101c21d840629023017e1eac37f8298818b2c8c3a48958817f0314023831520aa00c406c8f4b25d2408c3d586ff0ea60a346ee80bf008d032606c8b13231a0642062d0230f523dd42018295256902fe038863b0992348205dc67d062a02c406c803101c2002405d8b2304b2180c86480ab019e0d7a05dc071001219f418a80b101b203840848f7f018a011c05d90f121aa1eac37f8713046a02ac89f819e817701c418a80c5008e133470991650cfa042406c80091576047c6ad40b181c203644ba80e100620364550800921e21ea47ba80b101f602e60388255062a19ec0188aa1034220dc02340b181c2002433d803101b22a845108253021243f40ce8a36813b096419286908127081c9f04085870a009203cc31b0e8901a613b80f880bb01c43348f12808f146c002804700d2021407d80bb00f2017450e85c5228229da042c047205e011c05d8079010a011c0498b0711ce02748a08af8813b02cc05c4093810a01e4034804705e6417c8a08936810b41d40234069808e02c40349075121501a6058805d1596011c0028a470d8245045dc405da05e011e0588047179a02c40028a470f16057c0058bcb001216742cd89b1178e001c05f94b7021a01a40bb8084808f02c4002804701f6326400580d500ba01e4a5c818d01261e2c0c84093992e001405f919e80bb02c40ac9112808f0174023813b16ea329c02291ee80bb47cc023c0cd0276001404e815d008a017405f8047012502fe022805d040a0e845ac80c9017d011e002878b0b3a274c1d08b59017e011c0a9415d96e616740fd899c813b04ec04e8b730b362dba04ec0b10132033404e8079001202c4005815d0b36024c00386f321310576058800b01aa1ecc390878b188a001c6b68c6c819b04ec0028a3303ca03342cd8045150d04ee002813b151a02c40ae800a8277096c09d817705ce1c1437f87210e4e05e4987869100f20c6c18e8b0f0556009a0bcc2e70e0e1ed405880d5001504ee09d91f3194e167405089f0827704ec08690af001205240c294b900f104ee09d815d81aa1ed439187b30e4252e4283834b057e01e209dc0b1014e0364584411181b2159c06a40b1842202c2084c0712989033e7bf913e8163033c43881110276033c08480d9016104ee0678109027603645848009006201e4a0690f102f205dc3d593d10e260c040f1815c82f327b40188079281a) (q (ReplayFast.packedGroup 6 0x36406a87ab0dfe0bfc00d86f5015600543a980a3004a011c1688535029202cc010893518820b2c07880530225008606c80d50f561c4c17f801b008e047c9bd831b0dfe1bd405980110ea6028c01282d10f6a14d4a4c815f279a538200ec2c501cd006e2cd82ff01b203543d58001003a02ac2be817700221ec400d8007008e028c01286dd0dfe2da413e86010b9a01441da8b93171600843cc401d8022036400080d50f62006c00380470146009436e87b7003a166c5b4860100a20ed45c98b8b0f32147c010c3b105d1007600880d9000203543d582ff0036001c2678047014600940bb859b0a8a2da41c08051247a2e4c10f80c4802b036400a8001014600ec0c5806a8037036406a87ab0ea6028c012804705a2166c5ad40158146008400a806b0072036406a87ab0ea6028c012804705a20bfc010801d0a6a00541d480550f621b2437f8001003610ec1f3859b0a860b9c5ad401b84e2007400a801b004a0b2c07482b30a6601c41e380ca8073008400d84cf02cd008602a80470146009417f80d901aa1ec436487ab0002004429a8039070200fc2cd85450042007c1d4800707ca0bfc0bb80a3004a0364008803d16d20ec41da8b8a807b06ec137817701aa1eac38986ff0f521bd401e81750a3a177c03080b3023e24fc03c937a807b078c901402181b2000406a87ab05fe15140bb859b0ea6028c012804705a21c4c3da8011007a00840a48c692932047c125815e807b2d6c010c7b7004100e606c80d50f561d4c0518025008e0b4417f86ff002200e40bb803d0312166c173874716b500e605480d90146065401c40a9802202a412881168153004417f827901463b1c06c80d50f561d4c012804705a21c4c000923d0f6e05240af80b50446078c2cd80bb23d22d6a051c0d901aa1eac17f80a9015615f40bb80a301be0042054c0a301b20044054817701bf09442a440a98022037c03d80a300260bfc13c80d901aa1eac37f859b05ce15f48d9827b0c7a0c4413680190b9e04ec07f862301e205640548277004103fe02380d904da00441888013029203543d9872101fe1e8c2838cbc81ff004c0a482ff01b203543d587530dfe0a9449c8c6881cf093c18a878503ad037e06f80110c8e466206fc4470022506406c800101aa1eac17f8447084a0e042a2817723e2004205ac2510021028e008920b255e004c17f827901a6036400081570b364464739402f81aa1ed4391911f23561082008c02f01b2166c2cf8005058a004412a8ff51189026625d804680c318040cd402f800a00ba02ec969261e25f2017c09900c200bc009802500ba0c6426780c505ee036406a87b50e461ecc390859f29320d2c28387f306a2044418f842b087e03b204cc59f00ba0b52017c0d901aa1eac3a986ff00c2167c02e859b005e0264152896681330364030859f00ba03543d581490b3600bc37f809926aa25f204cc0d900c2167c02e80d50b3600bc3da872301324c3c4b4409981b2053406a406180ba036406a87b500c2001418c814b0b36167c29a82a7141e52644d240618b3e14d405140518f523f7c7ba87ab0ec648bc2708051047a4112028c4530fc640d40288f6680bb0064789804701b203543d987210a6a167c051859b0132363c5074053806204f407882cb28de04fc6a2402f82be05244b689df01fe08c2011c51b00a6008c036805d020a2e1a011c16f00c2011c011805d005e037c590402f805e2f7c18a8023016a018428080471962332c64184db058e373c0738c5d0cf61462073c05d170e014c0118227199501860178bdf0c76018205ac0b51642008c02e80df008e118c5c38ccb0652182402980e7098e3634055817881cf008c029805d170e332c62e80bd019f13240bc40b5805e2f7c16394af02dd0186264816f00bf0c54034405d803201740118ccb008e017c0368005153e146c65881f918ba05bc0038b2102ca363a02fc005005e2f7c18680610cfa0554266805e80c32a7c02e802f17be07745908023199605745578c5d02de053c304939b063623c202fc2db1a0d01760118ccb1906181c0178bdf061a18f400c810d0276039c18d928d196100be029816f00be008c66580611906063402380e7016a32c42e28b210c0e017401780c9823a3e6c18d928c80c30174011818d008e332c0308aaf20be2c840038c5d017a409408e833d1f350186011818d008e02d4665405d970e008c0c680471df6332a01ac6871bb5008e01a805d170e00a40238cc700462f7c0028a9f0b3a280c02f934480bb00d402bc029099a017201accb1006a015c22e84c9000a2a7c0118bdf018a006418c8b8700be1bd40b1870480af13240118005153e317405e80c500320c6402b8c83272e2e1a01ac0471962001454f806118ba02f401a8c83201a076a01ac34f0069018601a84cf00ca05ba01ac0471962001454f8b8701923fc40558c5d099e35746418da526fd008e0b78253008640845908005153e2e1c0678cc7291e320c94f80ad0a4600d462e812d0046018437e8d88806b320c26384cb008e32c4269803480c34f440f1825b0ce2018422692910e2a0bac18d832d273500d66418453031e04a4641872f006a0ecc84e41299906063c6638cb10eca1f0c89191fb023a332c0028a9f04b2096c5908b87066605ba01acc830c16226c3aa872f206a00940098c5d03b6) (ReplayFast.packedGroup 6 0x440f40798002030a036c00100d901d600083be80e300041cd406b800202b2030c0010505017e000830280bb0004191405b800236ea02bc0010fdd01560008b3e80a700045f440518002319a025c001165101260008cba80830004646403f80022b5201ec00113b900ee00089fa807300044dd403780022832018c001142100be0008b90805b00044d340298002264a013c00113d10086000897a803b0004668401b800200745c88027008e03840f293450002009c02380291976002401080e103ca00745c88cd10de2006c1918b29058e001c1ac8c8d0636251a014c001004203840f2801d1722009c02393450166031a013c63b00420c5433d84c901990086000816f0a36000400281e507f20c8c633801d172200246688cbb004232341088b29006e1824378804708c6033a010c001272e2e4200ec78507a200041808c6706462ca400c8201008d0026000801d172200245f481990092323400281e5041a2ca436080ea803b000400e806d001203945f4401d800200140f2825b0a3632ec0048be901661d3c13e80470e0a1b5c3908131023a00741558dd2803b000400281e516521b0464684f91b35006e000874f00d900562c180248013002404a80010012005402b8cba802b000400281e5002a0c8c00d81871419006e000800503ca00541a3850302b6008c1918b2918ce4df438286d7026e01d476b823f0096034200ac00900160046267806480170034000800b14190036000816e801300045c8800503ca00246338323025a4d547f88d69272e1bfc023811d191a1c9c8a384f9011e0d2a004c3f90011002e000800503ca061c1fc83228013000401191a9000200247588cba801300240008023068e140c0ad8b911652068c043834b023a047c39580470e420612004c00100460d1c281815b00820d0c000861d0cda18d4013854d015a13442d08001191a182c01185070eea004c39b8025024e3c42000c51b001200c4000818b001616ea004c3f90011002e10880a48013002405080108013002c004800d002a006c49680bf0002020a00dc01b001247242fe8015001a00140af800b002200240a48f4b014e2bbc00080d5269a43243d587b5003a0c6c12e86d10dfe1c8c7cd828106a20474353812e803700240a4800d03510056006800b000a034c7a581bf0149002e0058011014200440a4800d18be00c400d8baf002a19e4010810926350056006803100362ebc0a48c5f03220054010831b03fe4c6a010c0011d4d006e00883150932064400a80532549005600680310292317c06a87b30e4235b461c401180220a5c0524011802a002c0a48feb0a36064406a87b30e42004400d859d04220504a5c8b5b0032046a00dc0d5042200440a0851b03221ed439187b30e424c3c6c7816b1335005600584fa80233a44005c00b017a0022005c7410013006c004800522e900260fe8005001a006c401802d0012002c01680111ef216849b54011805a006c002800d0cf60c5400490f10f661b14008814906364e6c82b821b220a1cec0718f4b144207140808e7c802300b400d800d001243c43d48f75000a00449e8867b255e00c405c83f10f0a0b140e08155212633fa008c00903fa001400688030017292c0058011004a008433c84cd089203e400a8a36804300340028a4b21e21ed439187b30e42200c2fe80fb02e6460c7b89129064e03b2008c251001243c400283cd0042004407d401b814200b40a48005014a03543da87230a36084407d8029003605aa016c149000a07942cc8149001a028404f401d801a317c00e815e805307942ce805d12cd008600482d723710076a5c8b568037408c3ff87b2802b19e401740118f6a1c8c3d987210a0e14341a5835108560232006c0110c4e036406a87ab0f661d4c39080a3004a005431e8311001a052409d8019008e0b44016859b1b1e31a2006c01500220364188800101aa1eac17f800d070215140bb80b5072218f428c84010442028c2cd84cf000e009429a8069018a0064023801b003a31bc06a401d899e07c41d1826d263e026c823401ba9b201445df400d899e004400a80d90036133c008801501b20bfc06a87ab003a05dc2be80ab0f6e361c240923d08c201ec006401d802200541888229044201ec0f88192803709b4188863d00360854142401b80b6109200ac59b002a132431d82ff01b203543d587b50022006c003814906ba00a4634401b85fe166c00d801501b203543d586ff000200445b480830dea30f405580b320aa11748fa893f006602046238021191d006e06c80d50f561d4c05180250f1e0054264863b05fe1ecc39087a91fbe1bfc36887b50022006c2cd802908ba0074055857d0dea09f40bb85cf076a2e2c17e90350aee0302014cb5b2932017c0af401d9b1a005200dc01501b2000429a801d0b36006c5c98b3d0c3a00a433686a50b9100762cd80d901aa1eac37f82ff0dea02ac05180250ea61e3c00a801d1b1a0522010c2cb01dd007606c80d50f561bfc17f86f5015600546c68c688037132431d805f0021005617f80d901aa1eac37f87a9008e006c17380150a76018200ac01b002a011c01080d90022001c17f80d50f561bfc17381770e261ed408f8cdd03c600e4a4c859b003a2efa01cc0d90022001c06a87ab0dfe0bfc173817727a200cc2cd8c8f0cda0cac0bf8c7a8043))) (q (ReplayFast.packedGroup 6 0x11401880050b3601e400585a1087623b40f280f5162e0ae42868b010ee60124039803680bb147c01f803300ba0184227879f0ba901ee01f91991179006e00d8428800306e40004079a922000203ad153000101c6554800080df198c000406da04e0002035c675000101a630a800080cb006c5ee4033803600ca030c01b02bd017e00d890e80bb006c486405b8036245a02cc01b1495015e00d8a5280ab006c5674053803625a2028c01b1369013e00d88b6809b0ff4000404585c20002021c0890a19010600d8156807f19cc000403d8eae000201dd075000100b6267804925ba0dda013c027004200b401d801b0322057c2e28d6d0ee23dd485e85a10002051ca48804c8077001c000907500422bdc01389350d8204d2016c001005a41cc0028a7500422bdc01394c30d8224d2016c0012986009c243802d0073097c000402d800200840138147005a00e4496859f036500e600d802102be0bcc01bcaf30002051c0c1402d80360014303815f1432018c19280dd006e380c27287290e4a1b0c38687931eea040c150829d004647b40218263047603f2013c001005a009c00d800102be00e401d82f3028e007201dc001028e30e4943892c807300040a3831680630b340004027804e00a40038c40804f27ac0008027005b00a48178ae8805345040004027803600040af8e030e4a3dd41444021a05e000200fc08b015e28a200dc871000100660209114801b02c4010400b84ce0002004c147000300241fc80008007113c303868880030024050804504f2002c21c80010032003405880030b3a00f4016807501ee1f0400d806b215e45b4705401b8b46154400f800123f636642688071236a0262006c00b0002006c006802c80370064022851b001a00f4113803a8033001c03d400b8036002c001859d000a028400c803d0052009a005c0e10036000c2ce800b005a009c01e801900ea4e5a00dc0070a36000c2ce801b007a009c01d803106fa0112014c0bd272e00b40c3805480030114024804f00920004006803c800318f401c830d00d202c402280010402003401440398092011413c8001007201e401f8187005100e60228049009e01140038ffd0dfe1c9c00680311c0600e2000c04500920004027c00d00bd00063c2826d008a0124003800d007a00c401c8051020e013c6a7831b06961c9c37f875306ba0a04454800102ee49aa028c78500720b2c28d804f80da00f402b803b00e61c9c3b9817306960d442868507064e10ac0764049a8d645040044045800a006201bc06f0df500960128ee11dd200dc7114025809201140128e26809338840208ee4808f01241fe804680930e840044047802601241d080468093111c024404b89b60c9406b40498ce606e40a3800700960a5c28d843b000a41d41b4804f00920144029893b12b210a4071890f1296096426d829f250a41ac0d5903880a7001c0298a4b154203ec53d8325073e008c06e87930f85014e306800704b21b040198c85064a20042ac92c680a304ac6628cad1536254c5ed84db04b203744a84049802a04ac003804912ba1b04553404980922f4c07d82f31299012626d850b0ee61dc437f8f75055e24446f18048809740bc025404f85ba1012025c51b0096014433981b9028e001c21d804f16462bf426d850b0ee23dd48fd8b1e809f013c0254051828e2c4c027c4470029012e28d902f162a001c5938673037204ac26d843b20ea23ac03f8ad10a161dc43bd8f750e4642f4a3f835080930014526404780d60054000402587aa0092022c3d70049010e02c802480830f84012403787b20092017c3db004900ae1ef802480470ec401240218982011a00fc463008d00760c08c5e801f013c0074019800616742cd802101420002006c59d0005001e006801d205e001a00bc1710049001e0018007001a0074050802a801b008c28d800d01221844020401182da0092006c0110cda005c2f685c3003207540e886330a96003200cc011253e00bc1a783f4802f005c0fa8037068203ca00bc037002e004403e801908ea0d0400f40378cda06d200fc01f002e0514921402f834a0092008c02f00220d040178065081a0c441a7929f0cda04b42a684df0b6e393413987670836105ca5983c9032e0dfa017d073006e010c017404187f2003201bc51b0b6e05441c3800301220fe40034023835e41cc004401da0e6000c0028023003a1674010401d804600dc336859d001a00b401483f9025a00749ee4037804600be94f81430019008e0fd8006803b00f4096800500ea3b6c092802709f2011a00dc003008a001a005c0030432001a004c003000f166c00040038046133c0058009003a000c00c8153008e012402d80370096001c020860708a60324a3d400380ba011c004801d0036014c01783210016008c4a380410006001c028405d8012007400d8053005e008c00281e51b1a02ac6774051806e012a005c01b0016014a01bc01b00a6002400e905f00b600dc03040238046011c00c802f00a2006c0298009003a4c3c39386ff26aa0f4201bc009003a006c029905f09a200646cd802f023a021a011c009003a129c28d805b006e008c02540378036014c004905f0039008e28d80490012007402881f900da008c0068337015601749b281e48047028401b800503ca006c029805d030d0006000802280f7) (q (ReplayFast.packedGroup 5 0x440068015007e000428f860d04b2001c01d800f00b60174001920b0dfa406c027400f802a113c28f800f089e001c01f803b0ed64664464400f801e4a9c9674015807e0004003803b128200cc007900302fa01ea009c00d0012005c01d800b002202dc94a87050dd2005483b80d3008214f47394009801a005c003803f0012008401d800b0002006c0098d7d0031004e64280130065006e4ac805f0036003c962401980c2004c00e4017801a0084004801700aa002c577803b11d200fc03987270ee60d4411f85c3087614342134017800e00842cd80311655004e00792c68017003401d80630a3603ec00580270082034c0098e73002e00ac0178042802f11dc8cb87530031004e00680270076019a005c009001a00ec0108063000e00a400a80fb001629d400f8a828017004c07d8021002e0dd453d83250b3e25bc6e4800a802f004c01d806301f600840258a21072a167c2d0807912c9005603580010071004e00980530012167c02c401381ea03ec009800700f2015c2d082b90069004e21d800a8023009c006c03f00de00f4006801100261e0a008c011001a011401e803706d21202008c00d002200fc00a85c2801b011c016800d002e008c0124017808e003400b404780920fd400684cf007a008c23e400d807a133c006847c808b00fc0224015899e00fc1f68014808b00442e14023808e3bb200ac07508f9003e2d080790012008416f800f000a0dca007c015001e147c12c8605064a3ea46b280db20be0d2c26887270f3e1134245804500d2127a00ac00f04b2014400a8061006a021428f82d2802b003c02880150aa201240198023024501462d08070801f168c007800900c900d60148032801f0024192805104b216a42d58605006a0b9403f855d035a01f46b2806d1fb21ce48038ffd02f6020483583490e4e1b44179848b012e046408a800f0d961164090807702650206028806d1fb24702036c32500d901f6192807c80ff0c9412c8fc900fb1c2c38686ff0e5226ca01ac3250e22014404e803b006a024c0b4403580a2027419282590b42024c03e803f27f200d203ec02916c901462d0807d001201e4028407d8b4201fc03e8069064a09643028fa91f9235942ae80db20be13441a587270f3e113424f407f84b216840048325007601e44608fa91bb501f6004807913c501162d0804505e600ca036c72906950116004803f0ca600cc01d800500f2038c49d88bd02fa16f411f8780801b0034267847f007b1784036403794fe00f2009c10f007900460ea803c801b004c024804d0216004423c840b008e04fc09c8161001900c601e8031006e14d416f4037807a) (ReplayFast.packedGroup 1 0x14026851b001a000401d948701a601047374001802200240008017010a002c12c83568003002400b800b0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39108 : (runProg 6 (evenMask 217) (s39108,get4 s39108 0) p39108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h44 h46 h54 h64 h78 h79 h84 h102 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s39108 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4283,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1079,(R Z5299 u117 117),Z1079,Z1079⟩,⟨(R Z1894 u38 38),Z5673,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z3021 57),(R (R Z6660 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4635 u117 117),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5388,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2186 u108 108),(R Z5803 u117 117),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3318,(R Z7108 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4824,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1490,(R Z5477 u117 117),Z1490,Z1490⟩,⟨(R Z2448 u103 103),Z6068,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3566,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R Z885 u20 20),Z5209,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1712,Z5571,Z1712,Z1712⟩,⟨Z2668,Z6356,Z2668,Z2668⟩,Z3787⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4353 u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1124 u118 118),Z5321,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R u102 Z1974 102) u118 118),Z5693,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u121 Z3059 121),(R Z6786 u16 16),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4695 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),Z5407,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2239 u108 108),Z5827,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3359,(R (R Z7261 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z625 u15 15),Z4843,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1557,Z5497,Z1557,Z1557⟩,⟨(R u57 Z2512 57),Z6160,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3611,(R (R Z7727 u44 44) u108 108),Z3611,Z3611⟩⟩,⟨⟨Z907,Z5229,Z907,Z907⟩,⟨(R u102 Z1755 102),Z5593,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2825,Z6452,Z2825,Z2825⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4439,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1184,Z5340,Z1184,Z1184⟩,⟨(R (R Z2053 u38 38) u56 56),Z5760,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u126 Z3198 126),(R (R (R Z6942 u16 16) u44 44) u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z469,Z4778,Z469,Z469⟩,⟨Z1423,Z5429,Z1423,Z1423⟩,⟨Z2346,(R Z5853 u117 117),Z2346,Z2346⟩,⟨Z3433,(R Z7414 u16 16),Z3433,Z3433⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4875,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u79 Z1595 79),Z5520,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2576,Z6232,Z2576,Z2576⟩,⟨Z3656,(R (R Z7799 u44 44) u108 108),Z3656,Z3656⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5249,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1805,Z5623,Z1805,Z1805⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6528 u116 116),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,Z3882⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4575 u117 117),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u57 Z1248 57),(R Z5359 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),(R Z5779 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3242,(R Z7069 u16 16),Z3242,Z3242⟩⟩,⟨⟨(R Z515 u15 15),Z4798,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u84 Z1440 84),Z5449,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2413,Z5988,Z2413,Z2413⟩,⟨Z3498,(R Z7469 u16 16),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z825 1),(R Z4900 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1658,Z5551,Z1658,Z1658⟩,⟨Z2634,(R Z6300 u16 16),Z2634,Z2634⟩,⟨Z3733,(R (R Z7850 u44 44) u108 108),Z3733,Z3733⟩⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5278,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1837,Z5642,Z1837,Z1837⟩,⟨(R u121 Z2956 121),Z6592,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4205⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4299 u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1088,Z5305,Z1088,Z1088⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5678,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3031 57),Z6680,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4651,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1326,Z5392,Z1326,Z1326⟩,⟨Z2200,Z5809,Z2200,Z2200⟩,⟨Z3323,(R (R Z7135 u28 28) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z580,Z4829,Z580,Z580⟩,⟨Z1498,Z5482,Z1498,Z1498⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6092,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3572,(R (R (R Z7628 u44 44) u108 108) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u84 Z891 84),Z5214,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1735 u38 38),Z5576,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6384,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4371,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1128 u118 118),Z5326,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1984 7),(R Z5698 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6808 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z436,(R Z4713 u117 117),Z436,Z436⟩,⟨Z1370,(R Z5413 u117 117),Z1370,Z1370⟩,⟨Z2310,(R Z5834 u117 117),Z2310,Z2310⟩,⟨Z3382,(R (R Z7297 u16 16) u28 28),Z3382,Z3382⟩⟩,⟨⟨Z644,Z4860,Z644,Z644⟩,⟨Z1566,(R Z5504 u117 117),Z1566,Z1566⟩,⟨(R u121 Z2535 121),(R Z6176 u16 16),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3616,Z3616⟩⟩,⟨⟨Z915,Z5234,Z915,Z915⟩,⟨Z1762,Z5608,Z1762,Z1762⟩,⟨Z2842,Z6468,Z2842,Z2842⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4451,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5345,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u120 (R u102 Z2070 102) 120),(R Z5764 u117 117),(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R u126 Z3203 126),(R (R Z6978 u44 44) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z481,Z4783,Z481,Z481⟩,⟨Z1427,Z5434,Z1427,Z1427⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z5859 u117 117),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3443,(R (R (R Z7440 u16 16) u44 44) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z4882,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5525,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6248,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3668,Z7818,Z3668,Z3668⟩⟩,⟨⟨(R u84 Z1001 84),Z5253,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5627,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u57 Z2941 57),(R Z6548 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3983⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4595,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u121 Z1270 121),Z5374,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),(R Z5785 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3261,(R Z7074 u16 16),Z3261,Z3261⟩⟩,⟨⟨Z522,Z4807,Z522,Z522⟩,⟨Z1461,Z5464,Z1461,Z1461⟩,⟨(R Z2424 u15 15),Z6008,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3505,(R (R Z7481 u16 16) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z847 65),Z5195,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),(R Z5555 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,(R Z6316 u16 16),Z2652,Z2652⟩,Z3741⟩,⟨⟨Z1041,Z5283,Z1041,Z1041⟩,⟨Z1845,(R Z5648 u117 117),Z1845,Z1845⟩,⟨(R u121 Z2960 121),Z6612,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4315,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1103,Z5312,Z1103,Z1103⟩,⟨(R u102 Z1955 102),(R Z5683 u117 117),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z3045 121),(R (R (R Z6694 u44 44) u108 108) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4671,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1338,Z5397,Z1338,Z1338⟩,⟨(R Z2212 u44 44),Z5816,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3333,Z7149,Z3333,Z3333⟩⟩,⟨⟨Z589,Z4833,Z589,Z589⟩,⟨(R u126 Z1535 126),Z5487,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2501 u108 108),(R Z6112 u16 16),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3589,(R Z7651 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z897,(R Z5218 u117 117),Z897,Z897⟩,⟨(R u102 Z1743 102),(R Z5582 u117 117),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u54 Z2725 54),Z6408,(R u54 Z2725 54),(R u54 Z2725 54)⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4403,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),Z5331,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),(R Z5704 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z6865 u44 44) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z450,Z4768,Z450,Z450⟩,⟨Z1388,Z5419,Z1388,Z1388⟩,⟨(R (R Z2320 u46 46) u61 61),Z5841,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3388,(R (R Z7366 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R Z4864 u117 117),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨Z1580,Z5511,Z1580,Z1580⟩,⟨(R u121 Z2548 121),(R Z6196 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3632,(R (R Z7772 u44 44) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R Z938 u20 20),Z5239,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1773,Z5612,Z1773,Z1773⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6484,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4475,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5350,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u57 Z2089 57),Z5769,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R Z488 u78 78),Z4789,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u84 Z1431 84),Z5438,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2401,(R Z5871 u117 117),Z2401,Z2401⟩,⟨Z3452,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z791 79),Z4888,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5531,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2613,Z6264,Z2613,Z2613⟩,⟨Z3707,(R (R (R Z7828 u44 44) u108 108) u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u84 Z1008 84),Z5268,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1821,Z5632,Z1821,Z1821⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6562 u28 28) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4027⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4603,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5378 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5792 u117 117),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3294 126),(R Z7079 u16 16),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z529,Z4812,Z529,Z529⟩,⟨(R (R Z1472 u30 30) u61 61),Z5468,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u79 Z2431 79),Z6028,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3525,(R Z7487 u16 16),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z854 65),Z5200,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),Z5561,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,(R Z6332 u16 16),Z2658,Z2658⟩,Z3758⟩,⟨⟨Z1054,Z5290,Z1054,Z1054⟩,⟨(R Z1867 u116 116),Z5664,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2964 121),Z6628,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4343,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,Z5317,Z1108,Z1108⟩,⟨(R u102 Z1963 102),Z5688,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z3055 121),Z6708,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4679 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1355,Z5402,Z1355,Z1355⟩,⟨Z2233,Z5821,Z2233,Z2233⟩,⟨Z3351,(R (R Z7169 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z597 u108 108),Z4839,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1547 u78 78),Z5492,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2505 u108 108),(R Z6132 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3595,(R (R Z7682 u44 44) u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u84 Z903 84),Z5223,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1750 102),Z5589,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2745 u61 61),Z6428,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4415,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),Z5335,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z5755,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z6897 u44 44) u108 108),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u14 Z457 14),Z4772,(R u14 Z457 14),(R u14 Z457 14)⟩,⟨Z1392,Z5424,Z1392,Z1392⟩,⟨Z2339,Z5846,Z2339,Z2339⟩,⟨Z3425,(R Z7402 u16 16),Z3425,Z3425⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4869,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1586,Z5515,Z1586,Z1586⟩,⟨(R u54 Z2566 54),Z6212,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3645,(R (R Z7787 u44 44) u108 108),Z3645,Z3645⟩⟩,⟨⟨Z943,(R Z5243 u117 117),Z943,Z943⟩,⟨Z1790,Z5617,Z1790,Z1790⟩,⟨(R u120 Z2924 120),Z6508,(R u120 Z2924 120),(R u120 Z2924 120)⟩,Z3868⟩⟩,⟨⟨⟨Z159,(R Z4497 u117 117),Z159,Z159⟩,⟨(R u57 Z1239 57),Z5355,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2100 57),Z5774,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7033 u44 44) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z492 u78 78),Z4793,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1436,Z5445,Z1436,Z1436⟩,⟨Z2406,(R Z5972 u16 16),Z2406,Z2406⟩,⟨Z3458,(R Z7461 u16 16),Z3458,Z3458⟩⟩,⟨⟨Z811,Z4893,Z811,Z811⟩,⟨Z1654,Z5546,Z1654,Z1654⟩,⟨Z2620,Z6284,Z2620,Z2620⟩,⟨Z3715,(R (R Z7839 u44 44) u108 108),Z3715,Z3715⟩⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5272,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1828,Z5637,Z1828,Z1828⟩,⟨(R u121 Z2952 121),Z6576,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4047⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4619,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1288,Z5383,Z1288,Z1288⟩,⟨Z2171,Z5797,Z2171,Z2171⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7085 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u79 Z538 79),Z4817,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1478,Z5473,Z1478,Z1478⟩,⟨Z2439,Z6048,Z2439,Z2439⟩,⟨Z3550,(R Z7520 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z873,(R Z5204 u117 117),Z873,Z873⟩,⟨(R u65 Z1701 65),Z5566,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2662 u116 116),(R (R Z6342 u16 16) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3763⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5294 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1871,(R Z5668 u117 117),Z1871,Z1871⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6644,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4255⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4289,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u54 Z1080 54),Z5301,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z1895 u38 38),Z5674,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z3022 57),Z6664,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4643,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1317,Z5389,Z1317,Z1317⟩,⟨Z2187,Z5805,Z2187,Z2187⟩,⟨Z3319,(R Z7118 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4825,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1495,Z5479,Z1495,Z1495⟩,⟨Z2454,Z6076,Z2454,Z2454⟩,⟨Z3568,Z7602,Z3568,Z3568⟩⟩,⟨⟨(R Z886 u20 20),Z5210,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1714,Z5572,Z1714,Z1714⟩,⟨Z2669,Z6360,Z2669,Z2669⟩,Z3789⟩⟩,⟨⟨⟨Z35,(R Z4355 u117 117),Z35,Z35⟩,⟨(R Z1125 u118 118),Z5322,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5694 u117 117),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z3060 121),(R Z6788 u16 16),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4703,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),(R Z5408 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2240 u108 108),Z5830,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3372,(R (R Z7274 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z637 79),(R Z4845 u117 117),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1558,Z5498,Z1558,Z1558⟩,⟨(R u57 Z2518 57),(R Z6162 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,(R (R (R Z7728 u44 44) u108 108) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z908,Z5230,Z908,Z908⟩,⟨(R u102 Z1756 102),(R Z5594 u117 117),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2836,(R Z6456 u28 28),Z2836,Z2836⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4443,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1196,Z5342,Z1196,Z1196⟩,⟨(R Z2055 u56 56),Z5761,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3199 126),(R Z6943 u16 16),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z470,Z4779,Z470,Z470⟩,⟨Z1424,Z5430,Z1424,Z1424⟩,⟨Z2347,Z5855,Z2347,Z2347⟩,⟨Z3434,(R (R (R Z7419 u16 16) u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z4876,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u79 Z1598 79),Z5522,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u54 Z2579 54),(R Z6236 u16 16),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3658,(R (R Z7808 u44 44) u108 108),Z3658,Z3658⟩⟩,⟨⟨(R u84 Z997 84),Z5250,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5624,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6532,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,Z3883⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4583,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u57 Z1250 57),Z5361,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2121 121),Z5781,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3258,(R Z7071 u16 16),Z3258,Z3258⟩⟩,⟨⟨Z517,Z4799,Z517,Z517⟩,⟨Z1443,(R Z5450 u117 117),Z1443,Z1443⟩,⟨Z2415,(R Z5992 u28 28),Z2415,Z2415⟩,⟨Z3500,(R (R (R Z7470 u16 16) u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z840 65),Z4903,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,Z5552,Z1659,Z1659⟩,⟨Z2635,(R Z6304 u16 16),Z2635,Z2635⟩,⟨Z3735,(R (R (R Z7851 u44 44) u108 108) u116 116),Z3735,Z3735⟩⟩,⟨⟨Z1023,Z5279,Z1023,Z1023⟩,⟨(R Z1839 u44 44),(R Z5643 u117 117),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u121 Z2957 121),(R Z6596 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4207⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4307,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u54 Z1089 54),Z5306,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u102 Z1951 102),Z5679,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z3032 57),(R Z6684 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4655,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1328,(R Z5393 u117 117),Z1328,Z1328⟩,⟨Z2202,Z5810,Z2202,Z2202⟩,⟨Z3325,Z7137,Z3325,Z3325⟩⟩,⟨⟨Z583,Z4830,Z583,Z583⟩,⟨Z1499,Z5483,Z1499,Z1499⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z6100,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3574,(R (R Z7639 u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u84 Z892 84),Z5215,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1739 102),(R Z5577 u117 117),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u54 Z2720 54),Z6392,(R u54 Z2720 54),(R u54 Z2720 54)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4391,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),Z5327,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z5700,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z6844 u28 28) u44 44) u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z440,(R Z4715 u117 117),Z440,Z440⟩,⟨Z1372,(R Z5414 u117 117),Z1372,Z1372⟩,⟨(R (R Z2316 u46 46) u61 61),Z5837,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3384,(R (R (R Z7303 u16 16) u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z4861,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1568,(R Z5505 u117 117),Z1568,Z1568⟩,⟨(R u121 Z2541 121),Z6184,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3618,(R (R Z7752 u28 28) u116 116),Z3618,Z3618⟩⟩,⟨⟨Z917,Z5235,Z917,Z917⟩,⟨Z1765,Z5609,Z1765,Z1765⟩,⟨Z2843,Z6472,Z2843,Z2843⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4455 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5346,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u120 Z2073 120),Z5766,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 Z3205 126),(R Z6980 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z482,Z4785,Z482,Z482⟩,⟨(R u84 Z1428 84),Z5435,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2386 126),Z5862,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3445,(R (R Z7444 u16 16) u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z4883,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5526,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6252,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3689,Z7820,Z3689,Z3689⟩⟩,⟨⟨(R u84 Z1002 84),(R Z5254 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5628 u117 117),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u57 Z2945 57),(R (R (R Z6554 u28 28) u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3999⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4597,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u121 Z1271 121),Z5375,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),Z5788,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3291 126),(R Z7075 u16 16),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z523,Z4808,Z523,Z523⟩,⟨(R (R Z1469 u30 30) u61 61),Z5465,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2427 u15 15),(R (R Z6014 u44 44) u108 108),(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3519,(R (R (R Z7483 u16 16) u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z849 65),Z5196,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1674 1),Z5558,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2655,(R Z6320 u16 16),Z2655,Z2655⟩,Z3754⟩,⟨⟨Z1044,Z5284,Z1044,Z1044⟩,⟨Z1851,(R Z5649 u117 117),Z1851,Z1851⟩,⟨(R u121 Z2961 121),(R (R Z6614 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4237 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4319,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1104,Z5313,Z1104,Z1104⟩,⟨(R u102 Z1957 102),Z5685,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z3046 121),(R (R (R Z6696 u44 44) u108 108) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4673,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1339,Z5398,Z1339,Z1339⟩,⟨(R Z2213 u44 44),Z5817,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3337,(R (R Z7159 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z593,(R Z4834 u117 117),Z593,Z593⟩,⟨(R u126 Z1539 126),Z5488,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2502 u108 108),Z6114,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3591,(R (R Z7656 u44 44) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z899,Z5220,Z899,Z899⟩,⟨(R u102 Z1744 102),(R Z5583 u117 117),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u54 Z2726 54),(R Z6412 u28 28),(R u54 Z2726 54),(R u54 Z2726 54)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4405 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1141 7),Z5332,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z5707,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3119 u116 116),(R (R Z6874 u44 44) u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u14 Z452 14),Z4769,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1389,Z5421,Z1389,Z1389⟩,⟨(R Z2321 u61 61),Z5842,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3390,(R (R Z7392 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),Z4866,(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨(R u79 Z1582 79),Z5512,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R Z2556 u117 117),Z6200,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3635,(R (R Z7778 u44 44) u108 108),Z3635,Z3635⟩⟩,⟨⟨(R Z940 u20 20),Z5240,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1779,(R Z5613 u117 117),Z1779,Z1779⟩,⟨(R u120 Z2912 120),Z6492,(R u120 Z2912 120),(R u120 Z2912 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4489,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1223 120),Z5351,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2095 57),(R Z5770 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3211,(R Z7000 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z489 u78 78),Z4790,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1432,(R Z5439 u117 117),Z1432,Z1432⟩,⟨Z2402,Z5956,Z2402,Z2402⟩,⟨Z3454,(R Z7454 u16 16),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z794 79),Z4889,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1637,Z5543,Z1637,Z1637⟩,⟨Z2616,Z6268,Z2616,Z2616⟩,⟨Z3708,Z7834,Z3708,Z3708⟩⟩,⟨⟨(R u84 Z1010 84),Z5269,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1822,Z5633,Z1822,Z1822⟩,⟨(R u121 Z2949 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4031⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4605 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1279 121),Z5380,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5794,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z7080 u16 16) u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u79 Z531 79),Z4813,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1474,(R Z5469 u117 117),Z1474,Z1474⟩,⟨Z2433,Z6036,Z2433,Z2433⟩,⟨Z3545,(R (R Z7508 u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z856 65),Z5201,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),(R Z5562 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2659,(R (R (R Z6334 u16 16) u44 44) u108 108),Z2659,Z2659⟩,Z3759⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5291,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5665,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6632,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4249⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4345,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1110,Z5318,Z1110,Z1110⟩,⟨(R u102 Z1965 102),(R Z5689 u117 117),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u121 Z3056 121),(R Z6712 u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4685,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,Z5403,Z1358,Z1358⟩,⟨(R Z2236 u108 108),Z5823,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3352,(R (R Z7192 u16 16) u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z598 u108 108),Z4840,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1553,Z5493,Z1553,Z1553⟩,⟨(R Z2506 u108 108),Z6136,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3596,(R (R (R Z7683 u44 44) u108 108) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u84 Z904 84),Z5225,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1752,Z5590,Z1752,Z1752⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6440,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4419,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),(R Z5336 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,Z5756,Z2030,Z2030⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6928 u44 44) u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u14 Z458 14),Z4774,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1393,Z5425,Z1393,Z1393⟩,⟨Z2342,(R Z5848 u117 117),Z2342,Z2342⟩,⟨Z3427,(R (R (R Z7407 u16 16) u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4870,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u79 Z1589 79),Z5516,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R u54 Z2567 54),Z6216,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3647,(R (R Z7791 u44 44) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u84 Z945 84),Z5245,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1791,Z5619,Z1791,Z1791⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6512,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,Z3875⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4499 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u57 Z1242 57),Z5356,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2112 121),(R Z5775 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7038 u16 16),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z493,Z4794,Z493,Z493⟩,⟨(R u84 Z1437 84),Z5446,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2407,Z5976,Z2407,Z2407⟩,⟨Z3488,(R (R (R Z7464 u16 16) u44 44) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z814 1),(R Z4894 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1655,(R Z5547 u117 117),Z1655,Z1655⟩,⟨Z2623,(R Z6288 u116 116),Z2623,Z2623⟩,⟨Z3716,(R (R Z7843 u44 44) u108 108),Z3716,Z3716⟩⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5273 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1830,Z5638,Z1830,Z1830⟩,⟨(R u121 Z2953 121),Z6580,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4191⟩⟩,⟨⟨⟨(R u102 Z292 102),Z4623,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5384,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2180,(R Z5798 u117 117),Z2180,Z2180⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7092,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z543 u67 67),Z4819,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1481,Z5474,Z1481,Z1481⟩,⟨(R u79 Z2440 79),Z6052,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3551,(R (R Z7535 u44 44) u108 108),Z3551,Z3551⟩⟩,⟨⟨Z881,Z5206,Z881,Z881⟩,⟨(R u65 Z1703 65),Z5567,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2663 u116 116),(R (R Z6344 u16 16) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3764⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5296,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z1882,Z5670,Z1882,Z1882⟩,⟨Z3018,(R Z6648 u116 116),Z3018,Z3018⟩,Z4259⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4291,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1082,Z5302,Z1082,Z1082⟩,⟨Z1897,Z5675,Z1897,Z1897⟩,⟨(R u57 Z3029 57),(R Z6668 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4647,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1322,Z5390,Z1322,Z1322⟩,⟨(R Z2188 u108 108),Z5806,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3321,(R Z7129 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4826,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1496,Z5480,Z1496,Z1496⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6084,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3569,(R (R Z7614 u44 44) u108 108),Z3569,Z3569⟩⟩,⟨⟨(R Z887 u20 20),Z5212,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1726,(R Z5573 u117 117),Z1726,Z1726⟩,⟨Z2674,(R Z6364 u28 28),Z2674,Z2674⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4363,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1126 u118 118),(R Z5323 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R u102 Z1976 102) u118 118),Z5696,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨Z3069,(R (R (R Z6789 u16 16) u44 44) u108 108),Z3069,Z3069⟩⟩,⟨⟨(R u65 Z430 65),Z4705,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1366 u28 28),Z5410,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2241,Z5831,Z2241,Z2241⟩,⟨Z3373,(R (R (R Z7288 u44 44) u108 108) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z638 79),Z4847,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1560,(R Z5499 u117 117),Z1560,Z1560⟩,⟨(R u57 Z2521 57),(R Z6164 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3614,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z909,(R Z5231 u117 117),Z909,Z909⟩,⟨(R u102 Z1757 102),Z5596,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2838,Z6460,Z2838,Z2838⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4447,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1203 u20 20),Z5343,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u102 Z2067 102),Z5762,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u126 Z3200 126),(R (R Z6955 u44 44) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z476,(R Z4780 u117 117),Z476,Z476⟩,⟨(R u84 Z1425 84),Z5431,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2377 126),Z5856,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3437,(R (R (R Z7430 u16 16) u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z4877,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R Z1601 u87 87),Z5523,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R Z2584 u58 58),Z6240,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3663,(R (R Z7812 u44 44) u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u84 Z998 84),Z5251,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5625,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u57 Z2939 57),(R Z6536 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3885⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4585,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u121 Z1265 121),Z5362,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2123 121),Z5782,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3259,(R (R Z7072 u16 16) u28 28),Z3259,Z3259⟩⟩,⟨⟨(R Z519 u15 15),Z4800,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1447,Z5452,Z1447,Z1447⟩,⟨Z2418,Z5996,Z2418,Z2418⟩,⟨Z3501,(R (R Z7472 u16 16) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z843 65),Z5193,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z5553,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2637,(R Z6308 u16 16),Z2637,Z2637⟩,Z3737⟩,⟨⟨Z1025,Z5280,Z1025,Z1025⟩,⟨(R Z1842 u44 44),Z5645,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u121 Z2958 121),Z6600,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4229⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4309,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u54 Z1092 54),(R Z5308 u117 117),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u102 Z1952 102),Z5680,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u57 Z3033 57),Z6688,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4659 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1336,Z5395,Z1336,Z1336⟩,⟨Z2207,(R Z5812 u117 117),Z2207,Z2207⟩,⟨Z3326,(R (R Z7141 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z584,Z4831,Z584,Z584⟩,⟨(R u126 Z1530 126),(R Z5484 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z6104,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3575,(R Z7641 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u84 Z894 84),Z5216,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1740,Z5579,Z1740,Z1740⟩,⟨(R u54 Z2722 54),Z6400,(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4397,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),Z5328,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),Z5701,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z6852 u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u14 Z446 14),(R Z4719 u117 117),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1375,Z5417,Z1375,Z1375⟩,⟨(R (R Z2318 u46 46) u61 61),Z5838,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3385,(R Z7304 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R u14 Z657 14),Z4862,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1578 u15 15),Z5508,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u121 Z2542 121),Z6188,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,(R (R Z7757 u28 28) u116 116),Z3619,Z3619⟩⟩,⟨⟨Z932,Z5237,Z932,Z932⟩,⟨Z1767,Z5610,Z1767,Z1767⟩,⟨(R Z2848 u56 56),Z6476,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4467,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5347,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2083,Z5767,Z2083,Z2083⟩,⟨(R u126 Z3206 126),(R (R Z6988 u44 44) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z486,Z4786,Z486,Z486⟩,⟨(R u84 Z1429 84),Z5436,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z5864 u117 117),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3446,(R (R Z7445 u16 16) u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u79 Z754 79),Z4884,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5528 u117 117),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R Z2611 u118 118),(R Z6256 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3691,(R (R Z7823 u44 44) u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u84 Z1004 84),Z5256,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1818,Z5630,Z1818,Z1818⟩,⟨(R u57 Z2946 57),(R (R (R Z6556 u28 28) u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4001⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4599,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1274 121),Z5376,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,Z5790,Z2136,Z2136⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7077 u16 16),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4809 u117 117),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5466,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2428,(R (R Z6016 u44 44) u108 108),Z2428,Z2428⟩,⟨Z3521,(R (R (R (R Z7484 u16 16) u44 44) u108 108) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z851 65),Z5198,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z5559,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2656,(R Z6324 u16 16),Z2656,Z2656⟩,Z3756⟩,⟨⟨Z1046,Z5286,Z1046,Z1046⟩,⟨Z1857,Z5652,Z1857,Z1857⟩,⟨(R u121 Z2962 121),(R (R Z6616 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4329,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,Z5314,Z1105,Z1105⟩,⟨(R u102 Z1959 102),Z5686,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z3047 121),(R (R Z6700 u44 44) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4675,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1340,(R Z5399 u117 117),Z1340,Z1340⟩,⟨(R Z2214 u44 44),Z5818,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3339,(R (R Z7167 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R Z595 u108 108),Z4836,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u126 Z1541 126),Z5489,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2503 u108 108),Z6126,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3593,(R (R Z7674 u44 44) u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u84 Z901 84),Z5221,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1746,Z5586,Z1746,Z1746⟩,⟨(R u54 Z2729 54),Z6416,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4407 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),Z5333,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z5753,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3120 u108 108),(R (R Z6878 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u14 Z453 14),Z4770,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1390,Z5422,Z1390,Z1390⟩,⟨Z2332,(R Z5843 u117 117),Z2332,Z2332⟩,⟨Z3422,(R (R (R Z7393 u44 44) u108 108) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z4867,(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1583,Z5513,Z1583,Z1583⟩,⟨Z2560,Z6204,Z2560,Z2560⟩,⟨Z3642,Z7779,Z3642,Z3642⟩⟩,⟨⟨(R Z941 u20 20),Z5241,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1787,Z5615,Z1787,Z1787⟩,⟨(R u120 Z2913 120),(R Z6496 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z3864⟩⟩,⟨⟨⟨Z141,Z4491,Z141,Z141⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5353,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u57 Z2097 57),Z5772,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3230,(R (R Z7005 u44 44) u108 108),Z3230,Z3230⟩⟩,⟨⟨Z490,Z4791,Z490,Z490⟩,⟨(R u84 Z1434 84),Z5441,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2403,Z5964,Z2403,Z2403⟩,⟨Z3455,(R (R (R Z7457 u16 16) u44 44) u108 108),Z3455,Z3455⟩⟩,⟨⟨Z803,(R Z4890 u117 117),Z803,Z803⟩,⟨Z1649,Z5544,Z1649,Z1649⟩,⟨Z2617,Z6272,Z2617,Z2617⟩,⟨Z3710,(R (R Z7837 u44 44) u108 108),Z3710,Z3710⟩⟩,⟨⟨(R u84 Z1013 84),Z5270,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1824,(R Z5634 u117 117),Z1824,Z1824⟩,⟨(R u121 Z2950 121),(R Z6568 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4035 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z4607 u117 117),Z247,Z247⟩,⟨(R u121 Z1280 121),Z5381,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5795,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3302 126),Z7083,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u79 Z532 79),Z4814,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1475,Z5471,Z1475,Z1475⟩,⟨(R u79 Z2434 79),Z6040,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3546,(R Z7510 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z859,Z5202,Z859,Z859⟩,⟨(R u65 Z1698 65),Z5564,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u116 116),(R (R (R Z6336 u16 16) u44 44) u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3760⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5292,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5666,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6636,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4347,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z5319,Z1114,Z1114⟩,⟨(R (R u102 Z1971 102) u118 118),Z5691,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u121 Z3057 121),(R (R Z6744 u44 44) u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4689,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1362 u28 28),(R Z5404 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2237 u108 108),(R Z5824 u117 117),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3353,(R (R (R Z7198 u16 16) u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z599,Z4841,Z599,Z599⟩,⟨Z1554,Z5494,Z1554,Z1554⟩,⟨Z2507,Z6138,Z2507,Z2507⟩,⟨Z3609,(R (R Z7684 u44 44) u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u84 Z905 84),Z5227,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1753,Z5591,Z1753,Z1753⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6444 u116 116),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4429,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1149 7),Z5338,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2035,(R Z5757 u117 117),Z2035,Z2035⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6936 u16 16) u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u14 Z459 14),Z4775,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1421,Z5426,Z1421,Z1421⟩,⟨Z2344,(R Z5849 u117 117),Z2344,Z2344⟩,⟨Z3428,(R Z7408 u16 16),Z3428,Z3428⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z4871,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u79 Z1591 79),(R Z5517 u117 117),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u54 Z2572 54),Z6224,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3649,(R (R (R Z7792 u44 44) u108 108) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u84 Z947 84),Z5246,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1794,Z5620,Z1794,Z1794⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z6520 u44 44) u108 108),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z3880⟩⟩,⟨⟨⟨Z163,Z4567,Z163,Z163⟩,⟨(R u57 Z1244 57),Z5357,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2115 121),Z5777,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7049 u44 44) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z503,(R Z4795 u117 117),Z503,Z503⟩,⟨(R u84 Z1438 84),Z5447,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2409,Z5980,Z2409,Z2409⟩,⟨Z3489,(R Z7465 u16 16),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z817 1),Z4897,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1656,Z5549,Z1656,Z1656⟩,⟨Z2626,Z6292,Z2626,Z2626⟩,⟨Z3719,(R (R (R Z7844 u44 44) u108 108) u116 116),Z3719,Z3719⟩⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5275,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1831,(R Z5639 u117 117),Z1831,Z1831⟩,⟨(R u121 Z2954 121),Z6584,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4195⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z4627,(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5385,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2183 u108 108),Z5800,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3306 126),(R Z7105 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z546,Z4820,Z546,Z546⟩,⟨Z1484,Z5475,Z1484,Z1484⟩,⟨(R u79 Z2443 79),Z6056,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3563,(R (R Z7561 u44 44) u108 108),Z3563,Z3563⟩⟩,⟨⟨Z882,Z5207,Z882,Z882⟩,⟨(R u65 Z1704 65),(R Z5568 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2664 u116 116),(R Z6348 u16 16),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3776⟩,⟨⟨Z1076,Z5297,Z1076,Z1076⟩,⟨Z1885,Z5671,Z1885,Z1885⟩,⟨(R u57 Z3019 57),Z6652,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4295,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u54 Z1083 54),(R Z5303 u117 117),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u102 Z1902 102),(R Z5676 u117 117),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z3030 57),Z6672,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4649,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1325,Z5391,Z1325,Z1325⟩,⟨Z2189,(R Z5807 u117 117),Z2189,Z2189⟩,⟨Z3322,(R (R (R Z7133 u28 28) u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨Z575,Z4828,Z575,Z575⟩,⟨Z1497,Z5481,Z1497,Z1497⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R Z6088 u44 44) u108 108),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3570,(R (R Z7627 u44 44) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R Z888 u20 20),Z5213,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1734 u38 38),Z5575,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2680,Z6368,Z2680,Z2680⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4367,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1127 u118 118),Z5325,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1981 7),Z5697,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,(R (R Z6791 u16 16) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),Z4707,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1368,Z5411,Z1368,Z1368⟩,⟨Z2295,(R Z5833 u117 117),Z2295,Z2295⟩,⟨Z3375,(R (R Z7289 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z641 79),Z4848,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1562,Z5502,Z1562,Z1562⟩,⟨(R u57 Z2522 57),Z6172,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3615,(R (R Z7739 u28 28) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z910,Z5233,Z910,Z910⟩,⟨Z1758,Z5597,Z1758,Z1758⟩,⟨Z2839,Z6464,Z2839,Z2839⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4449,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1204 u20 20) u56 56),Z5344,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u120 (R u102 Z2068 102) 120),Z5763,(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨(R u126 Z3202 126),(R Z6957 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z480,Z4782,Z480,Z480⟩,⟨Z1426,Z5433,Z1426,Z1426⟩,⟨(R u126 Z2380 126),(R Z5858 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3439,(R Z7435 u16 16),Z3439,Z3439⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z4881,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1606,Z5524,Z1606,Z1606⟩,⟨Z2596,Z6244,Z2596,Z2596⟩,⟨Z3665,(R (R (R Z7813 u44 44) u108 108) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u84 Z999 84),Z5252,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1815 u67 67),Z5626,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u57 Z2940 57),(R Z6544 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3886⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4587,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u121 Z1268 121),Z5373,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),(R Z5784 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3260,(R Z7073 u16 16),Z3260,Z3260⟩⟩,⟨⟨(R u79 Z520 79),Z4805,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1458,Z5453,Z1458,Z1458⟩,⟨(R Z2423 u15 15),Z6004,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3503,(R (R (R Z7479 u16 16) u44 44) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z845 65),Z5194,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),Z5554,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2651,(R (R Z6312 u16 16) u28 28),Z2651,Z2651⟩,Z3739⟩,⟨⟨Z1032,(R Z5281 u117 117),Z1032,Z1032⟩,⟨(R Z1844 u44 44),Z5646,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u121 Z2959 121),Z6604,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4311,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u54 Z1095 54),(R Z5309 u117 117),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u102 Z1954 102),Z5681,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z3034 57),(R (R Z6692 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z387,Z4667,Z387,Z387⟩,⟨Z1337,Z5396,Z1337,Z1337⟩,⟨(R Z2210 u44 44),(R Z5813 u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3328,(R (R Z7148 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z586,Z4832,Z586,Z586⟩,⟨(R u126 Z1533 126),Z5486,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2484,(R Z6110 u16 16),Z2484,Z2484⟩,⟨Z3579,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨Z895,Z5217,Z895,Z895⟩,⟨Z1741,Z5580,Z1741,Z1741⟩,⟨(R u54 Z2723 54),Z6404,(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4399,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),Z5330,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),(R Z5703 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z6859 u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u14 Z447 14),Z4731,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1384,Z5418,Z1384,Z1384⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5839 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3386,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),Z4863,(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R Z1579 u15 15),Z5509,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u121 Z2547 121),Z6192,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z935,Z5238,Z935,Z935⟩,⟨Z1771,Z5611,Z1771,Z1771⟩,⟨(R u120 Z2856 120),(R (R Z6480 u44 44) u108 108),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4473,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1219 84),(R Z5348 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2086 57),Z5768,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3209 126),(R Z6990 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z487 u78 78),Z4787,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1430,Z5437,Z1430,Z1430⟩,⟨(R u126 (R u102 Z2391 102) 126),Z5868,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3451,(R (R (R (R Z7449 u16 16) u28 28) u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z790 79),(R Z4885 u117 117),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5530,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6260,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3696,(R (R Z7827 u44 44) u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u84 Z1007 84),Z5257,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1819,Z5631,Z1819,Z1819⟩,⟨(R u57 Z2947 57),(R Z6560 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4003⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4601,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1276 121),Z5377,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5791,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3293 126),(R (R (R Z7078 u16 16) u44 44) u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u79 Z526 79),Z4811,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5467,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2430,Z6020,Z2430,Z2430⟩,⟨Z3524,(R (R (R Z7485 u16 16) u44 44) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z853 65),Z5199,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),Z5560,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,(R Z6328 u16 16),Z2657,Z2657⟩,Z3757⟩,⟨⟨Z1049,(R Z5288 u117 117),Z1049,Z1049⟩,⟨(R (R Z1865 u108 108) u116 116),Z5663,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u121 Z2963 121),Z6620,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4331,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1107,Z5315,Z1107,Z1107⟩,⟨(R u102 Z1961 102),Z5687,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u121 Z3048 121),(R Z6704 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4677 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1341,Z5401,Z1341,Z1341⟩,⟨Z2232,(R Z5819 u117 117),Z2232,Z2232⟩,⟨Z3341,(R (R (R Z7168 u44 44) u108 108) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R Z596 u108 108),Z4837,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u126 Z1544 126),(R Z5490 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2504,(R Z6130 u28 28),Z2504,Z2504⟩,⟨Z3594,(R (R Z7678 u44 44) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u84 Z902 84),Z5222,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1749 102),Z5588,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2735,Z6424,Z2735,Z2735⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4413,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1145 7),Z5334,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z5754,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R (R Z6879 u44 44) u108 108) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z456,Z4771,Z456,Z456⟩,⟨Z1391,Z5423,Z1391,Z1391⟩,⟨Z2336,Z5845,Z2336,Z2336⟩,⟨Z3424,(R (R Z7394 u44 44) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),Z4868,(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46)⟩,⟨(R u79 Z1585 79),Z5514,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u54 Z2561 54),Z6208,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3644,(R (R Z7783 u44 44) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R Z942 u20 20),Z5242,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1788,Z5616,Z1788,Z1788⟩,⟨(R u120 Z2914 120),Z6500,(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3866⟩⟩,⟨⟨⟨Z156,Z4495,Z156,Z156⟩,⟨Z1235,Z5354,Z1235,Z1235⟩,⟨(R u57 Z2099 57),Z5773,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3231,(R (R Z7031 u44 44) u108 108),Z3231,Z3231⟩⟩,⟨⟨(R Z491 u78 78),Z4792,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u84 Z1435 84),Z5444,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2404,Z5968,Z2404,Z2404⟩,⟨Z3456,(R Z7458 u16 16),Z3456,Z3456⟩⟩,⟨⟨(R (R Z810 u72 72) u78 78),Z4892,(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨Z1653,Z5545,Z1653,Z1653⟩,⟨Z2619,Z6276,Z2619,Z2619⟩,⟨Z3713,(R (R (R Z7838 u44 44) u108 108) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u84 Z1017 84),Z5271,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1825,Z5636,Z1825,Z1825⟩,⟨(R u121 Z2951 121),Z6572,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4043⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4615,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1282,Z5382,Z1282,Z1282⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5796,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3303 126),Z7084,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z535,Z4816,Z535,Z535⟩,⟨Z1476,Z5472,Z1476,Z1476⟩,⟨(R u79 Z2437 79),(R Z6044 u16 16),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3547,(R (R Z7518 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨Z864,Z5203,Z864,Z864⟩,⟨(R u65 Z1700 65),Z5565,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u116 116),(R Z6340 u16 16),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3762⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5293,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5667,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6638 u44 44) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4253⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4351,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1119,Z5320,Z1119,Z1119⟩,⟨(R (R u102 Z1973 102) u118 118),Z5692,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u121 Z3058 121),(R Z6785 u16 16),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4691,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),Z5406,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2238 u108 108),Z5826,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3357,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u14 Z609 14),Z4842,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1555,(R Z5495 u117 117),Z1555,Z1555⟩,⟨(R u57 Z2509 57),(R (R Z6154 u44 44) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,(R Z7696 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u84 Z906 84),Z5228,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1754,Z5592,Z1754,Z1754⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6448,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4431,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1182,Z5339,Z1182,Z1182⟩,⟨Z2048,Z5759,Z2048,Z2048⟩,⟨(R u126 Z3195 126),(R Z6937 u16 16),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z460,Z4776,Z460,Z460⟩,⟨(R u84 Z1422 84),(R Z5427 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2345,Z5852,Z2345,Z2345⟩,⟨Z3430,(R (R Z7409 u16 16) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z4872 u117 117),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1592,Z5519,Z1592,Z1592⟩,⟨(R u54 Z2573 54),(R Z6228 u116 116),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3651,Z7795,Z3651,Z3651⟩⟩,⟨⟨(R u84 Z952 84),Z5248,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1799,(R Z5621 u117 117),Z1799,Z1799⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6524,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,Z3881⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4571,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1245 57),Z5358,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2117 121),Z5778,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7064 u44 44) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z514 u15 15),Z4797,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1439,Z5448,Z1439,Z1439⟩,⟨Z2412,Z5984,Z2412,Z2412⟩,⟨Z3491,(R (R Z7466 u16 16) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z823 1),(R Z4899 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1657,Z5550,Z1657,Z1657⟩,⟨Z2632,(R Z6296 u16 16),Z2632,Z2632⟩,⟨Z3722,(R (R (R Z7849 u44 44) u108 108) u116 116),Z3722,Z3722⟩⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5276,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1834,Z5641,Z1834,Z1834⟩,⟨(R u121 Z2955 121),(R (R Z6588 u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4197⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4631,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5386 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2185 u108 108),Z5802,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3317,Z7107,Z3317,Z3317⟩⟩,⟨⟨Z548,(R Z4822 u117 117),Z548,Z548⟩,⟨Z1487,Z5476,Z1487,Z1487⟩,⟨(R u79 Z2446 79),Z6060,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3564,(R (R (R Z7562 u44 44) u108 108) u116 116),Z3564,Z3564⟩⟩,⟨⟨Z884,Z5208,Z884,Z884⟩,⟨Z1706,Z5570,Z1706,Z1706⟩,⟨Z2665,Z6352,Z2665,Z2665⟩,Z3784⟩,⟨⟨Z1077,Z5298,Z1077,Z1077⟩,⟨Z1888,Z5672,Z1888,Z1888⟩,⟨(R u57 Z3020 57),Z6656,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4281⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39108 ok39108)
