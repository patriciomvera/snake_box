import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s19388 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819754095341912116) (lf 57349) (lf 57349)) (node (lf 1548475) (lf 134699301306376) (lf 1548475) (lf 1548475)) (node (lf 13503516619794991923246) (lf 12348882970) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 12080463924)) (node (node (lf 2214797333) (lf 8043735279319965663286) (lf 2214797333) (lf 2214797333)) (node (lf 126458200129735) (lf 1130512368859136032) (lf 126458200129735) (lf 126458200129735)) (node (lf 2105565) (lf 1071965570347909190) (lf 2105565) (lf 2105565)) (lf 1008926169741606919)) (node (node (lf 125906229502117) (lf 8265042170506912530496) (lf 125906229502117) (lf 125906229502117)) (node (lf 52232641372183) (lf 1130525565549002822) (lf 52232641372183) (lf 52232641372183)) (lf 3227941) (lf 7527172385566955733016)) (node (node (lf 1581233) (lf 8412724216084984234060) (lf 1581233) (lf 1581233)) (node (lf 140202833862871) (lf 882780298319052808) (lf 140202833862871) (lf 140202833862871)) (lf 3424627) (lf 8486340038001930223660))) (node (node (node (lf 581639) (lf 7896161325630509187124) (lf 581639) (lf 581639)) (node (lf 105565935583414) (lf 1130511267736879112) (lf 105565935583414) (lf 105565935583414)) (node (lf 2023651) (lf 101166210170918) (lf 2023651) (lf 2023651)) (lf 139650191573046)) (node (node (lf 50031738707987) (lf 1008906379203444790) (lf 50031738707987) (lf 50031738707987)) (node (lf 110514207752328) (lf 1130512369261789222) (lf 110514207752328) (lf 110514207752328)) (lf 17249067257) (lf 136354877866086)) (node (node (lf 12416508041) (lf 9371927879724791709760) (lf 12416508041) (lf 12416508041)) (node (lf 6510272585) (lf 747672307484426248) (lf 6510272585) (lf 6510272585)) (lf 3375413) (lf 8043735262827291246616)) (node (node (lf 9002857885867424759956) (lf 8412724220483030745172) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15504023779) (lf 8781505937789120135176) (lf 15504023779) (lf 15504023779)) (lf 16643981319) (lf 7896107278036934131756))) (node (node (node (lf 2214731785) (lf 7379535399074901999670) (lf 2214731785) (lf 2214731785)) (node (lf 141300197695649) (lf 138003608223756) (lf 141300197695649) (lf 141300197695649)) (node (lf 8121147495) (lf 8781541983078813581350) (lf 8121147495) (lf 8121147495)) (lf 119859653066816)) (node (node (lf 6375612447) (lf 7822320309438543102010) (lf 6375612447) (lf 6375612447)) (node (lf 7449731143) (lf 138001058758704) (lf 7449731143) (lf 7449731143)) (lf 3318163) (lf 9371720692151699734552)) (node (node (lf 10994736881380318609451) (lf 7896161336625625464904) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 12691900407449786155080) (lf 675614717875765256) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 3522881) (lf 8486511163792654336024)) (node (node (lf 9076626847213796245654) (lf 9371927891819419615318) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 61029808136231) (lf 6979665932) (lf 61029808136231) (lf 61029808136231)) (lf 10201415704) (lf 8265096202707324796972))) (node (node (node (lf 1237015) (lf 864791191127326774) (lf 1237015) (lf 1237015)) (node (lf 125908377215173) (lf 1130534358420930582) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577650871) (lf 891813893100847152) (lf 16577650871) (lf 16577650871)) (lf 139651667968076)) (node (node (lf 123708011454617) (lf 8265123232001670463546) (lf 123708011454617) (lf 123708011454617)) (node (lf 1744981) (lf 16443179112) (lf 1744981) (lf 1744981)) (lf 3326223) (lf 9371765728147973521432)) (node (node (lf 7449485359) (lf 1026930673317609544) (lf 7449485359) (lf 7449485359)) (node (lf 1843421) (lf 7010501413119470108680) (lf 1843421) (lf 1843421)) (lf 3211615) (lf 6863008545114027376684)) (node (node (lf 16711688377) (lf 9371972930014716657754) (lf 16711688377) (lf 16711688377)) (node (lf 7449960523) (lf 7010510428015306260502) (lf 7449960523) (lf 7449960523)) (lf 123156845821996) (lf 9150566939844758159404)))) (node (node (node (node (lf 286727) (lf 8265006135112823734324) (lf 286727) (lf 286727)) (node (lf 12685058221) (lf 1130485978969063432) (lf 12685058221) (lf 12685058221)) (node (lf 1958065) (lf 101165808025632) (lf 1958065) (lf 1958065)) (lf 102266795671606)) (node (node (lf 84122774184073) (lf 954863183674900534) (lf 84122774184073) (lf 84122774184073)) (node (lf 57729259987013) (lf 134700912672800) (lf 57729259987013) (lf 57729259987013)) (lf 1810621) (lf 14630600794)) (node (node (lf 56628540203047) (lf 918839884214009920) (lf 56628540203047) (lf 56628540203047)) (node (lf 122609976533143) (lf 1130534361642156102) (lf 122609976533143) (lf 122609976533143)) (lf 3260711) (lf 8412616101106624823320)) (node (node (lf 3959840803) (lf 9371954907919625748556) (lf 3959840803) (lf 3959840803)) (node (lf 139653010940118) (lf 828759097586614280) (lf 139653010940118) (lf 139653010940118)) (lf 3424633) (lf 7379562415175108132908))) (node (node (node (lf 9740205138888510980100) (lf 9150539922645040398388) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 139650796044470) (lf 1103503963624030216) (lf 139650796044470) (lf 139650796044470)) (node (lf 2056403) (lf 999890383049932838) (lf 2056403) (lf 2056403)) (lf 116560715481146)) (node (node (lf 10404369013426501148690) (lf 9371972910223507357750) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12175256455500821782594) (lf 137999850209318) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 2105593) (lf 139654620758136)) (node (node (lf 12416589961) (lf 9371954901322555981888) (lf 12416589961) (lf 12416589961)) (node (lf 5839069209) (lf 855758700151930888) (lf 5839069209) (lf 5839069209)) (lf 3359031) (lf 954846691000483864)) (node (node (lf 34638307581975) (lf 8486529211176512684116) (lf 34638307581975) (lf 34638307581975)) (node (lf 7047258149) (lf 891787497976676360) (lf 7047258149) (lf 7047258149)) (lf 102264782405656) (lf 900814490588217388))) (node (node (node (lf 1812111379) (lf 8264979114614571089974) (lf 1812111379) (lf 1812111379)) (node (lf 9445602264933595480224) (lf 1103490770289606676) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8523800631) (lf 101166881308714) (lf 8523800631) (lf 8523800631)) (lf 136352327729216)) (node (node (lf 4228112407) (lf 9371846811632964010042) (lf 4228112407) (lf 4228112407)) (node (lf 1843405) (lf 138000521052208) (lf 1843405) (lf 1843405)) (lf 3211529) (lf 8264952076524132401176)) (node (node (lf 26941055131661) (lf 9150539933640156676168) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232909840411) (lf 792708304429334536) (lf 52232909840411) (lf 52232909840411)) (lf 3227975) (lf 8486529178191163850776)) (node (node (lf 101717107974297) (lf 9150593984532266614870) (lf 101717107974297) (lf 101717107974297)) (node (lf 131407143297191) (lf 104465953177612) (lf 131407143297191) (lf 131407143297191)) (lf 100067101294636) (lf 9150539918246993887276))) (node (node (node (lf 84023517546408279781031942) (lf 7896107283534492270646) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125358017413317) (lf 16844668954) (lf 125358017413317) (lf 125358017413317)) (node (lf 140754200477940) (lf 999903583229689918) (lf 140754200477940) (lf 140754200477940)) (lf 1026937269984591879)) (node (node (lf 2886000675) (lf 9371927876426256826426) (lf 2886000675) (lf 2886000675)) (node (lf 1098999269653364932) (lf 1130511271360757822) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3227927) (lf 7896044216647034552344)) (node (node (lf 4228243495) (lf 9372062992111659581512) (lf 4228243495) (lf 4228243495)) (node (lf 1826911) (lf 747672307753074696) (lf 1826911) (lf 1826911)) (lf 3514795) (lf 7896026213243641315372)) (node (node (lf 1531963) (lf 9372063002007264231514) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 855785094336987158) (lf 876645) (lf 876645)) (lf 11543593004) (lf 9150593961442522431532)))) (node (node (node (node (lf 9518817198302440767492) (lf 8265042163909842763828) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 35738356244535) (lf 1130493675550572552) (lf 35738356244535) (lf 35738356244535)) (node (lf 811059) (lf 101166075953188) (lf 811059) (lf 811059)) (lf 116560447045686)) (node (node (lf 88520954912905) (lf 8412679167994082541622) (lf 88520954912905) (lf 88520954912905)) (node (lf 57729259986953) (lf 1130507971080994852) (lf 57729259986953) (lf 57729259986953)) (lf 1720444884563640414) (lf 126458870415456)) (node (node (lf 88859811120685952352403462) (lf 954868681233039424) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1108007568553951382) (lf 134705073422430) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3244331) (lf 7822338305145354944536)) (node (node (lf 12550856883) (lf 1117004865827848268) (lf 12550856883) (lf 12550856883)) (node (lf 15101321377) (lf 855785093397463048) (lf 15101321377) (lf 15101321377)) (lf 3187075) (lf 8043645201829859950636))) (node (node (node (lf 1207006484530069517) (lf 8412697181293080428596) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 175926223028256) (lf 1130534357481406472) (lf 175926223028256) (lf 175926223028256)) (node (lf 1728691) (lf 101166210678822) (lf 1728691) (lf 1728691)) (lf 126456320278586)) (node (node (lf 14765260948) (lf 7527136375461634375738) (lf 14765260948) (lf 14765260948)) (node (lf 42336231399437) (lf 16845832234) (lf 42336231399437) (lf 42336231399437)) (lf 2105537) (lf 7822194189957278826520)) (node (node (lf 101166882275464) (lf 1035933474525855808) (lf 101166882275464) (lf 101166882275464)) (node (lf 6510256153) (lf 675614712641273864) (lf 6510256153) (lf 6510256153)) (lf 3522871) (lf 8412679151501408124952)) (node (node (lf 11437512780695877238806) (lf 1035944469642133588) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 134155788370084) (lf 81370839941132) (lf 134155788370084) (lf 134155788370084)) (lf 116558433779736) (lf 8043699245025388494892))) (node (node (node (lf 46732801122323) (lf 9371783759039157452854) (lf 46732801122323) (lf 46732801122323)) (node (lf 1613893) (lf 137998775959574) (lf 1613893) (lf 1613893)) (node (lf 16712130791) (lf 108863999754282) (lf 16712130791) (lf 16712130791)) (lf 126457259802696)) (node (node (lf 53330676293657) (lf 9371864826031473524794) (lf 53330676293657) (lf 53330676293657)) (node (lf 5839167571) (lf 138000521297968) (lf 5839167571) (lf 5839167571)) (lf 3178765) (lf 7084369463003828371480)) (node (node (lf 103365905588388) (lf 8486466154184659615816) (lf 103365905588388) (lf 103365905588388)) (node (lf 137453719216338) (lf 74771756957704) (lf 137453719216338) (lf 137453719216338)) (lf 3195211) (lf 6715425585324827770924)) (node (node (lf 12416639129) (lf 9150611998930776129622) (lf 12416639129) (lf 12416639129)) (node (lf 1108012517094375590) (lf 104460584468492) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 109962706092076) (lf 8412679162496524402732))) (node (node (node (lf 117659959230615) (lf 9150485880549023481910) (lf 117659959230615) (lf 117659959230615)) (node (lf 56630687899719) (lf 138001997414426) (lf 56630687899719) (lf 56630687899719)) (node (lf 140754200461496) (lf 12348883018) (lf 140754200461496) (lf 140754200461496)) (lf 136353669906516)) (node (node (lf 29140078338053) (lf 9371954898024021098554) (lf 29140078338053) (lf 29140078338053)) (node (lf 1098999269653250196) (lf 1130525565012131902) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3195163) (lf 9371783742546483036184)) (node (node (lf 35737416622125) (lf 954875278302806092) (lf 35737416622125) (lf 35737416622125)) (node (lf 69825498701903) (lf 7231871349203642138632) (lf 69825498701903) (lf 69825498701903)) (lf 3539303) (lf 819749697295401004)) (node (node (lf 1414164371814563866) (lf 9371972933313251541088) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 827437) (lf 855766399552307222) (lf 827437) (lf 827437)) (lf 102266661453876) (lf 9150611975841031946284)))) (node (node (node (node (lf 2483200005) (lf 8043699249423435006004) (lf 2483200005) (lf 2483200005)) (node (lf 106115691405495) (lf 134702523547656) (lf 106115691405495) (lf 106115691405495)) (node (lf 2007267) (lf 7010555471708161441828) (lf 2007267) (lf 2007267)) (lf 125356540198966)) (node (node (lf 6789122479188201341064) (lf 8412697182392592056374) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7047028745) (lf 138001058676774) (lf 7047028745) (lf 7047028745)) (lf 140203773386943) (lf 126459138850916)) (node (node (lf 12416508069) (lf 8412679173491640680512) (lf 12416508069) (lf 12416508069)) (node (lf 6510272597) (lf 138004682096744) (lf 6510272597) (lf 6510272597)) (lf 3178801) (lf 8412634115505134338072)) (node (node (lf 169328347856916) (lf 963886875604074580) (lf 169328347856916) (lf 169328347856916)) (node (lf 1859683) (lf 7305766411889671651336) (lf 1859683) (lf 1859683)) (lf 3383707) (lf 864785693569187884))) (node (node (node (lf 9961593105864873607174) (lf 8486529193584326639668) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 106115691389089) (lf 138000520839180) (lf 106115691389089) (lf 106115691389089)) (node (lf 2007253) (lf 8191210143922015158310) (lf 2007253) (lf 2007253)) (lf 109964048269376)) (node (node (lf 120958896832660) (lf 8412580091001303466042) (lf 120958896832660) (lf 120958896832660)) (node (lf 5302214727) (lf 138003608223786) (lf 5302214727) (lf 5302214727)) (lf 3219847) (lf 8412490000317058220056)) (node (node (lf 58827831894059) (lf 7896125307828606435400) (lf 58827831894059) (lf 58827831894059)) (node (lf 8120967241) (lf 7231799291609604079624) (lf 8120967241) (lf 8120967241)) (lf 3350935) (lf 8412697165899917639704)) (node (node (lf 105015642841255) (lf 9372062998708729348180) (lf 105015642841255) (lf 105015642841255)) (node (lf 61029942616135) (lf 855775192826560524) (lf 61029942616135) (lf 61029942616135)) (lf 123155503644696) (lf 918828889097732140))) (node (node (node (lf 14295441557) (lf 8043645207327418089526) (lf 14295441557) (lf 14295441557)) (node (lf 55531042086981) (lf 1103489670912180246) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114783959) (lf 104458571202602) (lf 17114783959) (lf 17114783959)) (lf 116561923440716)) (node (node (lf 87046201075363972919787536) (lf 9371900854828492554298) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5839151171) (lf 138001864130628) (lf 5839151171) (lf 5839151171)) (lf 3211535) (lf 7896026202248525037592)) (node (node (lf 103365905588388) (lf 8412724213885960978504) (lf 103365905588388) (lf 103365905588388)) (node (lf 14832853197) (lf 720650714149552136) (lf 14832853197) (lf 14832853197)) (lf 3490133) (lf 8264952087519248678956)) (node (node (lf 136902151184565) (lf 8412724223781565628506) (lf 136902151184565) (lf 136902151184565)) (node (lf 57731273498697) (lf 855766396733440022) (lf 57731273498697) (lf 57731273498697)) (lf 963864884028997639) (lf 9371909854331165917228))) (node (node (node (lf 1677910037) (lf 8412634131997808754742) (lf 1677910037) (lf 1677910037)) (node (lf 98531217821735768159698950) (lf 1130494776672829472) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2105595) (lf 999903577860980798) (lf 2105595) (lf 2105595)) (lf 126458199326806)) (node (node (lf 10773348923200854310916) (lf 1144016568390074426) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6376054855) (lf 1103490773510832196) (lf 6376054855) (lf 6376054855)) (lf 3326235) (lf 8265006119719660945432)) (node (node (lf 1369129474381430800) (lf 963882477557563468) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 105784551419033653416149022) (lf 8781397851398063046664) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3342703) (lf 7822257251347178405932)) (node (node (lf 137451705688242) (lf 9371981942711529554020) (lf 137451705688242) (lf 137451705688242)) (node (lf 69826438324303) (lf 999890383049900058) (lf 69826438324303) (lf 69826438324303)) (lf 116560312827956) (lf 1144008871808679980))))) (node (node (node (node (node (lf 155653) (lf 7084387492795500675124) (lf 155653) (lf 155653)) (node (lf 12953559221) (lf 137997836189704) (lf 12953559221) (lf 12953559221)) (node (lf 13503584176538449985582) (lf 891817184522125338) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 136351522422836)) (node (node (lf 1677893641) (lf 8265096208204882935862) (lf 1677893641) (lf 1677893641)) (node (lf 126458200129735) (lf 137999447310368) (lf 126458200129735) (lf 126458200129735)) (node (lf 2105533) (lf 130849266532426) (lf 2105533) (lf 2105533)) (lf 123159932829786)) (node (node (lf 125356406571173) (lf 8412616123096857378880) (lf 125356406571173) (lf 125356406571173)) (node (lf 103367511432038389123694614) (lf 134703462809670) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3162407) (lf 7822320290746845429784)) (node (node (lf 3691421747) (lf 8486511192379956658252) (lf 3691421747) (lf 3691421747)) (node (lf 140202699612375) (lf 891787497708011528) (lf 140202699612375) (lf 140202699612375)) (lf 3252619) (lf 837764095804915756))) (node (node (node (lf 1122313) (lf 8265096207105371308084) (lf 1122313) (lf 1122313)) (node (lf 1144019871287689398) (lf 1103490769484300296) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 2023635) (lf 855775192826593318) (lf 2023635) (lf 2023635)) (lf 105565599039546)) (node (node (lf 1270046982769172498) (lf 9150593966940080570422) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 58829979623499) (lf 137999849963558) (lf 58829979623499) (lf 58829979623499)) (lf 2105599) (lf 139653412798566)) (node (node (lf 12416589989) (lf 8412724209487914467392) (lf 12416589989) (lf 12416589989)) (node (lf 8120967255) (lf 74769609359368) (lf 8120967255) (lf 8120967255)) (lf 3391797) (lf 8265096191712208519192)) (node (node (lf 9002857884217955877012) (lf 1008922871877861460) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1876069) (lf 7305793433487435923464) (lf 1876069) (lf 1876069)) (lf 94568200896536) (lf 8265042159511796252716))) (node (node (node (lf 3288473609) (lf 7527109351664846848054) (lf 3288473609) (lf 3288473609)) (node (lf 141300197630113) (lf 16442523660) (lf 141300197630113) (lf 141300197630113)) (node (lf 8121147447) (lf 91266445033510) (lf 8121147447) (lf 8121147447)) (lf 123158187999296)) (node (node (lf 2080595991) (lf 7896107285733515526202) (lf 2080595991) (lf 2080595991)) (node (lf 7449862223) (lf 1130507971886301232) (lf 7449862223) (lf 7449862223)) (lf 3449251) (lf 7379508360984463310872)) (node (node (lf 10994736881380318601250) (lf 8265096218100487585864) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12691900401952093700120) (lf 8781325793804024987656) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 3547567) (lf 1008889886529028120)) (node (node (lf 9076653868811560468630) (lf 8412724221582542372950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 108203214782563847118798886) (lf 101166881308684) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 136349643374616) (lf 8412670155297269645356))) (node (node (node (lf 47832447000599) (lf 9150449851752004452406) (lf 47832447000599) (lf 47832447000599)) (node (lf 125908377247941) (lf 137999446966298) (lf 125908377247941) (lf 125908377247941)) (node (lf 9372063017957162926262) (lf 101166881767472) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 117661971955796)) (node (node (lf 123158188531864) (lf 8412697184591615311930) (lf 123158188531864) (lf 123158188531864)) (node (lf 5704933397) (lf 16845832296) (lf 5704933397) (lf 5704933397)) (lf 3195157) (lf 7084387477402337886232)) (node (node (lf 3154468903) (lf 9150611991234194735176) (lf 3154468903) (lf 3154468903)) (node (lf 14832804045) (lf 7305649318299359805448) (lf 14832804045) (lf 14832804045)) (lf 3244383) (lf 7379517379178834346028)) (node (node (lf 136902151184537) (lf 1035947768177016922) (lf 136902151184537) (lf 136902151184537)) (node (lf 7181262891) (lf 8781397859094644441110) (lf 7181262891) (lf 7181262891)) (lf 1026915279751708679) (lf 9371927868729675431980)))) (node (node (node (node (lf 286739) (lf 864790091615698996) (lf 286739) (lf 286739)) (node (lf 1548469) (lf 137997836304392) (lf 1548469) (lf 1548469)) (node (lf 2105521) (lf 7305766425083811184672) (lf 2105521) (lf 2105521)) (lf 105565330604086)) (node (node (lf 101715094462613) (lf 9150539923744552026166) (lf 101715094462613) (lf 101715094462613)) (node (lf 40136939708425) (lf 1130534359092019232) (lf 40136939708425) (lf 40136939708425)) (lf 1153058959936684220) (lf 136354072559706)) (node (node (lf 10846928735012479320070) (lf 9371864829330008408128) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 135804653068439) (lf 138003608223818) (lf 135804653068439) (lf 135804653068439)) (lf 3309863) (lf 900803495471939608)) (node (node (lf 3959840787) (lf 1026932872340865100) (lf 3959840787) (lf 3959840787)) (node (lf 139652943790294) (lf 7010555456314998652936) (lf 139652943790294) (lf 139652943790294)) (lf 3449251) (lf 7527136367765052981292))) (node (node (node (lf 13490135177) (lf 8265105214304626065460) (lf 13490135177) (lf 13490135177)) (node (lf 1581121) (lf 1130525561388253192) (lf 1581121) (lf 1581121)) (node (lf 2056371) (lf 1071947978161602598) (lf 2056371) (lf 2056371)) (lf 117660227125306)) (node (node (lf 12684894357) (lf 1144014369366818870) (lf 12684894357) (lf 12684894357)) (node (lf 12175328513094859710530) (lf 1103512761730449446) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 17249018081) (lf 6862963498122637312024)) (node (node (lf 101166882275492) (lf 8486529200181396406336) (lf 101166882275492) (lf 101166882275492)) (node (lf 8120885273) (lf 891787497707765768) (lf 8120885273) (lf 8120885273)) (lf 3408183) (lf 9150539907251877609496)) (node (node (lf 11437260579116744491030) (lf 1026937270387376212) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 57731139018789) (lf 8191246156226359771144) (lf 57731139018789) (lf 57731139018789)) (lf 105563317338136) (lf 9150485875051465343020))) (node (node (node (lf 1812127763) (lf 8412553067204515938358) (lf 1812127763) (lf 1812127763)) (node (lf 9445602263833815416992) (lf 137998775828502) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7986798647) (lf 855780690384781354) (lf 7986798647) (lf 7986798647)) (lf 139650862661696)) (node (node (lf 6375596055) (lf 8043699252721969889338) (lf 6375596055) (lf 6375596055)) (node (lf 1843401) (lf 1103503966308384816) (lf 1843401) (lf 1843401)) (lf 3227913) (lf 8412526029114077249560)) (node (node (lf 24741897609229) (lf 9371900862525073948744) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610379350227) (lf 855758700152045576) (lf 122610379350227) (lf 122610379350227)) (lf 3260743) (lf 1026904285038542872)) (node (node (lf 12953526455) (lf 9371954913417183887446) (lf 12953526455) (lf 12953526455)) (node (lf 1108016365720846534) (lf 108863999754252) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 837764092583575559) (lf 9371900847131911159852))) (node (node (node (lf 118209782161559) (lf 8265042165009354391606) (lf 118209782161559) (lf 118209782161559)) (node (lf 125358554284229) (lf 138000520839194) (lf 125358554284229) (lf 125358554284229)) (node (lf 1153058410315284664) (lf 104465953521726) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 125358553464916)) (node (node (lf 3422871587) (lf 8412724206189379584058) (lf 3422871587) (lf 3422871587)) (node (lf 1098999269653364884) (lf 1130512370872401982) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3277079) (lf 8264979098121896673304)) (node (node (lf 7449468967) (lf 7896161338824648720460) (lf 7449468967) (lf 7449468967)) (node (lf 53332690034775) (lf 6494001586253917896712) (lf 53332690034775) (lf 53332690034775)) (lf 3359079) (lf 8043600165833586163756)) (node (node (lf 34638576050203) (lf 8486529217773582450784) (lf 34638576050203) (lf 34638576050203)) (node (lf 876621) (lf 101165136936982) (lf 876621) (lf 876621)) (lf 136350985551916) (lf 9371954890327439704108)))) (node (node (node (node (lf 872488965) (lf 8412616116499787612212) (lf 872488965) (lf 872488965)) (node (lf 69823350956091) (lf 1130494775062216712) (lf 69823350956091) (lf 69823350956091)) (node (lf 1666396739890462770) (lf 855774093314965540) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 117659958689846)) (node (node (lf 101715631349909) (lf 963870382929657910) (lf 101715631349909) (lf 101715631349909)) (node (lf 7047028805) (lf 134701181108260) (lf 7047028805) (lf 7047028805)) (lf 1720444884563640382) (lf 15033253984)) (node (node (lf 15503646887) (lf 9150539929242110165056) (lf 15503646887) (lf 15503646887)) (node (lf 1108003719927611542) (lf 138003608305758) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260715) (lf 7896125281440327368728)) (node (node (lf 102266796671155) (lf 1144026463994724428) (lf 102266796671155) (lf 102266796671155)) (node (lf 15101304993) (lf 891813890416492552) (lf 15101304993) (lf 15101304993)) (lf 3219847) (lf 8265006130714777223212))) (node (node (node (lf 139271) (lf 8412724202890844700724) (lf 139271) (lf 139271)) (node (lf 175926222913568) (lf 16844537868) (lf 175926222913568) (lf 175926222913568)) (node (lf 9224480056518695862450) (lf 1071957877524906022) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 12483117114)) (node (node (lf 120958896832660) (lf 7896071256936496496698) (lf 120958896832660) (lf 120958896832660)) (node (lf 5167996941) (lf 138001460477994) (lf 5167996941) (lf 5167996941)) (lf 17248821441) (lf 7895981166252251250712)) (node (node (lf 32438747504683) (lf 9371981922920320254016) (lf 32438747504683) (lf 32438747504683)) (node (lf 8120868937) (lf 6124994647185017716744) (lf 8120868937) (lf 8120868937)) (lf 3359035) (lf 963853890255241240)) (node (node (lf 11437512784544503480342) (lf 9371981933915436531796) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1099004218327990436) (lf 101166075904012) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 117657945423896) (lf 8265060173910305767468))) (node (node (node (lf 46732801155093) (lf 7379562420672666271798) (lf 46732801155093) (lf 46732801155093)) (node (lf 46734412161093) (lf 138001058545686) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712130775) (lf 12348637226) (lf 16712130775) (lf 16712130775)) (lf 13422641224)) (node (node (lf 53330676293649) (lf 7896161328929044070458) (lf 53330676293649) (lf 53330676293649)) (node (lf 6107603027) (lf 1130534360165761072) (lf 6107603027) (lf 6107603027)) (lf 3195149) (lf 7379517368183718068248)) (node (node (lf 11812577444) (lf 963880278534307912) (lf 11812577444) (lf 11812577444)) (node (lf 137453853434066) (lf 999873890375385096) (lf 137453853434066) (lf 137453853434066)) (lf 3244363) (lf 7527082324569524437036)) (node (node (lf 16711622839) (lf 9371972927815693402198) (lf 16711622839) (lf 16711622839)) (node (lf 1108016365720617126) (lf 675621310784782356) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 112161729380396) (lf 8486466138791496826924))) (node (node (node (lf 14362787991) (lf 9371846809433940754486) (lf 14362787991) (lf 14362787991)) (node (lf 98530627489893313900199942) (lf 16844931098) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2089211) (lf 130854232637544) (lf 2089211) (lf 2089211)) (lf 119861129461846)) (node (node (lf 55528894341157) (lf 1026922976736215098) (lf 55528894341157) (lf 55528894341157)) (node (lf 1761367) (lf 134702925938750) (lf 1761367) (lf 1761367)) (lf 3244315) (lf 7379562404179991855128)) (node (node (lf 35737416605713) (lf 9150539935839179931724) (lf 35737416605713) (lf 35737416605713)) (node (lf 69825498701855) (lf 7305658325498614562824) (lf 69825498701855) (lf 69825498701855)) (lf 3342697) (lf 9371765739143089799212)) (node (node (lf 1126004373065261234) (lf 9371981940512506298464) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 630829) (lf 891795196571336726) (lf 630829) (lf 630829)) (lf 105565196386356) (lf 1035922479409578028)))) (node (node (node (node (lf 73735) (lf 8265060178308352278580) (lf 73735) (lf 73735)) (node (lf 140200686117051) (lf 138001058430984) (lf 140200686117051) (lf 140200686117051)) (node (lf 2007251) (lf 792723701350400036) (lf 2007251) (lf 2007251)) (lf 126456051843126)) (node (node (lf 828746454143238280) (lf 981884781439172662) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13490512069) (lf 1130507971215212582) (lf 13490512069) (lf 13490512069)) (lf 9445881521099734106334) (lf 15301689444)) (node (node (lf 11208532105) (lf 9371909865326282195008) (lf 11208532105) (lf 11208532105)) (node (lf 5839167561) (lf 675614712372756488) (lf 5839167561) (lf 5839167561)) (lf 3211569) (lf 918817893981454360)) (node (node (lf 169328347742228) (lf 9150548947436481200212) (lf 169328347742228) (lf 169328347742228)) (node (lf 6913040483) (lf 855758700957646856) (lf 6913040483) (lf 6913040483)) (lf 3408255) (lf 9150449846254446313516))) (node (node (node (lf 1140957193) (lf 1026919678201331764) (lf 1140957193) (lf 1140957193)) (node (lf 106115691323553) (lf 138001460477964) (lf 106115691323553) (lf 106115691323553)) (node (lf 2007221) (lf 8781505954281794551846) (lf 2007221) (lf 2007221)) (lf 112163071557696)) (node (node (lf 2214846491) (lf 8486367067296275890234) (lf 2214846491) (lf 2214846491)) (node (lf 6375989323) (lf 16442523690) (lf 6375989323) (lf 6375989323)) (lf 3227907) (lf 8486276976612030644248)) (node (node (lf 58827831861283) (lf 8412634141893413404744) (lf 58827831861283) (lf 58827831861283)) (node (lf 6510157849) (lf 7305586267904576503816) (lf 6510157849) (lf 6510157849)) (lf 3375425) (lf 8486484142194890063896)) (node (node (lf 105015642841239) (lf 8265123247394833252438) (lf 105015642841239) (lf 105015642841239)) (node (lf 61029942616103) (lf 1071947978161569804) (lf 61029942616103) (lf 61029942616103)) (lf 1026904284635267079) (lf 9150503889449974857772))) (node (node (node (lf 117110136316053) (lf 8265006136212335362102) (lf 117110136316053) (lf 117110136316053)) (node (lf 46734412128261) (lf 137998776221718) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114783927) (lf 104460584468522) (lf 17114783927) (lf 17114783927)) (lf 117661435084876)) (node (node (lf 12953329817) (lf 8265105217603160948794) (lf 12953329817) (lf 12953329817)) (node (lf 14430150867) (lf 134703463465030) (lf 14430150867) (lf 14430150867)) (lf 3244303) (lf 8264961083723387158552)) (node (node (lf 3288719403) (lf 1008916274808094792) (lf 3288719403) (lf 3288719403)) (node (lf 1810651) (lf 6125057697579801018376) (lf 1810651) (lf 1810651)) (lf 3408215) (lf 8412526040109193527340)) (node (node (lf 12416622745) (lf 9371954915616207143002) (lf 12416622745) (lf 12416622745)) (node (lf 66527500755017) (lf 999881586956779542) (lf 66527500755017) (lf 66527500755017)) (lf 117659287601196) (lf 8265123224305089069100))) (node (node (node (lf 18143619768329) (lf 918834386655871030) (lf 18143619768329) (lf 18143619768329)) (node (lf 127008023060679) (lf 137999447048224) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056413) (lf 8781650082664010203198) (lf 2056413) (lf 2056413)) (lf 14362165334)) (node (node (lf 12148121765) (lf 9372062984415078187066) (lf 12148121765) (lf 12148121765)) (node (lf 6376054807) (lf 1103503967650562116) (lf 6376054807) (lf 6376054807)) (lf 3178785) (lf 8412580072309605793816)) (node (node (lf 12953460909) (lf 9150548943038434689100) (lf 12953460909) (lf 12953460909)) (node (lf 105785658228184424664121374) (lf 792708304429465608) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3482023) (lf 8043618180232095678508)) (node (node (lf 12953559227) (lf 1117018059967381604) (lf 12953559227) (lf 12953559227)) (node (lf 69826438324271) (lf 1071947978161569818) (lf 69826438324271) (lf 69826438324271)) (lf 117659824472116) (lf 9372062976718496792620))))) (node (node (node (node (node (lf 286725) (lf 7379535397975390371892) (lf 286725) (lf 286725)) (node (lf 12953559213) (lf 1103463281693196296) (lf 12953559213) (lf 12953559213)) (node (lf 17114718439) (lf 999903577189629978) (lf 17114718439) (lf 17114718439)) (lf 139650057355316)) (node (node (lf 2214797321) (lf 8412670160794827784246) (lf 2214797321) (lf 2214797321)) (node (lf 15436792007) (lf 1103503965234642976) (lf 15436792007) (lf 15436792007)) (lf 2007261) (lf 125358956118106)) (node (node (lf 1368103) (lf 9150485886046581620800) (lf 1368103) (lf 1368103)) (node (lf 122609976631495) (lf 138001997692998) (lf 122609976631495) (lf 122609976631495)) (lf 3211559) (lf 7896107267041817853976)) (node (node (lf 3959857203) (lf 1008918473831350348) (lf 3959857203) (lf 3959857203)) (node (lf 123160269373654) (lf 74771757088776) (lf 123160269373654) (lf 123160269373654)) (lf 3375481) (lf 9150422824656682041388))) (node (node (node (lf 9739988966106397196292) (lf 8412670159695316156468) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 139650863194298) (lf 1130512367248523272) (lf 139650863194298) (lf 139650863194298)) (node (lf 2023603) (lf 891803990382428198) (lf 2023603) (lf 2023603)) (lf 109963645616186)) (node (node (lf 1270064574955216914) (lf 9371954895824997842998) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 58829979639883) (lf 1130525563401519142) (lf 58829979639883) (lf 58829979639883)) (lf 17249067233) (lf 16643981418)) (node (node (lf 11879620745) (lf 8486511185782886891584) (lf 11879620745) (lf 11879620745)) (node (lf 6510272537) (lf 792708304429219848) (lf 6510272537) (lf 6510272537)) (lf 3424565) (lf 8412670144302153367576)) (node (node (lf 9002857885867424645268) (lf 9150593983432754987092) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6778806309) (lf 882780298721918984) (lf 6778806309) (lf 6778806309)) (lf 98966247473176) (lf 8412616112101741101100))) (node (node (node (lf 3288604689) (lf 7896044233139708969014) (lf 3288604689) (lf 3288604689)) (node (lf 9445602264933595545776) (lf 1103472078591655956) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8523800679) (lf 1071947978161864742) (lf 8523800679) (lf 8523800679)) (lf 126456722931776)) (node (node (lf 4228112411) (lf 8265042167208377647162) (lf 4228112411) (lf 4228112411)) (node (lf 15101173961) (lf 1103489672657010736) (lf 15101173961) (lf 15101173961)) (lf 3547567) (lf 7822230218754297856024)) (node (node (lf 1417261) (lf 8412670170690432434248) (lf 1417261) (lf 1417261)) (node (lf 1794139) (lf 747672307484540936) (lf 1794139) (lf 1794139)) (lf 3162439) (lf 9150593950447406153752)) (node (node (lf 106115288719541) (lf 8486511197877514797142) (lf 106115288719541) (lf 106115288719541)) (node (lf 108203214755541699262988326) (lf 855780690384781324) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 139648178307096) (lf 8486457131592242069548))) (node (node (node (lf 84022336846697872777953286) (lf 7527172402059630149686) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1026937276964864197) (lf 137999715434522) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 2039929) (lf 891817192172601406) (lf 2039929) (lf 2039929)) (lf 119860995244116)) (node (node (lf 2617548835) (lf 8486484160886587736122) (lf 2617548835) (lf 2617548835)) (node (lf 1531270608053633044) (lf 138004682702958) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162391) (lf 7527109335172172431384)) (node (node (lf 4228243499) (lf 1035937872572366920) (lf 4228243499) (lf 4228243499)) (node (lf 1810645) (lf 738665110645800968) (lf 1810645) (lf 1810645)) (lf 3277151) (lf 7527091331768779194412)) (node (node (lf 16711622809) (lf 1117012562409242714) (lf 16711622809) (lf 16711622809)) (node (lf 61030076604459) (lf 82468338483222) (lf 61030076604459) (lf 61030076604459)) (lf 125355869110316) (lf 8412724198492798189612)))) (node (node (node (node (lf 548883) (lf 7822320306140008218676) (lf 548883) (lf 548883)) (node (lf 1548461) (lf 1103469878763061256) (lf 1548461) (lf 1548461)) (node (lf 17181819056) (lf 855771897110446112) (lf 17181819056) (lf 17181819056)) (lf 109963377180726)) (node (node (lf 88520954929289) (lf 8043744286519220420662) (lf 88520954929289) (lf 88520954929289)) (node (lf 7047028807) (lf 137999715483684) (lf 7047028807) (lf 7047028807)) (lf 2089087) (lf 139652607492186)) (node (node (lf 10847144907794593103878) (lf 8265096213702441074752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1108007568553951430) (lf 16845176906) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3326247) (lf 9150485864056349065240)) (node (node (lf 12282405043) (lf 1035940071595622476) (lf 12282405043) (lf 12282405043)) (node (lf 1843297) (lf 7305703361494888349704) (lf 1843297) (lf 1843297)) (lf 3473785) (lf 7822284272944942678060))) (node (node (node (lf 13423018121) (lf 8412679166894570913844) (lf 13423018121) (lf 13423018121)) (node (lf 35738356162593) (lf 134699302060040) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859795) (lf 855785095410728998) (lf 1859795) (lf 1859795)) (lf 119859250413626)) (node (node (lf 14832378005) (lf 9372062982216054931510) (lf 14832378005) (lf 14832378005)) (node (lf 12175328519692063694914) (lf 1130534359494672422) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 17249018049) (lf 7379472332187444281368)) (node (node (lf 96768164659336) (lf 1026926275271098432) (lf 96768164659336) (lf 96768164659336)) (node (lf 6510256201) (lf 74771756843016) (lf 6510256201) (lf 6510256201)) (lf 3424567) (lf 9371900836136794882072)) (node (node (lf 11437512784544503578662) (lf 9150611997831264501844) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 125909316706469) (lf 8781541966586139164680) (lf 125909316706469) (lf 125909316706469)) (lf 109961363914776) (lf 9371846803936382615596))) (node (node (node (lf 5570224147) (lf 837769593363054646) (lf 5570224147) (lf 5570224147)) (node (lf 4765294659) (lf 1130491477466808342) (lf 4765294659) (lf 4765294659)) (node (lf 7986667575) (lf 96764002959402) (lf 7986667575) (lf 7986667575)) (lf 117661166649416)) (node (node (lf 6375858207) (lf 8486421110491804434490) (lf 6375858207) (lf 6375858207)) (node (lf 15034056904) (lf 1130525564072607792) (lf 15034056904) (lf 15034056904)) (lf 3293449) (lf 810731502924365848)) (node (node (lf 26941055082509) (lf 8265105225299742343240) (lf 26941055082509) (lf 26941055082509)) (node (lf 1126021967399051474) (lf 882780298318921736) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3293511) (lf 9371972893730832941080)) (node (node (lf 106115288719513) (lf 8486529212276024311894) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108016365720846502) (lf 12348637196) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 102266124582956) (lf 8043744281021662281772))) (node (node (node (lf 12215058583) (lf 8412616117599299239990) (lf 12215058583) (lf 12215058583)) (node (lf 125358554316997) (lf 16845832218) (lf 125358554316997) (lf 125358554316997)) (node (lf 1153058410315284664) (lf 108864000032838) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 126458065109076)) (node (node (lf 1351717) (lf 1008908578226700346) (lf 1351717) (lf 1351717)) (node (lf 1098995421161226388) (lf 138001460576318) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293463) (lf 8412553050711841521688)) (node (node (lf 7449600047) (lf 8265096220299510841420) (lf 7449600047) (lf 7449600047)) (node (lf 69825498701915) (lf 828753600028393480) (lf 69825498701915) (lf 69825498701915)) (lf 3408231) (lf 8412535047308448284716)) (node (node (lf 1414164371814629418) (lf 1026943867457142880) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 876589) (lf 7305766419586253045782) (lf 876589) (lf 876589)) (lf 139649520484396) (lf 8486529189186280128556)))) (node (node (node (node (lf 4630585349) (lf 900818888634728500) (lf 4630585349) (lf 4630585349)) (node (lf 69823350956087) (lf 137997836435464) (lf 69823350956087) (lf 69823350956087)) (node (lf 2023669) (lf 90166933143588) (lf 2023669) (lf 2023669)) (lf 119858981978166)) (node (node (lf 101715094446217) (lf 9371909859828724056118) (lf 101715094446217) (lf 101715094446217)) (node (lf 4899512329) (lf 137999849701414) (lf 4899512329) (lf 4899512329)) (lf 1720444884563509310) (lf 136354475212896)) (node (node (lf 15436529831) (lf 8043744292016778559552) (lf 15436529831) (lf 15436529831)) (node (lf 1108007568553853078) (lf 1130534363252768862) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3309867) (lf 8043699234030272217112)) (node (node (lf 1482805) (lf 8265105231896812109908) (lf 1482805) (lf 1482805)) (node (lf 17248821409) (lf 101164197167112) (lf 17248821409) (lf 17248821409)) (lf 3416479) (lf 8412580083304722071596))) (node (node (node (lf 647199) (lf 1008905279691817012) (lf 647199) (lf 647199)) (node (lf 106115691421873) (lf 137999715434508) (lf 106115691421873) (lf 106115691421873)) (node (lf 2040053) (lf 7305766428382346068006) (lf 2040053) (lf 2040053)) (lf 136351925076026)) (node (node (lf 14765490336) (lf 8043645209526441345082) (lf 14765490336) (lf 14765490336)) (node (lf 14832738501) (lf 138001997414442) (lf 14832738501) (lf 14832738501)) (lf 3187075) (lf 8043555118842196099096)) (node (node (lf 58827831877675) (lf 1144019866924957760) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704851481) (lf 675614713715015688) (lf 5704851481) (lf 5704851481)) (lf 3391803) (lf 9150548914451132366872)) (node (node (lf 105015777091751) (lf 1117009263874359380) (lf 105015777091751) (lf 105015777091751)) (node (lf 134155788124324) (lf 855774093314916364) (lf 134155788124324) (lf 134155788124324)) (lf 981868287690473479) (lf 8412634126500250615852))) (node (node (node (lf 10182981044251920580612) (lf 7527136373262611120182) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 55530505183301) (lf 1103486372377247766) (lf 55530505183301) (lf 55530505183301)) (node (lf 16712130743) (lf 12348882986) (lf 16712130743) (lf 16712130743)) (lf 136352864600136)) (node (node (lf 10625612834976808763408) (lf 8265096210403906191418) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5704933443) (lf 134702926594110) (lf 5704933443) (lf 5704933443)) (lf 3244301) (lf 7527091320773662916632)) (node (node (lf 12617908397) (lf 9150548940839411433544) (lf 12617908397) (lf 12617908397)) (node (lf 15101305051) (lf 7010483398720960593928) (lf 15101305051) (lf 15101305051)) (lf 3260747) (lf 7822230229749414133804)) (node (node (lf 12953526453) (lf 1035945569153761366) (lf 12953526453) (lf 12953526453)) (node (lf 9076870067985174806694) (lf 675621312932266004) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 954857684640038919) (lf 963864885371519020))) (node (node (node (lf 1253401) (lf 7822338321638029361206) (lf 1253401) (lf 1253401)) (node (lf 98531217785703672605851654) (lf 138003608223770) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056411) (lf 8191246185913173721150) (lf 2056411) (lf 2056411)) (lf 123159664394326)) (node (node (lf 55528894275589) (lf 9371972912422530613306) (lf 55528894275589) (lf 55528894275589)) (node (lf 5839151175) (lf 138001460822078) (lf 5839151175) (lf 5839151175)) (lf 3277083) (lf 7822284261949826400280)) (node (node (lf 11215908654132681342992) (lf 8265105227498765598796) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 69825364451415) (lf 747672309900558344) (lf 69825364451415) (lf 69825364451415)) (lf 3285391) (lf 7084387488397454164012)) (node (node (lf 137451705696443) (lf 9372063005305799114848) (lf 137451705696443) (lf 137451705696443)) (node (lf 1957999) (lf 855775192826560538) (lf 1957999) (lf 1957999)) (lf 109963242962996) (lf 9150620983040286703660)))) (node (node (node (node (lf 188423) (lf 8412634130898297126964) (lf 188423) (lf 188423)) (node (lf 140200686117047) (lf 1130507969201946632) (lf 140200686117047) (lf 140200686117047)) (node (lf 2007219) (lf 101166076461092) (lf 2007219) (lf 2007219)) (lf 12214681654)) (node (node (lf 828750302635278472) (lf 9371927874227233570870) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 13490512009) (lf 1103489671985922086) (lf 13490512009) (lf 13490512009)) (lf 9445881521099734106302) (lf 136354743648356)) (node (node (lf 12416589991) (lf 8265123235300205346880) (lf 12416589991) (lf 12416589991)) (node (lf 8120885333) (lf 74768535617544) (lf 8120885333) (lf 8120885333)) (lf 3244337) (lf 9150503878454858579992)) (node (node (lf 101716973625493) (lf 9371909876321398472788) (lf 101716973625493) (lf 101716973625493)) (node (lf 7181492323) (lf 8191210127429340741640) (lf 7181492323) (lf 7181492323)) (lf 3441023) (lf 7527172396562072010796))) (node (node (node (lf 2214731789) (lf 9371972909123995729972) (lf 2214731789) (lf 2214731789)) (node (lf 106115557105825) (lf 134703462531084) (lf 106115557105825) (lf 106115557105825)) (node (lf 2023543) (lf 891803990651093030) (lf 2023543) (lf 2023543)) (lf 116561118134336)) (node (node (lf 2214846487) (lf 864793390150582330) (lf 2214846487) (lf 2214846487)) (node (lf 7449731147) (lf 16845176874) (lf 7449731147) (lf 7449731147)) (lf 3252619) (lf 774702705905336344)) (node (node (lf 10994520702001000833058) (lf 918844282260521032) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 8120967193) (lf 675614715862499336) (lf 8120967193) (lf 8120967193)) (lf 3408193) (lf 981868288764755992)) (node (node (lf 105015642742935) (lf 8412697199984778100822) (lf 105015642742935) (lf 105015642742935)) (node (lf 57731273252903) (lf 12348375052) (lf 57731273252903) (lf 57731273252903)) (lf 125354526933016) (lf 9371864818334892130348))) (node (node (node (lf 14295670933) (lf 8412580088802280210486) (lf 14295670933) (lf 14295670933)) (node (lf 117111747322053) (lf 1130525562327777302) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781975) (lf 108858631045162) (lf 16577781975) (lf 16577781975)) (lf 13691076684)) (node (node (lf 15100813465) (lf 8412679170193105797178) (lf 15100813465) (lf 15100813465)) (node (lf 14698586323) (lf 16845832266) (lf 14698586323) (lf 14698586323)) (lf 3260687) (lf 8412535036313332006936)) (node (node (lf 3288719399) (lf 9150593976835685220424) (lf 3288719399) (lf 3288719399)) (node (lf 15101305045) (lf 738665108498317320) (lf 15101305045) (lf 15101305045)) (lf 3178841) (lf 810742498040643628)) (node (node (lf 16711622837) (lf 1026940568922259546) (lf 16711622837) (lf 16711622837)) (node (lf 66527500738633) (lf 7010483406417541988374) (lf 66527500738633) (lf 66527500738633)) (lf 981879282806915079) (lf 8412697176895033917484))) (node (node (node (lf 2214797335) (lf 9371864823832450269238) (lf 2214797335) (lf 2214797335)) (node (lf 14362935495) (lf 138001058627616) (lf 14362935495) (lf 14362935495)) (node (lf 2056381) (lf 891820485338775620) (lf 2056381) (lf 2056381)) (lf 136353804124246)) (node (node (lf 15369347237) (lf 7822320312737077985344) (lf 15369347237) (lf 15369347237)) (node (lf 5839052823) (lf 134703328591940) (lf 5839052823) (lf 5839052823)) (lf 3244321) (lf 8486367048604578218008)) (node (node (lf 1450157) (lf 8412697194487219961932) (lf 1450157) (lf 1450157)) (node (lf 105785658223678075989245982) (lf 101164196904968) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3359091) (lf 8264979109117012951084)) (node (node (lf 12685107381) (lf 1117019159479009382) (lf 12685107381) (lf 12685107381)) (node (lf 69826438291535) (lf 104465953177626) (lf 69826438291535) (lf 69826438291535)) (lf 119858847760436) (lf 8043600170231632674868))))) (node (node (node (node (node (lf 548869) (lf 7822257255745224917044) (lf 548869) (lf 548869)) (node (lf 1581245) (lf 1103464381204840456) (lf 1581245) (lf 1581245)) (node (lf 17047609574) (lf 7010510433512864399392) (lf 17047609574) (lf 17047609574)) (lf 837769590141796359)) (node (node (lf 88520954929301) (lf 8486457137089800208438) (lf 88520954929301) (lf 88520954929301)) (node (lf 1646665) (lf 1130525562998865952) (lf 1646665) (lf 1646665)) (lf 2007229) (lf 126458467762266)) (node (node (lf 56628540137507) (lf 9371846814931498893376) (lf 56628540137507) (lf 56628540137507)) (node (lf 122609976631447) (lf 1103512763877933126) (lf 122609976631447) (lf 122609976631447)) (lf 3227943) (lf 8265042148516679974936)) (node (node (lf 3959873587) (lf 9150593979034708475980) (lf 3959873587) (lf 3959873587)) (node (lf 139653010940122) (lf 999873890375516168) (lf 139653010940122) (lf 139653010940122)) (lf 3408249) (lf 9371783753541599313964))) (node (node (node (lf 79791760533807327459983364) (lf 954862084163272756) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 139650863194294) (lf 137997836697608) (lf 139650863194294) (lf 139650863194294)) (node (lf 2056419) (lf 91264431505446) (lf 2056419) (lf 2056419)) (lf 112162668904506)) (node (node (lf 1270064576834289691) (lf 1026920777712959542) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 58829979607107) (lf 134701315325990) (lf 58829979607107) (lf 58829979607107)) (lf 17249067201) (lf 17046683754)) (node (node (lf 12416491657) (lf 9150593972437638709312) (lf 12416491657) (lf 12416491657)) (node (lf 8120885321) (lf 101164196659208) (lf 8120885321) (lf 8120885321)) (lf 3506485) (lf 8486457120597125791768)) (node (node (lf 1499191) (lf 9371954912317672259668) (lf 1499191) (lf 1499191)) (node (lf 7047258181) (lf 8191237149027105013768) (lf 7047258181) (lf 7047258181)) (lf 100065759117336) (lf 8486403088396713525292))) (node (node (node (lf 1543675923) (lf 8043618185729653817398) (lf 1543675923) (lf 1543675923)) (node (lf 9445602264933595545760) (lf 1103478675661520916) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8523800663) (lf 8781650069469870669862) (lf 8523800663) (lf 8523800663)) (lf 12885770304)) (node (node (lf 6375596059) (lf 8486403096093294919738) (lf 6375596059) (lf 6375596059)) (node (lf 1679561) (lf 1130512369932877872) (lf 1679561) (lf 1679561)) (lf 3178761) (lf 7896017195049270280216)) (node (node (lf 26941055131685) (lf 954873079279550536) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232909905947) (lf 74769609474056) (lf 52232909905947) (lf 52232909905947)) (lf 3211591) (lf 9371954879332323426328)) (node (node (lf 12416639157) (lf 1008923971389489238) (lf 12416639157) (lf 12416639157)) (node (lf 131407143526599) (lf 96764002959372) (lf 131407143526599) (lf 131407143526599)) (lf 98967589650476) (lf 954857686116761644))) (node (node (node (lf 84023517438318590189256710) (lf 7822320307239519846454) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 116561924391109) (lf 137999849668634) (lf 116561924391109) (lf 116561924391109)) (node (lf 206716307161192) (lf 104465953275966) (lf 206716307161192) (lf 206716307161192)) (lf 123159530176596)) (node (node (lf 2885984291) (lf 981886980462428218) (lf 2885984291) (lf 2885984291)) (node (lf 117112149942421) (lf 1103489673596534846) (lf 117112149942421) (lf 117112149942421)) (lf 3211543) (lf 7822257240352062128152)) (node (node (lf 7449468971) (lf 1117002666804592712) (lf 7449468971) (lf 7449468971)) (node (lf 1810637) (lf 8191093033839028895752) (lf 1810637) (lf 1810637)) (lf 3318163) (lf 7822239236948668891180)) (node (node (lf 9150449853405433594008) (lf 1144034160576118874) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 58830516477995) (lf 999881586956910614) (lf 58830516477995) (lf 58830516477995)) (lf 126455380754476) (lf 1008900881645305900)))) (node (node (node (node (lf 548899) (lf 7896107282434980642868) (lf 548899) (lf 548899)) (node (lf 1564735) (lf 1130491476527284232) (lf 1564735) (lf 1564735)) (node (lf 974899) (lf 7010510435711887654948) (lf 974899) (lf 974899)) (lf 112162400469046)) (node (node (lf 101715631349911) (lf 8265105215404137693238) (lf 101715631349911) (lf 101715631349911)) (node (lf 4899528713) (lf 138001058660388) (lf 4899528713) (lf 4899528713)) (lf 69826438225983) (lf 125359358771296)) (node (node (lf 10847144912193109417990) (lf 8412670166292385923136) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 999917328870719638) (lf 138004682096714) (lf 999917328870719638) (lf 999917328870719638)) (lf 3195179) (lf 9371846792941266337816)) (node (node (lf 12550840499) (lf 9150621000632472748108) (lf 12550840499) (lf 12550840499)) (node (lf 6510338081) (lf 792708306174345224) (lf 6510338081) (lf 6510338081)) (lf 3539321) (lf 7896071249239915102252))) (node (node (node (lf 1206988890464952324) (lf 963869283418030132) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 175926223028272) (lf 137997836943368) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859763) (lf 891813892429758502) (lf 1859763) (lf 1859763)) (lf 123157785346106)) (node (node (lf 12617777300) (lf 7379562422871689527354) (lf 12617777300) (lf 12617777300)) (node (lf 1679437) (lf 138000520839210) (lf 1679437) (lf 1679437)) (lf 2105569) (lf 7527046284777389129752)) (node (node (lf 101166211170440) (lf 9371972915721065496640) (lf 101166211170440) (lf 101166211170440)) (node (lf 8120967253) (lf 6124985639985762959368) (lf 8120967253) (lf 8120967253)) (lf 3473719) (lf 8265105198911463276568)) (node (node (lf 11437512784544503578646) (lf 9371972926716181774420) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 134155788370116) (lf 999873890375778312) (lf 134155788370116) (lf 134155788370116)) (lf 112160387203096) (lf 7822338316140471222316))) (node (node (node (lf 1220629) (lf 9150422830154240180278) (lf 1220629) (lf 1220629)) (node (lf 5033746499) (lf 1130494776001740822) (lf 5033746499) (lf 5033746499)) (node (lf 17114800375) (lf 104465953177642) (lf 17114800375) (lf 17114800375)) (lf 123158724870216)) (node (node (lf 1318945) (lf 918836585679126586) (lf 1318945) (lf 1318945)) (node (lf 1728595) (lf 134701986414640) (lf 1728595) (lf 1728595)) (lf 3326217) (lf 6863008534118911098904)) (node (node (lf 3288703013) (lf 8412679177889687191624) (lf 3288703013) (lf 3288703013)) (node (lf 137453853442267) (lf 891787497707880456) (lf 137453853442267) (lf 137453853442267)) (lf 3342663) (lf 9371981900930087698456)) (node (node (lf 136902151184567) (lf 1026938369899003990) (lf 136902151184567) (lf 136902151184567)) (node (lf 1071983720075411622) (lf 12348882956) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 105564659515436) (lf 8265105209906579554348))) (node (node (node (lf 14362542231) (lf 900819988146356278) (lf 14362542231) (lf 14362542231)) (node (lf 1630279) (lf 138001460477978) (lf 1630279) (lf 1630279)) (node (lf 136905708437688) (lf 1071965575314260038) (lf 136905708437688) (lf 136905708437688)) (lf 14227947604)) (node (node (lf 55528894275619) (lf 9150593969139103825978) (lf 55528894275619) (lf 55528894275619)) (node (lf 9003002017000365523092) (lf 1103503967247908926) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326231) (lf 837753100688637976)) (node (node (lf 1450033) (lf 8412670172889455689804) (lf 1450033) (lf 1450033)) (node (lf 69825498701911) (lf 7010510420318724866056) (lf 69825498701911) (lf 69825498701911)) (lf 3457383) (lf 8486322023603420708908)) (node (node (lf 1414164371814629402) (lf 9150612004428334268512) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 827469) (lf 8191210135125922136086) (lf 827469) (lf 827469)) (lf 100067638165556) (lf 1026915280154820652)))) (node (node (node (node (lf 2483134469) (lf 9150485879449511854132) (lf 2483134469) (lf 2483134469)) (node (lf 69823216705591) (lf 1130500272620437512) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056437) (lf 828759099465662500) (lf 2056437) (lf 2056437)) (lf 123157516910646)) (node (node (lf 101715631349897) (lf 8265123229802647207990) (lf 101715631349897) (lf 101715631349897)) (node (lf 57729259970569) (lf 1130500274633703462) (lf 57729259970569) (lf 57729259970569)) (lf 140204310388959) (lf 139653010145376)) (node (node (lf 11879637157) (lf 8265105220901695832128) (lf 11879637157) (lf 11879637157)) (node (lf 9076798001593970114710) (lf 134706147213416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326251) (lf 8265060162915189489688)) (node (node (lf 169328347856932) (lf 8412679184486756958292) (lf 169328347856932) (lf 169328347856932)) (node (lf 1153045214564941984) (lf 999900281473581064) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3359103) (lf 8486367059599694495788))) (node (node (node (lf 647215) (lf 9150593965840568942644) (lf 647215) (lf 647215)) (node (lf 106115691389105) (lf 16844668940) (lf 106115691389105) (lf 106115691389105)) (node (lf 2007269) (lf 855775193632063526) (lf 2007269) (lf 2007269)) (lf 139650460008506)) (node (node (lf 14765490324) (lf 8265006138411358617658) (lf 14765490324) (lf 14765490324)) (node (lf 14765629636) (lf 16844931114) (lf 14765629636) (lf 14765629636)) (lf 3195139) (lf 8264916047727113371672)) (node (node (lf 32438747488291) (lf 9372062987713613070400) (lf 32438747488291) (lf 32438747488291)) (node (lf 8120868889) (lf 7010438362724686807048) (lf 8120868889) (lf 8120868889)) (lf 3440955) (lf 8265123213309972791320)) (node (node (lf 105015777091735) (lf 1144030862041235540) (lf 105015777091735) (lf 105015777091735)) (node (lf 1892455) (lf 90166933094412) (lf 1892455) (lf 1892455)) (lf 119856968712216) (lf 8486421102795223040044))) (node (node (node (lf 12147957909) (lf 7896071254737473241142) (lf 12147957909) (lf 12147957909)) (node (lf 55531042054213) (lf 1130507970141470742) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114783975) (lf 891817184522125354) (lf 17114783975) (lf 17114783975)) (lf 139651399532616)) (node (node (lf 10625756950164884619280) (lf 8412670162993851039802) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 6107619411) (lf 138001461477438) (lf 6107619411) (lf 6107619411)) (lf 3162383) (lf 7822239225953552613400)) (node (node (lf 12617883812) (lf 9371909869724328706120) (lf 12617883812) (lf 12617883812)) (node (lf 14832853205) (lf 7305631303900850290696) (lf 14832853205) (lf 14832853205)) (lf 3342667) (lf 8043591158634331406380)) (node (node (lf 106115288703129) (lf 1117010363385987158) (lf 106115288703129) (lf 106115288703129)) (node (lf 66527500755045) (lf 8781325800401094754324) (lf 66527500755045) (lf 66527500755045)) (lf 116559775957036) (lf 9150548925446248644652))) (node (node (node (lf 18143619768341) (lf 8265060179407863906358) (lf 18143619768341) (lf 18143619768341)) (node (lf 98531217821735768226848774) (lf 138004682096666) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056379) (lf 891817186803892286) (lf 2056379) (lf 2056379)) (lf 125358687682646)) (node (node (lf 10773132750418740527108) (lf 1035930175990972474) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5839151127) (lf 1130534361105285182) (lf 5839151127) (lf 5839151127)) (lf 3293467) (lf 8043645190834743672856)) (node (node (lf 1369121227842879504) (lf 8412679180088710447180) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 69825364451407) (lf 8191102041038283653128) (lf 69825364451407) (lf 69825364451407)) (lf 3309935) (lf 7527109346167288709164)) (node (node (lf 137451571470514) (lf 9150621013826612281444) (lf 137451571470514) (lf 137451571470514)) (node (lf 69826438324327) (lf 891803990382395418) (lf 69826438324327) (lf 69826438324327)) (lf 112162266251316) (lf 1116987273641803820)))) (node (node (node (node (lf 319495) (lf 918833287144243252) (lf 319495) (lf 319495)) (node (lf 140200551866551) (lf 1103489669972656136) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056439) (lf 855774096133701668) (lf 2056439) (lf 2056439)) (lf 136351656640566)) (node (node (lf 50031738740763) (lf 8412724203990356328502) (lf 50031738740763) (lf 50031738740763)) (node (lf 13490495625) (lf 1103490771497566246) (lf 13490495625) (lf 13490495625)) (lf 9445881521099733975230) (lf 15435907174)) (node (node (lf 11879637129) (lf 981890278997311552) (lf 11879637129) (lf 11879637129)) (node (lf 5839167513) (lf 738665108095467528) (lf 5839167513) (lf 5839167513)) (lf 3309873) (lf 7896161310237346398232)) (node (node (lf 9002857885867424759972) (lf 8412697198885266473044) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6913024067) (lf 855758702970912776) (lf 6913024067) (lf 6913024067)) (lf 3539327) (lf 7822320301741961707564))) (node (node (node (lf 3288473613) (lf 1116991671688314932) (lf 3288473613) (lf 3288473613)) (node (lf 106115288670369) (lf 16844931084) (lf 106115288670369) (lf 106115288670369)) (node (lf 8523817079) (lf 8191246172719034187814) (lf 8523817079) (lf 8523817079)) (lf 117660629778496)) (node (node (lf 4228128799) (lf 9150449853951027707962) (lf 4228128799) (lf 4228128799)) (node (lf 6375989319) (lf 138004682096682) (lf 6375989319) (lf 6375989319)) (lf 3260675) (lf 9150359763266782461976)) (node (node (lf 10994736874783114616866) (lf 9371864833728054919240) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 8120770585) (lf 8191029983444245594120) (lf 8120770585) (lf 8120770585)) (lf 3440961) (lf 8412724187497681911832)) (node (node (lf 9076653869361651925158) (lf 981902373625217110) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 61029808365607) (lf 104457765732364) (lf 61029808365607) (lf 61029808365607)) (lf 126454038577176) (lf 7896161321232462676012))) (node (node (node (lf 116560313385109) (lf 8486367065097252634678) (lf 116560313385109) (lf 116560313385109)) (node (lf 125907840344261) (lf 134700241584150) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781943) (lf 1071965570347876394) (lf 16577781943) (lf 16577781943)) (lf 136353133035596)) (node (node (lf 15101075617) (lf 9371909862027747311674) (lf 15101075617) (lf 15101075617)) (node (lf 14698602707) (lf 138003608961118) (lf 14698602707) (lf 14698602707)) (lf 3293455) (lf 819738702179123224)) (node (node (lf 4228259887) (lf 9371954905720602493000) (lf 4228259887) (lf 4228259887)) (node (lf 15101305037) (lf 6493992579054663139336) (lf 15101305037) (lf 15101305037)) (lf 3342681) (lf 9150395803058917769260)) (node (node (lf 12953526425) (lf 9150612001129799385178) (lf 12953526425) (lf 12953526425)) (node (lf 1621353597059760200) (lf 720658410730946582) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 119858310889516) (lf 981879283881033772))) (node (node (node (lf 1677910025) (lf 7896161326730020814902) (lf 1677910025) (lf 1677910025)) (node (lf 15436677319) (lf 1130507970812559392) (lf 15436677319) (lf 15436677319)) (node (lf 2105589) (lf 108858631077958) (lf 2105589) (lf 2105589)) (lf 139652339056726)) (node (node (lf 15369412773) (lf 7896107289032050409536) (lf 15369412773) (lf 15369412773)) (node (lf 52232641470487) (lf 138001997447238) (lf 52232641470487) (lf 52232641470487)) (lf 3195173) (lf 9371810764144247308312)) (node (node (lf 12953460909) (lf 981896876067078220) (lf 12953460909) (lf 12953460909)) (node (lf 123710025195735) (lf 855758700152176648) (lf 123710025195735) (lf 123710025195735)) (lf 3391859) (lf 8412553061706957799468)) (node (node (lf 12685107373) (lf 1144050653250650218) (lf 12685107373) (lf 12685107373)) (node (lf 69826438291503) (lf 122058139484186) (lf 69826438291503) (lf 69826438291503)) (lf 126455917625396) (lf 8264961099116549947444))))))
set_option maxRecDepth 524288 in
private def p19388 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5946894d039a062b7a0a0c14107e60aaa153c4731add003e0b281eb001a003c05482a70285001e148801b000d35f603d80649a5334a458482b9161d35ee26b80388eeb08b40f587749af335c40af8ab29aef00e468b84d70b22146467a8ab3028e2a426bac2bb14e534f601c822d1a7935ce15d8aec9ad735ac0b5816d153535ae556816915ed33ae1f288e6896b33ac086410f896a043a2cac3e5156515fe2ca857f0825248623a847308ee35ac108821511d1216623a847308ee216449082171169035603d80d49ae305940ad8ac29adf0f242034d6d87ca2c2a689c16d157d33d611681788017006c68985670a16042c005800519e9344e00d84cd09da344a673c2c319cd147e28f810e9ad711d42398477113a084c42344df89be04f428ac5670a29153e29c854e9ad3136401c4d67955e07ac56144d5836a0922265c01b007600bc01384cb09a9019602580649acb07ac09e4d63842608ba6b0c59b0a6b165429a40d58036010405e80d500ca357e68884fc9abb162429f4a0f941e29340428a08941f01fc03e8a0e9ab710fc23345898b161622671c4df007124d603b819890c306140cc4315845611dc4308d5b062904ce099893508fa05542f44935830204cc671817d14de357423987f9042606043cc486188e6218410882171269218623988ab042621826aec47702fa1e0a6adc2151099356608b81be826704cc23b86329aaf11cc0c08224826704cc5364d39888e0dbc24a41339a7204cc5374d53830a065a400caed057a2bda099ca690266355c6ac8213100229b46a981190246282c5338a6b0036010c281cce9096b12d4281480b852e0054014480194ca29b420b84270762202c43088a701e62002405c1cb038e202c079892c9ab311cc3534d5788e6085c3534d55830209126a9c129024e29ac0a38a649003072c0ea88009a5f34e412545978b32165c66e4ce194d20f945394a2b9456282a0e0c47508e63252046c47308ee08a469c8ce102de341423e842b083e11cc23c8477038208941258d51026202346974d51884e107c23983d1080d34560ad815d15293386239847719c608a40898ce09a0f007455c8ab51a2a032c6834d4f85762a8a6a6c47308ee06dc1144d3988e611dc69c4d4b836e01b269dc1851a7534de69b8a4b017629326a3c01f09ba142401c83fd022128d66a38a35146d35262c185069a8f05340a48a8c9a8b13f4265c5830995350e15e8aa29a83007401c8d0f00d134fe01c8d3d89ae12d625a851902f134ee0cb853303dd2c161dd83c1160934e611281cb0451336666c84669a6f02f40618a62946b051c51a4cdb99b6119a69ac47708e610ac20f8cfb038208a2695caa307822bfa269c59309a52aa655083b9155112e668d8ab90692031c00f84b90072010c50a84bd853a34aa25cc01f09b2136c25c84bd09e2141c086800b014934ce00f80e91a3e04fc2828d318b26143a697c29d0059147e28f85069a5b007c68f4d2b88fa11ec016808d011202ca694c2bd05822bfa693c4db0071001e01c84d709b612d425e84c70a92001c0144d258b061522691c50b0ace1532690c4c102ed347e074810c9a3b093c18082789a3711d423983090715346615e8ac89a2f00e426b84b50a3205da68ac04b14d1344e012800300c934462c184e89a1f13a428fc58309b51306260851e9a1b342c53a80cb1495342e06180c714b9001e00382749a1316442724cf9803a33e2683c30100d113d62ba84f49a0b11e42064d0388ee11cc11b81b5044533ce67985029a03030c0324cff8b2613c22a2c5910a8908ee23b84730476089267ec4b509f6035a67dc47708e608e41124cf9809600e426b84d909b612d425c84bd09f613c427480d7014a0dac0334cf789d615d42844cf580ca00942728cf38b22131a271c59309c533c60c0824a99df11f423d80b495cb11dc239822508ee11cc11481cb15c933b6260850a99d7142c01c84c109bd33a6074810a99cf0aec5874ce58d660c9c3564c87887e321a671c47708e60892670c47908e60604661c407081912762518405093914c621c825d06c60ba2262c4c50a6114ce661853299bf01ac0e04cdd887e1252659ccb30a65336e0cc8cd98b0e148e2ca852299af10ec66b44c38b12130c29f822e99af06340d04cd58952334e22a8cb0839f115421a84ad039e11b2235c435095211aa668c435095211a2667c449092933360688230999708c40d78cc98a7614a62cc8528998f10e416d836500b20baa292c5250462130c29f4cc58b2e330e2cc852099830d942454cbf865e1f0a65ec183033132ee3f28cb986461f4265bc063035d32d6256843503c211b22c0c581082532ce2cc8584996310d42344caf898614b40d74cad8b161492646c42708323232655c20709150ebe21b83ae9953112410a81ac994f05dc28185910a3107de23b81ff03ed329623b81f6812302440164ca38aea13aa650c46908a2114c1424471895a11c2237c45108dd327e1a28473192a28aa64ec43508e1326e21a844f08d90c56239847711f10c3e18a8423061d0e561ca8393091528ae513834914553266188830f08ba325e14d827e992b0e441c34c93853e00b2648c367041a122a647c429083632361038c8b86ce122a644c35f0915321e23384930b0a32162cc859698f7061c10881ec98eb31ec63a83c11871) (ReplayFast.packedGroup 6 0x5e206cc26f15722adc528824f1a0e0c04277854f04e50036050847508e605bc06c800d02da36246c981c10eea1a341fc8688838302841fd416d84de1024694400d81b200340628d370476070428f400d88fa11ec006823b0169003600680d902de028400d8d931a2600e426d858309d205b42ca83e107f711d423b8a4c87c311d42398abf13d22aca0a1c47508e611dc0f5848f11d1003606c80a108ea11cc23b826f001a083c11481a7037a102457283fb00960f840a1838b096a0bcc0b38d4087c309bc20f842906d20c5c1f043fb801a03642398477045206f4050801b14a2059c52d80391136368426c43e188ea11cc0258301137e27041fd8d40801b028400d84091b0200e426c85930aa229f41f0828f00190f8620480a108ea11dc52683e094fb2acc3ba889b15d90f86050847508e62afc24789e707c22ada2cac0a108ea11cc23b854907161654526c1eb0c591656179801b156a0c246818a508a9311d423b8ab9162a07ac6758b0a801b136c2c1854909b2164c2a884f10142006c23a8473149a0e2c17982730b2a00346c74a4d81422c5455c8b0b1137093c6b7414382862ae22cac4db0b061524580451f818a031c57840d981b213ee23b8d56846f11cc23b8225046e08ec53e437b8a3e00e2160c16319d1036606c80a1081205b63ba8aed08ea165434440d9814211d4215841f08e6031406c816d070e10241c682c11a52346c0e18d8b12420dec6a181a9113a0fe444d437b804611d42398d4d192a13945078a8b0b223662160c26f1a5105b62048ce7162a0af458540d9818a006c1bd84091ad600e426d85830a9213a469582c115420dec062801b014210246b5803909b6160c2a484e91a560b0426b859109f611d42398387071a0e2c17980230856107c0b68c951b36346c0e18a4d141e248406c4d9b950235b604280d69a5711d4239838b05e6006c6a6828f1a5527a6247868c86f7031400d84091ad600e426e85750aca028423a847308ee367c1bd81eb11ce35b4474437b95720314050848f1b360dec0508475083e11cc23c8cb1064627a26cfc0c5003600e426c859309e202846cf4da587c6239a6d1c5471b43164c2a84d9f957e36760f580a69b37123c1be4d2b84de09cc13b824f1a562c3a6ccc4fb01b10286050847d08f6070405a4d2f88e611dc112847508fa11e464a8d2e99fb33f42724d0f8072343c0334d9588ea11cc6ca4d9784de35426cacc9514fd34de2398477017634dc53f81bd045112d623a84730716107c23b8429156608a40de831285830b04137847508e60e2c179801b096a093c695828f04ed12d616084b49b2306a41f2884c94f711d42398c9514f5003e278850f0aa2003a6c2c4e90b0613cc051410f83d609bc15c810f1a51353623a847307160bcc00d8d4d1a07012c6814d7d8036365a6a6cb091a3629820b6c0c502d9342e2398d98801f07ac0b280c5001d12d600d847508e612d2550c01b08ea11cc5508d1b149e0e2c02582f31a0701fc03344b587160bcc25a4b0d818a006c58682a7156a340c58085490b06136c6c88038961b03142048b13161a340c68d8a9514a201fc005c1a90015340e55a82b9156d2c4e0af8169152d2c36062801b0072136c2c1854916022ad423a847307160bcc0628d1b152a05b45284b0188ea11cc1c582f300362adc12784b5851e09ca0b6c04b035235020a1cb1502da059c160801b01d20f0425a40a18286028401d8a4095ef2a9458a8427083e11dc58083d502830f0447b40a182862c2c0a080a115e105b65528d031a09028605081431a0a11cc23b8d85044905060508143162a0af400d80c502da00e426c859309e2143c2a8814115712a1e1de8b188eeb2b9457b414381420d245878ce7018e006c2398477156e059c5868aed0452069c543803909b2136c2c985830a1e13a4283877502852a1e0208043150e2a0a586cab708e611dc0f5848f0c6d1dd668281bd047636346be8a828287059c239847715461dd45768229034e050a3bacaa301d2059c0f58b0d0279050e00d8ce881431dd458580a1004611cc23b8409159a2c4c55c8143018a342c5788d4d045206f4098414382b6010c2398407076e006c6ca8b01054e2a940748d1f096a141c15285830a22050a6cac0430572001a6c2c23715bd34d6021803b14712c361f68142950f08ec5644775869202846ca810f88122b2423e8477147e05540a485cc81ab28fc0aa81490ee90286050810f161a297423984771b0a2bc41148225034e08ac06a8a8719f62b7a586c473080e0edc2048d9b0692043c050809f08ee36345768ac9161a08a41128043034e08ac06a8a831a6a0a9c55b8aff02b60afc003410f821e36145788d4d15bd36160f58ab8821f006c23984770692366c6c28229044a069c0de822b080e10241db8aa31592010c0ae810e9b3707ac6c14d99880e365e1db84b49b2b0d2455b4d9182be36426c9c2a708122b1a6c8c409155d363e0f580a89adb123c6b644e189c200e20a0c1eb001f0f9400781409b1b29741a48a5a9b17298415e8a5a9b132ad41538d869a27344c0b2816715d60a9c57b4d1395662ad41538d129b0f2adc15e8abe9b03344c6c04d8595e20d245764d83956e0d2455c4d819566059c57b4d7f8072135c2c884c70051338600d807b00cd29de0998ce114ed35be1f282ac9a27)) (q (ReplayFast.packedGroup 6 0x43653f80bb15e20aec0028a1d1586011400f815d01ab049c6bb409f828e1dea01cc01f021900d60078b13018a00d45518ab7003e03a40f5809f156e2b2423e847508e611dc0aa8a3f029200fc3bd813d0f0e143c2c984d900720ddc64a8b0a813f11f423c824915062adc564847d08ee035201ac00f08ea11cc6778c95006a043c0f5800f1626031423e847508ee05540a0809f029200fc3bd85cb0f060d241528aa5007203a426f4141800a11d423b8a2b06f6280a087c1eb08ea11cc64a8477159a0d24316403588ea11cc64a8b13018a2abc54a8ab9003e0aec1a48035000a285451b803f0072135c26c85910b261344278803f014a049c0018a35005d036668d81c28143137401c409f88fa055423a8477147229041a4877b146a049c01ac47d0856107c23c81bf048a0f82012c005021d003e213841f08ee003c01a8a77018a030c28f8aed15362acc3ba8a571a360f941ea8aeb004a0f0404f88f6806b028453780c9001a00d452540a1818a030c28f8a57006b346c6a8400f800a00d42048a770282043c215841f0386028423a847308ee07ac0078aa314b62c3c00f80e9009606a4428884d091e0fdc58581110716142c179856709da01a2007c1eb0856107c0e1847508ee05b400788e701b20f940d48aac801f07ac0a1816d08ea11cc23b81c107160bcc1168aad149e350c1f2800f003a012c18a8593153222f4273823f00ce01f453c422d835204a452941c1869236340d48aa482db07ac23a847308ee181c423884d069203641f2804b162a0e2c1798d8500d1043e0878a1c8287001423b8a13141236445184141881229dc215841f006a070c050800508ea11cc50a8ab3152a294455f801f009606a40a0838b05e601a427585750a12049454680e50215050623a84731572360c247889c821f04a456b4035821e102453b8035097a050201ac41f084e0f5401a8aed15362bac3ba83c107ca1a7a01ac41f084e0f5423b81eb006a2a8c57f8b0f078218c201ac1eb083e109c1ea847508e611dc01a838702860f9447b8b051551050e20f842707aa11d423b8aad16122c6414683bd11ca23dc46382a3058a233201ac1eb08e611dc01a83e511f2123c57b4035883e109c1ea8b09162a0d2423a847703d6050c01a88e48283001423a8427083e11dc5098a1d144e28c40f583e511ce28ac68d83d502822892087c005142a04a455840a1814205940b18a9a8143028455940d981b22982002c00514e6001453483e3026503661f28a50814305a454a40378a8a131a006c0cd14e900160028d35001a00140208236801b001401d800d1475009654d877508ea109c20f83d515d60f044f1400d804a0284002800d008211d4239847703d6239c01b814307ca152464a8a82806f11d423b80a1004a07ac00688e707c62c3a01aca8715590096002803b147600140208a7b001a2afc050847508e627a455c400d800a102469a400799fe151a002c00d1a0a001c002800d08e611dc1128229080e08ac0d38025022600dc697803501b2353c552403595920aec5664025956e0aec6978ab8800f001400680a108fa11d4239847908ee001c0128ce702da00d40f588e711d20fe458a8c9504922a2c11688b4806b00144008025800e001401282a703822bac15c8aec804b001c0028035006e006c011847508e6043c1378d7315362bc4575838b1b2a325418482f314ae283c0258ce109ca13ac2c88575098e14240128d1f002a0edc1fd426f821e09bc003800d014211f423a842b083e11cc23c847703d612d464a824907c222d40e1822d1a362a0225ac4b908ee11d4050800703d60014006847d08f22a9425a884707c206a41228a5d03be01b225ac1eb014212d455244b9800e07ac23b80a108ea11cc474800506e223846a7800d08fa11e425c83e101be092225cc0a1096b00d401b801b034e33a4285856709ee029a087c007000a0ae4576810f00090dee0a4877a84df0014006837b04de364a1bdc00d15860014050847d08ea10ac20f847308f20dec5638ac905762b3464a8d1b0492070c1f0c92110b10dee002800d04df0ae45644007800a001c6c341b5845a21620b6cd1915a5001e0028ab3156e0aec5868ab8800b0034682800508e611dc1148407022611cc002800d08ee05b4003815b036a0894115801b1a5e2a940638d3e836b05b4003815b08e6001423b8229034e089411580d98036140a003c473000a11dc11481a7041e006c55e8007054e06f425a8ab505220362003c16d001a00142398407076e2adc23b8229034e006c213841f152a34bc1e88d1506f612e4686400587c206d400d816d001a00146bc803909b2164c278847309b609bc20382a7076e2bac0038af489b711cc20382a7076e2ad40038abc87f7325c5744005800a0f860068d04800b06d4006801b1b2e00146b8803909ae164426383e115d62a6c0748d7d192e2ba44058af487c3006c01c84d90b2613c4137c0a11b39001655981b502da057c0028299157906d606280bb1b2a147a0b6c00d1a0a05b4006801b08e611dc1148407155e069c1db81b51b262a5c6978163159a031c1bd41b588e6101c23b8229084e107c13783d1036a2b020b6c00d014211d423b8ac9155e359c6d24005803600e426d85830a0e13642c984f109ae164428c84c701422a54559802900060014054810b0422) (q (ReplayFast.packedGroup 6 0x190c16586388c1b110c0c382110162313c5e481af019e14ac25b80af0a4614fc027822f033205242e344cb998e184419783330c2e0b2c306425b84b60cbc31e82110c21096e32182110c2d02c622181870422332a044c06d04a615a403980890906083410382210161094e047808b015d02c6504861f0c9217ac1088c4f026a1a92044c06d00e615a404480db010e02c411080b709020d9c504865f0c3e19241088bc90566319a044c06d00e6331c03a80af016a013c02b808b011212041b3835b1412197c34586710c060b4c430852709360b94129825b0d4a0a8c5e68b9518a604d4265456980da01cc505808b010e15a431a8a090902120c05a456980da282c0438073198e18a42b480b506c20cbc317456980da282c02b85f10c12110c0c1804f00e6331c3148061040e066411086230a4214a40d78215065e15a2505c06d00e6331c31480af016203743178a0f0906282a507c0b70902282e19786351413114c11f4a03897216722cbc453095a08fa2b4c62f0a7218da267c15b19c511b602589be881f165c2c2424385b615a2041c243010601fc5e983e517ad06ce23684ce835706ac20781b28a2f11c428b43c9879204524f4c4ab0915278e061804b014527062508cb0899317a41f585d288070f9420143d587aa13224dfc01d1a1d2486073814b027923e622988f7895632c2474c18d04160682472ccad0a7d086610c819103e523861b380b8919b166c1ce857e918f0d841cb437b83c20dea45ec0fb033d22d61ae82a6862b0b7c18a489d854e216621683ae90a310d4254848a909b32c42108376908f0d5c16e82ea9017063c652480184c20b6c174478784c20bb23bac183042a06ba303c42d04ce0eba2e5c35d0b330b6c17545958406122a177c26305dd164e257848a8b23037c123458b841e07ca2c1c261075d16061b282a68afb12c4678457b8962122a2bcc437091515de0ff848a8aeb3574118457380b20baa2b7c0ff033d15ae0bd82448ad30174175456786ce081c05a456586b20d322afc5650186157a2b2c56517b2032c6024565819203140668bda8abf031c0628bee806f093c1488275006e00a22acc01500860a5c014437f85be0d541bf83148aaf0c2413e4243810601fc5ea410b8416067a032c1a900ca33dc085423d848608f4245455180be0d9405a454985b60a9a2a1c421047d15060c6819e8a731164252838106a114c611282270402147a205c40b091514b61b1848a8a3f06446524519841a055a26dc0e7027e136c07c450f85b614c2285c18503d914260cb85230a7a08ba008c06719460042283c38f05f6035c6af80668a0705741dd8ca700710b0667982c08a03126411344ff84be32341d744fb858233dc1da44f19a421332275c49d046113a62508c9a89cb129422c838106a5137e294852089bb12a464e44db896a144226cc0c719f1135e0b58d4689a3057c67a44bf8576347225ec435194112ee0b18d328053006c01440278036009a085c01f021509d6010827484e700841394279804209e213bc02104ed044600f811080d300740344067803a019a087c435021d12e62c58580896f162c29643e18b060f8225ac5830a01127e2c88d7a893b150c2a0449b8ad2156223ec57b0add0f8e2cc83e288f716642b544718a7215e2237c5390ae511b629c855e88d3159c2bb44138aea15921eac59307a90fee2c984fe87c715f42094011897e00421f0c4bb00210f5625b80108583007c16043b58096007468043b388a232c21d8c47309390eae21a846e86f710d42384377886e0ec20d1c43b03450d4e239849a86a311cc24f42eb88720baa1a7c475069d0d3623a8350862b11d41a642f1886e0ed2177c43707650bb621c82f085d310e417642a788720ba2137c43905dd068621d81a0834b10ec0d2419f8876067a11fc43508d907e623b81f883eb11dc0fa41f388ee07ca11bc47506a508b60458d4a8383114466841b5800a28920b6c0051441050e0028a168283001451740b1811e01b2043c08700d902be0588489015d04ce120848a821f114c2344065818a007c0d48064821b0e1c1c482df06a103661b787cc81ab14e42ab40bf89f60032017c03f029a005c017409f800a286a01ac47b082e10a464982e900bd0036002800d006a282c0908a6c806b0034002803519de003423e847508e602fc06a809f0242046c0a88add192a07ac23a847715822b7c1a4877b028e2a3a04fc0d503d602fc677800d000a036404f81191435027e0028a1708fa11d423b8a1102a2027a06cc005193d03560068005142a048455840bf801a047c002811d143500d650e812115ad003e13d8312801b11d423980bf192a00d40078d0514de29b45338a6b14ea35d4006800514162c4c0938a6501aa00fc51940d581ca007c68540bf806a29cc0078a6f162629ac23e84790492298c06a8a6f14ce04cc215841f017e0ae41528a7101b206d205fc045017e007c69e40d5801e00d45378a67162629ac5318045017e007c53a8d751a7900d6007803515da03540678d9515e20d2456b8005143a105c2138097024e324c57483b315222b0c23e8475156605440a387dd07562bd206ac035001e2bb456b8ac314fe2a6c00f810d01aa0ae45758045017611d423983870716346c1c682f314ae012c03e8cfd00cd035605d804502ba007c00280d51439) (ReplayFast.packedGroup 6 0x109465a47bb87d60fb43dd498b863a0cbc4e1475387da0fac3a947b987d20fb43e147b58f6a262c1f883ef0f71262e3f783f3131526463fb83f313211ed61f583e907da1ed240fc3f10fcd1d763ae83f3103d25be1f5896e98c30b0c68b496f87d225ba629c11307a12b760be8adc984f26044f683ef130926061f583e91301207640e83eb1075307e1f78970983325bc1f589aa980b11741e54bff87d2270a275c4eb0b3d2f9e169851497cb0c744e34bdb87d220922bbc4770aed2bc61028af097ab0d8c5ea4bd997b2256419f873e97b30ce419e870897af0ce419389c697ab098c1534bd3819e08c24f4c43513d12f462248215092514ce02780b68a2b0e7422085148a1714cc2854bcd8426356c659850a95db2bb42ce4bc580d60c3a5dec32f0666256a5dac42d08420c3258cccc509252c5612f8a529627161c2334b0b87422c2a587c17b15b92c36229830c961711441e54b09824e04a40ac4ac986622b22582c32306722502580cc8514ad2bfe1ba8c6895f30fa44914af7882a122a57ac3e910652bc60bd815895db16246ad4aeb842634ea574c0fd05e12b96196832f12c52b7e07e837695bb03f40ac4ad7921e2b561f4891095a70fa44a94acd865a0cbc18c895495930cb418c8704958f0c8c38f4ac393420fa44d14ac19ac2124a517c32d065e205a283c0c10a0d289e5178a2682d301046b6406582d2019255fc42f03f12a6e1478a9a94bb031c52e4abd81ba231a159c4a505652ae60b28d6489a30114268489b8572226a25fc021097d28ce2298a32878f11641e34a57842a333a18ac35b0629292e1048a4a94730fcc51c41c980ae07222cbc4a314ad078e0f18596956f079464e4ab588a232d2559c42f07a107ce0c781fd03e504460748110956331c463983e518a92abe1ae82ea955b08a411381fb19492aa61b0820d0b252a9606d8207094e091a541c31f064a0cac4d245159506119a267c13d0a2a133a14bc29715f1002e064800a84df10b41374aa3826a31ea550ccfb00192a6e14a829918f92a660b18920952f058c696440f881e356a54ac2b105512a461108b98951f113c6584a8d840a0562545c443150f336465e4a8387c61612540c3a106ed29a621d8a68801705a400543d38962296a1e7c3d308420f3a53fcc510292318253ec4a30af129ee21f849094f3368c1544a7784263372236c0c308d929d60618d1694e7079426e450983061422538c2db0625270622789c094df08546678a6d845e29ae24e859e91c308344704a698416322a533c1e509d129961d083d0818b030c0628cca94c703940b5803894c308046454a5d869202a2034c0c3009601a2520c01d0196338a088c16302210f1e1c084e50a72129423985cb0566290404381bb05b610e418682a7192e0f1c219421983f6086252dc47703f6122a52bc40506a7115c1a941c9839223a2529c3a1075d29461068154949f08541184a3f947e0902525c10102ad28fe0bd80fb02a528d662a8bcf0292318a120c241146a1732120ca1d0481096e1f685ea8483090412d8a25941217aa1d8c457076128261f686a48d2f0fc434e468d829a2ef212dc133095a2824256825b040e10d451285db1916285a339c6730cea0db433f425b826612b412d83690d06326c1b5468386b60d3a12dc133095a096c64d820705e604cc256808904520e2412380db17fe31a410b81eb0b8a018c5f3436b86d61a0c1b7868c86d70dac1ba86969467108c2278389046d09065128241147e28ca520c2db0702116418840e181c2092a519ca41146628745254a4d87e21a3a525c667066e16e251fca25048228fc520c365040e15ea51fc32f0cdf0fb43374a3381b6159c50bc3f3142d09061208a32947703fc1bb4a338bae287419785e0848309042d18a1d067a1782120c241040e016405b424186c61322099ca2503c20904519862903be04cc1b28a3b0b4504ce0ef85a3026628ee19b85d6826707540ef8439040e04cc2a8457b887215ea51cc3eb0bd128de07e8152943b081c50e400f88ba003a51ac3ed0c6528ce0f0824103be0754103855101be0fb42e0833d0d2528c65e8814b183d28be0a58147178928ae2c385231aa5289e5da8149183128962398a218452003250ec3611437037c05a4a1787da1972508c357142128562268cb6942704d41518c5917ca06a46134241840e077c0ea85c30aa208e412080df001a1a5450980b700be10e42454a1386ca0cc433845518aa202ba508c2dd0699283e03081ae8c2f082430b4629840a18a2505c20502a919961f685ce8c87085c3254037857200da12dc25b0b9118e616f8383046d171e2e3860187da1802317c69f07da179a314c17b02a9185e07d81568b2b32bc2ce456988761652159c381072d096e1f6861c84a70b7c1a640898ad201b4039806104a6022430b825b0902120c1594617811201b42b48061041e088406d8567015e013c02b86170c1e0fac30e46178c2e17dc1f586008c2f110c0c381990c23137c0d744cb8cca0cbc341425b84b6081c06d8246856702d404380b684b7331c12d820b00ae183405780cf0c2202c4314425b801a331c265820d02aa055c306816f01da096c3148bc918ce2b54245822f06ce14f429182b31aa617da308c611065e185a314c63d065e190a306c36101ba02d2265ccc70996183431e832f0666)))) (q (q (ReplayFast.packedGroup 6 0x142e09a850a909f213c4314841842621024aec211026a22aa493cd2b1325230619c88c0917f0ddc217819e8f3f1e8c197879e8ff71eac3f4832d0f911b0636087fa8e0f1c1c381833d12851c1e19b832f0e0d218e45f821710c50b4e4ae8d3305a62692482c225037d164e1b08592914725a44af88a2861f01ac13f830e9117015c0d248458426085442248299052222a40bc817120a244c1968926902f205c199832f120125a64b489b9065a27d24afc333065e257a564c21303d91bc610886f0895b2b242564d3d98ce0d245fe484f842a084c4274d03896e1672285cd530426142a515ca2b1ab52bb65768a7a9a0334f418e83370e6525266818d008e1b25243868335063e25523ecc2c9010d1b063d68327067e1f6466386c09a83350419983370d5935063cf833f0d6134fe69f8333066e1c2a69fc947067e1ca238fc333067e1c7a69ec99906561ca268fcd1f06660c744a94d1f928e0c9c4cc4d039a061ccc18d870a9a3711741e64d03866a0c7c4a94d0193321ca419489469293266c395832912911c36386831b0e69337e0368312997f07542be4cb98702165a4fdc05f016d27a62ce8bd0939f29ac24944eb842a13ac5e848e588a223da40cc08704020d8423b89e88ff30d9417546bd8e7e0cac4e140878d7a021c47286bd0ff2021c40c89fb065e0c8c19e89ab139e331c3a54ca18646328240cccb910321af40438cbf198e0fb419e86b8997f206435e808707da32fa65cc8190d7a021c1f68cb899430cf4398481f8646265a40cc0870d7a1fe465047f187de1ec23eac3ef10311ef61f787bc8f8f0c744e546bd903e1fc4191833d065e0fa41f887d50d7a331c3e34c9f8d9a331c41349ed896235523f8c7f9010e27b43f84c998306112425c4c9583be15f263ec46119312c161f6892c8fe31fc41f689fa8fef0fc43fb49ed87e21fe43fbc3e90fed133e0ad84ce8e5f0cdc18e872e93b7112422689ca91cb327c4f6481f87d2207a1bcc0a108260de2466c27b079d20ee44b821513b5202e0c1805303311d6e3ad83ed10751fe60438cdf0f6903661b680d88ecb295c6628c968ea73334380c8e5033115be0ee84e8895b12b44a083250e050e663b2894d063e1c1a169c33b1291063e06886b4810f063c2328086831f0b4c0c783990f6e20d21ccc3990ade097c68d456f831e1eec38082d30952043c3db8827063220ba0c7c399058e1eec16987530402063c0ee856e8f6f08044054399810e080423b8c950d261c043d78399065a1e741f6893c87330e6415786928ecb0c6c19a872e87330abc38083990f5d12b6190833b0e3d0e6619683eb1a05076625681d919390b4e04382d3040231f2169c2d31382021a169c087040211dc169835b10a10b4e04381c108ee0804043885106ce0e6468f870119aa1fe458287af0eca0fac1f6836d05a6060c224878b0f6e233452b43999a3e021c380820108ee21441b38cd50ff22c143d78d010eca0b4c1b681830892295c2cd85230afe0e6464b4d3b888a254263ecc7d1949347e349808719bf080423b8c9586ce2142043c087192a1eea64cc1d119bd32560438c95065e1a4a602c27b1809325638087ae8ecb1d941f983eb0ee11d9643d83ed0ec91ebe3d783f307d61f1a3d7c97107da1eba3aec7530eb92c1668f83eb07da1ec2043c08708ee08041b38a7c92bb25746994a2f865e0ccc19b870692bb0cc419a895c9147269c19c894a906f269c19e872c9053228c19688708fc31f844f24087960a0d9c1008d1b194a10c40c8825306ce080405b80b5192a021c64c48179a762432406c80d102e20dc1968828901b34f45178339101934f64088333104534ee19c88fc9a6b220c199886a9a671d14386832d0e55346e1008d1a960b34bc380825f159b34d45668b051a6534d669e8d3b1a6934f64ca89a5064e250a69dc31d0666253269bc27d079d34d64ae831b139134ce4cd8321129134be1b382b68d8f1b1c364832b105534b6123812304911b1e19e83230d8d1f5e35f83250fad34ae19e832306721c12690c0e30aa1264e4c9832b067e25324c9c707064e1cba4c8c0e301691fe63fc83eb07da1ef23fcc7f907e6264a3d9c119047d1c063d98365040211dc690826304c21c0442887ba8e0326441f58323067a0ce449c8cc70e01264619e833919fa331c38547bb8f762642685c3651a1534a622f811307420f32690c3651139347e3ef83f312fd29b653684929a3b0e8413f4d1b995e0eba3d9ccf90d271a4c1f683eb0f65346613e83d09a2b2f4410a8a6c9a27053c64b4b0d85b62c32687c3ef10f534364bc83ef139d342e02c82ec9a0f0fbc4f64d0387e61ea2680c90907e61e6267ec3230672254a67dc3f10f3133e61b18cf784c6227267ac327138533ce0278cbc90f30fac43c4cf187d625da2c5c36d0b3a162c66e4cef884a0f42261c4c308cd33ae0c881f899d308542844c9b82de326a673c32f13d9298623b8a6087a70d9c1e94ce187da1d5a248c3f7088a12423f0c3ed0fc1332e197889e996f105420c83ca88f711ec2c2439d873a060c22583e28f8724443c6c3ed0f191ee63e187b907e226aa3e1c7c307d21f1a659cc97029e08ba657c42f194927fe4ff83ed0ff50e661cc80ed06ed329e2298cd098a70e8422f8c5299430fb43f84c9f87da1f9264dc0cf0465325e0c1819698fb) (ReplayFast.packedGroup 6 0x2ea42d680650b560b2c5cc80e30b7214045ab8bab01a60aec26c46199a3a2d3c0f081e503a616f403681150c322cec5b981a900c60eec5cc8677175a089c31c850114761a1232dcb2b17522e8c1588d2f03ca074c653806d0b5e183c32d806316750dbe35283e90d390c5632f826d0546284434541b58d521a740da8695062a04341c383591422197c136867104b22e8a18acb4f175628ec1b7868b062a19f268ec4e908d6115420381151a232eb41dd8b728b7f1a842548cd50c362e4c0f285bf00da2cec031810f0cf133de4e081c1080d2c2e5c18ba9175a0f943528b0b0d3d337607d862484df0d8c131826f05dd273e10989cf10e1105e242841702193366314824081d70394075819699af110c66c8c969987037c1cb4cc19a4609e265fc29b15f93256221849a95cb26b457289ee99070ccc641495992b22b944a24c8386722682172c1d105c932060278c8098ff10742438c7e9903121424380b698ff32940444c61866e1cc2622c4850836310e1a68384987b10e41068cc08ad7129c102821d0ad52a3607e8a8c985b12841d94bbd809e16625dac12b025a00ac0f34b0f803600740108b3a83db085c0c381ec95db14740bb4541838e150255ecc65077a30b2550c03b00512a3e0e58113025529ae1b182ec949f29ac5274a7d94f6310c63f83c1190529ee53d8c3d0772311253dc3bd07763202531c69d0bd603cc3014a3b97560d245d441758292056c0ba446f853609f20f7c18703dd0f7e1dd8a630a1a11bc1ef4a3982b631821f0c01d003e06c216ccd1107c20b640234a1b80d60272278c04309e200a2509c36505d9280e20283ca9293036c1038c94920b077464e454383ba03fc482819f0906150c1bb4905885e0dda474c05d11d11fa650184948f93241435b832f0d611afe3e487e906621afa482c33d066e1f0245ec203117923560c084b11502330a45fc1c519ad22f60e2854091171124435482987820eec6364595889216546674031857200840618d6909a600c2406c01b1afd1e2e15c824f04e5155e14d855682d30e3c06081688e03129c360c2070cc310e46604657820604b2033c4470b2a34e2001c00300cd19460c283e287ab0f54014464f830e08440d6463b840a2c3a312c20b111517d61018cbe8afb11cc53e457589562af21e3c35d078d031605d80c48ae712945474527841222f2265c2090915126e2ba846688c71294239848a884f1c044384347874228ea172c02b00d6026a128cbbd128e0ce44d141a3886e094410580ff117e0ddc0ea81db084e10bc2c981a300ba25a41b3899084a30c2c0c982c903260d9c67b82511a5e064a128c19304a210b42b282511a3a0e1c5da8acc84a3064c043846306ce0ddc4c980ed04a218ec2b9804f101a205c45188c10996066c1098aeb0a42149c642849b19ba0d1c1b682e50ccd15ce07680af019e203440b88a311820614109852488c70d9c10384b1191a0ebc13180b501b627ea1d6c2010a6207d20c9c1930617083456e4267840e037c2be4193886e350c133819306ca0c2c54080ed059a12bc20683f51a6e00b423185730c4a013c055839706d218ec2fa819b0a42321453d83ac8beb169419f85f48c771aa430185eb0c6a192428586a48c4b0d942cc89488ae7164c05a84919542027a231c20714350c2e16688290327064c54083a1022e102446a42e785ce0ce419e85ac85cf16e419f864e8327350c1338365059a12bc69b84370326013c17380ab072e0da418586a9075b171419f865686171eec18583ad07ee1244576859b07b6148c31288610be90eb6328833f0b7d0c2e2e0833f0ca50b9e2c980b5047600320c9cd430302064c1668267155e108c216843106ee045c09189048327099c1b2889d0ae60494091809f086e0b342c9826706ca350c257811701da06040b783ad14720b9c0558193072e10cc1b4834d08c60c2c111863b0d820fcc330463b8c7629bc2e486090c3a142c2f7463b8f1618ec323860b0c82284c3114a3984ce0b3469b85cb1293252433e86550652170a4a4c64d147216ba326c32b067e19322b9c18104ce0ddc21681150722079c016812e87230d942b9426784ce294c1c8882905991dde4678776905312bc661439184ce0ebc210842f05e2350c0c08117024624146a6805f04ce0ebc3038a5305e203b40b781811052353421080af0722252438683ed1a810e4613f83910619353613382f10246045c0c083af084210bc6a1890504ce0bc40918125030205bc0768d4310520374044809c9a970da41cb46cf84261b3a230c46100d60c4a6a3c45f07a120a64068817114633a44144d43886e348668d808690c708543b28183071e1492414c863105124de1b280b700b23482456c8ad126d34de02c8d3581ba02ba699c20b01692c661098b191aa534ae19e896c8faf1f5c3f4478b8f320fac3c54143811a050a68dc4770402164a423c059108d31260a3822e919f0fcc1f688ce8eef1e0c1f5877698230fcc1f6890893eb120c05c468d98921a3460849b9944e312c5df814d18252696241840c9327094c1c4834e91ab346c69b48c19182231419988d491830cbc460496984ce0bc2023c04700cd218e69a833910c51496292819692bf10b41a648fb88921dd2236c30108d922b647d8211115921c6109823090d7325c26f877490c7219c435832f10e1)) (q (ReplayFast.packedGroup 6 0x28e20380a2819307ac3118609042a18da051c1150191012608a8049014603265ba80c916f20ee434f40a3877a028a024c049018f0ef434c83bd07d21a7a051c9c10d41012608a8b4501462ccc03680c700922cbc0458b6c818f04540518b3300e60bcc04481e9168a2dd4086849916ee0d2406380d4821b04540518b3301121edc2df810316b6334453140a3822a12340888b7709320bf45b48b4516de07ac061804b16ea0434143878b0a8e33fc051410d851a270432a40d596ea093c15c8b45015213cc27c8d2501aa0432088cb4501862dd412782b906020d241be85630ac234946d0810d84e60aa41438289055e09a45b8403d822a00f422784590d4201cc33e83bd07722ccc5bc8301092e2dda01ec425022a2ab40fc80170c3a1a7c3538633077a085c5b74017811204542038017007a03241de861b0d46085c31840c996d20f945bc403d96fe0f945d04017822a2e6c59e8b7514f606a430d40078a02001c00b842508be2ab200bc03d0192005c03080070a020194086842d085e0c5c5568cd505fa19f2086c03d0192005c03080070a0201941e8810d086206e418b8227045218a43db8ab514c6040c33e830116cd04361e880070a02044201ec0070a0200f40da8236807b140400381c3007a284423a810d0712105c244834b06b211740f1842f155a329411281cf0c521a74338865f0d4a18d42f58259026a2e020f1c3d1086606e411386290f69070e1aa834d036b108c216843107a204460898aac807b2844135826d0aca0d6416f834f05960e2200bc501076e019400b803d16362cf40648345142204441c481b516720b2c13541b5849e0ae414482b114f209d2088ca11068a2cf412782b916360bcc16f82790aca151c1368da1152a2ce2064c03d0a020e1c1c5806908ba29c416481b4807b001c2808065007a0bcc22e830701920e1c034838d0d16044416481b505c20a9c2cc8269045a0a1c1a0855d0a8a1e2c5ca41b580ca09b4150828d0ca904461af835d036a1a92064ca1104a60dfc2b2848104da32c415086710d2a029e1968654807b01cc1c4838b037a0d544af8d46802f001c2808017168e2e1459a8b870692029a00bc0170a02001c01e81c3036e2e5201ec501000e029c032803d05460324039845f036e11ac35240c98192029e0538227155a01b403981e3086208dc34540a788be06dc0de8d47085a08dc235868a807b019412782b9000e14041db803d014e0aa42a98d251a9209e413a82f3051201cc0d381bd02222dc2053c24f05720edc0648073014e14342a7827505122d341a48ba68193093c15c83b705e6117413c854d19da029c5568431061900f6032824f0572001c28083b7007a032414381f304e903261a280070a020edc0328269019207ce2a68ced014e070e55680730862109418640c9849e0ae41db827905e601cc0db82c906d62e5a053c1a7037a04445a2834916ed00f612782b90552154c692828d04e9005e0328b3f167a093c59882bf06922c6c1db8017055a0aa415782b103820c5459c4017857e154c69282f904f1001e2808065002e114401e81f307f6070c2af800716622cd459f8b3d0692029c44d8cf71685029e1a481eb0aaa13d40534069870e23e41c5400788a200f41d581f307f60edc0038b53170e07ac034854719fe278a034cbaf049e0ae417e8278800f032422883b7057e0c040038b51170a07ac0b2806904f209dc1268287174a09ac50888f7161a19ca034cb85165a0afc01085471a4a34c46938921007e2d940918b8e800f0edc25f854719fe001c32d8b1d03d6012c52e4007897e152c2098ca306020afc0648b4700960d240348007042e0df232dc3b7097e349415f80c9004205940df8d27007e2d2408e8409079d0fee1db8b9b1696070c59b81bf173907ce04481f5090632c20e1c45111ee003408683890902043a0dfc0c300960d2425f854719fe029207bc95d0bd900f622881d3037d005e28083b700ca1aa432d801708be33ac31a8113026607446a38649085e084c0e18b9b16fe2dbc03782b9049e2a5c1798cc0802f196c28086a9076e019430f84490266192410a8b2917362d2c5bf82b9002e180c0f3818300ea03dc07685250a121d94435803d02b611b207bc01716c2146453140179736093c15c8b7f1652187c0ca81f303b602242e18b3700c609e42a3854d07f633b454b8b6f023204745b08a27002e039c07b465b8a021aa432d845f037d196e30f86390c32192231cc215172118662dc8cd8837f044c1e8842f037d16fe0ff81f48267072c09985b983f607d2280c9c106dd001e5a38b35170e12fc0038a5c89b32c8c5ae814d16f506d6338869d0cbe09b412c82a31749019603284d9036a1014280450583d62e620dac1b50d4914065c18ba9175a0f9435241b597521a740da82c90596197c18a865504aa2e8a26cc45108d611445c18ab503ca07740e98501023a046426c8b8d02a62d8c0a385a28a030edc5a78b8316e60f440748a97085e1414698850116c6040c0a281f715722a42280cb8301d22d3c595814b15322ae40f48a9089b3074c0f2806d16762e0c08e8119171a054c5b181470b92018c2ed88f900fa038c5ab40658b7e0dbc68e865b0c320f640f081e503a601b408a8b3b16e60eec5d6806500fa2d5c07182c9059609a2032cb8301d2058c0368b3b169e) (q (ReplayFast.packedGroup 6 0x31d41a4861480d318c430d82130a11005e1bd800514ce079400b804b8096089c0fc81f5084a120c11f404b822233aa00bc1e514ce0dec1128cd50c6e006c04486210422319c6328be9189e2f2414882b9049e030c025803b00260f5409b880c800b0dec0028551015e120c100804f00be334c1108a11138201a4586801700da188430285c50cfe18dc0c3821110c21134031861080db01bc03685a90c1218ac316821504d901be036806f0b4a16dc2d385b310c20dd4580852080df084c03785ef0c2a184c051837500f62fba037c21300de17f413685fa80df112443080a30a4201ec2948774802f27042f985ab0c16188c325818510c2137c508848d0892085c03481af161a018c31f400586f610d400280e311f212ac1b0806f19a604e44e083ad1962108c21e8451018e04541c5801701062abc0558394814706142134083875a017c4fd820d0106168c1f685c08107101c04186330c3a1a9c34f86470422028a09cc573044d044622a84e9047e0894241851e821b0eec1de89cf00f62fb2073c01b18462fd45dc8c3717c230d460780e70076004c0258291049e0f52051c3bb077a273c03e8bec802f11442298407002e30fc6148c39188e2fe40f583b90c61005e20380170d461a1c1ba8678802f00c453d82bb002e2eec6208bfb17c630ec01d816500fe11b200bc3b907ca2fdc1a48688800f005c66a8006809318b409a8688806304e41dd83b91849001e0038111146e00c400b86a50d4217ac024810d0c6a04d40e180a303a2049c64982f0821b00c4088813d002d01260038111146e17ac3528031002e04f431a81350092043408c8b7c80930484024413d832200f420389a5194904e662f83bd1855044600b8cd502fa2892074c20d0aa102a60c881f6814730841de8c508063005c6298006802f001c01880170146049454040a38302028c54081170271028e54083b1024606fc30f86490c721aa200bc031000e045405480e9022206d40dc801702c6048c051813d038607840a585c90b9a09342e741e196c60ef45ad41c397060ef45b440a3837218c430d86450d3e179c09a821116fd005e07481b50372001c01880a9080e028c00b8b0a836b001c21b80e91a41058e00380310152045427486a116da0ef45c94111800e00c407480a90c32090411a81c3036a3292074c17d006102a6054863b15be03f4094842f0842055c0fb8483047e03a2054c125025206041bb842f084202a423580e98442045430f86490c6a1a841088abc815307e411384e9144900c60038031022208b40f080a901d2086c5568425196a2892074c22d03c21edc107822701d2128410f40e9822a187c30185eb0d42112c0c180e901da049c64b85210a5206b41de8a7f179503a65da812b005a025404b80ae8153001c0188111045a07cc3db81e9022a083c51b812d01da058c30f86030bd61a842258183192e03a429081730a52283c05441639382078a054c0e9015204f659583bd164103a65c683bd16d502a658780a9077a2da45ba8b45166605240ad82b914e902a65878ba917062d3c5b98b3b02c603a40a480c3009617a409e84cf0a260a9427a80a8845b088454681b883e7044408a8031041e001c3db81e30436182c2f986450306112c51b812d0b9e03b40cb85210a5206b41de8b83165605245c641e3822200c41138aad036b028c2128cb50d4104460188007086e044409c8a370372078c0da8227037e17ac52984b114b60ad41f9865e836b06e410d86490b9e13a408c810c827329940da84571559044600383a1006208ac11384571405043626c810d163e051c592410d8292052c5af4031800e07cc08682370b42187c352864904a604440448635045a08445a58b7f16522e6c5c58b37027204d401f82b90186012c01880a1054613d405241118b7e04442f58a8102322df459381491711094e35286490c3e1a8408a824d0c6a16fc12d424d845a08441de8b6e846f270400381bf080e12a420640a3880e04540518d10837f12a40df4017802e028c34f422d970614145a740a3877a028a0dfc3a108a20f443d98a80821b043425481bf043f087c27441bf845a09341298213046e051413985431372171c0768aeb0892084c076812702361d944358c6518ce2af40df42738c3a04d45df8c4b029a304c0938c4e846f08b41268237146e172211bc2370952094c1098089146e09cc063821f047d09ce03485df04e600b40f28d3d18d109ce015810f0b46176c136c06306ea2fba129c62104a628dc2f6425384221a9c09a8c7b177e312c29b814d195a304c64b80ff0c090936254822d046e182410f84e9047e18dc2288215022a2af4318423783f207d4212842f090608fc0938376845b07cc3238a370cc9087e093884c83e716e4505824083c7046c540410d8d4a28dc12d4007821a001a0f0c1ff02a9070e10d817b04810436086836e8373090411041b5884a2aca088c1f9157e33ba086c4a9156e12a448284a9193a00b40f0810d00be33441b28423053e0a9a086c02d01ab02bc16580e2818f108c519806586aa0d32024c11b0d1900f610f8cea800f001c01e836f0942334a003c03d000e012466a86a08093012401e800700ca0ee40638cd501aa18a43fb40d58d5218d411286490426101c5d040c799aa1a72024c03d19d60864298403d800e019401e8049018e) (ReplayFast.packedGroup 6 0xc4a1a2c3e919f50cb619683270e3d0cb6196832b066e2502196c703063a1c1218bc4ad0732250c391832913290c561f487a8838b08740e24307999206b206bc0bd01ad00de25480368603097c178414982921a32110c22106a1089e1088217120d05a614a81691a8a089a17cc84510ad0b4e1f983ef0fb90b360ed8624857f12bc64442bb87de0fa44bf42b7992e33145e842b5841a02ca158c3e913cd042e0e3810a83d731ac62a81eb1801091613d8a648413082407d8540838b080c0c688bd038a356412242ad95060ab419b833d132908b61168bc7176e051c5e042ad95062724541833113350aa615487450e560c6439a42a985521cbc39142a9865e2b1a152c7110e2e0cbc38e42a38966081c2c842a182b6052468b428d85b62f5213bc47506b210ec265427584ba29aa139c26110b20ba2136c4210b05096e211839084a70fb43e7424d835e0bec667424987d223b20f6c13503d908fe58a81a2847b0fc43f54237840211dc33041b581fa2a0209ec13d036a085410b86e2846b081c124422d845a31340a58c1a845b05340a48c14845312044fa422780820214013416782ce04fc28b8400844b00145d8421f85a61c1c517833f06721c8a0fbc1f70d720fcc38c41f987e21ef20fbc3f103eb0fbc35741f3866e0cf44d041e392460cbc48741e1921e084c46b41c3915224bc10888f4837f06fc42e8217117106fe10a8213109506d609e86f10dfd04f609e86e0833b213c456419390b6085c45b41658f921afa0b1c02302ad054e0a983bb077a2c1a0a9caab07722a7a0a1c167080504f636786d08273084c10a8848826f264c1c3412f842a2102088c8df112a084448d40e987e61eb201dc4471a7500d6018803a800b03a418580c7000900c61d0840508ae00c41e54005822203a41858035000a01bc09782c907b618bc01dc3a1080a165c22b803b07950446074800508ca04440d1412f8ba20fb4329411181d2020e1638083146e01ba041c2c7010504361f483f10bd1035602e80d481d3001407483dd021a0fa4329410d81d20b1c07bc3ef07d21972074c0170bca0fb434d40e7822604c206ac20b06ca02da064c057016d031e163806e8187040c0118a50815b02b418e832f0ce902b633183230ccd00d60568617006a02b4699836700dd02b601a80ad01d2171a056c0ad032a00d407480c30b460fc40378cf90b79030e0028195006a03a419e80bf05ce17841638a16817f0b2403740ad832a00d402f80ae814f0d8423140a384c2152204ec35d0f0d02263168627054618ca036c629010d00d604480e3040e18a4036806f06ce27ec05b857b006a1242044c06d0592022404e80230a3201ba04ec08900da02745288102813b0b240a9806e81130b241b084370112118c04dc20d00dd0226164806d000a11941658192810705f4037ca17099101b621d87b700da038c105836100de15f4112800d0b2501be036820b01c60d8405b805d05920014037808307de1962041c06d01c60b24002833707de16ba037c5bd066e19aa036c203009222fc45e80ad087601b403784b10ad101be00681431a0a00b408d829d1aa101b605f823c80d308a430c4007949e295a002c069000a001a011c17d020500160118069000a01b413e82db17aa0dba036c36305360ada01dc45707420f3421b84730946294c540840d02320a6c1668557056a049404e809b0156102a011c069000a00ec3528695004619c41b382b70536029a034c0050382329c142403b800a00ec47c88e5050900ee1648006806f05f42064031880a1394165827c80470fac32f40078cbe0fac3524005800a001c66a81c7031a149c5124007807600143db81150092088400386350c4618c40ee84e90c6e01bc55e4007800a012401d8007004600dc32480310c8901263db8a3e806f00ec08a80050f6e022400380230456088401b80310c3e0844225804903b6170c03480e7021a0ef43548bed00c601ec33e8c0b0a72038a034c00503b603fc0ce869d07b2035432a4049800a00ec08a8007004604bc07f80fb009500c63db8221022a0774274812f00d203ec03684a9047e114c063838b080e29f40188c75069201242ef4037800a1edc11582210076045400380230d42186c0ee8211025e00dc07d85e7026a1a7a01dc005007607741d5406980d2190c305406980de0844310403b876e00143db80070c6a01a430f8083079e028c06182410bd606e432482110d4a04d401bcbbf002600ec62c803718ad030e07d8527023a054a051c425085e0f2a041c00500d21edc30b861f0c6a09042f5864907ea101435286a9026a07b46b08bd080d3071c0c68527068e012a002c005002f05f45284005800e001400b85ea80971a5c2f54017800e2824002c01703ca001200bccd5002e0dec274804b044e01a4311864b0c16085c5fe406987560dec66a84e9044e012c00b8023022a04c4097816f01da01a40be8407006201b403780f70c6d01be10982150c1101b660183bd17e901a62ff80690d45005e1bd800514ce079400b8cd50c96012c31182250c1611ac10b8453018e0e2c31f8aff0c81005e0028a6706f607940258225002e01b42f8821308d6114c063838b0bf62bfc2fe406d802e00140118cd514ce0dec0f2804b044a11ac2288453018e0454203838b026204bc0b780ed00d200c453d80c90a12))))) (q (q (q (ReplayFast.packedGroup 6 0xd844fd40b181621b1419786c88163110c233858f093a161c291846509120fac15240a78886001423385870a460d9405385a5087232f40278aaf08522aa2053c0a70d921b1c19c82db0d860a9c13083e90d95029e22184670b0e148c65e804f05da166449383e904c215ea04ec443000a1644233858f093a161429485870a460cdc04e812f030e02c405384370b22110c00284670b0e148c2c7849d013a151c0c3c33d066e208c24483eb06fd029e0028591013a029a058c0b1100d04be22184670b0a14a40c38211035e01f464a40b1866e32f403c808111f602c446c83cf0b05029e19b8bdb066e110c233858f093a161c2918480813b0cfc1958443000a164423385850a52161c291820d08720d942ed85df014e17bc04e812f192a020403e8cbd035e061c402409d86ca0274051804f197a17ea2f7c43906ca15dc2efc33d067e0cac2ef8811129a2ef465e45df81461e1c67986c68bb70d9419f80050b560b2c21345ab867a110c23385870a4616ac2cc804f197a2bd22d5c33d06562ffa2c8c5ab066e18f419e833f065611941b285910bb60d9410682cb0a99164619f8427059616422e7c1830b9d16462c88365067a0cac2218005101222dc21289170b32013c66d45db922e028c4804591867a0cdc2ed8591059624322edc33d041a2b7421c847715522be22e9cc1f13550d7e1b3835f0a991746111800c8b9f061c40145c787da1dfa240cc97197a03b4027848112dd17161f4886c8a1b10ec28645c38fa22a8c46e45c187d233c22d0c5a10fdd16fe1f7871a8b7b0fbc4bc45b98f1e0fc448c45b7840215322d4c27118b912b6467878288bb0fa436e444788ee12b2182c45d06090b6610d81b8837706ec039424d888e0932150c04d05b100fe01f82a0829305bc0a445a787f61fea2d0c42f11e515de257857687f71e7c1fd83390f8116462c8833706661bca2c8c6f5067e23f22c1c583063a0cdc37445838dce0cac4694257867e0c9c399425584ae0954388457d86660cfc39643cf894a0f3a1b7c21706dd15ee65086bc84870d94121455f8abe0cbc19e86d68ac315ec2b088828af70cbc191887e8ae70cbc18e882a8ad7224419586dc82f708140bd80e08ad31d3436e82150df513c613082f082bb0574278456587d226da2b1c3231331158618e888e8a03140419787c684430e0c11044c9931613222afc6db066e220a2abc2c50f6913964d9832f13e5137e27289f883e707cc26f413183020454098455588ba09ec16d8cde8aa7242c10888d08493092447545518aa21db41f487708aa30fb41f888a6848b1174122454d8afa068a2a5c86f07da1d8a2a4c93107da1e5a2a3c477155115161f588648a8715043ce83eb0f5115061f683f312790b3607f82cc8a730ce434945378a4214a46544531864e0ccc4cb452d87d21002293c33f06661c9228fc20d0af1145e1d08d1889670d842598caa8a2703fc2a0450d8416164a284c96507da1e9a283c32f063a25d2282c2611a1514064d38323133913e6349832f0f5d13ce23281a281d303a449f43ab85920eaa265c4cb18c2265a0fec47703f913ae1f5871889d30fbc1f4898c89cb0fc41f487f289bf1cfc197872489b70fa44ea44d9840e27b2267ccfd12b5132640f89a0885b0cac19f88c28797253c18e8944860b10b418283ca875709a41d5444b992604b21a2c345099107360e6844a89970cac18e872489932c143ca40e183be038225fccbd04b5113e22789628167082c1b080dd00ae02ca1e8c3670169019e0318066846b12cc06f823481c312cc070434b90ce0cdc36942278696103a097c12f10a604bc11388ae825f0f44108812f10e512b661e8086894311cc2518c3c892f11cc38041b9843a06e2248c9630e120cac4a74489992e32f4076804f0903238464d815088db086c2dc446b8402298420e8ca483fb10ec0fe446399aa21a222dc0ed15e1115e1f68966884f005c18ac42707e20c5222ac4a308e629a20e2c45b03891136226893b07d224f2227c3e912cd11361f783eb12c1112e10e8aa4887b0d9c05b434b86d20d2a219c8f708462aba218c183089208545e8859b0b3a13ac29184b7126a06ba217c211189231ea174c05d04160ba421881a083fb07f415f442792c20fb43d24425830e06143ff442184c232c4240889c882712a44264151841a0542205c14717650ab64f789d1063226b2154c2ad05510ad606e836105690b7e16f8386880710e429643fb86660cbc3d143e598e620a461843db87e20fbc2e942ef97aa10b41774307860e08c21eac02b14350f4609788c8876f084c1db43cf88b20e0411043b7846235746ad43ab85b622d21ccc0cf1a9507be10881ee86ff0cdc69542bd83c226ba0e1c15b09b506fe0df81c282d300540b44143857a050a0bac03f02e90d3e06a8936869712cc1a7406d943a01b20edc1db19b908ee0e5856a8027004c550408d800a08ec0468ad0865b0cb43864095812a00b21a4c07d0a0d096e12d883f069220d4191832f067a0d2a1bec2631a150dde25b81ac84b7096c653882e84b70d2441a83250d9a0c64413825b19a10dd6106885086df061c50a436b809e02ca1afc25f15d10d5613d845d05b60c321a7c36119850d361af857686930b2c40a8349107e0c9c19f83330697327c417434991f220bc165881514e60ca4366434788ba) (ReplayFast.packedGroup 6 0x30ca04cc1d70406026412340b19a3e275c4da831b12cd02660d081bb0131028e1f487e4813b19342d983270b5901c623d846680b70cfc1938730806b00d4164809c806b00d402d809d00e2119405180b30162229a059c03500b6343a051c03500b6027403888931a6e0c74444409d80b600d44508071013a331c1978888813b00d402d88930646228201ac46500e200d404e80a3016303741b082cb0566068a051c0a30162027402d83ed04a61d9c18e8768816301c404e837d0145027602d8035059207f201ac05b006a027452583ed0b9100d605980b1013a0314051805b00e2001423283ed0ece1d4404381e3058e1d8424181a3030a00d4110876f17ce1daa062c20d013a028c23281e2816702c402d8560813b02c402d83e9013902c60518cf90146016c058832306720fa4448850f10d9028e02d83eb0c1d0276665888480b7016c164809c80b7285c02d80a30bd10276059809d018902ce09f805b0146096c221800508ce161c2918c9701da060c66d804f018a0e8c0d780b302c612b2059c44308ce161c2918c970b1e127429a842f016506be64b80ed0f3230440b1c30104de094209fc0a3010d031603880a3018a082c02b843d0f6903160b180a300b601c412d8075018a1f643da40c5800a335c22184670b1e12742c385350b42110c00284670b0e14d42c285290306336c66b801907c20fc40778783042207bc63d864f098606bc062815b027e12ec288839b054219420b1c0a3068902ce22184670b1e12742c3853519ae060c66d8019042231ec0e1822e8147016c2218071000a083423385870a4602cc21e8443000a119c2c380710146016c29180b30569028e18580710146331c02d8163130a0cbc4b8416380b6341c03880a3198e016c19785d28167013c02b84be8147028c02d832f17c9028e02d80a30ac6268a02dc2a50166016c0b1828d05920b1c1f683fa854b016c0b1825388ca076e106835e82c701c4059805b0592331c0b183e907da1ee419787e482c7016c0b18005016601c422184670b1e12742c38523198e0b2424483e903b62094197883282c7058c04e80710166016c0b1828d086e094c23282c703c634840d18483006a08842e7878d000a0fb42a48be70f21088622c822084a7016c232820d02c6078e1b382c70a99058e03880b300b6331c16483e903c5016e02d8163016601c423280dd06c20b2c15981a30f69058e02d8071041a1832097c2cb034503560b1815480b702cc03880d509f214e4097805b0f6a20042a1412f800a1ed43ae854319ae03b427840d580e2076c03880b3198e110c00284670b0e161429180d5025e094c1f5881b036a32f44c182e30739094e1f5896c825f01c40598cc7065e0fac32c40d593020cbc4b740b380e2035412980b3025e02b402d826314d504be09783e9099104be02d8275025d094e129809d01a9094e3da807103b6035606a825305b60b2467c82a485b7094c1f585f6859b25b4191896a84a7001466b80ed01aa119412982ef058e0b2456642538886001423385870a4632f40278cd701da035403885191a6a001466b80ed1502110c23385870a4632f402784f9030600141c88273059e14542848339064e271206ac071000a035412983e9105a0c7441242a58ae62084191882284a7110c23385870a460fa465e84c9009e34d20f3c531079504be1f4812f13860ce44a7412f864e109a06ac0711a6e03541f483ed1975035669b80a3841a0d3a04ec2cd00e3027403886df06560cfc19b833d112621bc44488a10a1e0d7443d80a307de229a038c09d00e203543948d3f065e0b2c3a140d581aa027403887331a02095c191870b0e860b142df82a50e9501c619e8337067e027403889470596268a038c07101ab0274221800505b60d9406a82eb04b6013c5434071866e0cac04e8443000a11944cc807108ce161c29180d503ce096c65e807917d5027604e812f04a61b5c19986d30abe0fac16286d484a70274097825305da0a341f586d485db0274129812f0db20c9c3698323054a1b6a129c09d08ba04be04e833f066e04bc2af834b07d60b1443a412f867a0cfc04e812f04a60a34176835d01461512176c28d07d621da129c33d067e0cac43482a5111d04be19f809d025e171428781fd87d221e2097c3e90ad502c61f4889e813b02c404e83ed0b4502c6058809d066e0fb42eb40b1813a02c409781fd051a0fb41f586ae83fb07f41f686b307d60c8c35782c50d6d07f61f68ce4825f027405883ed07d21ae2058c09d06560cfc19e80b104a60d74097828d0146150a097c09d06560cf405881fd000a04bc129846505da10b41ae85b685db0274195833d01620a94129c253051a1a4a0fec0b1067a0cfc195809d03fa0d7417680a3051a15043c442ed91fe0a961308859116907f61f6879281630cfc04e82a5062a02c4221800505da119c2c3832b013a0fa429a85c307d607f44bb4315867a0cfc195809d06c60a96152831486c71f3c1f8857a8163110c00282ed08ce161464285870a460cfc0588363078e172c02783e9197a204c41e855517a20fdc41c4363867e0cac04e83630f420fc44a74363816202742ab40b1800a02c2176c33f065602742dc83e912060a9628787b4830f0fa427540b1867a16ac1b18980813b185c04e40a787d2132a04ec20d000a164404e80a70162)) (q (ReplayFast.packedGroup 6 0x23da0b6c43515520b2410683a3042209541328ad9161205b2108c70b084e0fb418586ac838f109c1218427034602742a540bb87ee2c6204ec0fd0825026e04d825b07d20c2c419409b8c021d62046c249013a02ec477808d013502ee04e822701fa02ea04ec1c7013a230447741c7813a0a944628a73066a1baa05dc77d07da23b204ec09d11de231405d86eb0652329c46d40bb813a29cc477409d918a0cfc19386eb198e236a04dca730dd502360ef8ca7054a0c7c46d4065945a2c0c1458afc807f0fa437740318432027a006c00d05920b2c03282dd0c0d003601884af001a231a018c2cb011a026c002803105062704239800d086e12bc1b08d1b0a3e12cc10880af006a027462a8c71180230245e78c6d0176008415c81c7007e2ac42048c62813b01240e8809d00bd026e1c5808d91f20e040d1400d8592026c21b8395011a003213bc44514d9003621b84af07260032059c0b307c90356164808706b207fc23a82cd0af209dc06a42cd86b2128c257899285830cdc4d74071888201c41e1407b973e01ec60642b584260882152c2a50f820c2c56142b3842a29b2152c3ed1345004e1608012854311a4200426f830614dc65e426d800a30c2134c4051a51099e0028cd684a7083412983b684bf001420741db86ce083442881da816f083405b416786e2059a12ec25d0a7a148c299886084bb21c4129c0cf07a10036006848a84a327f41f583ed07d2263c3fa81db13ed091e024825a848b081c21b8473094e322a10bc4a701be34b2031c063142a165425b83690a7e2f4c1cb41ed889206b46818cce836b060c10a8752807707b401d88ff0c5206d43d0403b836a1e8401d89570946254c2398ad3129e10dc64883eb127106d61f68952807706d44a88217091a2b4c4a781a300760adc231403b836a00ec076824514da05bc0a8814f0f41091610a8869091a2b4c4a7824399aa068a10bc3f712a507e610983d7076e2f341f88c87081e130c02280c1147107b6024880e836b06d4569894e836b07e41d08adf10d206d420289570892254c1fa87a11a86230c0f68217158106d6024880f036a2554002824315a6253c6948cd710d1090e4a980ed1502090a0dac953036a090e1f4894e836b30b44ab8ab511fe1144024880f074206d469483cd0f4221a40828183195214ac2918c9701da03cc540894e81ff03fc4b940f7800a03dc0bf824305920d3c106810c8487072c2588ae30d8108e603e807f16b108d612f81a28453033c43840b981c602e2113c301025d08860028c8684230a1400286a10cfa19542d4810182021a92105c4b109fd08261fb825a83f3117c0898516831b141c166417f813e00d20a0c52302fd017602e8836813f00140c68141040e07e406d84b10806323c2c0825d005a027c11c800c831b18a40c641f98ace05020ebc4b1191906be20f8af6831b05040c682c7035d0636164814082ff0dac4304141828211b466c414182fe12c40a081d507b6288461e4141929205fc25882cb031a050461e418d83f2060411a820f02fe12c464383f51a0a1b020bfc94903ae25241ed82cb031a05fc11a820f044d080e1f88778826b0b9409a41fd8a56148c1d48c9683df060454741e383a20f520efc26d084107760248bb483b3007415041d787d20fbc38d897106622612048c09106460cf439941d58962111a0d7c465035d07160e283f10fe1027617383c7013904be28c81d509e204bc27c41d589e611cc251806f187a25a2097c12f06c211cc252851f00dd04be232812e838f19ec193865283872f5c26741a5822609120d0c6930672150a0cfc03505e22a040c081150896077c095405d865e01720c6c57d12960cdc38740a381461f9a085c10b0fad04fe251840506a630141c240ff81fe261a085c10b067a0c8c359410b8d6e0cac3e740ff863225ea048c9c706561d0a024c04919aa01242b780908093012410580ff01220824289804a81ff11540d2404981fe082402440ff8092063409f80ff021504fe024813f11d201243da800508ca067c0e481a0833f072428682c5028300b40a0419d87020c3a024c0490069064e232805b092104fe02481c70069024630b8049012207743db813f006a067411180ff000a067c2f5413f8c2e070a09cc13f0272064a0e7c83b12390716169897c8387012401a809103ba012a0ddc1bb010a01f459b41bb96aa01fc5ee407b80f62fc20d7c3f10b4d02461058090833f28c462d40c98192085c10a88b08193210c1098854812303241648091019210ec0cf842b0b25032602480c906ce069630b806e819303244c841a1858e087a0c2c3e913c904fe478892904222292088c13f0221058e224849306ee167209fc2f9042e2114459413592b2320c57241018bd604d431a40fb806a012a062c0ad0ce21a5418c867c81330cf419785b08093015c1638049012303ec07f87b480bb0cdc3a34049917a012202bca1d00ae01240e481cf0486087a02bc05d03aa015c10181a5024a0244114824a8123036c016405d80ae02442fa405783b202642588203018a153402b805d027e0baa02bc4b100ae0cb2062c09906ca0d9c13280c502022bc2062c09906ca0d9c13281a30962071406240998962015c0ea82e904ce0c5a02bc0db00ae026209fc429080609a2062c7b7048102ce05983bb077a31ba059cc2f0772) (q (ReplayFast.packedGroup 6 0x32045028093159a044c1cb40939902281408e8437086a10e416580fb1432024c506838f139207440bf4117822e10e421d8c8100be281208ec43508720aa4165832c822f28640458c811409044e0498a1880cb004c5678a93028e2aea011c03d027610dc21c829b04d5004e20481130026047c08e8a188027045c00980230506045c0328013007a10dc21a812302a605f412883dd0fd9048e0918113024b00145164117822e32da089c113022f004c011827c8227004c01e8113051e2c0a089c013053200f2032c013007a008c21b8419082a10e4089812504d6045c68c828100c9044e0118113025204cc2378143143e004c01e8149852628b20a1c013004604cc237803d02770a6414a8afc826704a4009813300790196032813b052e288a09dc2890522287a099ca43147a0a44500412982520402091c12915c1044e0028a9302962aea009c013020300145704013890e10746528005050e10dc21a811d0252048c5538a2d1576290c54981570202052c00985e5034e05fa07dc4c90559008e0c08437086a008c0be80fa8047008c242841d090e10e421d811318fa27ea011c437087210ec0be8005004604cc5498abb148601c40a584070bd217b42f383f7162d04ce0be8437086a10ec002802314c62a4a05fc3e9048d00f621381310266109c05f81a7007902fe05f842701ff03fc0d141338616109a097c43f001e161464285870a4600146a98a77179a0ad40fc80ef02cd02fe227845706161eaa01ec03d038d028e03889c1135901c607f80710616028a02ec33300b901c603880a3817e00f43dc812f065e028a097c0bf07e20fb467340bf817e042e006807081ff022401a40b787de02660c680fe80db1a34036840b1785022604c830b0132091405b81b9016e04ec0998088816f026409780b7010d026650e8017010e09040e6821d0476072c151810b092e026202dc52717b2172c02d413b8d060e0c01d4131826212a44268123193904c62548cf7081904ae0ff8caf15bd02ee22280ba8237128403540f789b6273418587d307da2752074cc79071e3032062c30b007a00d204ec7c3013a244c0628817010a2b5a04ecad5121e244404e878c818b003456b403d8946334c006803d018a01ae67c806e80bb0ce4152400f8076003c164806b01d201740028d5b001e003407b844d06661592074c05d001e00340028d5b084e0ccc1d589ae80d70b2c007405d801e00340d78441007632e416583c7033a109c16484e90a4d003e01d80051ab6046c007801700ba0a3403583390fd60fcc4c4406b823606bc22080051ab61a8c002811b001e017414680171ab60694074405d801e005c00281af0882356c0358339084e017426f406b847a27c202ec35514220e1a007c005035e11046ad846511460174272806b04f6003c16f8bc4823706bc220803d023604c41528333084e04ac3484131807a06bc220832f0672109c336812b880a0ec42cb827b119a0c140de8346823700f400b811b06720cf4213850f198e07da08dc017007a042e52685e081fb1e440c787da81cf123406fc9c100e902de0fd821b042d02ce4be83eb13b902c602487d4815b1f74053c3ed13b9021607e822680eb01d43f183ed13cd01d6158830b13c101b634681490296305a01cc053054900be03680750c5200bc01c808519b2040c0f740859926294a01cc02f0302039c66c402f830212c4206802f0262101c3148181043a029a017c18100ea00e411581810c52021401780ad05b21362056c11b053a101c059408580ea00b201cc085025500be0028c63179e315451a815b02ea1e043f9851d0a3604ec6a484d3007209b408d802f183902460ea809a810711dc2e840718a32012406140598472016201ec30b012233e4157803d000a128c04182f3091a069c669826904fe087c03a806b03a22fac6008c5518e231b41da810109f6093c15c84e709da13bc6d084690a9e0aac0a1827907ce01c2053c00503d628d42e64091861601ba044c00503d602246384085823e021408d837b01be18a4002822d0bd6178419e85a2810b12c4042820709aa092a042c37b022a047c08d8a810c520014116819080b32d040428bde807700ec02c8d370121016601d8465014e0c7402c80ad01620fbc1628970815b0fa402cc03b014e0c7402c81e713560b144b740a788ca016401d80a7059602c2053c3e907d6079c162897680b3003401dc0ad01220164053803b184e09d4085403b86720c8c01d827306460ce401d8275016d042e0e183e903b502de05b8323184d02de2e08d0c814f024450983650a0a098c05b81a08123024410880a7030e15ec493826108ca0fb4574810a830f08440c9821101220b14006818707d60cac4bb40918122095c16581f484230fa412b81f501220b14108832b0b7d08461f4825703ea024416285bc814f34040538465001a0aa20fac211065600ea0c9c00d0325076e67a842683ab218404641918bca027c2f5403f807e064437641af800a119a0c8c30b0d560fb437740d587d616bc0d78201071a021c23b83e9000a03540ed87391ab61624197858b0e4a06440ea8034835f00140d7852307da0fa40fa80490b46169418586ed04a6354c22d86fa83eb0fac1f480050e321b94024812f0b4a03b451541af887e0014589416d82da0b240fa416d895605b41ae820d035e) (ReplayFast.packedGroup 6 0xac65382cb00560dec00c8915123a00b419286f6803300bc00c802b009204c4418402f80920064028802f0ff90146005802b00a2018c2548c91003202c2031c1a70056039c115808280a300641f880490ead00c6663838b0ae9006600c802d94e600aa00cc03107e20144031838d012600ac03f8183042a00640da806706ca013c2cc802c80ff00bc04c4063810200bc04c807f06ca020404980510056060c10a80970956023c0318cbd009e172c0164097812e00aa03fc081005e00ac052813100fe02844cf40a5805e024c00c8896814300ac255836100a2024c047880a813301fc015408187e200c6021803080eb060c10a8524806300ac66a803100ea26ec049848d00a208ac44b81cf0306285429584b70a4614fc65e8081046101d60498031045601d41068051005e02641b28325111a06d402780b88133024c00c888106322232045c33b007901d60188093045600ac3ed80fd008603640038cd50ed5010e653802a806300ac018804311f21f32021c093006200bc3b58215030600ac255836100c60142018c031001600ac25583610126065403a808b14c20fa4021408b857601d604980750165014601580df00a21ad4015873d011603cc2858819007d022e045802a80a30c2c39c83e90e79006610a809901421c8400c853d0b3608c41c78a56803308542918c97197a00640278051019e0294117814f0d6a238438a83eb0e790296069853f0a7612dc64288fb0692295a00cccbd00a2325c00c80ed0b6a08542248183000e0c1c18c823106e603ac29f84b711f6004416a8c99074a0e7c39c8a810e75028610a81b5199a14fc25b807911f5026610a8681054a1cdc18f880b00a61484291826f190a14f45e88a57045e08c40b580c1058601141bc409782622762049c0df005501d6106802b09560d8412e805f11c500c6098802a805f3354015c093005601d4038811b005e1284056402f8056024c03a80710942046c1f8802e805700ac049803500620fb404c80a50142025c18588e2812f026404b80a1009202641858830814b02a404c40a187d200c204cc00b013234843bd409980561e440498005076e003c2c7849d1ac601142ee8585190a29dc06082b502c200c41fc8d168063026400b8093001e163c24e8585190a163423e85870a6a148c00281a7087e00ac48f88e70fbe0edc6b182b514ee03040b8817305860124018825b028e354a04cc00b002e3482021c20d11ce097412d403184262b240f884110316062405284f709ea11a426b80a1080200841e2402f8fbe0fa43ee402b8126022403a8049008600ac017883111c600c404bc093000a28ac07685188063010c01787dd0086029c017c09307e200c44a4809f0396012401786b4806302fc04980050056022403a8af101da28ac1f488e68057024c018800b012e05140f4804313ba0f4c01540978016010c1e981c480870034049808900ea001431d8087008623540d180ed041628ac3bb40438c7601240214093830a277c18587e0811f08542908523190a14f452b83990461022e098873880ff04c444c4065808a345a02fc00b0699010e670825a805b04c44de402b87d61ec4465812b12f900a6238846909c2290400f81aa8037060c10a8443060e0e3c0f64015808a004e0608d168017002c080812719020054009843b0872017a009c013090e056400a801b086a10e401482cb02c9005600a801a8053004c5228a47029a089200dc01b0202002c04b802c8047017401e401b890a121c05a40158056002e009800b086e10ec061812c8017006c165800b188a008c00a801b0596002c20c8383027e0452011c01b0596105c0054015802a121424384390876106c011846113f5008e242800b0046006a00ac1250036044c00a8013000a2b3a00ac015090a002c00d82cb002611fc206807f050e010c032802880ff126409b4065899a1304021807f011601940bb408b82be047a032c013000a019408c8a3480ff01fc0028aa680ff005400d8287002610dc21d815d028a195a011c41b0596310a00dc0230116006c164807e8047008c00d408b882a10e421a8acd0836002c01e801b051e022c01183128117320421c8435043e2b341848a4901162b6a00dc03d0036052450f407f807a10dc21c82651535002e005803d012604ec005801b886e10e4135400b88361054005830d08720b2c1638437086a02da005c08f0016044c107841508360c44009847f081a0fd416382cb086e10d421c80051622297c07d809905f609644cd8071190e1402005c4150836023c188829b058e0b2c0808437086a10e4071800b14aa2b9c17d80fb023a026412c81d102fe266a005c4150836023c188801308fe103414d81010126006c52c8ac5008601fc08e800b03a20f2454e401b81260a6c04780e3019a11fc20a835108360c4416382cb050e006c0098437086a10e400a800514be2b3c17d807f01f60264021815f04b2009c4ce82a5098e0dc424f40e3882a106c1888439059610dc21a8afb16220e9c07d408f80260a6c16581010126048c08b8acb15f62c44577804302be156426684c102f213441158a85011e038a091c1b718fd047e0028af2822f024c08b8101090a121c21c843b000a2a2404789fa822f05a4089c005197d02de05b80fa8127121420a847f086a10e420d8a29022e281c18882fb023a)))) (q (q (ReplayFast.packedGroup 6 0xfc41ff8021003e005447d802f030608c429e852303320fd403c8094805f02f40324015898a12dc2cf853f092a08c400a822e80430e6c0c18215088a00bc0d681ed018214bc25b847d0a7e0f14117802100c90256007806f0152017402480370b4a1cc435980f3081a05bc674406380960d9417584230171012e02583650156018a035c09500d5022e090806a809711e420f80b6807f01ac025803f07d20fbc36f887b05920b1c04588a0808701bc0214077821205840b140138736032407780f5008a01dc07981830892004c00f802107c214bc23e83a90789004e0228013019101de060818308920b0c1b88bd10b361674291857f096e32f447d807703b213f406b40c9873608540c184490eca295c0f685950fd2001c07780f301ea166c08480bd008a148c65e893503b22bb200cc01901b1024616387128037006c064887c806300ac142401b80360242005c031001503860b6800a81bf006c2b440dd803604e206dc01b0221032600d80c881b30dd400540d58866002a069c1df00150336087800a806f00dc00540c7803606fa062c01b0279030e47b800a817f23e400540bb8766002a05cccd1001502de658800a816b114c00540b388a2002a058c01b124902b600d892c8153006c31f409d80360272053c01b1211029600d82228147006c37d40a180361be204fc01b0df9026600d892a812f006c42f409380361e52047c01b1265020e00d88ba80e30704005404b83ca002a013c0270366012a037c4a9001501b6044808b054901ae26e800a80d312f4005406390a2002a02eca730015016e0158280807f074c005403b99aa002a01cc0390135006e1bd800a802f0c9418f82a4801f04c4005c01700c6002c03781d7075d002e005803b0036003c185800d00b900ee185806d007d006e185801b00da00ea007c06f00e2003c178805b01da02ea017c18308920c1a015cca700c600ac653806a8057329c1638017802e00aa00dc069003604ac017400b8092002a01ac03501060baa013c287004d015e143805680970a1c025403d851e00f2044c3350079021e138803c810b0c8401e401986b60062041c3570031020623a80188063211c0184071801a08fa037c00d046900b605189ae80230074008400b801e0fb41f4802d0616002a036c3ed001d01ae00681a280cf0bf45f8405f80ce1c4a006c9c1001e017c00683ed003600ac03582c70b4d017e185805e801b2704006806280d304ac031c00f00bf0fa4005c00b0d39017600589fe80b7002c128405780160d02025c00b068500fe005879a8077002c3c2402d80161d7a015c00b0f75008e1ec803c8037002c025400f8d4a002e00b801b004600b4015800f0b0e148c02480970016013c430875a8017008c04b802b007a00ec02d8d370015006e01f801b08ee00ec1008056807f00ac04b8098807700ac04b868f00460ce401e403585ba0062015c01b19f2002a00dc0230036119401580c5034500ae00b87b48047005c063401b8036002c10c802d09620b2c223401b8036072c314800b0092025c0378cf9020617940c0806c80370224034400b80160c2c01d400b8036008c04b800b0df616ec038874d00561bb4109805e805711dc00d8097001601c43a6803b0e960354031873e801700fc19b8035004600ec04f8097013a08341b0800b11ae017400782cb005501762c3858f02821274114400b86c2002c01d403f80e2025c1604035812e006c0f94023812e006c50e81f2803700ec185801b0046025c199832f063a00f402e82cb1385008e4a48034803700ec185803b00e2025c4d78669007e243c00d84af0046017e002843f00760514110825f0936130c16180c10125008e0f0805f1831006e00d8022807f006c01d817b0045006e01d8629059600ec0428097121e006c02e84c880370a9404b803b010a221404f8071012e00ec04289af0036041410a843f050e119443180ed007e32541ef8080807f027c0388097007602144d7801b10c603940768105042a10fc0a28465071e034c2078a6f0a06020201dc03b013e02840d3819f01da099a01dc005013e029c00785870a4602a404780ed007e066c0278333010600ea01fc00f0b0e148c04780ed0152027c6a980a5066e021c01f408f81520284113808e815319bc2eb40a7814e1d9c1f68888814f01c4053877307da22aa053c0a5013e02840cf80ed14560cbc043808c814b0034050c7b9066600f41658097065e1a3a04fc049012e027c00682c91039027e024809b065e01242fc40998b8e23ca049c0450125025e00b810c8127058468b4091834e03242a940818456069c4d782b302de077202ec1e301b600d406d8cc700e2033c00781c90b1e1274040805d065e0274048823104660af40b783f107d2055404e80710eaa17543e5812f0405024666380710759023e199803c80bb037466381c9001e161c29180db00e20eb4048804f00ba020e172803c81030374663820d015602041f8846505ca169a040c465026901fe18d803c80cf0fbc398400b801615da031c00b1551015e00582be8087002c648402f80163482016c02b08ca03fa015c035129200ac04f803d067e016c36e804f000a2a2a015c057013e1d6c01e80570302081419f83390b4a038404d4019805629cc00c802f005a00f437b804306522452028c329007900be1bd802a805b) (q (ReplayFast.packedGroup 5 0xa429640098002027418f80a8800b000404480511041000e00080c300d90006000806f046d0006006803b00c6000c0028003005602940398015000600ac000807300de02ec01882c701a6029405480db01ee002402e805e801306ec068808b181a302c1de8c06800b0b1c004400380020e34052802b07120014074808501b5000600080dd00c6000c01580d500d601cc002805900160312001c00101ba018c037802b016e108c03988b5000a0a7c02c805d0189000600780710056000c00880a501ee0a0c00080d500d600145cf803d18ed000602480a9011a223c4e5809b084a270c4ed800104ee273c58c80770025000e00880a506ca01bc01582e1016e108c17582a700e6012c002829f00f62fc45cf8c0d00ae010405e855d004e34240014011814a00ac0088073002b0d9403780b708460a9c14d800500290046052806f005602dc059805b000a004200ac06718ed004663b807300cd0026069801b07de031a003c3f5006e003c01d85510003000402482088003001c01083c1077600041cd8183034e1114008848f035200542bf855b0606002200ac06f0056011a008c0070022166c0c1852b0056093405440118002001c2228183073615fc2918cbd009e00cc01580a905ae00d2003c021003e0044000839b03060ff41ff8445042a005447d8061000e00bc1b4853d0afe0b3c17f8053016a0c42010c0110002060c1fe83ff004632a40fe80208047000402680230736060c222802b0152021c1e2856d0ae215fc26282f70361013600083f7058e0fbc0534047815201a403982f505ee2fca019c09d05a20022008c3f100030fdc000800f0159002601580a8800300040c1844500660efc083800911f6019465684b9192e32f4078807d14de01e417f80cb009a011c00884e705aa138c02a407980f232f203ec001006601946568d1280cb11141ff83fd00020efc00488fb042a060c29f859d046208bc52b80c102e6053c0cb852107c60bfc026807d137d002610a8008806708540c18ca9001314ac25b85230a7e32ca000c3f50002003c01b80928003060c1ff8445042a019400e8001001200cc1f0888b096e03e429f84b515da08ba032c3f5012a019405a821503060ff41ff8445002a32a447d83bf00c2001c1b4802f0a7a15fc1678310805f08c4017822e812b060c1fe83ff088a0fd404a4007800e00bc5374095801e085402e80370d72178c00a8a1480cb003c01b87d080a7060c054821507fa0ffc22283f507e2014c1dd81ad002a00dc2ec40538152111410a83f10736060c1fa8065045e14f4291857f03320b3c04a804f00a600dc3fc87be80cb0ff40548445042a) (ReplayFast.packedGroup 4 0x1484294836f019a02a2003c00700120fa4053400987de001e00180710131000e00280150012005c001807f0002003402e801f07e21cb43e5810b064a0a92001c0010012005c00a800d00ba001400c809d07e2000c39680e10d62001c68a8011054a0db40644003800202740068013133a02d40014019802e0224004801707e20174070800100560c5a00bc00100120054006806f000a033400b80a90032004c4ce83310596272a00bc0090736001400a805d002e0c7c16883190042006c16580a08043003402e82cb0e8d005e0008009002a003402e8005003e1cb41658016803f000404e839b000e004c15b801b01e60b5c00886b08037001c64c89e8803301bc066805d07de0242004c01500de003c02e800500320334000800d00121c94398831905961cfa004c0010012004c016831f13a50066000800f003202240368051017e265a00cc005002a0034007803b00ba1d3405180df000e2f442cd859f0a46127465e8231009e033c0574015807e000401d800f110a017436e806f019a0c7c4484013800e10c2002c0050056004a002c01500ba169405f8004802b00ac1658013800201742d2809b00260cc4410401380ba1694192809a8023020400c400b842a32f42908523190a14a429e8bd114ae23ec1178231000e0b0c0b080cb008a))) (q (ReplayFast.packedGroup 3 0x1d02005c00b007d00260248002800f012400780710006006c003805d0031001e00d800d000600240088007000a00ec00a843107ea00dc1f880128037003401d805d0006006c0448748803700fc00f8005000e000c00d876519d20adc03a83e9111603041618161008a00741508ce28037006c00184e88037001407980ed000e007c10a805d003602940108043004a0542010c00301121aea00fc05d000602243a74001800200e200dc06f08d500660008726802f00044d840158002221a009c0010f89004600089a8801300044d9400780de001c2358071000201bc04e8003000a020c006805d0076023c04f80971016) (q (ReplayFast.packedGroup 1 0xc18c80710056002407b4003800601240024003801e0654001800b00e20042005c19500060fa403880168003003c05889eb000a0004005401380ba) (ReplayFast.packedGroup 0 0x1c40048049000e0b2c001800d000a000400940058006001c16589f28007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19388 : (runProg 6 (evenMask 217) (s19388,get4 s19388 0) p19388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h69 h78 h79 h84 h104 h108 h116 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have good : Claims4 f s19388 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5323 u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5954 u70 70),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R Z2848 u56 56),(R (R (R Z7360 u28 28) u77 77) u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R u69 Z4300 69) u117 117)⟩,⟨⟨(R u44 Z559 44),Z5465,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R (R Z1815 u67 67) u97 97),Z6324,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u126 Z3202 126),(R Z7822 u101 101),(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4621⟩,⟨⟨Z908,Z5591,Z908,Z908⟩,⟨Z2207,Z6644,Z2207,Z2207⟩,Z3491,Z4838⟩,⟨⟨(R u120 (R u84 Z1226 84) 120),Z5732,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2433,(R Z6821 u85 85),Z2433,Z2433⟩,Z3837,Z5230⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5373,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1600 u79 79) u87 87),Z6000,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u121 Z2955 121),(R (R Z7568 u28 28) u85 85),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R u69 Z4368 69)⟩,⟨⟨Z618,(R Z5490 u117 117),Z618,Z618⟩,⟨(R (R Z1868 u108 108) u116 116),Z6424,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u126 Z3291 126),(R u69 Z4704 69)⟩,⟨⟨(R u84 Z1004 84),Z5631,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u44 Z2247 44),(R Z6718 u70 70),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3563,Z4860⟩,⟨⟨Z1337,Z5768,Z1337,Z1337⟩,⟨(R u121 Z2535 121),Z6855,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R u69 Z3966 69),Z5249⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5419,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1651,(R Z6092 u70 70),Z1651,Z1651⟩,⟨(R u57 Z3020 57),Z7617,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R u69 Z4440 69)⟩,⟨⟨(R u7 Z714 7),Z5522,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1996 7),(R Z6496 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3326,Z4783⟩,⟨⟨(R Z1047 u5 5),Z5663,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R u44 Z2263 44),(R Z6762 u116 116),(R u44 Z2263 44),(R u44 Z2263 44)⟩,Z3619,Z4884⟩,⟨⟨Z1391,Z5795,Z1391,Z1391⟩,⟨Z2632,(R (R (R Z6980 u70 70) u85 85) u116 116),Z2632,Z2632⟩,(R (R u69 Z4036 69) u117 117),Z5270⟩⟩,⟨⟨⟨Z493,(R Z5439 u117 117),Z493,Z493⟩,⟨Z1752,Z6232,Z1752,Z1752⟩,⟨(R u121 Z3060 121),(R Z7690 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R u69 Z4552 69)⟩,⟨⟨Z803,Z5559,Z803,Z803⟩,⟨Z2136,(R (R Z6562 u28 28) u116 116),Z2136,Z2136⟩,Z3390,Z4812⟩,⟨⟨(R u7 Z1139 7),(R Z5694 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6797,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3752,Z5208⟩,⟨⟨(R u84 Z1438 84),Z5827,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u54 Z2722 54),Z7218,(R u54 Z2722 54),(R u54 Z2722 54)⟩,(R u69 Z4228 69),Z5290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5345,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u126 Z1544 126),Z5964,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R (R Z7451 u28 28) u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R u69 Z4316 69)⟩,⟨⟨Z574,(R Z5469 u117 117),Z574,Z574⟩,⟨Z1821,(R Z6342 u116 116),Z1821,Z1821⟩,(R u126 Z3209 126),(R (R u69 Z4636 69) u117 117)⟩,⟨⟨Z935,(R Z5604 u117 117),Z935,Z935⟩,⟨Z2233,Z6652,Z2233,Z2233⟩,Z3503,Z4843⟩,⟨⟨(R u57 Z1253 57),Z5737,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6829 u28 28),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3860,Z5235⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5380,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1605 u79 79) u87 87),Z6018,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u121 Z2959 121),(R Z7575 u85 85),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R u69 Z4384 69)⟩,⟨⟨(R Z625 u5 5),Z5498,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R Z1893 u5 5),(R Z6444 u116 116),(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R u126 (R u120 Z3301 120) 126),(R u69 Z4732 69)⟩,⟨⟨(R u84 Z1013 84),Z5637,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u44 Z2251 44),(R Z6722 u70 70),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3572,(R Z4864 u117 117)⟩,⟨⟨Z1358,Z5774,Z1358,Z1358⟩,⟨(R u54 Z2573 54),(R Z6863 u101 101),(R u54 Z2573 54),(R u54 Z2573 54)⟩,(R u69 Z3996 69),(R Z5254 u117 117)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5424,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1656,Z6142,Z1656,Z1656⟩,⟨(R u57 Z3031 57),(R (R Z7633 u28 28) u85 85),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R u69 Z4464 69)⟩,⟨⟨(R u7 Z722 7),Z5531,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z6512 u101 101),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,Z3352,Z4792⟩,⟨⟨Z1079,Z5670,Z1079,Z1079⟩,⟨Z2310,(R Z6768 u77 77),Z2310,Z2310⟩,Z3645,Z4889⟩,⟨⟨Z1423,Z5800,Z1423,Z1423⟩,⟨Z2658,(R (R Z6992 u28 28) u70 70),Z2658,Z2658⟩,(R u69 Z4196 69),Z5275⟩⟩,⟨⟨⟨Z519,Z5445,Z519,Z519⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z6248 u77 77) u85 85),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7738 u28 28),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,Z4565⟩,⟨⟨(R u1 Z823 1),Z5565,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2183 u108 108),Z6572,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3425,Z4817⟩,⟨⟨(R u7 Z1146 7),Z5707,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2401,(R Z6806 u85 85),Z2401,Z2401⟩,Z3763,Z5213⟩,⟨⟨Z1447,Z5837,Z1447,Z1447⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7248 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R (R u69 Z4240 69) u117 117),Z5296⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5356,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1554,Z5976,Z1554,Z1554⟩,⟨(R u57 Z2946 57),(R (R Z7502 u28 28) u85 85),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R u69 Z4332 69)⟩,⟨⟨Z583,Z5475,Z583,Z583⟩,⟨Z1828,Z6368,Z1828,Z1828⟩,(R (R Z3232 u61 61) u64 64),(R u69 Z4656 69)⟩,⟨⟨Z943,(R Z5613 u117 117),Z943,Z943⟩,⟨(R Z2238 u108 108),(R Z6702 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3521,Z4849⟩,⟨⟨(R u121 Z1274 121),(R Z5748 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u104 Z2489 104),(R Z6839 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3866,Z5239⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),Z5391,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6028,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2963 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R u69 Z4404 69)⟩,⟨⟨(R u78 (R (R Z700 u70 70) u77 77) 78),Z5510,(R u78 (R (R Z700 u70 70) u77 77) 78),(R u78 (R (R Z700 u70 70) u77 77) 78)⟩,⟨Z1931,(R (R Z6456 u28 28) u85 85),Z1931,Z1931⟩,(R u126 (R u120 Z3305 120) 126),Z4774⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z5643 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u44 Z2255 44),(R Z6748 u77 77),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3579,Z4870⟩,⟨⟨(R Z1365 u28 28),(R Z5779 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z6899 u70 70) u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,(R u69 Z4012 69),Z5260⟩⟩,⟨⟨⟨Z450,Z5430,Z450,Z450⟩,⟨Z1712,(R Z6188 u85 85),Z1712,Z1712⟩,⟨(R u121 Z3046 121),(R (R Z7645 u28 28) u85 85),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R u69 Z4496 69)⟩,⟨⟨Z777,Z5541,Z777,Z777⟩,⟨(R u57 Z2086 57),(R Z6528 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3372,Z4800⟩,⟨⟨(R (R Z1124 u85 85) u118 118),Z5675,(R (R Z1124 u85 85) u118 118),(R (R Z1124 u85 85) u118 118)⟩,⟨(R (R Z2346 u77 77) u101 101),(R (R Z6773 u77 77) u101 101),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3663,Z5193⟩,⟨⟨(R u84 Z1428 84),Z5805,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2663 u116 116),(R (R Z7007 u70 70) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R u69 Z4208 69),Z5279⟩⟩,⟨⟨⟨(R (R Z543 u67 67) u73 73),Z5452,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨Z1773,(R Z6268 u77 77),Z1773,Z1773⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R (R Z7757 u28 28) u101 101) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,(R u69 Z4584 69)⟩,⟨⟨Z881,Z5571,Z881,Z881⟩,⟨(R Z2188 u108 108),Z6592,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3443,Z4825⟩,⟨⟨Z1184,(R Z5713 u117 117),Z1184,Z1184⟩,⟨Z2409,Z6810,Z2409,Z2409⟩,Z3792,(R Z5218 u117 117)⟩,⟨⟨(R (R Z1471 u30 30) u61 61),Z5842,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7263 u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R u69 Z4260 69),Z5301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5365,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1580,(R Z5990 u28 28),Z1580,Z1580⟩,⟨(R u121 Z2951 121),Z7513,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R u69 Z4348 69)⟩,⟨⟨Z593,Z5482,Z593,Z593⟩,⟨(R u44 Z1838 44),(R Z6412 u28 28),(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z3257,(R u69 Z4676 69)⟩,⟨⟨(R u84 Z998 84),Z5619,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u44 Z2243 44),(R Z6712 u116 116),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3545,Z4853⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5757 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2507,Z6849,Z2507,Z2507⟩,Z3881,(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z5403,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1638,(R Z6060 u70 70),Z1638,Z1638⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7602,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R u69 Z4424 69)⟩,⟨⟨(R u78 (R Z704 u70 70) 78),Z5515,(R u78 (R Z704 u70 70) 78),(R u78 (R Z704 u70 70) 78)⟩,⟨(R u7 Z1990 7),(R Z6484 u85 85),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3320,Z4778⟩,⟨⟨Z1038,Z5654,Z1038,Z1038⟩,⟨(R u44 Z2259 44),Z6756,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3613,Z4877⟩,⟨⟨Z1378,Z5788,Z1378,Z1378⟩,⟨Z2619,(R Z6962 u70 70),Z2619,Z2619⟩,(R u69 Z4024 69),(R Z5264 u117 117)⟩⟩,⟨⟨⟨(R u78 Z479 78),Z5435,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1729,Z6202,Z1729,Z1729⟩,⟨(R u121 Z3056 121),(R (R Z7654 u85 85) u101 101),(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R u69 Z4516 69)⟩,⟨⟨Z783,Z5550,Z783,Z783⟩,⟨(R u57 Z2097 57),(R Z6540 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3384,Z4804⟩,⟨⟨(R (R Z1128 u70 70) u118 118),Z5687,(R (R Z1128 u70 70) u118 118),(R (R Z1128 u70 70) u118 118)⟩,⟨(R u126 Z2382 126),(R Z6791 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3713,Z5201⟩,⟨⟨Z1433,Z5817,Z1433,Z1433⟩,⟨Z2669,(R Z7179 u77 77),Z2669,Z2669⟩,Z4217,Z5284⟩⟩,⟨⟨⟨(R u44 Z550 44),Z5458,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1791,Z6300,Z1791,Z1791⟩,⟨(R u126 Z3195 126),(R Z7794 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R u69 Z4604 69)⟩,⟨⟨(R Z887 u20 20),(R Z5583 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u44 Z2194 44),Z6602,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3449,Z4831⟩,⟨⟨(R (R Z1207 u20 20) u56 56),(R Z5721 u117 117),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2423,Z6817,Z2423,Z2423⟩,Z3825,Z5225⟩,⟨⟨(R (R Z1499 u77 77) u85 85),Z5856,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨Z2839,(R Z7329 u77 77),Z2839,Z2839⟩,(R u69 Z4276 69),(R Z5309 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5327,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u126 Z1539 126),(R Z5956 u70 70),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2849 u56 56),(R Z7363 u77 77),(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R u69 Z4308 69)⟩,⟨⟨(R u44 Z561 44),Z5466,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z6328 u101 101),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u126 Z3203 126),(R (R Z7842 u101 101) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R u69 Z4624 69)⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z5592,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨Z2215,(R Z6646 u116 116),Z2215,Z2215⟩,Z3498,Z4839⟩,⟨⟨(R u57 Z1239 57),Z5733,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2439,(R Z6822 u85 85),Z2439,Z2439⟩,Z3854,(R Z5231 u117 117)⟩⟩,⟨⟨⟨Z141,Z5375,Z141,Z141⟩,⟨(R Z1602 u79 79),Z6002,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R u121 Z2956 121),(R Z7569 u85 85),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R u69 Z4372 69)⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z5492,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,⟨Z1879,(R Z6428 u101 101),Z1879,Z1879⟩,(R u126 (R u120 Z3292 120) 126),(R u69 Z4708 69)⟩,⟨⟨(R u84 Z1007 84),Z5632,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u44 Z2248 44),(R (R Z6719 u70 70) u85 85),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3564,Z4861⟩,⟨⟨Z1339,(R Z5770 u117 117),Z1339,Z1339⟩,⟨Z2560,Z6856,Z2560,Z2560⟩,(R u69 Z3984 69),Z5251⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5420,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1652,(R (R Z6094 u70 70) u116 116),Z1652,Z1652⟩,⟨(R u57 Z3022 57),(R (R Z7621 u101 101) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R u69 Z4444 69)⟩,⟨⟨(R u7 Z716 7),Z5523,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1997 7),Z6500,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3333,Z4787⟩,⟨⟨(R Z1049 u5 5),Z5665,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u44 Z2266 44),Z6763,(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3620,(R Z4885 u117 117)⟩,⟨⟨Z1393,Z5796,Z1393,Z1393⟩,⟨Z2635,(R (R Z6982 u28 28) u70 70),Z2635,Z2635⟩,(R u69 Z4044 69),Z5271⟩⟩,⟨⟨⟨Z503,Z5441,Z503,Z503⟩,⟨Z1755,(R Z6236 u77 77),Z1755,Z1755⟩,⟨Z3069,(R (R Z7695 u28 28) u116 116),Z3069,Z3069⟩,(R u69 Z4556 69)⟩,⟨⟨(R (R Z809 u72 72) u79 79),Z5560,(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨(R u44 Z2140 44),(R (R Z6564 u28 28) u116 116),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3413,Z4813⟩,⟨⟨(R u7 Z1141 7),Z5696,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2391 126),Z6799,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3753,Z5210⟩,⟨⟨Z1439,(R Z5828 u117 117),Z1439,Z1439⟩,⟨(R u54 Z2729 54),Z7226,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z4229,Z5291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5348 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5968 u77 77),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u120 (R u104 Z2924 104) 120),Z7454,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,(R u69 Z4320 69)⟩,⟨⟨Z575,Z5471,Z575,Z575⟩,⟨Z1822,Z6348,Z1822,Z1822⟩,(R u126 (R Z3210 u118 118) 126),(R u69 Z4644 69)⟩,⟨⟨(R Z938 u20 20),Z5607,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2234,(R Z6664 u101 101),Z2234,Z2234⟩,Z3505,(R Z4845 u117 117)⟩,⟨⟨(R u57 Z1254 57),(R Z5739 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6830,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3861,Z5236⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5383,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1606,Z6020,Z1606,Z1606⟩,⟨(R u121 Z2960 121),(R Z7577 u85 85),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R u69 Z4388 69)⟩,⟨⟨(R u78 Z690 78),(R Z5505 u117 117),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1894 u5 5),Z6446,(R Z1894 u5 5),(R Z1894 u5 5)⟩,(R u126 Z3302 126),Z4770⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5638,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u44 Z2252 44),(R Z6724 u70 70),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3574,Z4866⟩,⟨⟨(R Z1362 u28 28),(R Z5775 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2576,Z6866,Z2576,Z2576⟩,(R u69 Z4000 69),Z5256⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5425,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1658,(R Z6172 u77 77),Z1658,Z1658⟩,⟨(R u57 Z3033 57),(R Z7634 u85 85),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R u69 Z4468 69)⟩,⟨⟨(R u7 Z723 7),Z5534,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6522,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,Z3353,Z4793⟩,⟨⟨Z1082,Z5671,Z1082,Z1082⟩,⟨Z2322,(R Z6770 u77 77),Z2322,Z2322⟩,Z3647,(R Z4890 u117 117)⟩,⟨⟨(R u84 Z1425 84),Z5801,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2660 u116 116),(R (R Z6994 u28 28) u70 70),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4197,Z5276⟩⟩,⟨⟨⟨Z529,Z5447,Z529,Z529⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6252 u77 77),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R Z3119 u116 116),(R (R Z7739 u28 28) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R u69 Z4568 69)⟩,⟨⟨(R u1 Z825 1),Z5566,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z2185 u108 108),Z6576,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3427,Z4819⟩,⟨⟨(R u7 Z1148 7),Z5708,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2402,Z6807,Z2402,Z2402⟩,Z3784,Z5214⟩,⟨⟨Z1461,Z5838,Z1461,Z1461⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z7255 u28 28) u116 116),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R u69 Z4248 69),Z5297⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5357,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1557,Z5980,Z1557,Z1557⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7503 u85 85),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R u69 Z4336 69)⟩,⟨⟨Z584,(R Z5477 u117 117),Z584,Z584⟩,⟨(R u44 Z1832 44),(R Z6394 u116 116),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R (R Z3233 u61 61) u64 64),(R (R u69 Z4660 69) u117 117)⟩,⟨⟨(R u84 Z952 84),Z5615,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2239 u108 108),(R Z6704 u116 116),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3522,Z4850⟩,⟨⟨(R (R Z1282 u73 73) u81 81),(R Z5749 u117 117),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u104 Z2495 104),(R Z6841 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3868,Z5240⟩⟩,⟨⟨⟨(R u7 Z303 7),Z5397,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z6040 u70 70) u77 77),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2964 121),(R Z7596 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R u69 Z4408 69) u117 117)⟩,⟨⟨(R u78 (R Z701 u77 77) 78),Z5512,(R u78 (R Z701 u77 77) 78),(R u78 (R Z701 u77 77) 78)⟩,⟨(R u54 Z1934 54),(R Z6460 u85 85),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u126 Z3306 126),Z4775⟩,⟨⟨Z1025,Z5646,Z1025,Z1025⟩,⟨(R u44 Z2256 44),Z6751,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3589,(R Z4872 u117 117)⟩,⟨⟨(R Z1366 u28 28),Z5782,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2611 u118 118),(R (R Z6949 u28 28) u70 70),(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R u69 Z4016 69),Z5261⟩⟩,⟨⟨⟨Z456,Z5431,Z456,Z456⟩,⟨Z1723,(R Z6196 u28 28),Z1723,Z1723⟩,⟨(R u121 Z3047 121),(R (R (R Z7646 u28 28) u85 85) u101 101),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R u69 Z4500 69) u117 117)⟩,⟨⟨Z778,Z5542,Z778,Z778⟩,⟨(R u57 Z2089 57),Z6532,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3373,Z4801⟩,⟨⟨(R (R (R Z1125 u70 70) u85 85) u118 118),(R Z5676 u117 117),(R (R (R Z1125 u70 70) u85 85) u118 118),(R (R (R Z1125 u70 70) u85 85) u118 118)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z6776 u77 77),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3665,Z5197⟩,⟨⟨(R u84 Z1429 84),Z5806,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2664 u116 116),(R Z7041 u85 85),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R u69 Z4212 69),Z5280⟩⟩,⟨⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),Z5453,(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨Z1787,(R (R Z6272 u77 77) u101 101),Z1787,Z1787⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z7768 u28 28) u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R u69 Z4592 69)⟩,⟨⟨Z882,(R Z5573 u117 117),Z882,Z882⟩,⟨Z2189,(R Z6594 u116 116),Z2189,Z2189⟩,Z3445,Z4826⟩,⟨⟨Z1196,Z5715,Z1196,Z1196⟩,⟨Z2411,Z6811,Z2411,Z2411⟩,Z3800,Z5221⟩,⟨⟨(R Z1495 u85 85),Z5846,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7276 u116 116),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R u69 Z4264 69),(R Z5303 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5366,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1583,(R Z5992 u28 28),Z1583,Z1583⟩,⟨(R u121 Z2952 121),(R Z7520 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R u69 Z4352 69)⟩,⟨⟨(R Z596 u108 108),(R Z5484 u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u104 Z1845 104),Z6416,(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z3258,(R (R u69 Z4680 69) u117 117)⟩,⟨⟨(R u84 Z999 84),Z5624,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u44 Z2244 44),(R Z6714 u70 70),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3546,(R Z4855 u117 117)⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5759,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2509 57),(R Z6850 u101 101),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3882,Z5245⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5404 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1640,(R Z6068 u70 70),Z1640,Z1640⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7604,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R u69 Z4428 69)⟩,⟨⟨(R u7 Z707 7),Z5516,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1992 7),(R (R Z6486 u85 85) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3321,Z4779⟩,⟨⟨Z1041,Z5657,Z1041,Z1041⟩,⟨(R u44 Z2260 44),Z6757,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3614,Z4878⟩,⟨⟨Z1379,Z5789,Z1379,Z1379⟩,⟨Z2620,(R Z6970 u70 70),Z2620,Z2620⟩,Z4025,Z5266⟩⟩,⟨⟨⟨Z482,Z5436,Z482,Z482⟩,⟨Z1730,(R Z6212 u101 101),Z1730,Z1730⟩,⟨(R u121 Z3057 121),(R (R Z7658 u85 85) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R u69 Z4520 69)⟩,⟨⟨(R u78 Z796 78),Z5552,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u121 Z2112 121),(R Z6542 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3385,Z4806⟩,⟨⟨(R u7 Z1132 7),(R Z5689 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6793,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3718,Z5202⟩,⟨⟨(R u84 Z1434 84),Z5822,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2674,(R Z7185 u77 77),Z2674,Z2674⟩,(R u69 Z4220 69),Z5285⟩⟩,⟨⟨⟨Z551,(R Z5460 u117 117),Z551,Z551⟩,⟨Z1799,(R Z6304 u85 85),Z1799,Z1799⟩,⟨(R u126 Z3198 126),Z7795,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R u69 Z4608 69) u117 117)⟩,⟨⟨(R u84 Z901 84),Z5586,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u44 Z2196 44),Z6618,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3469,Z4832⟩,⟨⟨(R u84 Z1219 84),Z5723,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2425,(R Z6818 u85 85),Z2425,Z2425⟩,Z3830,Z5227⟩,⟨⟨(R u126 Z1530 126),(R Z5858 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2840,(R Z7331 u77 77),Z2840,Z2840⟩,(R u69 Z4280 69),Z5312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5328,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u126 Z1541 126),Z5958,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u120 Z2856 120),(R Z7367 u77 77),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R u69 Z4312 69)⟩,⟨⟨(R u44 Z564 44),Z5467,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z6338,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,(R u126 Z3205 126),(R u69 Z4628 69)⟩,⟨⟨Z917,Z5596,Z917,Z917⟩,⟨Z2226,(R Z6648 u116 116),Z2226,Z2226⟩,Z3500,Z4840⟩,⟨⟨(R u57 Z1242 57),(R Z5734 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R Z6823 u85 85) u101 101),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3858,Z5233⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5376,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1603 u79 79) u87 87),Z6004,(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨(R u121 Z2957 121),(R Z7571 u85 85),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R u69 Z4376 69)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z5493,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,⟨Z1885,Z6440,Z1885,Z1885⟩,(R u126 Z3293 126),(R (R u69 Z4716 69) u117 117)⟩,⟨⟨(R u84 Z1008 84),Z5633,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u44 Z2249 44),(R Z6720 u70 70),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3566,Z4862⟩,⟨⟨Z1340,Z5772,Z1340,Z1340⟩,⟨(R u54 Z2567 54),(R Z6857 u101 101),(R u54 Z2567 54),(R u54 Z2567 54)⟩,(R u69 Z3988 69),Z5252⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5422,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1654,Z6114,Z1654,Z1654⟩,⟨(R u57 Z3029 57),(R Z7622 u101 101),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R u69 Z4452 69)⟩,⟨⟨(R u7 Z719 7),Z5525,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u104 Z2067 104),Z6502,(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3339,Z4789⟩,⟨⟨Z1076,Z5666,Z1076,Z1076⟩,⟨Z2295,(R Z6766 u77 77),Z2295,Z2295⟩,Z3642,Z4887⟩,⟨⟨Z1421,Z5797,Z1421,Z1421⟩,⟨Z2637,(R Z6983 u70 70),Z2637,Z2637⟩,(R u69 Z4048 69),Z5272⟩⟩,⟨⟨⟨Z514,Z5443,Z514,Z514⟩,⟨(R Z1759 u97 97),(R Z6240 u77 77),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z3071,(R Z7734 u28 28),Z3071,Z3071⟩,(R u69 Z4560 69)⟩,⟨⟨(R u1 Z814 1),Z5561,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6568 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3422,Z4815⟩,⟨⟨(R u7 Z1143 7),(R Z5698 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6800 u101 101),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3754,Z5211⟩,⟨⟨(R u84 Z1440 84),(R Z5833 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2735,(R (R Z7232 u85 85) u101 101),Z2735,Z2735⟩,(R u69 Z4232 69),Z5292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5353,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5970,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z7459 u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,(R u69 Z4324 69)⟩,⟨⟨Z577,Z5473,Z577,Z577⟩,⟨(R u44 Z1826 44),(R Z6356 u85 85),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z3211,(R u69 Z4648 69)⟩,⟨⟨(R Z940 u20 20),Z5610,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2236 u108 108),(R (R Z6668 u101 101) u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3506,Z4847⟩,⟨⟨(R u121 Z1265 121),(R Z5743 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2454,Z6832,Z2454,Z2454⟩,Z3862,Z5237⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z5384,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1614,(R Z6022 u116 116),Z1614,Z1614⟩,⟨(R u121 Z2961 121),(R Z7588 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R u69 Z4392 69)⟩,⟨⟨(R u78 Z691 78),Z5508,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1897 u5 5),Z6448,(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R u126 Z3303 126),Z4772⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5639 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u44 Z2253 44),(R (R Z6725 u70 70) u101 101),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3575,Z4867⟩,⟨⟨(R Z1363 u28 28),Z5777,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2596,Z6868,Z2596,Z2596⟩,(R u69 Z4004 69),Z5257⟩⟩,⟨⟨⟨(R u1 Z402 1),(R Z5427 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u1 Z1663 1),Z6176,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z3034 57),(R (R Z7641 u85 85) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R u69 Z4480 69)⟩,⟨⟨(R u7 Z725 7),Z5537,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),Z6524,(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,Z3357,(R Z4795 u117 117)⟩,⟨⟨Z1088,Z5673,Z1088,Z1088⟩,⟨(R Z2342 u101 101),(R Z6771 u77 77),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3649,Z4893⟩,⟨⟨Z1426,Z5802,Z1426,Z1426⟩,⟨(R Z2661 u116 116),(R (R (R Z6995 u28 28) u70 70) u101 101),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R u69 Z4200 69),Z5277⟩⟩,⟨⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),Z5448,(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z6256 u28 28) u77 77),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R Z3120 u108 108),(R (R Z7752 u28 28) u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R u69 Z4572 69)⟩,⟨⟨Z864,(R Z5568 u117 117),Z864,Z864⟩,⟨(R Z2186 u108 108),(R Z6580 u101 101),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3428,Z4820⟩,⟨⟨(R u7 Z1149 7),Z5710,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2404,(R Z6808 u28 28),Z2404,Z2404⟩,Z3786,Z5216⟩,⟨⟨(R (R Z1469 u30 30) u61 61),(R Z5839 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7258,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R u69 Z4252 69),Z5298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5359 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1560,(R Z5984 u85 85),Z1560,Z1560⟩,⟨(R u121 Z2949 121),(R (R Z7510 u85 85) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R u69 Z4340 69)⟩,⟨⟨Z586,Z5480,Z586,Z586⟩,⟨(R u44 Z1833 44),(R Z6404 u85 85),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R (R Z3234 u61 61) u64 64),(R u69 Z4668 69)⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),Z5617,(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨(R Z2240 u108 108),Z6708,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3524,Z4851⟩,⟨⟨Z1288,Z5754,Z1288,Z1288⟩,⟨(R u104 Z2500 104),(R (R Z6842 u28 28) u101 101),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3875,Z5241⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z5399 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1634,(R Z6048 u70 70),Z1634,Z1634⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7598,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R u69 Z4416 69)⟩,⟨⟨(R u78 (R (R Z702 u70 70) u77 77) 78),Z5513,(R u78 (R (R Z702 u70 70) u77 77) 78),(R u78 (R (R Z702 u70 70) u77 77) 78)⟩,⟨(R u104 Z1961 104),(R Z6468 u85 85),(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3318,Z4776⟩,⟨⟨Z1032,(R Z5649 u117 117),Z1032,Z1032⟩,⟨(R u44 Z2257 44),(R Z6752 u85 85),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3591,Z4874⟩,⟨⟨Z1372,(R Z5784 u117 117),Z1372,Z1372⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6950 u70 70),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z4017,Z5262⟩⟩,⟨⟨⟨(R Z462 u14 14),Z5432,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1724,Z6198,Z1724,Z1724⟩,⟨(R u121 Z3048 121),(R (R (R Z7650 u28 28) u85 85) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R u69 Z4508 69)⟩,⟨⟨(R Z779 u14 14),Z5544,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u57 Z2091 57),(R Z6534 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3375,Z4802⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u118 118),Z5678,(R (R (R Z1126 u70 70) u85 85) u118 118),(R (R (R Z1126 u70 70) u85 85) u118 118)⟩,⟨(R u126 Z2377 126),Z6784,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3666,Z5198⟩,⟨⟨(R u84 Z1431 84),(R Z5807 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2665,(R Z7047 u101 101),Z2665,Z2665⟩,Z4213,(R Z5281 u117 117)⟩⟩,⟨⟨⟨Z546,Z5454,Z546,Z546⟩,⟨Z1788,(R Z6284 u77 77),Z1788,Z1788⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7779,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R u69 Z4596 69)⟩,⟨⟨Z884,Z5576,Z884,Z884⟩,⟨(R u44 Z2191 44),(R Z6596 u116 116),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3446,Z4828⟩,⟨⟨(R Z1203 u20 20),Z5718,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2413,(R Z6812 u101 101),Z2413,Z2413⟩,Z3823,Z5222⟩,⟨⟨(R (R Z1497 u77 77) u85 85),Z5852,(R (R Z1497 u77 77) u85 85),(R (R Z1497 u77 77) u85 85)⟩,⟨Z2825,(R Z7323 u77 77),Z2825,Z2825⟩,(R u69 Z4268 69),Z5305⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5367,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1586,Z5996,Z1586,Z1586⟩,⟨(R u121 Z2953 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R u69 Z4356 69) u117 117)⟩,⟨⟨(R Z597 u108 108),Z5487,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u104 Z1851 104),Z6418,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z3259,(R u69 Z4688 69)⟩,⟨⟨(R u84 Z1001 84),Z5625,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u44 Z2245 44),(R (R Z6715 u70 70) u77 77),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3547,Z4857⟩,⟨⟨Z1328,Z5760,Z1328,Z1328⟩,⟨(R u57 Z2518 57),Z6853,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3883,Z5247⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5407,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1646,(R Z6074 u70 70),Z1646,Z1646⟩,⟨Z3018,(R Z7612 u101 101),Z3018,Z3018⟩,(R u69 Z4432 69)⟩,⟨⟨(R u7 Z710 7),(R Z5517 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1993 7),(R (R Z6488 u85 85) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3322,(R Z4780 u117 117)⟩,⟨⟨(R Z1044 u5 5),(R Z5659 u117 117),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u44 Z2261 44),(R Z6758 u101 101),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3615,(R Z4879 u117 117)⟩,⟨⟨Z1384,Z5790,Z1384,Z1384⟩,⟨Z2623,(R (R (R Z6972 u28 28) u70 70) u85 85),Z2623,Z2623⟩,(R u69 Z4028 69),Z5267⟩⟩,⟨⟨⟨(R u78 Z485 78),Z5437,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1749,Z6224,Z1749,Z1749⟩,⟨(R u121 Z3058 121),(R (R Z7671 u85 85) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R u69 Z4540 69) u117 117)⟩,⟨⟨(R u78 Z797 78),Z5553,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u121 Z2115 121),(R (R Z6548 u28 28) u101 101),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3386,Z4807⟩,⟨⟨(R u7 Z1135 7),Z5691,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u126 Z2386 126),(R Z6794 u85 85),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3725,(R Z5204 u117 117)⟩,⟨⟨(R u84 Z1435 84),(R Z5824 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2680,Z7193,Z2680,Z2680⟩,Z4221,Z5286⟩⟩,⟨⟨⟨(R u44 Z553 44),Z5463,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z6312 u28 28),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨(R u126 Z3199 126),(R Z7801 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R u69 Z4616 69)⟩,⟨⟨(R u84 Z903 84),Z5588,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u44 Z2198 44),(R Z6622 u116 116),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3471,Z4833⟩,⟨⟨(R u120 (R u84 Z1221 84) 120),Z5726,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2427,(R (R Z6819 u28 28) u85 85),Z2427,Z2427⟩,Z3833,Z5228⟩,⟨⟨(R u126 Z1533 126),(R Z5864 u117 117),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2842,(R (R Z7353 u28 28) u77 77),Z2842,Z2842⟩,(R u69 Z4284 69),Z5319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5330,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5962,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z7414,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,Z4313⟩,⟨⟨Z573,Z5468,Z573,Z573⟩,⟨Z1818,Z6340,Z1818,Z1818⟩,(R u126 Z3206 126),(R u69 Z4632 69)⟩,⟨⟨Z932,Z5597,Z932,Z932⟩,⟨Z2228,Z6650,Z2228,Z2228⟩,Z3501,Z4842⟩,⟨⟨(R u57 Z1248 57),Z5736,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z6826 u85 85),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3859,Z5234⟩⟩,⟨⟨⟨Z163,(R Z5378 u117 117),Z163,Z163⟩,⟨(R (R Z1604 u79 79) u87 87),(R Z6008 u101 101),(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨(R u121 Z2958 121),(R (R Z7572 u85 85) u101 101),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R u69 Z4380 69)⟩,⟨⟨(R (R Z623 u5 5) u14 14),(R Z5495 u117 117),(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,⟨Z1888,(R Z6442 u116 116),Z1888,Z1888⟩,(R u126 Z3294 126),(R (R u69 Z4720 69) u117 117)⟩,⟨⟨(R u84 Z1010 84),Z5636,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u44 Z2250 44),(R (R Z6721 u28 28) u70 70),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3569,Z4863⟩,⟨⟨Z1341,Z5773,Z1341,Z1341⟩,⟨(R u54 Z2572 54),Z6860,(R u54 Z2572 54),(R u54 Z2572 54)⟩,(R u69 Z3992 69),Z5253⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5423,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1655,Z6126,Z1655,Z1655⟩,⟨(R u57 Z3030 57),Z7631,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R u69 Z4456 69) u117 117)⟩,⟨⟨(R u7 Z720 7),Z5527,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6508,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,Z3351,Z4790⟩,⟨⟨Z1077,(R Z5668 u117 117),Z1077,Z1077⟩,⟨Z2308,(R (R Z6767 u77 77) u85 85),Z2308,Z2308⟩,Z3644,Z4888⟩,⟨⟨(R u84 Z1422 84),(R Z5798 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2651,(R (R Z6990 u70 70) u116 116),Z2651,Z2651⟩,(R u69 Z4192 69),(R Z5273 u117 117)⟩⟩,⟨⟨⟨Z515,Z5444,Z515,Z515⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6244 u77 77),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7735 u28 28) u101 101),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R u69 Z4564 69)⟩,⟨⟨(R u1 Z817 1),(R Z5562 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2171,Z6570,Z2171,Z2171⟩,Z3424,Z4816⟩,⟨⟨(R u7 Z1145 7),(R Z5703 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6803,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3756,Z5212⟩,⟨⟨Z1443,(R Z5834 u117 117),Z1443,Z1443⟩,⟨Z2738,(R Z7235 u85 85),Z2738,Z2738⟩,(R u69 Z4236 69),(R Z5294 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5354,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1553,Z5972,Z1553,Z1553⟩,⟨(R u57 Z2941 57),Z7492,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R u69 Z4328 69)⟩,⟨⟨Z578,Z5474,Z578,Z578⟩,⟨(R u44 Z1827 44),(R Z6364 u28 28),(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z3231,(R u69 Z4652 69)⟩,⟨⟨(R Z942 u20 20),Z5611,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z2237 u108 108),(R Z6672 u101 101),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3519,Z4848⟩,⟨⟨(R u121 Z1268 121),Z5745,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u44 Z2461 44),(R Z6833 u101 101),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3864,Z5238⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),(R Z5386 u117 117),(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6024 u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2962 121),(R Z7590 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R u69 Z4396 69)⟩,⟨⟨(R u78 (R (R Z699 u70 70) u77 77) 78),Z5509,(R u78 (R (R Z699 u70 70) u77 77) 78),(R u78 (R (R Z699 u70 70) u77 77) 78)⟩,⟨Z1924,(R Z6452 u85 85),Z1924,Z1924⟩,(R u126 (R u120 Z3304 120) 126),Z4773⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5642,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u44 Z2254 44),Z6735,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3577,Z4869⟩,⟨⟨(R Z1364 u28 28),Z5778,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6871 u101 101),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,(R u69 Z4008 69),Z5258⟩⟩,⟨⟨⟨Z440,Z5429,Z440,Z440⟩,⟨(R u1 Z1672 1),Z6184,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z3045 121),(R (R Z7643 u28 28) u85 85),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R u69 Z4488 69)⟩,⟨⟨Z758,(R Z5538 u117 117),Z758,Z758⟩,⟨Z2083,(R Z6526 u116 116),Z2083,Z2083⟩,Z3359,Z4799⟩,⟨⟨(R u54 Z1089 54),Z5674,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z6772 u77 77),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3651,Z4897⟩,⟨⟨Z1427,(R Z5803 u117 117),Z1427,Z1427⟩,⟨(R Z2662 u116 116),(R (R (R Z6999 u28 28) u70 70) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R u69 Z4204 69),Z5278⟩⟩,⟨⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),(R Z5450 u117 117),(R (R (R Z541 u67 67) u73 73) u79 79),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨Z1765,(R Z6260 u77 77),Z1765,Z1765⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7753 u28 28),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,(R (R u69 Z4576 69) u117 117)⟩,⟨⟨Z873,Z5570,Z873,Z873⟩,⟨Z2187,Z6590,Z2187,Z2187⟩,Z3430,(R Z4822 u117 117)⟩,⟨⟨Z1182,Z5711,Z1182,Z1182⟩,⟨Z2407,Z6809,Z2407,Z2407⟩,Z3789,Z5217⟩,⟨⟨(R (R Z1470 u30 30) u61 61),Z5841,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7262,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R u69 Z4256 69),(R Z5299 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5361,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1566,Z5988,Z1566,Z1566⟩,⟨(R u121 Z2950 121),(R Z7512 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R u69 Z4344 69)⟩,⟨⟨Z589,Z5481,Z589,Z589⟩,⟨Z1834,Z6408,Z1834,Z1834⟩,Z3254,(R u69 Z4672 69)⟩,⟨⟨(R u84 Z997 84),Z5618,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2241,(R Z6710 u116 116),Z2241,Z2241⟩,Z3525,Z4852⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5755,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2503 u108 108),(R Z6845 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3880,Z5242⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5401,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1637,(R (R Z6056 u70 70) u85 85),Z1637,Z1637⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7599 u101 101),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R u69 Z4420 69)⟩,⟨⟨(R u78 (R (R Z703 u70 70) u77 77) 78),Z5514,(R u78 (R (R Z703 u70 70) u77 77) 78),(R u78 (R (R Z703 u70 70) u77 77) 78)⟩,⟨(R (R (R Z1975 u70 70) u101 101) u118 118),(R (R Z6472 u85 85) u101 101),(R (R (R Z1975 u70 70) u101 101) u118 118),(R (R (R Z1975 u70 70) u101 101) u118 118)⟩,Z3319,Z4777⟩,⟨⟨Z1034,Z5652,Z1034,Z1034⟩,⟨(R u44 Z2258 44),Z6755,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3593,Z4876⟩,⟨⟨Z1373,(R Z5785 u117 117),Z1373,Z1373⟩,⟨Z2613,(R (R Z6957 u70 70) u116 116),Z2613,Z2613⟩,(R u69 Z4020 69),Z5263⟩⟩,⟨⟨⟨(R u78 Z478 78),Z5434,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1726,Z6200,Z1726,Z1726⟩,⟨(R u121 Z3055 121),(R Z7653 u85 85),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R u69 Z4512 69)⟩,⟨⟨(R Z780 u14 14),Z5545,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u57 Z2095 57),(R Z6536 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3382,Z4803⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u118 118),Z5679,(R (R (R Z1127 u70 70) u85 85) u118 118),(R (R (R Z1127 u70 70) u85 85) u118 118)⟩,⟨(R u126 Z2380 126),Z6786,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3670,Z5200⟩,⟨⟨Z1432,(R Z5812 u117 117),Z1432,Z1432⟩,⟨Z2668,Z7052,Z2668,Z2668⟩,(R u69 Z4216 69),Z5283⟩⟩,⟨⟨⟨Z547,Z5457,Z547,Z547⟩,⟨Z1790,(R Z6292 u77 77),Z1790,Z1790⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7780 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R u69 Z4600 69)⟩,⟨⟨(R Z885 u20 20),(R Z5577 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u44 Z2193 44),Z6600,(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3447,Z4830⟩,⟨⟨(R (R Z1205 u20 20) u56 56),Z5719,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2415,Z6815,Z2415,Z2415⟩,Z3824,Z5224⟩,⟨⟨(R (R Z1498 u77 77) u85 85),Z5855,(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨Z2836,(R Z7325 u77 77),Z2836,Z2836⟩,(R u69 Z4272 69),(R Z5308 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5369 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1592,Z5998,Z1592,Z1592⟩,⟨(R u121 Z2954 121),(R Z7537 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R u69 Z4364 69)⟩,⟨⟨Z615,Z5488,Z615,Z615⟩,⟨(R u104 Z1857 104),Z6422,(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z3260,(R (R u69 Z4696 69) u117 117)⟩,⟨⟨(R u84 Z1002 84),(R Z5628 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u44 Z2246 44),(R Z6717 u70 70),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3550,Z4859⟩,⟨⟨Z1336,Z5762,Z1336,Z1336⟩,⟨(R u57 Z2521 57),(R Z6854 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3886,Z5248⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5413 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1649,(R (R Z6080 u70 70) u101 101),Z1649,Z1649⟩,⟨(R u57 Z3019 57),Z7615,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R u69 Z4436 69)⟩,⟨⟨(R u7 Z713 7),Z5519,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1995 7),(R Z6492 u85 85),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3323,Z4782⟩,⟨⟨(R Z1046 u5 5),Z5662,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u44 Z2262 44),Z6761,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3616,Z4883⟩,⟨⟨Z1389,(R Z5792 u117 117),Z1389,Z1389⟩,⟨Z2626,(R (R Z6973 u70 70) u85 85),Z2626,Z2626⟩,(R u69 Z4032 69),Z5268⟩⟩,⟨⟨⟨(R (R Z490 u66 66) u73 73),Z5438,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨Z1750,(R Z6226 u116 116),Z1750,Z1750⟩,⟨(R u121 Z3059 121),(R Z7672 u85 85),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R u69 Z4548 69)⟩,⟨⟨(R u78 Z800 78),Z5558,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u121 Z2121 121),(R Z6560 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3388,(R Z4809 u117 117)⟩,⟨⟨(R u7 Z1137 7),Z5692,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u126 Z2388 126),Z6795,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3732,Z5206⟩,⟨⟨(R u84 Z1437 84),Z5826,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7200 u116 116),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,(R u69 Z4224 69),(R Z5288 u117 117)⟩⟩,⟨⟨⟨(R u44 Z555 44),Z5464,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z6316,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨(R u126 Z3200 126),(R (R Z7821 u101 101) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R u69 Z4620 69)⟩,⟨⟨(R u84 Z905 84),Z5589,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2202,(R Z6632 u101 101),Z2202,Z2202⟩,Z3489,Z4837⟩,⟨⟨(R u120 Z1223 120),(R Z5728 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2428,(R Z6820 u85 85),Z2428,Z2428⟩,Z3835,Z5229⟩,⟨⟨(R u126 Z1535 126),(R Z5871 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2843,(R (R Z7359 u28 28) u77 77),Z2843,Z2843⟩,(R u69 Z4296 69),Z5320⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19388 ok19388)
