import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s40743 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473779) (lf 8781505947684724785178) (lf 57349)) (node (lf 10773348923200854310916) (lf 9150485866255372320796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852103) (lf 12885934144) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826572574823) (lf 16845668388) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13490135177) (lf 1116992772475125814) (lf 122058542137406) (lf 13490135177)) (node (lf 1351106279510458404) (lf 1008900880974053420) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62128917192781) (lf 1053962166686400588) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147479) (lf 2056262) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 16643981323) (lf 1204243) (lf 1204243)) (node (lf 12953460881) (lf 8855464075059188760628) (lf 12953460881) (lf 12953460881)) (node (lf 6107586635) (lf 9150593986731289870426) (lf 6107586635) (lf 6107586635)) (node (lf 3260681) (lf 7453160220494521352200) (lf 3260681) (lf 3260681))) (node (node (lf 50029725442067) (lf 10201169944) (lf 50029725442067) (lf 50029725442067)) (node (lf 69823216705591) (lf 1035933474257109050) (lf 69823216705591) (lf 69823216705591)) (node (lf 195719848542276) (lf 1130496974353940492) (lf 195719848542276) (lf 195719848542276)) (node (lf 3244351) (lf 7231979437793722482700) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335431) (lf 3473791) (lf 93469628776486) (lf 1335431)) (node (lf 1368103) (lf 10470015004) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 13422395464) (lf 50032947060803) (lf 50032947060803)) (node (lf 8855513644349823500462) (lf 16845684774) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 81000834017453136196747268) (lf 12886040640) (lf 130855843250256) (lf 81000834017453136196747268)) (node (lf 8707709976289488486540) (lf 1026915281496997932) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1080987069898670224) (lf 128657222615126) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 206716307161176) (lf 1130514569895690302) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 29139004465171) (lf 1035947770123173978) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 7379562420672666271798) (lf 1482805) (lf 1482805)) (node (lf 794653) (lf 1080987064327864416) (lf 794653) (lf 794653)) (node (lf 3227925) (lf 130851011411976) (lf 3227925) (lf 3227925))) (node (node (lf 1946378253) (lf 8634040080386325397528) (lf 1946378253) (lf 1946378253)) (node (lf 12953575613) (lf 14630469690) (lf 12953575613) (lf 12953575613)) (node (lf 16040911015) (lf 16442884116) (lf 16040911015) (lf 16040911015)) (node (lf 3260743) (lf 84672327663636) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 83571944439832) (lf 936839987327451174) (lf 4630618117)) (node (lf 1368229) (lf 7379508371979579588652) (lf 1368229) (lf 1368229)) (node (lf 1053962173196812426) (lf 8043744296414825070664) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507057660081) (lf 1103489672254357546) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 253959) (lf 622599) (lf 8781650089261079969866) (lf 253959)) (node (lf 12819243183) (lf 1035926877187293236) (lf 12819243183) (lf 12819243183)) (node (lf 48934106488855) (lf 15033417824) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058959936815292) (lf 138002265882694) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 810733704834072708) (lf 126452293746699) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11437512784544503578646) (lf 963870381587398710) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245099727) (lf 1117024657439916144) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309861) (lf 81373255860236) (lf 3309861) (lf 3309861))) (node (node (lf 12953297049) (lf 774704902915325980) (lf 12953297049) (lf 12953297049)) (node (lf 14161633475) (lf 1026943867054456890) (lf 14161633475) (lf 14161633475)) (node (lf 2040049) (lf 1130507970141470742) (lf 2040049) (lf 2040049)) (node (lf 3359063) (lf 7453340371076686266388) (lf 3359063) (lf 3359063)))) (node (node (node (lf 319495) (lf 1116987274916986924) (lf 111062486171696) (lf 319495)) (node (lf 90068884478223274941366282) (lf 1035922479140782124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 9150666034429723279432) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 1103489672657010736) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 15033491552) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333678124) (lf 117659824472116) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53332287348761) (lf 8412697199984778100822) (lf 53332287348761) (lf 53332287348761)) (node (lf 3219847) (lf 138002668650576) (lf 3219847) (lf 3219847))) (node (node (lf 963870386017198214) (lf 8486322012608304431128) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1414162721943142426) (lf 8412697182392592056374) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913040483) (lf 1130507969201946632) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 8191102043237306908684) (lf 3244337) (lf 3244337))) (node (node (lf 2885984291) (lf 7379517370382741323804) (lf 2885984291) (lf 2885984291)) (node (lf 125357748953220) (lf 8265042170506912530496) (lf 125357748953220) (lf 125357748953220)) (node (lf 131407411765419) (lf 1130511268944838682) (lf 131407411765419) (lf 131407411765419)) (node (lf 3424615) (lf 855766397270605846) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286731) (lf 3424633) (lf 104464611000356) (lf 286731)) (node (lf 99517413499043) (lf 1035913683047907356) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120437257) (lf 981890280339488832) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324303) (lf 137999715713060) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 221195) (lf 475147) (lf 114362363281476) (lf 221195)) (node (lf 97318390292621) (lf 125355869110316) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 1026943867054456908) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800631) (lf 16846028880) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 1138814) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 900819985864540214) (lf 1466419) (lf 1466419)) (node (lf 122610245066955) (lf 8634112174264247173210) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 91268592222216) (lf 3195149) (lf 3195149))) (node (node (lf 85231410240267290920763402) (lf 117657945423896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96114251527134608588390430) (lf 109956263641146) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15369789637) (lf 16845471756) (lf 15369789637) (lf 15369789637)) (node (lf 3408193) (lf 882782498684698636) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 819738704125280280) (lf 107763280150566) (lf 1597579)) (node (lf 10847144907794593103878) (lf 8486484144393913319452) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 1053952271081635912) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 137999849930790) (lf 1974385) (lf 1974385))) (node (node (lf 702640716170477700) (lf 1116998270033264704) (lf 7674728344649111994430) (lf 702640716170477700)) (node (lf 3288719403) (lf 1035922480751755308) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 123159932829786) (lf 6107619411) (lf 6107619411)) (node (lf 140754200477940) (lf 1103503967247908926) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 83417800140907063963435012) (lf 1117012563684425818) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 169328347742228) (lf 8412580088802280210486) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825498701915) (lf 1035953267077333092) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 855758701897170952) (lf 3227927) (lf 3227927))) (node (node (lf 86322065875085) (lf 8265123213309972791320) (lf 86322065875085) (lf 86322065875085)) (node (lf 17248559281) (lf 15704342586) (lf 17248559281) (lf 17248559281)) (node (lf 1892581) (lf 1130514567077117972) (lf 1892581) (lf 1892581)) (node (lf 3162443) (lf 7010501419716539875348) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 10470088732) (lf 111062083518506) (lf 9463472261)) (node (lf 11879620745) (lf 819749694074175532) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921869) (lf 8265123239698251857992) (lf 44535388921869) (lf 44535388921869)) (node (lf 9445818464107209818288) (lf 1103492970789290026) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 81605370723245044590002182) (lf 123151745384455) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 105565196386356) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151174) (lf 136354743648356) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1720444884563509310) (lf 16845045830) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 47832447000599) (lf 94568200896536) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642742935) (lf 100064014467126) (lf 105015642742935) (lf 105015642742935)) (node (lf 123160269340878) (lf 1130484879457419272) (lf 123160269340878) (lf 123160269340878)) (node (lf 3260711) (lf 7453160222693544607756) (lf 3260711) (lf 3260711))) (node (node (lf 15101075613) (lf 8486276978811053899804) (lf 15101075613) (lf 15101075613)) (node (lf 55530505150531) (lf 1053968763756265530) (lf 55530505150531) (lf 55530505150531)) (node (lf 1925227) (lf 1130517865746268182) (lf 1925227) (lf 1925227)) (node (lf 3342681) (lf 6272586621870053474326) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1368199) (lf 12080021515) (lf 7231979457584931782704) (lf 1368199)) (node (lf 129204227498147) (lf 105564659515436) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 15033172044) (lf 7449862223) (lf 7449862223)) (node (lf 2056403) (lf 1103496269726875696) (lf 2056403) (lf 2056403))) (node (node (lf 5435957257) (lf 15301640203) (lf 5435957257) (lf 5435957257)) (node (lf 11216124835161333661712) (lf 126455917625396) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 66526963769417) (lf 981902374967394390) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293443) (lf 134706147213400) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346069) (lf 819738703521300504) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058221) (lf 981884782781349942) (lf 12685058221) (lf 12685058221)) (node (lf 7181459523) (lf 1130514566271811592) (lf 7181459523) (lf 7181459523)) (node (lf 3424565) (lf 765688908372852748) (lf 3424565) (lf 3424565))) (node (node (lf 12013838499) (lf 900805692213379100) (lf 12013838499) (lf 12013838499)) (node (lf 56630151012419) (lf 1008911876090331200) (lf 56630151012419) (lf 56630151012419)) (node (lf 9224435015574619766954) (lf 1130514567479771162) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3441003) (lf 7231889373497756303386) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548899) (lf 3539321) (lf 7231979450987862016036) (lf 548899)) (node (lf 15369347237) (lf 117658213859356) (lf 15369347237) (lf 15369347237)) (node (lf 14027399365) (lf 8855464081656258527296) (lf 14027399365) (lf 14027399365)) (node (lf 132507192090855) (lf 1103503965503078436) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1269899) (lf 119856096297018) (lf 13556596806) (lf 1269899)) (node (lf 97318390243469) (lf 136350985551916) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178595529) (lf 125352782102604) (lf 132505178595529) (lf 132505178595529)) (node (lf 16712130791) (lf 16846143582) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 1035945568885194763) (lf 14161191059) (lf 14161191059)) (node (lf 3557187603) (lf 981884780365168694) (lf 3557187603) (lf 3557187603)) (node (lf 1126021967331868826) (lf 1053962168028708954) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162383) (lf 792708307113869320) (lf 3162383) (lf 3162383))) (node (node (lf 120407060603027) (lf 126454038577176) (lf 120407060603027) (lf 120407060603027)) (node (lf 12886466742) (lf 622650) (lf 12886466742) (lf 12886466742)) (node (lf 130307497435301) (lf 1130517865075179532) (lf 130307497435301) (lf 130307497435301)) (node (lf 3547567) (lf 7674755338759085572108) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 10201686040) (lf 11140792358) (lf 7158066364012550996100)) (node (lf 12282290339) (lf 8412724189696705167388) (lf 12282290339) (lf 12282290339)) (node (lf 120410416439491) (lf 119860189937736) (lf 120410416439491) (lf 120410416439491)) (node (lf 1657386792661942320) (lf 137999850078246) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 139275) (lf 963880280480464968) (lf 936853181466984510) (lf 139275)) (node (lf 3154468903) (lf 7379517383576880857140) (lf 3154468903) (lf 3154468903)) (node (lf 14698602707) (lf 131956025983066) (lf 14698602707) (lf 14698602707)) (node (lf 2056429) (lf 134703328313412) (lf 2056429) (lf 2056429))) (node (node (lf 99516339626131) (lf 1035951068926492768) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098981675319574692) (lf 9150449851752004452406) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 69825364451359) (lf 8855491124144743727206) (lf 69825364451359) (lf 69825364451359)) (node (lf 3490073) (lf 882780299661443080) (lf 3490073) (lf 3490073))) (node (node (lf 846763051944411276) (lf 9150593950447406153752) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033730115) (lf 981902372551442490) (lf 5033730115) (lf 5033730115)) (node (lf 16711999689) (lf 1130488178931875862) (lf 16711999689) (lf 16711999689)) (node (lf 3178833) (lf 104463537258516) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000375941) (lf 85770362912779) (lf 7231979454286396899370) (lf 10000375941)) (node (lf 96768164659336) (lf 8633895976193365557292) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388872717) (lf 9150593976835685220424) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 1103503965905731626) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 136348770959436) (lf 1695889) (lf 1695889)) (node (lf 8781505959783715651750) (lf 109963242962996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135254830145746) (lf 136354877866086) (lf 135254830145746) (lf 135254830145746)) (node (lf 17249018049) (lf 138004682096710) (lf 17249018049) (lf 17249018049))) (node (node (lf 84023517546408279781031942) (lf 810731499703140376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107989974220161174) (lf 125356540198966) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510338129) (lf 1130493675550572552) (lf 6510338129) (lf 6510338129)) (node (lf 3195179) (lf 7231817308207136849932) (lf 3195179) (lf 3195179))) (node (node (lf 15101075601) (lf 98966515908636) (lf 15101075601) (lf 15101075601)) (node (lf 11953940559313576148996) (lf 1080992560946430010) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1630361895557480490) (lf 1130534358420930582) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3342687) (lf 104463671476246) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9740205138888510980100) (lf 100064618299446) (lf 96762929397808) (lf 9740205138888510980100)) (node (lf 1053937981860438154) (lf 109962706092076) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14966972619) (lf 16107044940) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 1103503966308384816) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 15435874315) (lf 11879456909) (lf 11879456909)) (node (lf 12953460911) (lf 12080627764) (lf 12953460911) (lf 12953460911)) (node (lf 12691900407449987498056) (lf 1026938371241181270) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3449251) (lf 630578719320277000) (lf 3449251) (lf 3449251))) (node (node (lf 1261056275853262856) (lf 981868287690752024) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 35738356244535) (lf 1035927978309894198) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772475619) (lf 137997836812296) (lf 15772475619) (lf 15772475619)) (node (lf 3424567) (lf 7674638245168773726220) (lf 3424567) (lf 3424567))) (node (node (lf 15235113123) (lf 864776895462899740) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 117660629778496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726061) (lf 1130525562596212762) (lf 15906726061) (lf 15906726061)) (node (lf 3309935) (lf 765696604954247194) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 882795692824231972) (lf 1204357)) (node (lf 99517413499013) (lf 126454307012636) (lf 99517413499013) (lf 99517413499013)) (node (lf 114362699776136) (lf 1035933475868033088) (lf 114362699776136) (lf 114362699776136)) (node (lf 131407411994831) (lf 1130496976098770982) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 42334217805837) (lf 136348770959418) (lf 15972810822) (lf 42334217805837)) (node (lf 130303739076749) (lf 8412697176895033917484) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353681) (lf 119861129461846) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577781943) (lf 1130511271360757822) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 1117010364392734806) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 1053942375476838454) (lf 12148170899) (lf 12148170899)) (node (lf 794715) (lf 8855473106447699329120) (lf 794715) (lf 794715)) (node (lf 3293455) (lf 111059801817096) (lf 3293455) (lf 3293455))) (node (node (lf 119857170497674) (lf 10201579544) (lf 119857170497674) (lf 119857170497674)) (node (lf 1581121) (lf 128649974612026) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 1130494775867523092) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342661) (lf 936825694213242892) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483101701) (lf 1035911486239457304) (lf 855775194571587622) (lf 2483101701)) (node (lf 15503646887) (lf 8634112140179386712092) (lf 15503646887) (lf 15503646887)) (node (lf 1053962173398212802) (lf 128656283091016) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194321) (lf 1130500274902138922) (lf 16175194321) (lf 16175194321))) (node (node (lf 647185) (lf 1053952273028038728) (lf 1071961172301512766) (lf 647185)) (node (lf 7449468967) (lf 819754096684089396) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 126458870415456) (lf 14698569875) (lf 14698569875)) (node (lf 2105533) (lf 1130525565414785092) (lf 2105533) (lf 2105533))) (node (node (lf 6641530511650192507012) (lf 1080989264223535204) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098981675319459988) (lf 8043681236124437119030) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 105785658223678075989245982) (lf 1080990362862747750) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277083) (lf 999873890375745544) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 8634112137980363456536) (lf 4228112407) (lf 4228112407)) (node (lf 5570650179) (lf 1035947767908483130) (lf 5570650179) (lf 5570650179)) (node (lf 1974501) (lf 1103478675795738646) (lf 1974501) (lf 1974501)) (node (lf 3342673) (lf 114359142055956) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221666949) (lf 1035922481624170540) (lf 936842186887659562) (lf 13221666949)) (node (lf 58827831877675) (lf 94563100737580) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 8855473093253559795784) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 16443113520) (lf 2007267) (lf 2007267))) (node (node (lf 1695879) (lf 14362001419) (lf 1695879) (lf 1695879)) (node (lf 62126769446957) (lf 12080218164) (lf 62126769446957) (lf 62126769446957)) (node (lf 135254830145686) (lf 15704506474) (lf 135254830145686) (lf 135254830145686)) (node (lf 1157561459784024256) (lf 1103503968053215306) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 118209782145171) (lf 7084369463003828371480) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576050203) (lf 136351656640566) (lf 34638576050203) (lf 34638576050203)) (node (lf 17248821471) (lf 1130500272620437512) (lf 17248821471) (lf 17248821471)) (node (lf 3391789) (lf 7453223273088327909388) (lf 3391789) (lf 3391789))) (node (node (lf 123158188490896) (lf 8412526031313100505116) (lf 123158188490896) (lf 123158188490896)) (node (lf 109964384813188) (lf 900825483691229248) (lf 109964384813188) (lf 109964384813188)) (node (lf 130307900334283) (lf 1130500273828397082) (lf 130307900334283) (lf 130307900334283)) (node (lf 3457381) (lf 114359276273686) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10268778629) (lf 12214919222) (lf 12751257662) (lf 10268778629)) (node (lf 26941055131685) (lf 8486403088396713525292) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 1008923970718318668) (lf 1712209) (lf 1712209)) (node (lf 2007221) (lf 16443228222) (lf 2007221) (lf 2007221))) (node (node (lf 14026940553) (lf 16107044875) (lf 14026940553) (lf 14026940553)) (node (lf 16174686381) (lf 8265123228703135580212) (lf 16174686381) (lf 16174686381)) (node (lf 103972048137830297584074776) (lf 1117010363788755030) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3383707) (lf 7453151213295266594824) (lf 3383707) (lf 3383707))) (node (node (lf 10268876937) (lf 109961363914776) (lf 10268876937) (lf 10268876937)) (node (lf 69823350956087) (lf 105558217064506) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772442787) (lf 1130485979237498892) (lf 15772442787) (lf 15772442787)) (node (lf 3473723) (lf 111060070252556) (lf 3473723) (lf 3473723))) (node (node (lf 55528894275619) (lf 109961632350236) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646665) (lf 126456722931776) (lf 1646665) (lf 1646665)) (node (lf 1080994218402152620) (lf 1103475378200330276) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3457393) (lf 10335485978) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 91270471270436) (lf 155653)) (node (lf 11611185315) (lf 10469605404) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453641) (lf 8634040102376557953088) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574799) (lf 1130507971080994852) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7379382255801213173892) (lf 100064618856502) (lf 130854635290686) (lf 7379382255801213173892)) (node (lf 1351106279510458380) (lf 117659287601196) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62128917192777) (lf 1080983764853276748) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147447) (lf 16443326538) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 16644137080) (lf 1543675923) (lf 1543675923)) (node (lf 16174817457) (lf 1026919679543509044) (lf 16174817457) (lf 16174817457)) (node (lf 6107586587) (lf 8634103167064992415834) (lf 6107586587) (lf 6107586587)) (node (lf 3293449) (lf 6272586614173472079880) (lf 3293449) (lf 3293449))) (node (node (lf 50031738724379) (lf 1008889885857775640) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705583) (lf 1053947873035026490) (lf 69823216705583) (lf 69823216705583)) (node (lf 195719848542244) (lf 1103478675124649996) (lf 195719848542244) (lf 195719848542244)) (node (lf 3277119) (lf 7453340366678639755276) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597575) (lf 3539327) (lf 8781415882289246978086) (lf 1597575)) (node (lf 56628540137507) (lf 8043744272225569259548) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829979623499) (lf 981894675969966152) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080995317913600174) (lf 1130507971215212582) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 95118293082253) (lf 963875882433953856) (lf 14898937944) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 8634112148975479734316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8855446076609906933904) (lf 131955757547606) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 25233924214) (lf 1130517868430622782) (lf 25233924214) (lf 25233924214))) (node (node (lf 29139004497941) (lf 1035947770391609434) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140480991253) (lf 864791189114060854) (lf 29140480991253) (lf 29140480991253)) (node (lf 630813) (lf 1117015861346893920) (lf 630813) (lf 630813)) (node (lf 3277077) (lf 7231979435594699227144) (lf 3277077) (lf 3277077))) (node (node (lf 1946329101) (lf 8855401009271242670104) (lf 1946329101) (lf 1946329101)) (node (lf 12953575601) (lf 15033172026) (lf 12953575601) (lf 12953575601)) (node (lf 1108016365720846502) (lf 16845537300) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293511) (lf 6272631656766815633428) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483200005) (lf 83572212875288) (lf 999890383050309670) (lf 2483200005)) (node (lf 11879637129) (lf 98967589650476) (lf 11879637129) (lf 11879637129)) (node (lf 8634058124478159274122) (lf 8265105225299742343240) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952529) (lf 1130511270018580522) (lf 17248952529) (lf 17248952529))) (node (node (lf 385055) (lf 622603) (lf 999913472794493008) (lf 385055)) (node (lf 16040468655) (lf 1080962874132086836) (lf 16040468655) (lf 16040468655)) (node (lf 47834326425623) (lf 126459138850916) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826438225983) (lf 134704133701702) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 810733705035423876) (lf 1117021359777448042) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11437512780695877238806) (lf 981884780365316150) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926708973774) (lf 1103458883646619656) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162407) (lf 6124994649384040972300) (lf 3162407) (lf 3162407))) (node (node (lf 15100780697) (lf 94568469331996) (lf 15100780697) (lf 15100780697)) (node (lf 15235375299) (lf 1053965465221333050) (lf 15235375299) (lf 15235375299)) (node (lf 1974473) (lf 1130511268676403222) (lf 1974473) (lf 1974473)) (node (lf 3178841) (lf 8781505944386189901844) (lf 3178841) (lf 3178841)))) (node (node (node (lf 581639) (lf 94567329153068) (lf 114361021104176) (lf 581639)) (node (lf 90068884532267570048622602) (lf 1053936877918699564) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 1080973870188331080) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 134701986136112) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 15033171979) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 119858847760436) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426882121) (lf 8486484176279750525014) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227907) (lf 1130525566220091472) (lf 3227907) (lf 3227907))) (node (node (lf 963870385950048390) (lf 8633895965198249279512) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559221) (lf 8486484158687564480566) (lf 12953559221) (lf 12953559221)) (node (lf 7181475939) (lf 1103489669972656136) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 765688907164893196) (lf 3309873) (lf 3309873))) (node (node (lf 2886000675) (lf 100066027552796) (lf 2886000675) (lf 2886000675)) (node (lf 56629748359235) (lf 900825487046672448) (lf 56629748359235) (lf 56629748359235)) (node (lf 9224444023324234498250) (lf 134700509741082) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3457383) (lf 7453340372176197894166) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 111061680865316) (lf 548875)) (node (lf 125906229436579) (lf 1080949679992700956) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166948361) (lf 8634085138372831739968) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438291535) (lf 1103492970386636836) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 352267) (lf 1138746) (lf 13154058308) (lf 352267)) (node (lf 130304007577771) (lf 126455380754476) (lf 130304007577771) (lf 130304007577771)) (node (lf 101553901283135817486237712) (lf 1053965465221333068) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986798679) (lf 2007128) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 1008923973335646294) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 100060658876470) (lf 3691421747) (lf 3691421747)) (node (lf 122610245001371) (lf 8855473103149164445786) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 7231871349203642138632) (lf 3244301) (lf 3244301))) (node (node (lf 85232590831888008332066826) (lf 119856968712216) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96114251522628260181950494) (lf 13422362682) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15906676933) (lf 1130507969470382092) (lf 15906676933) (lf 15906676933)) (node (lf 3440961) (lf 909804095509413900) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 900803493189845003) (lf 11140644902) (lf 1335443)) (node (lf 10847144912193109417990) (lf 8855419025868775440412) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291179273090748661770) (lf 1117002666804346952) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856716849) (lf 1130514568285077542) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 774698310208405636) (lf 13422878792) (lf 882809986475393086) (lf 774698310208405636)) (node (lf 3288719399) (lf 8855491092258906521644) (lf 3288719399) (lf 3288719399)) (node (lf 5839151171) (lf 125358956118106) (lf 5839151171) (lf 5839151171)) (node (lf 2056427) (lf 1130525565012131902) (lf 2056427) (lf 2056427))) (node (node (lf 10182728842672787832836) (lf 119855828156506) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103915996995733) (lf 8486367065097252634678) (lf 103915996995733) (lf 103915996995733)) (node (lf 69825498701911) (lf 8855491123045232099428) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277079) (lf 8781505937789120135176) (lf 3277079) (lf 3277079))) (node (node (lf 10537312397) (lf 981868290106933272) (lf 10537312397) (lf 10537312397)) (node (lf 1153027620231151792) (lf 16107044922) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16712081639) (lf 1130517865612050452) (lf 16712081639) (lf 16712081639)) (node (lf 3195211) (lf 91269397528596) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000343173) (lf 10470121500) (lf 114360618450986) (lf 10000343173)) (node (lf 1450149) (lf 7084369473998944649260) (lf 1450149) (lf 1450149)) (node (lf 5167996997) (lf 9150566955237920948296) (lf 5167996997) (lf 5167996997)) (node (lf 974947) (lf 1130514568553513002) (lf 974947) (lf 974947))) (node (node (lf 1187979) (lf 123151745384459) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 8412580087702768582708) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151126) (lf 15301853284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884026638398) (lf 134705073340486) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 84022336846697872777953286) (lf 7895981166252251250712) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322647) (lf 117659958689846) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610177982670) (lf 1130485978969063432) (lf 122610177982670) (lf 122610177982670)) (node (lf 3309863) (lf 8781325796003048243212) (lf 3309863) (lf 3309863))) (node (node (lf 12953264273) (lf 6715425576528734748700) (lf 12953264273) (lf 12953264273)) (node (lf 55530505183301) (lf 1080990361923141690) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076604459) (lf 137998776336406) (lf 61030076604459) (lf 61030076604459)) (node (lf 3211615) (lf 7453223278585886048278) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1122313) (lf 12080734260) (lf 855780692129726512) (lf 1122313)) (node (lf 129204361715875) (lf 8412580083304722071596) (lf 129204361715875) (lf 129204361715875)) (node (lf 14027448523) (lf 15301640268) (lf 14027448523) (lf 14027448523)) (node (lf 2056371) (lf 1130517867491098672) (lf 2056371) (lf 2056371))) (node (node (lf 5436219409) (lf 15301959780) (lf 5436219409) (lf 5436219409)) (node (lf 11879702701) (lf 128654940913716) (lf 11879702701) (lf 11879702701)) (node (lf 53332287234073) (lf 8412724221582542372950) (lf 53332287234073) (lf 53332287234073)) (node (lf 3318163) (lf 138004682096728) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346057) (lf 864774695634288664) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058205) (lf 8634085132875273601078) (lf 12685058205) (lf 12685058205)) (node (lf 15772459235) (lf 1103496267042521096) (lf 15772459235) (lf 15772459235)) (node (lf 3473717) (lf 8191120057635816423436) (lf 3473717) (lf 3473717))) (node (node (lf 15235063971) (lf 85767007715356) (lf 15235063971) (lf 15235063971)) (node (lf 56630687883331) (lf 1035933474257207360) (lf 56630687883331) (lf 56630687883331)) (node (lf 9224444022773874507946) (lf 1130517866014703642) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3457387) (lf 765696603746287642) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 7453340379872779288612) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 119857237147676) (lf 12148056197) (lf 12148056197)) (node (lf 114912455598217) (lf 1026926276613275712) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192090831) (lf 1130525563267301412) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1400971) (lf 126452897726522) (lf 13959299142) (lf 1400971)) (node (lf 103915728511117) (lf 11543756844) (lf 103915728511117) (lf 103915728511117)) (node (lf 132506252353743) (lf 1053968763756265548) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130775) (lf 16443621486) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403111059) (lf 1053959967663112203) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 1008906378532044854) (lf 3959873587) (lf 3959873587)) (node (lf 1126021967331803290) (lf 1080983765792981082) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211535) (lf 104462731952136) (lf 3211535) (lf 3211535))) (node (node (lf 85772310036618) (lf 128653061865496) (lf 85772310036618) (lf 85772310036618)) (node (lf 12886466734) (lf 119852807847994) (lf 12886466734) (lf 12886466734)) (node (lf 9003074083391570215076) (lf 1130525561656688652) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178821) (lf 909804096448970764) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 963853892201398296) (lf 122056931524646) (lf 1089541)) (node (lf 15503515811) (lf 9150593952646429409308) (lf 15503515811) (lf 15503515811)) (node (lf 129206509461699) (lf 123158724870216) (lf 129206509461699) (lf 129206509461699)) (node (lf 202317723467824) (lf 1103503965637296166) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 139271) (lf 1026930675263766600) (lf 104459510792254) (lf 139271)) (node (lf 4228243499) (lf 100067638165556) (lf 4228243499) (lf 4228243499)) (node (lf 14430134467) (lf 136354072559706) (lf 14430134467) (lf 14430134467)) (node (lf 2056381) (lf 138001863196740) (lf 2056381) (lf 2056381))) (node (node (lf 99516339658901) (lf 1080987065200279648) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098981675319574676) (lf 864791192469504054) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 69825364418591) (lf 9150639029324633423974) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162395) (lf 909801896486158344) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 1008889887871205400) (lf 2080595991) (lf 2080595991)) (node (lf 5570601027) (lf 117656200593466) (lf 5570601027) (lf 5570601027)) (node (lf 2040039) (lf 1130493676490096662) (lf 2040039) (lf 2040039)) (node (lf 3211601) (lf 107762072190996) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074117765) (lf 11543085063) (lf 855777393594843178) (lf 11074117765)) (node (lf 1400875) (lf 819749698637578284) (lf 1400875) (lf 1400875)) (node (lf 5436448781) (lf 1008916276150272072) (lf 5436448781) (lf 5436448781)) (node (lf 1666396739890462770) (lf 1130525563669954602) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433739) (lf 8456339467) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 8265042163909842763828) (lf 1450033) (lf 1450033)) (node (lf 122060220809366) (lf 15436071014) (lf 122060220809366) (lf 122060220809366)) (node (lf 17248952545) (lf 1103496271471706186) (lf 17248952545) (lf 17248952545))) (node (node (lf 100615582834835) (lf 98966247473176) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107986125593821334) (lf 126456051843126) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690018385) (lf 1130494775062216712) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244331) (lf 693631313126834188) (lf 3244331) (lf 3244331))) (node (node (lf 105563586494608) (lf 7896017197248293535772) (lf 105563586494608) (lf 105563586494608)) (node (lf 125907571876035) (lf 128651317035066) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407546245347) (lf 1130493676758532122) (lf 131407546245347) (lf 131407546245347)) (node (lf 3375461) (lf 107762206408726) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9740205143286557491204) (lf 864791188308672519) (lf 936845485422542896) (lf 9740205143286557491204)) (node (lf 1053936882281627786) (lf 7896107278036934131756) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16040714443) (lf 16643981388) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056518695862450) (lf 1130525564072607792) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026940557) (lf 15704342539) (lf 14026940557) (lf 14026940557)) (node (lf 16174686383) (lf 8043744285419708792884) (lf 16174686383) (lf 16174686383)) (node (lf 12691792317210438467608) (lf 1035945570495938646) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3482023) (lf 7453115184498247565320) (lf 3482023) (lf 3482023))) (node (node (lf 10268893333) (lf 83571339903000) (lf 10268893333) (lf 10268893333)) (node (lf 69823350956091) (lf 1053942376819408950) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007363) (lf 1103503963624030216) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 792710506137124876) (lf 3522871) (lf 3522871))) (node (node (lf 8338730055520019054755) (lf 105563585773596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 119859653066816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177957) (lf 1130534358689366042) (lf 16175177957) (lf 16175177957)) (node (lf 3375473) (lf 8781415875692177211418) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 909817289648947236) (lf 1335429)) (node (lf 125906229502117) (lf 128653330300956) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 1053947874377547840) (lf 1663051) (lf 1663051)) (node (lf 131407411994799) (lf 1103478676869480486) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 80999653353768227677749252) (lf 105558217064459) (lf 114362765934666) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 8486484153190006341676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1080987069898670280) (lf 123159664394326) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16577650871) (lf 134702925660222) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 117656804900950) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 1080963973643714614) (lf 12282388643) (lf 12282388643)) (node (lf 745549) (lf 1035951068054077536) (lf 745549) (lf 745549)) (node (lf 3326223) (lf 114358336749576) (lf 3326223) (lf 3326223))) (node (node (lf 1286173) (lf 8043744270026546003992) (lf 1286173) (lf 1286173)) (node (lf 175926223028272) (lf 131948912148538) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400242012121219142) (lf 1130496974890811412) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3162439) (lf 8781650055176219508748) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 1053925885017407512) (lf 8781505954281794551846) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 8855473069064303984668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982089117834) (lf 131954818023496) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194289) (lf 16443064362) (lf 16175194289) (lf 16175194289))) (node (node (lf 253963) (lf 1053952273296474184) (lf 107758045675588) (lf 253963)) (node (lf 7449600047) (lf 864790088797077556) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 128657893703776) (lf 1761367) (lf 1761367)) (node (lf 2007277) (lf 1103512763743715396) (lf 2007277) (lf 2007277))) (node (node (lf 702645114753925252) (lf 1117018061242564708) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1499191) (lf 9150485880549023481910) (lf 1499191) (lf 1499191)) (node (lf 123710025195735) (lf 1117019159881777254) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178789) (lf 909801897425715208) (lf 3178789) (lf 3178789))) (node (node (lf 6375596055) (lf 9150620972045170425880) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 1053962166686400570) (lf 13624713411) (lf 13624713411)) (node (lf 2040037) (lf 1130500273559961622) (lf 2040037) (lf 2040037)) (node (lf 3195219) (lf 9932832788) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13221798021) (lf 1053936880133685292) (lf 999892582073565226) (lf 13221798021)) (node (lf 58827831894059) (lf 11543199788) (lf 58827831894059) (lf 58827831894059)) (node (lf 6376005711) (lf 1035937873914544200) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 16845766704) (lf 2007251) (lf 2007251))) (node (node (lf 1695919) (lf 14362435670) (lf 1695919) (lf 1695919)) (node (lf 62125695672337) (lf 1008905279020564532) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108007568553951382) (lf 136355548954736) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162371) (lf 1130525565817438282) (lf 3162371) (lf 3162371))) (node (node (lf 819738705199775878) (lf 100065759117336) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1414164371814629418) (lf 12214845494) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 17248821457) (lf 16442785800) (lf 17248821457) (lf 17248821457)) (node (lf 3440941) (lf 738667310608580620) (lf 3440941) (lf 3440941))) (node (node (lf 123158188458128) (lf 8486313007608072929308) (lf 123158188458128) (lf 123158188458128)) (node (lf 1026930679425286276) (lf 109964048269376) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307900137643) (lf 16442933274) (lf 130307900137643) (lf 130307900137643)) (node (lf 3539301) (lf 10067050518) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13490004101) (lf 12214951990) (lf 111063425695806) (lf 13490004101)) (node (lf 26941055131661) (lf 900814491930394668) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434569) (lf 1053959967663112268) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 16845881406) (lf 2023543) (lf 2023543))) (node (node (lf 1450129) (lf 16107266160) (lf 1450129) (lf 1450129)) (node (lf 106114751766673) (lf 9150566944242804670516) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 8412724223781565628506) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 82472499068936) (lf 3178761) (lf 3178761))) (node (node (lf 84122707067016) (lf 7896107267041817853976) (lf 84122707067016) (lf 84122707067016)) (node (lf 69823350956079) (lf 12885426234) (lf 69823350956079) (lf 69823350956079)) (node (lf 8634112179769926238370) (lf 1130488178260787212) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522875) (lf 114358605185036) (lf 3522875) (lf 3522875))) (node (node (lf 55528894341157) (lf 8043681221830785957916) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 128655746220096) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 1130496975964553252) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 122056126218266) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 765702102512386084) (lf 286725)) (node (lf 12148056227) (lf 963856087936237596) (lf 12148056227) (lf 12148056227)) (node (lf 48933166964745) (lf 963875881829974080) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438324327) (lf 1103489671851704356) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1138699) (lf 5100748811) (lf 13153910852) (lf 1138699)) (node (lf 1351104630041640972) (lf 119858310889516) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53331750363153) (lf 1117012562409111628) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800679) (lf 16845979722) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 1106046) (lf 1812111379) (lf 1812111379)) (node (lf 16174686353) (lf 1080962875072053300) (lf 16174686353) (lf 16174686353)) (node (lf 6107521051) (lf 8855464095949909688410) (lf 6107521051) (lf 6107521051)) (node (lf 3326217) (lf 693629114103578632) (lf 3326217) (lf 3326217))) (node (node (lf 32437673615379) (lf 1080947480969445400) (lf 32437673615379) (lf 32437673615379)) (node (lf 69823216672815) (lf 1116998268757737530) (lf 69823216672815) (lf 69823216672815)) (node (lf 1603336999258325028) (lf 1130500272888872972) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3350935) (lf 8781505939988143390732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 702645113813434392) (lf 96768163708966) (lf 1204363)) (node (lf 56628540203047) (lf 8634040082585348653084) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979639883) (lf 1008916274136842312) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317645164718) (lf 1103489671985922086) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 95118293049477) (lf 963875879145439243) (lf 15972810840) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 8855473077860397006892) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1080987069898621072) (lf 136353804124246) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 206716307161176) (lf 134702925807678) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 29138736029701) (lf 1053962168901124186) (lf 29138736029701) (lf 29138736029701)) (node (lf 169328347856932) (lf 105565330604086) (lf 169328347856932) (lf 169328347856932)) (node (lf 1826911) (lf 8634112179761805312100) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 855758700689211400) (lf 3162391) (lf 3162391))) (node (node (lf 10537361557) (lf 9150548914451132366872) (lf 10537361557) (lf 10537361557)) (node (lf 17248559295) (lf 15301640250) (lf 17248559295) (lf 17248559295)) (node (lf 16175128805) (lf 1130507970007253012) (lf 16175128805) (lf 16175128805)) (node (lf 3342663) (lf 6493992585651732906004) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630683653) (lf 85765799510027) (lf 792726998811541546) (lf 4630683653)) (node (lf 1450151) (lf 8486313016404165951532) (lf 1450151) (lf 1450151)) (node (lf 44535388921925) (lf 9150548940839411433544) (lf 44535388921925) (lf 44535388921925)) (node (lf 16174948529) (lf 134701583482922) (lf 16174948529) (lf 16174948529))) (node (node (lf 647199) (lf 1138764) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 98964502691892) (lf 11745452199) (lf 11745452199)) (node (lf 65427317907527) (lf 128658162139236) (lf 65427317907527) (lf 65427317907527)) (node (lf 1720444884563640414) (lf 138002668585030) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1237015) (lf 85772107743256) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 1053942375476985910) (lf 105015642841239) (lf 105015642841239)) (node (lf 123160269373654) (lf 1130480481410842632) (lf 123160269373654) (lf 123160269373654)) (node (lf 3211559) (lf 6272568601973985820684) (lf 3211559) (lf 3211559))) (node (node (lf 12953297041) (lf 8043555121041219354652) (lf 12953297041) (lf 12953297041)) (node (lf 1017928978064244931) (lf 1035953265466703930) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 2040009) (lf 137998776188950) (lf 2040009) (lf 2040009)) (node (lf 3211609) (lf 936830092259754004) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1122439) (lf 900818886352863239) (lf 11811881008) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 94566456180780) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 14362001484) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 138000521019440) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 15033524320) (lf 5435957261) (lf 5435957261)) (node (lf 91882494649641645491191824) (lf 123157382692916) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48934106505241) (lf 8634058128869695373398) (lf 48934106505241) (lf 48934106505241)) (node (lf 3252619) (lf 1130534362313244752) (lf 3252619) (lf 3252619))) (node (node (lf 1253401) (lf 8855256894083166552088) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 8634058111277509328950) (lf 12953559213) (lf 12953559213)) (node (lf 7181492323) (lf 134699301781512) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 7453250294686092181516) (lf 3375413) (lf 3375413))) (node (node (lf 3422871587) (lf 8633895967397272535068) (lf 3422871587) (lf 3422871587)) (node (lf 56630151028807) (lf 12885524544) (lf 56630151028807) (lf 56630151028807)) (node (lf 9224444023324234498218) (lf 137999044624410) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3359083) (lf 936831191771381782) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286739) (lf 3473785) (lf 114360215797796) (lf 286739)) (node (lf 12148121765) (lf 1116978477548535836) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852041) (lf 8486529200181396406336) (lf 48933703852041) (lf 48933703852041)) (node (lf 110620845065368920025317422) (lf 1130514568150859812) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 614411) (lf 117653516009483) (lf 122058944790596) (lf 614411)) (node (lf 95119232770189) (lf 128654404042796) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461298454544) (lf 1117015860944044108) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798647) (lf 2056280) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 1026938369496236043) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 12214288438) (lf 3959857203) (lf 3959857203)) (node (lf 120410684874907) (lf 1035947769519194202) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 747672309632122888) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897477251082) (lf 123155503644696) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691372719) (lf 981894675969933370) (lf 106115691372719) (lf 106115691372719)) (node (lf 15906676901) (lf 137998105100300) (lf 15906676901) (lf 15906676901)) (node (lf 3473729) (lf 76971720097804) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597587) (lf 83571944030232) (lf 111061815083046) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 9150566931048665137180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918090) (lf 109959619117128) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 202317723713616) (lf 1130517866820010022) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 774704907479523466) (lf 13422362635) (lf 8781532989073698357310) (lf 774704907479523466)) (node (lf 4228259887) (lf 1053936879261270060) (lf 4228259887) (lf 4228259887)) (node (lf 5839151123) (lf 126458467762266) (lf 5839151123) (lf 5839151123)) (node (lf 2056411) (lf 1103512763341062206) (lf 2056411) (lf 2056411))) (node (node (lf 10182836931262867980292) (lf 119856096591962) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 99517816152213) (lf 8633941017687197483062) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825364451415) (lf 1053967665586847844) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293463) (lf 882780298453483528) (lf 3293463) (lf 3293463))) (node (node (lf 12684861589) (lf 8486511163792654336024) (lf 12684861589) (lf 12684861589)) (node (lf 1597507) (lf 16643981370) (lf 1597507) (lf 1597507)) (node (lf 16175128777) (lf 1130525562193559572) (lf 16175128777) (lf 16175128777)) (node (lf 3244363) (lf 93468420816916) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074084997) (lf 1116978478555529244) (lf 11409227818) (lf 11074084997)) (node (lf 1351817) (lf 7379517379178834346028) (lf 1351817) (lf 1351817)) (node (lf 42336231399437) (lf 981894678385999944) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 1130517867088445482) (lf 974899) (lf 974899))) (node (node (lf 1187975) (lf 131950455947340) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 864790092957876276) (lf 16040452263) (lf 16040452263)) (node (lf 122609976631447) (lf 128658296356966) (lf 122609976631447) (lf 122609976631447)) (node (lf 17249018097) (lf 138003608223814) (lf 17249018097) (lf 17249018097))) (node (node (lf 84023517438318590189256710) (lf 8412490000317058220056) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855784546461073558) (lf 119858981978166) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1843297) (lf 1130488177992351752) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 6125012663782550487052) (lf 3326247) (lf 3326247))) (node (node (lf 15100747921) (lf 7379508363183486566428) (lf 15100747921) (lf 15100747921)) (node (lf 11953832472922519257092) (lf 1117019159478976570) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1630363545429098570) (lf 1103503964563554326) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3277151) (lf 91269531746326) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9739988966106397196292) (lf 1116991672695062580) (lf 8781505959779352690736) (lf 9739988966106397196292)) (node (lf 783720904639398026) (lf 864785694911365164) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966989007) (lf 15435874380) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 134701986283568) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 15435874311) (lf 9731940489) (lf 9731940489)) (node (lf 106114751783085) (lf 131953475846196) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769369) (lf 8486511197877514797142) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326211) (lf 1103512765488545886) (lf 3326211) (lf 3326211))) (node (node (lf 48929945329673) (lf 10201022488) (lf 48929945329673) (lf 48929945329673)) (node (lf 12684992669) (lf 1026920779055136822) (lf 12684992669) (lf 12684992669)) (node (lf 15369789635) (lf 1130517864806744072) (lf 15369789635) (lf 15369789635)) (node (lf 3522869) (lf 96766418878476) (lf 3522869) (lf 3522869))) (node (node (lf 11476983971) (lf 10469457948) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 1080969471202000960) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175177963) (lf 137999044771866) (lf 16175177963) (lf 16175177963)) (node (lf 3244399) (lf 7453250302382673575962) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 8781505953182282924068) (lf 1106053)) (node (lf 15369412773) (lf 123155772080156) (lf 15369412773) (lf 15369412773)) (node (lf 13490495625) (lf 8634112159970596012096) (lf 13490495625) (lf 13490495625)) (node (lf 132507192090799) (lf 1130534359360454692) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1663115) (lf 128651921014842) (lf 720966) (lf 1663115)) (node (lf 130304007577741) (lf 8486466138791496826924) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353737) (lf 1117024657037197388) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712130743) (lf 16846274670) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 1080981567373705302) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 1026920777309962294) (lf 12282405043) (lf 12282405043)) (node (lf 1126020317460381850) (lf 1117012562812010586) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244303) (lf 107761266884616) (lf 3244303) (lf 3244303))) (node (node (lf 119857237680266) (lf 131951596797976) (lf 119857237680266) (lf 119857237680266)) (node (lf 105565935550638) (lf 123151745384506) (lf 105565935550638) (lf 105565935550638)) (node (lf 1892455) (lf 1130534357749841932) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 8191264172823892541452) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 981868290710913048) (lf 130853024677926) (lf 872488965)) (node (lf 12282355879) (lf 1008892086894460956) (lf 12282355879) (lf 12282355879)) (node (lf 129207314800843) (lf 125357748158536) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194349) (lf 1130525563401519142) (lf 16175194349) (lf 16175194349))) (node (node (lf 253969) (lf 1026930675532202056) (lf 909831584239665214) (lf 253969)) (node (lf 7449468971) (lf 8043600170231632674868) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 14630764634) (lf 14430134419) (lf 14430134419)) (node (lf 2105589) (lf 134703328460868) (lf 2105589) (lf 2105589))) (node (node (lf 99516071190661) (lf 1117015861950873696) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098977826827436180) (lf 900819986133090358) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 105784551419033653416149022) (lf 1053968765098475622) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 936823494653034504) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 9150611964845915668504) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 1008926169741606970) (lf 5033746499) (lf 5033746499)) (node (lf 1892553) (lf 1130494776001740822) (lf 1892553) (lf 1892553)) (node (lf 3244369) (lf 9932685332) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221601413) (lf 11543085067) (lf 8781505956480817807402) (lf 13221601413)) (node (lf 58827026571307) (lf 864785690750566444) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695823) (lf 1026930674659786824) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 1103512761998884906) (lf 2023669) (lf 2023669))) (node (node (lf 1695883) (lf 14362001415) (lf 1695883) (lf 1695883)) (node (lf 62125695688749) (lf 8486403092794760036404) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108007568553951382) (lf 131957099724906) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17248952513) (lf 1130517869235929162) (lf 17248952513) (lf 17248952513))) (node (node (lf 118207768879251) (lf 8486313005409049673752) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974220062870) (lf 128655075131446) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510288977) (lf 1130496974085505032) (lf 6510288977) (lf 6510288977)) (node (lf 3260715) (lf 693631314334793740) (lf 3260715) (lf 3260715))) (node (node (lf 123155772539024) (lf 8043591149838238384156) (lf 123155772539024) (lf 123155772539024)) (node (lf 125907571875973) (lf 131949851967546) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407546245323) (lf 1130494776270176282) (lf 131407546245323) (lf 131407546245323)) (node (lf 3391845) (lf 10066903062) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9740205143287027277830) (lf 864791188308672523) (lf 999895880608448560) (lf 9740205143287027277830)) (node (lf 1053937981793255562) (lf 8043681230626878980140) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040845519) (lf 1032268) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 1103512762401538096) (lf 2040053) (lf 2040053))) (node (node (lf 1187977) (lf 15704612970) (lf 1187977) (lf 1187977)) (node (lf 12953460909) (lf 8265105214304626065460) (lf 12953460909) (lf 12953460909)) (node (lf 12691900407449987498008) (lf 9150666042126304673878) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3514795) (lf 630578720528236552) (lf 3514795) (lf 3514795))) (node (node (lf 84122774184073) (lf 105563317338136) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356211759) (lf 1080963974583681078) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007331) (lf 1130525561388253192) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 104463000387596) (lf 3359035) (lf 3359035))) (node (node (lf 1351717) (lf 8265006121918684200988) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 123158187999296) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175177901) (lf 1103473179177041956) (lf 16175177901) (lf 16175177901)) (node (lf 3408241) (lf 104463939911706) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 90165859631140) (lf 1597573)) (node (lf 125906229436549) (lf 131951865233436) (lf 125906229436549) (lf 125906229436549)) (node (lf 50033081294923) (lf 1080969472141819968) (lf 50033081294923) (lf 50033081294923)) (node (lf 1080995317913796814) (lf 1130500274633703462) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 81000833945388945089052676) (lf 12885426183) (lf 13556711498) (lf 81000833945388945089052676)) (node (lf 8707709976289488486564) (lf 8855419034664868462636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322158224) (lf 125358687682646) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1117028512710705334) (lf 138001460543550) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1220629) (lf 117656200593419) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 1116992771199549494) (lf 12282388627) (lf 12282388627)) (node (lf 745501) (lf 1053965466563592288) (lf 745501) (lf 745501)) (node (lf 3178773) (lf 9127526408) (lf 3178773) (lf 3178773))) (node (node (lf 15944730714125) (lf 8265105198911463276568) (lf 15944730714125) (lf 15944730714125)) (node (lf 21475369022) (lf 8456339514) (lf 21475369022) (lf 21475369022)) (node (lf 13208400242012121219110) (lf 1103478675661520916) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211591) (lf 82473304375316) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409392645) (lf 1080947482513244184) (lf 882796791127900198) (lf 1409392645)) (node (lf 11879637157) (lf 1035913684658733084) (lf 11879637157) (lf 11879637157)) (node (lf 1053955576127045770) (lf 136352864600136) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507191877809) (lf 16845717546) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 385035) (lf 1080973870792310856) (lf 936856480538820676) (lf 385035)) (node (lf 11879702699) (lf 900818886352912436) (lf 11879702699) (lf 11879702699)) (node (lf 52232775721031) (lf 131956428636256) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007229) (lf 1130534361507938372) (lf 2007229) (lf 2007229))) (node (node (lf 810733705035423890) (lf 1053968765970890854) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 34638307581975) (lf 900819989488533558) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195727) (lf 9150666053121420951658) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195173) (lf 936823495189987336) (lf 3195173) (lf 3195173))) (node (node (lf 6375858207) (lf 9150666008041444212760) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 1080983764853276730) (lf 14161584323) (lf 14161584323)) (node (lf 1876169) (lf 16442900502) (lf 1876169) (lf 1876169)) (node (lf 3277139) (lf 130851816718356) (lf 3277139) (lf 3277139)))) (node (node (node (lf 73735) (lf 1080958477897957420) (lf 104465416306736) (lf 73735)) (node (lf 58827831861283) (lf 1008900880973905964) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449747535) (lf 8855491107652069310536) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 1103486374122078256) (lf 2007219) (lf 2007219))) (node (node (lf 927837190414745734) (lf 14630871130) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 62126769446929) (lf 1026919677798481972) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332287348809) (lf 16107159664) (lf 53332287348809) (lf 53332287348809)) (node (lf 3187075) (lf 1103512764146368586) (lf 3187075) (lf 3187075))) (node (node (lf 963853893275631750) (lf 7896026202248525037592) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1414164371814629402) (lf 8043744286519220420662) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140752589668560) (lf 16845438984) (lf 140752589668560) (lf 140752589668560)) (node (lf 3178801) (lf 91268860657676) (lf 3178801) (lf 3178801))) (node (node (lf 1335331) (lf 9150395794262824747036) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 7896107289032050409536) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407411962059) (lf 16845586458) (lf 131407411962059) (lf 131407411962059)) (node (lf 3359079) (lf 122055857782806) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10268844169) (lf 963870384875814966) (lf 114361960628286) (lf 10268844169)) (node (lf 24741897609229) (lf 11543347244) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 1026940568519524428) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523817079) (lf 16443277380) (lf 8523817079) (lf 8523817079))) (node (node (lf 1712273) (lf 16643981319) (lf 1712273) (lf 1712273)) (node (lf 132504104607917) (lf 981883683269722164) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376087627) (lf 8486511200076538052698) (lf 6376087627) (lf 6376087627)) (node (lf 3211529) (lf 7010438362724686807048) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 8265042148516679974936) (lf 1269787) (lf 1269787)) (node (lf 69823350956063) (lf 981890277923356730) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876069) (lf 1130493675819008012) (lf 1876069) (lf 1876069)) (node (lf 3162431) (lf 9395961868) (lf 3162431) (lf 3162431))) (node (node (lf 55528894275589) (lf 8265042150715703230492) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166964805) (lf 131954281152576) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856929895) (lf 1130500274499485732) (lf 62129856929895) (lf 62129856929895)) (node (lf 3359091) (lf 130852219371546) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 548869) (lf 3408249) (lf 792723700276658212) (lf 548869)) (node (lf 15369281699) (lf 1026906483658948636) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852101) (lf 8486484164185122619456) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076833839) (lf 134701180829732) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 106507) (lf 475143) (lf 111063828348996) (lf 106507)) (node (lf 97318390292645) (lf 123156845821996) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843385361) (lf 119855223881804) (lf 62127843385361) (lf 62127843385361)) (node (lf 8523800663) (lf 16443375696) (lf 8523800663) (lf 8523800663))) (node (node (lf 5570207763) (lf 1032203) (lf 5570207763) (lf 5570207763)) (node (lf 8855301943827497320592) (lf 864791188308705334) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232909840411) (lf 1026940570264436826) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 738665111585325064) (lf 3178765) (lf 3178765))) (node (node (lf 50031738740763) (lf 1116976278525280280) (lf 50031738740763) (lf 50031738740763)) (node (lf 96111964126363120197550110) (lf 105561572507706) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 195719848296484) (lf 16442818572) (lf 195719848296484) (lf 195719848296484)) (node (lf 3375425) (lf 7674728317161321299980) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 810731504870522904) (lf 104464745218086) (lf 1335435)) (node (lf 10846928735012479320070) (lf 8412697168098940895260) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979607107) (lf 1035937872303718472) (lf 58829979607107) (lf 58829979607107)) (node (lf 1076488969238724782) (lf 134701315047462) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 6346382602072256233604) (lf 1035933474257108999) (lf 882809985267433534) (lf 6346382602072256233604)) (node (lf 1433647) (lf 9150620983040286703660) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 14362329174) (lf 1728595) (lf 1728595)) (node (lf 25233924184) (lf 138001460691006) (lf 25233924184) (lf 25233924184))) (node (node (lf 29139004465157) (lf 1080983766665396314) (lf 29139004465157) (lf 29139004465157)) (node (lf 169328347856916) (lf 8043645207327418089526) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332690034775) (lf 8855473108646722584676) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211543) (lf 7674701293364533772296) (lf 3211543) (lf 3211543))) (node (node (lf 10537361549) (lf 963853891597418520) (lf 10537361549) (lf 10537361549)) (node (lf 12953559217) (lf 15435874362) (lf 12953559217) (lf 12953559217)) (node (lf 16711999717) (lf 137998641971220) (lf 16711999717) (lf 16711999717)) (node (lf 3457353) (lf 90169885884436) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630814725) (lf 864776894657298443) (lf 104465013653546) (lf 4630814725)) (node (lf 1368201) (lf 810742499382820908) (lf 1368201) (lf 1368201)) (node (lf 5436448843) (lf 963880279876485192) (lf 5436448843) (lf 5436448843)) (node (lf 141303419117745) (lf 138000118366250) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 647215) (lf 119856096297036) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 7379562419573154644020) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 131956697071716) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563640382) (lf 16442392646) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 30238247673875) (lf 9150287705672744402968) (lf 30238247673875) (lf 30238247673875)) (node (lf 100617327796375) (lf 1116992771199696950) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160269373646) (lf 1103463281693196296) (lf 123160269373646) (lf 123160269373646)) (node (lf 3227943) (lf 675616914617319436) (lf 3227943) (lf 3227943))) (node (node (lf 15100780689) (lf 8264916049926136627228) (lf 15100780689) (lf 15100780689)) (node (lf 1613893) (lf 125352782102586) (lf 1613893) (lf 1613893)) (node (lf 1117024664420122824) (lf 1130514567211335702) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3277145) (lf 1071938082557329428) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1237127) (lf 12080701492) (lf 130853695766576) (lf 1237127)) (node (lf 129204361732267) (lf 7379562415175108132908) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 14630469708) (lf 7449731143) (lf 7449731143)) (node (lf 2056419) (lf 1130514568956166192) (lf 2056419) (lf 2056419))) (node (node (lf 3288473609) (lf 15301927012) (lf 3288473609) (lf 3288473609)) (node (lf 11216124835161333678096) (lf 125356405981236) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526426882073) (lf 9150566962934502342742) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260675) (lf 138003608223832) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 9150404799263056248856) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559197) (lf 8855419040162426601526) (lf 12953559197) (lf 12953559197)) (node (lf 6913024035) (lf 137997836664840) (lf 6913024035) (lf 6913024035)) (node (lf 3391797) (lf 7674611223571009454092) (lf 3391797) (lf 3391797))) (node (node (lf 11476967587) (lf 819740902544556060) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 981890277923455040) (lf 56630687899719) (lf 56630687899719)) (node (lf 9224444023324234301610) (lf 1103492969715548186) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391851) (lf 91269800181786) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548883) (lf 3506553) (lf 11006574628) (lf 548883)) (node (lf 11611185285) (lf 85770363306012) (lf 11611185285) (lf 11611185285)) (node (lf 12101460473106039095364) (lf 8634103152771341254720) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 110621361578709332567638062) (lf 1130517866685792292) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1155211) (lf 119855827861562) (lf 130855037943876) (lf 1155211)) (node (lf 130303739125901) (lf 131952938975276) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085573321) (lf 123153758814284) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986667575) (lf 16443490398) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 1035945571099918422) (lf 12013707411) (lf 12013707411)) (node (lf 3557187619) (lf 963870381587251254) (lf 3557187619) (lf 3557187619)) (node (lf 1126021967331868874) (lf 8855491117547673960538) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326221) (lf 7674593206973476683784) (lf 3326221) (lf 3326221))) (node (node (lf 85232590957989897410068490) (lf 125354526933016) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935550638) (lf 1008916274136809530) (lf 105565935550638) (lf 105565935550638)) (node (lf 15369543845) (lf 1130514566540247052) (lf 15369543845) (lf 15369543845)) (node (lf 3522881) (lf 999876089399001100) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597603) (lf 10201653272) (lf 114360350015526) (lf 1597603)) (node (lf 11745419427) (lf 981870489130188828) (lf 11745419427) (lf 11745419427)) (node (lf 99740291233317385788735498) (lf 117661166649416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 202317723713584) (lf 134701315194918) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 774704907278172292) (lf 13422911560) (lf 909831583300108350) (lf 774704907278172292)) (node (lf 7449485359) (lf 1080958477025542188) (lf 7449485359) (lf 7449485359)) (node (lf 12470404365078690807826) (lf 128657491050586) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2105595) (lf 1130534361105285182) (lf 2105595) (lf 2105595))) (node (node (lf 99516071190675) (lf 1026943869671735392) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 8855301946572114755638) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825364451407) (lf 1080989263351119972) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326231) (lf 7674728314962298044424) (lf 3326231) (lf 3326231))) (node (node (lf 12684861581) (lf 8855446045267516456984) (lf 12684861581) (lf 12684861581)) (node (lf 4765294659) (lf 1032250) (lf 4765294659) (lf 4765294659)) (node (lf 1974503) (lf 1130534358286712852) (lf 1974503) (lf 1974503)) (node (lf 3342667) (lf 96766955749396) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221568645) (lf 1116978478823964700) (lf 130853293113386) (lf 13221568645)) (node (lf 1450121) (lf 100067101294636) (lf 1450121) (lf 1450121)) (node (lf 5436448837) (lf 8486511190180933402696) (lf 5436448837) (lf 5436448837)) (node (lf 811059) (lf 138000118513706) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 136348502523980) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 900818886621462580) (lf 16040583343) (lf 16040583343)) (node (lf 135804653068439) (lf 131956831289446) (lf 135804653068439) (lf 135804653068439)) (node (lf 17249018081) (lf 134706147213382) (lf 17249018081) (lf 17249018081))) (node (node (lf 84023517546404981246148614) (lf 9150359763266782461976) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1107989974220161190) (lf 123157516910646) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338137) (lf 1103472077786349576) (lf 6510338137) (lf 6510338137)) (node (lf 3162411) (lf 6272586616372495335436) (lf 3162411) (lf 3162411))) (node (node (lf 15101075609) (lf 810733699934355484) (lf 15101075609) (lf 15101075609)) (node (lf 97926681079912863791333380) (lf 126452293746746) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630363545429098538) (lf 1130525562327777302) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3318163) (lf 8191120063133374562326) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760533807327459983364) (lf 1116991672963498036) (lf 882802289893998640) (lf 79791760533807327459983364)) (node (lf 8633859947400709554314) (lf 900814488574951468) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730831) (lf 15704342604) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 138000521166896) (lf 1859763) (lf 1859763))) (node (node (lf 1187981) (lf 15436144742) (lf 1187981) (lf 1187981)) (node (lf 132503030849709) (lf 136351522422836) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426767385) (lf 9150593984532266614870) (lf 66526426767385) (lf 66526426767385)) (node (lf 3350935) (lf 1130534363252768862) (lf 3350935) (lf 3350935))) (node (node (lf 1261056275853262868) (lf 963853888912834584) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1564735) (lf 8855473083357955145782) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 134699301928968) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 7453277316283856453644) (lf 3359031) (lf 3359031))) (node (node (lf 12013887651) (lf 1008892084880883740) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 105561572606016) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726117) (lf 1103503964831989786) (lf 15906726117) (lf 15906726117)) (node (lf 3285391) (lf 7674611231267590848538) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 882795691616272420) (lf 1138821)) (node (lf 15369281669) (lf 125354795368476) (lf 15369281669) (lf 15369281669)) (node (lf 14027399305) (lf 9150620994035402981440) (lf 14027399305) (lf 14027399305)) (node (lf 132507192058031) (lf 1103475378334548006) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155085) (lf 128652189450298) (lf 14898937926) (lf 1155085)) (node (lf 103915460010125) (lf 8265123224305089069100) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085524113) (lf 131949851967564) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781975) (lf 1103489673596534846) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 1080981565829988363) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 1035927976698921014) (lf 12148170915) (lf 12148170915)) (node (lf 9224371956382669815962) (lf 1026943868799320160) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260687) (lf 9127378952) (lf 3260687) (lf 3260687))) (node (node (lf 981870491076804746) (lf 136349643374616) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12819284142) (lf 126450682921018) (lf 12819284142) (lf 12819284142)) (node (lf 56631493189671) (lf 1130485979774369812) (lf 56631493189671) (lf 56631493189671)) (node (lf 3227973) (lf 8781559983183671934988) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 1026904287253135384) (lf 7231979452087373643814) (lf 1409359877)) (node (lf 15503581351) (lf 1026906485403975708) (lf 15503581351) (lf 15503581351)) (node (lf 129207314768067) (lf 126457259802696) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192107217) (lf 1130534359494672422) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 385041) (lf 1035937874518523976) (lf 936853182003937342) (lf 385041)) (node (lf 4228243495) (lf 8412535051706494795828) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 125359358771296) (lf 14698569923) (lf 14698569923)) (node (lf 2105581) (lf 138001863344196) (lf 2105581) (lf 2105581))) (node (node (lf 99516339626117) (lf 123154631475296) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 109963377180726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 105785658228184424664121374) (lf 9150666050922397696102) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244315) (lf 74772696842248) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 1026904286380720152) (lf 6375596059) (lf 6375596059)) (node (lf 5570617411) (lf 1026940568519524410) (lf 5570617411) (lf 5570617411)) (node (lf 16175112393) (lf 1130496975025029142) (lf 16175112393) (lf 16175112393)) (node (lf 3293521) (lf 111060607123476) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11074183301) (lf 11543863340) (lf 882798991359115306) (lf 11074183301)) (node (lf 58826892337187) (lf 900814488306401324) (lf 58826892337187) (lf 58826892337187)) (node (lf 5436465227) (lf 8634112164368642523208) (lf 5436465227) (lf 5436465227)) (node (lf 2056437) (lf 1130534359763107882) (lf 2056437) (lf 2056437))) (node (node (lf 1433735) (lf 14362402902) (lf 1433735) (lf 1433735)) (node (lf 62126769446959) (lf 900818889976905780) (lf 62126769446959) (lf 62126769446959)) (node (lf 135254360342678) (lf 136355146301546) (lf 135254360342678) (lf 135254360342678)) (node (lf 17248821441) (lf 138002265997386) (lf 17248821441) (lf 17248821441))) (node (node (lf 118209782161559) (lf 819738698957897752) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 131953610063926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321425) (lf 1103478674856214536) (lf 15101321425) (lf 15101321425)) (node (lf 3309867) (lf 8781343810401557757964) (lf 3309867) (lf 3309867))) (node (node (lf 123158188490904) (lf 8264952078723155656732) (lf 123158188490904) (lf 123158188490904)) (node (lf 125357748953282) (lf 136347898544186) (lf 125357748953282) (lf 125357748953282)) (node (lf 131407546245291) (lf 1130496975293464602) (lf 131407546245291) (lf 131407546245291)) (node (lf 3424613) (lf 111060741341206) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9731907717) (lf 900819990092513334) (lf 107764890763326) (lf 9731907717)) (node (lf 1417261) (lf 8265042159511796252716) (lf 1417261) (lf 1417261)) (node (lf 1071978771065200842) (lf 981902372551442508) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2007269) (lf 1130534360165761072) (lf 2007269) (lf 2007269))) (node (node (lf 11879456905) (lf 16107044871) (lf 11879456905) (lf 11879456905)) (node (lf 11879686289) (lf 963869284760207412) (lf 11879686289) (lf 11879686289)) (node (lf 12691900403601495359512) (lf 1080981566769725526) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3547567) (lf 81372987424776) (lf 3547567) (lf 3547567))) (node (node (lf 10268893321) (lf 864774699795087384) (lf 10268893321) (lf 10268893321)) (node (lf 35738356211743) (lf 1116992771602710582) (lf 35738356211743) (lf 35738356211743)) (node (lf 15772442819) (lf 1130534357481406472) (lf 15772442819) (lf 15772442819)) (node (lf 3391803) (lf 107761535320076) (lf 3391803) (lf 3391803))) (node (node (lf 29140078338083) (lf 900805692481929244) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821735768159698950) (lf 125357211287616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676909) (lf 1130494776941264932) (lf 15906676909) (lf 15906676909)) (node (lf 3441009) (lf 111061009776666) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 936838888352776228) (lf 1204359)) (node (lf 8412526040113556504708) (lf 136349911810076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829174317131) (lf 1116998269160849472) (lf 58829174317131) (lf 58829174317131)) (node (lf 1080995317913796782) (lf 16443031590) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 81000834017446539126980612) (lf 12886007872) (lf 13959364688) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 9150593961442522431532) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1080978823360086160) (lf 126458199326806) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2039929) (lf 1103492972131467326) (lf 2039929) (lf 2039929))) (node (node (lf 29138736029715) (lf 1008926172627337306) (lf 29138736029715) (lf 29138736029715)) (node (lf 819754100241744018) (lf 100064014319670) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 794701) (lf 9150666047623862812768) (lf 794701) (lf 794701)) (node (lf 3195157) (lf 122054918258696) (lf 3195157) (lf 3195157))) (node (node (lf 1946378261) (lf 8412679151501408124952) (lf 1946378261) (lf 1946378261)) (node (lf 21475369008) (lf 14362001466) (lf 21475369008) (lf 21475369008)) (node (lf 13208400242012120989734) (lf 1130500273425743892) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3227975) (lf 6051225691885624573972) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 1116976279532273688) (lf 7674728331454972461094) (lf 2483134469)) (node (lf 11208532105) (lf 1116978477951549468) (lf 11208532105) (lf 11208532105)) (node (lf 1053962173398212746) (lf 13422805064) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16175177937) (lf 1130507971483648042) (lf 16175177937) (lf 16175177937))) (node (node (lf 647179) (lf 109960223506504) (lf 8781587035567761784900) (lf 647179)) (node (lf 11879702695) (lf 12080070708) (lf 11879702695) (lf 11879702695)) (node (lf 52232775720983) (lf 136354475212896) (lf 52232775720983) (lf 52232775720983)) (node (lf 1941693) (lf 134703730999366) (lf 1941693) (lf 1941693))) (node (node (lf 810731505810817156) (lf 126452897923174) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512784544503578662) (lf 12214435894) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025162959) (lf 1117021358905032810) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260709) (lf 999873890375893000) (lf 3260709) (lf 3260709))) (node (node (lf 10537345169) (lf 1116976278928293912) (lf 10537345169) (lf 10537345169)) (node (lf 15235326147) (lf 119855223881786) (lf 15235326147) (lf 15235326147)) (node (lf 16712081609) (lf 16845553686) (lf 16712081609) (lf 16712081609)) (node (lf 3342675) (lf 7231979442191768993812) (lf 3342675) (lf 3342675)))) (node (node (node (lf 188423) (lf 1116987274648551468) (lf 11811733552) (lf 188423)) (node (lf 90067113590792198824411146) (lf 1026915279751823404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 1053952272424058952) (lf 5302214727) (lf 5302214727)) (node (lf 2056439) (lf 1130507971886301232) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 15033171975) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681342992) (lf 98964502839348) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769431) (lf 16644030584) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195139) (lf 1130534361910591562) (lf 3195139) (lf 3195139))) (node (node (lf 7896026202252887867526) (lf 8412535036313332006936) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1414164371814563866) (lf 963870384271835190) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1859683) (lf 1103486371437723656) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 7453232280287582666764) (lf 3211569) (lf 3211569))) (node (node (lf 2617548835) (lf 819740897981153308) (lf 2617548835) (lf 2617548835)) (node (lf 125357547602052) (lf 8043681241621995257920) (lf 125357547602052) (lf 125357547602052)) (node (lf 131407411962027) (lf 1130507970409906202) (lf 131407411962027) (lf 131407411962027)) (node (lf 3408231) (lf 130851950936086) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13490069641) (lf 1035927978913873974) (lf 12751405118) (lf 13490069641)) (node (lf 26941055082509) (lf 981879282807177260) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418185) (lf 1035947767908483148) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147495) (lf 2007110) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027202705) (lf 16644104312) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833297) (lf 1008905281033994292) (lf 132503030833297) (lf 132503030833297)) (node (lf 6376087579) (lf 8634085152666482901082) (lf 6376087579) (lf 6376087579)) (node (lf 3227913) (lf 675614715594063880) (lf 3227913) (lf 3227913))) (node (node (lf 32437673631771) (lf 9150485864056349065240) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576148527) (lf 1026926274868150330) (lf 34638576148527) (lf 34638576148527)) (node (lf 55531981545509) (lf 1130494775330652172) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211583) (lf 130851279847436) (lf 3211583) (lf 3211583))) (node (node (lf 10773132750418740527108) (lf 8633977032190565351452) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 40136939708425) (lf 136352327729216) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574827) (lf 16443015204) (lf 69826572574827) (lf 69826572574827)) (node (lf 3391859) (lf 7231979445490303877146) (lf 3391859) (lf 3391859)))))))
set_option maxRecDepth 524288 in
private def p40743 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18ac7628e4d08ce0b1c902827509a200ac0ae521187f2105c05c520d8e961f3c3d140b98116482c32f86670b460abc35886af0c9202e490692010e861d1c36e86e50eba1c54907862b1d8a37ac7718467036e0322907c6ab1a622f2c12c82e2a41b022c15786ab1c5a375471a845d0c5606dc6988bcb0192096438c91d705c5482e03080631c5102e604582af0d5a1aac05c845d0c5634c46858bcb04b20b8c3ae86dd0e221d0c064920123ff061c6ea40b98d5a38b4762920108ce4832059c0ed011e0fe45558e951cb60abc35680b3017203ac8ff920b082e38b47629201241b1d2c37587a307e20fd41da84bb1daa11c42a5520b8d5a43c4902c0671c9a38b476282c7072e037419d847104563b543a583b50dd61e8c1f851ff81d602cc04782af0d56480c90291ff082e393471682c7241308a4903c1dd04e9481620b8ee2a4073a4405982af23fe3884900c1e3045147fe07580b901661d2c37587a31d020fe41f883f5075e12f477084131d6d47f625e8e6ea3f70ed41f851f984ee02aa8fbc08f0d5a1aac21f51f584b22f2a8f9c3b5098e0fda8f8c02b04e947ae03086ab044e45c40ee8e39058e09d28e2c1c90a8d45be048916e95573a5416591c5234647c48fb8393072e0d2411c8e5b073202d415a808b00d21ab46c4827b23ea0b7c3ae875f0dba1b843a78709155643c407e91d501ba46540d2846b0336026c002803d04c2172c6d44aab8d621abc3248aa50c5637240d982411bd6383c8ca819b23d52a963558aa523e62aaa8fbce9523e247148d182cb00d20e4c1cb83490472396c6c483990d5a09ec8e7845508ba11a48fa80dd01fa07442a38ee2a3eb1aac431885b0c0a21628f9c605155d473e045827b01c6473a8f8d1c52346460c71e51ef820204248ad8dd6a3db01b4001814a85cb0b9406451eb81c600fc8f4c09b05be479e38491e5902a1d7a8f1c09508d603728edd1db019147864018728a3bf1ca48eec8030e29476e38b91d9a22a052a8e2c24123890b9638c82e523af1bac3b151d5a3a637c40dd8db0a3a706cc0db8dcea3a3001c1f851cf855e45b402f80631b8947362e58dc6a39702240458dd6a39303ac0738d6ca38f023c05551c58596023c8dd80691d2a1acc358829d07260e5c1cc834901de03748d591c51c7a36fc72d8ddd056a06cc0448455011e017c8b680e7230235728e2ce5b238a38028b2c08f035645928e2c2791c79470e4098724a38301b40649167a2ce1bea8dfc4c702a146f63f78738a3771aac0f68274a3730cec1cc91a8a36f13440ae51b585560184064916d0e2a0e6437283910e8e0cec11351b3a2e20e6419d8390a363023c0545187a30e1d0a8d7c1b3029546b61c982cb06a546ae0d39194a3530b7c8908226a34f204c3a151a5902a1cd28d1c6b30d621aac8d0c2a1054a024c163919f83ce09d28cec8130f35466e39a9199902a1c4a8cbc2c107460e4a8cac6ad232702440ca51618cd6197c033806906a645828c8c6dd0df601b28c7c10b02b5463639587ef0e91462e0a5806d23131c948c3c8130df5461640a871ea3071aac8bac09322e9460602480aaa2ff43c4772517d8e5a078c113917b8dd61d2a8bcc81d0fcf205c3f351778e9603243758718a2df1ab48b75175858e09c28b9d0f11ddd030606180c122e3078c113516f822606628b6c2df22d703248b4c75d22cf204c388516580a2029a8b1c4651da1458606b83968ff3208431786f38de61fe28afc67d0df21b1a8aec215224d456e35691598122066286bc67d21ad1dce16783928def1bdc3b95137a26e1dd28abd13d0df31be440c515582ae0d4a8a9c67f0d41454633e86c8a26744cc3ba514f861a453635283272297201c3b3c8170ecd452633c91488df31be440286a489931a2c1f384c8a2930c5419951478d2a451633a86d10d51450e33e86a4a28307ac018513f8df21e1a89ec6890d9144ee37c8787073944e61ce83410f0e1dbe40d876ea26f206c3b2513586160c9a398c14906811bd637a8730a267206c40246f18de21dc41a047c190361f023b4c80b0ed144c6015802d0af5132e34784e10292132a897c2c704d944b6362862d094b206440d87f28937126c06884a4a0df006401683d89f133e2413f906ea257024c0f382c704dd44a6196810f0271449e33c8363066144960b9810b0271448e17191218e86447e409875c8efb204c3be511d86ca1b0288dc0d103a9446603280f502f2020a000c0070006000422c840109820fbc0a691178f4244563f7872aa227035406c803083d707a40f58672a2231a4c2a2510f81ea05dc0e9510d88ea0372885c0f502ee0752884c4fb21e243ca883c173220b042c09d51038aae440623684a2a1ff1aac5e950fd874e43ee07d8306a1f3122487bc79b10261ec226cc2c30c49134e26c866309a543d62ad86c0a1e735a42838d74a1db02541dd90eca1e3155c2368546a1df019407c8413010543b6235843aa1d712cc25a86710cb60cc4874c21d041600c2873c68309da1a92872c3670d81438e0f6826ca1c31a8c2c190df900e1f5640b87d4a1bb19c4331823906a5436e247849701b9436633e85a30bf6435e35186c721ab2014869c81b1031434665e84df1945433e34186a4a19b0b6431950cb86260dc41ad50c983da0b1411d50c785b20a02862c47f09063232207c3e7081d) (q (ReplayFast.packedGroup 6 0xabc35886af0c923a24075862b147146de13c8d7ca233012c88c516b806e01b2891c6ad036606ec6ea8e35221347148ca4ee78cd6197c1a9839681672aac74a80b31d02390e2cc8e209a7338ac2cc8ec0955320543844aa7a2d60b8a552c0eb01c638b48fb8d7e952b2aac7104a3983c6018435686ab1a1e2f4451c81870dba03243ae871505ce1b941cc8747072229e619d917094c337542cc8de494731c443a780c9030e09924e4d0d30fa51fb62cc8e468c1b03cc304c053014d180e045806103c6480413087450a6320543a8425da3ba1d1a05cc061240102ce8b78e951cb60abc55586b10d5e199c32f85a3147202e404780b304ee09e4298825d0c9203cc8fb86030b9627247064603a44a482c35686ab1a1218343f686e50e8e48046ea85051c5514c613c82770116482c15786ad0d5618ac91682db04b234d468486090c0603cc53080c9030e14c48788df094c3023c90587150dca1d1c9008df71393014c05546098116482c7168ec51bd6480423392230e8d097635591f51a6102ce05c8a3901162aac905865f0cce168c8b78e951cb60abc35886af016637540f192010e861d1436e86e10eba1d4413085cb1bd247dc3248deb01d618ac90740b38d661ac451c825304ba0a7405c808b01662aac905865f0cce168c74a8e5b055e1abc35689c90c92298453c86090c5648b47168ec503c64804233824d0e8a472437091b50ea2061c1308a3b8bfe3432304c08f22de0abc35686ab147634c46858bcb1a72028c90a8609239210fc06d91fe94f3022c3568ed5244a38ac075862b03c646d468581871795272635986b11472094c12e829d0172022c0598aab2416197c33385a322de3a5472d82af01e647dc9128a7914c238ac0f192010e8a1b843a8826104be2a5451d921513912a5635685ff1a1a09340c38d6901ce46d2530c6ad0d56298253cc6b30d62094c14e82af0d5a1aac314824d139229862e585051a1127267158d692402039c891425d817228e404580b31556197c33385a322de396c74a86b10d5e1ab43558a9b14c22a8c5548a7904ba172c304864901e647dc7158de9030e060c8da89c901ce48548844657812a10fa05cc0b31cb63a5435686570172117423484671d8a43c4766465780ce1ab4334865f01be03ac07380e31b2235148788177010600648db40b9a34628e40458aab2416197c33385a322de3a5472d82af0d5a02e406780d10726390c0e8827b0a8e47ea05cd1a3147202cc555865f0cce168c8b78e5b1d2a1ac435786570c9202e453c827b1b1a35ec6c8862b080628ec90a8d4494f31aac5518aa90bfe2a9232bd20b22de0abc35786ad0cd2197c32b90f123f609ec54d8aa914f21aa42688aa7152a14b42718ee6a3f7022c6bf8d7b1b2648849004e43855e1ab43558a9b14c22a8c55485ff23fd28e6555920b1d2a396c1578a3923f638647238d5508ce039c7218d812436480a90ec71110261c1a721d22714722aac8fd8d551c8e023c90e840307fe393472180f324630154055522794722aac8fd8d551c8e468c90e921b880a393a8fdc6ab01260b1c138921b234528e605980670d5628e404982c704e209d48d1801b01da489a51cc0b31556482c32f86670b4645bc74a8e5b055e1acc35891cb1c32375c723846723f603e490a8a39049a0a746fd81df04521d0c36e875d147a3604917c0e304fe0b8a51ec08f0092029a51cc2af0d661ac435686ab049a0a746fd81df04521d1c3728715245a48bc51c85ff147948be0bf818301920b6c54d522d8d562f3c2ff8bc894771ab46858bcb030628ea90ac067242a489e0bb8082a42b1acc908c049009606c28fdce951c8e02cc555865f0cce168c72d86b10d5e1924726862b18b2100472740b39556482c32f86670b4645bc74a8e5b055e1ac435786ad07f202cc8d19183239647ec6c08e191c8e038c23392031aaa105c3248e4d0c56342c5e5921523fd480e01a91d100e208a437d80110dba1e6c1f851fba2de02cc8d1918323960fe4555865f0cce168c74a8e5b0d5a1aac9139203242247ec915c095245311ac21f52038d5a039c0718d4521e2480a913c0b901d6038c6c840b387f22aac32f86670b4645bc72d8e950166486c8e5921d244e472405c5227a3f647de23591f6a3f70abc35686ab244a47ec0738d4d1ad244242e58d08a44b118c2338ec0a3f7482c35686ab23f638a46f28ec12402172c3a38bc91a12488e3728187243d47ee91192010e9647443758d690f4647ea911c6ad0d56375471585cb076a2f2468483f1030e1bbe3d280c90dde1c6a8e8c7430e961b7437586fb0f46474290ecaab2436023c905865f0cce168c8b78e951cb60abc70c8e471aaa119c073921d01e6488c06d91f71c960ed41f8879b0f461b7437586fb0e9601c40028228a44745bc6eb91cb00ce0e5c06e833b08da08ac72992218e8e06dc372921f8e2a032290ec6b10d5e192490c521b811e1aac1638271051a094290cd1c9055e1ab48e58dd71c8e39346aa84670c56342c5e58187240b032438887150dba1b9437d879f23a3474403840b3811e2aac32f86670b4645bc74a8e5b0d621abc07680810166484420b8649240a333a90bc8030f3d48561638e3ca3ff45bc1c9839707320cec173875d0dba1c443a180c9045647fa909c28d04e148161fc920b00ce0abc35586690cbe) (ReplayFast.packedGroup 6 0x487690e80c8a4ef1c4c064519b86b203248cd8188a4eb38e41ac8e5ea4e7024c9215271a4920e7a937c6ab01260a1c139526b80ba0384935526d82ce368a935c09b00de49a6552870aa4cf0b041c952658116097a931c3730735498615e8274a4871aac921525f837606e48a8835d24bb20743bbc8170eed496e3f78754a4af1e1438752558eae1f3c3864609811e03c41488608a4a7465c6ec524990121e2a921c1ed058a09d291dc7cf0dd1459e6e786c31ba144ee064916700dd447e31e86228eeb44ec3ba48099016202287fc719019134766ef916f1b812f0e6df8b73a2de3772170c30d064d065668e81951bba39ec8b786b30d5e2dcc170866b0cbe0d425b9c66b0cbe0d441cc86ab16e62f0c87f42e187560b823a7c74f223e0b7a8ddd0f11bd50b8635582e08dc308d41a742e196e62e0a0cad23d072634740ca923b1bb20b846ea82ab00c21d8c8d1808f016648f4355839922c203bc1cb80dd067611cc2378de91bd6023407586e105be375c3b08275100607743a3822685c31d8c8d1808f247a46ec170523ba47a19ac32f86ab012245bc924915b00560d4c13a82e11cb534760ca91971a3a19ac32f923b1bbe494c17a924316e5494e91d8ddf1a3a19ac32f86ab155a0e049218a5096e71aac5b983710702306a5b9c6ab16e60dcc596513f873644fc3ba523ba2de3474335865f0d560d4491d82f5155a494c528523b8cd6197c1a88d1d0d5648ec5968c1b24a70e0473d523b8cd6197c1a88d1d0d5639ec1b9837116e53476335865f0d5643fc53182f51706465c6ee916f06a249520cac195232e48ea0cad23b1a3a06546ee4bc386f22c6244ac23d069d065687f866b0cbe1aac8b78351163206549298b82832b1aac44a88970d5a2eec87f82f106060c045e8819501ba07245e185291d2211b47448481173148ee68e923b24ae377292cd14b0649495e8b790ff0d6619ac32f86af0d560eac1a88b8324ab2c64929c3791cf54946314861ea477377413b91832472396a68ec2770cd6197c68e91831bba45bc924923906a6091491d8e3904fa09046fe524f8d0e14ac3644d1d9a3a39ea926c30d0649492e8e28ea0a48f02443559246a49348f41cb524784e600ac8ad52458cfa1a8a68ecd1d1bb9490e122834e9a3b1aac921838106e2306c35686ab1a2202440ca81c90a323472921d16f06de490c1b9916f01221ab4335865f0d560d445b28b2d032a072428c8b6aa48719ac32f86ab06a22dca920c56121c106a604886ad035148fe04886ad006a00dc6c58da5035304340d48196a47b0b3c16080b2a47746ac6c25239a2de19ac32f82d301660b3c1cb8353235609046e1523786260e041ae516581de459291ac6ab059e11bc919c6390c45206640d881922a14726186835d0eea206c40286a2a303375c2e58de8a1e743cc6a6476385a602cc167839723060b8416980b3059e4584335865f06760d4c1c983990f6e1d8c06f80e301d637ec06a846f239246046c84dfb8d56488242ec46f01b91ede15482ab1c311d8e905916f05be1d8440187470ec61edc8b88e208f6f482c70c822703be09346fd476385be1d8440187470dfe482c8e586ab0ec608ac8b882270b2a355472380050c3e01c431c84031c991d8e16f87630f9e1edc90586ab1baa38a46a9885d0c52188c22a847522da06dc71a485da46638b407e863908de217406e52338d5a11642018aa7091a06dc2a68e3523df11d42a342e185a602cc16786ab0ee60e641cb833b04720d2430f86270c5218e423a8241048e472417082e90ec2200c3718729237e0aa491951bf80be394c72391ef037646fa919c05f059e1aac313847508e6022c17291d50376456c7668d751c263b6c08081e100720ed400942e1a39236dc15482e11b9237143b08db31a96100c031880300721bfc0385227a38a3b0251ec0ed1479488e086915aa443189c2d7862285cb1aac30f86270c52115417251d9a3b2018438b87490192182c116521584c2483e06491990ea146de409874e9b87370c8db8d80a36b024c16386ab04e209d413b81dd23691fb603091710fda08aa8fdc25d22e1473e4018746a2d736dc6cd8d552247059c0a54dcb81ce038c6a24dc384fe09ec6fd4aa590061bfa51cc06122d51bae2e58e2a8dcb017c06491df02a11b7635686ea81672aac74a8e5b016628e437286dd1c551bae25d84c70a9638d236ece2908ce36d402f8aa5055e19ac32f835307223b9c1cc80db058e448c70c91cf011635fc06491f70e2238b436e862b0eba0b9a372c0b31d2a396c1578aab0d5a1aac335865f00c20d4c1c88ee701a6036c16391fb088600b41d683bb22b61b946e28dc31b6e119c2cc92010e961bac3d183f107fa372a372d1cb073201841578e3d1d0237740f184670b3206cc11491cf0e8e362437291f70e2a3a248ffc0eb019147ee51c8e84a3eb206c3ba4ed7880a3b5a8eec2c70725471635691b38d56195a370c1e300c209843a787510dba1b843ae874523660b7a884d14b0d452a563a891e505c528e60598dbf155602cc77380db0cbe19ac1a98391147206cc0dd86ad1bba44247484a39955602cc77382c70cbe19ac1a9839107323a542318e5b0d5a1aac3348e3d0b96473c6c491ab1bba28e48788e910a0e3a3426a84bf19c928e674a8aab01663b9c1638e3d0b962a54231808d1cb6))) (q (ReplayFast.packedGroup 6 0x1ab42a584bb24360fba75cd327240a4cac75c932f8a0a3b02704c0930e2a200c3a3871110261d7437d82bb00ba1aac732932f04ee09cc01581dd03ce089c704833b067a4a546e2816502b54cbe15d86ad05c618ac98cd0f11d893ae604982bb011206d402e80c90e2a200c3a3879f0e22204c37d86ab084238ac69c822904560774008800506760cf413a83f700da371c06b84bb26311086044805d01921c54401879f0d5a0ed4210932d01b6152c25d8eb907dd4cb6049871110261bec02e86ab04ea079c6fb803900e23ae62028e3088430ed4049805d01921c54401879f0d5a1aac2cc83f70976152c06d827503ba45da0c0c0930112017406486ab057a49bc93e827104ea09dc0ee818108423b026bec0fb01b9108638988150dbe1c444098707011201747048d8d007210820c0c08900ba032438988150dbe1c4440987071afa00e47068e2b1afe0ed40c04e0d80ba3ae26bec713102a1b7c38888130e0e022402e8e0d1afa0ed401a81818302026a995c2bb011206d402e80c90e2a200c3cf8e4b1c32391c02e86ad076a16641fb92fd09763934994c46d0a954c9e90292090d5a3b7c993845722fd4c9e72b809324860dbc95481b50112017406487110e2a204c40186fb0f3e3b44909c3b524264c962028eeaa427024c02e86ad0d560fbc03884bb006a00e42a58d951c2a036c90952918e2a200c3a3871110261bec72b8093248638dc1b792a900ba1aac94882bd03be4a5413a822702ca0084015833b067a056c6e852098d5611d49049323859a462a904d2df263a4c7c9045321867a1cb298fd31f1d82391c22b92331d894c7e22f84591c9648cc76a531d855a0adc70e520988ea06d4044805d0d56032438a88030f3e1d1c98e8e4724120b24949520980ba1aac7148e4701260b24904531d8d5a11d42a584bb00ba1aac98d83b507ee0fbc2ca84050c4e0b24727531b9c9648cc97252df88ea48a6355927aa40b13fc7484eb98b3245da449ceb9011206d41ac88929d73038407492de91273bbc15a8eb90d561ab47668467012a224c739920517aa48a47714bd58d5e1ac435584790c5619245ea860517a1224e75c8eef1d9a119c15a805d01921c4440986fb0e2a200c3cf8747048a3bbc15a8ecd08ce0174333865f1c6a168c0f18599045a224c1f883f506760cf400384bb1b9e01bc98cc16502c13ae63568ecd07fe100c75c90ed1dc54c5e2d193118b322f2293ec2bd24f91086985809b084206060c080128c1f4c44315860f262b025402e86ad0d56100c98685fd26294c3604a86ad0d564c3298ac48d0a4e4c3a986d30d25fd4c4e19d8396a5d7025435686ab08d603fc9758442a623017420180950d5a1aac296930f87de4c361d68440a57f017476892bf1d794c2e01a809ea6131664902530780ba45c2982caa50ea54c0e23991c4a2430b9c8909170a5fb115c02e83b525f94c0635586270b2a115c074808900ba0acc06487130e2a205440187350ea21e7c95d8ecd25ff017497ec40307e14bee8b8874323a24bb640985950eba4bb430f523184ee48c297cc05d0d56490c13a8e3503ce0adc9688e12a5ef039c0708d84a5eb1ec424552f388de37ea974c6ab012609d401086b30d621aac049827104ea03740f392e8a5e30fbc03792ef897605940ae52ed8c520b9a975c02301b94ba607982a4a5cf024c35582c904ea00bc356847308854b9602e86ab1c963b540499243059203a4972523388de1aac1649232a5cb09d42018e2b03ce0adc70692d1819200e496852e38d56188c732863d1d894b8677784c71ba14b7e6c991f71dc53abe6e88eaf02124b761ac818ea5b71c6c06452d99b9e141c6e352d790061b8a96ad1ed1c7e0ad475752c188864b041dd8e98a2cf472c35692d5177e063c0849166a5ab4a0c1ac8db71ca61b0c2638538a5a70324968c71110261bec03852cf8806059c03752cd82ce0532961c05d258500ce02e803300e14b2e2638dc6a59306548c08df2a58f363c6ca8507258b172c21751ed856647b2961c0c925831c4440986fb00ba4afe01d83ff00e14af655287b4a5770acc1ac800f0022063c2138264a40b017490252b98a3a062295bc4c70dc948969128ed108be3b7a95ac71101914ace94682ad1c7d45a68b480c8a563078c8bb5169a2d20b9a957c40309194ab62328e9ca5570be413852a9a5520ae415d8e22a55338dc15b8eaea54f1ab471f8e4b0d86141c68652a58b3248028bbd177045149e63559278a5434a8411552a38b9638fa950d12105cd1ffe40b87ff0ca54a7e0f1835904ee097a945c6ad251630261b88379177d2c9e3568b2718120e045be529580ba4a5294ec359070d4a6e5528760a533017403a5297897615342a25295807201b2949c5950c4d4a4672b926f1c294a3e02e91c0a51b0acc1548e5ea32301748c841a9806a00dc6bf81a91b3147b615d8e56a3171684313472d80ba1cb43e7874b044e0034002918a8e5b0174381872d23d9458e234916284bb0974115528b8d5a2da41b98b1087131b0c1c447838fde1e0a8c8d1910e214a2672f833d1b754a1e1608396a50b478439b5199802603248cc86dea33f1f3c3ab4dfd8d5637f471c8093233d4a0e9418df2a4df079c937528386b2395a3cbc8030f2d4a0615e8e18a4ff1e143d2527d811e1aac1448270a4f70b0c93cc63b0c45) (q (ReplayFast.packedGroup 6 0x1c6c8cb934088731ab4878418183022f5495c92a1155610e2950d19708712f565ea8439232e02ca21cc43904c63a72721c0c923be05325eac439030248a45ea8e65055638a25eac263030248a421c8e9d00ba1aac1678393072e188c3138399067618a42ca8e65254238a221cc4391c86098c9028bd501661c6e356871aa6a310fc75053498d560a9c31186391c5a0aac7354bd5887206045ea533b81921c4438a881310061bec3cf933b07dd2f5613192050d5a37ec167871ba1e23a8a21cce430d5a48140c085470a9a152c25d82630112017422c8403087249cc9a38e95155638fc72f82b50c5612343da87b910061e143cf871b07ea03240c38bd4a68f0b349a844398806116472186ad240a06042a3854d0a9612ec131808900ba4d5c74a9219268e061c06492b108714d1e32f86670b464d1c9a453578806116402e9351054e0b3c1648e3f1c46078c9aa83ef075a0ed49a68ea0a6ab1aac3cd87a310261f3c3d8874b091a08a431485950c39390e1228e42a6a70d241cb535188b21aac31186270c5243de2ca90f69c87098c9028e43269f1ab487891971d454c4e23386ad0a9612ec02e9313075a0ed49a68d391dae0fd29a6c6ad0d564d2e04a8442a2c3458406e531388ce1ab42a584bb00ba0fbc1fb84050b3238c2721c263030248a474a8e430b32465c7114e4380ba060490286ad0a9612ec2a3854d24523a542018e430872119c32f86670b460224989934988ce48b487bc3f521ee123221cc4670d5a1aac38a88030f3e0fbc1fa83ad087234e2721c403030248a474a84670cbe199c2d186ad240a151c2a6854b0976022402e83b507de1e6c3cf881310061ec438a848d0912108c7219313830e032415c8e209c8718a43558bd30c022f2a0c0ce81240a11b47448263240a11d42388e4303022aac2828ea0a5631c54401879f0e22204c3d8840300ba1ab41da92fd07de166425d8e1d0a8a18ac9584e43848a0606902818108e24c4c742920508ea197c33385a31d2a1aac2e58e4317914c4e131920508ea3a540c082b508e2115406d808900ba061c064871510061e7c3a38e2103c6166497e822d26263a820c0d20508ea098c0c0934924e62aac71f5349a40a11d423686af0d62060432484031d2a11c422a80db01aa05f4333865f0d56168c5cc827104ee10840c38bcb268f16645ea8e1c979748b45e54421a432022402e84211cce18ac5535219855e0ae470e4b9980ba01ac71c8e190b3248620c0c181172f49cc71e418184c6481423a8e9508e2036c06a86670cbe168c0c08b99172e4d1c93e91971c7d4d1e13191971b152e5e2248b9697331aac7258d391d4209c4916839305fa2f2a5cbc6ab17322e743028b968303481422a8089030e060c9a39317030249f471e4181a40a11d474a847108aa36040c08d7ea68f481423a8e9508e211547258e2b03030ae40c05317806a0ed4224809d0e161c2440188150f3e1ecc94b4263a40a1ab413180e9262e4c629a1c33d0b962c62991c46d1d894c5e902826301c203a49a1808f01ce4d0499f835901be1ab43559323268a10fc98b534580d20afc06e5323a40a11c499153438d5a43c46c853178d5a48a48788ed51dca172c98b53418d5a43c4735533f8d5a43c4998cd9124fa3932997ce5724fa3652991c26301d2481423685051da94c5e333865f0d564c5c7164263a40a1ab4355933504c53ae6355845d26463b4275bc40507fe3ada20ec4090911098e9028263265e3b0475c826306b21aac20e842517314cbe356845f08b24cc2131c263265d4ae63559322a55f11d476842639d720acc04481b500ba032438a88030f3e1c4c40a8359240a1ab428282630a9612ec76b83ef0e6a022400792b884c73ae41598089036a017406482630a0a4abc38888130f6248142368ed508060914733862b0a36122a99ec05d2677001c03852b18a9a1232957c2631d720acc04481b500ba1414715927b9a724ac2131d2050d5649ec1318edf08ea4c8a131ceb9056602240da805d01921c54401879f0e2620543a88735240a1ab495d826301b60b3499e854aa4f749ec7428eb9056602240da805d01921c54401879f0e2620543a887350e22204c3d8835904a60dbc90286ad0d564aec99d93372672152c16884bb07de0fdc20285950c3a18e4770527b9d720acc04481b500ba032438888130f62481435686ab24f60afc1318edf08ea188c97985470c523b542a692ae84c73ae41598089036a0174064871510061e7c38988150ea21cd438888130f621bec1ac92050d5a1aac95d933908064a5c1f78423089212ec019889704c6152c13b80d108ea02ac6ca527ba40a1aac99f8edf08ea49ea99fceb9056602240da805d01921c54401879f0e2620543a887350e22204c3d88359240a1ab495d933b266e4ce42a582c3267b12ec99283eea67701743568403252e0fbc21184bb04ca152c0f184751c6d4ce602e86ad0d564cdc2a584bb07de0fdc20285950c4e3baa99bc46d08ea3b9294bc05d0d5a100c1f7929709113ae690286ad0d563ae499ac095264d4cce04a86ad0d564c9e238843e9d73481435693271d7211742319331a1e23b5275cd327057606d4902808900ba032438887151026200c3d8879f1d7249cc7258e47243749cc02e86ad076a486c23682451c9a38e43158403091a4a5c1f7521b80ba) (ReplayFast.packedGroup 6 0x100c239847507d60afc93986ab0e22098c40985950f62187c314848d1d2211cc2018e3d1cf636360c086ad25420d642958bbe84c71c54401879f0e26205439a92fd25fe098c75043eba32e0faa12ec25d019124ae158917092471c6c75543eb87d624ac75180ff0302363471889231d39447e35686ab01264a8c49249239d2a388c35686670cbe1aac2cc85a31242248c6848bb91a1a03742ff82bd1a1638fc1778259153538c635582c3223d36361f5892b1d46388c0c086ad0cce197c355846f1d3a168c74a85991a1234342ff86451a1524ae49584552452301e35684550d56195c912492b92560fac60381b50112017491492a901921c54401879f1b1a4c4c35693189b1b1ab42a584bb00ba3b449929256980f060435686670cbe1aac06a80db08da11d42389337264638b476a85a30b3234245dc8d0d0b960dcc2ff932b180e342c17e827092570fac0c086ad1b1a48a47188e351c5a38dc36180ff177e24ac49680dd06b24a02718c1b5011201746c69229255238c406452079dc6394c07f8eb29c634aa40c086ad0cce197c35585a326c238c42cc89211a122ee468683590d8617fc729935f1a1538c638988150ea21cd40da818101124a441ac81e3031a063c12f810504ee36bc0d091651b2936361f58d8d2552459c0da808900ba032438b87ef0f9a0604333865f0b46481c71a8e370a7338c429c5207836a022402e80c90e2a200c3a380db01aa060435686ab267a16645dc8d0d06b20e043618e53240e08b299ec1b5011201740648713102a1eac3a8873503023b94948846b1d0a4c261ac92bba5764a5e0c68ee18a4610a26c6c0db036a0fac044805d08e611bc76a8e2d1d8a0ed415b80c90e2a200c3cf842d07e21014770442d8d562f521f5cd8d085a388c1f581810d5a4a5c2a58547245212ec2a68e951d3a1ab4333865f0d56100c3d285990b461e6c6868d09102617fc3d8848ca52f0604044847508e23a7474a8ea10b320ed497e929f1dd71e74764c8150f5510b62168d8d88aa116422e92291da110b61f5842d24524aa46c64eb381260af406e4d8d8d5a152c25d9229011206d402e80c90e2a200c3cf87a50e2620543d5871110261ec437d85470a9a1aac7688ec9081a12246c686571d8136360c08089267a11249628d8d24fa391a3d2c05d0806495a216c1b507d60604044805d08ea11c495480c90e221c4c38a8813102a200c3d887ab0f3e10b47148e2b1c6e0ed49ac9296885b02240da805d01921c4c40a87ab0ea21c44409870708e2036c06a81810d563bac20192af1d821e9421684290b96001c7594eeb811206d402e80c90e2620543d587510e22204c37d865f08ea199c2d1847101b206047758ec10f4a4cf42144eeb811206d402e80c90e2a200c3cf8713102a1cd438888130df606043568eeb06b2063c5dc8101001e000c084859907de01bc9778dd09dd702240da805d01924c2494843eb87d63a7477583eb030248a49b0c6ad0cce197c3558ecd1da2168c3618d0d177e344449585fd06b2344c723935f857a4d6a9aec05d01921c4440986fb00e200148bb535b8d56024c13882ff01b94aae07d81d49dd70fac7758e9ca53f4b142148e3f089249f46c54eeb87d6060402e8eeb22cd14e63618538a2cf036c06a81810d5a199c32f86ab1d9a3b442d186c3177e344468683590bfa391c9558d129dd706d422a80db01aa022435584731d8238a415b80c90e221c4c40988150e0e1cd43a887ab0f4a10a400392bb1d67391c93e82711b1a09dc04f47a5856e034406a8089088a11247598d8d24fa0154723929f01550fae0c0808900ba1ab4333865f0d56116420187a524524aa42d183eb1d56388c74a81b70b3203246868d090e221c542ff881310061ec43cf848d0a56495a1f5c7a524524aa42018459030202240be805d0d5a19ac32f86ab036a032438987150e2e205440187ef0e6a1e7c3e69257097603ec1f580950886008c01680dd057a459c1a7816287d71c54401879f0e2620543d5865f0cce168c22c818101120fac97f8eeb1a7216642149359a58a112498dce1924fa35fa775ceef097a3baa1f5c6ad076a0fac76d8edf0d86343292bc3ef07ea0eb41da934d1a723b7a3d2c40308b20604044805d0d5a199c32f86ab0f4a3aac71181b724ae3a5495485a30b3203246868d090e221c542ff881310061ec43cf848d0a560fd292bc0db08b20604044805d0d5611cc75083b524ae2f5497e52578f3a1e7c40a88030f561c5421480c908920ac4902cd8b24fa38fa3d2c40308b211e4044805d036a1e94954847701921c4438a881310061bec3cf92050976495c98d816502e601bc003803725fe36bc2cc8d98a637036406a86ad0d560574987c02d0881495e04481b500ba032438b87ef0f9a1c4c40a873501b603540c0817d0d56459c97092f904ea131c0ee8e0d1b69481638a88030f3e0354201845900ba1ab4355930e8f4b06d422c808900ba1e9490280c9056e38d4718c4bd1c611e9623981b501b6035420184590112017435592a101920acc15b931b1c320ed493e827107de35fc13b87a50892495c98552a180ba1c4c38a881510061cd43cf826307dd481623980db08b21aac3898715102a200c39a879f04c64bfc5eac5950c76187a131c1b50302022400783b5031e0d6498d4181a40a098c0c080e701d2)))) (q (q (ReplayFast.packedGroup 6 0xfac2df80b307d616fc3cd842101120174064865f0cce168c23c86af0d6219242018b99171a38d47118e3708e20d649588d3917952e661f5879b03022e34711921b1c6d2e36044935d0b323a523dbce5f243639da3cdd2191d2910861f586ab01b603540be8479080616fc3cd827104ea09dc017808900ba032438887151026200c37d879f0f6e11dc21092131dbd1ede35686ab08811e6e32f86670b461abc35886491732395a2dfc0db08060fac02e86ab08ea16fc06181b7250238d47398393072e0e6419d86ff25f6394a37fc0db01aa1aac13a827103ba09dc8d445bf88ea036c1f5808900ba16fc1cb833b0dfe38d473982ab019247ec72746ff87d61bfc129879b0f6e0ac470e479b8dfe036c2df839706760e4c1cc847307d6022402e80c90e2a200c3a38e5b085e4c1c715442f81120174064871510061e7c38988150f561c4440987b10806060435583b525fa10bc1f785950976187c172862904b212342a6929e8dff036c2df8393073211cc06a840307d6022402e86ab171a09d413881e704ee393c6fe82ab1c5637dc01c80710df61bfc40988030f361d8497e82e90b2a49426fec0db07d601747338dfd076a00e403886fb10261e6c8fe83ee9c9f1aac06d80d508060e4c1cc8b8d04e209dc02e80c90e2a200c3a3916d1c07036c1cb833b01aa47ac70e4b8d80ba1aac71c8e19055603249ae92ed0e2116fe23a80db01aa100c0c080890d5a1aac2df8e351d560adc97c935d1ca616541ac861f0b862e322dfc47301b6035420183eb011201743558e991c9e09d40f384c51c46397c70182ab25a113162fd840308f20fac0c0808900ba1ab4355931d25ca03241da87110e26098c9508813102a165426284bd0f621eac30f842f0c52159424685cf0a561f94626881b0b7e20143508d149d3311cc06880db01aa100c1f5808900ba1aac94680c90e22098c40985950f62187c314848d091636347508e5f089211145538d8b24623a62727c47307d6022402e8e391c7e10fe15680c9254212f472743eb85a60fac15f843f08aa14dc91392e3180d489e29b8455057e117c88f92eb1c62489288fd1c51da914de22a845908ae489a21fc43f0a6e06d48cb934f250114de8cb8537087e0fac15f927300d20b4c0c0927925c6492c7518e9501fe4bac88f80dca4f34c8c7238ee11d3a3b3490dc6ad06b21b0c5df4ee19da23af62378ec48a6f465c21f83eb057e49cc0c0808900ba3af493c92d501921c4c38a881510061eac3cf8ee10a6e4a0c44991c524363b5c1da92c5267114de044805d07d649cc15f843f1d7a49e496a80c900d20604356853706b22efc44886c301ba03fc7724ebd887e0fac939808900ba3af492b92d501924a44751846d1d554a4638988150f5610fc92b83eb24e606040449319112611b42389337258a3b5292bc47508de3b8a75ec43f07d60afc93981810112017492b92d501921c4c40a87ab1d7a3b8671f8ea31d2a4bac9628ea09d7b022402e80c90e2620543d58735087e0604356853706b22efc961818f031a1b0c75e800f1dca43b47708e848a6f1c5c3f787cd0e2620543d5843f07d60afc939818101124a4472686c325d614dc72583b50a3e10a292bc08908e611bc76a8ea31c9a0ed4159835901921c4c40a87350f564a5a21fc3eb057e01a40c080890d5a495c21f81b5232e03ec94080dd011e02544488e9d1b163a840bf9316887f465c21f52c189ae152a21fd25707d610fc95c924b1d39447e88f8ea0a49749cc0c086ad0d563b448e28e4706b22eec463c5cb1d8110fe92b83eb24e60604044805d0806231c21f92d501921c4c40a87ab250638fc74a92c524954a0e38a88030f3e1c4c40a87ab0e6a0fac93981810112017435688930a9612ec8e283ef2436003c96e4893830202247778e5311264b1476d443f87d60afc9399283087e3aaa941c40300ba1ab42a58547097615349a3443f83021ab43558e5326020d6421f8eda918f495c1f592730302022402e86ad0d56231c96a80c90e2620543d592831c7e3a549628ea1012a4b02941d25707d60afc9398069030205f435680fb01ba224449686c32505231e92b83eb057e01a40c086ad265603ec06e808f012a362c7508449118d4cae1f582bf24ae1aac313859500d20604044805d0d5a03ec06e8095112224b41318383019110fe448843ea4af465c92b52c5876a4b1295dc3ef001e0ed40a88dc6a53f1ab45df8bb50a562ec292bd29f24ae06d474e5257a53e3a741f5927324ae4b54044805d01921c5c3f787cd253e060435686ab1da24aec72383591776172c76684711d814aee93986ad0d862efc29b83590aa6393a94fd29f036a39ea94fc3eb24e6495c96a81810112017406492bb0e2620543d5932b1d563a542388ea1076a4a7a995c3eb24e6495c96a808900ba032438988150e6a1c4440986fb2576100c0c0931906b24c960c7800300e14c669398e5308e2486e38a88030f3e1c4440987b124e64a4490d8e4aa577495c73d808900ba032423c852508ee03540c086ad0d564aec1ac8bbf25861b0c75e83bb08814aee38b87ef0f9a060494886c32547154429b525787d649cc0c0808900ba11d4239928124ae3a747238ec106b20acc0648713102a1cd43a887ab25754a060da81b71d55495e044805d24ae032494082b31cf54a065cb83eaa4af) (q (ReplayFast.packedGroup 6 0x1d4019860d0112017426292a9019210841f58181124e10bc3f680d716fa3b4221fc6ad0d561814300843f17752df638888130eba1ab4335865f0d56382476686c31a2217f4173834f2515249e03a8e468fdb024c064871110261d74355825d22ee0cec0ee928b04e609dc16f442f81261084355842e80eb00cc306808900ba131495480c90e2a200c3a38713102a1d4439a871110261bec21083eb0302249c03a87ed06b2388c9528e948fdb197c33385a30302022435686ab17762efc448818f031a2ee400681050336181412f8daf257e09dc13d80591b2a14e607980a680eb197c26286670b464aa4019860d08420604044805d0d5a1aac03a8e231c7e3a5404985991a1245dc68681dd0bfe09cc13b8aa680eb060401984c50c1a022402e92a901921c5c3f787cd0e2a200c3cf80751c6e38643f693130a7238d23f6c0db265901d60c083eb00661314493865f0cce168c306808900ba4aa4064871510061d1c38888130eba10843558b7d0fda024c97480cf00ea18a455382e704ee4a2c139833b03ba089a03ac65f0cce168c0c086ad0d56312c2cc80751731312e0c083eb0066249c044805d01921c4440986fb257e2f2e208849e8fdb1ab472b87ed0b322ee41c08d0c96fb06041f58033098a249c32f86670b461834044805d2552032438988150f56108435580d501b611b42358b7d085f09d4217827096fb395c4498599254d249e32f86670b461ab435786b10d5638b43248ee50b3201d468544c580661314306c1b50e364a02262c4c5124e0fac94684210302022402e86ad01921c4c40a87350ea22df471183591122063c0c6800d0336097c13b827b04f235fc3068df696fb1c54401874708de017435592010b2a28ee31c861c924f0fac01981810d661ab4335865f0d5e3a8c1ac834f07564a2c5be44c5884200cc1f586ab124e11bc91993491c7e06d426283f90c72188c067849e924f108401986ab1c5a393475182b701260b2413a8271036a10be0ee8277085d10861f584210166108401983eb246a39aa210c3eb1cca0fac72f81b5011201744938e770576032438a88030f3e00cc0c08a3b24e6108251dce771cd62ef42369312924f0fac73283eb1cbe06d40198e6b2466108671c8421080a39ba019c537006510fe1b982e6885f022402e80c90e2a200c3a3818122da089c19d928a84c71ab431586c31a2500ce740847907d6060435686670cbe1abc35886ab04c619240198aab1d2a168c5e58b991c3a166403aca3b1a1100ce23c83eb0d5e1ac413186490066100c0c0805d0d5a01d4939842f087e4a0474a854b0a8e18ac5e584bb0a9a43da21fc26300ea49cc96a818107d611e435786b10c9210bc019808900ba1ab435580c90e2620543d5843f1d2a38fc31592c5124e4d4221fc26300ea49cc96a808900ba032438988150e6a1c4440987b10df606041f584790d5e1ac4324842f0066100c6258359087d312e3568e570c56344c24686c30a9a151c729407588f20fac35786b104c61924019818101120174333865f2552168c03a80c9036a3a545e58e5e80eb197c33385a3255211e435786b10c92100c35687110e2a204c40186fb0f3e1d1c3d284bb0a962ef45e592e100ce01d25e5c62b173101d625d805d1c6e4b840388075000a0594113833b02c12ef632f86670b461ab472f8e1d1cee39cc2d5c6c30b323432131c0330806060435686ab0bf6098c1b782cf0c46189c2d685ab189a435c625426380664ae43568263036a4a042a58547097615349ab42638066100c1f5808900ba1aac131928d01921c4438987151026205440186fb0e6a1e7c3a3843f06b2388c9ae917100e201d42ca833b000e059431383ef01ae12ec0a481611b811086044805d07d64a34064871510061e7c38988150e6a1c4440986fb04a606043569275111e063c080800f000604241f7806f25de36ea131c3eb0842098c98e82ab1c45098e21080330806022402e86ab0192131497382c92526098a262c08900ba032438a88030e8e1c4c40a87350e22204c3ae86fb03021aac70c8e3f26ba01c42ca8003000a18740c782270c520dc4173442187d6397c71c92e7059248242628e72806711e41f581810d5a1abc35886ab084249cc0198aab0c9210bc5de81b525023a5471f84710c563a842e58d0e977b06041f5842124e600cc55584790d5e1ac4324842f25aa100c044805d01921c4440987b11d2a18ac5c6c48d0a3e122a21fc18101120174992442f8d5a1aac93a8e7717762efc12dc5ff177900ce21080db08ea00cc940935323a500ce2398475084249cc06d840307d6060402e86ad0cbe1aac334803307260e5c1cc833b0692136c21f842f055216fc672825b176110be20183eb01120174064871510061e7c39492bb0b7e3a4421792ca8b7f39cc2638dba887f394c7258db7076a46fc263872f24fe0fba019c47308ea034406d80d508060fac0c0808900ba1aac21f928d01921c443898263102620542ca86fb0f621cd430f80330c52123424585bf1db63aac22483591b2606343cdc19b015116fe20185531b1a3a9a21fc47308ea1084939840307d6022402e8e3f1ca610fc71c4421880611e41f581810cce197c35786b10b7e19242d1879b084206d474a8b990c562e3472f4b998d5a1aac6898d0f0c0a342a5c6c05d1c3a380c2cc91d08843) (ReplayFast.packedGroup 6 0x354213888f00ea0b0c356865f0cd210b43f68de91db6022c159916f0332371c26d8101098e33a45d8853787021b92216c42d24e600cc23a843f08aa036406a888f00ea0b0c02e86ad0a6e45bc0cc802b020204345cc859525fa06043d082b30fde394c6db8d9b0e562eee26392cc973319ac32f8351047514de2169273006611d421f845501a20354447807505861aac6eb82b3031e060422284490b2a37846bd861f00aa0be4055442d806611d421f847308aa0354447807505861ab42168e2b0fda37a476d82b7011614da216c03308ea10fc22a80d505861ab43558b99033200ac13a842d05662ee615b8e18885b223c03a82c30d5610b25ccc03308ea10fc22a888f00ea0b0c3558dd5056e10b65ea8180884f223c03a82c300661ab42168ddf1d4602440cc801f1afa00cc68e8ddf0d5a02440cc810d1b4a059c91f819500ba115423984751d423aac2138e9c898b02440cc801f1af910b64478075245200cc23a843f08e6115406a842d0566022c44782c300ba1ab406487110e2a204c40186fb0e522e5c2628deb24ae45bc0cc8dc90202043426392cd1b552e5e019805d0d5a37948b781991b8a04346d38b7d806e2c9e0b3806c898b00cc02e86ad098a37a476d916f0332371c080810d098e4b346d44893806611d421f847308aa035435684c51bd23b6c7158537a2de06646e38101067a4ada216c88f058600cc449842d24e639346eb853701222c9c07d9344964f00cc6eb916f1b6e1ab40488199021a366c0b38037032a017423984750fda394c4488427884e249e20184c700de248e1f78921a33a1bea447c46f1c611ede01986ad0d56377c71f80910f6d10b69148893058600cc06a847308ea223c44887ed087e0adc216489381c203a4998442d811a1154161803300ba032438a88030f3e13146f59257085a45bc8f98dc8912300cc35686ab1bca1edc723488f80661ab43558dd50f6e38623f6c0330d5a1aac6f48e4b0f6f47c40cc44c580660654211818e887f06e40de8dcf22de37c20c7c08d08060174355818101921654388861f102618a497a418180ba023437792fc806700cc06f80e701d206040c792f71cd6023c05983eb859e11bc8b0418fa32e060601980e901ce06040c7843f07d64d043db8e7287d7091421f81810066039c07080e9031e0fac2628d8b1d2a47dc75085cb0c1b388c74a86ad0cce197c35585a31d3a166468444c5830210fc1ac818f0d5a2efc3558bbb0cce197c2d18bb90c0a3a5221fc1810066039c074818f087e4bdc9a08e39011e490c5de8e64887f00cc0709205048a00cc070931b01d24cfc0c7932f030210fc9b086ad0cce197c2cc85a3124234343619206887f060401980e701c203a40c783eb0d5a199c32f86ab0b46459c2cc8d091a1a17fc3228b9887d71ab43558e6b1d463b94998835924362eec77185cb1daa11c488f418f8066039c0c086b30d5e0fac2378e311cbe13141f5846f1c6200cc07480e7031e397c1ac81810d5a037c97b808f111e0374166843e87d700cc03ac0e91d1100ce1f5803300ea02ca217c05d224101d603a80330d5611541679220806701d4603842f00660b34979403380ea00cc30692ad12451bfe0cd81d28c1b06041f585398d661abc21f84c58756108221fc66b0cbe0d3a217c0331d8a01d4019845f08ca3b549998ee288434a2c593425f8d5a45ca0c7ce6b1c720b24974407587d601d40c780b284b7017437f418f80ea108401986ab059e0e5c0c782a904b6097c237862704721aac03a82cf00660e5c210818f0552096c12f846f0c4618a41c983990112017421c8e35036e45a212fc33b011238b41a492b91b923af492b810903664ada12dc421031e0aa403a82cf072e0cec1c983990066022402e86ab22e21d2c3a187cf10261c643ae80c905ce06dc31492570c45063e03a82cf084200cc91a839706760e4c1cc805d0d5639340499243230609d4716827703ba0aac8d44075884200cc1f5818101120174306807524e64acc0648713102a1cd43a8842f087e131474e92792566183404486ad0d560d645dd8891031e063412d800d020a066c12f827704f609e48e288c70a71131621f842f00661834044805d08420fac03a92732566032438988150f56060435686ab098a3a8c74a92c524563a82262c43f085e00cc306808900ba10841f5807524e64acc064871510061e7c38988150f561d4439a81810d5a1aac1ac8bbb177e22440c7818d001e0034082819b04be09dc13d827904b6131429c921b0c0a224c1fb84bb0a9514e66d78d951c2a015c29c44c58d5a06041ac8891177e0224068846d08d6224c96386c3014e36bc02b8e1484b71ab45df86ab17761abc358864904b63b9221fcb9700e910be019860d0112017421083eb00ea49cc95980c90e2620543a887350d560b3421f84c5085e3a8a262c2cd0066060404486ad06b222440c7818d001a04140cd825f04ee09ec13c92f31b56364470792b900ae0344053443f859a49cc3558e4d085f11bc8c5407580661834210808900ba131495480c90e221c4c38a8813102a200c37d875d0e6a1d1c03a842f1d3a0604019825324f24aa435686ab06b22eec8e2843f0dd71bac71b443f80661834044818106b2063c00181010d5a223c5df805d22e24804036833b087e05940ad8eae885f01d474e80751c52))) (q (ReplayFast.packedGroup 6 0x664015916f01b2063c2d08b9887074a349598e3885df01d402e8d9b1b6e393401b92ce831f036c35580d50d5a0afc0c08199005609d4086810122de00cc23a843f08de01d422a805d263a342404580c90e22204c37d82ef031e38ac6e382e51b510bbe03a8e2d1b9236ac172c1671471063e1da8455057e4c740198475087e11bc03a805d01b61aac06a86ad03020664015827522de04040868d090116032438a88030f3e19ac32f83570cd2136c8ca81950806301c449818f07de16549458421089216fc17282592356072494f8d92830300cc23a843f08de01d422a80db00ba1aac6ec8de91bd637c46f282ad011a060420180c90b2a1c4430f88130c521ec424685531bd90afe019819500ba1ab43558383057e377c68e8e950122066491f802d021a36940b382ef01160ad42e58ea108863a7422a846b08e201d47518eab080606ec89d42ef857e1edc15e8e3e857f0e0c35686ab085a0bbc93982bf098a195c44842ef885a00cc35686ab0f4a0bbc04a84431bca00b40cc42ef8f4a0e0c954842d0066065402e86ad0cd6197c674809122de46540cc84c506ae066c080810d057a0bbc2a584bb0e5625042e58e2b1b8e36a419e803702ce053c39288130e3a04aa4a0d16f1c9636dc0dc893e8e5701746e88e571c6e06e419e917d1a150bbe15e86ad01220664086810122de00cc0ca805d087e231c49f8e471d9a38ac6e38da903c61b0c19e8167163e052c12c872b14a61fbc177874916ea17f4116493f8d5a02440cc810d020245bc019819500ba023423185cb1c32366c6db8167067a052c39587ef0e2e032407091ab1b01231e019843f0d5a02440cc810d020245bc02e8e571dde342c04591630e561fbc38b8bbd01911e961c192a9085a00cc02e86ad0d561e942a584bb118e0254221802f005a0eb48ad8df31baa298423383f70f461f3c3a59261006601749008dd6918f10b435687a50a9612ec1c192a90cbe19a4463916f09ad231e912803300ba37cc6ea8de9112216641da926f07ee374c3d181df0f9e1d2c11447a58cbe0e0c33385a3255210b4019805d0d5a1aac21f87a5012a110c01683ad0776456c6f08df31be229841ff84670d860fc44a0879f10061c5406480e100ea47dc6bd47a58cbe0e0c33385a3255210b401981950cd619a491287a5127e45bc262835709b60af429b808b1a26172c69c8edb1b8e1b0c4634d138d5a02440cc810122de00cc21f8dd125c238dc19e86e5177b03845ea493f8cbe199c2d180331bd637cc6ea8df1112203fc361859901260af449f80dc8f4b0e0c9128033087e4aa4216819500ba1ab4335865f01d2344c048916f033213141ab8101021a0af429b8bbd0116032438a88030f3e1ca43d28d0b098e4732689c0e9244a00cc6f98dd51bd216640c044c58d5a1312448c033259110b61228033085a344406d80d5032a1ab435588911dc237940cc802b04ea391c2e58ec125d63b12688c0db01aa00cc0ca86ad0d5611b499b84711bd63b540cc85cb005609d472648918cbe0e0c33385a3085a036c019866911224bac7728deb1c5a3b8c2cc916f0d86372426d88c7898e33ca448c033087e0e0c95480db01aa0654356866b0cbe1aac448916f03320d5c0158101021a09d468780e10a6e2f542e591ab1b1d14de32f86670b46394c49385369123115406d80d5006606543558df31baa37a48c0808d24fa09d46bd81dd01c23832216c245006610b4448843f07064aa4688489181b603540198195255e11c446388909a2303a422a80db01aa017435686ab19d245bc0cc802b0202043413a8e471c5237146d3808b067a059c8ed4d0f88aa00cc0ca805d1a12022c064871510061ca468585cb1c56371c6258da89a1701746e88daf189638da684c45501b6035402e806b0fda38646db808d067a03248ef916a99d300cc6f24c07880603a422a80db01aa01740c087ed1b8e36a4045803702ce44ea216c383085a0914375c0db0d5603543568199005609d4086810122de00cc0ca866b0cbe0d5c60384710dd633960dc8dd11b8e2e5e2e58db68dd747b407484550066065402e8b97124e022c064871510061ca4375805d0b3237446d78c4b867a448a5cbc65f0cce168c074845501b6035402e81811dbe38ac3f68dc71b52078c0458b96980f1aac06a86ad033200b423c844108ed2f568d58d94977b00cc21f865f0cce168c8f6805d1dde394c71a8dcf1b5a022c2cc81e3172f0cf40b391d916e1249e72b85991c3114de72b8e191b6e1b0c19e8b70885b03a422a8033032a01746f982bb085a49cc8e5918108e210fc6f880c90d861c4438a87171026200c3f787b10f3e1f3498a92a2885b00cc6f982bb080603a422a81951baa1664216918108e2109a216c03300ba49f49018d7a884f00cc6f98dd50b32197c33385a3057603a423c845500ba10fc23b8df10d862504064871510061e7c986438380661ab4161888f00ea0e0c6ef8ea30122066400f8d7d006634746ef86ad012206640868da502ce48fc02e845508e611d47508eab1d3a0ed44934383a452109c447807500661ab432f866901aa11542398475087e2e5c2168deb24ae3b548b78199011a372426d8101098e33a45d883830a6d2e5e0198475087e115406a888f00ea0b0c02e889101160acc064871110261bec5cb442d806611d421f847308aa) (q (ReplayFast.packedGroup 6 0x4a1a146c0e700ea00cc92941a980ea06a4153818122de3b9a131c07522de0b3c77341a980ea06a491e825fa2de3b9c03a41a9818a00cc6ec8de91baa06a423084571be210e46f541a9806637a4046807500ba03248da87151122375c40182cf0e8e29e41cb40c580ea00cc335865f05820e5c5b9835280eb00cc35686ab00ea377c0488199005a03142208ea0818b00cc03a8d1d1bbe1ab40488199021a36940b382bf05ca48fc0ca808d018a388c9398e3f0706172c74a81a9251e06ec755825d88ea4ae20d4c45f1d390316046803300ea34746ef86ad012206640868da502ce46540cd82bf05ca48fc51c86fd102a1c2406281bb1d561c6c8d58d8b08920272062c2bf00ea397c0198d1d1bbe1ab40488199021a36940b382e514721bec40987250e220aac046810100ba03240a6845508c212ec2a58eaa80eb0afc01986ad0d5601d404a80c500d249cc1c1930303524c9c21f41a98d561ab404a80330352097c6f241a98d561ab404a825d0352097e9878198835300cc02e86ad1bb236c48e58df301ce119c06487110e2a1c6440988030f9e1ec43cf87f103524d341d683bb1bc20ffc1f784bb098e152c6f8425d806601748b78dd9239637cc073846701921c4438a87191026200c3e786fb0f621e7c3f881a9269a00b41d683bb1bc200ec1ff92f0835300cc6f984671bb2039c35786b108d611c46f586491be2183c13140c58d5a01d4019805d035202d4062843f08e2152c9a684c509760eb41dd916f1bc2379475b803b124601c20d4c2bf263a1ab403a8095006606a47328de51c52039c8b78199021a1b720d4c2bf00ea4c740c786ab0d5a0254335865f0cd206a48b7819906ae00b422186eb08d611c46e48e2d1dca3b8c26d833d0d86131c5af41a9a63a063c019805d1be637646ea8a6108ce039c0d4934d077637841ff935d23a2002411441a9806611ac23884271bd5063e355803300ba11cc973934d005a0eec8ad8de11bb237946ea91cb1bae00ec1ff80e700e21bec40987110e86032490084590b2a28ec6f540758066065403a81a924e622448b78ce500ea06a493988910d5a02440cc810d057e0b948b791ed031e017412e8dc71b52392c01b81670116464406484551d72458c76a90f11db5097603a81a924e6224435680910332043415f82e522de47b402e808d04ba0324230846308ae45fc777425d80660654939842d00ba1c4440986fb04ba172c5be8d9a84bb1c4440986fb00ba2df46d741a9831e33a48b781a9037237120d4c2bf00ea063c9548ce90d5a02440cc810d05ca45bc3d2807525520afc0c78ce922de19ac32f835704ba06a4230846308ae097c77241a9a48e023435680910332043408082e522de017406487110e2a204c40186fb0e52342c177828d035236d45938d98851b023402e80c90e2a200c3a3871110261d74383827700660654171916d0bfa4a2c8bb822b084600140ef833d013e36cc1468d7885df01746dd8d9f1896387212ec6ad01220664086810122de24fc395418f80ea0afc0198195031e49cc448916f05ca339444886ad01220664086916f23da489402e825d05de392c6e38da9011600dc0b380c90e22204c37d8ed700dd0bbe356916f0cbe19a496091ed00ba0234064871110261bec019819522de1ab40488199021a46540cd846d1a220bbc98b85cb17a9097644886ad01220664086810122de4894019819500ba097404680c90e2a200c394842d0a6e172c97092cd1b5d14de02e8d9b1776394a216cb971ba1097602e8e4b1b8e36a476d808b02ce131c721418f80ea00cc0c0916f031e10fc26286eb1a21063e15f807525520604356809103320434080802b0cbe45bc17286690f6e4b0403a92a9057e0604048916f05ca1ab40cc802b020204343db922500ba16fc064871510061ca42168075057e4aa40c0916f0b7e1ab40488199020219ac32f835705ca48940c78537248e09dc12e45bf8cd2197c26d86670b46023476f8dc71db634e4263891084bb197c33385a300ba344c8b68aa70b3248b41b8825c8a6f399c9448dbb0b7e0234372418f830202448b782e50d5a06640158101021a1edc912805d031e14dc463808b24f51ede35580db04ea343a0c0c0331bb901d603a92b9057e01d40c08ce9012245bc17286ad0332043498e8e29098a1b766e286dd1b4d060603a92b900ea06048b784c5057e0b9435680910332043498e8dfb0592063c3d2ce2b1b8e36a436ec33d02ce1cb2262c0330d5a197c33492c1087d0b968d592f6831f0ed422f808d263a1ab40488199021a04048b7805d01921c4438987151026205440186fb0dbe1ca43a3818f05ca10b66da8d990dba4b32172c6ad01220664086810122de01740f18013006e365c19e9170831f1ab40488199021a45bc6cd8db705ca38620c0c075006637a495c83b508be0afc0198dd9055a039c6ea8dfb0592375c0f181811bda1ab42a3854d0a9612ec019805d080a0fbc9aa91ba830300cc6ea8dfb0592375c0f1845f011a0ab4073819500ba1ab4355843f019245dc38887150b2a204c401861d0eba1ec43a386290c720b8c17382271bd609641bc84030916108c5df4075857e00cc02e86ad0d56035406d845508de11d403a843f030245bc0cc802b021a09d41c1818f1d8237146d3808d006e059c8e0418f857e036c06a86ad0302) (ReplayFast.packedGroup 6 0xf6a213c08f23f10fa61f490ae884b0fac13244218a8e1524258851487d7496c39c438381fa127a1abc2b700c206d494e91710e8e200c3c042e5a05a065619e8fd6830f1e143d740c1a32e008203ac8130e6500867428e7b004246540d291ab011a05f4335865f22de0d440ca86af05ca1acc1d580c108421094211807524e60e0c6df805f03720d5c11f8dc31c02368c6c4804301c6061a1abc2e51cb501d6010817d0cd6197c8b78351032a1abc17286b3075601d2177c08701c609fc01f809a8193004c91d874a818302348ca81a5033646ac8b780330d5a35646a58dcb1a8a3524156805f037200f4177809b0e12205438980c1019235b423090f11ae90bbe019827704f6491c6aa42e5849e0a3203ac421084636fc03a833d1c4101d603a8b2280430084123828c857f00bc1ef428d80663572131d20f04c900860108ddc84b7013c87740219cf63a1401085050a7101d603a8373169108a6030822884ab1a1489641a98e2e0322060c45723fd02ae02480ed238d01d635686ab1632095458840219bba00cc03a80ab0d56024c15e8275004249bc93e827104ee030404481b5049e489490580331ad206a412d825f81fe097623680dc84b7197c33385a300661ab46a98d771ace43cc2d58d74818302ac3558093057a09d493e866b0cbe19a4447825d08ea03046f88de51bbe37a46ea8deb1af6096c22483571b62136c19e84c716810306055825d08ea223c3558093057a09d412986ad0cbe19a40608ea11d4648147558e9d04b611242838dc109b6131c63b425d8d56024c15e827500424d6c31140c18112030444786ab0156024c15e827524fa094c96f931f04b609747158dc71d823b546c78edb056e0cf408484c701ca1b9212ed2df0cbe19ac1ab920b011249f444786ab01260af413a81dd04e209dc937825d0212097c28382f50841097e7718ecd1c26364c1da803f0892039404f801325ae1c2a12ec6ad25b237246bc84491726321c1c08b4284b700ac010866b0cbe19a41a784d102c506a60198d531ada35446a282b7007e11240728187a43a027a055c6670cbe1aac05580c1259206d47508e231c7e3a542e585a31d3a18342cc8187179103060608ddf25be10fa060d2df250102ae01980750cbe030433385a303524b2433580ab06ae0d6412d8e2b1b8e3b7c69c833d162d096e0d480c1259219ac32f80ab06ae0d6412780330d56354c6a593431aed06a606092c90cd6197c05583571c7e392c70c8db7067a1ab4333865f1c8e168c493850516c50306335865f01560d5c0608ddf1bd237546d8833d0d5a197c33492df1bca136c6f884c709fa2d72060c0ab018219ac32f83571cf619a432f92df09b60d640d492d904b638ac7608edb067a131c58741a98d5a10845888bb10352073c4b881491b7d096e35592d90a0e38d419e8b1904ab108c58541a98d5a2c4494f8e35067a373a060c66b0cbe0d5c71f8e4b1c3236dc19e8db70d5a197c33492df1c8e136c72984c70a0e2d72055ce3d015603049644199805a0f7a0c0c2f101b9031617980dc8183093c01986670cbe1aac6a98d611ad235dc1ac85cb0b464c446b340aba45200cc32f866908ea02ac0c08d4c815711d4019865f0cd2030405581811ae90306019865f0cd206046b440aba41611d422a8e3d0182472c32f866901562054389879d019203140c0c4d102ee019c335865f069e0582062c507241611d422a888f00661ab43578d611ada359c1ac83b5177e03142ae8bb4818b14ac0c040ab8a0e11d422a80d501f6223c35787ab033205dc0628ea31d3a0ed421484491b16012405582f50aba076a062c455018906663d587510e6a141c01993091ac1060624283ee818b1eac3a887350a0e4c22060c0c105660ac471140c1977238fa03ac24f1ac100ce03a9197018200cc0d48074818301d4019927301820afc8d591a3085a00cc03a82bf1556030404882cb00d246541c98397038a037423a8349030236ec0dd8e72818301d401982cb072e0d24939818123aa0974448403380ea1ab435580c1012a00cc8b78199005a110c06d8ee68067030404a80c5030202d4061807500661ab43558dd51bb209546eb82c707260e5c13a8399067600bc12d844284ab03140198dd91baa030403a80b3030202d406180750d560b3c2398393072e188c1cc833b0c5210ba060c0c1018a01d413180b2831f1fbc39140c1818a060405a80c300ea00cc02e86ab1baa3764060809323060b1c13a827707260e5c0ee91b8818300cc6f48181016a030c03a86ab1122375c1678393072e0e6419d842f018218a43a586230c3e1f3c23785950f4637ac97e8de4830301d40c0818f057e06a69818aaa831f060404a86ad0d56063c0cc802d0886036c12f418f8302031403a80331baa3764155818f0165060603a8181051a465c172418180ea06a4165839706920e4c939818105de02448ca922303360afc55591ab038a468c1f5842704aa10b691c876284ab02f401981951b3e38e46c28e651cd600dc0b38255080649aa213cdbb055236da177c0750066375c1549252830301d40d482cb072601a402e86ad030202448ca8199244604040e280dd08aa0bbc064808b011a1fb2177c07505960e5c19d805d0e2a200c39482ef24da052a177c03317850afe8cb8074835301d4335865f03520a348b782e506a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0254ac6ff0df529e601783da94c305348e1871c92570b3c312491182620814018470d825612160c786e6853f17a42b58579043d02a6054829f205a121407e80e703c60aa484d8f7904f600d41308a790ea6467c552870d00e211fc3df489380da00d47bc46ff83c6469c113833b071d1216054829f01ce40b40f182a9090a05947bc827b006a2442242c1e31ef2039c154808b04f600d424240a9853e039c81681e3011603bc0548165100645940d5827703a60e6437f48039f6e05b484e47ef83d6087a307c071230e1d1a221caa500e1109e073840d100502a621380530e2202a47db819b0c1d109e80580e7055209e4491429f853e24ac78c824d0552110c7bc87ef20150a7e14f84271e3203bc0b28049010603ac4494427853e3c64816824d084d2536015815c884f03bc0b280490106105421382792015109e077816503c60184154808b04c21bfc3a9839903a606ac7db900b2122421c082804314c10a7e14f84271257038c7bc4427853e109c78c492781b60e3a213c0df0092109c0d591b0884f012406f8427205a078c15482610ea6478405a892702ee3edc7eb909d020a05342609090924f012407580df0106224e20b909a8dd717c414e429fa05a24ac14f43ed8216056a14fc1e300c20aa404588931de609ec30182610ea6467c8f091cf0e1a089c19d829f0dca3c040d98109029a43fc1f68f32853f3bcc375829f1df1224e493824d02f2446407a81e305520a6c54a84430732180c13081d30ea6066c8e782270d1a16f42e28f79129a253c4499240924f3de413d81e30552249a54ac08b11221bfc13d8f58924f09848cf870d1f6e3de4493829f807a026a14dc29f0d7e0a6a495d02d1256078c04580ef22ca06ac13b86ff0732074c0bc8f1894f30aa454a826094c30ebc371492b92563c6251dc7b1091124fe0d780a6925724fc4954a3981de471a4b8c02b022a0ccc10f49418e8e46343a1493f809203bc213492ba05a078c15482610ea61c844938fb7020a24ac126900a9257010c0954927833e3eda491c1e100722446130930500d9231e2f882a0912700fc0f0809b24aa0982448c08b04f2078437f488f81fa075240dc465097a0fba40bd30500e11fbe01f81e104c2467c38687ee902b1e3c1ce4813877e0ef4339480b836e1ea2401c62b08ba122a400c2cf07290d560ce83548ffb0aac3eec0e3007e09fc3ee47fb81fa12723f8c7e502b91fbe0d0809a8fdb015c09f47eb81c60aac01f81df04fe089c3a291a715521d7404d82df03360e64887471180a21c423bfc2650a621dfa3f2c69b069d0d560828424869b0d3433283548fc708ac3f0d20d07e11bfe15486fe898b0acc26247dd810e47a23ecc06122ed1f5e34191c88fa3012c09f442f855610ba3e7c1b324bd1f3603191d0884b0acc212441d81d210723e4c08724d51f1e22c92fe8f7f021c98546038562180a038c05d00e101b602e806c80e70174039406f80ba01ba0c4c0890311089e0308226813f021c04f40a1810e0282130c08b04c1062e044818a87e7018c1f943f180c60fc204dc087013510ae046842a87df018c1f743f780c60fda1fac06307e90636044818c845b0184116422b80c208aa0a8c05f02a1053602f814c829f017c0a7414b80be052a214c08d08510276043809c84cb022c13247bd90161f823b8c80b0ee11eee40587d68eb3205c3ac46e390061b8a390c8030e411ea640992b48db7204c36d479190261ea23c7c7910f1d1dee3c8877a8edb1e443b647b98ff61faa3dbc7fb0fc51e9e3fd87a68f5f1fec3ec475190361d423d5c81b0fc91e1640d87dc895f1e1425747a58f0a1f423cfc7850f911e6e3c287b88f331e143cc47418f9e1d023a7c7ef0e9d1e563f787cc8f031fbc3e346ed902a1bb236fc8150dbd1d5e40a87948e7b205439e46539002194a3a8c7fd0ca512be3df84ae8e9f1ef425746ed8f7612ba009c6ed00251ba637480128dcf1b9c00946e38dc6004a36fc6df00251b6e36d80128e970d640da82b3070d1d1e030892a8e87042402f91ae8e73024c897473580ae44a2399c0fd220510ee04a843a815f023c05743358cf20cd219bc679066d10f604a843c8883025422045e58d56179211dc069047509d6049827484db024c136426f812609ba138c09304e11cae04990e284e7024c13945118d5a14422f4c6ab0bd1144e35685128a2b1ab428a450f8d5a143a0adc06702b50586033816082c7019c0b1408380ca020a053c08f014d02b604780ac82bf019c0af415d80ce05722c9c6770b25179e35585e68bd71aac2f545e38d56178a199c67906650ce633c8338866319e419846a98cea1aa20c9c0910325065e04881968a2f1ab428b40c188360302394c06921911c960198d708e4700cc6b6471f806635a238dc0331acd1c660198d588e2f00cc6aa471580663512389c0331ac11c460d580a88e130b3c42e46ff8e9e0982307c0e7006e041430746eb9df2067477946e580ce05cc8c746dd8aee00c2307ca390c1b1bf440a871f025516fe02891b08b570d9414e453981de023c3cd84248a6f019c0bb815a898b022c1ac82650eae1f3c38684250006026a242c2610ea21d5c40a87cf0ebe1c3416f809b07321bfa221c27b04f23d62212c08b036a0d642128188887f47943a84439809203b48d840a9811e03bc054442d8b1e) (q (ReplayFast.packedGroup 6 0x2204454886106e2411c7ba825904fa250c14f90089c97023c04886e50361391e34986a88f171dc43c5839c9c873eec7fc819d1ef9052e8c4814a9c7f07bc0f886729c7b022c15490fe9c73023423087a89c6f0adc0de921e9c6b077c0ff4e31826a0ce2716c6850d8d38ae8458409213d38a67dc84091f650a1e15e82871c47079c136404d809a020a40cc819100938762c38e19a1be1a8a70ac06709a5384e28d8c6e9c1f35442e74e0d8c5e3826379880c9c0735848674e01887617aa1fac4590806200c1fa4dfd806a37ee224809c9bef141c2144df1855e408a6f6c5991e8d06260d98109031137ae934809a9bc301140954ddf81260b1c06e4ddd81ce01b2306c40b0c1a01ba6ecc6df0df9374e02f8e429ba315cc34c86729b9f03440678622887f0aa416f843f24c9372e15481e104f209826e4d1e705c5371e31582e69b8b044c0b14dc3862a0dac1994dc18d2a1aa26dfc29501e2471a6ddc7690f1536de1c091569b6b11d426c4db38ac2160a6d8c59d1b5f1e143e946538ca618ba6d6c133066536ae10683309b531b443604da7896214420a1c10d032504f60a18019027936962ff86c69b3f17b43604d9b81e61282366c5810f761fa22c2c6cd0d810f86327858487af0f5c00e83e09b3301546cbc3bb07b11db63b683249b2b19bc2c9435f86e60d7a6c9c69b06a136461b182150671363636b855c9b171b4c3604d8986160de41a04d8586c61b026bfc315066935ee1b183329af314948a84d778d36055c1a84d758ad6178a6b8c7570f6535b640386a49ad31b543604d678ade15b40184d61a4920e726aec1c701b9356618683609aab079c1374d53811a022c2e84d5190121fa26a6c2f50755352e40486a48ba3158c2e84d49858e0e5a6a2c0610f46485c8bd921f001208a269cc08d08c61ea268ec08f01de0372689c0f31a1f01548d84c0781fa301a5cbcaa90f392a5607480e101ce3dc24a0c3f110072484038425d81fa09723bfc5710bc51d2e071844d0082027a36ec03b07fe0fc4490806e8c7b3e5c2cc8f8a8c17150429cc4b10a1d14be0898192823304640c944c583720cf40a54425896214ec287438b821a0a4e0d28192832b03940208451013d02a62f78b968007000c824403380aa471a001c003015200cc68980e102ca200c0ca8f78845b0e8c0ed4195a2ca06ac02882930849063601c807082ff15e436e40339fee02a4816800302fe14e493380a9000640b4689817f0a721d2c07d81e302ca074c0ed819b0356155c0ca8fd70dca0cec83d80331ef20b0c31e84c504ee0c1a019c2b103c601841ac81b5006609943a98755239e46f43c1822d031a0e2c297860b21810656084816b032914e615881e3074614e23a5c0a9205a465c83d81e300c206d43bf45398e9641ea212c29117a9065621290b482ff465c0f1907b02fe059483d819503c603ec0e9819b1a1d06560f182b106b209943aa8783036a0e641c3833b032a3edc0ad8105003214e23bfd07b2136424422c80328e970d643bf874a8dff022c159919a85cb04ec131c36b066100ce04582b306b2098a001d0491fee000c68980e11ef21c4401940b785ca41ea019c0031a2640b40548a951f6e0b0405b83a30dfe1bec01b807307f200cc4a08fd71d0642441c783ff06960d1484380551a13204c1ec4a958006344c05880b7205a3edc0828037152a41ea1d4c3a9074e1b0254ac1e300c20d641328753154a473c371807301720f8c8484923852a471a001c0032091224e18a8330800740b40548d130006248c16082b107461bfc37d889292470b0415883a3152a4a54625900a8c13155c0ed400380063fda1f4c035081211441aac06f030b49a404e417f86aa3de2001cd13205a0ac40f180a91a12000c0da83e91f0600d403686fb0dfa469c8db91850e8e099419d817f030a1b940958fc087d306d415881e3124645947e08105006e01b437d86fd236e4614132817f0255000e054902d1a26342415881e300060fa413283591f0600d403686fb0dfa469c8c28747067634743728fc087d30ac404580610ea614c455291cf24ee01b494c80b9006a0f947c54003815240b468980030562248c15881e3011601848b28fc1020a00dc03686fb234e1ea436d83e90171000e15881e3011601841ac800304ca066c3a985310c122a948e79277252a4a6405c83e5203534760828b4086ab0d547db4d098562078c6848fe306b2000c132819b0ea62a9494a806d1f9600d468e4d0985623424396833d20f534763048f48924709dc14889232025344e054824f1e3125061d182c1071e0cec4a04d11a2f61d1a687c425020a3eda685c06701b934260da81b31fc533a632386410d813396070803500d9301e2ab81d88e970e643a5833b0dca0b92001c00d0df601b40018005084900361ac82b300ea46dc603800d04c9312e07880530522471a603c359036a06225eac13b0286043c1984bc38c4a188c5dfc5710bd12ef61d783ee9777184c06e40a981524182329c6f30ca502a605490489773204c1ee4bb588ea24aa5d8c34b068a19ca5ccc2cf22192e5e2b585e89727026c09487210e152df62f685e8815302a47fb4b7380ea062a5b1c30d06b52d76228809c968306740954b27864a1d9c3c4839a9557053488a86e68c87190c31f86c0954f14542a54299819e0e4a14bc299052e) (ReplayFast.packedGroup 6 0x215e300859a8e5b18041bc8e2c8e3f169478b840b2109169620283fd1e2910b61ff908a818344ec2d2871f0a4a38541fc80d9019a019c06084a310ae10b42028fd5097e242a216c5251c2a01a403390951fb640c485284c70b3216bc48740c18b4a03041fc806900ca008c00a872d212a0ffc845842d04a11cb638f85251c2a035c0348067080a417c7ea902b01ce06ec0b584bf05561cb49908833067641e40e7838e8b4b1c7c2928e1507f2036406680651e2e3c7425e83fd1e2a127c03480651e123c5c01180150c720f6c79085a521f9242e1fc80d9019a128c485862909d2245448c40c180ca030477b80c11f6a10147dd40c181823c7c89d50fd8b32243a78fc0d7003e005432281ad21fa0da40a040c181820fe406c80cd00ca44ec78f8f171e3a356c1fe8ce91e2a44342514f1fa27603041fc80d9019a19142518f1f212a39fc205910d21093c7e89d83f907fe101478f908b221b443487a513ba27645868b38405119b100c84f471f8e3e45842028403213e233438f9161080a155c8514e739ce6161a78fcf1f1d69458638f916122cf42548b1c40d212502e615880b8a21b0364066910d093d45864668557212d1c7e38f913aa2af2064922513b80ca3c5c78e84011e351c7e46685570e3d44e639e875ea25f17d43605129a21244d278fc023002a19dc1ee471f80ca3c7a060c0d900ca008c9a680c10e3d448e31f849e919b2334470511d900e1d9c89a50ef87f242ee011801507b1404e3a88804919b153485d88b1119a447c1fc806520263cf2873c66d0cc2135a85dc8cd07f2036406690e7119a0fe406c80cd080a42ea873c49d213d42ee24e9092919b4474204840d21de11f424183f92176008c00a90e71199448633e86c4a23b22c488e911f89d223fa88ed0ef00ca3cda877c48321de11f4466510d804600542f983daa2070dcc8a850ef87f6100c200806521de3cc287bc3b5085143ce00f9158a1df008c00a83f921cf16e41ee50e38ece0c92864c5610b0143060fd8586a15f42bc78b4941802200144a043cf807601bc1e787570df924562e08914a15f100c2049084a1231bec8ce83eea1032e5c04e507b8bee1b02593c30b164d1b761d786dca0c31db46d95049a5360b8a811c757079922c603290231e3e408c45850478d0a3f76300912c9163019c26990a3212e3f7420284c10b8a22c2811c0d900ce15242a386930962135a80dc1db06ce0752809c0d9019a1272805c0cd03b607541b380d92013190c2514ffb87363fde3c7882290cf219c4174fe38bee086c6cacd9506613f5e0348067062a0d4a42bc0d9019a215a7e7c7010f42100c1f7800700dd3f2e15587d88f9b1f341144fc1836606d489c4f87875e0ff41f74f8383be3dd615c82289ee30fc406382288887122422187b49ecf012407680828f2f115c2228429079a1e5c3d64f598ae217aa7a4c2cb26a53d1e1dd843a9e670abc071921e82a306cc08481509e33017c0dd90fe9e0312cc77cc3c30ce53bce0b9815c9ddf35843534ee58aba385486d4ee388e617741e1843c9dc332c428d8c709dbf05f41ae4edb95ce285c091898e90cf212409188669daf019c0ae802501b93b5640387d50b013b4634d86729d9b1b5c88e4ec58ac61602760c4b109b53af61e585809d7319343514eb78d361342366c5630d9a17323d5c5630fa61eac2e64eaf8bfa15942e64eab87a60f540184ea7810205ea0ccc01903313a8e1bc839c9d4301540574bbf812a024c5df49098756240e169862e91eb3c2481483ff20552396810902d0b9640d2445c7bb0fed1f6e2b185830edb1db43ed487b90b6132a431c08f012617dc10d82a290b7023c04982f510b3083414d4843841a0ce2265c88b10f6210c36b84cb11ca1aa4484885b0b920354069869110b2189c1cb88630c0a0e0484148e58dae240c472825911ea24b6354890981aa034c04a80930cc21a4473d490387022422472c0d301260e5c82344cb8996240a421c4cb120623944218e4b0a322372421c84311b5247e23f862c9087210c292891f1097025404885129087212c43d84bb053e035406983970a92070404980911ff642041c08359108605247e7491f9d42247c295892c9d43149c29689369d030ed48cc48578c72128a425c85701aa032c04a808f0052005c04985c5093a0f6442588e5118a22bc04c847d1ece3e1c12c83cb1d013a4633186a88997132c7488e9d9096148c4624e99a1a61b1a748c1c911c93a262f986c0899714842654e8583f64932265c87b012a024442581c10a3220c446e90e71c96144c28a880511b6149425387c109953a0647a80a911d539ee2f485eb0bda189273bc5fb0d8d39ce3d7876a9cdf201c3514e5b86ca023c04982fd1cb539ae04780910361399e34b84d69ccb0e0486b486b900e1d9c9264731909620c4091886a8d1f1a3c3984e5386d2394a72fc6f30c59396e2fa82a08ef31ee43bc46f786821bdc3514e578ac6160a729c20d05450a7e14f8e529c9b1a0c7264e53804a058c72588dc8de31bc440f4e4f8dee0d02726c3410d4a1bde37b88109b0b19e46c2429f853e14744254e4b812a0244454c4b10a291efe01a806f24d21efa14fc88b004a056c0a2829f038221ec45088818d060c4c1b89138853f0094445816301a6392c35f86b906da0d9c1b5838f012a023c00b80931c8e))) (q (ReplayFast.packedGroup 6 0x28c428f8521140d2fa66478be90a4627d2647c51f0a4227c2518cc890a4628c251ad2b3191e148c51a52b38a3e148450752b19a2e147c6484add939e2b6e56d852313ad273e28f8521139d276656e852313b14abe302925122f238b2956cb4d0a322d3a954c51b14054a9e59f851b1699462e2fa918aa54b4a9428c851d14294a96654852114254a3e9478cb4a5472fcc950c51b17c94a7e2fd82d30c914a76656851b18d94a5e65a851b18e94a4e655851b18d52c9e1bc8b269c33386476252918a3631ca946d28d0a361464634528f8a323302946cc670a3e32a28c4d18924a14a2e571851b15b14a269188656a50f181434286c49adb0c2c3ff8d6ca507148c53e528195b2148c4e8527b87ce138c93d86a4a4fb1e14402527b901a1edc2cd527983f649d62b0867f21c149ce185868d0ea149c62b28605233149be18183aaa4db3fec8f6526b8d320d4a930c4b11d6d482e90590cea1df0c0c87740c5860a031292fc69709a1496e2918c6aa4b319fc35152578ac6461a057c053015d49560fd925386160c9277cc3c11df149462b286050b9921de0608876a497490c501851f1429490e290852318d148fe02991b0a477287c2918c72a4732f9429189f2a46b0be414e523385a60a72918c46b0ab948b607991b0a4531a046025227878615ea912c17d1b4d488e23584730c914886235843ca43742dc85983fb215548663028e2ca4272054411520f84220a72604cc091699482e1859258a4130b3c3245161a2c2134a903c6910b45481634b85a298bb0d9462e5203a2961a9a670c52b19c1352e33e8d4a8fd30d946d447bb8fd21eec762520186e2380a45fc0c1117d47fe1bc8e02a3fb00ac016827501b64d2a8fdc02d003a04fa8fcc6750d9e1b028fbc4b3006147ce93886a4a3e30be415251ed8d120de436351eb8dae157423c862c9e5b159433f8f2ca3d30dcc922913316c5479e17091e5a29649128efd1cd231f463c40f51d98cda198426851d58c02457a8e9c4730c45459e33e91670fd147463f387f50c59460617a9180a39b1a1430086c4a393472466a51cb8d261342714ce291ded47263008ccc98b317fc3028c589a3317fc3028d18a38b17fc3028ccea38314a42958c98a37f137c2748c2ea37b12d433951bb8a5a33b28dcc60522bd46d692486a2a35f38ac78e45858cea16128d4c2fb054936a633a8da8a26f356489b924ca33717f4669481990321a928ccc3e70b35317617a82a498af315c62e51958bfe457a88ed11d219d46463dc88210d8d463e4049244a31b1804716518b85fa43ba8c4cd5122a5461e33e90e0a3030844152517f818222aa8bec1ed058a09d28b4c4df1311417e1c0923724ba1b1a7e7c2c90c45110e07484429b6f1a246db49118426244237fc1b50dfd25c608589708ddf119437748578d0a215a799c0e91f9d1e5e1d887969c6f021c7994dc781d6371a71ac0611c6d0fd607483f4885f039c21740ed811e03b2116c0fb04592d060828b40813f00fc04f4a6180c229826f9c0391c692d760728b5c9bd30b046be43e981ca0fa23e4c0350f91379622b905e9b5b0dac6d64dd786f244f2491c0f312453756044808d1bd237940458dd724e637549738df30cce197c8b44ee78d56035c03380230d5a03649a580691dce00826bac5ef1ae9218e1b48862a2ef1b3c72351738266370a395c2c50e5545c6029821e8f9b16643e6516f8112022c6ac516b88ea0b2406e51698b32168c478516790121a8a8b0ceb70dc924fe077893e928319c41a943f3875e0fca310c4730592178431047cd92821f3289dc05702811a1e34586810d0e34ea897c98b0a3a251262dcc5718b617f462f4c578c0217fc62b4deb806a37aa88fc84122be20fa076c06501da2e62886c1df056e089a87ec04b021605d409d50f38aea00c237cc67d0df143be36a8648a0bf0ec42228428a04703e420b80829bd703846f5806ca02711c428585469fc70da47f1500b86da1b4c8974ddd806e377230fc01d1e020c5409f461d8c3a036c30f4db18ac236cc3008db09ae3101c228804108b20ebc6b88f8720461e726b8c40708a2010407284e1079a35c4244500989c2139c65f46ef8112018c25e81b70dde3e1a7bac04f082a020a79cc1d51d9a074a76ac67f0ac23b543514f3581b203340328023002a16f42e183df09421062796d0130d453c7e2cc8f749e0b14449a546f98df21b1249ac50b032d1c6e932919f1c79169606c80cd20110306032871b018243bc2d28f1c8e3743bc38d48b18376131c0a6471b81820ffc202908a818322c406080671faa059c73f80650e3604741fc9161212a05ec80585571c2a24d484b48358a3a20d277fc2d9073d3bc60d786c0926b12fc41948b180ca030449a88b11e6d298604581e30dbd22c603280671dfe05a400f88b114c23bc478f8f05034e065a78fc06500ce3bfc0b488b114c23bc41fc80cd002a46c403280671dfe05a408181b3029a1c9c8c2819b0256011478f4a6180ca019c77f810321e63c140d98a61168122c603388d709a6149429d88b1223e238249ac06507f224d479a8f37080e3c7e85d8f2c968300f45a04935926a01940338eff0aae3ce425f8f36926b01940338eff1e6e12fc26e84e3116224d204fc27f013d246640686a68f4b14d43d2872e922b077c113490f834e46c2485c2592195) (q (ReplayFast.packedGroup 6 0x1ab4a024f5b9eb641147b9827d200d3d6e7ad827904fe3da27adcf5b04f64012a03c37906e62922a02cc171da1500e4548513280311b42a453ff8a3e2f929fec13303b54eb60c893aca7f70af41384ed189623b428c1c2bd058617923b1c2bd04d91c5e8c1876304f61c5a5aec04116b94fe60f38272a7ef044c0ad53f5877600c29eed3dd17454fce220856d0776164a9f8c10302994fbe17e82a4a7db0b1c13a534da69a00829f5c3c108754fa60ae8352a74f15ac9d353e7969e13a459b50e986d643a2971d2e30a2941d697f84d097af1a246c44b7797ae0dc45bb505b86e60e72821c3151da13cfe79f905b20ea10bc82147f18fe20d329f2d07f21461b0c85253e3897206449f192ff0a294f8e2878511087a064488953e1a446195a727c67d1c9e450a874d0e9279a4f82598c699182e19ca58ecb1d16614f860988332a7bf0dc45e952d9806e01ba4bed2d912f94f762748b8aa7b72ffc1b98baca7b30d4c9ebc1170ce54f56832900f04f241329e9c69b23794f462f4861504d94f3e0988030a79b0c5c18c8030982f0c6c60b53af80d2035c9d753a7a74e179260bc31d00612f36236849c970b25e42768c328d971b143658685179a0dcc60b4b31970a0e0459851c1a3ba0d3a673c52b19cd26768e0899ca643265c9908cbea7974284361907ca73f4e7c5ff53c98d3612d418e8672899312a429684c8a5df4bbc66f51558d3645529e3cbaf249a2bc29e2c15706994f0e0998338a7833adc34d93bf8ce20d3a587c37306f22c3a973d2e717fd103e23f840e93530dcc1ad497386e225ca4cecc9b0a5a32a24cdc99b135214b44ce49ab9356149c4d353bd96f60e045924b1d86f20dcc58e53bb8ee2207a9dcc10f022219ca9dbc31d069d4ed6186830b16254ece4359244a74f15ac2f885e908e60db4108829d0c764e9a9d8c37323194ebe033839306994eb625c8510a75719fc67953a986e6435a9d3c36d053a16a426c53a5994e26642728c3ea7470f7c20c53a189ce26529cfcbf109ce25d29cec98b09ce32629cdc5ff27330de486b53978faa3b129cac95309de2b429c9ca7109de25229c8cc3909de264a9c7c4ef131146660129198a71b2a0c2738948a71732842738992a7132a0c2718a70a70f30e42718ca0a70b2f6c2718bf0a70732844c984e518714e06652899709ca30f2739ce7306494dfe0ad84d694eb29bc28d8a74a6fb158c75e4cf78cfa1a0467b537b8cfa1a0c5ba537984fe37aa9bbc0f300654dd62fc91f8a6e71b3c6e05371860e09429b7c2bd04a14db60678394a6d708c41a953698ac617329b3d2df0d414d960a48fdaa6c7482c59f5361a67a0cc29afc37907354d762598f0107894d6e2ff8e0d2285466600b813f1cd540662fe91989f133e2480c4e139c2632ba9acc24106a54d5e1818648a6ab0b647fd53539fee1b1a9a8c379242647b2948d29119654d3e26f8c9ca6974cd467f53498a3e2cfa3b6c76d0b054d1e34b867321e715cc87948198cfa206248cc9190b054d1615680eb22d949be36a926ea687493c6a5cd4b103d4d0626f8c98a67f137c541533d840a084c01853398a3e31d2985c4b31ba135b63c8870692331ebc48c471b85521c6a231c6831ad910a62318428a4db1a8486f8e569d33147c4c04d21873a2ffa3f9ce990fe51e561bc85ff24d906a60d487950a69346668c930b1a414cde2ff9190a64f07ec99353339392395a8bcd33122f21b2a542c5191509266e294852b133546468c893318ac6173a997c30b03f61f6a996cdbb064d4cae28f8c6aa64f0c2c830532596a2263c0a48c9ca64717e43605315a62a30bc2708978a5c31a04970532189d630f298fc6f30f19150e23a8542a63b03f40ed531b896619ca98cc5ff258d4c5e8c2879ca62b13742758988a62728e4988c05503614c3e2ff91eca61b0b64317530b8bfa346a984c51f15b14c1e9808cbea60b17fc981d18f22414c0628f8c72a5ff11c421e52fb8a3e31ba965c5ff25954be69628e0922a54bde40687b70b3928e651c81b0a5eb17fc31652f3803600bc1ec52f19842147c6194e0f9c1e1a8a977ccc109d230fa976ccc109da2662975c30b0d060cfa973d2e717e94ba65778ae509d22b42973c4e917b54b8e2388548a5c315942fe927aa37f4b8c8df92e0a5cb146465852e3993632fc2718c32a5c3329426e8c3ca5bf19f4341867f16e14b760ae834ca59f15bc103859295fb11c49674af78aca17f42e74af395e62bf42938af695e714ac2948af2a5b313b426f84e912f54b5e06581da92fb25f427384ef188525f64be84e313394b560d880ef03b54b4616c839a84df0af413752cf877610f2966c5ff22413f7633e8fdc9ff73fec3634e5f901a11fc72f52cb85b24b1a964c52d22414b1e7069244a58b18043164a97952e146c54052c389061a14300852b22594afe0fd867d257d4b061dd8440a407480c19452bfa48a4aee87088070c9e438a860c1fb1c3a43043b6c64d0ed933fe0ad84da9917322c28f85191901322e67f851b191533862948ce0991b147c28c8c7c990b321428d851919193216680851f19094ae6296852919dd4ade28c851f190d3226644851b19f54ad6959858299d714b467552b3a1be1a828b3c05907b528ce8b39250941b4acc506851f14654ace29185211919323e1bc91ff0a9e0e747fb913c9463) (ReplayFast.packedGroup 6 0x1f637881cf0b861bc403e86550cb652e467a93510c2e037417984d08c2f1ad429f84930ab90bcea5c86f10a761494a0e86e105e617ec30b81c329ea19d4a7c86cb10461e3c33a94f11a4153e633a8cdea9eb53d498194f78a3a32d2a7ad30314410bce35a82f30d7619242ab86f0a97319dc1eb931b185d1b8632a865d0dc1507633b8393058e0b2c1678e1f1d2639fc1eb941ca6af0b2c1c9531b9cfa0ff473f52ef8cea3292378c6550cea196c2e191bf0de2135a974c6831ac11bc633a91bf0caa196c0a2815725d2134435a86bb0a4a11d423693570de14ba603e8675237e4d4497446f18cea1bc498d52e98cea46fc67a80dd05e61af435a86bb25de4b9c93782cf25d1507671d94b91cf94bbe32d8675237e1954268852502ae4c6c0a283990de14ba624e86488de319d4973867925d20c2c37892eea6a3195432d84d702ae0a7a182ccf50caa196ca2f407d839a170c0e5830500fa047435a86750d7646fca0e931b01fa19242fd867525ce4d4497754f387ae358aa78c67516b2337c1c08baca9df14fc77254ed997213b44c854eb8cea19e4a74caef132e048c50f54e7823a1af433c8e6b0e61539628f8c6ca9c74cac65b46f186f21bc267ac6550cb6019c26b49ab8cea434467a499b933626ac4d95333a6663692a70c5f10ae21792707c5650bfa383aa6fc37121960e6c919c253246553761699436a9b74ee401854d982861452a6bc1fb0ed929e600d8a78a52b039c94a54d581ea07529e9d3d30061508623a9420a9a712c49f554d18cee3bc42fb8032a99f00d4969513981ce0aa40f0803904f20b7c89c81fea99b1ab436054cb8a362812a64c38106260d6aa63c5ff0b9d52de23a94b6a98b148c04f54c3821a0444288542381260b24a1149bf939226fa9dfc663277d530660c8b8107022caa3e6c4670f9952fe0708070a97b0b2413a513fa1960dc489f4ff79fee3a8aa5dc0fd0ab91f8623383af07fa1f82a5cc3fd075e078c23387e09c133824319486f927621840fd886ea96f0b3c31154b5806a026a4e2c51b138952ce084814ca96304240c554af9c7e09b2a56c4711e8d52ae27d8196a95309ec15482dea94f4a6c16f54a5876a117c1f854a3806a01baa50c11702c5527e20d850ea9370064a4d435d86260d72a4ec08b01123d3a21fc1e104f210faa4dc02d07b50c7e017802d063e204aa4cc08b055209e48b6549785520b9aa4ad02b067a41e2387c7990e1d524e1b685f123f152462e28f66a91f044c0ae47d981ea076a008c00b00221f620a3c1470a6951562f7945480bf017c0308342a91b18b46f29368a9173d9c12845ab8bea16aa95dc10b02bd48c629e92310a1d1db695d864b0ed94aee95d86a2a093039c82480708917115c245548980b6087a9a1c4df2685521e9e68031025e0ccaa42c67f0c0a1b12a41c66d0a2214541e192fea90311c421d547f8ce2199426a47cba71a2a4229ac535031646943e5547d8c023992484c6011b6627243ea836f0fea2422a3dc47f0796222e316888b0b0151e640e88210fce1bcc75784470c6151de86b910d258d51d62ff8e1926d21114316510d86de4432a39c6011b66222c317534588b606f49a254718c0216043e990d30f0a46342ce946f86de08841a7546d8f6e2082a35c363112551a61b19467842a224aa32c4370a1d518e2fd918a939346344e48db2a8c303ac22d916ca86f158c3d787b9286e160a8e8d1d10b9944f602d8f728de31a24378913ca8bf097426852d380ba4b4aa2ec1bb097e4fc2a2dc4651f0d516622c84c11f0d0d5622f83b507dd09c6205844d06a907c6138826d03e2178a49ac1131269183601b860ca8af0e941d086c09f9f17847e754558ad61792a22d4450f11514e818833d20fd51460738070a89f09dc04d544d8a422382a25cdd728933fdc82d487186e621c276fc3131dbd228e112859c90fb228c1bc887ca88f178421e54458eee510a424c5211091510e186835c9c133824351544180d2019c337866106a550fe1868750a87b36cc86f9152a8773764038543986260dc419f5437a66207d4129829ca86b46c4152510d85a60eaa064c1df019244328c0c365230136c63428db09e6711647994dc7855e371a9e1c36b2785027e071809e9de7042c77954338d9e1aa28edc05f23b51f862cc87e11e3d50c6204803b00dd50be036800504510bee9e68dac85db0bec17680dca85b0164837813aa857012c0414dab86d236aaa14c3690d81509e02c83d8a84b0c64199542381fa21726b0cd610d452d16091914c93cb27942918b44a8430b0c6be532da65a416aa0fc081283b055c0bd541b9f763c740b38fdaa8330a9415182ed04e946a605191a8a82f179439585a28ffb41948078f7d0ffa40c2a0ac3731ff5504e04880950a2950460ac84d6a81f05641a9540d898e42529e9cc1727a5108604880950842212aa05c15306a550261b98abca80b19bc3308350a7eb08c40f9495786e6255a9f3c60b01b94eae287928ca6374f9c5ac52b98c22185c13a4d01819e076a673c059027d307e95c8ce71a012dde5bb8c1ea1d31a6c98d46878d0e4eaa10ec21d21d11c6630a91830c911c5e29d8da68e2b1c6438b8714a7c34f84010533984f20e6a8dec6972379423614c81daa08b4134832827b1ef9401e83b908d0d86423a802d33919813dce04a93f49ed3)))) (q (q (ReplayFast.packedGroup 6 0x66c6f143e18faa0f84871457f81d2039c73444f1a5360b9a0a7c103029d07960ef81e506490f26341910924a50ede3278324864746743e1430580e60bce490835481e703cc03ec46b093d002e00586750cf201f44a98ae115de13bc56885c30b6a2bc457683b715d101f603e800b1d3201f42768675260201f6179807d001619d465f898d09de2e142da8cb9024a047c92c88070cee32dc63485610cea32fc33f88df11c63b5487083c9064607e437387ff0a361d3a03ec07d00160c1427889990cea265c92288110f1e07244ba905b12d913c603e800b023a05a40b686170d7a06c42bf833b09e1185e7b38d5a8aff36f46ad8d87049e09341238e591bfe1fac70f44f1a7ee36f2182c00b0cea170c1828989132e26542da899113320ede1fa9244860b047c0928305076e16d464f43b7801619d46528677193a535c9c6925910221e3c1db82d305ea0e7c9cf43b78cee327433a8ca524b2201c3bb927503f20c8c0fa8ed50ac219fc00594d7271a236446a86bd0d760a741298c650792004c5cf8d590ffe140c25743058016539c2e1807d0cee19d42da830519ba332c66984d919be49d4a6b81f5076e2a4a26cc1c7024d0ede33f86bd0d760bac14e825304ce383c66c43058b6a05a42e183f900fa0c141db867d248a20143b784d916a6362446d44d9a48a2014869867709b2331c5a8872d03922fda26cd245024a047c2b083f511ee23e43c943b7824a047c33b86751202332466d84f119a22d6447e87c3076e1b6c0fc82231b610ede2b086850c0215fc2c087d30f0a49cc1db859a860b170c33a85b5024a047c1fc86770caa197418289011992336c2788cd111fa1f1434284d90dbe185c2bfc5610d0a0ebc1d988570fbe1f543ff83231b65136633a867719920c3c69c43058b6a170c33b86550cb6491440290d309b2330c1828cc689b3002ca7385c30b6a049408f83f900fa196435e86bb257e15fc4788a8b11da1e4c2b18ccd0eda07d44d585e5053a17a423984d89357094c5d391e911b707245fc4793a48a201c3ea88050cfa1604870832303f21d44376c3b30db6004c3c984af0a360f322bfd24507ea2a3c922880521a6196432a86bb0cb61344292853f26064a1c2fd8cd50bca099c6ae43f5900a434c32a865b060b473429284d084bf3af44c041278d6a53bc06e407d801601f433c886729ce53ac182812712a613bc0b4816d15a2195435e86b50cf2196c6de8d5b048e093c2da910f01ea387c1d5825f15d10c16a75867910ce539c32a86bd0d6a196c4a284ef02d205b44fc8dbd1ab6091c12785b5221e03d470f83ab1432097e73f84d11732166474941278016048c291898080fb19e44c48a1102462b82005c11d024e0fd4040817b00fa002c12f86bd0d6a16d412283ab059615fc11d425f80fa002c093811d07ea02040bd86bd0d6a0d2412283aa80fb04741fa808102f60a7ca0f88da80170fd409380810b6a073c03e86550d7a1ad432d800b05e20eac128836f071a07d412f84d10a4a19dc33a83051992336c66889c919bd0c16182867722ae332a182d2df060a49d46694305a31e1b2212fc6770d7a1ad44d58c9f193a2424653400b87ea049c04081cb039e19dc005825104be106402d830507760f7a182c12707ea020408e81c102f6196c182852f0a290c1609381c1039e4a9212fc2f301ba196c182825d08d6326c977850f0a324d02005c12707ea02040e581c105e603740e786550cba196c1d1834f0016097c235850f2549002e08e817b07f2059420c82f301ba115433b86550cb606640b184d12842150423881971ab600dc039800b0df515fe33b801b005600bc0b1830527450fd6093807d0cee195433a865b1cfe171c2ca857f1b36356c0e783f5237e3a1c39984d08aff195433a865b039e05dc26b91be824f379c09380790afe19dc1ee83bb075a01f433a85c7049a091c12785951bfe387c72c8e7f1d06077c155845f045248341fb457fa63639f46f3812700fa059433b865d0cea19e46178c3d15a230d43b681f90afe0c8c2e38247049e165470f91551cb22cdc155868304521a8c3a28749100e1e043ff84f30a32041c1d986ec9dbb077c761c2ab0451379e0938de71d853b4e20283d71d613b0e33b8e9f87ae39f26f3cd5b00fa049c6cd81650cee19d420580730df6171c8ce859507e639fa6cdc677006e0114a794d3983f241825a0c3cd0a3e13ca49ac54d0941076622c90f906a9049e04083f900fa059408e86550cb6049c799941d09ae39fc6ad803700e61bec37e919d230a0d5474181d91b0e2d046ed8d391269076623880ef1b36076420c4de381ca0d5422490809a731af480981b08017467469c835507de3b4c76e8e9f1bce002c07482bb036a4b4a69cc05d1d863afc7678e9b1bc603a415d81b51a714c4611d825083b31bec8ce83f906aa04740ec8e830cee1af41dd8f4707be142c988543183724fc2a0ecf330caa196c26853518f0213ca799c12700fa19d44d58c9b194a16d464f9259100a434c653854f2399348607d82a499eb03a4a18412799ea1e0404081270aae059473f8e871e66356a67ac54d07f2059427941278386153404083f902ca19dc32a86750cf2196c27987c30f02467438085b509a2327c6528c9d15c2284409380731daa3594a2d8d728de3112422146178ac251c2179ccf511ad) (q (ReplayFast.packedGroup 6 0x52ca3e3c27b2969001e3e380071ef91f1e0ef8f1f234e1bec01f94071e3a0bbc1279064800f077c78f91cf0ec20ae40fa8221000e419412880eb0c565074055474d80aa0eec1ed40078b323e0c8d386fb0e9a001ca0390ae8e9b16647c1874d24fe1f1c857c24f1e390e2615d83889b93038c6e4809a8fc70ae43f149418cc62502798d0af1e5f3cc4202840107fa3cba857d0af212554f682d92492a7955a61b8956482df05240b74fe582923f92744c6771d11559e1b68584aacb0c4c3475563a6e6058a706ce0d0d45558630090d6a9f30fec82754c584720d32a1cc6910d5141ee33b907aa6cb139c9b25067a872180c865504f8ac2166a7bfc5f706ca0bd49074d4186ca1b54a7c4d3fa976127c2ae47f985b218043fc91cc9a7b07ec8304a3f9a2a060c51f4d37a09e3dfc13d90669a6734cc69b86051a7934ce2ff86011a6534ee69d8d410bfa34fa177c74515525314177555f8fe2056a3f1c4670b321f8aaaed487026a4522aadc5650c0a1672aacd3e7086a03722bac5710aea09d2a36c561239a51b442b55578bd2178caaac2c90c49361636b8d848fe71fcc316488b8c02222a9c7d55509c64e3aaaac97909ce30ba98ad315186626342728c9aa42b022c90a555389ae042c9bf55518c024634a36859c94cf451c533554f872241faaa6c2512a970b2c11d55498da20d8caa3c3312a8b199435455438c024b1aaa0c51f14f94e8e2f793a2aa170dbca85553f86261ffa3e2c561103a207c3ea87bd0f891c3e02083cd0e1e02721dbc1fb0faa1d9c1db85829cef157c3258e770bc954eea9d8810aa7b13b48a1553986e619f4a9c94490d9154ee3c7905aaa7314946d3817d124154de61d83cb18e139ce1868e72aa6b01648fd83dcaa67006c015813aaa63033c0e9552f826e04c4879552d943226440918ae8aa5703bc05655298bfe4cc2587cb0f17e1549e165838eaa4b11ac21d5523820a1832a90c3ff2a3d37de2308df6a123501c22c9090aa3f200c1aa4e81811a3a02a8ec23122a9546e12c8af6a3ef04448fb53c5846a0e349e247798b9e1de41ad55198be21fa2a8bc143115148b6028922caa2b1b4c5dd4d23983e348a8f8c5f5041e47c26cfc37125d12eee3558d9e8c2b18545dd551386c60ce2a88c36328d6015c8a4550f862a04d419a550d862a35daa85c25306b505be353816f0dea203aa84c31522a9541e33e8cb4aa0b0da41068892912b0d8c18a946b112a0eaa968c2d925a24c7c3175503943a048c5764ae39426048c571541ba012506c2768c9aaa03025423880dca9ff1adc35f83aaa83740246524cfd9fb23ee40b38f1a99c7338c2958cfca2d3147c4c34efba2d2265a77bd41b1dee3e740b68efa9def05ac0b48ef6a2d345a44c654fda2361522a7dc6630ce20d422cfc3e70b3d53e617e83aa911715844454b4586162d12a14c679285153d62fe862ca47b48f41c954f18bee164aa75c5fb28a90faea64923704c20fac0c54e4f87020c4c0a484e71c9d539e12c94c8920717c4a70829d0bf6240aa60c66f0cc20d3a6b4c45b037a1ea24b9c2cf01b925ae1b38d6892af255c4b98379070225aa064c103067a0322a5cc363229151c602a8f72a88b187431284730bd1507e26f8bf0a83b09dc171540788064c6a3a0c1df00724c6c10087410e054e8e2b5859290bb03fc42e4d4588e2142c21d43f785924e8a008cd4500220fda9ebc33d044d4e8e2f0827490bb0b0c42e538d87f62ef29a9ce3f04e94d0622b83b108554cb608a93d6954f17845535321809e0f6298dc0e900e1189e2f08626a50b09e430150bd8ae2520a0a8c151250a0622798d31b1e62100c85e531b87f60ffc79e4b85a6422e1427784e913194c06198914925df015c09d4bcf8a3a31f25bbc4ed196d2db62fa82f913552ca65fb837317492c5ea608bcf06e22dc258acb6d18260dc45e34a6d94da2ca41c08b7e94db0de41b98b1494cb53041bc8373162d29564bb8a4b14aa0e045364977a80e294c1b88a6492e7255c4b9897692af255c4b44b1d963a2dda959c9491386048c52142b381160aca39fc18f0e7d1efe07087bea4e7111424585cb0f663b24215495980b20502245c4450915255e4ab8958a41b15c49034b1386e60de458945478a8e108406e51db81f250aa8c7c3fd12f130165ad8baf06e230025d9cbb316be0dc460251818a4631b2899c1331cd52df604a809316f93d3e16c913e9ca7433c89990ca884709642114897811e024c7294423812a023c049809101323d947a784230306225a7fbc5f723012376075843e918b237428d88c48543034c1cb82a09baf3fdc6eb48c7811e024c46344218d5a0354210512d811e024c35b86b905450ace15991da9f4b09f413d8fa49eb302540498f58a2132f0c2f350f9861a4cb2740c45f1d01438e36a8d849cf703540698095012639ea150c08f0126132c1b282f51a9a1adc1504d4d86ca3532840c20d278516162fa85849e67064c28a4e69a5663b122aacba10a3a27b22a7c54f0aaa44b26f3c51f0a4627ba6cdc093012a02a26c4c2a31a7303c48d849ab86d2083414e431186e64d4c82d412186220484193492186e6511482d48fd8cee196432a86750b8e23de12285a291db11cc49548db8cea336a3f5c0f500991f166d9859d03ea088412847c38472171a3c9c5a30b8d1e16239850e8c2f) (ReplayFast.packedGroup 6 0x304034890501ae21e41a6836f16d1030606088fe90e3019c441887109a621f2438c871113d21f643e891a90e314944828dd710e1220e44f8b6925d2220a3e2c0e723e5035e44f80d706760de41ca87c4917b514c7ed48b98da6510a45bc4e711ad22ce03380651ded21de26090308f8b019c6d78fd1098241fa060d3af0b8216ec43b85c5113e019445f8689018222f445988b923da2084379862f05a616cc3e288b6917301a42fd86010bfe22dc90688b89b5f01a40338fe0917f171445f48778b8a21da2c0c56107ce16046d788569fc352547f054438bea50a297bc56125ed1e4e1208792a837178c2f482c9295d4fd628f8b88a67f17f47b1cf630c592be699f8a8695eb00b400f8dc31222224a579caf315ea2be29f5c6b50ab93db69f58f7b01d63db29f5c0e301ca418a9e9c0991e814d5e9c28bfe8a13142423893ea8567040c15946698d36135c87386690ce24aa25afc68116bd3d960458087011a3d92954d0e927a53beea0d8efa87a301141e8525d8d5a19cc25cc4b9096e00c2924d0a50c56419255ac0e3007a2ad2904c52318e137ee01e819d1bf5123622e862b09190ace0dc82b2a3eb03ec1d18306a2d715ac3bf9556a1f31f543f38ec508963aba707c67f1c1d24862b58920a1ab1ca42f2484386d2210a5cbc473288d06569c68b9703293e96049916a901702244054aff897e3e0a57acaff0a5a2bd2675cceb1a2d311e2948527188d3d8e22285cc90d721ac3504d51a19e43548f64af7a2a6354457b4eeb80ca012ca6d4e6f809e0f7a6f3c577086e17aa69dc0810b8d144e21a85128bb319b42ec85149a67148c63a4cb38a4631925c9c95b1696139c5ac4b13897204ea588cfa51e81144e29e851295c754c471149ef97b627bc6024ab5820a06745c94a3f82d2427a516c08b0552487a4bfc0ff0945138625d897d18a213844bf4007a14a403c84f9095000e40c24f3cd331a75277e04580871ec5277687b8eeb06a9273e909918c939725f44d28c4509d633ba490c21129e11e960fa924c8eeb158475e476584d215e49fa44d586e21dd4ab74327864e13541b692a486bb147c504432789aa12ec1b683690a9a2c4c8bb89cb16220dc419387651242379c3bb835d0f4a284c1b88de70eee0d7427f8dd692431d94510868306e22ad473747a586261a0c7e0818315c60c446eb87a511011d964ee8cdf1242375c65984ff14590c9e4e58b1316220dc4189917709aa0db41b489cf13ba0c9c3b291f506ba43e451f49cf93962c4c6cf8b1093972c4c1b489cf06da13544ef89e71396278c5a681831241379e3c4839c956b1ddc1ae81831969272e55a851d139535de047829a997f0e4c16092089967060c6594be986e62da61ce92492489273e1b289cf02ae1a6c5b4867109ad2e56a7b8a20939f13544e7929695f72664510812315e1273e1b4836d16262c445f48afb29d2273c2928b9495f72c44589836906da0d9426a8be90d722bec29289f095f743e465f89d093bb2bec28e89dc997f0dcc28e8afb289245425f4c6b91c8d2f9e016801d0281046e337866d02b2046a4a0c69b1281118600a801f00ca11825b4cd7726ae4552589c36506da13544f9c9f30a3a148c5f3477f8c361dfa4a0c4d729f60b2c4a04b1189aa0db42aa49df962214744ef49e796d214744f34461828205ea0d4c0890a0e11840d44adb8406083c01849f5a0de25624c5cae3131525464fa956b12a127d60918abe93e352ec0e949eb8a3a32ca4ebd2a91425273e1b686bd0d661ae435f94bb1e71135626a836d0faf1c5c297853b09a5135626a836506da0da43eb8a35139e148450689ed2a7227ca3ebc36906da2b6c1b689f113ae1a6c1b284d506da28d45fa8cbf169e2c4ca2585251b4e05f43eb49d7aae255cc4eb836506da2fa24ebc9d706da0da456e49d786da275c29089ea93af12c44eb85110a4a27d45cad449220527d61b689f19bce2e524f7c3731715275e0be95750a4a55ccab8836506da0da44eb85210a4627c44f78bf493e30da457249efa4ba2e524ebc9f113ae27bc4fa925da2064974a2149f18a3e27c44e889eb8a3e54e44f5557586da14bc760557389aa0db4506557186da28d2ab7c37106b913561b6956f0d2612c438b853b09a955be1b6924a9c5b434c716556d97f218145fd47a588d21e92a25ccc128962d3aab5c9ed024625b226ac52f09a9556e122917d0535549e17582f70a8d5466394823b059a515269fc53b246234fa58ac1930e2d29b65368b14a97f0e2c38b544386e6510aa59c6650cba19ac3389352a9530e049274b5f8d0619f45af4d15983e3452384c0fd0e110e260de8388a9471a14aad53d7856e4f5a5e5c46b1795527607194a8a08700ac82151a986ce46a287bc45f21ed4d062229340a8731b44a1c54938d5654629c6c4592719468e1a495268e2b468c38a545d8d56524aa2dc0e1294516ae17e85aaa83b00d4a5f541982ee1f627e7c4731f9d4fbe0b4945ca7c712f4a2d46878d3e1a1a624c5f518914f66043949c8c3f1a6c30f46cba2421b2a9e8c31d27b14e061b29418a4f717b49e851418d0249ea821c01927c525c600c89709da319e48214c4d8d5a3b4238cc5ed0e311a1e33e868698930d949f74c41a71e4e02295cc41189a14ac62447a58f4a4fc2687c0ef1a1d243e077890ea15f015c8a04f838366))) (q (ReplayFast.packedGroup 6 0x28ae59f852313c5282e6418a0b0a3628aa641c5230a3a320a904c21527851b1e33e86c6943b482450e549f86f23692659c4e319662842a4ac4e31939521e1eb908aa8e30e44536907ea8cb09647294e4f931e32747278ba4a8bf13bc4c74a9786da41ea542ca85152d514e0a991f7047e05eaa26d3b90275512e25a9360a88f1b5c8724cb9a9ca32e265eccbd09da2652a21c217040e00c2a20c525293d508e1c6834ca8430444673421b8bee086aa0fc0cf01b61282a0bc4e9197950461b58d8aa81714742918c7ea7eb148c4e653e78932124c68553d18132370a9e4c6770d5615ac9e453cf9336428a9e6cb9f09be2e8a660ccc109be329a9d7d41f17e94d8634d941086bb0d7465c525b8a224a92906d20d1939285e92d8a16a69f327c27389909433460450c4cfb80b20f7a1aec52106b933ae6758cfaa68f3bcc1a65343a456008299ec1f10bcd4ce618a8350a65b4b541a9531f9db607ec95952eba69e32da2bac2c70ae94b5618a815d02160cca954c49301b94a7e4a984e715c14986653925d89ce2662924ccbd0a3e31c291ac1d101b9489629e80dc944f14ec9304a07944e146c503520d89ce263a8fbc31d281536ee9268dbb24c547ce1b9915e9dbf4f449f44dd78426543a6dbc8ef28d5310e8f6929f26bd30ce2598dec97c3492484f49ff9852148c4ff4bdf91ba18b25eec2d326bd220661e8147909a4bc40e481468f9f10dc2f144d58a5614a42968c42828f2cdc34189ef187e2e2c0a384d525ce2f846db86a526861494294880717ba2f7c3bb8edf1b4d13566199343185e375c292852909aa4894618431184a617d41b69234828f2e2c59b8c3f0336070c5ed89791bae393c2a683130d063084188888109aa146c23487cf028d478e2ff917f84b246428a6d35b04f254a289ec2f52916317288fc60325d543ce0e481c1170920ce2ff8832967b1a8c9228683167938fe1eb83c4984b186430d80dc93ef38fc139482f905e27da5c4c5050ba127ee455829a93ef27ec28d89f69673157c7b449e193c2147459c49fd93fa148c2908c2493fb27f428f89f693d327a42918b88a1d70bac17b80dc940330ac2918a00a10f03440e94f7982fe17aa7bbd0eb1ef211242228f769ef3421c2288f78a1d73dec84d844d2111436e8ac81b0971f4fd45c750cb97b2147c5f04ad395a6147c56750bb82c605ea857d48f25a940fe16c8e0ca0334fdc96a4fd78cda168a7d2d533066d0606180818081e303c40564f7383ea36ca00ac0151f4919a600a86689ed3005492e44b9802a12e27a1c01525513cd600a90ae95b7005456d4ee7802a549a760c0152ab11c2600a87089d670054aae40c5802a0312755c0152a01397e00a91f69c2b00548794ded802a4d1a6f4c0152a5d185600a86149bbf00548f14dd9802a51c26bec0152279217600a885c92e700544b94127802a049a598c0151661359e00a8d668a8f00542a344d9802a13620c0c0150301357600a942285db005417642fb802a0bea68ec01528bd305e00a948697330054a1049cb802a4f9a4bfc0151ee524fe00a8f68843b005410e4911802a4f3247fc015182d23be00a933c91cf005475548e1802a3aca467c0151af922de00a8dde916700546f448ab802a347243fc0151ab9097600a825c90f30054488486d802a2e62433c01521d5037600a80dc90bf005486d4031802a00c23efc7e70fbd21364fc8523184121260fa8e56908309643bc483f86e20e7241ec571282d20e612985e4906b015449f48338de65374317482f8a46147461148299842146c61848278fea4c32412c0150972519401844e183ba37620bfc01502fd118600a9360832b0054102933d0aee49720b7ceff263e4c3206cc4e11395035e12994ea819b17c436040c1898e065204cc015026e4f3a034ce5f0d41019e085815c80cb4cb40ae4015a2fe171400a402387fe40fa00fc56520310056060801f002a072479a401f8046030418180d900ca007c4bf90bb1e6222aa00fc461002b035c00a8825289a035c0338015104a385429d8834802b035c00f8015027622ca033c015003e035c0b781391166026406b816f019a510445b80c100d2019c1a6836f00460c0c06b88390d32168c2fd911e819b20cc3408829116e209c18588672299026600a801f01ae05bc09c80cd0046030417a80a7107e217c426886d024602647a0416f804603041b1816f04960ce22d2cded1e85026604c88ce82df035c00f801502750506273816e81af03040e788788047035c011814122fd11860e480c08283030406c80cd0b86072425040d78b4a005400f814100ce019423080d68b4b030403380650b4a07240e7883d01af3bdc06b45a5804623fc032806904a207d410a85a50b6a210441786a1100e1f5443f482f91c213b44178ec1109121fe4738db311dd169606083630cf23b9c2d2421b84360a92420c67b1fae210243ccec110f12106341867f0b6a21fa011d17f00ca210420c8023002a0f7a420c5bd22fd20f6060801f002a07240e7813a907320fc41e884123aa20e2760c1c1018122de45b882e9b5f05f4ab7491b8bfa4c32482c45907dd235e29d8ec0917f19dc2fb90f4913f111c366488386e24ce4865487d8cfe17f4706487990922382438c36d0bee47e2416c0b500dd035e41685231049030606b80c1275e21c206bc067113e) (q (ReplayFast.packedGroup 6 0x33ea419d2451066203247dc3cb1301000e2d480029177322450e4837a8262312001c5af0005097e9c8945f09de158c12f436187962e42001c83706c245cc0018a1c86c3000c41b8699062a08e41a9836106c651ac96a897111f622ea1b0c837062a1a6411c834f06a60dbc0018679247a0d840ae8edf0216157c6bf81f5274233dc95a8eef18210d862da8360906f000c9bd86a3100e1ddc5478b568453011c11441a189de2652001c5b503421a6418a8239069e0dbc001917322aa20dc4928a21232a50d2492c69f039e46fa41bc69904720c541a78837116b034c1c94837862a1a6411c834f23ee375c70a87730b450a0e1418c3e8007068418a869904720d3c1a9836f0b6a19e44b189e506c651aca8892d512e24fe441b915f232a20642fd899f22b222d404a892509fa000a45ad51104721a6441dce150b4520dea3581f5062a1a6411c834f06a60d8c96a867d06de22ec45a84ef10764ccc41b48bba8d60814a8894b91cbe286a45ac8bb266622d250dd511062a1a6411c834f1c2a3adca5b920493cb258c18a869904720d3c1a9836f0cf248f41b08065291e0574336855f0ae6042c4fb83931afe4e3c06d81f52286465440c88070a4a1f542888f050b06000c27e8d0286c30c5434c8239069e48f4933829907260d84069895c92c70c5434c823906a619e44b1836328d6544496a8971252e267e3568e4b096237b24b7c4ef1331258e18a869904720d3c1a9923d06de19e493382990726034c1b081f512ba01942af938f12323bbc609495d862a1a6411c83530cf2056498588ee86c335fca158250834316d434f8881143606841b0894b839e21260e0924a86c30d8460d84e3196a2d2a1b0cb5f06c20a0c35088070faa073c958924b19b210fe42493c286c32ab4141c4e3194d068650d85b512c62d7c34f888112961a84402876f03420d841b186d703920a0c5b589e486c32d7c4a586a110221e3c21f8a51129610fcaae41a192962ab466c8b5b06c62d7c35088070eee1d6452e81a085074654886935a83431b5c67889b715422f1c0a4831304b239341b0836f03920eac51b82d303420a0a4a5c4e309de269c4b7895d1296267c4d08313070209642ff85630ef1258e50d85b512fa2d7c35088050ede201c3f38b1912c60e645968b5516a24d6ca94926d04f2293a596cb2d16d74e6c4c94b2d97be393a58ccaad06c64ac466c8b5b14bb2d7c9368ca7133207d49b292bb0671258e5af86a110221e3c40290d3087e29745b58963165a54f458c4a5d94ba302c60194a9170529769008c8f27be297250dcb89195e286a60dcc1b16aa10fe8a188070fce19f48ca85ff26b629b452a933105b649b416c8259087d32be0e78caf0cfa32d45a88b0d149e2d54592837323c532d633e8cb517f62a348da93de996b19f42ff8cb527322dec53493bd22fd32d653690d6995f2ebc66c8a9316b609647a781cf1801286e5c485b50d3e220495692fb06c632d48a181c9100e1f543f38a1b13ca293c5a8914d1cad286e8a188070eee072436b839927762f7c5d48a1b246e14740be8717195d4eeea3b85ff198932d65ad86830d42201c3bb87e7199633645d78a93062609642e88361083614142128cb4a5f72ab48a188110f1e4bec99b8a519632559452852fb955a306e8a1880725f65572556cb5b0d061a84403881125f61e3c55693df18354cdea978a4ea5f71ddcaac52ad89de4e4ca2f939112b625b44cc82590d060e0499b4b898cf22e24925836b1b5a19ac0e0869f2ad52e2634b924b171221eca72802f25f52e26925836b0b6a1a7c5c286790db253745c44bc18426016419c4bb7969a14744f14b89a7764ab454286830d42201c40887770fce1e3c5db8c8b17123bfc5bd4bb797ee394c5e08519176d55ae36c9322aacb2cb4931c2d924c54f7e16c839b26be4f7aaaecba924022feaaacd4e71aa23e92a9cc373232954be59292cb16b55376356932297130c4c485825906c22e245f954c794d2296c541956912914eee5428c8b04b22e8428c8ba297bf1a0c350880d0de6201c3f3926d0ac646542ff935b298e0e045ef539b975232841c09564991b17fc9864c89945650d491c939b1441118648884608ea34eec6d24745991a32222b4c11f04510ade6a88cca84531dbc0a4868f0686077c15b82290e8a1b7c2b484ab0ea14beea6d91271af6084ca6e4d518bfe3542105c20b190532ee97d8cbaa9cf33645d78c0112162a4a60bc98109ce3192352c991061623c4341934f241644743528043100e20143b7805f193e047c0a4868f0686077c15b82290e8a1b7c2b484ab0ffd118660b802b08c13356292925e951f335466e8a8f29ce2eaaa93c6051aa1544e29d8cfeaa1f47fc66e4bcf842604d4a894a07940e148c5e74fa59f4a3002a80c4b10a76497a9d0d3a1194553de5a784ed12b5275e4eb852329d7147463354359436148c63751f19fa205ac7894ceb85564122670cce119d546ee1b680a523e12c5e00d8203286929965328b1699c72d446628a8912162fda294cce30a5246ea5bbcb77131d050e08c8143066525ae2f9867712d54c269848ae4a6934d245a754e5a976084c1028d3299ff12c49d68cfea9bb397caa954db8ce20c649bf54bb86d6098c19c8137122134ce1b5809912220cca510cd3314413e965348b7b29ce2fea641c3171f49) (ReplayFast.packedGroup 6 0x4cfc66944c38d062fdc5fc85630d42201c40687d50fce1bcc7628be526fa2f6c2e1933f17f912be341811f0d42201c40887670f1e12bc26185691d46332a2b4c6830d4220143b788070fce1ddc3b387d509763b1472b85031486242c55f4503a4aa1402261cbf714d2495456444af8d061a844038767023e12bc261850315ce44d476d8c6b0a3e4a4c65b9513084a1a5c20d8ccb1466330a281c4bb0d061a8440387d51cae3b1413b88050ede1f9c3bb8767028214060238d530ac61a0c185913503f2118c02f83b3020e1ba4373919f0e9e140428193690ba255bc15a9264898712bca3883f90d061a84402876f100e1f9c3b387d50976158c6a98ec51cae130c2e18aed1aa22bc2261c0470d060c2c89a81f908c6017c08386ec895f1a0c35088070faa2fdc5f2937d17b6170c5fe8bdf180108a617c85f51c9d047e08f8b55023e1a9c402876f17f6264c6509569175104963028b5a823f049408f82290b5216e459b8b4b16a64b845ab434395662d4419bd4d7149d08a608f81250d4e201c3ea8b3716a2088e9be8b3e824b25d4867880d0de6201c3f387d50452000c19b81252032088a19bc5b9068625d486788070eee047c19b8ce317490cde34183371cd10d0e1148003023e0da410685f505f22db415282531ece1c941a188b924950d0e1b485f5054a3d9c39290cf100e1f9c7828cb90aca173c3029004845308a486788070eee0d0caac84ae8687047c11484af219e20343db8683068616a41088ded0d4a2ba2257c9952032328a1a1c2290d3e047c55b85c68453047c4ba90cf100a1dbc40687b7100e1f9c34186290b5e16e41a1926d0ac639a46a98047045204f47dd952d13a2181c18581f929ae118c98f805f0766041c17c86e920ca475c171922f0f8a3df47b38f1c84531a0c1a18e6904520cda1a1c98f2032327219bd0cf100a1dbc40387770d3e2204a63890b06c108a61eb908b1d163a34805836d25e22c047ed885b264905065818ad0823f047c5a58681023e170c5ab81410b7a2d420a0c6a7100e1f9c7348b3f08964da42ff8b5a823f05044c48975219e201c3ea87e7101a1bcc0a0811f0006170c092cca3193e159448d8e0f10fa2a0c12982d3135631942fb933f1d8a327208fc141219e201c3b38ae124a644d4092811f045216f464e422991b2235434185631cd207e423183b30026319428d84ae828325d4867880d0de6201c3f387d50986000c0a085c3044726444ca85651236383c43e894904a60b4c4d589810bee4cfc762898e828325d4261800307f2170c2de90cf101a1bcc402876f2ad208a4111814084530da452d8bab12362e9a0a0d0cf100a1dbcab48ba70d06410c7968cc7061249b40fa8337023a0502111d0cf100a1dbc3418651095a017c11188f1198649b41148e6884471a0c0a490cf100a1dbc3288343095612b440786f52086088c47c8cc71bf649b401c87c51825130e2da8975219e20343db88070fce1d9c34183f90b8615a44c8899512a6159430385fd1d5e21f41859253226a118c2ce859b05ba077c02184ad0986302c1bb8e4c8ad3433c402876f0d062f5c82188f10ad22ba2821c149219e20143b79569101e1bd440686f30f6e1a0c2b286071236383c2fe94f50b3a088c9328753028205c4552803726352f5e0a48aed17ae33724bacb2517e225d480cc16126c93c1633c94109d0317f475784470c59228e45185230a3a31da451d4cb1445181e2b28607114515a64038767100a494c2b491349c9f0a741528729291537ee777833d02e137b62b28e0f0bfa21f4129859d05a60a6c110948a9a3b17f4a7c94f484e3036c138404181c201020a3c69f028d2bd61b58af499ef03946fd448d81d612323e3c0e10f8d33c616091f4996b1b446a6460981fa1822657c02d2085323e2fe94789913018c99d40c980c2032260dc45724e5304e02e943a8c3f00b430f4c0b80c63a02601c31526012a9e23a8aa684e3035468e4041808209c229ac1b70a692e262019090970700eca904b458d062d125b5c16d2a452cb69a78cd0963303bca6847cd85721f32306c16d0c192ab62f893a68d172ab4548401f8d16007a10ec21d29752ade001869f0b5e16a44408ab70b2a2c645968cc7056e2fda596c6830d4e201c3f387d5100a395c6a9937d223a26042b48c64963333141eb908b02c2216c7ed4ab78d4e201c3ea8aeb156e2c0e9be8ad896034aec80c456980861dbc185805f0ad1274609e8fbb13a2254c5598ae1033e4d949fb8ff8959711fc866442d885a3c7255bcb03156e2c046a88aca955b29c42748a86942b285426f8a10951f01645ea4a51a576057c18c8d7a946f083451b8bd490b325d42778bda89cf25b42738b9e846f08dc1758250800716bc00188592102294452ec1cf24952946001950510b2420445d485b8796216c59f4963879631ba42dc9810292319242cc0032a0a1a7c2da888112c6083442182f5146e216c2da83690b520f5c42c8bd4946f0144025955b04a1286e15282a313cb0bac13a499f8cca536a42ccdab0cde19c442185b5041a539409b899f10b1258e34f85b5000616a41eb8dab0cde19c442185af2a0a220410688bb106e539409b899f10b20bac4b1499f8b6a16bcaad8247078a03cc79848599b5608341288f670106216406794b292c719bc3328671078a474c2d149259026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c65b44ada612004c995425fa496137c21f811f095a482412f44ad823e066c21f8165095a16e49248d512009137e925811f21024c2408483270a0616e41e481f50bee137a256d309095a538a242c5f7064e19dc35686c10b6e1b62084c11f090a070c08485b9117513f641784e3114512162b484850d0613f435188070eee2be448593cc821315a4242810909fa047c41f81c310eb1a0c35188070eee21d429188b994fa242c5c848759386242c4f6483f8d064bac2b190e103ea4f0c92545698ad220fc45d487397564c3c5d745698212047c8408222890b121408484fd000615a2242c7c509091e661b5924a890b492c3cc848502111e6608484fd023e21cc925825f84be1e62439d24b107f047c840810889572e2c2718b9e82130424255437599662132084c10906ea047c0e1883e90b7328c2718c3a907f1a7c2de91be82130424255c4ab11751cfe208855c82131f14084470d8d061a8c408878f1dfd042692584ab06ea15f427e811f02ca066c3869309249204242d48cb88e1b4c241b683750bee12ac1e481f509bf16a49248cb909be48cc57b41098d061a8c40686f312360422280c0e900dd137e65c887d249104260848a5a895716e41ba44638a3e2e42084c3c90d061a8c4038767226a010c18588050ede1ddca3283712ade394c1a0810903c2080439f812a86eb047c1ba84632502070c57084df15c9118e0b2801325d6070c50b4429a92a30d21bac4fd023e1c34940812182ca285c34186a3100e1d9c89a83c9008620143b7830b00be20443c787e70eee158c7348d53095a4cbc0fc84630a46048428e8501095620fc77786e306ea1d4c3d69265266210a42e8470d8e1a1f160e1811e8e1b140c56e850309fa047c0b28a31248612b2281d4e3033613f408f8165261212b6341926d1cd2011c35188070fce354c2b188050ede1ddc3b3830b226a07e4231805f0a0612ac256870c8f332e94a328a888e9f032c06983068ddb17fc48f422386d217d4421820d05f236ac09a82a5044646c227ed239023e070c21f44af87024652242d209023d10fe9ff8bf484bf1a0c35088070faa10fa08fc11f04be2d521e6c37925d1097e08f8bfb1b3e2ea208fc25f023e1a7c2428b93164a53dc5db853b09622d6c92f83cd16a5121608f825f0d3e2c945c994f716b60f345a986972a264a9a1e6d245100a434c40387e70c0a494494390d7083613f42128c0885ff0b649d040138d061a8c4038767226a0f2402188050ede0c2c02f87e70ac6354c70c81f905fe1ffc09085230a3a0ecc37380130e9e1e6427183cc84bf1a0c24286a3100a434c257825f0b721bb212fc6830d46201c3ea811f0f8a097c0a347c5895e121434186a3100a434c2e186ed9332527c4ca44af8d06121408f8d9f09de1a8c40290d30d3e22045d7837923da36943028bab0b5a2e9a242c69f023e4e7c42c84850b7a2fda242c6830d46201c600856316f64ef4a9f8e6522ae129c66a956c85ff010c35188070fce158c6a98e1903f21ffc08383b3090a378215bc6ad1171088e2fa80cf05fe52cc14e41258b5208442fb85bd1c9d047e15b8b55056e28ac15b811f000604941119367100e203440287e70de6434c25787c50dda21cca8d82d910b521ce5298a5523291f163e28b1a895f292c5978b2b095e2c1a111c125023e000c15b82228f8b2dbc5ba83732431088e13b9367101a1bcc40290d304462d5c5a98b0d27622d6a111c87310ea2cbc3748b32824b16e415b811f0f8a088c0018a4f16a62d4458686a704b2201c3f381252661088e369867920160be42fa86ad07224f8208fc2b7023e088c99b8b568ddb29246468b1e86873bfc4bb42238b720adc1a1811f856e047c19386a7101a1edc3768223042217dc2d485bd1c9e0b4c5ab92df1bda216e9ad8b708447047c15b86ed16a21a9c40387d516ae216c111814690b72d6c2ff85b50b351f1615b93488ddb1a9c40387d5064e16e437681f51cae2d42374c5ff26b6465496693450c590ade37482b728691ba634182b70d42201c37487c5023e201486987771976384c38b951302fa1a5cab78bd317a21cb45e447c58b720adc3e2885b0dd2331400186830d4220443c788070eee1f545468ccd1752220c6d9485b8f8a1a0c15b86a110221e3c40387770ece2bac185832517f62a344418ba88f8b1ba408f83270bea1a0c15b86a110221e3c40387770f8a0834a6f8ba88f8b047c1938683056e1a84403876715d6494c0fa86ed8b5e08a2374c2b717f515a650c95271441130ea818994856f130c2b482b70dd216a434186a1101a1bcc3768d511526246c66946ed99ba549c66746e989861a0c2b486a110221e3c40687b7056e047c10885f70b520c9c2de8e4f05a61a0c9af8cd31bda3372352ca6917fa2fe4a8d8b7a8ca3120ca7a459b8c3a4292261c4c30d0615a4350880d0f6e0adc10885a90b7a2ff46f68bf88ad316e415b44af84b22bda114c5c304510ade2578003056e130c86788070eee15a4a9394e68ad32a2c4858ba689871a0c35088070eee3e9215bc4af0006130c15b85690b36330ca938cca8b37433c40686f30f6e201c3ea83690d0639a49be8c6d1a3a31c417c85f5286e181463a4569986e549c61f42b7895e000c26185690b860adc6634569a19e203437988070fce000c34185631cd2170ca878d5118ea) (q (ReplayFast.packedGroup 6 0x7c1b1884114a651ac64188a314664e8c2e34a53842a0f5c38f884c941315145044a4ba06205ac7e6471f8e3e20fa1cbc39729fd28062f88c5c9083297400f85710d5621042d485b318820f5c41f8a009493297400f83630606092ca3588a3224e4e8c332866f149255242e34a4990f616cc4408f31048a266251bc3d7235d28ce36885b3129128c69d1897f015128be36a8bba9453127c2378ddf01aa3de2511ca9525310306331802d02c615dc1e284370866444445b80c0919b42544668f1c943f40ac201902e9403051c5004a0fa88a1792504c4d5214527ae164826c857317942f3809502fd007e1b182b9003e26ae88c8338803f0d8c4f582b9190651ac00f86d5060616bc4a4488f80b2513231acf07203e100c80e42b993d61fac4f5801f041a1704620872514121b5431483630cf226ac1d5912b0c7e16e410982410286223c31a952b141e3bdc15c4a0f87ae0dbc620839902760444798888106760e3450781d11b1a14947558f77187e20646154a0fa236152428884d51e7d223e00f89eb18821c94871463f8c7e43d44474a098606007a4f5c36313d609340bc833893d7007c36a8363060616bc4f5946b140b449c18b894893d7073c4fe801f179e072c10680a7048217040e791bf0b720c0c4f583d71e610ae6181862907320ae24f5c165073218a431c82b893a346fc8d74991a0063d7413e90208047008c4c8401f803e50d210dc5f70435007e1b1867914ba007c1269127067219ac332866f009651324e0c02d003a04ea105cbd50671007e00f869f14ba31041b189c10416000c10a8d9128d2457443d8bd50ce201646ca86b712920bc4180924b01ba48c49b384ad901a1edc25649c5819e0752060d0451fb6428c7be9095213e030484549c381ce0aac16f8761154a473ca1749c18d3e000c2e3401f8732007a4d5c36314a20c5445d49a58d320d3a4ccc85d0b4526561b183150d324cb210dc339026a19e410d829d2362033c9a9484186c619e4420499193223c3a295c2cf072d135626a852b188e314a3d5c7ab1cad264678583fb1e19008e0118409080640f2011c023208125ee01b80351e8125de62d89aa929355341d5487590ea0d8c33c80a702762f5418c81112262092c33988b98e2a0eaa275c5ff0fe5137645c84eb09ba269245cc9b109ca33ba2e5d0a12136172c82546918d223c6c2008f168d2310148b144f183be0bbc761442d89363cc20a4c66f0789007e278842d0dae007c6208dc12a9229443548691274a1874126814918b23f7c84c8f21098205ac4bd4149a38a25dc790401f803e05242cd4841a972300c34c93b882930d8c0a483150d3208e4996414994a23f6c4cb8ca502922d6241fc8b92115007e2d9801f132a20fc528861d18b63f7c4bc8b37029230ba00fc99510ea16cc41f8a511292264400f8b4b194e2e7c1c083131081007e0a4801e932318744e0919b1fbd25264cc895b12da0e041898948908316cc43a8c9f10822a0a3efcba504b22a2200fcb53161a293c00f87df2a3525262d9887513222524420c5650bfa21024cac83f194633744ca8a5116ae05242d989c18c3a47147ef442d9382283498a83630da21aa4aa386650d220ccc30e842d18b642924e0ccdb262a0d8c36886a92a8e199434883330c3a10b485289ab98b2318a278c1cf09e1264e12c8a90931f27ac50f44f189e228324c4c47d192913c61b191452872199430e833302f213c468c90a51e4227f44bbc405213113c61b186d12a924514332833328721874278897718b604d41b181cb041a092c0539541075644ac69b4977890625d426e8c9f0bfa126c85049758936427a278c3632a924514332833302f204d461d816509e2072c106824b0482029c15c44f189ba328a15cd0a51e3a41948188f7d0572039c2788ce492371524485c0db072d235607e84a091770cc41998057220912d634b94db09ae0cc419984b525dd166e4f3859a91733c741ff909491472a3c19c487586c60bd451b884290e7315c62f442d80ae04ec01690950b7609341ee842c907f0d8ca3594b9062a1a54601810b26b11f16a0b8c3a8ca344bc277882e8ad31ab483d451da4fa1a8a256c82f095a1f14328883f0ad249c428e8a0e907f31dc28e8a048f8b146c2918a2f144649c45144651a81628222dbc651003e31e22b4cc87184649c463f4503a9d6280a274d2831385137e26f85231389137e4e0851d14fd12b634095070a3a532a242cdd11c2a2cc2193c67f0cfa334a12fd25128824a1a08fcb4b09c62cda009c11f0026097c0e18a2a856f07d43b6425f80264d22090c3812319004e09080132869048608f81c3002632ea084c093011e0a8a009c25f023e004c0e18875064d004e00983270212048412f40138b720adc45d811f2102004a15bc01304be0adc36985f50d060c9c35188110f1e201486992972852310c1c8934282431a0c351880521a6201c3bb8121079a4a5a090c7171b5e21ca009c32704be047c0e18165142e4a040098120864f48e43e2825f84be1a0c21f86a3100e1ddc1938a8712162e8a193c6830d46201c3bb851f1171097e925811f2102047c084825f02ca10fc25684df0bee1a0c35188110f1e201c3bb83270d3e2b9463483c90a3607d465494df090a4f7226fc11f02ca097c08484ad0d3e13a428f8c21090a4a32256c4ad2612) (ReplayFast.packedGroup 6 0x39ec6db928d1bce2ed4412483184824d1a12ac01f0c7e081404c89310b6a0dbc34d85c5042a0cb433c8933135e20c4336857b10263adc29288a908f224dc4d88cdb19a2337c4f38254936332f4a768fdd200924de9838819200922a61268418906326bc31f8931003e081410980990b6a24cc1b785c5065a08540fa86791e8622a44188cdb19a2337c4a1893b0d0a4cca418ccbd29da2ddc41889c9126d22a600f8205042616d449985c5065a08540fa88a8935f18fc498801f040a084c04c924b026216d4499832d0cf226b4484483189da20c2484ce7b1e8522a61b783630cf231347a18e7b074a22a464292b712124b924d6c17f08424a32499c6ab0c3a092c059493181321a6c31f832d04820d3a497c5770572444c3124909a32a322a457c9b1135e26cc8ea89ac915324c449b892f121224ca04cc01f0b86026431f820d09960814109928d09720e2c4e546c58aee17aa1cbc577072d026631f8213041a132c1028e5f2496026400f8131146e08540fa928d02b622bc2e2937f09a619ec29288a913ce334466f86c5103a1f546d98cc8915f492c946863f0426083426582051cbe026451b821503ea269c45788a9886e0e2c45443978bc617a41648396946f16d400f49cba5c614424dcc8792145269e5bb927529d9182e21a860a930b26144e54529a4da36cc4dc45278a5234342938cf2917314a468d463f803e170c31f4879983e348c68a852719f118fe00f91270cca171431f8efb28d621ec33c8363067219ac337831710f23bac03d807f0ce216d412390231eea0f1494684370c3a001a43cc01f0b86007c89385c528d60c5c3388363067221e412885b52a961ca44d3823b29fe0a7406d81a50356267c77d85491eb6144454248afa6ce201c40287e721a6401465d825f197122562a293ce90f3007c92591270c7e51ac1b1833910f60c6418b94bb026e171477d82f105ea16d411d83010cde19c444a861d10f20f14208800690f30eec43c489584da19bc338887912fe17ac6da93aa90f319bc33884191bbe0f1231fd46b133e449a251c4310881007e251801f06c607440e7804d809a020c025833889bb0a6c15285f126a5128e92581c1003e0d8c060401f8c7e072443c863f297251ac00f824b0d5e0d8c0d588b8803f128c2dc8879003e1a6c18a95110cf22ee426e80cb01aa127479888ae89bb18fc43c8315003e1a6c33c94b929ca12cc78081a50a2a4a32251c8792a0a21e4a348879003e0c54a88867909ba1a6c5dc80cb01aa128c4d144dd90f2544418a801f0d3618fc33c94b902625394874857714fa1b4426e889490f318fc0e4863f10f219ac1b1833306621abc0d5824b117121e643d88790c7e420451b8878843352ec10482191a6528de31f801f29ca36ac01684b30cca4dfa43cc01f0c7e21e40e0899f22b921e643c85c110f222041b1863f038219e45c28643146d21e631f836314e60ccc09b81310662132c00f867914fa1a4c6d48879096619cc2bb85f894fb19e42e38c3329c929ce31f81c106321994338937f003d294e1e58a7c9493272c9464a33879631a231fc3630c7e19ac52983308c7f18fc00f924b06c6073ca258c028c7f0d8c92581cf146619e431f924b003e45dc3488880946728cc106924b003e0d8c0e788cd14920ccc338866509ad292692584cb1466015c1b181cf119a007c8bb8215040a397c73385c694670d8c19c91270cca19c44d5801e940b0d8c50249d19fb241f419e902e93571b9426b49a7938a08ea41dc6971075268622689dc9293507438191d705ce52746f848cd8dca50940ad47419dea3cf479d8f370892277232fc8cd1f3111069a5802d088116362c689a107fe1024858458da1523c8c20190a68b171aac2b891bd186600c223ecf472aad08769c98a9081831fac4d5401f843a030400f8363067207043f5421da23203061b1821d0da25524354865f018216346d440c1843a1b44354865f2a92269c12583630cca0ccc00f86790756515c0d581c51b8221ec43c820d0392070498a83d7093603042fc421d803e07040e480d906c608744d3867909360f5c2c5858f067216a43a092f10e4a066c31a847d1e7a1c441d48f9926f225223a0c21d06c6007c0e0946b20de057c19c92f30392269c24d80d90e4a066c1cc867906421c441d48ff704a208ec39482a71eb61d045418a7326ca29323a0c63512921d043ee88cd1de925267889073080641c23a0cf3d2272416210eca3306c6519c519801f1fc6132c10e856d0e821adc10a85928e8328cc00f8fe30996087400e802f149207248df857d06c6274410a85a9274636544a482731b7e091478e909f201e41347be903104fa1d024e8c01f149207244e84a83988a2cec2408fe49493007c0e489a7093528ce00f81c9134e126c00f81c10b8e21cc50fcf31110112066308c2b090231424d3c5b907ae0d8c00f81c103924c5439286790c86007c0e489a39e624bc24d0cf2507f63c9a4cac9a7134646544d043979c460e5c2f449838b420942466c40d08063e32348c691119911f623e89af08fe260a4c2c43101b912b625686a092ef287c78448738472265226ec5f928ad036626e80d8908325dc439447d88fa120c4c244dd92fa137200fc84106c628cc19c8679224e19bc025801f0d56199452e944c94670934420c01f06c619e45178a4914ba))) (q (ReplayFast.packedGroup 6 0x184631c84dd849a1632216c42d110112d6a1485f10b6a18720a1c03f012a53941dd84731dc6026433c84b504c613740a186110b8216cc68086248c231a7443986930c2216d424d473b961e2eca0a1c6791dc600fc04a94e5096a02640a1873a90e722a44408863849a3cc239dc2370d27004c98344dd803a00bc04a8ef91ed246ca0a1c3c10776050c34986ab0d5a110225ac4dd0969149ea0f85b50c49137601f809529ca16d42e182370c3912d601f809529ca1994a6d83bb01324c5417c8461848618e424d42f9872221ca121c0c11e6108de21b928c844733748cd8cd88437149c45c41ff943249d491d41438d264d72028c437078900fe02889b5013212d46d5820d108619c4337803f0b7216a42fb88631fc626f423083bb04a607fcaab814301a216fc15282d3247228ac89f855483ff26d410685f7137a36ac18b86650cd619c44f2821a8287050c6ba403f896a083401f88af249500fe25a8dab062e0834028803f05f2088c2fa8b6d054a099c2d78439262100fe9258099137616d425a805101320e441eb8881126e225c00982a30b8e36ac18b86650cd619c4421820d136a059433c83210b2a07fc01f901083ff07fc4df84dc83ff05e411b403f84ee0bac69c82751f02414401f81e103fe1cec39e91a70dfa02e4672903704863c8a44bc099096a08344218dab0be2225c2e385f1110224dc1eb839111ee0a944dfc439245a163247bc66f0cca23dc17b8c24937b362414e49b9807201cc37e873d03fe37cc0f0903b0e524152151c2a31991050eaab84750286145a25ac9b90b8226e492580990cf212d491d49b980a202644da8679137216ec10a8339066204bc338866b0cca19bc18b820b122126e69258099137226ee50e9239126e28845158a190c0214a49cc81f5115e48ea4dcc0990b6648ec91c893725d228aa4dbcc05277a0dcc1bc8b0c936b084c71849ad805a00a43ef496d805a1f7e21b84e589723cca240d0ab20a6335c3ef82a3879631ca124d0c50901082e9d185ef12fe506a028c4e50b8a02641248dab041a210c1058051135a48ec00985f105460a944cf825305a625b49cf8b93227e139a4b6c95b247248044b649ad89ca1714124820d1086082c03d8dab01320e444cf92bb126e26ca25ad5150025092604c89112496092433c95148493026427289ad042a09244ab81f50b6a14a217fc9bd137626fc4da4249935a02641c884b5126e08544b880991366092491d907f20ba1f2c17f939e92e325c40af4965a73e2e4c1bc9260896b26b410a81f50132259425a89b10a51246e30e891a936747c483f49b194da2c7493a8a64935b02642728c83041601ec11dd53121f609442da823a932b272c9524969a4822dda4b2c8bb12e2267c0af451999c2341c28c8d1689cb13940268077049a082a4afc97102b5228e4b2896112be27244b444e589ca026406581d289cb02641c8924b09ca36ac10686710cca0c64457893720fe4dfc62044e5a496139419986652866026427283330cca0e4492588cd1dee255c4ca8c4120fd139604c839109ca16ec10a8331114616e433886650b524e8c009861d2aa62c744f38c41217113964e0953301320e449259167135a45dc36785b30b8222bc35488ef0cc226c48439531180e09b431294c31c021394aa793a5270620bc8e290ad08163caa272c95713de20fc9d284e5161d26c64e09167135f3cc442649ad813227041c8924b0cf2287c843855b01fa4d3489186c0932b235c8974937a47230141bc8a2a926718740098931963a246e4f390829223004c91d48af8d9e551a44ad0b71e52100c859488f893e036c1368a2890f7004c50640f78cf201347b380f7019e137243ac6932aa521ce4f7907e909317b493d85e28e2b3ca41ff90b2872f0c1c98840998132073c424809886c709b45074099803e170c1b180990cf20e5c6c88843066619ac38a86d726451c561cb836301320ce410994b90666072443d8911063219c44eb84cb886e3cca1cbc09903920d8c2658c03004a007c04c86d7072e0cb445d8715071a217c10a819911511c561d5823d0699132e04c81c9099518fe0fa852889970e5c12683970426026409d8111021a0d8c10686d722ca0cb410a81d1003e19e426583ab0e2a16d42e289d70e2e1a746c288750bb219ca294ca17143a28644e48a208997092c1cbc0990dae007c33c91270cd6199433781c9289a01ec1cb83631126007c2da8a04872f007c33c91270cde02641b188930cca19ac0e4944d00f6223c17882a110be106204cc01f0b86007c1b180990666171418c863f041a52e4265821312220854102893114a20e5c1b78739121616d4495889510e63bec0fa824d1dee22bc2949168912b0d8c04c8333072e0464a5c801f0c7e24c448d8a510b8a19c42888efb112a093477b4397813252e44988a51003e0d8c19985c5063218fc10684cb0426244410289330b6a092ca7f81c5072e09cc30e893704820b4249bcefb047622f49a44397872e10dc8e390da92670264498836306660c64338819329fa496a498c36301320ccca5c899e90e7379c418d1591471026600f85c3013109562a289b8813318fc04c924b026209544398831126218fc10a820d013221cc2fc89330cf2515a294c6870d42201486988070faa22bc4ca8529249e26da498c213135a083410287390426) (q (ReplayFast.packedGroup 6 0x13405b815f037e539473d866d282605220dfc1311b5a057c34e8263042a02641098679005206540a4c9b703ea0e44126824113660bfc0a48236816f00fc03b8333009a02dca728e7b0cda19844d540b7813200fc03b82631b5a00140df83f9136e0a7c45483bb007e001403b82631b5a0ccc098829f097608540fa809907220134125824d0482056c0d581a51366228c05b8ff51fc20d543d0927f222a1c147c18a231df90a7e466855709a506fe01f807704c6084c199813100521aac10a8a7c80ef001401f81c3007e01343378e7b29ca007419c821500ee10dc14f85c5037d0a7e02683390632085419681f507ba057c04c839113623ec4220829f05fe05a47e84441809a0cb410a81f5049a090477b88bd114506fe1eb81be867300144578338872f4144808827d1f0105260a4829e8673013419c803f0cde39eca728671072e10b621b81a50a290b3623082cc872f01341ee8099252226dc1cb829f965a4e849308601053d0e5e9538e03254508de1c88236859b149c1cb82cd04a10f7601f804d0cde39eca72801d0cca19c4002822900ee4f0c19c86710cca554a03bc32d041a0c64418404d807e013403b8dab04c616a46d6897101320e442d985b5049a090462088bd085a0f74009442d87222c744d9896687bb00fc002804d1b5a01dc6d58263049a16cc19985b51882071c1098131040a1c94440888f0ff50f060099290853f435c930414992ca2c72026c03f000a16a42d985b51102070c0a494e5002e032c06a804d07ba127c79841498b6616a42da866f0cca0a7c2d1824711020f5c798814905f311ac1c1429f8b6601dc2da8c410632057c04c83910b4222f414f80131b9e2c744b3804d13650a7e2d085b50b6616a403b8099053e10dc1eb8148853f0c640af8391188208de45e92a680ef00fc03b83330262098c10982050b521a5c0029177013216d41268237012600a406580d301aa0f748bb8881049a26ac33687930c4628a47984237872219e42c58a7d00262c7438942298a76134203bc005007e070c4cf4005807e02642a7803f000a08a404c8077046e17043494237803a00b401785ed0f460ae421b8236845316bc114423784da033c8e386108447335c4c98bac8267088c8e291c881ef330c6658601198d001604c8005002601dc1c880f70b8a16d449840f7800a01dc01f8133046e16ec1eb803f093603dc0a48263048709344d141498ce2052211bc09900260e4458e85c713ce48245c290b8826716cc2b985a9053d03de09985c5093601dc09985b3007e0eec1e0800501320e4411b8dab041a210c840866b0cca03dc12193151e6227bc42090b884870f0422084a319fe3b9c12881ab2ab508de24d8133007e0eec1e08005005e02641c88273046e4bc42c6824d2786090a11bc03f013229544f78f31049e093405585d31eb504ce2508005803a00b4014802f00ee00fc04c8577046e178c36286b70be209b406780db238e184441285491c8e01dc2bb82370bc617c4362872b005e1d8c01f8d7504da033c00e91c70bbe02640168611096e0f141fc802901b620942a4883b09760f1c27d941f082a09440fa8005136e4c1c802924919721804216400583ea0eb4002813305f118469fe90da8bbf171c14fc3d7053d174e19c93c310ea4c5214fc49b0b52220414f85a3048e3cc214fc665053e098a2a7d4e522664b5a250c0990d2508a610690810451050e10a93a280ef01dc2e0814285f711d42a4414380ee16ec0a1803f094226d46d681330ce219bc2e283d7078a39ac17d44a180ee171425044b5aaae036c1b144a180ee16ec1eb80770b661184026849b1345118606780d10c49086630e817f0bbe174c069892e837f19c4337821880ef050c04c8391007e01dc6d6920921024f0c3378317037e21240098b1d0b860f5c3088880837f00fc03b89b5028606fa14fc49b07ae21ca0dfd2091b5a19c484080990cde19949e181f5063204cc2fd824b049a42ec0bd84bb09a20a7c0df847523de53948e384a109f60f141e383d707f216d417c89b7260e10b696f842d249232e42a789c9196d10b666e8c0125a22a4a17cc3910e82225454a897b2166547c85a4219878a39eca72407780ee36ac106831704322db495c8228843301dc6d5866f0cca19c410680990722050c010803f05f203dc20a824f0b6a0f1430e88c704310be604c86d90722008417c84b50db22a5c1eb42f985f210b203bc46100ed1e8e2bb884888c3170c2dc83d708c22202293c2c3060d01de0a1803f00ee16d430e852700f6105412683310ce219bc18b83c51cf634ca293c0770b7a02642da83f902860be41e3819917820f7c1de8411075a149c0fa824b0482001477d937f0cf64c1c4b494ec800b07d41c88895216642d485b8f2920d640e415580050976058445e89b3114500161aa8b890f4600148bd895f117a089a44aca6d163a161c86f93668a4f02641c883310cca536c77d89b720fd0be620c846f0a4d01de04c803f0722050c0108679170a126c17c87fb049a013419c8331019601dc6e781310ce21994337831729ca082c71f47fb81320e4433c8f31112a0f5c8378bc10b120f6497983bd163a085400983310cca082a0a1c03f012a5394016801d0286420409987fb0b8216cc30e843710611fee01f814327860254a7283bb08e621cc3fd85c30a4d) (ReplayFast.packedGroup 6 0x4c3452d423b81325434a848235072508ce3369412845327b42918b90841b134c62041ed86860e720afc8dd0c5d0556252930c823f047c5104149a1ae04d650c86011439047e96f86a3100a434c50c8a1d24721cb451540c19e66275a05bd3a119b501de61285a2807f197c77a4005807e170c01f85b9000a0dac04c803f0b8224dc440839107ae02dc1eb8135049e093403b8079000a0da41b58a3d007e17040aa8099126e22040b283910d7e0c84060863922320cd43378317063217945be85e30062094c21b819302922204151815f26ae4ba408f40c18722030209ac00506d602641c8803f0b8224dc09a415f853e0a8a0aac00506d602641c8803f0b8224dc09a824d07ae22041c880c122320cd43388665180e13420a4cf81202241a47ff8fbf04fe2ad209ac88107ae03c203bc03f0b8601dc01f85b907ad01de01f85c3007e16e42e08076816f004c0a44077813200141b589b7072241dc1068880809b013c041403f813200141c8836906d60c8402683f9007e02dc0b280810466171403b817b0a5e04d4009861d13ce2c747958fc3200200dc08280730dfa4614094819d106a3e1209ac005009a01dc11985bd007e0da435f81ed026901de002804d016e05540e685c5010208cc04c85bd02ca00fc1fc839106d20dac35f8321065e016409780a700ee004c30e89e7163a3cac80a8f85137209f413f905527f641b20aac005009a02dc0408233013200fc1b4836b0d7e171443d8229065e0814109815f02f614bc0aa8117132908a604c800506d60da4119804d016e02042e285bd10f600fc35f813500b204bc03bc2bf00ed02de026809907221714119893304660014026803f06d21afc2de80b703db0814109819902bf35f416684b4816f01342de8233000a0dac01f80b7026b00fc026841502bd02de02c89c107bd00fe02685c5046602dc04c800506d601342de8233007e07d449b8528807f08cc026800506d6026401f813502bd00fe04c804d000a0dac01f8135810201fc0e9403f800a0cac11981ed009a1afc1b4836b013208ec097813500ee009c2bc803f2aae08a420c85e504d6217a11dd533047508ce2da804c82bf00141b486bf013208ca03bc07702bd0b362bc8076846f460c183404d800a01341b5884c84670cd4337831702bf0d8c8c1823281e30be411b8714809b0264002804d01e20dac49b82150c7d0136026815f03e316ec1eb415f809a001435c815f22320264002836b01e224dc0f88391059a0be68538f23080a42aa166c61d046e04cc85c41f1809a001435c81f102bd08ce16690d504a107c602680f1013200141b4836b0d721afc1959119126e0e442c6823305f2179c395936f03e10be6166846f0af2555a119c391126e1634114846b0466198435442338bca1cac24f80ff04a108a62ee8233059901360788099072208a4499800506d21acc35f867907ae15ac17c83350ce2199418b831900990be61eb80f1000a0da404c82f91aea02a423085270e56446412842f980b2365a119cfcf288a08bc0f94229813200141b5891101e2050c2e340f1813203c42d9800506d62442078c5b3013200141b4836b0d7e16a4078823304510a7e4f98bb71ca6155211bc40b07fa3c92119c881126e0e441eb82f909b903c600286bf06d215c411983350cca0c5c2d4809903da16cc2e4859507220dac1eb8937053e08dc81b80f113d6168a11bc36b110224dc11b82a2853f15c439585a10bc908de2b88665046e168c5af85fb053e331c214806922be324214fc3cb06c22cfc6328be509c6480211bc36b02321c5c14f40f1a022414417f928501e241a2106c9b7041908ce04c800506d616a449b839107ae08dc119907685ff0e5c301905084670dac04c83690b6616a44408135025e0cac2b886bf177e0bfc11981f304a6285c1e5953706c2294c59f8f4f17c90bfe018896d053f285c1e58502846f16a41eb800506d202641b585b3110224dc195857107221acc35f86792a662704106829f0d2e08dc339872b0bd2179430c94d2853f310485542378ae22efc04c86790d2e3bac128918321f508361518a1711f60f2c1b084ef041a367c5f242298ae21dfc71185e88433152c2ae420d968e3bbc59141ed8f3200120dfc41b0d99057eaa283348183486c06090a90802429a060c3fd080e42c203bc17f0432024c15c404d8b524e8ca8c820b06c6013c8c18250807f036c0688a0f060e07b41284005809a170c002803f0cf20134a8a8077042a08340e1815f27f202642e0839100262c74060415f800a01340af84950da6157429d9177013219e4a8a83c082bf0264002917700ee08544408679009a54540098b1d07220f5c0a4c2a320ed01de01f8005009a026433c951500260e44198866b0da63a2433285c1163a01dc0e1900b0ce227dc2e180c187ae2204620848080ef001402683310cca170404c86792a2a004c33882292521013604c8077002603042e28b1d0722013448d40c1800a00fc0e18005029216ec03b8099072203040af8dab136e1c4c9ba415f800a052436795448293013403b80b78c3a02640098391126101de002803f016e1b3c03b892d29c901de04c8391007e01dc00280b704c6085435591f90aee17141eb86cf049609040a48e910789052601484330baa176c168887e816f00fc03b83330262098c10a8dad0132)))) (q (q (ReplayFast.packedGroup 6 0x3c60018005018a084c2e183d7048245cc04c82050126388c39c80db069a09340a9839d0a9609ac9c282830aaa20bc1b980f084d74f9451040f79442450c40387d5065a281a062c00501ee1a6c06288930d720c541318d7f00060264a9989c103e605cc135827d0c7217b465f8d9321fa170c4e08cfb043109f62f685e72a4a0ce20b9c31504c605ca135c2350726364c297871724950866798882e81ef0314002831504c635fc00185ed013254cc4e081f319f6086400c804b04fa08d413586390bca0e4c07b427d8bda4fa412886610c761792135c5c3135d08660028d7f062a098c062953303e6270444980030bda026409d821904d6549431c85e684d7042c35c85ed04d61ae42f6827d06731ae41228648843300146bf831504c6031409d810b2a6607cc00185ed0132086431c85e50cc246b4a024219800a224c6bf831504c6031409d810b0d72000c2f68099043209ae65f834c843300146bf831504c6031409d94c30a4a042ca9981f3000617b434f8099046a0e4ca0285e50bf6170c620826a818b00146bf812f018a375c3558315013219e4a869509116a08c40bf8f42818b19e404c8003000a0c546bf82631126375c09780c50d7217b410c802f0af20ce4a9286390bc50ce62f683390bc609f613e86130a950ce6a40827c843319e404c8003000a0c546bf82631126375c09786b90bda07cc15c80c5043109f62ae924a8433184c31c8219249509ae37c8a2083e71cac39c876304fa0d32062c23302fe0d0c33194d9086e10d4018823103e609ac1c9834d21fa0314128423384662df2199c2b9012605fc3e78030847f22d473d80f782ba5012001c005062a026407b86990472000c1a785710b46186c1c94173862a0d3c04c8d7f24ce0cca07bc005013203dc0b98155062a08fc13181f506710d864e4946f1b610ce64d38a27060f4a4c93a929c847f026400280f702e6055411f81f5134e289c1e0423f8132001407b817302aa1a6c19c83150cf235fc449953313821ae4359857b0ce6313495289f1099a25041c98d9282e700146eb80990cf205cca86950902ae22d4118866882e70264002917302e60da404c8005067245cc0b992a511261ae4505823f08f215742928a2113e610cc26f423f8d0e28842aa89f3286a0dcc2754173800a45cc04c8173047e009404a88b51e6609049df423f867205cc9fc820503ea001411d86870d5a45cc04c8dd70c3a03dc18a8679097208fc47785f906c23ccc20d8d7d1df210c41cb88a9060e125c120824b065e0374753834b05a10e5e9c38283085247143d54307a99a156c454423f83ea04bc0a98ea702f610a49c38283047e0d341b7933310b505ce00283391bae45cc04c869f062a35fc0978397060e22d4a09817329f50e5e118839727f6499ca6081f2860f12e4799841b24722884a1a8a19143a494495787e706e61fd4183436199824bac9d78a1521a22be416c947323010ce635580f7000a0c5404c867906c205541ee8205042624242bb8441067211041e283dc88830f741098005013203dc1b081550d3611046e181310329110604c80f706c205541ee81f50fae269a1eec099000a0d8418a889304c61ae41ee92a513e214944f984df14162e54219c7f914310f760028d7f062a098c04c80f706c20554a5f924a82ab1a7c93084e7273e1f2c9d08b2d276218040aa43c581320da60fa83c086c30d840fa8369000a45cc04c83c18aaa27cc5ca83730a510d861b480051bae45cc34f80991afe224c09786bf059a0f041b1823106c24a921e0c23523060e5e69d825086d300146eb8369040a0e5c197812f07820244049809501a6035473d85d917860ae21e0cdd722e626b47594397840a375c8b991490d7e0e5c1668e7b073b081425c84cb11dd0e5e0a9945302f6198411f8363069a0b3c16385e486d3001404c91731bae0c5434f86791afe224c09786bf059a39ec1a186631e6610dc018823103e609ac92583618b8e02040e6937086873da411891c103e50ce646294e486670d4c13ed0fd04a103de0028315013209f48b9836b04c603dc34c823924d6000c1a792d50d5622d44ae432d9b664a7207bc005062a09f413181f5065a0264002827d1b860c541318205026e0ccc07b83392286454c6944339900e203440287e70de6434c19c834318222dfc5358c0d2a36303a1a1c3431a4a2f14a9c8d2686870d0c49c8d2b04bf12e412f4343a76218049868a5e867334a46978bc71542546c69640f784fa001418a8263040a370c09b813122e602640ca8663282620942928ccb1a96332c34f80f70d95065618a80990cf2065445a8e4b02ba0d42199c09903ea0ce419986a124da201c40887d50f1e36cc69a8d3117922a8c9318c14867308140fa8dc3026e04c418a8679067219ec3438e4b03290ce66e181370d42201c3ea85830b0e157c1e38e7b27a2014625c8050866b0cc4199c64b12310cc6350926d100e1f546d98ccc865b4a74a1e929286571a8440387d524da160c6d9893d16710c862b0859c863311d4aab43178cfe49b2183ca5b16f62ebc5d382ff8c024c3213ec005062a026433c827d0d3208e44d280030d5615c433988b5053230947eb427d813209f217cccdd026647cc5d542bf8d4a2fea14fc133261a296c54593b1152509f6353880521a620343798a212472287450c86012762) (q (ReplayFast.packedGroup 6 0xbd40594233826e0cbc2fb8677023e16e435593a30ad6511c54b83910b7a16a423e80d10ab6070c7ba8232826f0cbc08f85b906da17dc33b813700260e442b485a9045e15640e193ad02b622f218fc0a50d3a0c7c018432f823e0cac196c1c900250cae2dc85ef274615ac2de85a9045e41bc979836301b6460c131d16b04c625fa18bc307183a220c55743079cca035ca6442f9958a2b043968aba85db17dc2b78d67014a4e02168d1a906da182c76082ed04ce0a7215fcc7529922e4212fc9c70a462a0208fd24b04be047c151c5f70cee0d9409b89d684bf16e412f429f809e104c1ec4299888e122212fd24b143a097c08f8a21286a17fc9229303101a149437991ea84fb000c940426b84f22a02117c5ef0ad61ca4a8c822f141d097e08f85a90b7a16e42f793a30ad6366c979951904be08fe1b1823f05e2098e027825084bf16e42f7856b0b7a4e8c97985a90331096623784751b19090e72187fc847f41bc97987df07b108ee1c8907f212a1cec4f783e714c908ce83f90951e3a427c20189ee823f16a42dc811e8447077c1778f1e842b09a455641a1834230ea102c6a7100a434c40686f3100e1f9c15f829f05f1065636994cc82e725bc61f41378dae5332098c02d005621242f295250e3209b2097c1f3211503062b885a281331a0c18986f6800b28442548a128007001418a80c10472000c34b834f013222d4060831501321a5c11c834f247a25740b94003818216cc06080990cf2001418a869904720d3c91e8003025e375c8fb8173116a081425c8484825f000c04c80c1000a1a6418a8239069e49ac91e86791dbe523c85e4003800a000c8b9812e800703040028699062a08e400193e9004a2bd44c740c181820dac002831528ce45cc6e18893026204dc2e0821522ee17141eb849b048504de0028003026e4c1c5139290826f19e404c8003026e0014a82831501820daca339173112608149fc81950b862ffc2cd87cb19b62cb416c8bad18e6335c66f8c8f276106560ca929104664c1a0cac3d703e63104111905682ff032c041413781820dac04c86790d5608fc0ca800504760c546e18893026e04c4102890925ae05fa0cac23f01820dac0019177000a08ec6e188930d3604dc0988195252108fe060836b00060264002831522e6370c44981370262081411f94e5042a4a4425c842c842b1a5412093e88427329466883e71879030600280c126e6492a0f9c2a3187906661b180db08f9050e118823506c5014602880308277250c427889910c223442118928825f000c4c740f78bca179c2bb843a818348ec001c0032a0a0012001c003042a001407b94670d7e03042c98661062a098c04c8173046a275ca4183930a5e0d42078c67f143103060018215000a35fca3386b3062a098c33c80f1025e16f402c8d0925e6198c4bf80c081e3000c10a80051afe0c5407840f78006001410a8d7f028601642de831504c603dc09792f303e628c207bc315042a35fc0a180f18b7a098ca1640c58072501a034c62f00d209fc52c4003800616bc33c8005062a031407881f5040a084c07b813b22e60664119830683330664a768b77251a36cc62687d3200a32ec8ec90d30a4a52120ccc69b033208cc19a929284673134913842483334a34a7190050cfa0caa09dc00501ee031407881f5000608ec9258a270b861944a1a8a17062e286207bc0f1042608140fa80c5000a000c34f809901ee45cc09d86d30332310424a869f273e1f2c59684e727164984906855d06e6181412c852522f10666343833125261a1c3508807100a1f9c86983311986332c475825f198904ee343869f1df6538c9368cba81ef1a1c06280f103ea1a7c07b813b188250d49368a1681ef026406280f127f2084c1028005000619e42e18241049609340cc86ad01ee0cbc32183d701e2218c42640f7a496066436983d7062a19e48a486bf01ee025491392231ed205ec13e81cd06960b4468540f781ee198c799815302f503de18a834f23ee22d427240f1800a224c35986b91afe0c5413180c500061a7c04c86790b8603c434d8173046208d407b8233138215ec768826b170a27c41c984cd1b2509ae2aa89f3172a0dcc5ca943523724a72119c0990726543207bcc4d244e545a078c0030b860f5c06280051afe0c54131869f2496066407b8c41109a03c420d94d90cc62c4c0b98017009608d479884992551066627e8687095a50d207bc005062a098c00185c306ea00146bf812f1bae0c5413180c5013219e4078841b1e66198c3368e9d068503c6a1a8a1923122882062c005018a09ac07b80f08277170c00140f7842608143558315013219e434d890906a60d3c2bb8159116a23ba078c0f10d3e000c00280c504d6081410981990466170c62085ed065e07d435580990cf203dc6c58131047e05fc4778051251903de2f68315027622ec07b8025069a0d4c14c87390cc221242f2843512e508ce00180c504d603c40fa80050d3e370c2e18c4101ee000c11982051b86170c1098199049a09f434f8003040a370c2e18c41042617b404c84b915c617946e183150cc253041a9836f0a5e14442928819144103c6002823b000a45cc0628213040a000c07881990b86093413ec639135d06660cc83df1afa1e8a135c241018903c600280c50426000c2f6824101e20ae42f2866123ed) (ReplayFast.packedGroup 6 0x5662d78158842b000c0348a21142e19f41028214863f00a44c243178d1a181a11fc5ef047d0c1e355941a85f3000c3f742eda48e52ba0d4c1b70351032602180c884e70ec460d426b9096209211fc0db22d508de0cd8950845f066c4c5415982b216ac3948303189210e41284215a566293c8949280840b4afc94041598b8601a40a38003142e4a0450c94d714a63b520aac68316b502661c08098826f17fc7b141258c02247a08fc3cb187d01e65198cb680d316a401fc5bd02b21a7c092822f0b721b6408f869f024a056411785b90db204dc9d192f30bde15ac34f812502b201e45c286a7100a434c40686f30b72126c1b180cf249232e480292f11eea00cc33f918d0c0218d401f843f06e601a203cc69f024a056411785b900f21b6408fc11f026f0db42b4928c823f081434f868b0f8a4b9c0998327207d01e634f822f0b721aac0ac81250db22a5c08f85b9274615ac2f78078824b16f40ac85b902aa049434386a3100a434c09b938710b64e141418da503330dcc2554137845e06641b685f702aa085417c813729e24b3c3338a1b1ece22fc7988828826f000c2dc82f9024a08bc0cc836d233217dc0aa82150d0e1a8c40287c1101a1e9c30e83c725e6286c7b38725152e22fc2ac813721d60a741298ee1253a4a5c1768e0f04e508561b685f7195e15a4896821525e6286c0528d9909721564287421586da17dc10a419982b216e409286870d4620343798155040a216c9c28133261a4e22092c1590b720554117811f046e04cc51381990bee0db40e19391034205cc96382d3053a049494e41998386066211bc11f0b7205541178159000608142fb836d046e53c4336856f0ada08fc50d9199014a4d840184237944e0db434d906f0386339c86d80a51ece0f641de872509a2156454b4215a9e215bc6b380a5143506669c88859034205cc965939282ab1a7c11785b905f24e8c6cd8159023e000c11b8155155a0854129819911ce4f249cf84e724c247a494f41998d562a5c9d1906f1882339c2ac826a82ab15ac6cd85ef0cee05549e48ce7038e00cc0cc83d307aa24fc23e90db01b614fc35c8ee483334bcc5138198846f16f41178d9b046e0564556826710fe47743558a970ab2085417c93a30b721a9c408878f101a1e9c1e3811f000641bc673826b02ba0c1c94b92a3253a416c1768b90860f10d4a7d850e84d70db42b58d9b0d56289c75b90db0ce209aa11bd3a3045e071c0ac856b0b7217bc11b82f91eea047c0a1825085f3070c1174079a5e641bc0a1836301b6460caab825100f225fa176c51b1dc220a42078c9884e730a46498c81099231ea117c159045e1a1c2dc86a3100a434c5109239143a28649d8822884d719dca7880551e8508be08f924b144e275a0acc5bd026904de9608476826b04d434f90f32496047c09a81cf0d3e31045138650826b05642dc8137026a0b4c0e4924919764d6c8024159a49604d407d83a30dae047c52e82f1045e09149df815913ae48c476b415982b22314685853f1d6d08be122834c826b16a409b822f06ce04d42fb829d054a07047b3917d04a104d609a81370b7209ac3538807101a1f9c3db86f3249232ec9788cb91d0216da135c1370b7204d413594ff06de492465d9195200909ae09a811f026e08bc0e0869b000619dc13585930cda199c2b6907528ae0d9ca609199038a08d4524426b826a047c11781c1000619dc8378ce70b120d9c98981c522b23dd46268251068e51fc11a85410a8d098e11d8250845f492c09ac1c9026e000c11785f30bee073c09e94ff22ea54ac30e813482b31a6c58a815911ad08be11789d6847f055c873422f823e08bc33b81370b2619bc3308667290614bca2b8350845f072411f85f7045d08fe2dc81371d42000c4fa92f30c3a09cc0e781359eb64acc7e38135144108ee0bb834c846715148519095213e3c7420184d4826f047c09b8233251a366c9d185bd20de4bcc2f785a90b7215ac11d8a01014a36641998319104908ee2f785a90b7215ac0a182628467492c09bc5ef0d5619dca2393a3026e0bd4117c3651a1e0a9209bc5ef0d5619dca23856b2746366c08f85b90b7a16a49798143047e066208fc137023e4d22092c2531c1d047e08f832d026e4d2409b92a70bde1aac08f8677288e366c09b869f06560db455682670b7a16a40e1812505ee3b045c9823a83db4bcc9674137826e4a342de81ed023e08bc657801306da15a489682ed29e217dc97993811bb2029425c81a70a2908be17c81ed026e08bc34f811f06da16e436c8568845f1a7c08f81ed2746366c35585f7000619dc16885bd140216a4979906f063d07b617c8003026e07b408f85a900261ab44b586830d46201c40687670fce1bcc9849253249232ec65c887d1c1e08bc13c9540845f21f47078e8104d507b609b85b9045e08cc34186a3100e1d9c929830710221e3c0f6843e860f2eac34186a310221e3c4038777062d0be609b928c845f16e42d4822f04c717bc2d485bd0ad64e8c83792f306c6036c1788262826f047c1968683065e047c35586a310221e3c2fb867706da3b3409b85bd0386049442c8bdd02e508ce34186a3100a434c40686f3100e1ddc00185bd0b5208cc17c8307159a291c56f8acb15ad08ce5828307158504de33b832f0bee04dc119801327e63b34010852b0167))) (q (ReplayFast.packedGroup 6 0x5741c4c02b0032087a13ac23501ba09642e3849321dd08ce8158465206504668a380d90232066c1b3823304ea171c2ca869904720cc4115d031071a0e6419d83a320ca0aac11591cf0ec20ba47b387eb0ff90ba6818906505563c7412880e705be09dc7119171208909d61c6819b07320c0c0e2906501ba09d478e8f670fd63df48078c490fba0e24154904c84eb115483286d50c523a2c1cc80e704ea41341c482770bea0ba41eb8ef124461d7c8458f7d213a2aa43a543898daa103c8ba427581ce01740cd833b011610bc154949720621d7c3ae8f4915521ea47ed87c703663df40d38ff884670da493785c6823353548a380d907323c7402e81190b8e18a4181906501ce08cc1b7838d01b23c7488d81d5115603f484a8f7d213e00d4a03813d0e063eec8eb94e915f6371c86b4233a0ca0e6419d907f055a271488d94fd05ce428c3ae91d7212a06f43be8e3908ca0e2484e8e3d214a189c82641199d161a6411c833106d20e341ec904d0aea09d476f80c10ce204642f08aa70e12145c11943d9847240c41cc833b0e8e473c3b092ab03aa03bc832949d1ef909ce714827287270e4c76d4375886a143a158c4c315f61804a96406180c2078c1589214863317dc2d4869b1efe3fdc2de837502ae0e749e282750ad64f24490805507b225fc259831909b50dd610885bb1fee17dc33b849b049244f47b38723046210b4052944b06ea359c1a38f42885b16ec5c294e9027a3f1218fc4b1063e15049a98511034e2b6c14d43f58d360fd21eec6852aa1064610880690bee16a47bf8ff7227a0f740528231046a12e44e58275032215ac21680308903186c41e447ba9de0372218c56b08624e8a23bd17707a910ce219894e88831aac2f79446886f4b142a891cc8867261c09e94e9015a4f4c4a3435d8286508c1b1425f88661a8440290d3101a1bcc3db825f146a0d7430092f923aa4734317848708f606f447188df19360b5490f91410b3e473c2b3822688671a0433f8cec88634bcc1b1442d8be210dc18c82be841337a41048f688847158c2ff947a881f0d9c1d581c5071a0f9a1acc08f002e024c013809110de218410f8fa31f3e2c441ac83a31f5104c62f6830303921b5c0e8861507ce192411a8557069a4efca6093c10a5e0574288813087eb0c74a0743e78bda037430a922326790ece18d83b287bb151443c849b0492036486143018ae20c0403b43d5839248ea1e9c561208e51048e843c78cda19c476f43c1a76e4b720a4c3c12a6e052497883c5879628cc63a92c318c90f0624d857d07ae000c97888631e6202ac1279005249232e419c83c111163e24200901687834c240fd83388293052463642498492347c4c48c608767080c3b242e5862a0b946bf41fd93a6275429692c9239a17ec4ed869903f90e7618d951c872f19f4914439395f6130c4e4952c84d309a415f43758d36512c26b84b30061033635580cc86d70f2c5f2436984721a64a6293b702b90d461b08cb88687024c6bb433180560c6c11893e886330c642f140998006026215fd3ad04d509ce7d98faf1f5a3ee47db8fbd057e18ac13942bf81d6039c78d4099866240141b4834306a20cc411481c1057e53dc04c84ed1d31026692288070ece44d44c68ba302d2026215fd245100a1dbc403877704ee0e641b592492692147c15f8b91070212bca3e911e86d74914402876f21a6203437988070eee19f45a793b500be49244718ba30dd20e04a3e911f29910da6198930886a308a41a181c90b8616bc96f82292376070434f857d07ae2e14350880d0f6e051c0e2836906a2020c485849d23163cbc2fd904f19a50da60e2835106de242c86b849d28c50d461b3926e86870cc498494d7067355045434335a9ae296a198c1c904510cbe46588c925b508a60018228865b36cc71687d28657396c8c58d410c2607444b9432794f2522215bc2b7003508a600d821583ea1db494041fd8472030200dc1fd003648e4510820da48a20443c7905b172107f60fe852314422fa44f641fd803648e20acc2531351006e00d924a82930f2c61b40f191f625e200dc1cf003601a450b401b803607f4078946b0dae05646a6836f0b6a0524510401b83fa03c4a3580690d3e056436b82f51a9a074400d87c304a1006e17a84390106280414d801b27d905660ac928083fb01a450b820d02b207f2106c3030dae17d472d85ab06ca35340e88b17116e4fb430a8493231507f6078946b250103c60e780f082b3535c2744107916e27ea078c06902b203c450b800325021db40fc81fd145650d4341830b0ac61a8c89489d71c32201c406880509f61f9c3ff86f30ede354c08383b300be1b8c3d6948d0bfe2882078c069142e056413e94d7000603c451586830d4644a4403880d25661ddc37983651206094c11494c9144103c60ac8327039e000c0348215250203c434f86a3100e20343f386f313ae13ec1068a19286a0fe4a7a8eaf142e1db40fe87971da908560ac8327042a073c35585f125be1a8c50c8a2b14423b34a3e83f509cd05660ac937b039e000c2618b5722522bb2193c1cf0006056496f86a1100e1d9c195832700d2285c50e8ed514424be42278980865701a450b8159000628745109281143228ac97c8ed5168a113c5014327aa5a255489a8960842b073c10a420d988214ec6d393f70419) (q (ReplayFast.packedGroup 6 0x1974337831b060e17bca7f82f10ec617ac23d8c250b8d0c7636b8d4d02621a6c8bb81d1069e08e411a872b015211ec2e343038f161a3a174c60506590b9e12483c884eb0844034425fa4de542c2d54259876e209a12ac631088e1732124c1f500d108de3448751067d05fe00b817e84635024563422f82ba24fc0ad422b80c6023422f921e84370aac48a42138132004a0fec879013214620f3c003261103668df80d883af079c001821e82b3193c0ac8e76832302a411f8e2280430e44010417186de53fa0a5c1f5079105260718a2c828b115c222841c825f315408f8c2c80ff0aac03f40d9907e2822057c0af0b6603642d785b3023102be0a28005015e052406c9535025d05260a2800522321a5498a90952a6a422c1d79031067620fc3f190a50ee60f02057c0af01b2084c84a40af8d2a1aa435c87d9262a075c85780af069a499c8324145828a1a7c4be8247048a419412082390b8e00140a485f503ae0db415281ab015d05260a2869f12fa091c12082450472171c3148235046203b40cd8f1d201e00e4832909504da41349ea82a92092372441f84031efa4ddc84f4145828a170406c83d7025d05160a282390b8e1a540028247048a09040eb836d02921aa435b81ab054905261b69315015e41920a2c2390292538a057d0af1fb6052c0dc908d20fd01ee35b86a8800b01ec2de80af00f619dc12185bb02e206442dc85a90d0e31040e490310d4204f4402814521a654b457d84c3056247548ef90a506de149430e834d212a523c2cb8ff90a22067c00281fd287e15520c8c171015e01ec2dd839901b216a42dc821b1ece093c1268ff70ffa066c0c8421b80f616ec0b880d90b7216a478e803f0936163c71592f0840b084489e41918d0e1a8440290d3101a1bcc19d813d028a54b457d84c313fa10dc12f417180f616ec0b88c41039204f4a748fba82e316ec06c81518b720462057c07b0b7a02ba088c5bb260d02be088823900f616ec620813d039216e40c880af047216ec2cd856b0bde050a08cc24912e9044603d85bd047201ec2dd8c411f7602bc2dd8c41047208d411894e9039216e42cd856b0bde06441b140af848200fa03dc06b02a201ec057806b022205c41c6885f049e0dbc2e281c9040a05142e18118840b0e6419d94e91f563ebc7dc82ab01d6081413b82df0ec2473c48a824d1f4d08167d78fab147a3d04053c2ab067609347d3807f85de245203dc171022201ac057807b0dae353403f81c9014e0d342e2815d0056087c8118415003610cca748fb91f763ed47d98d711e8105c6057806b022205c41d18204823316d408c4205815e01ac088817106de16d40e4825103ea170c1c98145015e17141ea806a82e31b5c2e2839903920d346a6948f02e2086c11594e91db62bec10292b284570cec7d58fb11f420d5c7d6421b8dae35343b1802b06361fc20b8c6d71a9a0f62088c06b015e04440a8c1c9027905167dd84e724c2479c94f411995f60ac486b41118222072411a85c529d209142e28faf10be48d42e18fb904b2336c3158fbc82230724076c241003501ae05785c50676086c77d806b023a1f4409e831d0222042c086819b1fb63fe412383530cf6272c2a2825521462bcc8a7940d02a101ae057821b0b6a093c05785c51df63eec745821b00d608ac12181450b8a3bec08c807f071a03740b8819b00f60e6412690230ffa001c076878482e30dbc2e294e915f6457c2e182b08233151408c41459d16090c1a694c1028a523c4e580650a8a095433d90a30d42266c40786f502e108ae123821b815e16d405785c504360bd41158efb07320e8c818833b069a41fca478ff906ae41344a687628457091410dc0af0b8a0fe410d838d046e094477d90651e3a08ac033813d0fda3f6c015822e84573c74832838d073208ac7dd834b006e0cc4a28929b05d1090e33183c6846f086c1c680af0b8a0fe41cc82311e923bec8328f1d1fb608ac09e822f81ce3a2c1fc838b0e2207147fc8f7d01ba515c04481b3006a115496982af0552429482685d7297908ae78e906501ce3f6c0a58ef7018606ec94c90a30e061524236847523ae2f84173421b815e171411593bf069a0944a47815d03ea272c9db85451df619ec851887904362bcc435943d174908ae05785c507f208d41158efb20fe419478e8fdb01ce0ab40dc814b027a07140d28ff901ba1c440448455299e3df20a5cfdb1e3a0cec77b8fbb1bba040c0a5422b8b8a523c0ae81171396151477d8119a146267494740af860608e413a8119228e0e640e481d1074602bc7b387eb2232020c00c81931882090a057c275071a04640e880dd074607241818699066208e42ca9147073209440578277045649ac39a8ef718823c7483289c3206108ae36b948f1de6057408b923118823fe47dd822b046e060c11740af839202bc10f801900ae064c6208e4304550c0e08c91470392074418187eb0106013c00d8c41025d0c0e08c8275071a074406e914707460c0c2e384930742072412883270bea0cac10791b123410c9e1d18251071a07442e381c9015e388c06e8493064e3cc4620904514e10c0e1208275071a04640e891470392171c06e84931b1a14f400d898e84eb0da408c81d104ea020c00c815d048e0d3213ac119228e09d418185c684eb1b5c6a681d129fe09d41ecc34d04a2) (ReplayFast.packedGroup 6 0x3f4817845b0232037c0688e1f1c420abc24687b50f661ec45528aa90f5235a440580f5018a06ec8138fe71e12057c7e6803528b640b408980b302ca11440ad948f20520d2ca6981eb1af9071625e9030837f163c0eb40c59e1203148014187954a50720bfc0fb204905c60778f5c82bf3c2401a80fd205e116c378811981fa40bc818840d01ea3c22088c1d7204102ce04e819b0325014602880b30d3e000c984818702fe535c40394e30ece1e9403440b383ce044405994e2820f17fc1ad87790ef6192c4118da481674c1c02881fb01661dac3d78db30b6632e2059c17f1d0a014203cc1c1010501ae2d985c1196a1874059405180a20ce4802924b251a1ab40af95672492524c65d85ff00d64d2434483670da241eca718563073216cc65a82f5038232e41b782e907ba04640b781f50442094c1289491053501ae94686ad24960d9c0af86d120f6538cab39249292632bc65d86750d2a05fc210807926120c343ed81f5196a0bd40e081c5071a01ac18f810682bf000c0c388070eee1d9c0bf924b06ce4c24186924d03ea097c983815f030e201c3b3817f261249340fa82f500d2538c9468421200a201486986ad24960d9c9248171197617c41688029000905c633e8da502e220ca0afc09902bd0146028843f260e05fc5f49004823f16d408f4187a60e4914802415f84ea538a028c339251a057c02840798d2a4014210924b06da224c18a807903ea0d420bfc463174501e634a836d0cea224c8a4831500ae0822028d24902fe32ec2d98cb90aca01449a49005026613ec0df92f10b7a538c03c81d10f5e1edc3dc86f32192215c18b85cd291a53d43178e8108b227740c3855101d614cc19741d18d1220846d2838106f22dea0dfc3f90b6605fc30e813300a232ec8028cb9093615940e884b10b76538c03c83d30a4a120c29c8a33037d074665c85bb07f2538c1eb83c528f642fc2418c6882ff01442dd85b3249605fc0e880a5041e080c15f40a58be20db415286eb014a09a20e8c42100060b4c0e884a729c649249a49309200a32e4344830b0c02158432941d18a1e10d4875417f8a4a01e6a7192492692401465c9047239a207441187d50f1e43242278ea317c9014600186950b7601440fa85b329c64924984900519720d84184906080a316cc9258079200a49242dd94e308420ecc65c86010d0a05fc0e883210442014416982eb05ee18bc76087f50faa43241e285c525e101461d985f10d2a0db41528251014a52448fb82cd00a1074630085f106da1edc3de88210fee4734317852505a64eb413580a5054905fe2e283d680f3492403c85bb29c501e665d86950cea492c03c8caf0406083c0fa86ad0842401425c817f061212141a8417f80061f6c984407982fe40142ff81d10b6640142be861d0b8a0f5c978849b211e4f2c241807883a317142d992f10afa0f5c8028cb90c3a411ca3683fb211d05fe34a924b06da499c8ee807b053905be2b191910c9a1de20afc3392496559c356928c82a325e44fc812315a1050e47f87e4826b35a451d41318d6e0db40518d208233369441086f323224ccc0af84ea81bb19dc22040dba73e05bc3e540d9977e3092053c43903863d9a03bc3b1089a37dc6b6809c807f11b406e402f8cfe4bdc92c40298382006a013c029004e16e42d482111b36005c001803f063100a601385bd0b5208442dd8017007e46fc0a840278b7a366c00186ab005200149e48026805300a42f781ec805300a400b85bb0b7216a42f7856b06ba050c1b18153071a08fc8c181c104c64efc11d81931afa272c06c40298bde15ac2dc93c5073a16a41b140279b3616f42dd80170b7216a4014944300061aac6cd80050b72009a014c03f170a0462013d3c90bde15ac33b869b002e1aac017801d096643a40138347040a082c24d824d0d224bc2013c01d0cee366ca25869b004e00bc3344027806223fc9b54017814e465c053838d0392009c00b856b0bde16f42d482a3141e388c218401780061aac0e78017000a1a6c0e880290ae208e403b40298dae029c1c681cf002e000c3558005004e074406e917729de171a013c017014e0e34013832b03a24aa2013c017014e0e3436b81d107cd005e0e780a70006009c00b80250392366c09c919701b6087c01485c100362264398835881b70d944634029814e07246cd80170006073c8cb8027071a087c00d80db1eb200a42e2886f03fe24ea014c0950126005c01281391b360354065802902fe0f6c24f873104e5036e06a86250b6a05fc4c140a7814e073c00186ab000a024c012809502ba0d34a0285e9048a53fa053c69b014e53ec26b40a78dae35340e7831b02621a6c8bb81d1014e17bca7f82f108f6091418085c6814f1b5c6a681cf063604c418381c90d36029c1d582f1030211cc41e80db003611da06dc23d050e530450740a7839214bc38b86d7039e0c6c18381d1063a08d49df80a721e23ada053c1cf0dae07240e88d4d06360c1c1d3831d046a14bc38b91770aba036c001813d295a02b44548419003653a47a08fab014e3eba06dc6d71a9a1a6c24082352982036c0e481cf0dae353418d813122ee171c23b813508fa1fac10c431d9d56377c2ae431b8006009c36b8d4d1b36005c10f802522ee072439881391f4e006c4374307839e1a6c8bb86d71a9a0744098831d0ce2))))) (q (q (q (ReplayFast.packedGroup 6 0x3d7401a80e1005640bc70f8e21071a0d14a2b8ddf280640b4878903300ee40a402c8ce7124a1644172411387f2038431484950922076c80d83990daa1b041d58637116e2522062c02b205e05940328e1f1c42031424a86410c8e075487281da818b00ac817816500ca03142478113074622cc67881d300060db48cc4113805640bc06dc55701363c24525903102da3eac77993c10dc9031604d8f09149640c40b68fab1de61b9434d802b205e059411680c3a77e09c446a409b805640bc20b80c3013640c4015902f02ca01948ed80831f560064001816902a23f34277815d22ee53a2061c02b205e059412d90290136155c0e480c31f560314032903102d23f34041801902ba056c8bb903120564f041fe836f187e2f6c5b48c3c818b00ac20b902e8187066c015902f0136155c819903102ca096c81481a500063f9c81581b727c61e743e891fb234a0404a6195250232062a04dc02b205e059404d8fab082e476a04dc02b205e059412d811d206205a47e6910b00ca406ca0c902900ce3d740d8811327ee523c8a384bb21b62e1427d84b107f23adc8159013134240b2033c06703563eac015902f02ca40c40b68f09082e3d9a033c439013500ae033802b2a560594032806701b6074c09680b501861b5c1cc8e211c3e00ac21c902b04ee3ce414b8295204a529c062412d80ce00aca958e211c3e01940b2802b00ce036c21c8f0901d21b5c1cc902b08b2018c14b8f3920060a3c14a812c81b7019c0b2806503a9019e01581ab1f56036c033412da04a526481040db805606ac7d5812d01b63f340b49030825b072409641399b7e0ea2096c16500563d9c1fc81ab1f56069c7f381050112066c81585c52062402407740db805605947b383f903563eac0d38fe7020a02240cd902b01b612ec07741198a0e40b2077c06300ca3dd4126902920060ebc022938d0f3a1d5c8c286df07a207e409640dba06200ac0b28f67283217140d38fe7035e40ac0328e1f273e3dd412785b50b8640a481280b705ba18ac16b903501b61bbc8198559019a187206fcb191cdd026e03387111f5500ae01580ef205205940328a4b1eea3c22015c0ef205200ac779814280573d740b2813907da3eac01e93f71fce067408c815b004a037c00c84bb01ca11e4032902b00c600ac8168de307f2020c4bb402b82ca0fb47d5803d27ee3f9c0ce815b020200ac0af9027036a1bfc81082bd0135057e0ad80250746249c459413981de40a409c81439f5605940328f7500cf019c784413987ea12ec08c80ef20523d740b2806500b23dd40a48143012a40b40af819b03a604e41d183152abd057e78480e508f237f43859217205625dc1aa41499e1200d402c84bb08f238841de83bf07763b44816902b12ee185c892414380b2465c0a1411981de40a40b280651eea03bc814811900063d7407281651c3e38847848251006a4c6c02d858f0dfa2aa48188a4b02da3eac77986e5224a508434d819b289e0be208cc16500ca3dd4784810f881a40c207dc3fb205503be7ae81492061037e22e845b206a2e6481940cf88a21c3a059c0030279026e043826d07ee09dc81a809b0576487204fc003027d019e0b6903080cb03f481780b301de019c33786651c3e388407a8f0900ca037c81480cb01a2033c467902511563d7407a8f0900ce1994338811901fa40bc70f8e2128b61bec8db809f089240b41dd8d4525fe3f9c2e480fb0f9206747d5810f00b200c479a81ef2006372c81040fb80ce033c13b827f01f5027e08c945b0dfa2aa403380cf0f7e027c13b80fb84f6400c81081e904d9037e06580d1019e233c81288ab1eba03d478480670cca19c408c80fd205e037c70f8e2108a203ec7f3815f07d21efc0ce827704fe3eac801810f00ae3cd417c83ad0afa0f3a0afc0f51e1203bc033866f0cca387c710806582ca019452540fb819e03444558f5d01fa40bc22880cb119e409407a8f09023203ec3df815f206103ee03386650ce2033c70f827704f603ea077c0fd205e03bc0b8c459205503ee176902081df03bc03386650ce2135c0338345022a056c0e5936c81df12ec08c80fd205e034406780cb204e03bc7ae80f5119e3c2481282ad206203ec0da8fe72056057ca2d86fb233a24141aa83ad1a8a40b20afc16d07163eaa07dcf09006a021c08c80df25a5019e0b8903101fa40bc033902901f605266b8902a81f7019c814815f0196034406788cf204a03d47849031023203f4817945b0f7e1bec382827704fe09ec3c8879b200640842138d55206a17242f093412059019e0af80cb01a2033c467902501ea3c2408c80670f7e09dc13f827b2006408402d81be80cf057c06580d101f6033c46780f51e1240c407e902f1c3e38840b28a4b02da3eac033810b099e13344098f35029240aa0afc0fd08a640ba0a4d02520060314934809e81f703f481780b3a06602cc2a99030816740cc81580ef1eba03d4059815f205902ce07a8f09006a02cc07e902f08b6046422180fb204a03d4784808700c603f4817845b0232037c06880cb1c3e11440bf8ee3205240841dd8f47055210f42e481490ea614c48cf8aa524ee3c64a2d80c5036e3f340b2805b1fce044c117414984f60aa403182611b9607748018d7d030e05240db81bb1fce044c7e6417f88a22e5c1dd9028816740d40bf808700c6) (q (ReplayFast.packedGroup 6 0x5248144053801a40cc07d8fe701663d74818841b00ca387c7108f0900da042c073902f204a11ac625902b080a00740cd81af021a33a449a401d897a00ac689801b2052026c9f1400d88e201047d580fb1fce04140598f5d206200ac03281112052003405691c70156066c00e8f091bc22dac21d871d016a13ec5b9400d80823eac0889029008a03ec7f38105011202cc7ae806504ee003400e804900a64bfc78490030b92017475582a704ce40840f082610ea61b8c1d7902a801b0444814850908e201047d580fb1fce04140598f5d206200ac0328e1f1c4246c40cd8de10e3a01d40068657195e520c27d818b016a06cc0da860d1f9a409c7848bb10a6d00362f885c906da066c28484711fce025402080651c3e0334755855904ce4084006902710da0e942f282b901ee272c08d8390822302cc0a48f5c82173c24074806c81f701940598f5d01f646c400c819281f702cc067c1a71eb902ce818809500823eac01580fb1e120384815840528b602cc7f3819d16d6042c0078113205102ce07d8f09005640c4815840528b61c043c086fd0eae1bec8ce841b016640cc0208fab0a16033c8769329205212ec1d78f8707e613dc1e88467005d03ee07d9029025a033a07dd02b206204640278fcd098201047d5802b075e0ff407d8111019e40cc7c3873308ce18e481a404fa06200ac03281770106013c8c790288233105c0674111807a1e743d087570f022d0207dd3ef222e4f8a067c0411f56068c00740b39e120384036407d849e4092036d031205a01047d58f09006e00ac036902f081a01bc38087810aa600ac81584bd09e501b681880411f563c2401b802b00da1bec8ce807d20524f8c815407d80fa01945e5409785e601ba03ecf0900b6400c01580650c52191431c9025206a039c15792950e06475c91780b305c5016e2c7841107ad003e04b902500fa3c24067800f00b600ac2c789770f9209dc13d8110812f092c007c00f00fb01047d580fb02063f34067806502ee3dd2007c00f1e1200ac6f5400f829a3c240208fab01f6003c81780e5007a025c01580651322238403686fb0dfa46745548dfd205a01f4238902b2066071448240fba05e01047d5803d005640c409580fb02323c2207dc0cf028a03ea095c401205503ee81780e500823eac01e802b205a112404e870b0e4204aa067d02f205203ec8179029005601047d58b5d0e161c840728de1001e033a0a2c41502890466229811880fb0fe403289770c8a01f20a6cf09200600ac9bc90248293366402a83bb0b7a0f7a0a2c3bb2641042e0208fab033a041437d86fd00ea2aa40c580411f56067403281b7036a40cc8138471116e22cc085412d87760a7a089c4fb21d904360208fab020a119401584bd0a6a13ec876902901b74f8c98b8de081673d7413b803280b333d495e8144808340ac03280410b7e3d74059902f00a201647e680db0aae08ca02cc0b3205e40c402c902907fa0104028802b21fa3c24a2d86fb233a4f8c09640db808240c402c902907fa01442a6802b09822ef43d091150f023e0c27c8fe70036043408940b3a062016481483fd008201442a6845901b603940a484891e121ed4025921728b23f3202cd03100820144015902b00b240bc6898f5d029a40b40598f0900ce12f4096414d80b240bc1dd8411284d0166815815f2062100402c804100a2153401580b31e1205347ae945b07be1c043c0858f003613e425d84c11de63f32059c15f008202cc040942682bf01040018be6829b019402085be82930104028854d0056036c67a92bd0839010602081ab1eb9043e2029030821740843e39024808305347848035008240a402c819b00a200ac0e181a5035a07247f3810f1f9a042c3728ef309761c5c0af902f029225dc08c8449205a0254a569161027e219c67d415f805643b4818902d00ce40aa087c02b0366043c2ab903320622bfc39391a5296213ec28390ed2059043e78480e100ba021c817810f02e2057a087d02f1e1200ac37d810f28b5057e0d9802b238601d43d4874303120a9c1bf833b071e409a0a6c0412052014403281c31ee9050e81a82af20490106818819b02863f340a6805100560fa4020902f205a11ac2ab86e51de61a6ca6984d0829b012c784414382861304815414380a205343d081432055053601591151f0606947f34143a8b24f8c817812d8aae40ca08cd45b01c20612089c0032275027e8ce91c307de003c0a6404b8216012c0ba809e81b7019422885bf1eb903162e09100818700ac2a2899b2065026e19184f680cf10140334077880a1304033c2f328b500ae032816501363c248188a4b02da3eac37280c30056076c8a38b848057000c015902f01363c24525903102da3eac77980c300ca059408580c503360a4c38b855720663f9c0338f5d006a03848fd8ce7205201dca92902c818b074c00f813c8187026c7848a4b206205b47d5810b05260314812809b1e12292c015902f0186123c03280db116e4084154855720661534818816d1f563bcc25d86e500ce3d74070805d02ca387c7108fe70e2e06a4816861f2a49036e015902f01b6030e7108e1f00ca0594015902f00ce3d7404d8f09149640c40b68fab018a40940898ef30dca1a6c061809b1e1240c40b68fab00ca059452581d5034a3f9c0cd81db1de61b9434d810b00ce) (ReplayFast.packedGroup 6 0x1047d5800d205a0014815835524fe1c1496c8f0902ee006400ec19b001e3d740d38fe7020a40bc04680ee80330014000902b001a40b40208fab00560064817801d22163c244bb803701d2025a00ec019205e0014000902b001a40b42a6801d08723d74072844903b20fe4027401d803240bc006902d2056117c784897700590066002800120560034816802b004a15342ab90312066006400e81771e1210141aa93510f410076006902d00823eac03281d302c2056c9fb8425022a3f9c6bd8507131500660008e1f1c42007400c80250aae0194000801d03a60104a5c93731f5647649e0869b0e622beca74836f071a4f9c86b90d9056100760128557206640c4002800120560034816802b00ca05dc7848067080a3d7491f801c804b0014000800d205a40ac015806522163c248188067080a3d741aa87a10f0213dc91f801a800b40ac25d9031097a40cc0188005280240ba002d02b20620004002803122163c2420280411f5600dc25e903309760034816802b006603a4814806f0dfa2aa40228dc51fce33dc0124045a05640c400080050062442c7848405005601047d5803701d201bc37d86fd15521e4425e9033097600cc814806503aa054c012902b001a40b40208fab19ee11247f394ab21ed00c68159031097a40cc00284bb00020034816845f1c3e38842a68557205e10040168f0902ee058400cc243003100b6006902d00823eac015803701d2016403790290e0a1e6c2448449004b343c7ae4019808240c40068fab005601940e98161291e451ca5c8fe70a2a53a44a2939d0306139a002c0051e12066c25d8001205640c420284bd2066009400c815d038640ac02294011eba40bc02a8033205100968159031097a40cc0028f0909760004012802d038605849b98c40805b40ac8188405005a000408b80411f5600dc0cd800d205a40ac1da8063011a00ac0228f5d011e069ca008fe7205e0414074803300de40a437d83bd0db60774018402da062066c03291bf018a151400780cf139500968159031097a40cc00284bb0002387c7108025005a07040b0948f0486272c061402d897600148159031097a40cc0128001001a00b4a508dc50a2a40c425e903309761512016c00100ca12ec002902b206212f4819802503b63c2420280411f5600dc0cd800d205a0ed4031808d0056054c01680451eba023c0d38fe7020a5004817841901d20ef403784e1006100b68159031097a40cc0cd84bb005a3d74022d401001d00b68159031097a40cc25d800d034e14542a240258336000471081c30aae15640ae800f083200b47ae8b1907bd00160cd84bb000240ac02080651c4205dc0b0815d1b86009400c802d01060014a0c85c5206212f481985590c12011400780df1eb90116818800102ba0404006902d20560ed4031808d00823eac0159029008a37840c788a9132e254c37385bd200607e49064001a0563f3443b800100823eac7e68103001a40b481583b508be018c046806d0e4e3b2455490f7085613ec2e480492066141c7f391930336069c7ae803d013a038c05086df204a09dc0ee825704de4082024d02b001a40b47e6800100ee01b43938ec921ee0d54024824d200601d42828fe680eb018c006902d011a01047d58103076a010c36f8ec921ee13ec1fc806500f201f46038075205d01f60208fab00864614554802b0336069c0948f5d03ee028203cd1592326006403c406d801a40b48158fcd00020ed422f804900823eac0818063011a00ac0a788b11f0650c419d90331fce409c1269003008601b421587ad0dc607846a4902080db0194048886d001a01b203bc0411f56040c006902d076a117c01580650f3a1e8476491150856053c4588f8328620cec8198fe7204e0244436806d9a922392024cfcd2056003481680411f5600ac7848037009201dc036835480ef3c24029c10f205501267e68877205500ce006902d08be00ac67a80e90df61c1436e87910f364d046f2848b0bfa13ec2a19034800301047d58fcd02060034816902b08be00ac000902f006640a42268f5d00923c2447a80532066155c03b84bb280101de0228bbd00db1e8493f91150e0a20b49f8404980823eac081800d205a117c01580490872243c0cd8fe7206206cc1fe84c11bc2027c38e40339f9a0004817902b00ca00cc7ae80771e12104c04d9033037601b4071807c8137155c5e6406d80ee3c2481884c1082601047d58103001a40b422f8063011a00ac03293f11ba64784127806d204a127c71b846f206901de006902d005601dc81840339f9a0004817800d205a40ac22f80411f5600ac70f8e211a26069c7f381b30066409404d8f09006e039c8188405098201bc04f86fa8137344c0d78413014e190c24d40339a2606bc02a8923075233a487a849b263a104c0bd400180823eac081800d205a40ac1da8063011a00ac0328449088a3d7481480551a1e00cc487819b1fce06cc04d80eb204a0a2414890312042400c260800103c22aaa04dc1b300823eac081902b001a40b404d872723c24694115818b054e141c81988ab08ea40d415782b5204a0a24810409b836601047d5902b005621dc9f84075880240c2036c6450c72050a029c8b1098e1cbc93f8bbc801b02cc7ae8053009201948d8800d206640c481580411f5603ec7f3810501663d74015819b01b6))) (q (ReplayFast.packedGroup 6 0x2ff459286830d462014869880d0de6227496291cd231a550c22d80eb037a0e14001808d24f22b2204ec5c317b617045ff85b917ee16bc5fc836b1da9013e922804f0d461a046534023804601a2027c6a30cfe49146699245013a1a9c922804f25d90276a809296810b1a8c33f924519a5013e0ab90dd1ccd00f65d28025866a2afa011c1f5009e1d6c3fb80331b36535c31482770046094c140828505aa0b6c04e8479004a510c0428190804b009c0fa804f103e4f241cb86a3100e1d9c19283290c9e0c3c0d1803d004902760138217040e17bc0fa804f0fee18b42fd85a9013a0ccc951409d809e1fdc9e483970d46201c3b3924d17024b145c34025804e4f241cb86a3101a1edc19d862b08a602743858707239e089c2ce85a91832229c36380c52605008e0fa804f0eb61fdc01980271b36535c19d9455015217ec317862d05aa0b6c23c808528864f241cb86a3100e1d9c1928329061e00941428453034600f404e870b239e089c2c78022804b07d4027875b0fee00cca6b80a928aa17ec3168479010a18bc16a8024804716f402c824d0482008a042c3bb0b7a09347988058804b009c6cd85c903ea013c40f833b28864f241cb86a3100e1d9c9268325061e09943aa8783170e1b1c0129302809f1da440480848013002402740c980120322066c009191103160048d688187002496940bf8012518205ec0091f9502ee0048e34816b002436f40b380121b6a058c0090f5102be004921e815b002487f40a180121b8a046c00922d902260448e8a81173d9c1468ef12ace028201ac03519d502260058da0810f1a2482f40859d720c92004c085001249144834085900e000c3bb888922de21a2004c0850012148c4694009810a00244284085801202cc04280090112021c4224089811a0224045835f0ef6208c9d888f10b662402046c8f90b822402043c52311090216423852311350026480805101660224046808b016a51741b680af23f200241478085034e3fb2042d45d0d9e0314a2e80af06da47e414795670112022c65780850a162bf429d95631f923fac04580891fd2021c2d8861d02663fca043c089011603cc0e18fef1ece0fec781882b02d63fc2042c6cf28ba069c0664009a8ba02bcab38871010e022c00493d91eca277c042850d0a16472c0e18f6b291e3d1426388a5121a223448e891712260dcc2ff816e810b3d94008c6cf01890026004808d010e517405786cf010a3e4c0618f950aba35747c584bd00223d7c162885f0159004604680871f1602c405f80bb017a18f400840c3810e0234004836d28ba02bc8fc828b1ede559c0e38557002a3e447cb862b11f10026a2e80090112021c0618f53038e45f47a680cf002a2bf47aa8f570fc23d42067d45d0d9e03362ae922b244212dc28840c5a66a4a22061d45d0186143428591cb0386523ca2e86cf015e472cab38fcf22fa48c4043843d0786481c47880c511b203342d28f4a819b021c25f84c71f1903167b08f9b0b323e3a061d1fd22b102be046808701161ab46ea80c31b0202bc6c740c3a356375205ac00310d202240458855111244dc0fd85bb11d102ce03a8900815f47f48ad40ada8ba21c445688f311d2230c6a983cb0f7502ae0018ac8814f000c56c4031827a00c2050cb851d15024e049809501a6035488440318062027e6d08da30d8100664ad801913c501d603a85c503e101d62e280750e3e026e02881c9109901d603a86d11c8e451c88c8fb31f763ed41fe8c2f09823e740bb816080eb01440e780750da21aa4332811d1af616cc04b952c80eb17043688e4700ea171404d8ca70b76328c6178c9d00920e045cf407580a21b442dd85c50b821aa4332811d1af607240e784c302a23b6c03a858115f5026e04b91471455025e0e480508057014401581c300a200ac34f938b182e498404b920d0b724e842ff81c9273e4ea42734097a4c2491440686f3100e1f9c33e869f18824e2c2b18e19089604dc92880b70b5a4d3a015c097005627fc2718a250a4631ea015c0970056158c141802d230d00ae04b8051050610a42dc885b0bfe1a7c62090d7039e00aa04bc0970b7a285a04bc01b286a28840fa92568123395c575408f80062ba2041c3b70f123bfa03ec6950d3e17142dd80af0d5e1aa203cc36d019901ae03587e8809301248c6407786f2484c987404fa48a17fc98c880d0a42435c98182ad0a461bcc027862c80eb3b6c1fc83cb01e2280c0918ad880d71aac035406f836652c2036c3f90439019e25886cf1a7d01961b9815880b330d402ac5bb187e30f403481f527662e2a029c2492765013e075845b026901262b08601103a207c41087d50f7a1bcc864885707f618b2022c68d0c020de49aa40418d46201c40687590de600ce86380d7261900c6a7482291db500b60fa801a80574e140cc8282804b06f41c3401d8ae220e200cc1231565003e00b8aea801b19fc28e859c800b039c6e58039102d00068158001001e001420b804e800b3c2402980411f5600dc002800d205a40ac0158304801f0014815800d205a01047d5802b205e00941aa927f0e0a003c78480370a01003e006902d000a40ac0128019001e070c020801d1f550096000902b07f2013c4bb400f8032066c0078f5d034e06bc81780011c3e388401280e901d63c24812921102725062012c0010056) (q (ReplayFast.packedGroup 6 0x15632d8374805319dc33a81fc8047195432e802900460d3c1d18058804700a411c80228053091412780230b6a002402f80d50052015202fc05905420602018c6770d7a1ad433a86bb0cf200c202cc0230b5e008c32c80590e9e091402f885d2409017e01185b500be002202cc06b00b20bac1ca406b80b226dc73c405980b216bc0114059804608e42da800900b2017e127805480b303fc01480d5093d00a632c86551331008e02f8029048a0164035802300a101be30e89e71d2501ae32c86550cba19d435d82c123060b0c1a78b1d13ce3ab2011c6750cee017c12580290046171c03b90fa80b319d433b805f049600a401182450b8e01bc32c86550cba1aec1608058805319d433b805f0b8e12ec35e867905e200a4044813d00a2466426c402980d6092c014406b80be092c17882f5129619dc33a85c70d7a1ad435d86791bfe21bc03584bb023a0222035c09f00d604f203bc2f705d6049a037c01b00d71364028405f849e017a033c04b0111017e33b8d5b0c8a170c743800908123a7a02cd183069e004a02acd5b004f3a1c2018e7e80471af435d81090e9d002601185b30011008e61b8c3f00aa008c0138009000629042e08c3b00d62b1c11889ce80ab00242e0805500ce0e0418580230d0a165461d86010242021c40e881f0ece1ddc3f3877124a60b845b1805f067e0d04021819f020a078411281b300a2016427d806f07d61cdc2b28eaf01420ee4a9f4059905e016453a4067804629c44f48077187618042ca8b8f00b30db401380090cea1b3c03c806723f1015602a807718750156011800900aa2934533802300aa01ec52b40558c0218a42ca8027001219d402a805906da01e436080678c3a3a5202cc027001219d44fe80591612278403d86ad1d9a2c8202ccdc10011015600486d10d9e2e3c03d90ca8047015403b8c3b0046002402c8d3d03f60c241868b090d2a0d8202ac00300ee30ec30080230d0a00245588abd00aa451c563405585b25052011c02300ce30d40018009264e015203bc5c10011008e00480450045015603a8ac6804f009c04d86bf0d62002404185850be217dc61d8c3500062b1c55e8ad715d62b3c03b8055156202343ca405580aa0022046c2dd0bfe0dcc3448313261e021c8c88237103a3f040f087e721f202f420f936880ef020c2fb802700062b5c04d8ac7157a0dcc35f80090d62161461a8c3b139201da041c0270012000c55e8a4115ae170404d802700062b1c1b9800918760b641cd878721a64ec403bc5b315a9019e2dd8008804f002401385bb1869009e0048023004e019c53d809b01062f8a033c09b00ce2f64004802300ce009c03b8a6e80f751249d8407784b2019c30080090b66309a033c0090046019c28f8027001201dc2d9807b011a03163008258811b00249b98c4e80f700249b98a7680ef009c53882d903f62c9c59b406781362f6a013c02700a1015634a807a804f009c9b98008804f1afc00486b10b0a30ec2f8809b004e2cd46168c2900ee2f62013c02703862132013cc3f12f21afc00486b10b0a2cdc04d8009018a0c2c00480270a3630bc0338c30804f0de418140238b8230ea004cc3d0046000c0048c350426013c40387d5004e05045754027987a008c0048c35004e0adc3b694d714e219f40fa8c350426013c40686f3100e1f9c3ea8c391d8a3084a3a844b18760c442e84027986a084c02788070faa317c0978ec4801330f4011805100aa16e461d800310ca2bac01389cd00122b5a013c1c9000609d45208aeb0b7230ec56382d910fa16a456a402380a230f40a38017187e30f4011808d17d22e2a011cc3d0006037c07280230b7230ea011c04f101a1bcc4038759004601a40fa8033004d03962be8059187a000c13a8a40804f009c56340df8b72037c61d80e5187a1c3459b40e5987a000c59b806903ea08441e48a4081bf30f40018b3701be201c3b380e500d207d49298ad281cb2cdc03481f524a62b1c56780dd27e9037e59e8c3c81b7070c8cc40d783ea0292069c599000100b6016924c813b0de440a405380a62fe42d4808da47201445fb8be5011a03145ff804f101a1bcc40387e7013a014c5fc8bfd01a62fc4340800301ae2fec70c9475023d035e6008ac901560db404e8bfd011a03145ff804f101a1bcc403877700a62fe445092a117e62dec9d981f51206094c1338d5902fa144c43f40d380a62fe4a8092a2818b014c2d98bf88157014c5fc85b3018a2fdc5348bff29ae02aa062c0530b522fe2029c053018a2ffa056c253241d02a6075845b0159014e5bd8c0101522fdc00180531591031605485bb17ed02a6600808d013a2ff405d8bff015217145ed40bb8c02158419d804f001a477caa1927521ae203410d87b70de6473c42b92c508b203ac05d40a98ac202745fe8601018902360548bf901a62fdc0468bdb013a2ff45f2836b08fe222c60040d3819e16ec5ff40cf811a2f6c0548bf9164a1a3435188070faa2f943ba8bf7000601a40a58ac8815302345ed85b317fe033c5fb836b015229a486080aa815302745fe80cf17ee02345ed85b317fe2c943418be508fe3824169836b1c3a07d41148c010d46201486980130152149405292a2819f02ac2d98bff05ce2c92062d47b17c902362de808c815326dc8a8408d8b8a2ffc5fb8c01011a16d45fc408d813a) (ReplayFast.packedGroup 6 0x3a7a006c051001a008c72c85fb000a1af435a86750d76157407a806b002a149471d802b049a37fc14e8279152100ae0028e8b0caa196c981926124ba019c26b400d800a105c237800501f2127c31c8e871d16003473f4027880e0022006c4010017170c00440058076170c01780230016356c2bf80270012003400286770caa197433c82510b6a00ac74380010c560aac749803f006e1bec37e91c3155200e47478bb5069e00c40cd80350fda06ac1c48d8704ee52d201ac6bd0d6a1aec04f8047006a058201cc45b0071011e00086550cba36f41a9810302ce13144008e78806f002c0138d5b004615fc35e86b50d7650740388d87006e1c4404f403f80461af435a86bb07320eac5da8e8f08b600e437d875d283a01c416f8d87006e09dc8b2809e8073017440580b11bb606ec1c58dbd291e00d625d80888057008c2bf805d0cee1af435a86790cb6059494c86fb0e06475c01a83990756070474380010c560aac74982df176a00ac13b8e8f0a1e0e2422d81971016376a01ac0530df6469c8db82d905ae3a1c000862b1d2601440e693eb176a005473c8e3b03c61d1c1b89264805f19e457680230016356c2bf802700120034002825103ea16d400082ab005e059494c86fb234e236c1e48227010a452c0f2402f8cf22bb433b86bd0d6a1aec017809f006e236c6758cdd257e331a017c6770cf2015c09f813d071206ac13b80351b0d00ae01186bd0d6a23b41d540278cee0fe401394f30016009c6b584071add009e00580268053070c028400d80463962002c00b1d0e0904011800b1ab615fc01486770cea171c1fc800d0e5239646ff8e3b0056001474985c90c39003633b86750b8e0fe41108023046a39646ff818d0e0a1e6c01f800d04f238ec028854d091a3a4caaa8fcf08aa0a64741400d831a1c143cd86fd0e7a1bec8ce8039004639640069049018e2e32006c0390046396432c86bb0c563a4ca228fcf1d0639fc97e800d005e159c100403f8cee19d42e383f91bfe063437d8791233a008c72c82350cb21ad435d803f0b92283c46d862b1d2655547e7847500aa3a0c73f8e8f26820d5473e84bb0e7e21e201fc67500dd00a66ad800b005100ae01c86790c562bb41578677209207ec66340298b6a009c004400b801600ec247805080173a2c6ad803b07f2002c014803f0822011c02c807300b6008c35e86bb053a46748d3807700be19d476e80831c4a385c1f993e3000a09e425d8e330b9255042ab802b153d01de6fa80b91bf1017e7318e1b1cc20ebc02f4059805200ec0058d5b007e1044023805900e703f445b405980b2016e37d83f928a201ca02cc2cb08220fe48ce805b00b2390472283f327c60ebca5284bb1ca20fc47248467012a217c17d8e5480b70fe47038e05294a4f8c7058e11012a097202cd19d00ba0fe401181e100b2398c73083af07e602cc25d84c1020236e41a4816280b30fe432a86750cb6039c00282a904f201c42e4870323ae0b7c1cc91a30b6a135c0158cd0807f0144014800b0076165404380230cb21aec24b805b116e179402c803f0596094202dc03b092e356c00580290046196432a86750d76196c268805b116e217c2f282cb00ee00ac07389e71ce9021e2ca892a8107008c7318edd1c4d002e00585b5007501ce1fc802300e201cc041816d0e22367202fc1df1ee100ee33b8009007635bc76383ff07ae3ad201dc0090cee00ec6b283fd29e500ee004867708163b4a005c03b0052016c02886b50caa00a401186770cea196c2e383f90e7e1344023808d00be002c7088e711d960ab404381b9036a217c6e68def0dc23712043c0231ce2039c0388aa5018608ac2338ed91dda188430e80931ca1002e01181bd001639847588eb501ce0ab423284bd0199017e0118e5d00be039c401400b804606f40058e6d1d8e039c15684650185002e0de805d0046002c03886fb233a4f8c7318e07055a021c71c8ecf1d7e188430e8e4501271724002400b8046039c0418e630e2212f40058d9c811b008c6ab8d631abe35bc6b28d73055a12f4031846527c606f40059217015e351c07187111a85021e0de84690185020e01180e701c2360a03bc3f90c3a00a432a86750cb6104402384d100e21bec8ce807713ce00ac76387cd1c5d01de7678ee91d763bb41d7881a80bf3a5c74d8ea527c63aa202dc6bb0126014402cc6bd00460d0c32d94130cea19e406d801b0275011e03b8d63008e353a01dc55700a100a6014805b1cf900a66ad8029048200040118e5901ce3a4c33b86590caa19d43c98e7f07f21f32014c0230482195432e8e591ab6000473f80e700760ffc1d7800928a216d437d86fd1d1646749f18e8f176a0d3c73c80290c4238ec3078a61067a04046de816309761b9404440299d16356c0118e5901ce196c7418b83097613046de8dc50a2a4ca2011c0591cfe008c00484031d0e008c014805e80ef00ec01c8e0480bf191442e88fc8053196c41b40238046195432e824524ce39e41a789b68047017c0e78655074605941fc80230cba196c73c806b1ab60914125834f000237fc0ef803900e61bec8d393d71b7a37144e5854500523a3a035c17702f236f473f8e8b0982022202fc02305a619d412785c30b6a356c745805f016e2cb44cb954324c1017e35e86b50d7605ac0b68dbd1de6027a02cc24f1ab5)))) (q (q (ReplayFast.packedGroup 6 0x494c9268b0c8017003c0058229001a084c02886ab0052026400a937b192e2fb435188110f1e416c5cd4015801e002c04c801516462fbc00682130be22de4a3e801d17d50056007800b0452003410985f106da172413b801516921a0c3518807100a20443ea87770ede1e3c5ce90671ee6537a00ad24510221e3c007800b013a416c585400f801e002c04c89b7001602640678021100e2014408877721a61e3c28d839b00220b4c00a803716b50056114800d042617c433e80652206438429280d6801f002c04c80cf161a0f345d7400b8016013c40290d3101a1bcc40387e7001a09dc0078c71118231d433e8b91002a31bc98c930525ea17fc6d2952905524ea400f4015802a17ec0154015801e002c6388c75017631b40068b91009e201c3bb94e104a600545b180a6802b003c0058c71172231d405d8c6d009e201c3b3836f06e6014c04b801b002a07d4012402b801a003c0058c71172231d4460804f100a434c40686f304ee4ea486b91210c5a4b1c156801f837a02fa007c00d04520db4005804f100a434c40686f3100e1f9c13b8003005a146c00880510392036c029802f0eda07d400f81f9001e221c5d7803f175200ac11c8699009e203437982d30c5e17ec060400f809e20443c7800b0452000c00680510392014c017876d003e07d41b680db0a360044356802d101a1bcc5f4803b0be2003c015403b809e201c3ea8cd9023e3b12015c36d000a240c0528131005500be114804f00a20724029800310221e3c578905b157d00b6114809700a600b45d38be919a500b61148003001a0db402788070016014406d851b0022203437987d51daa36cc22781f5003e02eca7a863319b20b4c2f882a50dd60294051802b84ce489200fcbab17d23372005c003009e201c3ea801f03ea395c005800d0ece01443698053005600149e38be9175100ae10a801f8016007c00880530a36083463a401f801a006c1b685f500560142005c01f0015009656c924d1721007e006836507f200940fa802f0006013c40387d5003e0242012c6d505fa0d942fa801b054a07040e4808a803f1f5472b896307c1003e169801f073e014a006c00d0132009400780510006013c4038767002e0724575802d14c5003e0018025001a0264027880700a20edc007402580a2003404c804f100e1f5472b81f50392006a006c03b29ae0034012403b94d20114001803a808b2fa452d403f8cfa4c6498292f51b4a54a416e81bd08b61c6a006c229008a296c006804f008a00fc0294045808e0edc022403faa762a4a006c0470afa00341098051092a1aac2f685ad0da63c1401f83b714aa021440290d3152635e42ae40478afa201c40e804f001a014424a85ad0da64b7c2ae92590a4a334c53286c8808b000c01fcaf100a62fa455f4025807e013c408878f00062bb45788053004a498c521403f8afa00340018aed007e26dcab085b515d100fe5668037157100ee54994d715e100e627f8010806f0f343418baf06e23582019c5ff07363fec3c4878d0c961f9c379825480633cc420c8008800b001403c402f800a28ba015c005032900a6002900a803f00141d44019805207d40018009003213bc9ca83c912b500660188029003e000c0068009006607d401581f526c607d4353880d0de600d43769203241600640178b54806b0f245ad4033803e000c57686a7101a1bcc006800915e22b6409285a915d100c6014800d042200d401481f5003e000c0188053006a1a9c40686f3100e1d64009802903ea00340198a93006a1a9c4038759101a1bcc009802903ea0034019880521a6000c52783c90e5a16a452240358d3e007c009802903ea003400481a112de2164036867d008100c6576802ba4162d5a014c0690019008692281550d45007e2dc800d80060024006802b248a201486988070eee1f5400f8021002600c40148b3f0be23af40328b0c806300ac1e6802080570034015801f004208a400981730d4e201c40887770f1e2d6c57894d70eda2a4c0fa85f106da537c5d7402b801a01440e1822880530cdc5594021803e014a006c021005200345a84021803e0024a2f80208047000c573402199962d448ff8052803f025c00f8099003607d41e48b50803f01440e4801f01322762008c02b00ea4a8c001928b004200442dc8caa80230044010802b0b4e32aa008c0210076004494b8cb1195a01145a6402180620084008929719620314656401180a200e40088a9900564a5c0108a9b00622a7401b86010ac251ec53f40218b6600aa008c039006a00442e2802a80230014004801100561b3c01180790b82002494b802106f22d9c5a1842316c90086004802b252e16cc658804925390046002802b0d9e008c03c92971a062d8463e868906f200442fa8d050bfe11fc3f94011800a00ac367802300f20db41cc91f90022008201dc0350e8a00e62dd802a806f17140044035a6e600aa018c5c1005700ac9519291252e2fa45d0401da48a201c3bb8e65003a5322017c0dd00a100ae02881c9004500762fd801c8047319c2918a12802b52e4a888699220e4ce2006c0030452006c0fa83c913b10016002802b0096001400a80811d16003432a86750cb616d41238e931cfe135c011402b800a00540408e8b001a19d404484bb0b6a091c7498e7f0047034c596401580123a2c33b8e7f07fa) (q (ReplayFast.packedGroup 5 0x428430e85c9004a0b24167904b20fa01841bb8890804b002c19d8625124e05dc4e84023800a427c0089093006e00bc78d90891ece01341278f7b0b82091c126846120c6000480682232141008601080190046012c67e4023800a008c8bb80508047008478d8ef3009e3ee2010c00500420cec0b285c50fd63d9c123824f201a3dec000807f20c5008600280f502ca00848bb85c502c250ac7ec8a3f1f710086005800528323f6484f81691f721714025401f800a4dcc028401ba2ee001200cc5c50009005e2dd8004802b005400b8f25006a42ca00bc02f00763ca200ad0ab1e4600dc85340139e2641fc01b9078802316cc002400f8b820012006cf1d211600ec84a4005800a002e0238050800b008400780030052004c00680110032005400286d90036002c03d802506e6005c01185f10eee2d8c0e3825301b2538200cc01f0056002c2ff80550031007e00d80290016005c00680190026007c186836d0bee00cc16980ad020d00a600d800b05b2014c00692631b761e340fd86f3009200aa005c0110015008e3c4905a8023008c00980110041008e00180170b7200ac01181fb1ce60032011c5c30b72008a008c01900a2146c008802880ab158c02a862d23a21fd4225939680ab113c44f40538006005a027c16d213d012e7ec909f02d6446478d40498b520bfc0124047839201d401040459ef6418c13f900c80130f8c004404187ca002201fc3fb001100f6200800880770ffc00440398806002201bc405001100d62058008805f0ff4004402d881a0022008c6ad0021002e0058cda8057002c664402580163342011c00b03e50086005923a803f002c9ed401d801613d200dc00b17fd00660058c72802f002c57740158016335a009c00b1521003e0058cde801b2eb4005c00b04ea0032005c00b199600540058bf716522da2006c0510036000c006800f009e201c3b38249278d003e00d806903ea003401a800e801b003c00d80190026014c00b806903ea47940064019803616a40098053003600742de81cf0031007600d85b902664c0c29290d706de18740098053039203b41a693bf0a5e3ff428880388027006c2dc801d003616a409993a91756435c1be837b2606491440686f30f6e201c3f3839900260cec33e930d1c1a18b44298a8b151a02a42b294a31a22173a00ec01b0b72006c03481f5001e19f49d98a5b00822eaa00dc00b002a2fdc665800317d200f200ac0970016285a007c27d00062bc40288003002a09d4521800f15da006c575931905b20724029401b8006003c576801504ea290c06e80ab05b2550c2d4808e802b000c0058ae6801f002c2dc8022801b) (ReplayFast.packedGroup 4 0x64010800b02ee05e4127824d048e004c8328fbb01d63f6c0108011001e001c84a892b2aaa116483f88bd05664132009c0190042005c013803d07ae4212005c00b1e3a00e484a400b805a00f478b4005800a006c028400580160064001802b0076032c00281610025002e0258019002e000c02381610052071c012803f2a6a01340248ef7001500a600c804b002e00a407a83d70061012e00c800f0705004e01280170006004ca9a801480273bdc00580128093012c024802d007a3c92025cf27216200dc85b40499e5200e4859403f8082012485990b7007e42aa024c049216200bc8544049804e00f4853401580820052002c07d0009011e9b98004808b558c002400b8016255a020c00b136d00ee00587d88067002c887402b8016076a014c00b03a500960058390804300142e280050b660082011c1f100090086002909f0046424c01b802f1e3642241279063004a16ec123824d0e9a0004806909b004200a483e82cf058e428482585cb0b324a12010c00b213e00dc78d802300420cec0bb839513a1008684f80371e36093c83180010046086c3a49115004205dc0bc8fd91f7213040a74029876a05dc0bc8fd901923ee2012c005213e00dc78d85c1049e3db47bd9063004609348068045048e000415581df09e20bbc48a8f1f0082))) (q (ReplayFast.packedGroup 3 0xc0e18005121605ec123800100163f4c83b833d1455002e00c80228007000c00b801900164464002890b0029002ea4d953503862562002c019001e0e0c0024007802e0064003800903861534007873302ca3f5484b84bf001605e47da93ef0e5e1e7c00e400b802e000c0bd8f17006a002c84240098386006c01980452936002478b80352109002601780371e29001e0e1801b0032003c399801721464254009800700660114a4d800c800f018c00c80111fb606ec2638c9f0012001a009c019002e000c88c800d0017526c4ac40079fb605940bd8fbb049a091c08193f1201e000439381df008602d2002c00502ca) (q (ReplayFast.packedGroup 2 0x4e940038021007a00b4842804d1e2d001e399846f07ae401a001c001003600144858019001e000c0178027274a0084399846f212e4264361907880070014485804120fd0006002890b0386000c004817b0002091c00388bd1455001e00c802f004e001c01040098036006400b817702c6526c004800c8003) (ReplayFast.packedGroup 0 0xf8051000a242c00c80170002000ca4380050036034400c8017001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40743 : (runProg 6 (evenMask 217) (s40743,get4 s40743 0) p40743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h79 h80 h84 h92 h93 h99 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s40743 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3839,Z7369,(R u1 Z3 1)⟩,⟨(R Z887 u20 20),Z5000,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1823,(R (R (R Z5616 u42 42) u106 106) u127 127),Z1823,Z1823⟩,⟨Z2830,(R (R Z6364 u28 28) u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u84 Z187 84),Z4364,(R (R Z7738 u28 28) u92 92),(R u84 Z187 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5261 u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2044,(R Z5728 u102 102),Z2044,Z2044⟩,⟨(R u57 Z3021 57),(R (R (R Z6544 u28 28) u92 92) u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,(R (R Z4583 u42 42) u106 106),Z387,Z387⟩,⟨(R u84 Z1225 84),Z5405,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u46 Z2300 46),Z5821,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3355,Z6758,Z3355,Z3355⟩⟩,⟨⟨Z606,(R (R (R Z4849 u42 42) u102 102) u106 106),Z606,Z606⟩,⟨Z1566,(R Z5516 u93 93),Z1566,Z1566⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6056,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3609,Z7001,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3884,(R (R Z7568 u28 28) u92 92),(R u65 Z26 65)⟩,⟨Z917,(R (R (R Z5020 u42 42) u106 106) u127 127),Z917,Z917⟩,⟨Z1876,(R (R (R Z5653 u42 42) u102 102) u106 106),Z1876,Z1876⟩,⟨Z2874,(R (R Z6412 u28 28) u92 92),Z2874,Z2874⟩⟩,⟨⟨Z272,(R (R Z4432 u42 42) u106 106),(R (R Z7762 u28 28) u92 92),Z272⟩,⟨Z1126,(R Z5302 u127 127),Z1126,Z1126⟩,⟨(R Z2080 u102 102),(R (R Z5757 u42 42) u106 106),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6580,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z446,Z4630,Z446,Z446⟩,⟨Z1288,Z5431,Z1288,Z1288⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5851 u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3415,(R (R Z6847 u28 28) u92 92),Z3415,Z3415⟩⟩,⟨⟨(R u46 Z661 46),Z4872,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u80 Z1635 80),(R (R (R Z5543 u42 42) u93 93) u106 106),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2646 116),(R (R Z6130 u28 28) u92 92),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3647,(R (R Z7058 u28 28) u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4046 u127 127),(R Z7613 u99 99),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5196,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1922 u102 102),Z5672,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2920,Z6462,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z311 7),(R (R (R Z4513 u42 42) u102 102) u106 106),Z7841,(R u7 Z311 7)⟩,⟨(R u71 Z1163 71),(R Z5335 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2198,(R (R (R Z5773 u42 42) u106 106) u127 127),Z2198,Z2198⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6632 u99 99),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4707 u127 127),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1364 u28 28),(R Z5455 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2438,(R Z5872 u127 127),Z2438,Z2438⟩,⟨Z3495,(R (R Z6891 u28 28) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u80 Z796 80),(R Z4926 u102 102),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u65 Z1703 65),(R Z5566 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6200,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3716,Z7139,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4248,(R (R Z7691 u28 28) u92 92),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R Z5230 u93 93),Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z5705,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),Z6502,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4562 u42 42) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1204 u20 20),(R (R Z5373 u42 42) u106 106),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2249,Z5790,Z2249,Z2249⟩,⟨Z3320,(R Z6676 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R Z544 u79 79),Z4808,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5482,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z5996,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,Z6968,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z817 1),Z4954,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5591,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2761,Z6264,Z2761,Z2761⟩,⟨Z3787,(R Z7258 u99 99),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R (R Z7522 u28 28) u92 92),(R u1 Z13 1)⟩,⟨Z895,(R Z5007 u102 102),Z895,Z895⟩,⟨Z1831,(R Z5631 u127 127),Z1831,Z1831⟩,⟨Z2839,(R Z6376 u99 99),Z2839,Z2839⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4383 u42 42) u93 93) u106 106),(R (R Z7743 u28 28) u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R (R Z5271 u42 42) u106 106),Z1105,Z1105⟩,⟨Z2052,(R Z5732 u102 102),Z2052,Z2052⟩,⟨(R u57 Z3031 57),(R (R Z6552 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4588 u42 42) u106 106) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R Z5419 u93 93),Z1235,Z1235⟩,⟨Z2332,Z5828,Z2332,Z2332⟩,⟨Z3373,(R (R Z6808 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z620,(R (R Z4859 u42 42) u106 106),Z620,Z620⟩,⟨Z1578,(R (R Z5521 u93 93) u102 102),Z1578,Z1578⟩,⟨(R u116 Z2589 116),(R (R Z6064 u28 28) u92 92),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3615,(R Z7012 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3990,(R (R Z7589 u28 28) u92 92),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),Z5031,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,(R Z5659 u102 102),Z1893,Z1893⟩,⟨Z2878,(R Z6424 u99 99),Z2878,Z2878⟩⟩,⟨⟨(R Z295 u102 102),Z4464,Z7771,(R Z295 u102 102)⟩,⟨(R u7 Z1132 7),(R Z5306 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),(R (R Z5761 u42 42) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3120 u92 92) u108 108),Z6590,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z461,Z4644,Z461,Z461⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5437,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2404,(R Z5856 u127 127),Z2404,Z2404⟩,⟨Z3425,(R Z6852 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z683,Z4876,Z683,Z683⟩,⟨(R u80 Z1652 80),(R (R (R Z5547 u42 42) u93 93) u106 106),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6148,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3661,Z7086,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4082 u42 42) u106 106),(R (R Z7646 u28 28) u92 92),(R u65 Z62 65)⟩,⟨(R u84 Z1008 84),(R Z5208 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1928,Z5680,Z1928,Z1928⟩,⟨Z2928,Z6470,Z2928,Z2928⟩⟩,⟨⟨(R u7 Z317 7),(R Z4525 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R (R Z5342 u42 42) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2210,(R (R Z5777 u42 42) u106 106),Z2210,Z2210⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6640 u99 99) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z503,(R (R Z4774 u42 42) u106 106),Z503,Z503⟩,⟨Z1384,(R (R Z5463 u102 102) u127 127),Z1384,Z1384⟩,⟨(R (R Z2452 u79 79) u127 127),Z5960,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3503,Z6911,Z3503,Z3503⟩⟩,⟨⟨(R u80 Z800 80),Z4932,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1718,(R Z5577 u93 93),Z1718,Z1718⟩,⟨Z2719,Z6216,Z2719,Z2719⟩,⟨Z3732,Z7176,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4275 u42 42) u106 106),Z7697,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1056,(R (R Z5237 u42 42) u106 106),Z1056,Z1056⟩,⟨(R u7 Z1997 7),(R (R (R Z5710 u42 42) u102 102) u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2959 121),Z6514,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4567 u42 42) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1208 u20 20),(R (R Z5377 u42 42) u106 106),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2259,(R Z5795 u127 127),Z2259,Z2259⟩,⟨Z3325,(R Z6698 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z550,(R Z4812 u127 127),Z550,Z550⟩,⟨(R u126 Z1544 126),(R Z5487 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2524 57),Z6008,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3566,(R Z6978 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z845 65),(R Z4967 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1777,(R Z5601 u102 102),Z1777,Z1777⟩,⟨Z2770,Z6272,Z2770,Z2770⟩,⟨Z3805,Z7335,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,Z7531,(R u1 Z17 1)⟩,⟨(R u84 Z903 84),(R (R Z5012 u42 42) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u116 Z1856 116),Z5640,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2852,Z6390,Z2852,Z2852⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4392 u93 93),(R (R (R Z7748 u28 28) u92 92) u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R (R Z5275 u42 42) u106 106),Z1114,Z1114⟩,⟨Z2062,(R (R Z5742 u102 102) u127 127),Z2062,Z2062⟩,⟨(R u121 Z3046 121),(R (R Z6560 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4603,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1245 57),(R Z5423 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2344 u110 110),(R Z5834 u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3382,(R Z6835 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z632,(R (R Z4863 u42 42) u106 106),Z632,Z632⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R (R Z5532 u42 42) u93 93) u102 102) u106 106),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2605,Z6084,Z2605,Z2605⟩,⟨Z3620,Z7022,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4012 u42 42) u106 106),(R (R (R Z7593 u28 28) u92 92) u108 108),(R u65 Z34 65)⟩,⟨(R u84 Z945 84),Z5036,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1908,(R (R Z5664 u42 42) u106 106),Z1908,Z1908⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6436 u108 108),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z4478,(R Z7777 u99 99),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),Z5315,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2121 121),(R (R Z5765 u42 42) u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3197 126),(R Z6602 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z472,Z4656,Z472,Z472⟩,⟨(R Z1336 u92 92),Z5441,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2417,Z5863,Z2417,Z2417⟩,⟨Z3437,(R Z6859 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R Z703 u110 110),Z4887,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1666 1),(R Z5551 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2700 116),Z6172,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3689,(R (R Z7128 u28 28) u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4119 u127 127),Z7652,(R u65 Z66 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5218,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1937,Z5691,Z1937,Z1937⟩,⟨(R u57 Z2947 57),Z6482,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4548 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1177,(R (R Z5353 u42 42) u106 106),Z1177,Z1177⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z5781 u42 42) u106 106),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u126 Z3303 126),(R Z6652 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z519,(R Z4785 u93 93),Z519,Z519⟩,⟨(R Z1390 u92 92),(R (R Z5467 u42 42) u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u46 Z2456 46),Z5976,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3519,Z6924,Z3519,Z3519⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4942 u42 42) u106 106),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1736 u42 42),(R Z5581 u93 93),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6232,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3757,(R (R Z7248 u28 28) u92 92),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4314 u93 93),(R (R Z7714 u99 99) u108 108),(R Z164 u20 20)⟩,⟨(R Z1073 u93 93),(R (R Z5248 u42 42) u106 106),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2018 71),(R (R (R Z5714 u42 42) u102 102) u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),Z6522,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4571 u42 42) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1213 84),(R (R (R Z5381 u42 42) u106 106) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2263 u42 42),(R Z5806 u127 127),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3333,(R Z6724 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4818 u93 93),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1554,(R Z5502 u127 127),Z1554,Z1554⟩,⟨(R u121 Z2544 121),(R Z6016 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3575,Z6987,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z856 65),(R Z4980 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,(R (R Z5608 u42 42) u106 106),Z1788,Z1788⟩,⟨(R u126 Z2807 126),Z6284,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3824,(R Z7339 u108 108),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R Z7542 u108 108),(R u65 Z21 65)⟩,⟨Z907,(R (R Z5016 u42 42) u106 106),Z907,Z907⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5646 u127 127),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2863,Z6404,Z2863,Z2863⟩⟩,⟨⟨Z267,(R Z4416 u93 93),(R (R (R Z7753 u28 28) u92 92) u99 99),Z267⟩,⟨Z1121,Z5286,Z1121,Z1121⟩,⟨Z2076,(R (R Z5753 u42 42) u106 106),Z2076,Z2076⟩,⟨(R u121 Z3059 121),Z6572,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4614,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R Z5427 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5844,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3388,(R (R Z6842 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R (R Z4867 u42 42) u106 106) u127 127),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1606,(R (R Z5538 u93 93) u102 102),Z1606,Z1606⟩,⟨Z2632,Z6120,Z2632,Z2632⟩,⟨Z3641,(R Z7027 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4030,(R Z7601 u108 108),(R u1 Z38 1)⟩,⟨(R u84 Z952 84),Z5047,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1918 u102 102),(R (R Z5668 u42 42) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u116 Z2910 116),Z6452,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4498,(R Z7793 u108 108),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R Z5326 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R (R Z5769 u42 42) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3203 126),Z6620,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z487,Z4684,Z487,Z487⟩,⟨(R Z1340 u92 92),Z5446,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2427,(R Z5867 u127 127),Z2427,Z2427⟩,⟨Z3446,(R Z6866 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),Z4894,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1677 1),(R Z5561 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6190,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3696,(R (R Z7132 u28 28) u92 92),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4236,(R Z7678 u108 108),(R u65 Z70 65)⟩,⟨Z1032,(R (R Z5224 u93 93) u102 102),Z1032,Z1032⟩,⟨(R u7 Z1984 7),Z5699,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2951 121),(R (R Z6494 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4555 u42 42) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1197,(R (R (R Z5363 u42 42) u102 102) u106 106),Z1197,Z1197⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R (R Z5785 u42 42) u106 106) u127 127),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R Z3315 u127 127),Z6662,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z535,Z4800,Z535,Z535⟩,⟨Z1461,(R (R Z5471 u42 42) u106 106),Z1461,Z1461⟩,⟨(R u80 Z2490 80),Z5988,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3528,Z6953,Z3528,Z3528⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),Z4946,(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5587 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2751,Z6252,Z2751,Z2751⟩,⟨Z3780,(R (R Z7252 u28 28) u92 92),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4330 u42 42) u106 106),(R (R (R Z7734 u28 28) u92 92) u99 99),(R u84 Z181 84)⟩,⟨Z1077,Z5253,Z1077,Z1077⟩,⟨Z2030,(R Z5718 u102 102),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6534 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4579 u42 42) u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1221 84),Z5390,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2267,(R Z5816 u127 127),Z2267,Z2267⟩,⟨Z3341,Z6742,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z583 80),(R (R Z4839 u42 42) u106 106),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1560,(R (R Z5510 u93 93) u102 102),Z1560,Z1560⟩,⟨(R u121 Z2551 121),Z6036,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3594,(R (R Z6995 u28 28) u92 92),Z3594,Z3594⟩⟩,⟨⟨Z873,(R (R Z4992 u42 42) u106 106),Z873,Z873⟩,⟨Z1818,(R (R Z5612 u42 42) u106 106),Z1818,Z1818⟩,⟨(R Z2821 u102 102),Z6354,(R Z2821 u102 102),(R Z2821 u102 102)⟩,⟨Z3829,(R (R (R Z7358 u28 28) u92 92) u108 108),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R (R Z7491 u28 28) u92 92),(R u1 Z5 1)⟩,⟨(R u84 Z891 84),(R (R (R Z5002 u42 42) u102 102) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1825,Z5621,Z1825,Z1825⟩,⟨Z2833,Z6368,Z2833,Z2833⟩⟩,⟨⟨Z189,(R Z4366 u127 127),(R (R Z7740 u28 28) u92 92),Z189⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5268 u42 42) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2047,(R Z5729 u102 102),Z2047,Z2047⟩,⟨(R u57 Z3022 57),(R (R Z6546 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4584 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1226 84),(R Z5407 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 Z2302 46),Z5824,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3357,Z6767,Z3357,Z3357⟩⟩,⟨⟨Z609,(R Z4852 u102 102),Z609,Z609⟩,⟨Z1568,(R Z5517 u93 93),Z1568,Z1568⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6058,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3610,Z7003,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3886,Z7577,(R u65 Z27 65)⟩,⟨Z932,Z5021,Z932,Z932⟩,⟨Z1879,(R Z5655 u102 102),Z1879,Z1879⟩,⟨(R Z2875 u127 127),Z6416,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z287,Z4434,(R (R (R Z7763 u28 28) u92 92) u108 108),Z287⟩,⟨Z1127,Z5303,Z1127,Z1127⟩,⟨Z2081,(R (R Z5758 u42 42) u106 106),Z2081,Z2081⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6584,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z452,Z4632,Z452,Z452⟩,⟨Z1296,(R Z5432 u102 102),Z1296,Z1296⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5852 u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3417,Z6848,Z3417,Z3417⟩⟩,⟨⟨(R u46 Z670 46),Z4873,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u80 Z1640 80),(R (R (R Z5544 u42 42) u93 93) u106 106),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2665 u99 99),(R (R Z6132 u28 28) u92 92),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3649,Z7083,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4048 u127 127),(R Z7627 u108 108),(R u1 Z43 1)⟩,⟨(R u84 Z1002 84),(R (R Z5198 u42 42) u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1923,Z5673,Z1923,Z1923⟩,⟨(R u116 Z2921 116),Z6464,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4515 u42 42) u102 102) u106 106),(R Z7843 u108 108),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R Z5337 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2204,(R (R Z5774 u42 42) u106 106),Z2204,Z2204⟩,⟨Z3231,(R Z6634 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R Z492 u106 106),Z4716,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R Z1365 u28 28),(R Z5456 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2449 u79 79),Z5954,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3498,Z6904,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z797 80),(R (R Z4927 u42 42) u106 106),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u65 Z1704 65),(R Z5568 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6204,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3725,Z7144,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4252 u127 127),(R (R Z7692 u28 28) u92 92),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1047,(R Z5231 u93 93),Z1047,Z1047⟩,⟨(R u7 Z1993 7),(R Z5706 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),(R Z6506 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4563 u42 42) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u20 20),(R (R Z5374 u42 42) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2250,Z5791,Z2250,Z2250⟩,⟨Z3321,Z6680,Z3321,Z3321⟩⟩,⟨⟨(R Z545 u79 79),Z4809,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u126 Z1539 126),Z5483,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2512 57),Z5998,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,(R Z6975 u99 99),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4956 u42 42) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1768,(R Z5597 u127 127),Z1768,Z1768⟩,⟨Z2766,(R Z6266 u99 99),Z2766,Z2766⟩,⟨Z3789,Z7259,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R (R Z7525 u28 28) u92 92),(R u1 Z14 1)⟩,⟨Z899,(R Z5009 u102 102),Z899,Z899⟩,⟨Z1833,Z5634,Z1833,Z1833⟩,⟨Z2842,Z6378,Z2842,Z2842⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4384 u42 42) u93 93) u106 106),(R (R (R Z7744 u28 28) u92 92) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1106,(R (R Z5272 u42 42) u106 106),Z1106,Z1106⟩,⟨Z2053,(R Z5734 u102 102),Z2053,Z2053⟩,⟨(R u57 Z3032 57),(R (R (R Z6554 u28 28) u92 92) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4594,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R (R Z5420 u93 93) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2336,Z5829,Z2336,Z2336⟩,⟨Z3375,Z6810,Z3375,Z3375⟩⟩,⟨⟨Z621,(R (R Z4860 u42 42) u106 106),Z621,Z621⟩,⟨Z1579,(R (R (R Z5522 u42 42) u93 93) u106 106),Z1579,Z1579⟩,⟨(R u116 Z2598 116),Z6068,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3616,(R Z7016 u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4003,(R (R (R Z7590 u28 28) u92 92) u99 99),(R u65 Z31 65)⟩,⟨(R Z942 u20 20),Z5033,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1894,(R Z5661 u102 102),Z1894,Z1894⟩,⟨Z2888,Z6428,Z2888,Z2888⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4474 u42 42) u106 106),(R Z7772 u108 108),(R Z296 u102 102)⟩,⟨(R u7 Z1135 7),Z5307,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2097 57),(R (R Z5762 u42 42) u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6592,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4646 u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1320,Z5438,Z1320,Z1320⟩,⟨Z2407,Z5857,Z2407,Z2407⟩,⟨Z3427,Z6855,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z689 80),(R Z4882 u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1654 u92 92),(R (R (R Z5548 u42 42) u93 93) u106 106),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u116 Z2697 116),Z6152,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3663,(R (R Z7097 u28 28) u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4084 u42 42) u106 106),(R (R Z7647 u28 28) u92 92),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5209,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u46 Z1929 46),Z5685,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u57 Z2939 57),Z6472,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4527 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),Z5346,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2212,(R (R (R Z5778 u42 42) u106 106) u127 127),Z2212,Z2212⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6642 u99 99),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z514,Z4775,Z514,Z514⟩,⟨Z1386,(R (R Z5464 u42 42) u106 106),Z1386,Z1386⟩,⟨(R (R Z2453 u79 79) u127 127),Z5964,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3505,Z6916,Z3505,Z3505⟩⟩,⟨⟨(R u80 Z801 80),Z4937,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1724,(R Z5578 u93 93),Z1724,Z1724⟩,⟨Z2735,(R Z6220 u108 108),Z2735,Z2735⟩,⟨Z3752,Z7209,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4276 u42 42) u106 106),(R Z7701 u108 108),Z141⟩,⟨Z1062,Z5241,Z1062,Z1062⟩,⟨(R u71 Z2007 71),(R (R (R Z5711 u42 42) u102 102) u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2960 121),Z6516,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4568 u42 42) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1209 84),(R (R Z5378 u42 42) u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2260,Z5796,Z2260,Z2260⟩,⟨Z3326,(R Z6700 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z555,(R Z4813 u93 93),Z555,Z555⟩,⟨(R u126 Z1545 126),Z5490,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2538 121),Z6010,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3568,Z6979,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4968 u93 93) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1779,(R Z5603 u102 102),Z1779,Z1779⟩,⟨Z2771,Z6276,Z2771,Z2771⟩,⟨Z3806,(R Z7336 u99 99),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,Z7533,(R u1 Z18 1)⟩,⟨(R u84 Z904 84),(R (R Z5013 u42 42) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1857,(R Z5642 u127 127),Z1857,Z1857⟩,⟨Z2854,Z6392,Z2854,Z2854⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4402 u93 93),(R (R (R Z7749 u28 28) u92 92) u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1116,(R (R (R Z5276 u42 42) u106 106) u127 127),Z1116,Z1116⟩,⟨Z2064,(R Z5743 u102 102),Z2064,Z2064⟩,⟨(R u121 Z3047 121),(R (R Z6566 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4607,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R Z5424 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2345 u110 110),(R Z5836 u127 127),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3384,(R (R Z6839 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z4864 u42 42) u106 106),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5534 u93 93) u102 102),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2611,Z6092,Z2611,Z2611⟩,⟨Z3632,(R Z7023 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,Z4014,(R (R Z7594 u28 28) u92 92),Z35⟩,⟨(R u84 Z947 84),Z5040,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1909,(R (R Z5665 u42 42) u106 106),Z1909,Z1909⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6438,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z303 7),Z4490,(R (R Z7778 u99 99) u108 108),(R u7 Z303 7)⟩,⟨(R u7 Z1143 7),(R (R Z5317 u42 42) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2123 121),(R (R Z5766 u42 42) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3199 126),(R Z6604 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z478,Z4664,Z478,Z478⟩,⟨(R Z1337 u92 92),(R Z5442 u127 127),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2420,Z5864,Z2420,Z2420⟩,⟨Z3441,(R Z6863 u99 99),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),(R Z4888 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1668 1),(R (R Z5558 u93 93) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6180,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3690,(R (R Z7129 u28 28) u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4213 u42 42) u106 106),(R Z7656 u108 108),(R u65 Z67 65)⟩,⟨Z1023,(R Z5221 u127 127),Z1023,Z1023⟩,⟨(R u46 Z1939 46),(R Z5692 u127 127),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6484,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4551 u102 102) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,Z5356,Z1182,Z1182⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R (R Z5782 u42 42) u106 106) u127 127),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u126 Z3304 126),Z6654,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z522,(R (R Z4789 u42 42) u106 106),Z522,Z522⟩,⟨(R Z1391 u92 92),(R (R Z5468 u42 42) u106 106),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2459,Z5980,Z2459,Z2459⟩,⟨Z3521,(R Z6925 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u80 (R Z805 u79 79) 80),Z4943,(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨Z1741,(R (R Z5583 u93 93) u127 127),Z1741,Z1741⟩,⟨Z2746,Z6240,Z2746,Z2746⟩,⟨Z3775,(R (R Z7249 u28 28) u92 92),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4317,(R Z7723 u108 108),(R Z165 u20 20)⟩,⟨(R Z1074 u93 93),Z5249,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2019 71),(R (R (R Z5715 u42 42) u102 102) u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2964 121),Z6524,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4575 u42 42) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1215 84),Z5382,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2264 u42 42),(R Z5810 u127 127),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3335,Z6725,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z573 80),(R (R Z4825 u93 93) u127 127),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1557,(R Z5505 u127 127),Z1557,Z1557⟩,⟨(R u121 Z2547 121),Z6018,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,(R Z6988 u108 108),Z3579,Z3579⟩⟩,⟨⟨Z859,(R (R Z4981 u42 42) u106 106),Z859,Z859⟩,⟨Z1789,(R (R Z5609 u42 42) u106 106),Z1789,Z1789⟩,⟨(R u126 Z2809 126),Z6292,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3826,Z7342,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R Z7546 u99 99),(R u65 Z22 65)⟩,⟨Z908,(R (R Z5017 u42 42) u106 106),Z908,Z908⟩,⟨Z1871,(R Z5649 u127 127),Z1871,Z1871⟩,⟨Z2864,Z6406,Z2864,Z2864⟩⟩,⟨⟨Z268,(R Z4427 u102 102),(R (R Z7754 u28 28) u92 92),Z268⟩,⟨Z1123,Z5287,Z1123,Z1123⟩,⟨(R Z2077 u102 102),(R (R Z5754 u42 42) u106 106),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u121 Z3060 121),(R Z6574 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z436,(R Z4618 u127 127),Z436,Z436⟩,⟨(R u121 Z1276 121),(R Z5428 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5846 u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3390,(R (R Z6843 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨Z652,Z4868,Z652,Z652⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5539 u93 93) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),Z6124,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3642,Z7035,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4036,Z7604,(R u1 Z39 1)⟩,⟨Z969,Z5048,Z969,Z969⟩,⟨(R Z1919 u102 102),(R (R Z5669 u42 42) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u116 Z2911 116),(R (R Z6454 u28 28) u92 92),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4500,(R (R Z7799 u99 99) u108 108),(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),(R Z5327 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2189,(R (R Z5770 u42 42) u106 106),Z2189,Z2189⟩,⟨(R u126 Z3204 126),Z6626,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z488 u106 106),Z4688,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1341,Z5452,Z1341,Z1341⟩,⟨Z2428,(R Z5868 u127 127),Z2428,Z2428⟩,⟨Z3488,(R Z6870 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z723 7),Z4896,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5562 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6192,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3699,(R (R (R Z7133 u28 28) u92 92) u108 108),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4240,(R Z7682 u108 108),(R u65 Z71 65)⟩,⟨Z1038,(R (R (R Z5225 u42 42) u93 93) u106 106),Z1038,Z1038⟩,⟨(R u7 Z1986 7),(R Z5701 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),(R (R Z6496 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4556 u42 42) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1198,(R Z5366 u102 102),Z1198,Z1198⟩,⟨(R Z2241 u99 99),(R (R Z5786 u42 42) u106 106),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3317,Z6664,Z3317,Z3317⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4803 u42 42) u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5472 u42 42) u106 106) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u80 Z2500 80),(R (R Z5990 u28 28) u92 92),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3530,(R Z6955 u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),Z4947,(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨(R Z1761 u102 102),(R (R Z5588 u42 42) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2755,(R (R Z6254 u28 28) u92 92),Z2755,Z2755⟩,⟨Z3783,(R (R (R Z7253 u28 28) u92 92) u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4332 u42 42) u106 106),(R (R Z7735 u28 28) u92 92),(R u84 Z183 84)⟩,⟨Z1079,(R Z5257 u127 127),Z1079,Z1079⟩,⟨Z2036,(R Z5721 u102 102),Z2036,Z2036⟩,⟨Z3018,(R (R Z6536 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4580 u42 42) u106 106),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1222,Z5395,Z1222,Z1222⟩,⟨Z2295,Z5817,Z2295,Z2295⟩,⟨Z3351,(R (R Z6754 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4840,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1562,(R (R (R Z5511 u42 42) u93 93) u106 106),Z1562,Z1562⟩,⟨Z2556,Z6040,Z2556,Z2556⟩,⟨Z3596,(R (R Z6996 u28 28) u92 92),Z3596,Z3596⟩⟩,⟨⟨Z882,Z4994,Z882,Z882⟩,⟨Z1819,(R (R Z5613 u42 42) u106 106),Z1819,Z1819⟩,⟨Z2825,Z6356,Z2825,Z2825⟩,⟨Z3830,(R (R Z7359 u28 28) u92 92),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R Z7508 u108 108),(R u1 Z6 1)⟩,⟨(R u84 Z892 84),(R Z5003 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1827,(R Z5624 u127 127),Z1827,Z1827⟩,⟨Z2836,Z6370,Z2836,Z2836⟩⟩,⟨⟨Z194,(R (R Z4379 u93 93) u102 102),(R (R (R Z7741 u28 28) u92 92) u99 99),Z194⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5269 u42 42) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2048,(R Z5730 u102 102),Z2048,Z2048⟩,⟨(R u57 Z3029 57),(R (R Z6548 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4586 u42 42) u106 106) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1227 84),(R Z5416 u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u46 Z2304 46),Z5825,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3359,(R Z6772 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z611,(R Z4856 u102 102),Z611,Z611⟩,⟨Z1571,(R Z5519 u93 93),Z1571,Z1571⟩,⟨(R (R Z2585 u54 54) u58 58),Z6060,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3613,Z7008,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3974,(R (R Z7578 u28 28) u92 92),(R u65 Z28 65)⟩,⟨Z935,Z5025,Z935,Z935⟩,⟨Z1885,(R Z5656 u102 102),Z1885,Z1885⟩,⟨(R Z2876 u127 127),Z6418,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z290,Z4435,(R (R (R Z7765 u28 28) u92 92) u108 108),Z290⟩,⟨Z1128,Z5304,Z1128,Z1128⟩,⟨(R Z2082 u102 102),(R (R Z5759 u42 42) u106 106),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6586 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z454,Z4636,Z454,Z454⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5433 u42 42) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2401,Z5853,Z2401,Z2401⟩,⟨Z3422,(R Z6849 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u80 Z679 80),Z4874,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1642 80),(R (R (R Z5545 u42 42) u93 93) u106 106),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u116 Z2693 116),Z6136,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3651,Z7084,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4067 u93 93),(R Z7639 u108 108),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5203,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1925,Z5678,Z1925,Z1925⟩,⟨(R u116 Z2923 116),(R Z6466 u99 99),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4516 u42 42) u102 102) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R (R Z5339 u93 93) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2206,(R (R Z5775 u42 42) u106 106),Z2206,Z2206⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6636 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4741 u42 42) u106 106),Z493,Z493⟩,⟨Z1379,(R Z5460 u102 102),Z1379,Z1379⟩,⟨(R (R Z2450 u79 79) u127 127),Z5956,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3500,Z6905,Z3500,Z3500⟩⟩,⟨⟨(R u80 Z798 80),Z4929,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1706 u99 99),(R Z5572 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6208 u99 99),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3726,(R Z7163 u108 108),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4265,(R (R (R Z7693 u28 28) u92 92) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,(R (R Z5234 u93 93) u127 127),Z1049,Z1049⟩,⟨(R u7 Z1995 7),(R (R (R Z5708 u42 42) u102 102) u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),(R Z6508 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4564 u42 42) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1206,(R (R Z5375 u42 42) u106 106),Z1206,Z1206⟩,⟨Z2251,Z5792,Z2251,Z2251⟩,⟨Z3322,Z6688,Z3322,Z3322⟩⟩,⟨⟨Z546,Z4810,Z546,Z546⟩,⟨(R u126 Z1541 126),Z5484,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2518 57),(R Z6002 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,Z6976,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z825 1),Z4962,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1771,(R (R (R Z5598 u42 42) u102 102) u106 106),Z1771,Z1771⟩,⟨Z2767,(R Z6268 u99 99),Z2767,Z2767⟩,⟨Z3801,(R Z7283 u108 108),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R (R Z7526 u28 28) u92 92),(R u1 Z15 1)⟩,⟨(R u84 Z901 84),(R Z5010 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1836,Z5638,Z1836,Z1836⟩,⟨Z2848,Z6380,Z2848,Z2848⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4387 u93 93),(R (R Z7745 u28 28) u92 92),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R Z5273 u42 42) u106 106),Z1108,Z1108⟩,⟨Z2055,(R Z5736 u102 102),Z2055,Z2055⟩,⟨(R u57 Z3033 57),(R (R (R Z6556 u28 28) u92 92) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4599,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5421 u42 42) u93 93) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2339,(R Z5831 u127 127),Z2339,Z2339⟩,⟨Z3378,(R Z6811 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z623,(R (R Z4861 u42 42) u106 106),Z623,Z623⟩,⟨Z1584,(R Z5524 u93 93),Z1584,Z1584⟩,⟨(R u116 Z2599 116),(R Z6076 u99 99),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3617,(R (R Z7018 u99 99) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4006 u102 102),(R (R Z7591 u28 28) u92 92),(R u65 Z32 65)⟩,⟨Z943,Z5034,Z943,Z943⟩,⟨Z1895,(R (R Z5662 u102 102) u127 127),Z1895,Z1895⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6432,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4475 u42 42) u106 106),Z7775,(R Z297 u102 102)⟩,⟨(R u7 Z1137 7),(R Z5309 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2099 57),(R (R Z5763 u42 42) u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6598,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z465 u42 42),(R Z4648 u127 127),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1322,Z5439,Z1322,Z1322⟩,⟨Z2413,(R Z5859 u127 127),Z2413,Z2413⟩,⟨Z3428,(R Z6856 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u80 Z690 80),Z4884,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1659,(R (R (R Z5549 u42 42) u93 93) u106 106),Z1659,Z1659⟩,⟨(R u116 Z2698 116),Z6160,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3665,(R (R Z7108 u28 28) u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4114,(R (R (R Z7648 u28 28) u92 92) u108 108),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5210,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1931,(R Z5686 u127 127),Z1931,Z1931⟩,⟨(R u57 Z2941 57),Z6476,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4542 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R Z5351 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2228,(R (R Z5779 u42 42) u106 106),Z2228,Z2228⟩,⟨(R u126 Z3301 126),(R Z6644 u99 99),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z515,Z4778,Z515,Z515⟩,⟨(R Z1388 u92 92),(R (R Z5465 u42 42) u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2454,Z5968,Z2454,Z2454⟩,⟨Z3506,Z6919,Z3506,Z3506⟩⟩,⟨⟨(R u80 Z802 80),Z4940,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R Z1734 u42 42),(R Z5579 u93 93),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6222,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3754,(R (R Z7217 u28 28) u92 92),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4306,Z7704,(R Z162 u20 20)⟩,⟨(R Z1070 u93 93),(R Z5246 u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2012 71),(R (R (R Z5712 u42 42) u102 102) u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),(R Z6518 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4569 u42 42) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1210,(R (R Z5379 u42 42) u106 106),Z1210,Z1210⟩,⟨Z2261,Z5797,Z2261,Z2261⟩,⟨Z3327,Z6706,Z3327,Z3327⟩⟩,⟨⟨Z561,(R (R (R Z4816 u42 42) u93 93) u106 106),Z561,Z561⟩,⟨(R u126 Z1546 126),(R Z5498 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2541 121),Z6012,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3570,(R (R Z6982 u28 28) u92 92),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4969 u42 42) u93 93) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,(R Z5605 u102 102),Z1782,Z1782⟩,⟨(R u126 Z2800 126),(R Z6280 u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3821,Z7337,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,Z7538,(R u65 Z19 65)⟩,⟨(R u84 Z905 84),(R (R Z5014 u42 42) u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u116 Z1860 116),Z5643,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2855,Z6400,Z2855,Z2855⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4406 u93 93),(R (R (R (R Z7750 u28 28) u92 92) u99 99) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,Z5280,Z1118,Z1118⟩,⟨Z2073,(R Z5750 u102 102),Z2073,Z2073⟩,⟨(R u121 Z3048 121),(R (R Z6568 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4610,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),(R Z5425 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2346 u110 110),(R Z5837 u127 127),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3385,(R (R Z6840 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z4865 u42 42) u106 106),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5535 u93 93) u102 102),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2613,Z6100,Z2613,Z2613⟩,⟨Z3633,Z7024,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4018,(R (R Z7596 u28 28) u92 92),(R u1 Z36 1)⟩,⟨(R u84 Z948 84),(R Z5041 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1911,(R (R Z5666 u42 42) u106 106),Z1911,Z1911⟩,⟨(R u116 Z2905 116),Z6440,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4492,(R Z7783 u108 108),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z5319,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),(R (R (R Z5767 u42 42) u106 106) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3200 126),(R Z6614 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z480,Z4666,Z480,Z480⟩,⟨(R Z1338 u92 92),(R Z5443 u102 102),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2423,(R Z5865 u127 127),Z2423,Z2423⟩,⟨Z3443,(R Z6864 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),Z4892,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R Z5559 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6184,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3691,(R (R (R Z7130 u28 28) u92 92) u99 99),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4215 u42 42) u106 106),Z7659,(R u65 Z68 65)⟩,⟨Z1027,(R Z5222 u93 93),Z1027,Z1027⟩,⟨Z1977,(R Z5697 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2949 121),Z6490,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4553 u42 42) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1186,Z5358,Z1186,Z1186⟩,⟨(R Z2238 u108 108),(R (R Z5783 u42 42) u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3305 126),Z6656,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z523,Z4794,Z523,Z523⟩,⟨(R Z1392 u92 92),(R (R Z5469 u42 42) u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u46 Z2465 46),Z5984,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3522,(R Z6928 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),Z4944,(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨Z1754,(R (R Z5585 u93 93) u127 127),Z1754,Z1754⟩,⟨Z2748,Z6244,Z2748,Z2748⟩,⟨Z3776,(R (R (R Z7250 u28 28) u92 92) u99 99),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4319,(R Z7727 u108 108),(R Z166 u20 20)⟩,⟨(R Z1075 u93 93),Z5250,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2023 71),(R (R (R (R Z5716 u42 42) u102 102) u106 106) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6530,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4576 u42 42) u106 106),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u84 Z1219 84),Z5383,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2265 u42 42),Z5814,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3337,(R Z6727 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z574,(R (R Z4828 u42 42) u106 106),Z574,Z574⟩,⟨Z1558,(R Z5507 u127 127),Z1558,Z1558⟩,⟨(R u121 Z2548 121),Z6020,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,(R (R Z6992 u28 28) u92 92),Z3589,Z3589⟩⟩,⟨⟨Z864,Z4984,Z864,Z864⟩,⟨Z1790,(R (R Z5610 u42 42) u106 106),Z1790,Z1790⟩,⟨(R u126 Z2813 126),Z6350,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3827,(R (R Z7353 u28 28) u92 92),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R (R Z7548 u99 99) u108 108),(R u65 Z23 65)⟩,⟨Z910,(R (R Z5018 u42 42) u106 106),Z910,Z910⟩,⟨Z1873,(R Z5651 u127 127),Z1873,Z1873⟩,⟨(R Z2872 u127 127),Z6408,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z269,(R (R Z4429 u42 42) u106 106),(R (R (R Z7755 u28 28) u92 92) u108 108),Z269⟩,⟨Z1124,Z5289,Z1124,Z1124⟩,⟨(R Z2078 u102 102),(R (R Z5755 u42 42) u106 106),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R Z3069 u127 127),(R Z6576 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z440,(R Z4619 u127 127),Z440,Z440⟩,⟨(R u121 Z1277 121),(R Z5429 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5849 u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3412,(R (R (R Z6844 u28 28) u92 92) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z657,Z4869,Z657,Z657⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5541 u93 93) u102 102) u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),Z6126,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3644,(R (R Z7043 u28 28) u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4038,(R Z7605 u99 99),(R u1 Z40 1)⟩,⟨(R u84 Z997 84),(R Z5050 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1920 u102 102),(R (R Z5670 u42 42) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2914,(R (R Z6456 u28 28) u92 92),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z309 7),Z4502,(R Z7808 u108 108),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),(R Z5328 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2194,(R (R Z5771 u42 42) u106 106),Z2194,Z2194⟩,⟨(R u126 Z3206 126),Z6628,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z489 u106 106),Z4696,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1358,(R Z5453 u127 127),Z1358,Z1358⟩,⟨Z2429,Z5869,Z2429,Z2429⟩,⟨Z3489,(R Z6874 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z725 7),Z4901,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z5563 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z6194 u28 28) u92 92),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3703,(R (R Z7136 u28 28) u92 92),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4244,(R (R Z7688 u28 28) u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,(R Z5228 u93 93),Z1041,Z1041⟩,⟨(R u7 Z1987 7),Z5702,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),Z6498,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4560 u42 42) u106 106),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1202,(R Z5367 u102 102),Z1202,Z1202⟩,⟨Z2247,(R (R (R Z5787 u42 42) u106 106) u127 127),Z2247,Z2247⟩,⟨Z3318,Z6670,Z3318,Z3318⟩⟩,⟨⟨(R Z541 u79 79),Z4804,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5473,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z5992 u28 28) u92 92),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3545,(R (R Z6961 u28 28) u92 92),Z3545,Z3545⟩⟩,⟨⟨Z811,Z4950,Z811,Z811⟩,⟨(R Z1762 u106 106),Z5589,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2757,(R (R Z6256 u28 28) u92 92),Z2757,Z2757⟩,⟨Z3784,(R (R Z7254 u28 28) u92 92),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4334,(R (R Z7736 u28 28) u92 92),(R u84 Z184 84)⟩,⟨Z1082,(R (R (R Z5258 u42 42) u102 102) u106 106),Z1082,Z1082⟩,⟨Z2041,(R Z5726 u102 102),Z2041,Z2041⟩,⟨(R u57 Z3019 57),(R (R Z6538 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4581 u42 42) u106 106),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1223,(R Z5396 u127 127),Z1223,Z1223⟩,⟨(R u46 Z2297 46),Z5818,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3352,Z6755,Z3352,Z3352⟩⟩,⟨⟨Z599,Z4842,Z599,Z599⟩,⟨Z1563,(R Z5513 u93 93),Z1563,Z1563⟩,⟨Z2560,Z6048,Z2560,Z2560⟩,⟨Z3606,(R (R (R Z6997 u28 28) u92 92) u108 108),Z3606,Z3606⟩⟩,⟨⟨Z884,Z4995,Z884,Z884⟩,⟨Z1820,(R (R Z5614 u42 42) u106 106),Z1820,Z1820⟩,⟨Z2826,Z6360,Z2826,Z2826⟩,⟨Z3833,(R (R Z7361 u28 28) u92 92),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3859,(R Z7518 u108 108),(R u1 Z7 1)⟩,⟨(R u84 Z894 84),(R Z5006 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1829,Z5627,Z1829,Z1829⟩,⟨Z2838,(R Z6374 u99 99),Z2838,Z2838⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4381 u42 42) u93 93) u106 106),(R (R Z7742 u28 28) u92 92),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R (R Z5270 u42 42) u106 106),Z1103,Z1103⟩,⟨Z2049,(R (R Z5731 u102 102) u127 127),Z2049,Z2049⟩,⟨(R u57 Z3030 57),(R (R Z6550 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4587 u42 42) u106 106) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1232,(R Z5418 u93 93),Z1232,Z1232⟩,⟨Z2310,(R Z5827 u127 127),Z2310,Z2310⟩,⟨Z3372,(R Z6802 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z615,(R Z4857 u102 102),Z615,Z615⟩,⟨Z1574,(R (R Z5520 u93 93) u127 127),Z1574,Z1574⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6062 u28 28) u92 92),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3614,Z7011,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3986,(R (R Z7588 u28 28) u92 92),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),Z5030,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1888,(R Z5658 u102 102),Z1888,Z1888⟩,⟨(R Z2877 u127 127),(R Z6422 u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z294,Z4449,(R Z7769 u99 99),Z294⟩,⟨Z1129,Z5305,Z1129,Z1129⟩,⟨Z2083,(R (R (R Z5760 u42 42) u106 106) u127 127),Z2083,Z2083⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6588 u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z457,Z4640,Z457,Z457⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5435,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2402,Z5854,Z2402,Z2402⟩,⟨Z3424,Z6851,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z680 80),(R Z4875 u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1646 80),(R (R (R Z5546 u42 42) u93 93) u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 Z2694 116),(R Z6144 u99 99),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3656,(R (R Z7085 u28 28) u92 92),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4071,(R (R Z7643 u28 28) u92 92),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5207 u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u46 Z1926 46),(R Z5679 u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2924,(R Z6468 u99 99),Z2924,Z2924⟩⟩,⟨⟨(R u7 Z316 7),(R Z4524 u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),Z5340,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,(R (R Z5776 u42 42) u106 106),Z2207,Z2207⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6638 u99 99) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z496,Z4749,Z496,Z496⟩,⟨Z1381,(R Z5462 u102 102),Z1381,Z1381⟩,⟨(R (R Z2451 u79 79) u127 127),Z5958,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3501,(R Z6910 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u80 Z799 80),Z4930,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1712,(R (R Z5576 u93 93) u127 127),Z1712,Z1712⟩,⟨(R u116 Z2713 116),Z6212,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3729,(R Z7169 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4274 u42 42) u106 106),(R (R Z7696 u28 28) u92 92),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1053,Z5235,Z1053,Z1053⟩,⟨(R u7 Z1996 7),(R (R (R Z5709 u42 42) u102 102) u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2958 121),Z6512,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4566 u42 42) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1207 u20 20),(R (R Z5376 u42 42) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2252,Z5794,Z2252,Z2252⟩,⟨Z3323,(R Z6692 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z548,Z4811,Z548,Z548⟩,⟨(R u126 Z1542 126),Z5485,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2522 57),(R Z6004 u99 99),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3564,Z6977,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z843 65),(R Z4965 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,(R Z5600 u102 102),Z1773,Z1773⟩,⟨Z2769,Z6270,Z2769,Z2769⟩,⟨Z3803,(R (R Z7322 u28 28) u92 92),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,(R (R (R Z7527 u28 28) u92 92) u108 108),(R u1 Z16 1)⟩,⟨(R u84 Z902 84),(R (R Z5011 u102 102) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1839 u52 52),Z5639,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2849,Z6384,Z2849,Z2849⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4390 u93 93),(R (R Z7747 u28 28) u92 92),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,(R (R Z5274 u42 42) u106 106),Z1112,Z1112⟩,⟨Z2061,(R (R Z5737 u102 102) u127 127),Z2061,Z2061⟩,⟨(R u57 Z3034 57),(R (R Z6558 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4602,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1244 57),(R Z5422 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2342 u110 110),Z5832,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3380,Z6813,Z3380,Z3380⟩⟩,⟨⟨Z625,(R (R Z4862 u42 42) u106 106),Z625,Z625⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5525 u93 93),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u116 Z2602 116),Z6080,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3619,(R Z7019 u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4010 u42 42) u106 106),(R (R Z7592 u28 28) u92 92),(R u65 Z33 65)⟩,⟨(R u84 Z944 84),(R Z5035 u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1897,(R (R Z5663 u42 42) u106 106),Z1897,Z1897⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6434 u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4476 u42 42) u106 106),(R Z7776 u99 99),(R Z298 u102 102)⟩,⟨(R u7 Z1139 7),(R Z5311 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2105 u42 42),(R (R Z5764 u42 42) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 Z3195 126),Z6600,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z469,Z4652,Z469,Z469⟩,⟨Z1331,Z5440,Z1331,Z1331⟩,⟨Z2415,(R Z5861 u127 127),Z2415,Z2415⟩,⟨Z3430,Z6858,Z3430,Z3430⟩⟩,⟨⟨(R u80 Z692 80),Z4886,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5550 u42 42) u93 93) u106 106) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6168,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3670,(R (R Z7118 u28 28) u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4116,(R (R Z7651 u28 28) u92 92),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5212 u42 42) u106 106),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u46 Z1935 46),Z5688,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z2946 57),(R Z6480 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4546 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R Z5352 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2234,(R (R Z5780 u42 42) u106 106),Z2234,Z2234⟩,⟨(R u126 Z3302 126),(R Z6650 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z517,Z4782,Z517,Z517⟩,⟨(R Z1389 u92 92),(R (R Z5466 u42 42) u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u46 Z2455 46),Z5974,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3517,Z6920,Z3517,Z3517⟩⟩,⟨⟨(R u80 Z803 80),(R Z4941 u102 102),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1735,(R (R Z5580 u93 93) u127 127),Z1735,Z1735⟩,⟨(R (R Z2741 u54 54) u61 61),Z6224,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3756,Z7235,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z163,Z4308,(R Z7708 u108 108),Z163⟩,⟨Z1072,(R Z5247 u102 102),Z1072,Z1072⟩,⟨(R u71 Z2013 71),(R (R (R Z5713 u42 42) u102 102) u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2962 121),(R Z6520 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4570 u42 42) u106 106),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1212,(R (R Z5380 u42 42) u106 106),Z1212,Z1212⟩,⟨Z2262,Z5800,Z2262,Z2262⟩,⟨Z3328,Z6708,Z3328,Z3328⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4817 u93 93),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1553,Z5500,Z1553,Z1553⟩,⟨(R u121 Z2542 121),(R Z6014 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,Z6986,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z854 65),(R Z4972 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,(R (R Z5607 u102 102) u127 127),Z1787,Z1787⟩,⟨(R u126 Z2803 126),Z6282,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3823,Z7338,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R Z7539 u99 99),(R u65 Z20 65)⟩,⟨(R u84 Z906 84),(R (R Z5015 u42 42) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u116 Z1863 116),Z5645,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2858,Z6402,Z2858,Z2858⟩⟩,⟨⟨Z247,(R Z4408 u93 93),(R (R (R Z7751 u28 28) u92 92) u99 99),Z247⟩,⟨Z1119,Z5285,Z1119,Z1119⟩,⟨Z2074,(R (R Z5751 u102 102) u127 127),Z2074,Z2074⟩,⟨(R u121 Z3058 121),Z6570,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4611,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R Z5426 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2347,(R Z5842 u127 127),Z2347,Z2347⟩,⟨Z3386,(R (R (R Z6841 u28 28) u92 92) u99 99),Z3386,Z3386⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4866 u42 42) u106 106),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5537 u93 93) u102 102),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2629,Z6104,Z2629,Z2629⟩,⟨Z3635,Z7026,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4028,Z7597,(R u1 Z37 1)⟩,⟨(R u84 Z950 84),(R Z5046 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1914,(R (R Z5667 u42 42) u106 106),Z1914,Z1914⟩,⟨Z2907,Z6448,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z305 7),Z4494,(R Z7787 u108 108),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),Z5321,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R (R Z5768 u42 42) u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3201 126),(R Z6616 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z483,(R Z4672 u127 127),Z483,Z483⟩,⟨Z1339,(R (R Z5444 u42 42) u106 106),Z1339,Z1339⟩,⟨Z2425,Z5866,Z2425,Z2425⟩,⟨Z3445,(R (R Z6865 u99 99) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),(R Z4893 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1674 1),(R Z5560 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2704 116),Z6188,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3694,(R (R Z7131 u28 28) u92 92),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4216 u42 42) u106 106),(R Z7663 u108 108),(R u65 Z69 65)⟩,⟨Z1030,(R Z5223 u93 93),Z1030,Z1030⟩,⟨(R u7 Z1981 7),Z5698,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2950 121),Z6492,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4554 u42 42) u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1191,(R Z5362 u127 127),Z1191,Z1191⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z5784 u42 42) u106 106),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R u126 Z3306 126),(R Z6660 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z529,(R Z4799 u93 93),Z529,Z529⟩,⟨Z1393,(R (R Z5470 u42 42) u106 106),Z1393,Z1393⟩,⟨(R u80 Z2489 80),Z5986,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3524,Z6931,Z3524,Z3524⟩⟩,⟨⟨(R u80 (R Z807 u79 79) 80),Z4945,(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5586 u93 93) u127 127),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2749,Z6248,Z2749,Z2749⟩,⟨Z3778,(R (R Z7251 u28 28) u92 92),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4322,(R (R Z7733 u28 28) u92 92),(R u84 Z179 84)⟩,⟨Z1076,Z5251,Z1076,Z1076⟩,⟨(R Z2024 u99 99),(R Z5717 u102 102),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6532,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4577 u42 42) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1220 84),(R Z5389 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2266 u42 42),(R Z5815 u127 127),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3339,(R (R Z6738 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z577 80),(R Z4837 u127 127),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1559,(R Z5508 u127 127),Z1559,Z1559⟩,⟨(R u121 Z2550 121),Z6028,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3591,(R (R Z6993 u28 28) u92 92),Z3591,Z3591⟩⟩,⟨⟨Z869,(R Z4991 u102 102),Z869,Z869⟩,⟨Z1791,(R (R Z5611 u42 42) u106 106),Z1791,Z1791⟩,⟨(R u126 Z2816 126),Z6352,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3828,(R (R Z7356 u28 28) u92 92),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R Z7557 u108 108),(R u65 Z25 65)⟩,⟨Z915,(R (R Z5019 u42 42) u106 106),Z915,Z915⟩,⟨Z1874,(R Z5652 u127 127),Z1874,Z1874⟩,⟨(R Z2873 u127 127),(R (R Z6410 u28 28) u92 92),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z270,(R (R Z4430 u42 42) u106 106),(R (R (R Z7759 u28 28) u92 92) u108 108),Z270⟩,⟨Z1125,Z5296,Z1125,Z1125⟩,⟨(R Z2079 u102 102),(R (R Z5756 u42 42) u106 106),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3071,Z6578,Z3071,Z3071⟩⟩,⟨⟨Z443,Z4624,Z443,Z443⟩,⟨(R Z1282 u93 93),(R (R Z5430 u93 93) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5850,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3413,(R (R Z6845 u28 28) u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u46 Z659 46),Z4870,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5542 u42 42) u93 93) u106 106),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2638 u52 52),Z6128,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3645,Z7054,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4042,Z7607,(R u1 Z41 1)⟩,⟨(R u84 Z999 84),(R Z5056 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1921 u102 102),(R (R (R Z5671 u42 42) u106 106) u127 127),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u116 Z2916 116),Z6460,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4510 u127 127),Z7811,(R u7 Z310 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5330 u42 42) u93 93) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2196,(R (R Z5772 u42 42) u106 106),Z2196,Z2196⟩,⟨(R u126 Z3208 126),(R Z6630 u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4706 u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1363 u28 28),(R (R (R Z5454 u42 42) u102 102) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2432,(R Z5871 u127 127),Z2432,Z2432⟩,⟨Z3493,(R Z6878 u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u80 Z795 80),(R Z4903 u127 127),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u65 Z1695 65),(R (R Z5565 u93 93) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2709 116),(R (R Z6196 u28 28) u92 92),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3706,Z7137,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4246,(R (R (R Z7690 u28 28) u92 92) u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R Z5229 u93 93),Z1044,Z1044⟩,⟨(R u7 Z1990 7),(R Z5704 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2954 121),Z6500,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z334,(R (R Z4561 u42 42) u106 106),Z334,Z334⟩,⟨(R Z1203 u20 20),(R (R Z5372 u102 102) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2248,(R (R (R Z5788 u42 42) u106 106) u127 127),Z2248,Z2248⟩,⟨Z3319,Z6672,Z3319,Z3319⟩⟩,⟨⟨Z543,Z4807,Z543,Z543⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5480 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2507,Z5994,Z2507,Z2507⟩,⟨Z3546,Z6965,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z814 1),(R Z4952 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5590,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2758,Z6260,Z2758,Z2758⟩,⟨Z3786,(R (R Z7256 u28 28) u92 92),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4350,(R (R (R Z7737 u28 28) u92 92) u108 108),(R u84 Z186 84)⟩,⟨Z1088,(R Z5260 u102 102),Z1088,Z1088⟩,⟨Z2042,(R Z5727 u102 102),Z2042,Z2042⟩,⟨(R u57 Z3020 57),(R (R (R Z6542 u28 28) u92 92) u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4582 u42 42) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1224,(R Z5402 u127 127),Z1224,Z1224⟩,⟨(R u46 Z2299 46),Z5819,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3353,(R Z6757 u99 99),Z3353,Z3353⟩⟩,⟨⟨Z602,Z4847,Z602,Z602⟩,⟨Z1564,(R Z5515 u93 93),Z1564,Z1564⟩,⟨Z2570,Z6052,Z2570,Z2570⟩,⟨Z3608,(R (R Z7000 u28 28) u92 92),Z3608,Z3608⟩⟩,⟨⟨(R Z885 u20 20),Z4998,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1822,(R (R Z5615 u42 42) u106 106),Z1822,Z1822⟩,⟨Z2827,(R (R Z6362 u28 28) u92 92),Z2827,Z2827⟩,⟨Z3835,Z7362,Z3835,Z3835⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40743 ok40743)
