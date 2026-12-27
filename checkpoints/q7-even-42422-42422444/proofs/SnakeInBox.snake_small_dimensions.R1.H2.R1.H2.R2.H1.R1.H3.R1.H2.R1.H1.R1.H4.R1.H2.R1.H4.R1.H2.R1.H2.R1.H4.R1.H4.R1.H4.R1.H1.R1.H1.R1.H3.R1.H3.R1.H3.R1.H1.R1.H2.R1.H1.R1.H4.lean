import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s38682 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457383) (lf 6051198663690790535176) (lf 57349)) (node (lf 87046201075363972919787536) (lf 702645113209454616) (lf 6272631660065350516762) (lf 87046201075363972919787536)) (node (lf 57729259987013) (lf 1026919677798547508) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076604459) (lf 1130485978969063432) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 13490135177) (lf 1008889888743620632) (lf 7453340364479616499720) (lf 13490135177)) (node (lf 58827831861283) (lf 8634040080386325397528) (lf 7674737338654227218470) (lf 58827831861283)) (node (lf 13893198023) (lf 1080983764853276730) (lf 13893198023) (lf 13893198023)) (node (lf 2023669) (lf 1103478675661520916) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 1116991672695062580) (lf 7305658327697637818380) (lf 1812127763)) (node (lf 132504104607889) (lf 85770363306012) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976533143) (lf 1116998269160849472) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211529) (lf 1103490771094913056) (lf 3211529) (lf 3211529))) (node (node (lf 1253527) (lf 123154631229516) (lf 7305793440084505690132) (lf 1253527)) (node (lf 1441187619047604256) (lf 1008900880974118956) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123160269373654) (lf 1080981565829988436) (lf 123160269373654) (lf 123160269373654)) (node (lf 3424567) (lf 1103496269726875696) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1138823) (lf 3359091) (lf 6493929528659879837704) (lf 1138823)) (node (lf 11208532131) (lf 8412526029114077249560) (lf 6494001599448057430048) (lf 11208532131)) (node (lf 13490512009) (lf 1008905281033994292) (lf 13490512009) (lf 13490512009)) (node (lf 15906726061) (lf 1103490769484300296) (lf 15906726061) (lf 15906726061))) (node (node (lf 86321394720901) (lf 85767544340487) (lf 909801898499457032) (lf 86321394720901)) (node (lf 1351106279510458404) (lf 774704901707366428) (lf 882809987549134910) (lf 1351106279510458404)) (node (lf 53331750363153) (lf 136347898544186) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130775) (lf 1103469879702585366) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801122323) (lf 128649974464519) (lf 5903633724897170210836) (lf 46732801122323)) (node (lf 169328347742228) (lf 9150593952646429409308) (lf 169328347742228) (lf 169328347742228)) (node (lf 136354475983000) (lf 1117002666804412488) (lf 136354475983000) (lf 136354475983000)) (node (lf 3326223) (lf 1103492970386636836) (lf 3326223) (lf 3326223))) (node (node (lf 120407060603027) (lf 125353386082388) (lf 6125039690877872898070) (lf 120407060603027)) (node (lf 141300197630113) (lf 8634103141776224976940) (lf 141300197630113) (lf 141300197630113)) (node (lf 17248821409) (lf 1117018059967332436) (lf 17248821409) (lf 17248821409)) (node (lf 3227973) (lf 1103512763341062206) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 6493974564656153624584) (lf 1409392645)) (node (lf 10773348927599370608674) (lf 864774696439644184) (lf 8191237162221244547104) (lf 10773348927599370608674)) (node (lf 129207314800843) (lf 1053947873035026490) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090831) (lf 1130488178260787212) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433739) (lf 94567060308012) (lf 8191020978444014092300) (lf 1433739)) (node (lf 12819243183) (lf 900805692213379100) (lf 909835983359918150) (lf 12819243183)) (node (lf 8855446076609906933904) (lf 105561572606016) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2105533) (lf 1130517865746268182) (lf 2105533) (lf 2105533))) (node (node (lf 810731505810817156) (lf 105562445086784) (lf 6493947549655459119124) (lf 810731505810817156)) (node (lf 2040001) (lf 864785690750566444) (lf 2040001) (lf 2040001)) (node (lf 1126021967331868874) (lf 136347495596108) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3277083) (lf 1130512369261789222) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397517) (lf 1117012563684425818) (lf 7674593214670058078230) (lf 88521223397517)) (node (lf 1613893) (lf 1053941275965210676) (lf 1613893) (lf 1613893)) (node (lf 1603338648727339044) (lf 1117010363788755030) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244369) (lf 134703462809670) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1105927) (lf 810731505138958360) (lf 7010510420318724866056) (lf 1105927)) (node (lf 8412526040113556504708) (lf 1008889885857775640) (lf 792723701350400036) (lf 8412526040113556504708)) (node (lf 12248998395249496195084) (lf 8456339514) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1657386792259289136) (lf 1103496267310956556) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 5436219409) (lf 94567329153068) (lf 6272586616372495335436) (lf 5436219409)) (node (lf 1369155863667154960) (lf 9150449837458353291292) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 5704933397) (lf 8855419045659984740416) (lf 5704933397) (lf 5704933397)) (node (lf 3187075) (lf 1130514567479771162) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 981894678989979720) (lf 7453223277486374420500) (lf 13745439023113)) (node (lf 4362592315) (lf 900814488574951468) (lf 4362592315) (lf 4362592315)) (node (lf 53332690034775) (lf 1053965465221333068) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 1130514568553513002) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 128651921178730) (lf 882787997316579350) (lf 2080595991)) (node (lf 125357547602052) (lf 8412616116499787612212) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449665575) (lf 1117015861346893920) (lf 7449665575) (lf 7449665575)) (node (lf 3162463) (lf 1130534363252768862) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548869) (lf 3391851) (lf 7010429355525432049672) (lf 548869)) (node (lf 106113677893777) (lf 774702703892070424) (lf 7305658335394219212826) (lf 106113677893777)) (node (lf 57729259986953) (lf 98964502904884) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630363545428901930) (lf 1130491476527284232) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 221195) (lf 1116976278524854279) (lf 8781505937789120135176) (lf 221195)) (node (lf 10994736881380117200906) (lf 9150593950447406153752) (lf 8191291208715307974694) (lf 10994736881380117200906)) (node (lf 16040714439) (lf 1080987063388209210) (lf 16040714439) (lf 16040714439)) (node (lf 2056439) (lf 1103489670777962516) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 109960223064122) (lf 765688909446594572) (lf 10403094675)) (node (lf 3959857203) (lf 1026906483659014172) (lf 3959857203) (lf 3959857203)) (node (lf 15101255881) (lf 1008916274136842312) (lf 15101255881) (lf 15101255881)) (node (lf 3326217) (lf 1130517866417356832) (lf 3326217) (lf 3326217))) (node (node (lf 1253525) (lf 131948912148491) (lf 7453376399873705295892) (lf 1253525)) (node (lf 175926222913568) (lf 1116987273641623596) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 1026940568519524436) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 134701986414640) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3539315) (lf 7453160220494521352200) (lf 1204363)) (node (lf 11476983971) (lf 864774695634288664) (lf 7674593220167616217120) (lf 11476983971)) (node (lf 14027399305) (lf 9150639001836842729524) (lf 14027399305) (lf 14027399305)) (node (lf 1957999) (lf 1103496267042521096) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 963856091493089308) (lf 5534689831825006821388) (lf 702640716170477700)) (node (lf 95119232770189) (lf 774704906270769180) (lf 909831585313407038) (lf 95119232770189)) (node (lf 101553901350691461298454544) (lf 8043681241621995257920) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 25233924200) (lf 1103473178237517846) (lf 25233924200) (lf 25233924200))) (node (node (lf 46732801187861) (lf 131948912001031) (lf 6493929535256949604372) (lf 46732801187861)) (node (lf 3422871575) (lf 9150638988642703196188) (lf 3422871575) (lf 3422871575)) (node (lf 1794139) (lf 8855464086054305038408) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 1130525563267301412) (lf 3211543) (lf 3211543))) (node (node (lf 119857170497674) (lf 136347495596043) (lf 7674566193072293806102) (lf 119857170497674)) (node (lf 5033730115) (lf 9150638997438796218412) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 128651317035092) (lf 7181475939) (lf 7181475939)) (node (lf 3260743) (lf 1103492972534120516) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630683653) (lf 3473791) (lf 7674566185375712411656) (lf 4630683653)) (node (lf 10773348927599370608644) (lf 8633941001194523066392) (lf 8191246169420499304480) (lf 10773348927599370608644)) (node (lf 1053955576127045770) (lf 109956263641146) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1080995317913600174) (lf 1103473177566429196) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1695919) (lf 981879282806915079) (lf 5903633720499123699724) (lf 1695919)) (node (lf 16040452267) (lf 1008892084880883740) (lf 999907975907491910) (lf 16040452267)) (node (lf 6107603027) (lf 1026926274868314176) (lf 6107603027) (lf 6107603027)) (node (lf 1153058959936815292) (lf 1103512760656707606) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1677910035) (lf 1026926277485690944) (lf 6051252713483388846100) (lf 1677910035)) (node (lf 34638576050203) (lf 1026915279751823404) (lf 34638576050203) (lf 34638576050203)) (node (lf 794715) (lf 1026938369496236108) (lf 794715) (lf 794715)) (node (lf 3211553) (lf 1130517866820010022) (lf 3211553) (lf 3211553))) (node (node (lf 88521223348365) (lf 1026943867054456843) (lf 7453250300183650320406) (lf 88521223348365)) (node (lf 55530505183301) (lf 7379562419573154644020) (lf 55530505183301) (lf 55530505183301)) (node (lf 125909316706469) (lf 8634103167064992415834) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342675) (lf 1130517869235929162) (lf 3342675) (lf 3342675)))) (node (node (node (lf 581639) (lf 83567984181255) (lf 7674593206973476683784) (lf 581639)) (node (lf 11879637157) (lf 1116976278525280280) (lf 7305793448880598712356) (lf 11879637157)) (node (lf 6376005711) (lf 125351037141050) (lf 6376005711) (lf 6376005711)) (node (lf 132507057660081) (lf 137998105378828) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14026940557) (lf 98961147199495) (lf 6051252709085342334988) (lf 14026940557)) (node (lf 12953460911) (lf 8043681221830785957916) (lf 12953460911) (lf 12953460911)) (node (lf 52232641470487) (lf 8855446067257749012544) (lf 52232641470487) (lf 52232641470487)) (node (lf 3252619) (lf 137999044902938) (lf 3252619) (lf 3252619))) (node (node (lf 1261021641035644936) (lf 1117002667811340360) (lf 7674593213570546450452) (lf 1261021641035644936)) (node (lf 8523358271) (lf 900814491930394668) (lf 8523358271) (lf 8523358271)) (node (lf 69825364451415) (lf 1080989262411497548) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244337) (lf 134701583761450) (lf 3244337) (lf 3244337))) (node (node (lf 6375596055) (lf 131949851967495) (lf 891795196571336726) (lf 6375596055)) (node (lf 5302198343) (lf 98961684267060) (lf 5302198343) (lf 5302198343)) (node (lf 7584161893) (lf 9150666049822886068324) (lf 7584161893) (lf 7584161893)) (node (lf 3318163) (lf 5682227753418909384712) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 7674512142180183867400) (lf 548883)) (node (lf 864779649611399312) (lf 8633850929201975492632) (lf 7010555466210603302938) (lf 864779649611399312)) (node (lf 57729796874249) (lf 963869284760207412) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411962027) (lf 1130494775062216712) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1269899) (lf 774704907143184412) (lf 882780300735184904) (lf 1269899)) (node (lf 1053937981860438154) (lf 9150611964845915668504) (lf 792726999885283370) (lf 1053937981860438154)) (node (lf 44535523156041) (lf 1080989262411497530) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056371) (lf 1103496267847827476) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 9328820282) (lf 7674701295563557027852) (lf 12013723795)) (node (lf 417811) (lf 85770363371548) (lf 417811) (lf 417811)) (node (lf 14430052505) (lf 1117002666804346952) (lf 14430052505) (lf 14430052505)) (node (lf 3260685) (lf 1130534359092019232) (lf 3260685) (lf 3260685))) (node (node (lf 1253513) (lf 136347495530507) (lf 909808495569223700) (lf 1253513)) (node (lf 12953575585) (lf 8412679162496524402732) (lf 12953575585) (lf 12953575585)) (node (lf 6510223393) (lf 119855223881812) (lf 6510223393) (lf 6510223393)) (node (lf 3350935) (lf 1103489673596534846) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3424633) (lf 8781325793804024987656) (lf 1597587)) (node (lf 15235113123) (lf 981868287690752024) (lf 6494019613846566944800) (lf 15235113123)) (node (lf 58829979623499) (lf 1116991672091082804) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523751535) (lf 134699302060040) (lf 8523751535) (lf 8523751535))) (node (node (lf 139271) (lf 1053928084040663068) (lf 6124985642184786214924) (lf 139271)) (node (lf 6936768500368374268044) (lf 7896017197248293535772) (lf 7453376426261984362564) (lf 6936768500368374268044)) (node (lf 132506252353737) (lf 105558754033728) (lf 132506252353737) (lf 132506252353737)) (node (lf 2105593) (lf 1103478675795738646) (lf 2105593) (lf 2105593))) (node (node (lf 83418980840616371454885892) (lf 9329164346) (lf 7674521155976508391444) (lf 83418980840616371454885892)) (node (lf 170427658059798) (lf 7379508371979579588652) (lf 170427658059798) (lf 170427658059798)) (node (lf 6107586635) (lf 9150666034429723279432) (lf 6107586635) (lf 6107586635)) (node (lf 3326231) (lf 1130534359360454692) (lf 3326231) (lf 3326231))) (node (node (lf 2214830107) (lf 1080981565829988359) (lf 6125057705276382412822) (lf 2214830107)) (node (lf 13356277955) (lf 1116987274044571692) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 8412697199984778100822) (lf 15369789635) (lf 15369789635)) (node (lf 3457353) (lf 134703328591940) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074084997) (lf 9060319243) (lf 6125057697579801018376) (lf 11074084997)) (node (lf 12148121765) (lf 900803493995544600) (lf 999887085186564128) (lf 12148121765)) (node (lf 44535388921925) (lf 5637767226) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 1103478675124649996) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 1026915279751708679) (lf 6493929530858903093260) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 85770363158556) (lf 1071971067906293840) (lf 8781505959783715651750)) (node (lf 5839151171) (lf 105561572671552) (lf 5839151171) (lf 5839151171)) (node (lf 210015244501054) (lf 1103473178505953306) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 5838725143) (lf 105562445430848) (lf 7010483405318030360596) (lf 5838725143)) (node (lf 1414162721943142426) (lf 864785691555921964) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 794709) (lf 117656200593484) (lf 794709) (lf 794709)) (node (lf 3195173) (lf 137999850209318) (lf 3195173) (lf 3195173))) (node (node (lf 846764701413228692) (lf 1117015862219309152) (lf 792716004769005590) (lf 846764701413228692)) (node (lf 97926090784102505085681668) (lf 8265006135112823734324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 9150666044325327929434) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490133) (lf 1130534361910591562) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1630343) (lf 83568521052167) (lf 6494019600652427411464) (lf 1630343)) (node (lf 11879637129) (lf 1008889885857841176) (lf 891802893152731172) (lf 11879637129)) (node (lf 7449731147) (lf 8456405050) (lf 7449731147) (lf 7449731147)) (node (lf 1085498367919390896) (lf 1130488178797658132) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11879587985) (lf 98961684070411) (lf 7010483400919983849484) (lf 11879587985)) (node (lf 11879686289) (lf 85767544733724) (lf 11879686289) (lf 11879686289)) (node (lf 1540278906820018198) (lf 8855464081656258527296) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 3318163) (lf 1103473178908606496) (lf 3318163) (lf 3318163))) (node (node (lf 84122774184073) (lf 9060384844) (lf 7010528441314304147476) (lf 84122774184073)) (node (lf 8523341855) (lf 1008900880974053420) (lf 8523341855) (lf 8523341855)) (node (lf 105784551419033653416149022) (lf 1117021358502264908) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375413) (lf 1103486374122078256) (lf 3375413) (lf 3375413))) (node (node (lf 35736342732825) (lf 7084252369413516525592) (lf 8781587010278994346006) (lf 35736342732825)) (node (lf 98530627489893313900199942) (lf 1026919677798481972) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584161865) (lf 1080992561886003306) (lf 7584161865) (lf 7584161865)) (node (lf 3539297) (lf 6272523563778688778248) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 5903633718300100444168) (lf 1138821)) (node (lf 1335331) (lf 7379508360984463310872) (lf 6125057710773940551712) (lf 1335331)) (node (lf 13490512069) (lf 9150566944242804670516) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023324234301610) (lf 1103486371437723656) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217805837) (lf 864776894657298439) (lf 8191246156226359771144) (lf 42334217805837)) (node (lf 26941055131685) (lf 1053925884144992280) (lf 855780693203468336) (lf 26941055131685)) (node (lf 53331750395977) (lf 1117021358502264890) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056518695862450) (lf 137998642249748) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1220629) (lf 119856096297018) (lf 891789699013197836) (lf 1220629)) (node (lf 1482805) (lf 8412697168098940895260) (lf 1482805) (lf 1482805)) (node (lf 16711950489) (lf 1008916274136907848) (lf 16711950489) (lf 16711950489)) (node (lf 3211535) (lf 1130496975964553252) (lf 3211535) (lf 3211535))) (node (node (lf 85231410240267290920763402) (lf 119856096297044) (lf 1071938082557460500) (lf 85231410240267290920763402)) (node (lf 12953559201) (lf 981879285223211052) (lf 12953559201) (lf 12953559201)) (node (lf 15101321377) (lf 1117015860944044116) (lf 15101321377) (lf 15101321377)) (node (lf 3522881) (lf 1130517868430622782) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 3539321) (lf 693629116385280008) (lf 872488965)) (node (lf 29140078338053) (lf 1080947480969297944) (lf 792721502327144480) (lf 29140078338053)) (node (lf 99740291179273090748661770) (lf 963875879145439290) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960527) (lf 1103463281961631756) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187979) (lf 810742500255236140) (lf 7231790286609372577804) (lf 1187979)) (node (lf 8707709974640019669132) (lf 8855247889082935050268) (lf 8191291225207982391364) (lf 8707709974640019669132)) (node (lf 1080987069898670280) (lf 1026926274868248640) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2056429) (lf 1103490770423824406) (lf 2056429) (lf 2056429))) (node (node (lf 99516339626117) (lf 105562445021248) (lf 5903651739295679725588) (lf 99516339626117)) (node (lf 16711688373) (lf 8043591158634331406380) (lf 16711688373) (lf 16711688373)) (node (lf 52232909840411) (lf 123151745450060) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522841) (lf 1130500274633703462) (lf 3522841) (lf 3522841))) (node (node (lf 18143888187405) (lf 1026940568519524359) (lf 7674584207470803320854) (lf 18143888187405)) (node (lf 13624729795) (lf 98961684119604) (lf 13624729795) (lf 13624729795)) (node (lf 1053967672365564066) (lf 8855464093750886432854) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3342667) (lf 1103496271203270726) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221601413) (lf 702645113813434392) (lf 7231862342004387381256) (lf 13221601413)) (node (lf 15369281669) (lf 900803496814116888) (lf 7305658340891777351716) (lf 15369281669)) (node (lf 42336231399437) (lf 125351037075514) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454063665) (lf 1103489670241091596) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473609) (lf 1080958476085460999) (lf 675616916899020812) (lf 3288473609)) (node (lf 62126769446929) (lf 8043645193033766928412) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698602707) (lf 963875881829974080) (lf 14698602707) (lf 14698602707)) (node (lf 17248952545) (lf 1130500273828397082) (lf 17248952545) (lf 17248952545))) (node (node (lf 117657945956486) (lf 109960223162440) (lf 720657311219318804) (lf 117657945956486)) (node (lf 12685058205) (lf 8633941012189639344172) (lf 12685058205) (lf 12685058205)) (node (lf 696349) (lf 1080983764853276748) (lf 696349) (lf 696349)) (node (lf 3162411) (lf 1130500274902138922) (lf 3162411) (lf 3162411))) (node (node (lf 2214846491) (lf 1117018061242564708) (lf 855766399552307222) (lf 2214846491)) (node (lf 125357748953282) (lf 900818886621462580) (lf 125357748953282) (lf 125357748953282)) (node (lf 7449944103) (lf 1026943868799320160) (lf 7449944103) (lf 7449944103)) (node (lf 3424599) (lf 1130534362313244752) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79791760533807327459983364) (lf 963853892201398296) (lf 7305703361494888349704) (lf 79791760533807327459983364)) (node (lf 1450121) (lf 1116976278525345816) (lf 7305766428382346068006) (lf 1450121)) (node (lf 14027448523) (lf 117656200593466) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 1130493676355878932) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 1026919680147488820) (lf 7010501415318493364236) (lf 1204243)) (node (lf 132503030833297) (lf 1026906483658948636) (lf 132503030833297) (lf 132503030833297)) (node (lf 16577716439) (lf 9150639008433912496192) (lf 16577716439) (lf 16577716439)) (node (lf 3514795) (lf 1130500274231050272) (lf 3514795) (lf 3514795))) (node (node (lf 10805780631) (lf 119856096297036) (lf 792714905257377812) (lf 10805780631)) (node (lf 12886466734) (lf 1116987273641558060) (lf 12886466734) (lf 12886466734)) (node (lf 123710025195735) (lf 136347898544204) (lf 123710025195735) (lf 123710025195735)) (node (lf 3506485) (lf 1103490772168654896) (lf 3506485) (lf 3506485))) (node (node (lf 53330676293657) (lf 8043483061248158040088) (lf 6272613645666841002010) (lf 53330676293657)) (node (lf 963883583378350214) (lf 98964502839348) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 66527500738633) (lf 1130480481410842632) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457381) (lf 7453115184498247565320) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 90117) (lf 3309929) (lf 6124985639985762959368) (lf 90117)) (node (lf 88521223381137) (lf 6641602569237720039448) (lf 6493992588950267789338) (lf 88521223381137)) (node (lf 40136939708425) (lf 1053941275965423668) (lf 40136939708425) (lf 40136939708425)) (node (lf 58830516477995) (lf 1103466580228128776) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7379382255801213173892) (lf 1026904284635267079) (lf 7674701293364533772296) (lf 7379382255801213173892)) (node (lf 10994520700901422022666) (lf 8855401009271242670104) (lf 8191246172719034187814) (lf 10994520700901422022666)) (node (lf 14966972619) (lf 119855223881786) (lf 14966972619) (lf 14966972619)) (node (lf 2056437) (lf 1130500273425743892) (lf 2056437) (lf 2056437))) (node (node (lf 5570224147) (lf 1116991672963498036) (lf 8191102043237306908684) (lf 5570224147)) (node (lf 8855301943827497320592) (lf 963856087936303132) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 135804653068439) (lf 109956800544840) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227913) (lf 1130512368859136032) (lf 3227913) (lf 3227913))) (node (node (lf 88520954912905) (lf 125353386082380) (lf 7453367392674450538516) (lf 88520954912905)) (node (lf 175926223028272) (lf 1026915279752036396) (lf 175926223028272) (lf 175926223028272)) (node (lf 123160269373646) (lf 1117010363385823316) (lf 123160269373646) (lf 123160269373646)) (node (lf 3473719) (lf 1130517867491098672) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1204359) (lf 3391859) (lf 7010438362724686807048) (lf 1204359)) (node (lf 11476967587) (lf 8855247886883911794712) (lf 7231871362397781671968) (lf 11476967587)) (node (lf 14027399365) (lf 8855464075059188760628) (lf 14027399365) (lf 14027399365)) (node (lf 16175177957) (lf 1130512367248523272) (lf 16175177957) (lf 16175177957))) (node (node (lf 95118293082253) (lf 85770967351324) (lf 936823496263729160) (lf 95118293082253)) (node (lf 97318390292645) (lf 774704902915325980) (lf 7674737351848366751806) (lf 97318390292645)) (node (lf 62127843385361) (lf 900825483691229248) (lf 62127843385361) (lf 62127843385361)) (node (lf 16645021910) (lf 1130491477466808342) (lf 16645021910) (lf 16645021910))) (node (node (lf 29139004497941) (lf 128651921014842) (lf 6051207677487115059220) (lf 29139004497941)) (node (lf 12685058197) (lf 1008892086894460956) (lf 12685058197) (lf 12685058197)) (node (lf 136353804779672) (lf 109959619182664) (lf 136353804779672) (lf 136353804779672)) (node (lf 3195157) (lf 1130514568150859812) (lf 3195157) (lf 3195157))) (node (node (lf 85772310036618) (lf 131948912214023) (lf 6493974572352735019030) (lf 85772310036618)) (node (lf 9445602264933595480224) (lf 9150611975841031946284) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1153045214564843680) (lf 125352782102612) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3162439) (lf 1130534361105285182) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 7231844327605877866504) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 864774696976515096) (lf 882793494874718240) (lf 10773348923200854310916)) (node (lf 129207314768067) (lf 1080969471201902650) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090799) (lf 1130491476795719692) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695883) (lf 94567328743468) (lf 666609717644263436) (lf 1695883)) (node (lf 16040468655) (lf 85767007715356) (lf 8191291226307494019142) (lf 16040468655)) (node (lf 1080987069898621072) (lf 963875879145603136) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2007277) (lf 1130525562327777302) (lf 2007277) (lf 2007277))) (node (node (lf 810733704834072708) (lf 963875882433953856) (lf 7010456383720266088468) (lf 810733704834072708)) (node (lf 2039961) (lf 900814488306401324) (lf 2039961) (lf 2039961)) (node (lf 1126021967331868826) (lf 8456405068) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293467) (lf 1103492970520854566) (lf 3293467) (lf 3293467))) (node (node (lf 103914654638235) (lf 119855828156506) (lf 8191102048734865047574) (lf 103914654638235)) (node (lf 55530505150531) (lf 1080962874132086836) (lf 55530505150531) (lf 55530505150531)) (node (lf 13134550210374361710628) (lf 8412724223781565628506) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3293521) (lf 138001997692998) (lf 3293521) (lf 3293521)))) (node (node (node (lf 73735) (lf 83572212318232) (lf 7231871349203642138632) (lf 73735)) (node (lf 1368103) (lf 1026904284635693080) (lf 7674701308757696561188) (lf 1368103)) (node (lf 1695823) (lf 117653516222522) (lf 1695823) (lf 1695823)) (node (lf 132507192107217) (lf 1130517865075179532) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9731940489) (lf 98965375107124) (lf 6493947545257412608012) (lf 9731940489)) (node (lf 11216124835161333661712) (lf 864776898818342940) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5704818709) (lf 9150566950839874437184) (lf 5704818709) (lf 5704818709)) (node (lf 3195139) (lf 1130517866014703642) (lf 3195139) (lf 3195139))) (node (node (lf 18143619768329) (lf 1008916276754251848) (lf 7674584206371291693076) (lf 18143619768329)) (node (lf 35738356244511) (lf 900814489111822380) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825498701915) (lf 1080987063388209228) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391789) (lf 1103496269324222506) (lf 3391789) (lf 3391789))) (node (node (lf 4228112411) (lf 128651317035019) (lf 7453376400973216923670) (lf 4228112411)) (node (lf 125357748953220) (lf 8855337974269622157364) (lf 125357748953220) (lf 125357748953220)) (node (lf 1612349146718289990) (lf 8855491123045232099428) (lf 1612349146718289990) (lf 1612349146718289990)) (node (lf 3211615) (lf 134706147213416) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 286727) (lf 3441003) (lf 7231790284410349322248) (lf 286727)) (node (lf 123705863938193) (lf 774702704428941336) (lf 8191102050933888303130) (lf 123705863938193)) (node (lf 57729796874309) (lf 8412679166894570913844) (lf 57729796874309) (lf 57729796874309)) (node (lf 1630361895557480490) (lf 1103472077786349576) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 352267) (lf 1116976279532273688) (lf 7305793433487435923464) (lf 352267)) (node (lf 129204227498147) (lf 1008889887871205400) (lf 999890383721447462) (lf 129204227498147)) (node (lf 16040845519) (lf 1117015860944044090) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 1103490770289606676) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 5100748811) (lf 7010555458514021908492) (lf 12013707411)) (node (lf 3557187603) (lf 1053928081825890332) (lf 3557187603) (lf 3557187603)) (node (lf 16711950551) (lf 1026930672914759752) (lf 16711950551) (lf 16711950551)) (node (lf 3178765) (lf 1130525562998865952) (lf 3178765) (lf 3178765))) (node (node (lf 10805780617) (lf 131950724382796) (lf 7674737328758622568468) (lf 10805780617)) (node (lf 12953575613) (lf 94566456393772) (lf 12953575613) (lf 12953575613)) (node (lf 6510338129) (lf 1053962166686400596) (lf 6510338129) (lf 6510338129)) (node (lf 3440955) (lf 138000521297968) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335435) (lf 3252619) (lf 7674521149379438624776) (lf 1335435)) (node (lf 12013854883) (lf 900803493190123544) (lf 8191102054232423186464) (lf 12013854883)) (node (lf 936859236700815496) (lf 1053941277307781172) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7584211051) (lf 1130517864806744072) (lf 7584211051) (lf 7584211051))) (node (node (lf 774698310208405636) (lf 981870490002604060) (lf 5682263784414951669772) (lf 774698310208405636)) (node (lf 97318390243469) (lf 7379508363183486566428) (lf 936853183077679166) (lf 97318390243469)) (node (lf 123709085573321) (lf 8265042170506912530496) (lf 123709085573321) (lf 123709085573321)) (node (lf 3080313) (lf 1130494776001740822) (lf 3080313) (lf 3080313))) (node (node (lf 46732801122309) (lf 131948912001035) (lf 7010438369321756573716) (lf 46732801122309)) (node (lf 4228177943) (lf 9150666010240467468316) (lf 4228177943) (lf 4228177943)) (node (lf 6376087635) (lf 9150611991234194735176) (lf 6376087635) (lf 6376087635)) (node (lf 3227927) (lf 134701181108260) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 136348770959444) (lf 8191075027137100775446) (lf 1286173)) (node (lf 5570601027) (lf 1053936879261270060) (lf 5570601027) (lf 5570601027)) (node (lf 876643) (lf 1117024657037197396) (lf 876643) (lf 876643)) (node (lf 3293511) (lf 1130514570298343492) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630814725) (lf 3506559) (lf 8191075019440519381000) (lf 4630814725)) (node (lf 11611185315) (lf 8855301930079440338968) (lf 891800694129475616) (lf 11611185315)) (node (lf 1053962173398212746) (lf 109956800512058) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1080995317913600174) (lf 1130494775330652172) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 927837190414745734) (lf 981879286095626284) (lf 6051207673089068548108) (lf 927837190414745734)) (node (lf 12819226791) (lf 1026906483658801180) (lf 8781650087062056714310) (lf 12819226791)) (node (lf 5704933443) (lf 1053947873035190336) (lf 5704933443) (lf 5704933443)) (node (lf 69826438225983) (lf 1130534358420930582) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2080579607) (lf 1053947875249963072) (lf 6125039689778361270292) (lf 2080579607)) (node (lf 32439015923739) (lf 1053936877918699564) (lf 32439015923739) (lf 32439015923739)) (node (lf 745557) (lf 1053959967663112268) (lf 745557) (lf 745557)) (node (lf 3244321) (lf 1103503965637296166) (lf 3244321) (lf 3244321))) (node (node (lf 103914654638221) (lf 1117015860944044039) (lf 8191120063133374562326) (lf 103914654638221)) (node (lf 55531042054213) (lf 864790089602433076) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820260036) (lf 8855464095949909688410) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3375445) (lf 1130525565817438282) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122439) (lf 83571944030232) (lf 8191102041038283653128) (lf 1122439)) (node (lf 1368229) (lf 83571340050456) (lf 7674728330355460833316) (lf 1368229)) (node (lf 7449747535) (lf 128649974677562) (lf 7449747535) (lf 7449747535)) (node (lf 141303419117745) (lf 1130534357749841932) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805715081) (lf 98961147199499) (lf 6125039685380314759180) (lf 10805715081)) (node (lf 16174686383) (lf 8265042150715703230492) (lf 16174686383) (lf 16174686383)) (node (lf 52232641372183) (lf 9150593972437638709312) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 1130534358689366042) (lf 3260675) (lf 3260675))) (node (node (lf 1261025489527685128) (lf 1117002668079775816) (lf 8191102047635353419796) (lf 1261025489527685128)) (node (lf 69823350956063) (lf 94563637755948) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364451407) (lf 1117018059967332428) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260721) (lf 138000118644778) (lf 3260721) (lf 3260721))) (node (node (lf 6375858207) (lf 136348771008632) (lf 8781541974282720559126) (lf 6375858207)) (node (lf 5839069255) (lf 963869282075770932) (lf 5839069255) (lf 5839069255)) (node (lf 8121032805) (lf 1080989263351119972) (lf 8121032805) (lf 8121032805)) (node (lf 3342687) (lf 5903588682303826657288) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548899) (lf 3309935) (lf 8191020976244990836744) (lf 548899)) (node (lf 1008894837687255184) (lf 8855211858086892765208) (lf 7305766421785276301338) (lf 1008894837687255184)) (node (lf 12101532526851584983048) (lf 8265123228703135580212) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 131407411765419) (lf 1130496974085505032) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1400971) (lf 810733703893778460) (lf 8781532959386884407304) (lf 1400971)) (node (lf 1053936882281627786) (lf 1026904286380720152) (lf 7453340383171314171946) (lf 1053936882281627786)) (node (lf 53331750412361) (lf 1117018059967332410) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859795) (lf 1130517865612050452) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 117656804573242) (lf 855760901994168332) (lf 14161207443)) (node (lf 12148170915) (lf 8043744272225569259548) (lf 12148170915) (lf 12148170915)) (node (lf 16711868569) (lf 109959619117128) (lf 16711868569) (lf 16711868569)) (node (lf 3293453) (lf 1103473179177041956) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 136348770959436) (lf 936830093333495828) (lf 1269787)) (node (lf 17248559295) (lf 8855401020266358947884) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457250336) (lf 1026943867054456916) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375425) (lf 1130511271360757822) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597603) (lf 3449251) (lf 5903651732698609958920) (lf 1597603)) (node (lf 1351717) (lf 1008889885857628184) (lf 7010528447911373914144) (lf 1351717)) (node (lf 58829979639883) (lf 900825483422728250) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 137997836943368) (lf 7584211023) (lf 7584211023))) (node (node (lf 253969) (lf 1116978478555529244) (lf 6272559594774731063308) (lf 253969)) (node (lf 8707709976289488486564) (lf 8043591149838238384156) (lf 7674737355146901635140) (lf 8707709976289488486564)) (node (lf 123709085524113) (lf 963875879145537600) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056427) (lf 1130500273559961622) (lf 2056427) (lf 2056427))) (node (node (lf 86321931657363) (lf 900825487650652224) (lf 8191029990041315360788) (lf 86321931657363)) (node (lf 170428463366166) (lf 810742496027377708) (lf 170428463366166) (lf 170428463366166)) (node (lf 6107586587) (lf 1080973870188331080) (lf 6107586587) (lf 6107586587)) (node (lf 3375385) (lf 1103475378334548006) (lf 3375385) (lf 3375385))) (node (node (lf 15944730714125) (lf 1080981567373705302) (lf 6272631657866327261206) (lf 15944730714125)) (node (lf 13624713411) (lf 864790088797077556) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 8855419057754612645974) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 1103512763743715396) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221568645) (lf 9060384779) (lf 6272631650169745866760) (lf 13221568645)) (node (lf 11611185285) (lf 8043681219631762702360) (lf 1071944679627227168) (lf 11611185285)) (node (lf 5436448843) (lf 117653516156986) (lf 5436448843) (lf 5436448843)) (node (lf 62129856913489) (lf 1130500272888872972) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288473613) (lf 1026915282369413164) (lf 7231799293808627335180) (lf 3288473613)) (node (lf 1450033) (lf 864776895462899740) (lf 1071978764487688286) (lf 1450033)) (node (lf 5839151123) (lf 8043744292016778559552) (lf 5839151123) (lf 5839151123)) (node (lf 1720444884026638398) (lf 1130494776270176282) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 84023517438318590189256710) (lf 109956263641095) (lf 7305631310497920057364) (lf 84023517438318590189256710)) (node (lf 12953559213) (lf 864785692092792876) (lf 12953559213) (lf 12953559213)) (node (lf 794701) (lf 1008926169741606988) (lf 794701) (lf 794701)) (node (lf 3227941) (lf 1103512761730449446) (lf 3227941) (lf 3227941))) (node (node (lf 846764701413228684) (lf 1080989262411497479) (lf 7231979443291280621590) (lf 846764701413228684)) (node (lf 97926681079912863791333380) (lf 8412580087702768582708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099008066820014244) (lf 1080983765792981082) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3539285) (lf 1130525566220091472) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122313) (lf 83571944095768) (lf 7305676339897124077576) (lf 1122313)) (node (lf 1368201) (lf 1026904284635758616) (lf 999889284209819684) (lf 1368201)) (node (lf 6375989319) (lf 981902372551442490) (lf 6375989319) (lf 6375989319)) (node (lf 9445818464107209818288) (lf 1103469879568367636) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14027071633) (lf 98965375320116) (lf 7305631306099873546252) (lf 14027071633)) (node (lf 16174686381) (lf 963856087936237596) (lf 16174686381) (lf 16174686381)) (node (lf 14967038163) (lf 9150611986836148224064) (lf 14967038163) (lf 14967038163)) (node (lf 3326211) (lf 1130494776672829472) (lf 3326211) (lf 3326211))) (node (node (lf 10268893333) (lf 5637767179) (lf 7674611227969055965204) (lf 10268893333)) (node (lf 12886466734) (lf 1026915279751970860) (lf 12886466734) (lf 12886466734)) (node (lf 105785658228184424664121374) (lf 128651317035084) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391797) (lf 1130507971886301232) (lf 3391797) (lf 3391797))) (node (node (lf 53328528777241) (lf 7379400274593406222360) (lf 999881587628425238) (lf 53328528777241)) (node (lf 7896134315035445444742) (lf 1053941275965358132) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121032777) (lf 1117021358905032810) (lf 8121032777) (lf 8121032777)) (node (lf 3375461) (lf 6493884492663606050824) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 6051207670890045292552) (lf 1204357)) (node (lf 2617548835) (lf 810731500911099928) (lf 6493992592248802672672) (lf 2617548835)) (node (lf 110514274869385) (lf 981883683269722164) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224435015574619766954) (lf 1130507969201946632) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 80999653353768227677749252) (lf 900805696441352220) (lf 891787499989942280) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 9150666008041444212760) (lf 882802290967740464) (lf 26941055131661)) (node (lf 62127843418185) (lf 128651317035066) (lf 62127843418185) (lf 62127843418185)) (node (lf 2040053) (lf 1130534358286712852) (lf 2040053) (lf 2040053))) (node (node (lf 29138736029715) (lf 123151745236999) (lf 909804097522712588) (lf 29138736029715)) (node (lf 169328347856932) (lf 9150566931048665137180) (lf 169328347856932) (lf 169328347856932)) (node (lf 16711753881) (lf 1026930672914825288) (lf 16711753881) (lf 16711753881)) (node (lf 3244303) (lf 1103478676735262756) (lf 3244303) (lf 3244303))) (node (node (lf 85232590831888008332066826) (lf 123154362794068) (lf 6125012669280108625942) (lf 85232590831888008332066826)) (node (lf 106115557105825) (lf 8634085127377715462188) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025113761) (lf 123153758814292) (lf 123710025113761) (lf 123710025113761)) (node (lf 3547567) (lf 1130525565012131902) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 6051252706886319079432) (lf 1409359877)) (node (lf 55528894341157) (lf 1116976278525132824) (lf 7674701306558673305632) (lf 55528894341157)) (node (lf 99740291233317385855918090) (lf 981890277923356730) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324303) (lf 1130484879725854732) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187975) (lf 94561892663303) (lf 7305577262904345001996) (lf 1187975)) (node (lf 8707709976289488437388) (lf 9150395794262824747036) (lf 936856481612562500) (lf 8707709976289488437388)) (node (lf 1008921229322158224) (lf 1053947873035124800) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056381) (lf 1130512368188047382) (lf 2056381) (lf 2056381))) (node (node (lf 6641530511650192507012) (lf 105558753935367) (lf 6051225691885624573972) (lf 6641530511650192507012)) (node (lf 1482905) (lf 8412526040109193527340) (lf 1482905) (lf 1482905)) (node (lf 122610245066955) (lf 125351037141068) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162395) (lf 1130507971215212582) (lf 3162395) (lf 3162395))) (node (node (lf 2214830101) (lf 1053962168632688730) (lf 738672809240461334) (lf 2214830101)) (node (lf 14161600707) (lf 981883680853540916) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 1026938371241181270) (lf 1876069) (lf 1876069)) (node (lf 3391821) (lf 1130517868967493702) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074183301) (lf 702645114081869848) (lf 7305649318299359805448) (lf 11074183301)) (node (lf 125906229502117) (lf 83568521478168) (lf 7010528450110397169700) (lf 125906229502117)) (node (lf 5167996941) (lf 128649974612026) (lf 5167996941) (lf 5167996941)) (node (lf 1657386792662138960) (lf 1103490769752735756) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5435957257) (lf 1116987274648551468) (lf 5903651734897633214476) (lf 5435957257)) (node (lf 1369129474381414416) (lf 8265006121918684200988) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14698569923) (lf 8265123235300205346880) (lf 14698569923) (lf 14698569923)) (node (lf 17248952513) (lf 1130507970409906202) (lf 17248952513) (lf 17248952513))) (node (node (lf 117657878806662) (lf 109956800512011) (lf 6272631656766815633428) (lf 117657878806662)) (node (lf 12684992669) (lf 8855301941074556616748) (lf 12684992669) (lf 12684992669)) (node (lf 630813) (lf 1117012562409111628) (lf 630813) (lf 630813)) (node (lf 3195179) (lf 1130507971483648042) (lf 3195179) (lf 3195179))) (node (node (lf 2214846487) (lf 1080992560946429959) (lf 7305793441184017317910) (lf 2214846487)) (node (lf 109964384813188) (lf 900818887158333492) (lf 109964384813188) (lf 109964384813188)) (node (lf 7047012391) (lf 8855491120846208843872) (lf 7047012391) (lf 7047012391)) (node (lf 3490135) (lf 134705073422430) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205138888510980100) (lf 963853888912556043) (lf 792708308187611144) (lf 9740205138888510980100)) (node (lf 96768164659336) (lf 83571340115992) (lf 7453340380972290916390) (lf 96768164659336)) (node (lf 14027448519) (lf 1008926169741606970) (lf 14027448519) (lf 14027448519)) (node (lf 811059) (lf 1103473178103300116) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 1026919680415924276) (lf 7305649320498383061004) (lf 1543675923)) (node (lf 12953460881) (lf 1053928081825824796) (lf 12953460881) (lf 12953460881)) (node (lf 14967038103) (lf 1053947874377547840) (lf 14967038103) (lf 14967038103)) (node (lf 3547567) (lf 1103486373048336416) (lf 3547567) (lf 3547567))) (node (node (lf 10805780631) (lf 123151745384455) (lf 7305766418486741418004) (lf 10805780631)) (node (lf 1564846) (lf 94566456328236) (lf 1564846) (lf 1564846)) (node (lf 123710025195727) (lf 981902372551442516) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522869) (lf 1130512369932877872) (lf 3522869) (lf 3522869))) (node (node (lf 87045020344130017658339344) (lf 8412417942723020161048) (lf 6493974574551758274586) (lf 87045020344130017658339344)) (node (lf 963883583311200390) (lf 963869282075836468) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642313) (lf 1103463281693196296) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539301) (lf 630578721601978376) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 6272559592575707807752) (lf 155653)) (node (lf 106113677893785) (lf 774702702684110872) (lf 6272640667264605274138) (lf 106113677893785)) (node (lf 57729796874311) (lf 1080962874132299828) (lf 57729796874311) (lf 57729796874311)) (node (lf 1630363545429098570) (lf 1130488177992351752) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1138699) (lf 1026904287253135384) (lf 8191210127429340741640) (lf 1138699)) (node (lf 10994736873683535806474) (lf 8412724187497681911832) (lf 891803992664358950) (lf 10994736873683535806474)) (node (lf 16040714443) (lf 1026943867054456890) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 1103486372243030036) (lf 2007267) (lf 2007267))) (node (node (lf 5570256915) (lf 98965375664180) (lf 6494019602851450667020) (lf 5570256915)) (node (lf 1466419) (lf 981870486714220572) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 963880277192048712) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260681) (lf 1130514567882424352) (lf 3260681) (lf 3260681))) (node (node (lf 10268876937) (lf 128652189450316) (lf 7674728321559367811092) (lf 10268876937)) (node (lf 175926223028256) (lf 1053936877918912556) (lf 175926223028256) (lf 175926223028256)) (node (lf 123160269340878) (lf 117656200593492) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522871) (lf 1103503966308384816) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335431) (lf 3424627) (lf 7231799291609604079624) (lf 1335431)) (node (lf 12013838499) (lf 9150395792063801491480) (lf 7305658338692754096160) (lf 12013838499)) (node (lf 114912455598217) (lf 9150611980239078457396) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175177901) (lf 1103492968507588616) (lf 16175177901) (lf 16175177901))) (node (node (lf 95118293049477) (lf 85767544340491) (lf 999873891047030792) (lf 95118293049477)) (node (lf 97318390292621) (lf 774704903452196892) (lf 891817186803892286) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 900825484228100160) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2039929) (lf 1103472078725873686) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 128649974464523) (lf 6124994653782087483412) (lf 46731190542357)) (node (lf 12148056213) (lf 8855464061865049227292) (lf 12148056213) (lf 12148056213)) (node (lf 1117015867253129368) (lf 981894678385999944) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3277077) (lf 1103496268921569316) (lf 3277077) (lf 3277077))) (node (node (lf 119857237680266) (lf 131950455947348) (lf 7010483406417541988374) (lf 119857237680266)) (node (lf 1597507) (lf 1026915281496997932) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 1080992560946430036) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 1103490773510832196) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 3408255) (lf 7305631303900850290696) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 8265006119719660945432) (lf 7453376406470775062560) (lf 10773348927598900822020)) (node (lf 1053962173398212802) (lf 1116998268757737530) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 131957436268750) (lf 1103472078054785036) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1433735) (lf 94567328809004) (lf 8781316788803793485836) (lf 1433735)) (node (lf 11745452199) (lf 85767544586268) (lf 936857581124190278) (lf 11745452199)) (node (lf 1728595) (lf 981890277923520576) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 134700241584150) (lf 2007229) (lf 2007229))) (node (node (lf 810733705035423876) (lf 1008911878976176192) (lf 7305604288900155785236) (lf 810733705035423876)) (node (lf 136352328220824) (lf 94563100737580) (lf 136352328220824) (lf 136352328220824)) (node (lf 1126021967331803290) (lf 981902372551442508) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326235) (lf 1130514568285077542) (lf 3326235) (lf 3326235))) (node (node (lf 86322065875085) (lf 119856096591962) (lf 747680008495218710) (lf 86322065875085)) (node (lf 55531042021443) (lf 1116991671687921716) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603336999258325028) (lf 8634085152666482901082) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342673) (lf 1103512763877933126) (lf 3342673) (lf 3342673)))) (node (node (node (lf 188423) (lf 900803497418096664) (lf 7305658325498614562824) (lf 188423)) (node (lf 319523) (lf 1053925882802569240) (lf 855774096133701668) (lf 319523)) (node (lf 5436465227) (lf 119852807913530) (lf 5436465227) (lf 5436465227)) (node (lf 141303419363505) (lf 1130525561656688652) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805715085) (lf 900818886352863239) (lf 7010456379322219577356) (lf 10805715085)) (node (lf 11879702701) (lf 900805692481929244) (lf 11879702701) (lf 11879702701)) (node (lf 1531270608053633044) (lf 981890280339488832) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3219847) (lf 1130525562596212762) (lf 3219847) (lf 3219847))) (node (node (lf 18143619751945) (lf 1026930675263766600) (lf 6272640663966070390804) (lf 18143619751945)) (node (lf 69823350956091) (lf 8043681230626878980140) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701911) (lf 1117015860944044108) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178801) (lf 1130517867088445482) (lf 3178801) (lf 3178801))) (node (node (lf 6375596059) (lf 128652189614186) (lf 7674737329858134196246) (lf 6375596059)) (node (lf 1630279) (lf 9150485879449511854132) (lf 1630279) (lf 1630279)) (node (lf 1612349146718289958) (lf 9150639028225121796196) (lf 1612349146718289958) (lf 1612349146718289958)) (node (lf 3244383) (lf 138004682096744) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548871) (lf 3457387) (lf 7305577260705321746440) (lf 548871)) (node (lf 123708011454621) (lf 7895981166252251250712) (lf 6494019610548032061466) (lf 123708011454621)) (node (lf 44535120437257) (lf 8855401024664405458996) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407546245323) (lf 1130493675550572552) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 614411) (lf 1116976278524854283) (lf 7674728314962298044424) (lf 614411)) (node (lf 783720904639398026) (lf 8634103130781108699160) (lf 8781650069469870669862) (lf 783720904639398026)) (node (lf 8781650092566125297862) (lf 123153758814266) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056419) (lf 1130512368053829652) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 9328754746) (lf 792710507210866700) (lf 14161191059)) (node (lf 483379) (lf 1080949679992766492) (lf 483379) (lf 483379)) (node (lf 15101255833) (lf 1053952271081635912) (lf 15101255833) (lf 15101255833)) (node (lf 3195149) (lf 134700912672800) (lf 3195149) (lf 3195149))) (node (node (lf 10805780617) (lf 136347495530503) (lf 8191246162823429537812) (lf 10805780617)) (node (lf 106115691421857) (lf 8043744281021662281772) (lf 106115691421857) (lf 106115691421857)) (node (lf 6510338081) (lf 1080983764853276756) (lf 6510338081) (lf 6510338081)) (node (lf 3473723) (lf 1103512762401538096) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597579) (lf 3375481) (lf 8191029983444245594120) (lf 1597579)) (node (lf 15235080355) (lf 83567984459800) (lf 747685506053357600) (lf 15235080355)) (node (lf 1663051) (lf 9150666023434607001652) (lf 1663051) (lf 1663051)) (node (lf 69826572574827) (lf 1103503963624030216) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 774704907479523466) (lf 1008892087766876188) (lf 5903624713299868942348) (lf 774704907479523466)) (node (lf 103915460010125) (lf 810733699934355484) (lf 8781587032269226901566) (lf 103915460010125)) (node (lf 132505178595529) (lf 8855337980866691924032) (lf 132505178595529) (lf 132505178595529)) (node (lf 25233924200) (lf 1103475377260806166) (lf 25233924200) (lf 25233924200))) (node (node (lf 83417800140907063963435012) (lf 131950724382778) (lf 7231799298206673846292) (lf 83417800140907063963435012)) (node (lf 170428463464486) (lf 1116978477951549468) (lf 170428463464486) (lf 170428463464486)) (node (lf 6376087627) (lf 8855491107652069310536) (lf 6376087627) (lf 6376087627)) (node (lf 3277079) (lf 137999715991588) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236565) (lf 981902375571374166) (lf 720658410730946582) (lf 18143888236565)) (node (lf 5033746499) (lf 9150666019036560490540) (lf 5033746499) (lf 5033746499)) (node (lf 811075) (lf 131949851967572) (lf 811075) (lf 811075)) (node (lf 3342663) (lf 1103496271069052996) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9463472261) (lf 3539327) (lf 720650714149552136) (lf 9463472261)) (node (lf 15369281699) (lf 864774699795087384) (lf 909815092638990368) (lf 15369281699)) (node (lf 1053962173196812426) (lf 1008916274136809530) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 131957436039342) (lf 1103475376589717516) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1187857) (lf 1008900880973791239) (lf 6124994649384040972300) (lf 1187857)) (node (lf 16040452263) (lf 1080949679992553500) (lf 1071965570348154950) (lf 16040452263)) (node (lf 5704933395) (lf 1080969471202066496) (lf 5704933395) (lf 5704933395)) (node (lf 210015244632158) (lf 1130491477735243802) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 47830836387863) (lf 1080969471201902599) (lf 6272613642368306118676) (lf 47830836387863)) (node (lf 1414164371814629418) (lf 1116987273641410604) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 745549) (lf 1080981565829988428) (lf 745549) (lf 745549)) (node (lf 3277089) (lf 1130525563401519142) (lf 3277089) (lf 3277089))) (node (node (lf 103914386137229) (lf 1117015861950873696) (lf 765694407004733462) (lf 103914386137229)) (node (lf 55531042086981) (lf 864790090139303988) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260004) (lf 8855491117547673960538) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391829) (lf 134703731245130) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1237127) (lf 83567984181259) (lf 747672311913824264) (lf 1237127)) (node (lf 11208532105) (lf 963853888913047576) (lf 7674737337554715590692) (lf 11208532105)) (node (lf 5302214727) (lf 131948912214074) (lf 5302214727) (lf 5302214727)) (node (lf 1153054011731837136) (lf 1103464382010146836) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 11879456905) (lf 98965375254580) (lf 6272613637970259607564) (lf 11879456905)) (node (lf 132504104607919) (lf 8855337961075482624028) (lf 132504104607919) (lf 132504104607919)) (node (lf 1540282755446358086) (lf 1008911878103760960) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 3285391) (lf 1103472079396962336) (lf 3285391) (lf 3285391))) (node (node (lf 1261025489527668744) (lf 109960223506504) (lf 747678908983590932) (lf 1261025489527668744)) (node (lf 4228341791) (lf 963864884029259820) (lf 4228341791) (lf 4228341791)) (node (lf 69825364418639) (lf 125352782102604) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309873) (lf 1103512761998884906) (lf 3309873) (lf 3309873))) (node (node (lf 1318945) (lf 6346382606463792283672) (lf 909809595080851478) (lf 1318945)) (node (lf 5839052867) (lf 981883680853688372) (lf 5839052867) (lf 5839052867)) (node (lf 7047258185) (lf 1117018060370149476) (lf 7047258185) (lf 7047258185)) (node (lf 3375457) (lf 6051162634893771505672) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 666607518621007880) (lf 77978150488493595035746308)) (node (lf 1008911880453062800) (lf 9150359763266782461976) (lf 7674701303260138422298) (lf 1008911880453062800)) (node (lf 12101532530700077006856) (lf 8412697181293080428596) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 9224444023324234498250) (lf 1103478674856214536) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1663115) (lf 810733704162213916) (lf 7453376393276635529224) (lf 1663115)) (node (lf 1053937981793255562) (lf 8855491081263790243864) (lf 855777394668585002) (lf 1053937981793255562)) (node (lf 62127843434569) (lf 125352782102586) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859763) (lf 1103503964429336596) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 117657073008698) (lf 882782499758440460) (lf 14161240211)) (node (lf 12148170899) (lf 8412679153700431380508) (lf 12148170899) (lf 12148170899)) (node (lf 16711950537) (lf 963880277192114248) (lf 16711950537) (lf 16711950537)) (node (lf 3326221) (lf 1130494776941264932) (lf 3326221) (lf 3326221))) (node (node (lf 50031738724379) (lf 117656804573268) (lf 8781587009179482718228) (lf 50031738724379)) (node (lf 106115691323553) (lf 8412697176895033917484) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321425) (lf 1053965465221333076) (lf 15101321425) (lf 15101321425)) (node (lf 3408193) (lf 1130512370872401982) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 6125012661583527231496) (lf 7158066364012550996100)) (node (lf 29140078338083) (lf 1026904284635545624) (lf 765699904562872352) (lf 29140078338083)) (node (lf 58829979607107) (lf 105558217064506) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826572574799) (lf 1103512759717183496) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 647185) (lf 1116978478823964700) (lf 6493920523659648335884) (lf 647185)) (node (lf 8707655931444491223180) (lf 8264952078723155656732) (lf 8191246189211708604484) (lf 8707655931444491223180)) (node (lf 132505178546321) (lf 981890277923455040) (lf 132505178546321) (lf 132505178546321)) (node (lf 2056411) (lf 1130507970141470742) (lf 2056411) (lf 2056411))) (node (node (lf 99516339626131) (lf 900825487919087680) (lf 675621314945531924) (lf 99516339626131)) (node (lf 1581237) (lf 810742496564248620) (lf 1581237) (lf 1581237)) (node (lf 6107521051) (lf 117653516222540) (lf 6107521051) (lf 6107521051)) (node (lf 3408153) (lf 1130496976098770982) (lf 3408153) (lf 3408153))) (node (node (lf 1946378261) (lf 1117010364392734806) (lf 6493992586751244533782) (lf 1946378261)) (node (lf 14161584323) (lf 900818886352912436) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 981902374967394390) (lf 15772442819) (lf 15772442819)) (node (lf 3244363) (lf 1130534361507938372) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000375941) (lf 117656804573195) (lf 6493992579054663139336) (lf 10000375941)) (node (lf 15369347237) (lf 8412616101106624823320) (lf 7010510435711887654948) (lf 15369347237)) (node (lf 44535388921869) (lf 119852807847994) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913457) (lf 1103486371706159116) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5435957261) (lf 1053936877918584843) (lf 7305586270103599759372) (lf 5435957261)) (node (lf 35737416605713) (lf 864776895999770652) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107586627) (lf 8412679173491640680512) (lf 6107586627) (lf 6107586627)) (node (lf 17249018097) (lf 1130496975293464602) (lf 17249018097) (lf 17249018097))) (node (node (lf 83573018345606) (lf 109960223096904) (lf 7674566191972782178324) (lf 83573018345606)) (node (lf 12953559197) (lf 8043645201829859950636) (lf 12953559197) (lf 12953559197)) (node (lf 794653) (lf 1026940568519524428) (lf 794653) (lf 794653)) (node (lf 3260709) (lf 1130534359494672422) (lf 3260709) (lf 3260709))) (node (node (lf 846763051944411276) (lf 1080989262411497483) (lf 7305766419586253045782) (lf 846763051944411276)) (node (lf 125907571876035) (lf 8855301945472603127860) (lf 125907571876035) (lf 125907571876035)) (node (lf 7449944163) (lf 1117012562812010586) (lf 7449944163) (lf 7449944163)) (node (lf 3359063) (lf 134704133898320) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40133852274697) (lf 83568521052171) (lf 765686710423339016) (lf 40133852274697)) (node (lf 1450149) (lf 1053925882802634776) (lf 7010528451209908797478) (lf 1450149)) (node (lf 7449731143) (lf 1026938369496236090) (lf 7449731143) (lf 7449731143)) (node (lf 1153054011731607728) (lf 1130491477332590612) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14027202705) (lf 963869285364187188) (lf 7453205258689818394636) (lf 14027202705)) (node (lf 106114751766673) (lf 981870486714155036) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134423) (lf 1026926276613275712) (lf 14430134423) (lf 14430134423)) (node (lf 3449251) (lf 1130496975696117792) (lf 3449251) (lf 3449251))) (node (node (lf 10268893333) (lf 9328820300) (lf 7010555462912068419604) (lf 10268893333)) (node (lf 1573055) (lf 1053936877918847020) (lf 1573055) (lf 1573055)) (node (lf 105785658228184424395685918) (lf 1117024657037197388) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3424565) (lf 1103489672657010736) (lf 3424565) (lf 3424565))) (node (node (lf 53330676293661) (lf 702645109854011416) (lf 1071939182069088278) (lf 53330676293661)) (node (lf 927851487757353094) (lf 1080962874132234292) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66528037642341) (lf 1117024657439916144) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391845) (lf 7231754255613330292744) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 6124994647185017716744) (lf 1335429)) (node (lf 2885984291) (lf 810731501447970840) (lf 7010501426313609642016) (lf 2885984291)) (node (lf 14027399367) (lf 8412724202890844700724) (lf 14027399367) (lf 14027399367)) (node (lf 16175177963) (lf 1103489669972656136) (lf 16175177963) (lf 16175177963))) (node (node (lf 81000833945388945089052676) (lf 85770967285788) (lf 8781541966586139164680) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 1116976278928293912) (lf 7305793463174249873470) (lf 24741897609229)) (node (lf 62128917192781) (lf 1117024657037197370) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007269) (lf 1103466581167652886) (lf 2007269) (lf 2007269))) (node (node (lf 46730922074131) (lf 123151745237003) (lf 999876090070286348) (lf 46730922074131)) (node (lf 169328347856916) (lf 981870489130188828) (lf 169328347856916) (lf 169328347856916)) (node (lf 136354475983048) (lf 1053952271081701448) (lf 136354475983048) (lf 136354475983048)) (node (lf 3260687) (lf 1130500274499485732) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897477251082) (lf 123154631229524) (lf 6272586621870053474326) (lf 85232590957989897477251082)) (node (lf 12953460897) (lf 8855446056262632734764) (lf 12953460897) (lf 12953460897)) (node (lf 17248821457) (lf 1053967664244621396) (lf 17248821457) (lf 17248821457)) (node (lf 3178821) (lf 134702925938750) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 6125039683181291503624) (lf 2483101701)) (node (lf 55528894275589) (lf 83571339903000) (lf 7305793446681575456800) (lf 55528894275589)) (node (lf 99740291233317385788735498) (lf 1008911876090232890) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523735119) (lf 1103464381473275916) (lf 8523735119) (lf 8523735119))) (node (node (lf 1433745) (lf 94567328596012) (lf 7453151215494289850380) (lf 1433745)) (node (lf 11879702699) (lf 810733703289798684) (lf 8781587035567761784900) (lf 11879702699)) (node (lf 1080978823360086160) (lf 1080969471202000960) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2105589) (lf 1130514567211335702) (lf 2105589) (lf 2105589))) (node (node (lf 702645114753925252) (lf 105562176651328) (lf 6125012668180596998164) (lf 702645114753925252)) (node (lf 2039989) (lf 8855247897879028072492) (lf 2039989) (lf 2039989)) (node (lf 122610245066907) (lf 128649974677580) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 1103489671985922086) (lf 3195163) (lf 3195163))) (node (node (lf 1946329101) (lf 1053962168901124186) (lf 7010510428015306260502) (lf 1946329101)) (node (lf 15235342531) (lf 1008905279020417076) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 8855491115348650704982) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178833) (lf 1103503967784779846) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221666949) (lf 774702708119928856) (lf 738665112659066888) (lf 13221666949)) (node (lf 125905692565637) (lf 963853888912982040) (lf 765702103586127908) (lf 125905692565637)) (node (lf 5436448837) (lf 131948912148538) (lf 5436448837) (lf 5436448837)) (node (lf 1657386792662138928) (lf 1130512367516958732) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3288604689) (lf 1116987274916986924) (lf 6051225687487578062860) (lf 3288604689)) (node (lf 1369155862660481040) (lf 8412580074508629049372) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14698569875) (lf 8412697187890150195264) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 1130511268944838682) (lf 17248821441) (lf 17248821441))) (node (node (lf 1253401) (lf 109960491597896) (lf 6493992585651732906004) (lf 1253401)) (node (lf 864795044384964764) (lf 9150449846254446313516) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 12839366270349736509468) (lf 119855223881804) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3244331) (lf 1130511270018580522) (lf 3244331) (lf 3244331))) (node (node (lf 4228128799) (lf 1080992560946429963) (lf 7674728322658879438870) (lf 4228128799)) (node (lf 1026930679425286276) (lf 8043681235024925491252) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449894951) (lf 1053965466563592288) (lf 7449894951) (lf 7449894951)) (node (lf 3178845) (lf 138003608305758) (lf 3178845) (lf 3178845)))) (node (node (node (lf 9740205143287027277830) (lf 981868290710913048) (lf 7231979435594699227144) (lf 9740205143287027277830)) (node (lf 1400875) (lf 8043744270026546003992) (lf 855775195645329446) (lf 1400875)) (node (lf 14966989007) (lf 1026940568519524410) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 1130494775867523092) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 1053941278180196404) (lf 738667311682322444) (lf 1812111379)) (node (lf 16174817457) (lf 1080949679992700956) (lf 16174817457) (lf 16174817457)) (node (lf 14430036119) (lf 9150666030031676768320) (lf 14430036119) (lf 14430036119)) (node (lf 3383707) (lf 1130507970812559392) (lf 3383707) (lf 3383707))) (node (node (lf 10268893321) (lf 123154362794060) (lf 7674701299961603538964) (lf 10268893321)) (node (lf 1581121) (lf 963864884029325356) (lf 1581121) (lf 1581121)) (node (lf 123710025162959) (lf 1026938369496236116) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359031) (lf 1103492971191943216) (lf 3359031) (lf 3359031))) (node (node (lf 87046200935750735069642768) (lf 8855139800492854706200) (lf 7010483408616565243930) (lf 87046200935750735069642768)) (node (lf 1646665) (lf 981883680853753908) (lf 1646665) (lf 1646665)) (node (lf 13282196226605860028488) (lf 1130484879457419272) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3408231) (lf 5682263782215928414216) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 286725) (lf 3359083) (lf 6493920521460625080328) (lf 286725)) (node (lf 123705863938201) (lf 7379472332187444281368) (lf 7010510430214329516058) (lf 123705863938201)) (node (lf 44535120453641) (lf 1116991671688134708) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545429098538) (lf 1103469878763061256) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 106507) (lf 1053925885017407512) (lf 855758702970912776) (lf 106507)) (node (lf 10994736881380184383498) (lf 8855446045267516456984) (lf 8191264187117543702566) (lf 10994736881380184383498)) (node (lf 14966972615) (lf 1053965465221333050) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 1130507970007253012) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 105562444922938) (lf 7010528436916257636364) (lf 10134659219)) (node (lf 434227) (lf 1008892084881096732) (lf 434227) (lf 434227)) (node (lf 9076798001593970114710) (lf 981894675969966152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293449) (lf 1103496268653133856) (lf 3293449) (lf 3293449))) (node (node (lf 10268876937) (lf 131950455947340) (lf 882786897804951572) (lf 10268876937)) (node (lf 1441187619047604256) (lf 1080958476085788716) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610177982670) (lf 1008926169741606996) (lf 122610177982670) (lf 122610177982670)) (node (lf 3359035) (lf 1130525564072607792) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 3473779) (lf 7305586267904576503816) (lf 1597575)) (node (lf 15235063971) (lf 810731504266543128) (lf 7453232291282698944544) (lf 15235063971)) (node (lf 13490495625) (lf 1026919679543509044) (lf 13490495625) (lf 13490495625)) (node (lf 15906676909) (lf 1130514566271811592) (lf 15906676909) (lf 15906676909))) (node (node (lf 6346382602072256233604) (lf 85771235786780) (lf 1071931485487693832) (lf 6346382602072256233604)) (node (lf 103915460059301) (lf 9150359765465805717532) (lf 7674755366246876266558) (lf 103915460059301)) (node (lf 101553901283135817486237712) (lf 7896107289032050409536) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 25233924200) (lf 1130493676490096662) (lf 25233924200) (lf 25233924200))) (node (node (lf 46732801155093) (lf 128652189450298) (lf 6272568606372032331796) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 1026906485403975708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136354475868312) (lf 1008916276150272072) (lf 136354475868312) (lf 136354475868312)) (node (lf 3162391) (lf 1130517866685792292) (lf 3162391) (lf 3162391))) (node (node (lf 981870491076804746) (lf 136348502523988) (lf 7305631311597431685142) (lf 981870491076804746)) (node (lf 4765294659) (lf 8855491092258906521644) (lf 4765294659) (lf 4765294659)) (node (lf 827491) (lf 1117021358502264916) (lf 827491) (lf 827491)) (node (lf 3227975) (lf 1130512371275055172) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483200005) (lf 3441023) (lf 7453205256490795139080) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 8412580072309605793816) (lf 7674737335355692335136) (lf 88255274414894044026257412)) (node (lf 981897982089117834) (lf 105561572507706) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131957436268718) (lf 1130493675819008012) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1695879) (lf 963864884028997639) (lf 5682272791614206427148) (lf 1695879)) (node (lf 12819226795) (lf 981870486714007580) (lf 8781587036667273412678) (lf 12819226795)) (node (lf 5839167571) (lf 1008911876090396736) (lf 5839167571) (lf 5839167571)) (node (lf 1941693) (lf 137998776467478) (lf 1941693) (lf 1941693))) (node (node (lf 1237015) (lf 1026926274868150279) (lf 7453178241490100633620) (lf 1237015)) (node (lf 34638576115755) (lf 981879282807029804) (lf 34638576115755) (lf 34638576115755)) (node (lf 1126020317460381850) (lf 1008923970718318668) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178785) (lf 1103496269055787046) (lf 3178785) (lf 3178785))) (node (node (lf 103914386186389) (lf 1026943867054456839) (lf 6494019608349008805910) (lf 103914386186389)) (node (lf 46734412161093) (lf 98964502691892) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603338648727093284) (lf 1008926171754922074) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3277139) (lf 1130534361642156102) (lf 3277139) (lf 3277139)))) (node (node (node (lf 319495) (lf 900803497686532120) (lf 7453232278088559411208) (lf 319495)) (node (lf 95668720124038) (lf 1080947480969445400) (lf 8781505953182282924068) (lf 95668720124038)) (node (lf 5436465223) (lf 123151745450042) (lf 5436465223) (lf 5436465223)) (node (lf 132507191877809) (lf 134699570495500) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456909) (lf 900818890580885556) (lf 7305604284502109274124) (lf 11879456909)) (node (lf 106114751783085) (lf 900805693018800156) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761367) (lf 8412724209487914467392) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 134700510019610) (lf 3227907) (lf 3227907))) (node (node (lf 1261025489527685140) (lf 1080973870792310856) (lf 7305658332095684329492) (lf 1261025489527685140)) (node (lf 4362592287) (lf 9150485875051465343020) (lf 4362592287) (lf 4362592287)) (node (lf 69825498701903) (lf 123153758814284) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211569) (lf 1130525563669954602) (lf 3211569) (lf 3211569))) (node (node (lf 4228112407) (lf 1117024658312331376) (lf 8191246163922941165590) (lf 4228112407)) (node (lf 47834058006599) (lf 900818889976905780) (lf 47834058006599) (lf 47834058006599)) (node (lf 1612345847780524070) (lf 1053967665586847844) (lf 1612345847780524070) (lf 1612345847780524070)) (node (lf 3277151) (lf 5460866824533992112136) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286739) (lf 3162479) (lf 7453151213295266594824) (lf 286739)) (node (lf 123708011454617) (lf 8412490000317058220056) (lf 7010528444612839030810) (lf 123708011454617)) (node (lf 57729259970569) (lf 9150548929844295155764) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411962059) (lf 1103473177297993736) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1155211) (lf 1116976279800709144) (lf 8191237149027105013768) (lf 1155211)) (node (lf 8633859947400709554314) (lf 8855464059666025971736) (lf 7010555475006696325162) (lf 8633859947400709554314)) (node (lf 1712209) (lf 1053967664244621370) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 1130514567077117972) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 5637619723) (lf 7453340366678639755276) (lf 10403111059)) (node (lf 417827) (lf 1116978477548601372) (lf 417827) (lf 417827)) (node (lf 16711868617) (lf 1080973869248512072) (lf 16711868617) (lf 16711868617)) (node (lf 3244301) (lf 137999447556128) (lf 3244301) (lf 3244301))) (node (node (lf 1319065) (lf 136348502523980) (lf 891794097059708948) (lf 1319065)) (node (lf 12953575601) (lf 8265105209906579554348) (lf 12953575601) (lf 12953575601)) (node (lf 53332689952801) (lf 1117012562409111636) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522875) (lf 1130534360165761072) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3408249) (lf 675614717875765256) (lf 1335443)) (node (lf 12013887651) (lf 83568521330712) (lf 8781397864592202580000) (lf 12013887651)) (node (lf 50033081294923) (lf 1080962875072053300) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856929871) (lf 1130525561388253192) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 774704907278172292) (lf 1026906486276390940) (lf 6051198665889813790732) (lf 774704907278172292)) (node (lf 130303739076749) (lf 810733700471226396) (lf 1071961172301643838) (lf 130303739076749)) (node (lf 132506252353743) (lf 900825487046672448) (lf 132506252353743) (lf 132506252353743)) (node (lf 2040055) (lf 1130496975025029142) (lf 2040055) (lf 2040055))) (node (node (lf 83418980732527781374738436) (lf 136348770959418) (lf 7305586274501646270484) (lf 83418980732527781374738436)) (node (lf 170428463464470) (lf 810742494819418156) (lf 170428463464470) (lf 170428463464470)) (node (lf 6376087579) (lf 1053952272424058952) (lf 6376087579) (lf 6376087579)) (node (lf 3293463) (lf 1103512761596231716) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236557) (lf 1008923973335646294) (lf 8781370837496880168982) (lf 18143888236557)) (node (lf 5570650179) (lf 1080958477025542188) (lf 5570650179) (lf 5570650179)) (node (lf 15772459235) (lf 136347898544212) (lf 15772459235) (lf 15772459235)) (node (lf 3424585) (lf 1103503967650562116) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10000343173) (lf 83571943604235) (lf 8781370829800298774536) (lf 10000343173)) (node (lf 125905692565667) (lf 900803493458673688) (lf 936836690403262496) (lf 125905692565667)) (node (lf 8634058124478159274122) (lf 109959619084346) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407344681134) (lf 1130496974353940492) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1140957193) (lf 1008900880973791243) (lf 6272568601973985820684) (lf 1140957193)) (node (lf 16040583343) (lf 1116978477548388380) (lf 999910174930747466) (lf 16040583343)) (node (lf 6107619411) (lf 1116998268757901376) (lf 6107619411) (lf 6107619411)) (node (lf 210015244632126) (lf 1130493676758532122) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 5838675991) (lf 1116998270033264704) (lf 6493974571253223391252) (lf 5838675991)) (node (lf 1414164371814629402) (lf 94566456180780) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 745501) (lf 1117010363385823308) (lf 745501) (lf 745501)) (node (lf 3178789) (lf 134701315325990) (lf 3178789) (lf 3178789))) (node (node (lf 720662262378037388) (lf 1117015860944044043) (lf 7674638250666331865110) (lf 720662262378037388)) (node (lf 55531042021381) (lf 8043645206227906461748) (lf 55531042021381) (lf 55531042021381)) (node (lf 1099004218327990436) (lf 1053962168028708954) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473749) (lf 138002266128458) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1368199) (lf 83572212465688) (lf 8781397851398063046664) (lf 1368199)) (node (lf 1450151) (lf 981868287690965016) (lf 8191246171619522560036) (lf 1450151)) (node (lf 6375989323) (lf 136347495596090) (lf 6375989323) (lf 6375989323)) (node (lf 1153054011731837104) (lf 1130485979774369812) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14026940553) (lf 98965106884660) (lf 6493974566855176880140) (lf 14026940553)) (node (lf 12953460909) (lf 900805695837372444) (lf 12953460909) (lf 12953460909)) (node (lf 1540282755446358038) (lf 8634103152771341254720) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 3293443) (lf 1130493677161185312) (lf 3293443) (lf 3293443))) (node (node (lf 88520954929301) (lf 5637767175) (lf 6494019607249497178132) (lf 88520954929301)) (node (lf 8523341883) (lf 981879282807177260) (lf 8523341883) (lf 8523341883)) (node (lf 69825364418591) (lf 1080992560946430028) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326257) (lf 1130534359763107882) (lf 3326257) (lf 3326257))) (node (node (lf 35736342749209) (lf 702645108646051864) (lf 936831192845123606) (lf 35736342749209)) (node (lf 5839118407) (lf 1008905279020564532) (lf 5839118407) (lf 5839118407)) (node (lf 8121098345) (lf 9150666053121420951658) (lf 8121098345) (lf 8121098345)) (node (lf 3514795) (lf 6124949611188743929864) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 8781316786604770230280) (lf 1106053)) (node (lf 1008911880453030032) (lf 774702707247513624) (lf 7674737332057157451802) (lf 1008911880453030032)) (node (lf 114912455614661) (lf 8855419039062914973748) (lf 114912455614661) (lf 114912455614661)) (node (lf 9224444023324234498218) (lf 1130500272620437512) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1155085) (lf 85771235573788) (lf 7674737322161552801800) (lf 1155085)) (node (lf 1417261) (lf 9150638986443679940632) (lf 7674701315354766327856) (lf 1417261)) (node (lf 62128917192783) (lf 1080992560946430010) (lf 62128917192783) (lf 62128917192783)) (node (lf 1728691) (lf 134700107366420) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 119855827861562) (lf 7453376395475658784780) (lf 7748434236364146507923)) (node (lf 98968060313746) (lf 8265123215508996046876) (lf 98968060313746) (lf 98968060313746)) (node (lf 15101141145) (lf 981894675970031688) (lf 15101141145) (lf 15101141145)) (node (lf 3162383) (lf 1103475378200330276) (lf 3162383) (lf 3162383))) (node (node (lf 50031738740763) (lf 117653516222475) (lf 999880488116797460) (lf 50031738740763)) (node (lf 141300197744801) (lf 8855419034664868462636) (lf 141300197744801) (lf 141300197744801)) (node (lf 17248821471) (lf 1080987063388209236) (lf 17248821471) (lf 17248821471)) (node (lf 3440961) (lf 1130514569895690302) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3506553) (lf 7305604282303086018568) (lf 1089541)) (node (lf 55528894275619) (lf 1053925882802421784) (lf 7010555469509138186272) (lf 55528894275619)) (node (lf 99739700883462732043010058) (lf 105558753935418) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523735147) (lf 1130534357481406472) (lf 8523735147) (lf 8523735147))) (node (node (lf 9961593097067841011718) (lf 85771236130844) (lf 7010429357724455305228) (lf 9961593097067841011718)) (node (lf 8707709976289488486540) (lf 8412526031313100505116) (lf 891820485338775620) (lf 8707709976289488486540)) (node (lf 132506252353681) (lf 1008911876090331200) (lf 132506252353681) (lf 132506252353681)) (node (lf 2105595) (lf 1103489670912180246) (lf 2105595) (lf 2105595))) (node (node (lf 99516339658901) (lf 105562176585792) (lf 8781325800401094754324) (lf 99516339658901)) (node (lf 12953493657) (lf 7896017206044386557996) (lf 12953493657) (lf 12953493657)) (node (lf 52232909905947) (lf 119852807913548) (lf 52232909905947) (lf 52232909905947)) (node (lf 3490073) (lf 1103478676869480486) (lf 3490073) (lf 3490073))) (node (node (lf 1946378253) (lf 117656804900950) (lf 7305649325995941199894) (lf 1946378253)) (node (lf 15235326147) (lf 98961147248692) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 8634085150467459645526) (lf 15772442787) (lf 15772442787)) (node (lf 3260747) (lf 1130514570432561222) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074117765) (lf 123154362793995) (lf 7010501413119470108680) (lf 11074117765)) (node (lf 15369412773) (lf 8633977029991542095896) (lf 7231871364596804927524) (lf 15369412773)) (node (lf 5167996997) (lf 123151745384506) (lf 5167996997) (lf 5167996997)) (node (lf 62129856716849) (lf 1130507969470382092) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731785) (lf 1053936880133685292) (lf 7674521151578461880332) (lf 2214731785)) (node (lf 62126769446957) (lf 7896071240443822080028) (lf 62126769446957) (lf 62126769446957)) (node (lf 102157552558725185994768402) (lf 8855401031261475225664) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17249018081) (lf 1103478676064174106) (lf 17249018081) (lf 17249018081))) (node (node (lf 963853893275631750) (lf 109956800512007) (lf 8191075026037589147668) (lf 963853893275631750)) (node (lf 12685058221) (lf 8412580083304722071596) (lf 12685058221) (lf 12685058221)) (node (lf 696397) (lf 1053962166686400588) (lf 696397) (lf 696397)) (node (lf 3309861) (lf 1103478677137915946) (lf 3309861) (lf 3309861))) (node (node (lf 846764701413179532) (lf 1117018060974129252) (lf 7674701301061115166742) (lf 846764701413179532)) (node (lf 125907571875973) (lf 864790092957876276) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449944135) (lf 8634103170363527299168) (lf 7449944135) (lf 7449944135)) (node (lf 3408215) (lf 138002668781648) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9739988966106397196292) (lf 83572212531224) (lf 7231916385199915925512) (lf 9739988966106397196292)) (node (lf 1351817) (lf 1080947480969510936) (lf 7231979452087373643814) (lf 1351817)) (node (lf 7449862223) (lf 1080981565829988410) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011597390000) (lf 1103472078591655956) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7674638256168252833928) (lf 1026919677798285319) (lf 8191075021639542636556) (lf 7674638256168252833928)) (node (lf 132504104607917) (lf 1008892084881031196) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967038151) (lf 8855491103254022799424) (lf 14967038151) (lf 14967038151)) (node (lf 3482023) (lf 1103478676466827296) (lf 3482023) (lf 3482023))) (node (node (lf 88520954929289) (lf 117656804573260) (lf 7674638249566820237332) (lf 88520954929289)) (node (lf 12886466734) (lf 1080958476085723180) (lf 12886466734) (lf 12886466734)) (node (lf 105785658223678075989245982) (lf 131949851967564) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3473717) (lf 1130511270421233712) (lf 3473717) (lf 3473717))) (node (node (lf 35736342700049) (lf 702645110390882328) (lf 6051252716781923729434) (lf 35736342700049)) (node (lf 963880284776317062) (lf 1116991671688069172) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129454227529) (lf 1103458883646619656) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424613) (lf 7305541231908302716936) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 6272568599774962565128) (lf 1597573)) (node (lf 2886000675) (lf 8043591147639215128600) (lf 738678306798600224) (lf 2886000675)) (node (lf 114912455614601) (lf 9150593965840568942644) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726117) (lf 1130511267736879112) (lf 15906726117) (lf 15906726117))) (node (node (lf 81000834017446539126980612) (lf 85771235721244) (lf 8191264170624869285896) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 6641602571436743295004) (lf 7674728344649111994430) (lf 26941055082509)) (node (lf 62128917192777) (lf 131949851967546) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007221) (lf 1130488178931875862) (lf 2007221) (lf 2007221))) (node (node (lf 29139004465171) (lf 125353654517818) (lf 5682272796012252938260) (lf 29139004465171)) (node (lf 1387137825643986964) (lf 8412724189696705167388) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123159665246360) (lf 1080973869248577608) (lf 123159665246360) (lf 123159665246360)) (node (lf 3293455) (lf 1130507971080994852) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897410068490) (lf 125351037140999) (lf 7305604289999667413014) (lf 85232590957989897410068490)) (node (lf 17248559265) (lf 1008900882987483180) (lf 17248559265) (lf 17248559265)) (node (lf 15101206689) (lf 1080989262411497556) (lf 15101206689) (lf 15101206689)) (node (lf 3195205) (lf 138001460822078) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 6272613635771236352008) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 7379562404179991855128) (lf 7674728328156437577760) (lf 10773132750418740527108)) (node (lf 120410416439491) (lf 1026926274868150330) (lf 120410416439491) (lf 120410416439491)) (node (lf 13503584177088541573198) (lf 1130485979237498892) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1695889) (lf 864785695783780396) (lf 7674512144379207122956) (lf 1695889)) (node (lf 11879702695) (lf 864776894657544220) (lf 999906876395864132) (lf 11879702695)) (node (lf 1080987069898670224) (lf 1116998268757835840) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2105581) (lf 1103496267982045206) (lf 2105581) (lf 2105581))) (node (node (lf 810733705035423890) (lf 105558753935371) (lf 6272586620770541846548) (lf 810733705035423890)) (node (lf 1581209) (lf 9150395803058917769260) (lf 1581209) (lf 1581209)) (node (lf 122610245001371) (lf 131948912214092) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 1103490771497566246) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397525) (lf 1080983764853276679) (lf 7305658333195195957270) (lf 88521223397525)) (node (lf 15235375299) (lf 1026919677798334516) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339076) (lf 9150666042126304673878) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3211601) (lf 1130525565549002822) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221798021) (lf 810731504870522904) (lf 6272640657369000624136) (lf 13221798021)) (node (lf 125906229436549) (lf 981868287690899480) (lf 7010555471708161441828) (lf 125906229436549)) (node (lf 44535388872717) (lf 136347495530554) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792661942320) (lf 1130514566540247052) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5436088337) (lf 94566456066055) (lf 6125012663782550487052) (lf 5436088337)) (node (lf 11216124835161333661712) (lf 8633941003393546321948) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5704933445) (lf 8634058116775067467840) (lf 5704933445) (lf 5704933445)) (node (lf 3162371) (lf 1130512368456482842) (lf 3162371) (lf 3162371))) (node (node (lf 18143619768341) (lf 963880280480464968) (lf 7305649324896429572116) (lf 18143619768341)) (node (lf 1564735) (lf 864785694911365164) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1026943867054456908) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 1130512369530224682) (lf 3260715) (lf 3260715))) (node (node (lf 6375612447) (lf 1117021359777448042) (lf 8191237156723686408214) (lf 6375612447)) (node (lf 1026930679425286276) (lf 8265042163909842763828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6644359207) (lf 1080987064327864416) (lf 6644359207) (lf 6644359207)) (node (lf 3293533) (lf 1103512765488545886) (lf 3293533) (lf 3293533)))) (node (node (node (lf 13490069641) (lf 1008889888475185176) (lf 7305766411889671651336) (lf 13490069641)) (node (lf 58827831877675) (lf 8412679151501408124952) (lf 7453376409769309945894) (lf 58827831877675)) (node (lf 16040730831) (lf 1053962166686400570) (lf 16040730831) (lf 16040730831)) (node (lf 203416228479026) (lf 1130496974890811412) (lf 203416228479026) (lf 203416228479026))) (node (node (lf 5570207763) (lf 1080962875944468532) (lf 7010510422517748121612) (lf 5570207763)) (node (lf 16174686353) (lf 1116978477548535836) (lf 16174686353) (lf 16174686353)) (node (lf 122609976631495) (lf 1080969472141819968) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178761) (lf 1103489671583268896) (lf 3178761) (lf 3178761))) (node (node (lf 10268893321) (lf 123151745384459) (lf 855765300040679444) (lf 10268893321)) (node (lf 35738356162593) (lf 981879282807242796) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245099727) (lf 1053959967663112276) (lf 122610245099727) (lf 122610245099727)) (node (lf 3408183) (lf 1130514568956166192) (lf 3408183) (lf 3408183))) (node (node (lf 87046201075363972919820304) (lf 9150287705672744402968) (lf 7305631313796454940698) (lf 87046201075363972919820304)) (node (lf 44535120453701) (lf 1008905279020630068) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 1103464381204840456) (lf 1925227) (lf 1925227)) (node (lf 3424615) (lf 5903624711100845686792) (lf 3424615) (lf 3424615)))))))
set_option maxRecDepth 524288 in
private def p38682 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1acc2388475279b3dfc9908f7aa79703cc9e4c59f042d4d9e0489366a78f16642c153c58b32085a9e1c6570caa3f5a9e0d3211f7d4efe76f93211dc10b7e070846b05bd4ef604d82db27771c349dcc83d0ecd4ede04a847901954ed6415872aa7671acc67f863719ed4ec635c86b70cdd4ebe395882b0e350b7e05b86570e3e0b7c378c6f10ed94eb6044808b1da94eae07080d91c554ea604780aaa74f0b2c1bd53a59daa07847575357811e07249ab53a390761c9a374c0650dd14e86032803d01ae058c9cbc077016e4d7e9af86fea72320443a0536d8d664e42465c6bb0d721acc4659397011e4db49b482cb27060acc9c8c2290529105e20b83dca6d34db446586bb0d724e449b48f11072a0acc9cfc2c706f54e4646593911f1e0b041778376a7234db47aa9397011e232c14b86bb0d721acc16982b3058e0a5401793511dd602249c8939d01ba4dfc7885391858e1acc9cb808f052a00949c8846301954e76033936527370df41ba536da72e4db40d5805727224df604780a8a6df07049c2536da6da4df49cb88cb05523dbc1bd82cb1eaa03141558f8f01160dd41be936ea73320f439e539791964e4c160837711960e3c9c9c6bb0d721acc15b82bb01260b1c9c9539191961aec35c86b3017202f41bb82f527220adc9cac2bb2727088c14a5391919602f41bb82f51f1e0df405f80b9052e1ad435980e901ca038c2258fd91e2238dc7e8936900c602349ae538f90761e8a9c6c19b271702dc3dbc73d0ddb20f438c46e583361cf43a086e50dda1c643db80b7001a10da1cac2c1072a0dda9c4c74703f94e1e05b935f0e8d4e1635a809103494d669ac81af011e39aa465c8cb018a0dea9c1c38f06e94e0637086ff00ed4dfe1c883769197232c1bd46e9820202dc38b87190e361b8437286e90e8e1cf439581fd033615840a948cb91964dc47b7808b017a030416582c11eaa3e3c14c829b1e6239ac02b80a703560dd41be83911e224dbc9bec2771c6d4dbe9b7815d02ca058c74d8ecb26f3041c0aa536f81ba4da403381fb0e8e1d2c3a686e10dd21bb438b87030ed602dc03e807705c20fa424a803f1f8e3f6497a8fb4a6b71c9c41d86fe91bf1d2441e872291970dd41be93711ede1ad446f88cb11924dbc045837b017a03241608f8f26ba4d6c7ec8f1125e63f849aa936501a603647358e37171f013498848dfa6de4dc47b7808b171e237c470837506fa0dec05e80c905823e3c9ad83911e214dd64218820a6e31acc0499370971f0dd41be936f0d6a022c5c78fe106f602f406080c905960b047aa8f8f00ce4de25c7cb8f26ea0dea9bdc04d01554dd635a86b3018203249b39374971f0dd45c78fe11d9601949b786b506fa0dec05e80c101920b041638f8f1ede022c9bcd35b26ba3c449798fd8a62b025498a4b8f9d9601949aa8b8f011a14e4775837506fa0dec04886b5034a4dbc05e80c905823e3c9ad93651e22034c0e08e6a971f158c2b4855f0d6e1ad4359868f0d123f4404a93210a0e2e3c2978eeb034a06a4018844f019211e41bb9377841a168a9baceeb0a72112c7e85373908a202641f8808a6cf1ad49b35371858e0a429b7d36926db3c449b5c39106e94da635a81d903b63bac765809126cf043c0d4536585b64d8e05b93618eca4d7e41d8716a6bb1ad435980e105b61d943708717016e11942339352a6b71ad406e82db0eca1dac37086ed0e2e1d3405b93551fc2160c2c481ff03564d640d28eeaa6b306ac0d681af1d3639ac9abc055014d4d5635a86b308e611bc9a9cfc726423f4240dc0bd06f51bde37b881aa5b74b6c35353518d6a4d3e04881a88f0b0b3c1bb46fb8df61e1299bd3370f0d08ae115822d0d311be637c8836a69b1b4437ec6fd10814d2e17f866ea65f4cbc3c3534986124d1e3559345863a4d0e4178773907e1dca37ac8310dea1e5c1c146fd8dfa20b435547938dfa1e4a9a0c1f907094cfe37e879307094cf61c2832f26771e4c3bec8430ef91dd63ba83850dea1e5a99cc841266f210c3b85335860e0c72999c14f065d2096412867e8e6f1be439b5331871e19d2997c84310594cb636383a2a6571bd43c0832e8fab210c3ea430190661dd2176c30105da032a2dcc02f006216e2994c2c705194c9e162828ea64b0f4400a879d10761b7a261c6cd0cb621044218814897312e405f84c2a6470da419644ff803600c41ed42a784460a9c14641178a0213fc08b52fb87724bea990c09509020ee4227531fa63e17a42f58d74a63f35ac2f78d68a63b20ec3b2531b86a61b220c1c06b01d6060c041531990221cb2113c0c3018e00d2112c225044e1a6298bc07109020fca98ac483089d4c4e0c78526a62301ac079818d261f10a4041530d8cda19dc161930b8916032a984c0eb02ee084a983c0eb00d606342138082a60b14a497992f88fc320ec3f053038b3611f426053018d66326a97fc83b0f794bf6161864ca5f702542408446a5f3389c29c8e2ea5ef1a7c12b85d2a5d702541d992eaa5eb11ec038841707620fd2979c59b25e311f42c152ef80d611ec20f83f4a5db01ac077842501054bae23c8446a5d30d5436452e785920a42972c22905194b8e35485c125c320bc3fac83f0fe912ce25584b301954b7e35492dd8d9e4b6e41692d99086210296bc30d06c20d3296ac229058a099a150c2d70541) (ReplayFast.packedGroup 6 0xca43b9812c8e070d1c98086b328a61c8c3818f73124224961b48c4092430a5c78c8f5926ce3acc7b986bb0d6e0e8ca33832b04d63ce2381c2971e321acc35d86b70e0631041a08335074632645e0830726de391c11994628e074c041b482d5052e3c649b386b3124a248475a8f5b27420a6414d8f3b1e3e395c10f827728aa0a2470d8e870eba515c0b0882b0e0601da391ced9068e514c76d86b3124e0a5ca2c80bd0e463b3c14c829f1daa3904149801d01551c8e1a394531db63b64a2c86b3124e0a5c13582771c0a03643918ed301923b6c76c86b3124a4c0476a82d1043e0a243ad883d0ece51be1b482e128db194432254598d660d1c492892726020a5c1488ed5053251647678e0504d603647698ee9043e0a243ad883d0ece0da42ec82e11dd6194432354698aca1b42777c30906350d1e1a394690f0e210c3b88297061a3bbca298f191eb604b479d93a184d609bc78f82991ee504b6a2982971e323d6c045812d05320a747b98e5704f2386c07393671d6a024435a86b303524dbc01180311dfa076c9d084630196113c161946b9f2e11c47d14f1981221acc78c412d81220a5c3598f1f063609dc13a8e1b1ee604b472b829b1eb61c8e1118292825b0364a2b93671d6a515474380fb02c24fa4391812c9ddf0d1ca298eda868f0a5c3598347061a0dbc1b089e513c233ec7778ed5052600bc1148ed306560cfc0aa8e9e9ddf1acc4f2829728ca0cd46158eef1e330a4c01793509ddf1a0c34686b90d663bbc78c5469a8b60d1c1868350a803103c01f807a868f0d1c1af82970d761adc359836f06c2279467d946904ea3b641d1829b1c820394a0054698d061a3435c86b31d9e0cd46158eef847617346f34347868e1acc1b7836119f651947774f2d847617d47964eef8d660cfc54c833518564d9c04886830d6a1a3435c81a90212519c2e68de70476510c777546784fa0e749b78e471ca60a7478e546584661acc1a083351be630aca31c31b28c31dec3cd945f90721aaaa2ec5eb25c5516e186834ea8b309e413b8ed905323b3a096c0910d6a5154743812d03560692a2ac0910d6a5152a2bc0910d6a00e401d8e571d0e515608481c5034d514e1bd82c1859e0b0420f5451861a0dbc1a7535781ca4d5a73ac16302c239d49b78e3a9083210c42086d08e471c8c41e8700a89f0c241a78787108620b4354544d9daa180477052f9a5f23812a25c6770c955126359864ea88f11fc065541f88e611bca0f544582124d42a21ce7902be3a9aa20c06d02a950fe167837aa87b0b4c20f539d86124e72a1dc0b70dda1d6aa19c83b0eb1391ea198e471c9d50e635a86b31ec24c847af543786fa0b82a1ac0d901a637e2a19c29f05363c62a18c74b285f20ac38153e980ce4fa2a16c6011e8950ae0b181faa84b1ad4359847108ea507e7a293211e814e9635a84e709d6161c7a6441fa74a4e9c20f941ea7af038405b53a5883e232c9c986b50d664c847e1539d86364cdc1a7539b90861e1a9c9c5d91f9d3d4616383769cd31ad435993fc8dc3037406c8e08883f4f5c4658f51083e03741ba83912859107e465841f0c0250947a88471011a4f5c9c981db03c21b8414d942d0bb239a49b78ee88dc3087c14287590dc21d949cd82daa727019c359939d016e0a6438b86e10eca1764194837506fa0d0419a82e10c6230ac6f9937186364d0e9a186a8883f3d44465841f26e217647b5441fa84a3d4403388cb08e2023420f93d70d761ae414b939328560acc13b8f6b1c26195406c936303b64e949b78ef4a8574e4c0478297284a3d444658471011a4f5c35982c7052a4dfc017935128564e7406e942d8bb23c3aa15c1db03c23b32a12cf511196107ca1254298eb6509e9dc82dca84b17647634e478532391a0c1c04f03054fa601d80769ea34e9c7a893e8a8470c249a2d3450d513d4646593a727ae107c755806508e2023406e81db016e1c5c37087651ea219549cd82e0883f4e7c20f541b9e8a17847db441fa74e107ca0d941fa83e3d12a10c83d0e194d8e9b182dca83f4e9c46586b30d6a4c847a0941d8bae3d42a0dc8cb083e1ad435985d928364c847e7541b91963f0e2f085d91f85506635a86b31da63b842f093211dbd107e9b393a71196107ca0bced30bb23ba2a01c08f2805503e35a80dd01c23bcc9798f48883f232c20f86010a6a1ae435b86b50d66503aa0ad2d90fe5504e7dd93dd1fa5504672e93dd1cc94dd633f93750fe5503e6e786310cde373220fd367275a232c9eb93a70d6a1acc79a8ed500ce17847af932127ba107c7b08f6708e2079429c80b70e2e1b843b2837506fa0b84a06c631281718ac6e7540981d2501e02b80a6883f01b406680dd01c203640698ef51eca384c7278177009a107c0415405811e015ca01c0e901554f7624393dca803015c05553ff81920dea9fec09508954fee38b883b0e154fe6047804d014d05c603686bb27ee020c0bb817103a14fde35d804d009e07529fac09508f2112a9f2c47927c94fce23884751f6d4fc638d80b6a7df20ac3d353ed85520a429f5c06700d23d029f4d36b1de54f9e14b80aaa7cb023c35a86b308954f8e9b58ef8a7c31aec35c93df84ee0acc05553dd8d6a4f4a9edc02f05294f669b78ef8a7af232c9d393d1a7a23ce29eac5e11ef54f4e2808586a7a317647c553cf8d6a)) (q (ReplayFast.packedGroup 6 0x5342a43c6cb290d4d667888fa326b20d2414b819f001e0a0aa71c721016d4d4e35a86b326a5278e9d686b529c6320c0cf810113c5538ea3983491d5e3d9c36584eb0aed538605b94df8e2e20ec37f807aa9bb3bd40d68e7ea9b7101c0b08078a9b305840a954d780c6058c0a954d580c600dc03d54d3825a513477554d18c0210f258ec6b50d9614e458e52ff8b1e4bfaa67d42f0f8153361a480110026067c21a8288a9971b2c0808539033615542b954c9a6423f2aa63c53518fd5316359862f0c6a33ea9f9d3f31f8e11b47e854c385323d6aa60c717016d52fe1bf8349168152f605b93630e2e20ec3b294851eb60a6478f53bf8d6a1acc2378473277d52ee05b837f26c34d8417054b9880e12a2a5bc34918f552d635a86b308de11cc7cb94b3a6423e52a58c2f305214f069e08fcaa95f0dfc67254a98dfe52a2a56c60118fd520635a86b308e211d4a4054ab8c023d6aa54c3f507fa01eaa53c5d91f3d529641f88230cfd528e10f8349052e0a0aa50c6b506c20da4641549f8d6a33941b78c3aa91b018ca46549da85e1da2a4dc4f71f2952662c484baa92f16547cc549582c6524e06b949180c601f2a47c4e70b121602a46c03d00ed522e7b7935f1e6152260319396a703018c9c054878c023f2aa2ac0390076392ca2a8e7ca83f1ad4359941ea90b0dfc17054838b1e12a29aac47726a9520678293211e054e069c08716a8ff1ad4359846f08e63af49908ebaa8fb11bc05b547b9ee60cac7595479a76a1cfa376c015016e1bb437154778e3e0a0c3b0c7e90ec151d6161864ea8e751cc775535f84464d7aa39c3491edd1e8641587a0a8e30af479a5467820e51023d6c7910f59519604786b3054a0a42a2cd3fb016d509e38c80b68f6f0d2405b87b703314bfe05b84a925fe1c5aa03c2c30cd94e867ac83491ee54e1e0498a98a6db2d641c4535f8d66024c15182929cf350c40fd4bc1807200ec73c8e3b17823a0a99fd42f0e1d4c76045828291af235c05b5301a6a204240eb4f2d86ca0e0a54cc6b3153136de4228c87907e1e22615c8110ebd069635d80910d6a06949a8810903ae025c9b38e751cde059475147158f8a1e4438a4bc1811e039c155940696b320c43cb4a9984520b1414a49e39d861b2c76549e1816e4d7c03c4923a70e07fa46bc8110e39212e333864a8df31be43e84787a67e1e1a418c83310611f6e38f80b68f9b3b6c9b38eb48eb31f6c3f7884a8e0720fc3e6434782be0c7216fc309063904b6096834728a60b7c9b387031d6a1d6477e81db00ca3dcc46b86bb0d6a1acc0d481a5005e008c018810903ae278c7ad89e115323e8c491846308e2113c7cb4923811603744914a999dfa3ad434486b70d661a3c54c847f091612247cc8f9b0b463e54283858f09d636da54cc6b70d721acc065864b01d219da4f0cf731eb6022c06e88d70d6a1acc064844f1f2e27841668f3b043e0a14322875b0ca2509a4f0cf731eb6022c06e89e11f45278e9b38eb503b6037403286b50d660a5406482c908963e8c7cb808d13c311c4491d3630caa3e7a3acc8d70e064d9c75a80651ee61ad435981a9034a4dbc0178031021206ac72b8e87010e034c020809b0e1a1c2c41e883b0e321d9c3ac8923052a0324164844f05ba3e8c7cb865708e23e6405b92f303d23e6a491ce57010e3d6c142821f043a3cec1358f1e8e673dcc35d86b50d6e0df41d181a9034a4dbc08481ab1cae3a1c04380d300824ef2381c8d70d761ad435b86b90d661c0c4f08b5907460d0419a81a9034a4dbc017820d056e0aec14a82550192160c399892318560c24a32492386de1cce35a86b3260231fc64c8c87191e158c2f58fdc85bf514c76d82df0e070df4490836926010b7e09694531db627841a38ed90d761ae416f8ed5275a1c0c1598ed304ee087c702828501b21d6498e82da85bf1adc35d834728a63b6c5ac83a303da0cfc19a89231db204b435a86b304fa0b141648ed31dd6019c5e0836f13c630ac54c830906da0cac1a882df0f0e3b8c42192f30e663b9423b936501b205aa5acc6b316b12f067758ed90d6a1adc35c86b326021b2c77292f31dc619cc5d5c657192d248ea298347025a2eac4918ed29757235c9b687039db61aec35c870313c12d664908c4093c31acc5ac8b4a924704b41a388d717820d0419f892291af1aec35c86b30126023c15b88d69247248c1a394531db604b435d86b90d660dbc1958bab13c237cc74f8155005e0a5415982551dd217ac6f34923868e514c76d812d0d761ae43598b4b124632641958e9f02aa00bc14a82b304aa3ba42f58c8e9783514c76d86b31782249649293009783514c4908eda974f0cac74f470384d60aca1a3c12d068e0e3c096834705830b041bb4347868e1acc381892105de2d661b78baa92431acc1b0836f19f51c0e7cf8703068e0b4c1868793069d1c0e359868d0d0609d435c85cd0e062d6467782f30bd233da3c9c3830e471e4c3c3470385de0d0417e8ba7174217d45d443478d662d2c17982ef05ca31041bb86b3192e4c04341868d0d7209d42e68c8f06d217a47cf412da8a61c0c1a393010d061a3435c86b3025a3b6c13a8ecf0b9a323c11d8bc1066a2492096c2d326021a0c34686b90d6609bc13a85cd191e04b46208341066a0bf464c8bc11e5a325a096d36706d20e0c75a8f3b0f2a) (q (ReplayFast.packedGroup 6 0x3e8c4938c9b29dd55be35a86b32a7b02542274c9b8d6a160c2f0953c924f0a1cab695071f4611d435a94ef0b0e139c0448063080e249c22285e11e760e5405b81d91de5111623a83e50d6a1acc38d882b0f4e0fc41d284452835249e20382872ada541c7d184750d6a53bc2c185890b0e139c0448063075a0fc43d187a7107620ac3de871b095212942188927032e02da493c6b30c62326a2c0c71b10561e9c38b883b0f7a101c03186b5075a0fc42f084e71e72160432b8926aadb53bc24180c9050e14d41bd8f96aad71784a8e8f38aa770224031953b1efe559632b9362aaaf178479a47bf80720eb422a809d0e1e1c34415883d0f4e1efca474287a9de1ad414380cd01ae036406780db2abe559404795572ac6559cab592f31e063bcc9ee832b1d4555ae2af94132ad30cac7a4556388fa121c7dd5557a9de0a1c06b80cf01b6559404780d92abe0334aab95632acf01bc15f80caaaaf53bc2419556aacb1ad473192f31c85558e35a95072ac24bcc78885e11de55586aa38fd8aabf1ad477c92f31f05557635a955b25e63bd4a328e42aab7398ca328f64aab33dbca328e6aaaaf0a1c06d94ef08fa14d47e455478bc23d22143d4ef0d6a1accaa38286aaab1adc35c86b3091e11ac9a99531859a512a217c40d09490a1ea7786b5050e118c2c394a9085e13dc7db442faa620a1c1a486b3085e10cc62d555186fe3102a54c6b508c6160c236846729510a1ea7786b5050e14d4a9b8fb6aa9f1ad4aa6858709ee3f1aa09d4131d815536243848b1f8d535620394a98b2a3f22143c2870a6a52a2a5cc0631f9f002403d49278b1212a2143d4ef0d6e1ae435989271f9e0a1c7e8848b059a192ca808676850f54c404481e300c602dc38d882b0f4e1c6441e875b0e7a53bc35a94cd050e032416685870b06139c1f884072a953f3e49394b91e8a176c7e754b9aa6202240f18063016e1c6c41587a70e3220f43ad873d0e2e20ec3de8765069209f41af94ef0d6a1acca66954f2a9255342c182d10c8a19442ca8f830b32521478449278112078c03180b70e2e20ec3de94ef0d6a1accaa882bf050e3f44245864b2a02160c3288fc90b1252e2143d5310112078c03180b70e3620ac3d38719107a1d6c39e871710761ef437f834929de1ad435994cd2a9a101ca4783f10862115427394d5124e0a1c2c38297017e122c0558e6aaaa353bc35995511fa2554e2459474aaa354c404481e300c602dc38d882b0f4e1c6441e875b0e7a1c5c41d87bd069253bc35a94cd2a9e5524aa685830586552aaa7c0630d6a101ca4783f10862139c1448587043e122c7aa554d8d6a1accaa485830c9e552e2ca8fd8aa9311f42458fd8a91f018c35a840707e2523c2525531a9de1ad435995312a8f0254225553f812a1ad4359844b8906112aa98d4ef2a3e54c4a9c93f2aa6354c4a7786b52a7e4e1caa395371ebd551e9c395458bae3daaa9fd53129de5494a9f95410a6a3edc9ee954386563af2aa0c6b52a6e3d02a9fc1e307ca506ca9dc08900c602dc38d882b0f4e1ad41d685e12a7603242c3858309ce0fc4203953d8b2a3d22a9dc0930e3220f4371871710761d3c37f808900c61acc1488295052e0074017821904463c5401e801500ee08fc07e815d0632050473e55398d6a54de243953589ee161aa92cf350bc23d7c9ee9524aa6353bca8f8f6f1fa2024c54c8f552a6a54c49f955359ede024c54c8f5503c6022403180b70e2e1c6c41d882b0dfe1e9c9f695339f8e54c69ee952f86563b2a9f6c6b5075a4fb42038fd92a5b11f4a95c5950b054fb604980630d6a1acc1f8807b09ce00e401e85871cd63cc406493eca9171c5c41d86ff1ede024c54c8f550d66522c15e948d052a0574012802f06560554765551f8916547ca94c2cd2891547e35a848b0b0e547c27b95211f6e3d7c23294f31f75548623684671ec253cc7e4551faa3e122c0f1808900c61acc05b871b10561e9ca90952929e23d7aa94c48b27ba548ca93cf352a4b0cac75755238d6e1ae435982c90c9653d433b55218d6a122c2c384e70b06018c35994ed075a0fc4203864f059216547b254ed9ec253cca76551f8916541e3599474a9df53bc297951b2a0d547635b86b90d66123c32b8673193e325e31b8c96aa371acc35a93211fc23efc2eb8fdcaa3305740ac55179e9a3f842f08fbea8cb0af4a325513aa26195c31f8561812a018c35a86b3080e18ac25485612a2153e604a86b50d6611e407a94f9089d544e03184072a2554562ed8fe4aa27025435a86b30ad254461f883a508993e8e4658fa2aa1f139c0ac550d88f63edc7e894a98bae3f3a791c0630d66024c54c8295004a00cc1118f23016e00f438b883b2952506aa77c6b50d6653bca83550ba85e1d72a84c4851cd1541e29785351f95537e03186b3052a088ca6f8f28aa0b03640678e52aa071ef4253550188fe5122a7ac6b301260a5401294f4a9ff397c15b94bf853652faa7ac6bb0d721acc0498291052a032c11194f4a9fb0fc403c94fb89ce05740ab54f9804e032aa7bd3fd1f2d53d607482baa9db018c3598f611f92024c16480db29d953ce23f86b329e30b2432754ef812a121422554ed852a101c1118f2329bf02dc01e94dea9d73f842758ecaa9d33d9c7278f650a724f947b054e79d963e8c0808349033d539675a8ebd299a) (ReplayFast.packedGroup 6 0x3edc1f6843b086e18040048e5c85f302240f18063016e1c6441e87b30eb61c5c41d86ff0916121c24180c7032e0be47db83ed297210da17cc08903c6018c05b871b10561e9c38c883d0e7a1c5c41d86ff032e0be41a4819f01f2004400281010bc20fc403c94fb1d950be604481e300c602dc2f0948a850f065c04480630d6a1acc1438fa71eba0be47cd8f9503ca01c49908f972a0e3e8c05b87170e3220ec41e86ff0f66532c1d294b907fa0fd27aec6b50d6611a423293c085f33e9c14381972a0e537c35986b5264202240f18063016e1c6441e87b3032e0be47ae94ed0692320ca5881e30112065c38c883d0e7a0d240cf80f900e252dca73817b2a3b13f40ab54ed8e3a20443f38719107a1ecc0f18197011255cca454f5d87fa01c41d283f485f31acc35a93210e3220f43d9873d0e2e20ec37f81e3032e0224031951d05f20d24641819d033e06ac002807902ba3d74a58d4d12b013d76a5894b685f31acc35a932100e21c7440887e70e3220f43d981e3032e0224a4594ed0d9615cc6928f5d057a3c8c17c8437093a374a7aed439086e10642288f5ca96303c4a5854df8d6a1acc7df8fc70d96320c6e789c30c560d246e98f5f057a0be6359809305220be40654fa7850e065c04480630d6a1acc06180c908c63e9c7cd8f9503ca4c842448f971f4602dc38b8719107620f438587b329960024a6f8f5b0c02114c21d54df8d6651941488e57052e115404f54cba9a210dc7ad845528ca395a7d3c463050e065c04480630d6a1acc0f18fa7016e1c6438e883d10221ecc3f394a32642537cab694cb2ae60d24a688c832b031b2c7e555738d6a53b4365857309323572a76cfcb1ece10dca3284551cc9532e1438063032e3e9c231808903c602dcab694a30e3220f439e871d10221f9c35986b52642532ca6f83fd018e0e94008819f069253b427383f6a9db078c23180c9018e030c359832b0aee3b0c7b3829509fa55cca76556d8e3220f43ad873d03c602249a9948b299a5602a65c1e308c602247a68f451eaa1b2c2b985890b1e532c779956d1d55537e35986b526421c6441e87b3091e065c35b86b92a3a5604a6f86cb1b9e18ac3368dd2a9bf078c23180c90186065c04494deab031c6441e87b30e7a078c23180bf0186065c0449353291610dc1a4845108aa06747da8e6b0356016405454dfa9be3f2ca688f668aef1b2c2bb551d8e2e20ec37f94b8a9630e7410854a38192030c0cb86b50d663efc7e386cb1906373c1a4862b1ebe52c46e94fa783c6118c06480c301121acc24284891f6e3d0405b87170e3220ec41e870b0e7a1d6c3d983ed086e0024a668e5d9ebe51941488e5d052e027a1f6c0bf0186022422884551f4e3974a3280591ebe528c0554287850e541c1f69483aaea3cea1f6c2872a0e101c23381970112064c03186b50d66078c05b87190e361c7441e882b10221cf43d387e72af2139ca4180f107da025422780270062032c15e951d13c50fb638c883d0f660f94233819701120fb4abd941b0bc210dcabfd4d108aa55f679a94651c9555eea8a8f54a907018c23384072a0e1c6c41587a72af21c6441e87b30e2e20ec3de86b50d6652dc9fe840708ce0f940cb808907da506c2f0843d1e9a3bcc3159482a96f123c35b85a3032e1ad47f08f112916163ca5b557987ca0fc41d283ad2ade55dea0d8fd0850f0a1ca888f3aaaeb17847d155118bb63e7a5e0ce5728ca3d6a143c40708ce0f9424782d30112018c0f18287091a02dc38b8719107620f437f873d2a22139caba8bc12aee05740b7807900763a6c2f08e7caaef031c06186b50d66055ca6ec03108992f0606381970326018c35d94dd02ae05740b9807903a200f45e055758112078c03180b70e3a20443f38719107a1cf406480c3032e064c4f194eb29be13ac2f08eaaaa231c6c41587a70186101c23380630d6a1acca88428783c6119c0448063050e02daab9c02f2a3b05ec0ab4287850e5474064840708ce1acc38b883b0f7a191c32884a929de1624ab6c17b017e0e7410b4287890a078c20384670112018c05b80630e321c6c41e882b0e7a1e9c14383f0aa3b078c233808900c602dc242840708ce065c03187190e3620f4415873d0f4e0a1c1f884e729da53bea7785db1e9a13ac75554ef9fba13ac76354ed818e53740c08156a9bb078c06480c301121acc01780f9020e0a540cf819b06925372143c1e3032e022400883ad033e0d24a764197a9de0a1c0cb80d701b2036c22293832abd065ea8e81970d6a53bcab685830b0e165427b8fbaaae30404a6b551daae254749c1841ea75f02dc9d78152aae355b4a83848f2a3a55ae35b86b90d66512e167944aaa3b065ca7786b52ada161c143949a832f53bc35a956d0b060a1c0cb951d274e525aa8ec1972ada0a1ca77951d19363e8a222c6b5088954760cb94ef0d6a55b42c182870d66525c7e7c2cf0c9d249e05b87170e3620ec41586ff0f4e3f3c1f844459f324bcc77e4197924e1ad4a77956d0b061624143808900c6119c20384452a523e8c9d38f730cae12a43e287910e4202dc0cb951c888b101c23389270d6a53bcab685830b12161c27382870112018c3d18fa32ad6065c05b858108891e8e203846700c6512416787a307e20e941d6956f1f2d1e8e35987a310761ef4a3684a8924f09bc143956d2a0e)))) (q (q (ReplayFast.packedGroup 6 0x3ad69e98eb487db123c10c86b70d7219dc247807d07da4da43598644a6d3065c04480630d6603242458489050e3e5405b871710761d9432387a38ca2528417043ed84321adc35c86b31ef6122433b864480fb123c10c81970d6e1ae43d1867300fa4e9c9b495190bc23ce203ec48f04321adc35c87a30ce6065c03e93872ae20fb40f18581aa323e8a1f6c7a300fa4e1c0cb821927d901f624782190d6e1ae43d186730b02065c044806300fa02dc0f18fa32a323dca03ec48f0d6e1ae433984070d6a1c5c38d883b10561bfc3d383ed09ce161ca25951929d601b403e55198cae555a03ec4e700c653aca8c807ca8973ce42f08f8e8f47160424782190d6e1ae4359944b0b021ad4a8d81e3050e161c2c184e70b121e8aa98c6b70d721acca98551b8b02101c04480630d66546c05b87170e321c6c41d883d10561bfc39e87a713860d2403d807d0012057432783f1018a139c0a781591d6953ee0448063043202dc38d882b0f4e1c6441e873d0e2e20ec37f827d032e1ad49d08917033e03e4008800502020fc403c94fb1d65546ea8d8581080e1acca7895478112018c05b8719107a1cf438b883b0eca1bfc0cb86b31eb601ec0028645033e19441b082e0aa3708647ac82c92a3516062478219032e1ad435b86b90d6616049c39547274e19ccab8957303c60a1c7d18f5b0906195cabacf970c023732ab9c197043216049c39547274e4fb624786b70d7219ccab884070112018c05b87170e3220ec41e86ff0f7a1cf49f689c306923e8c32b84a90aa6129a4e1c1970112018c4e155718d6a1acc9d08f8f18fe320cab6c62d19014fb624786b70d7219cc35a86b31eb23dbc32b93ecaac706ac0544581891e08640cb86b70d72551c339858103c63e8caab865727fe3dcaaabc6b50d664fb66e986371b99160610c9547083e0864aa393ed04fa022403180b707ca101cab195571e9a3d5424185812835558e13e81972aae3ceca598f54aaaf022403180b70e3220f439e871710761bfc0cb819300f617840028fa328e6067aa9dcf7329663e3a9f6c2190d660324061848f2a8e552c1488295052e00cc1f2808900c602dc38b871b107620ac37f87a72aae1234a9d93ed1fa1555e35a86b30899552eaab8f6eaa8f0324a8dc48f0432543635b86b90d6653b633b8646a99739a47e454c988c6119c23584652a524d4aa56c6b51ede3d6c7b286cb01ea271406554abaac6526ca5594ad297252cca3854b99f3211ec7ca54b38d6a0d243658c82a95b526c7ec847b1f8d52ae7b2847b1ebd526e23f84891f75522e05b8e5d0e31521e245847f1fa5520e27b8f5ea8e31ad43598fbf1ece3f849908349295a3f2a9acc19701123f847b3951b1f963c8e1d694d09387067c002807a8877162c2b9428783c607947cd421984de4e0c35a86b3050e08647cc843b08c6212ca359483296510ee14382191f32022403186b508763e6c222847d03b2212c2c3948309ce02dc7ca871b27ba20ac75a872b2ae110ee14382191f3203d40cb808900c61ad435981e51386212c7d180b70e3220f439e87b329063e5403893211f2e26f406582bd1eb61804a68843b0022156c0cd49bd8d6a1acc04994ab1379212e35982c31095270e14382191f323cec23d847f296108660cb86b50432118c4e185872a0e13dc64dc6b508c61acc9fe93f29387118c35a86b313864d547f0847508e25324a6f49c388c6541a10cc2870432270ca838f231936550410c82871386541c7918c9b0d6a160c2af832b0b2a504a791c6b52a96160a4e1c47d2a92551cab14219850e065c35a82192a0e3c8c7a68f491eaa1b2c07a8c8313862714065834928e13c8e0f1808900c60a1c10c9507016e1c7440887e7032e1ad4359935907ca4c84a458f23069231fca438c829e471acc35a932107ca01c40f180891f4e526ca1c82bd1e453e9e7e98f6701ea3e9aa4dc07103c6065c35a86cb0aee2714273949b01960af47b294b907fa0fe2a5cc1970d6a1074692549b83261aec07a80e701e2556c78481d3163b06bc58e548b83c6022403180b70e3220f43d9875b0e7a065c35a8fd929164d4c07a8349043e533421b8919033a0a0c04c81ab052e02b47355359850e065ca6f85e10e3220f43ad873d03c6065c0448fd9291603d41a4821f033a067c141935901fa0a5c74d81b726ae39aa10cc1e3050e065c04480630d6a1acc06180c9293602dc38b883b0e161bfc3a794b9294611ec7e98fd90d96320c1a48f652ab64d7c14a829100723c9c00e802f04320a5ca46823f0136057418c8123035604ec74954b9a9725076a0e8f54a97317840f1808900c602dc38c883d0f661d6c39e81971fb2522c23c950d069252dea66819d0ab610daa4dc28708fe3f5e2448f491f760be62ed8fd6850f0be479d82870d6a52dc2c395071f461784a4d54b7890e122ca58d5751f29523e3d28e5d907a1eca17cc2f908c6119c23584652a0e4d4a17cc2870d6a0be42c384f71cb93e9e04982bd0195397635a858709ce541c04481e300c602dc38d882b0f4e0fb47a0832b09f63aea1f6c063080e55e217cc1e3050e065c0448063090e122c24180b70e2e1c6438d883b107a20ac3de87b30f4e0be47a08f451eaa0eb4abf948e85f302240f18063016e1c6441e87b30eb61c5c41d870b0906121c06480c3032e1acc17c84072a9a) (q (ReplayFast.packedGroup 6 0x3f408081ab05060a5c14d82991cd23c54a7294b30c0251c49ee8fb69e47278c741807d1eee022403180b70e3220f43d981970d6a1acc7938f991f463c8c9fa8f969e4f278c741807d1eee02240318581043202dc38c883d0eb61cf40cb86b50d660d2463f8c831232067c0ce800f01fa06ac141829705360a6475a86371e2b3a6c7358f3100b63c5275ac6b519061acc63f86b70d7219ccab68fd893c73a0c03e8f770112018c2c082190f464e1c05b871d10221f9c0cb86b50d6e1ae47b78f5b13c652ac75a858728e21b2c3378f6b1ba719546e94eb59ede065c27394830aee51c24f1c7a3270e01f47b28f5b1d063dbc7bb808900c6086405b871d10221f9c38c883d0f661cf4037819703261aec35a86b72942527c1d192f313c64d640bc950f0aed3a0e03e8f770112018c2c087a3016e1c6441e875b0e7a1acc1668eb51e4e3a0c7cc4f27859a01f410c819701121ad435983491232067c0ce800f01fa06ac141829705360a647418e931cc63c9ca98805b017e029a75ac2cd270e1acc7b28e8388fe193a3d1c07d1eee16040cb808900c61ad435987a3016e1c5c38c883b107a1bfc3b2873d0f663a0c75a8fb51f323e547d193211f2e53441d492f51f254d4ea168f549f6b01f47bb8089032e0d240cf800501f21ad448b8c8300c601dc9f6815d02aa539a75ace8300fa3ddc0448063016e1c7440887e70e2e20ec37f8219032e3ad47cc8f9529723d6c03894f5017a4bd47c9803f00f60ff41fc84bb09ce13dc2c485711f353ad674187a30432065c35b86b91f6a3d54aa08eb51e993ed6741807d1eee022403187a3016e1c5c41d87650b0208640cb86b50d6e1ae43599353279a024c7da80c501924f4c9f68dcf0c5619bc6e953ed8d6a1acc31b86312a9e31fa9e9c5810112018c05b871710761bfc7e3957300f60ff4abc83f8a79b3a0c3d1858100fa08640cb86bb0d6a1adc1688f6f1ebe52ac038952528e21b2c4e280cb01e60e8ca578ef4a6a71ad435b86b90d6619cc7ec940d2aad3ed604985810d66560278ac0e9014d3a0e3d1941d0f461784a8a47a380fa3ddc04480631e2a3a0c05b871710761bfc3d18fb51f2a4bd47c994011f3d3ed6044807d293616040cb86b50692320c7aec063016e1c5c41d87650d6651ba3d1c07d1eee022403180b70e2e20ec3b28f15293616040cb86b31f321e8c3224e8380fa3ddc78a949b04323a0ca918f5a9d073a0c03e8f771e2a526c2c08219032e022403180b70e2e20ec3b295232a8e0ff43d1807d29361acc7ae4f7783c6076422282869e2b3ddc7da8581032e022403186b5016e1c6441e873d0eb64d4c79d83491232067c0ce800f03560a0c14b829b0532392ca048f14a6a71c5c41d876508fe1acc2ed86450ca20b84a508f9e9f6b01f417c8f489eef1604741847f29e63d6c0f1954708123daa7aec64b017a12f2741c58100fa1acc7b28f9901260b2414881e32afd160610c8581083e50fc2c0c07d04323e0c2c08e831ef611ec7b98f8f032e1adc35c95711f0e3ad6365866f0d6a1acc9e94e8384323dcc0f1808900c6160405b8719107a1ecc03e8f83032e1ad4a2593871eb254eca9693588b0301f410c8f8308fe3dcc0f181970112018c05b8719107a1cf43ad87b30b020fb4a918f59274252da2c0c2191ee6078c03e8f83032e0224a798f59274253ec0cf819d080603e407e810103563ddc7418eb302ea017409e407d84321ad4359848f00fa118c233846b08ca3d749a995552ad6160499093dd1f2e270eaa18f448b03119c2328f5d2a7e3eda1f6c6b50d664f3203ec21907da107c24782190d6e1ae41f6867300fa065c35a93ed2b0616049c395751386195ca8d8c8128e20d24a41858693870fb42c093870112018c0cb807d091e086435b86b90ce64fb4aba81e3016e1c6441e87b30eb61cf438b883b0dfe064c35a89c28b03560c9f6848f04321adc35c83ed0ce601f40cb86b52a3216040f181e11d6a0a1a2c0c3ed27da123c10c86b70d7219cc0cb858107da022403180b70e2e20ec3b293ed091e086435b86b90ce6065c35a8fb50cae374c640954f86ca0b827dad54f01260fb40448063016e1c5c41d86ff032e01f424782190d6e1ae433993ed2a3201c4ac18f552ae601ec1fe840d1f6a0ec41f9957989fa54baab9c08900c602dc38c883d0e7a065c01b80050072066cabc8e6b03560a5c057554f87da022403180b70e3220f43d9875b0e7a1acc35a819700fa123c10c86b70d7219cc9f695192642560cab985872a82553ca92850106565392abac6b50d663e8c7ca8f5b0cae4c84aba5583a7da123c10c86b70d720fb4339807d032e546424382870d661ad40cb807d07da123c10c86b70d7219cc9f6951926420324061808900c6560c7d18f970cae37349b18601052e0a447ad5583832e01f41f6848f04321adc35c86732a32121c06480c30d6655ccac0c2912aff0a5cabcc08900c6065ca509364aae7022403180b70e3220f43d9875b0e7a1c5c41d86ff091e086435b86b907da19cc03e819703261ad4a38951b13874d4c7b79473299a270c640849b086d546e35a86570d96374aa8cd5191f8d4fb624782190d6e1ae41f6867300fa065c35a86b31ee63dec7c7951b27da55c635a9534aa3708640cb86b50d66121c9f6cf870d964f4e6e793698c56374a1f6d43f07d9) (ReplayFast.packedGroup 6 0xf9435980c30d6a06a4018848f089a12322b0cf1126de39aa21dc0db08c601f409680631dd60be49c393ad289a120c05a8ee5016e1b2c38b871b0e3a20ec41588110f7a1e9c3f3856108750be603e8eeb0bc23b4a059c07d0d761ad4161865f041e02cc76d8f9901224e140d480230212245c03e87cd1db61ad404881a902123a1c0b0945700c6118c242848b09123e5c7cd8f95075a212a059d5070166197c03e86b50d121a3c245848913760be4771948726ce3b0428384eb1b6a0dbc63949bb80fa122c05a848908c6030c32f820f0586018c3d1808b016e1c5c41d86ff13750be613782f893c713aca6c42f980fa12144f18f4505f23b824f1c07d091602d423189c526ce0eb404684070cbe083c03180b70e3620ac3d394ef07e1271603e84359da6176c77440b38cbe083c161807d0d761ad40598edb1f3202449c281a90046042448b807d0f9a3b6c35a809103520424743816128ae04b40318463090a122c2448f971f3610d47ca49bd81224e140d480230212245e48b80ca81671acc161865f041e02cc327420f80fa035c06780db1e12398c9b78ee2816701f424580b50912121423180c3041e022c32f82c300c61ad405b87170e3620ec41586ff0e5626ec0598ee3290e4d9c0d48ec101f2042427594d91d2526ee03e80630d6a3b7c9b381a91d760424746881f8076058403b40b380fa018c35a80b31dc23f2c9b381a91d7a03e408484eb29b23a3a17cd3672a85083e32f82c300fa1aec35a881f05f24e1c7b28ed5299202449c281a90212083cab3891781ce03c40eb420f80fa3b549b38eaf0d6a02440d481091cfe058401d812d00c612142458489041e3d9c3d18435886a212e20384eb00f20fc49c786fe8cbf11fc425419d80fa1ad43598edb1eb602440ce42f9aa0e207c161807d0186121424584890cbe1e8c10780b505f1207e06780db2ab50be623182c301660be23d1c07d0d6a1acc76f819d1ebd197e03e86b50d663b4c0ce8f34841f01f435a86b31dc23d840ced3db035102ce03e812d086202ca05ac1e703d63b0c9b38ee48167023420380630d6602dc38b864710761944a81407d80fa035c06c80b3016a4f8a0cbc2cf26fd02d69c180b380fa036c06c80d7032e02cc0ce80b52abe54ec7c340b584de06740cb807d01b2033c06d80b3016a033435a86b3041e395c7d1808f27ca3e5c3008dcf1376086423d80cb05d618c46e64219a9623cea107c19d04fa065c03e80d9019e036c05980b501ae1ad4359834918fe08641f29321041e52cc300947125e63c12107c6b500fa03340cb819d0692246448b80d701b602cc06c827d041e032c17582e9190230ec32f881f0f361e641c442198d6a065c0ce83490166320c3598c7f0c6e3d54a8a8fc6841f1ad464186b318fe52ac31b957a833b01f406c80b3033a54147c78f59011e2a649e8419d832e01f406780db0166035caac955d178206740379387057e3d9ca5695452955067603e80cf2afa035c06d955d016655640cb80cd0d6a1acc0ce85e129be01c47d386cb1b9e271406582eb26d106760cb807d01b2033c06d80b3016a11ec2f094a2816b1ad43598f831f323f64aad8349296631fc7e986011f92120ca6540b380fa036c06c80cd032e1ad40ce847f10961e8ca828f73011e0d2448b80cb059a3ce40598f7b1e4e39a4a3d40b3833a11fc425807d01b20334a82808f0d6a065c06d87a31ee60d2448b80cb059a3ce49f28f7f016a02cc0448063075a3c9ca3d833f02b228c40aa84e700ea03e41f8819f27321e920cec07d01b6033c06c80cd032e1ad47c18f991cc6556c1618349011e245c065826f1fad01f610c807d083e50fc03ec19d0432065c35d86b50d6e1acc4de807d26aa278c741820f069231fc641863b1fc24bcc1d18f1107db0dfc61d420f833a01f435a86b328d64c8464d407d80fa083c1669500841f067423186b507da083ca5a8f9b2a6a3e52107c07d0432065c35d86b50d6e3ddc10786b5032e26f41a4891707da3d347df8f2706563b0c734c33f09fa0562107c19d08c639a44de8349032e1ad4641819d0ace31ec237941f122e086435d86b71e4e0cac1d1820d041e0cd4a3f8ac714622eec0aa8123020e3a3a1f6c07d07da26f40ce84630d6a1acc23694f7033a11cc2368219032e0d247da953f29513ed613e86bb0d6a1ae47e593e5056e399478ac29b168d01f60ce846300fa086435a86b31f3254c47a48f151f764c847e4846f0656504a78ac19d00fa11b42398fc92a7e3f4a1f6c2191ee601f47c1819d032e1aec35a86b71e2a0fb42378f871eef4bcc7b5c3a31e4f5284a4f4f15833a086423684731efe54fc7c349bd833a118c10c81970d761ad435b86b3137a4d544f18e831d6a11d42388f1525e6326c1d1948126423e5c791c37f293d3c5635a86b327813ad635a952b1fc13a0e0ce807d0d6a1acc7ec847119364c847e449e3a79e3e3a4dec19d04321ecc7ad89bd287210b4237951f1ecd26f623995212a7e3d9a3d9c4632a451e8e7c18f590b030b24a7a419d8432067420f943f033b160403e8219032e022403186b50d663ddc3d19387016e1c6441e873d0eb61ecc74189e31e4606747cc8fa31f2a4c847cb89bd0c025344008801303360a140d582970536395c07480ac833b52ac7bb80890d6a1acc1a48c7f1232067c0ce8eb5001e))) (q (ReplayFast.packedGroup 6 0x55bc01883a507663b7401f840329f9083e03e8eeb08ea3b6406c86b70d7211e42418ee30ce63b94a89951a834b1acc35a819d264201f40d28edf1e824d9c63941a5833a069435986b5012a083c9b381a90062113c24684792ad23b02107c1a5085a01f46e741a58d661ad4990807d090a55bc0189351086a3b7a0cec07d025a0674107938710964d9c4dd819d041e4e1c42586b5012206a408480b31b6a4d9c0d2806305f23edc75e8e8f1ec200ec0b0808b270202dc23193552a6a3f2a17cc19d041e4e1c42586b5012206a408480b31b6a4d9c031808d05f202dc23193f308de11c4a9a8fe085f301f409693870f46018c38b883b0dfe0be4300881f1cfd0be638b883b0dfe018c40f8e9a841f06940ce80b300fa1ad4107936705f2079c05a95371d750be6059819d034a083c9b389c3033a02cc0d2820f01224d9c35a81a9005e10ec17c856108de11c42328eb51fb1158678c8db526ce2a642b0808d00c602dc38b883b0eca0a5c03e812d0c560b722b0ceb306563ce217cd3671cd22a62107c07d1dd6212c76c8ee11dbe3b4c0468471041e079c05a93dd1d3d083e06c807d00c602dc38b883b0dfe1d945d380d9012601f4359820f005e041c14982951ce20a5c05e93e905ba0b6c0ae81650cae0df476693c91dc5083e038809300fa018c107948d00ee3b3c01b803f044600d41d88edc841f01c40ae951c834b0674059807d025a0be49c3884b26ce36d429689bb10961ad404881a902124d9c1f293f300c61cb40d28f611d7a3a3c045803b02c202dc38b883b0dfe01e420394d51936160a0d2c6b5012206a407c936700fa04b4031808d0f4602dc38d882b0e56083c2c3858309ce16640d28152841f018c04680b70e2e20ec3a386ff00fa04b49b387a30d6a02440d48109270a06ac23e8c9b041e1efc3008e750ac20dfc0fd472d90961ad404881a9021203e49b383e527e601f409680630e5a023405b871b10561cac3d189170c0253aca6c8e9a922f018c73f89e31ecd1e8e48b8eca8e5b018c7b08ebd1d1e3f2c045816109d64eba296cf7f1eb218047c742f9833a01f417c93670a5a02d4741848d193514b60ce80b305f202449b38db50d6a06a401780f9021210ec1f293f300c61cb405b871b10561cac731819d0a5a0be2396c3e5011a55da296c5e1178110ee35980c90f4506764f09529033a2784059852d26ce3a0c05989e1033a14b40489367270a36d435a81a9004604244e282c901f2018c641858709ce3a4c79a8eab1cfa3d14045816102a61c9c396883b10221bfc38e843b016d3a4e4f086b51906160c059819d0a5a02449b381a9004600c435b86b90d66191463983f51d1b12c433b443b816601f409686bb0d6a1adc23284331eee10ea641c0b313c20674296809126ce4e146da86b50352008c08489c50592018c6418f3528aa3aac73e8f4d01160584a0f9396990702cc4f0819d0a5a02449b386b50352008c0188c730d66191435b86b907ea107433b49c58d6e1ae4359864b019619dc35d8e8c8a5b01f435a8ee11dbe54d403e95231daa04b40468ed901b2018c35a86b3016a3b949df8f5d0c8a19449b1827f0a5a320a0cec9e101661aec35a89c501224e140d4802302120674a9882cd01963a3607980e903ad06764f089c526ce3a0c0598db528920b240ce89c29d0701f435a81e703ba02d49e38ea29b6b035c06c93d92a0906761d6846d011a1ad404881a9021203e49b38063016e1c5c38c871b107620f441586ff0dc61cac0ce8db51cc73aac73e93a529b136d635a80910352042407c936700c6087c00a803b065639ba0cec6b5012206a408493671cfe3abc0ce8f34938b278435989c5059a193a4f0c0b3019226f623f950c841f083c0318e7f1d5e3d9401d94da8877083c7a48ec11d2606760b093e8816701f409680630d6a1acc059843b1db61f347d180910352515c01881091d0e05840ce808b0c023e5c990844f1f2a118c23c8483041e3e647cd840703d227820cec43b033a0af47ad443b81661ad4359843b1b6a4e1c15f89bd27fa212a6dac43b00fa1ad43598db51cc60254990844f1dbe00c40d44e639b6a02cc21d8e63137a0af49b38bc1138639a69b3807d025a1804a934e6380fa1acc76f884b00e2024c15e829105e2032a6dac0b3087601f435a86b31b6a10b404a844f00624d446e7d4191dd536d605983e5087601f409682f926ce26f415e952717821804a0d4bc1a6ce2a624dec6bb0d6a26f2425c07d29a510ee137807d0876032406180b30d6a1acc4258db526ce06a4017829517824c84a7c8fba9b6b3b8c23d8ede99370324061807d025a1ad4359847d2a92120c7718fc90352180401782951ec9212e059843b0192212ca7c9560909702cc06480c30d6a1acc17c9367035200bc3d1c295178110ee137807d08761e8c05a80b310951e8e06480c300fa04b4aa6953909061e8c3008fb69097032406186b50d66212c9b381a9005e0a545e093211e8231ce1958eba978301f40969527153218044e14a999d960cac7aa484b81b6118c06480c300fa04b403186b50d663b7c7759321289a3b849af9465052202347678e41052e02dc01e845527f6027a21dc0b3087609bc246c0c90d66030c35a81a9005e0a549b3848d0906212a4ddc1e71d963af448bc6011d5d212e03e812d2a964d4c2f0952e891b) (q (ReplayFast.packedGroup 6 0xd2473e41718d6e1aec04f83a305f211fc35a86b900ce10ec2c185870b12139c55080e912420d247478e931e4e3a1c38d81711c860b541b48e69169d1c6e3598433124905c610f834900ce078c04480b706561c6438d8ea3107a20ac9ee873d0eb61e9c0b88f029d2701f435a86b31c1239f61bf8c411cfa30ea747c09f05f210ec35b86bb074611fc35a85830b122a84074808f00fa1ae470b8e83809a4f7a721c6b31d0505c6a66828307e20a5c1fe817127f1248635a847f0b06162435b86bb07461acc7ac8ef506fe03747938e8303c602240ca81ff0e9a204438e80b708662482550c06703c6022435d86b90d660adc0e98e710692087c5508c9b1d1e390c14d80d316960a0c219943a9d1f0d2464d8e878d660dfc741cc411cfb10c461a4aa1869201f470b8ef91ca606bc550829d04ee3c72738c1e301121ad43598f591c9e3bd40d780d306fe235e0ff8adf15b21d3421988d699071c7405b443b80ce1adc35d809f0746078c04486b307da1cb464183491ce239d429c8f0b06fe03746208433016e1c6441e873d0eb610ec14c82771e5139d635b86bb1ed539c67c38e658a723c9a641c0970d6e1aec1d1848f1eb23bd4a748f228e5b1aec35c82b703a61cb41a48c83193614e478594bf1cc9326e35a8c3b168e0dfc14d8e4299071ad477c8e531f0e06bc29c8ac68e5b1ad47ac8e4f1dea3d9c0d7837f0a722b621f6c07d0d6a384c70b8e0925f20d241f642f9813e1aec35c872d19363cd41a482f9190602ae0558e6984ee0aca641cf391e6a3d2435d86b9056e392c22a829b16890be664d8f350692027c79c872d00d61aec35a86b707460be477980e3009a0dfc61d853919063d3264dc09f0e5a1ad464d8dcf1cc7122c9e34e5788ca4f5a055c04d011e03ac0554dcf9b8a013404780eb27c1371635d86b50d720adc6e283491b6a373c7c18fd3053614e45a34db58d761ae415b86b51ca6399429c8db5168d373e35a8455168a315414d85391f0d371635d86b9056e1ad47ac8e4f1ece3d9429c845516de36d613b8e469937027c396806b0d761ad435b83a305f2038c0268ba71907122c2c1858718e714342848082974f019c0f1808908960d2410f8ba70e3220f43ad828317830a5c54c4ba7963a3e0c7848fd301ba51f258ec465016e038406f8ef89533013407193a888971adc2d186b51eb23bd47b38f6506fe14e42c78cda85f31adc35d809f07461ad40e9844b0916161c27d82f888971aec35c82b70d6a1adc2d18a990692112c29c8ac718aa31ec61d8b47013207d47214a998d6e168c7ac8e4f1dea3d9c7b2845506fe163c65b472d83c6022403e8e111c56384c70b806701c211941a4821f016e1c6441e873d0eb60a0c14b829b053237e4706808f00ae1cb49ab80e51bfa029c07e81ab03311cb61a4807d0d6a083c2458587065613ec700456180fa1aec71b92f91c5e3824a598e1328ca074c58e8df8891b14e4a59872c85f31aec0e99527069212341958f491de60be4725448d9d463b0417c8e3e889739947858fd305f306bc22a8ac2841f1adc2d1807d0d6a4be47178e2b1c12163c63d409f813e01f4225409f841e022417c848d0d66024c15e8295004a0a4414b946526be078c2b089e304f201f404f8e2693c703d423d80ca813f01f471b84711c22019c04f49e181ea11f4065456185f209e403e8e110ac238da04fc07d1c5638346fc804308aa0354a2c809e938b0da455f49c380fa384448bc32b1c011236246891693770cac7a2491784f21e8e03e8e111c020cac70d448d891a0be43d194d290973e6c77e86b50d6e1acc2d18f990b1e3712396cfe10d6e1cb240fc2e901951efe17580ca8e5b168c3968fd88f4709e4393472d8d6a0d24a598c7b0b1e3c4210cd5170a7252ac10c94b32af51c9e03e86b50d66384470d8e271c6e0d243008c7f25f21c969ee85618bc2388a17cc2f92a0d113e38e88110fce15842278f668ac301f47098f611ede11c476a8f5b0d9614e422285730b124c242108170891b01f413c8e12889f4f74222d54b1ebd0be617c8444889709e470244458912122c2228f3b2a223e52222c07d1e4e09e497c443b8506003c10f819f1e8a14e47a642f985861acc17e8646841f01f40cec2791c3502ce245953080fb02cc03e819d083d06964088724833b50fc03e40b3a70601f603e86b50d66067476d8091035200c4059844d1f2d02ce03e819d0f9a3b6c35a8091035204247438161016636d4a2b812d011a069479d93871eb618047d1820f291207a40ed8f9b1dfa122c9799530841f118ca9441a5811a01f40ce87cd1db61ad404881a902123a1c0b09385035602cc6da945727d21c0441e870d034a07a40ed8f9b1dfa11149b78e5708aa02720d2c0b3033a01f43e68edb0d6a02440d481091d0e05846da93e90dfe20ec3938717011a03e403180b702a6118c23784e70b0e3e6a0cec0b300fa1ad4359819d012a069403793872a12083c22580b4841f1acc35a9321012a01f4107843b1dbd083e35986b5012a0be4107843ba9ba06a221ac657094d083e03e80630d6a3b6474f93ad1dd6036423a80b70e2e1c6c38f883b10561fa43de87a71026083cab783a507663b7420183f109ce13ac2c38ee485f301f403193671db24eb477580d908ea02dc38b871b0e3e20ec41587e90dfe1ef43d38813041e) (ReplayFast.packedGroup 6 0x5c61be86b525e601f471b8f8f1eaa3f64075827708ca038479882d102e239ac14b829927f23dbc106852d0b0508660558283043202ac04f844f0876112c7a6443b8d6e1ae421d448d80fa384c97c94b31c5d113e7328fe0843302ac10c82839e8a4e4c7e842198d6e027c00780ab0d720864141844f1e9a10ee337843a889f0a0c35b86b90cde10ec225c5d91fb9111614f80d326c910ee35a86b30a721b2ca05955685070a0c1be81e3011201f471b8f551fc2062c13b806726aa0b44735804d06563b2c03e8e3700d6024c3598155005e0a4c14b935d26223f62168cf3101a60a7c0b84283a7a23e3a10cc09f001e01f414182191c223cd46e78b8f1175086604f80ab001e0a0c21d847105a2112c04780e5089e270c0358dcf0196123c23d82190889113e00784710896039404780ab013e0b4403680cb088a1c9c5c78dce888b01f4709844508f6373a225c067013e003c14180ab03c6022403e844b1176393c70980d301d6113c05b443b80fa1aec35a86b91c6e3dbca398fe104ee14e41598f3107db0a645a3428380fa385c7ac87a71b9d05c67aa806726c9003e35b86bb013e0e8c05581e3011201f435a800f1c4e3d147bf8fd11e0a019c1bf80dd0506024c1f68fcb02e210ec2c1856b0e9a204438e876b016e5314a42443b88c61cf20b8cf7f1e0a037404486bb0d6a1acc72f81d302e206bc0648ae315be160c31d858912450fb603e8e2700d63c147e881e301121aec35a93550d9602dc6728c470e2e065441d8ae30e8e4fdc0e981ff03f6038c2c7815d261e3f22141cf7f1e0a0dfc03e8e2700d63f4435b86bb07461ae435982d11ec20be41a4808f009a038c6208c470e16032c316847d0ce6310a007c6b70d76027c1d180ab03c6022403e86b5001e0a0c1f6843b091a3bcc7048f11009a038c3af80672902024c35980c908fa0a44784829701c25592246c09303c6022403e86b506fe03743928f551c22509424685830ad61d34408871d016e1cb603293eb27ba3aaa246cf550d6e1ae423e8673091a3d22392c0dd06fe024c0f180890d6a019c3968471016e1c5c41d87470e4a1cf42b585828e7b019c04986b301920a4414b93648e4b01f419587251c011cb603380dd06fe024c0f1808900fa1ad471b852d0b0615ac3a688110e3a02dc23695328ad71624071804d2ac607fa296c06701261acc064954905220a5c9ae443b8abe1aec35a81d302e203242c1858908763bcc788832b1d464f742f08f028877078c044837f01ba14b472581af113210ea296c1e30112019c21d81af1cd60cac71f85e1282110ee35a86b311ad0fb604f80ab07da1adc35a86b91e223c2c29c86cb0cde374c78743ed8d6e1aec1d186b50d660dfc1f6853519be339431693b119c10fb67f085391e450a0e35b86bb07463ce47c78e651f0e0cac75993dd27a905c604986bb0d721acc9ca8290801f1adc35d809f074602ac0f180890d720b442968171050601ac1f6808f01c6032c23e84870ce64fac2b583490876395c38c883d0e7a1d6c396800f0a6a067a396c2890c023c441bf8c430cb23f922b5cf6f1dea3d941bf848d8cae4eca1f6c09f01561adc35d83a30a5a074c1f683490d720adc29a8c9a887755847dd43ed8d6a3cd477a8e4f00ce0dfc0d78e710a922b62141c07d0d6638dc7098e090c020d24aa84171813e02ac35b86bb074605c41f6843b05050fb639683ed174e12347a6452d8d6a1acc29693a1298d02ae04f86bb0d721acc055809305920a4414a802504460aec2b580e5123115ae05582c90d66024c1488297013e078c044856b1e8a3dfc782806706fe03743d993648ad7027c05586b90d761acc04982c905220a5411182bb004a0a5c0f1808900fa1ecc2b5848b0196038c3d18e168ad71adc35d83a303c602242b587a301c624664de80ca8f4701f47088e090dc2019c1bf93648ad701f435a86b71c2e3be47c380e30a72032c23f85a31f06163c66d8c7b06ca371a225c09f2a4e22ec3d187a71b890a0e7a685391ce905c635b86bb013e0e8c79a843b089502ae04f81e3011201f435d86b902e2389c7a28f6100ce087c1a4892101560a0a248c47f01d601ac0418919042d106e0708469016d0a0e7b08f7f00fa389c35d86b50d720adc72f829b01a62d1c1418b4f0eb620f438c80b70ad63f2c9798fc908ce2d147db849108be2d0c20d8faa92433d841a4807d1c4e3dfc35d86b50d6e0e8c782837f05f2038c026870b09161d7e2c1875f0b0d246635984b10c891d7e0358c728e171ad461d8c4700fa389c0358fcb0ad2158c61c8c7318790be67b08f7f0d761ae4a7f4171813e1ad417c817125e61c2c3d388bb171e03cc35a92f300fa38443d192f9043e05e4036808f0692078c0448155003603e40cf874110221d7c9f3828291770d2404f81e301121aec35a86b90d660adc48c8db50536034c5a388bb169614e42198f4d016e087ca3b491980fa1ad497c8f151bf11e9e1a480f30d6a4bcc03e86bb0d72385c7c38539123209dc1598f1d168e0a749bd8e528e1703cc35a92f303c601f435d86b91c263d6479a8f6700ce11bc29c870b011e3a0a385c07d1c26062c07980891c9e034c05b87170e3220ec41e870b0e7a1e9c2cf82128f4f034c04481ab033609dc0028e47013505c604f86bb0d6a1adc35983a302e23cd479c8ef30e37))))) (q (q (q (ReplayFast.packedGroup 6 0x4d9c04886bb0d061ad434886b9011a02d4035827304ee02cc05b936f01d6062c9c281a9057606ac0df801b1e320c9c041812d0506391c0ce837d041a1ccc04686b503ce0a1c9b2846308de160c1958f4c850f034c1958e4a833b085c28a8344825b3aac7598ec71d4e38fc7378e470436034c020809b0e1e1c34415883d0ea61d9c12185e905b902de05a8193016e1f3479d8efd1ee63e7c78f81db26a200c404685d90bb63e8c7ca848925de0a1c7cc40b78d6e1aec1d1808d032604b4793843326ce02cc0ce80b706563bca05bc6b5012206a408493850356079c9b380b3050603741bf80b726ca1c5c14b883b1e321d1c0fd815f28860a6473f4283a8f63ce20ced3671d463acc75381dd01ba0dfc9b2829705323c6475740b580fa386c05a808d270a06fc0d5936f26ce01f435a8e171c0250d46fc8dfd00ca079c020819d01361c3441e87191cae02dc715846f25e638ba0cec07d052e0a6c78c8e12816b4d9c03e8e170dc2380470481e706fe51146fe80fb02be01f49b38e0100ca023435a9385035607ec3a5874d10562044395871d02a602dc273846308de161c717409f84de01f40ce800f04f2027a059c06500ce3aaa04fd3671385003e03e800f013e09cc702409f801e01f405a800f04e60d2c1a482f9013e003c9c38283016609ac03e8e170d761ad435c8e0d05660fb2059c07d25f24c14059428380fa385c71386b50d6e1ae471b848d25e619cc141434b801e4e1c03e82731c250be6137800e82e300cc1f0409f813e003c03e80b584e6386a04fc6b70d76027c1d1800f270e01f435c86b3016a389c7bf8f051ec20be41bf8349009a038c6238c410e1605c47e8862d0cde310a0b8c04d270e1aec35c848b2a6205c413682b282e303bc9d440b5801e027c35b86bb074609cc9c3807d0d6a1acc7098e170e36382204fc00f00fa05c4007807d016a027c0078271270e01f435a86b31c6e384c3008349298d027e00782bf0d66027c107c48b0c9d027e007807d013e05c61388e1a813f003c03e809f016b09c4713409f801e027c1388560815750ec144409f801e4e1c32f827100fa384c1a4820e801f003c1a5809f0156505c77540ab8d6a398a04fc34b001e3b84046809f1db63b940558eeb0d9602d47758ed900fa3814341868d0d6e1ae40c5827704323b3c3378ee90b9a3b7432a85bd1bd502d677586cb1dc23b6409686b70d7219cc771951b0cae10c46bb40ab9db602ac20d8ed31db211fc77293bf016a01f4702818b04ee3b3c0b8844501a639040268490888b019c3599363053214b432741718ca205c220dced31db23b949df8edb016a01f4702806706fa09dc7678445171e3902055cee5277e3b6c05a8ed300ce3b6403e8e051dc6038420d871710761ef4055818b1dd21964227452d85923b52055cedb016a3b640338ee508361c5c41d876501c20df405582e08697003c76980671dc2023404f8edb1db204b435d86b707463b340ee80dd06963bac23880b70e2e20ec3b2862b29090d2e76d8ed3025a0d2c2198f22869702341a58651015605c4771434b81ba077403394ba85a3024c97341718d6611fc32240ab8cb23ba2007c09f001e3e5c79d80ab02e2529c7d141718d6a398c0b8428781c2019c3598e570e2e20ec322864f0eca194416494c305b905c679d8089050e3e6c237853900fa386c341868d0d72062c13b817104323e4c2e894f31e3e3dcc35d86b50d723d6c1598299172a16f47cf421980a64bb20b8c07d1c3609dc03386b70d721acc7cc8171059253b20b8cf7301c23c7c7ad829902e24d8a055c00f013e3e5c05585351f463dcc35b86b90cde3e7c32a955681573cec0558219091e1ad4a4b92f08433122c7b98efd01ba076479d806701123e642328b1d0e2e20ec3de81711f321ad42c185870b1212a427b8f95080a3e7a0b8c6591f3d02ae77e81d901123e6c23780ab08fe160403e8e1b08fe3dcc06e806702e209dca5e41718d6651b2055cefd03b202247b980dd00ce3e6c23780b70e3a20443f3871710761f7429c86290d6e1aec1d186b51f32168c425858f19b631ec6e385710d9e211441f878910464b5c301834b0cfe06c422984c70ab9003e044809f00fa1ad40f180ab001e086497981711c4e3d147bf8fd11f92019c23580e10cae02dc38b883b0eca1ef4168818b089f03ac0358211042e4fdc2c4844e85a350dc7bf4171813e02ac00782190d6a4bcc0b8852d05a211c435b86b90ce6078c044807d0ad61c7c708940f1e9201ac075818b0cae084410b93f70b12020c1fe84a90f8a1e443908e5712520d944f4471f813e02ac00786b504324bcc35b86b90ce605c429682d10ad61c7c075818b27891c7e35a92f300fa38ac32b871f01ca245c0bc93c48e3f01f47158df908aa31741b28d768ad74f0c9d9452d83c602247c78f551fb2019c23280e1016e1c5c41d87bd01c201f471b80eb00d6062c10882171fca4fdc2c48659089f020c225c3fd095105c635b86b90d6a4bcc33981e301120df40b8847105a2112c9e1844f281e3d24170876d0fd21c7c3968e56889f1a3434182770d7217341a0844f1bea37ac2f58fc306564f74763444f8d660dbc64b444b80fa38449d58e2b00ce10ee05b865726c10b4635b86b90d6a4bcc33981ed2abe3e2c32985352aad0a0e03e86b31c2638ac1a486011755) (ReplayFast.packedGroup 6 0x42fa76cd1e923d617648df4ed58cae3b4e30088009d9f00e422a809c9d9b016c0a04ecba67e026a763c6010c7d3b0e04982c701953b069d4862707c13af637187009d7701949d74eb581d6063404142f985b60be498e4eb3843a0a641424eafa7760b72755c10f02b53a9e27b8ea3890e0fe273ec4811cf93a7e18087969d370dbc9a64e9389164bf2747d2d90d993a1e2d385c08e2f1c5c32e414589b2150a09fc145003604fa741c62d0d9d0a9e16482a69cff18743644e7d87720fd273cc5bf0f22202a73ac6d50d9139c618f867b0b890f8e311867687b30f6400f83e29cdf0ecc1ed4e6b8eb60c6a734c25b064d399636d82fd0cdd398e36c86c89cbf0c1c1b4832e876b1a4c2e685cb00be0ed41ed4e578f160c0416f4e538abe150a304c62d0c11393e2d786149c9720bc3554e478db61b22721c5b30b6200d2720c08d0116182271fcb59070938de34286169c6716bc2e64e2f86120d42715c08d0116386a713c8311015388e41886aa9c3f11f425b80ca9c3716a43054e17811a11c43c44e13876210641f94e1181d201649be421581e60852706c03f01b2103c03d4e099c12411c06790f49c13035c0688ff89c0b043c0bb457f8afe380626c85409233026c48c81fc9bfb1a6411280350b6209821fdc37f03ba0fea6fcc4d90af2150245dc61f1175200614c821d1001374e37f807a9b9f01649d44dc788fa16126e2c03d00f536d61de83bb0d311ede04587b68157022c1a480aa99cb1c843774cdf831e085a64dc05907430edc1ed439b87420e6c3644c9788f60fd2639c47d0852130261dc41d07f130ae27e81569757121c0d44ba788d21e225c7c05527512d0e2cd8216963b00e4206845f00f24cfc04e4aa18e121cac254417982f208424f4d33b0705278e00b937c93874e8c9c449bd8b5e172a335c66b0cd21b224ddc5a70b8908562cd82148557039c02b82ab275106661a481e303311f1610e82850f8a090a492c3a707e1248e32080ca9243041c0ad47178dee1c5a20dc06d08352466a108748922f122c41248d7859e4c2a45dc5af0c352266a1881fc9097121c1f948438aa607f241fc309069920f622f809c90770c6c3b98795070520ce23d84ba86ef02f41bb42ad855e0ab4364482b8f124e22414c7892a05209e0178260904b0b3c326482382a651e40cd482189f6056240ec12f034a1baa409c61b0b5e16dc1304811818a0dca407d42f00f5203624483b107e9201e34f869b0689201631082b290070b3c15ac48901950ac615a86c705612006a1482848fff0d540e847f98f7a12923fbc0e527511fbe16780ca8fd70df41b947e9a85e01da3f3c6fb0cfd1f7e1d883de8fbb4d6c03b47d9aa1601ea3e8c76d07090ede1db83b50d311f360f287888f930cb43e3c77d0ee11f163a9875c8f77016c3dd47b981a6010c14f87b88153015405447bb864a0502374c1e50dd11b9604686e48f73021c9de47b38dba4cc2217c0db085d15de23b85768f6301c44f147af83b6535a3d3c07d25f101ee031807a80ef018c03b407980c601e20ccc08903310a160458284833702240cd419f8112067a04dc087013510e6046843887e301a41f8415380ca054a21bc08d086d0276043809c8513022c144443d811a10f23d1c83310491e7e41987fe8f3720cc3ec479990661eba3c0c8330f011e4641987f68f1f20fc3dd4763907e1d8a373c82b0dcd1d4e41587528f1320eca6046df90761b7a3bdc83b101d1db63cd87988ebf1e6c3c7475b8f361dea39cc79b0e711d5e3f787d08ea32074406474d903a20023a0c81d0f611cf640e87f88e1b210c386473b9086201a26bc79109ad1cce3c888048e5b1e443f5472b8f221f12393c7e910251c963f488028e431fa43ab46f390221bca38fc8110fcd1c76408874c8dc720f4371471b907a1e7a38cc83d0ea119fe414867e8e2f209c33f470d904219fa2aec7dd0ab91c2e3ef855c89af1f2426b46f38f8e135a00ac6f300291bbe37780148dd71bac00a46e78dce0052371c6e300291b7e36f801487f7035c03183fa8dc3024c99346b781264ca2153c093054d1a460799302888f025422340af811e02ba2e6c69d0b990c9e34f832688930254224444d812a113230bc6b30c2d099e0378266852b024c14a428d81260a32147c093051d0a4604982908d07024c972429381260a4a2a1c6b50a85186e359861a8a8b1ad42a245478d6a151a2a0c6b50a810fd603883f482b301b40ac415b80da056a041c06b0105029e04780a6815b023c056415780da055a2e5c69d0b95174e34e85d28b9f1a742e745d18d3a174230cc6b30c3118563598614834702440d141a78122069a1fbc07107ed0fe603883f887e701c41f9465f87724c5a301c053260d160603792d48ad701f4717456180fa389a296c07d1c45124603e8e1e891b01f470b444f80fa3802222c07d1c3510ce03e8e3281530724054441b859e511a0aac06d02a90fee73c807682ab05e40aa416f80da05bc9bc417382e6519a1f6c353056505de036817702a905f6036817d02a90d2e06e837f05b50be69dc875a850f0134071937c8153023c07280a88507166410941a980e20fea0cec5830b0a13642a3412d98561d0205bc0f3097902ce3c887b8813f20ec39d400f813e003c9b3807d0166389c7cb8ebd04e626ea05ac08701a60a7c021809a8167)) (q (ReplayFast.packedGroup 6 0x4416036911f02ca44ca842c0c70b0a44140ae80c500da008c00b8379210a447c0b2911322654216036806b205a0cac842504b80da01ac82591ab223f057405d8023002e05840b18341042e455c889c33d028144160ae80bb00de01b40358023002e41ac8e1816102c645ac91581410672085a87cd0f525164a0c2eb928ca1eb43d496485d9259543d62ed85e125a5436e1a190da935f26bc2a88994a1e30da436890ed870643963b6884ca1c71dcc18e4963a25e176c89a493392c621940fc8932a1c3058c0b29130928726bc0fc89429f57479420491ee9f4f3e9c7d550df90e6266c0fc893ca1bb25642a88962a1b721fc863c55110e53f960f081e326793f8627e817f02ad203e25280e3901e1f02026c04d01c6020a3d0c46508a210dc1e887a10f693f7624483f49fb302fc05e864e9faf0ecc2234fd38a7a4d3a7e8c539033d3f2e29f92fa8ceb01741f046718ce21afc33a482383c204040d6815f10453f260fc8e3f9c7e1ab27e3cc6d0aae31727e1c4850c1e0efc2244d599ab215342a58d3e9ab336342ab8d588e771cec3b84fbf83260d3a7ddcfbb1f7e27ec0938b089f7f048c0948a729f77288455b812518013eae42c88730252217a7d3cfa71126049c4514fa7824a048c4774e71905e1fd42df47d38dba4c6a3e7c3cb0f9e139433c867d0b8a247c18e47cf8f9e1f4c39e875b1ce13e5e1e58f8b8b5216fa7c3c3c90bf216fa465c6b311960b3c3234b8f8d8e074c5c781d0854f16bc45d82a70c2939be2e685cb00be39ba73cc5a91cf218127bfc62b0b5618127bdc3d507ae00d240cc369070902be02c80ae8f231e4440c4e6b8b5217044e8ce6b0ff5096e04780930c4e096c15c47cb8f961f5427748b993a215444d548ad917222b27bbc49b0cb53dbe04a80910a893d962ac855b12e93d6696c86ce914f229c2ab889e9e63155c7c348fd8c461b2245cc551114d22c604780911e61217631486ce85070d047bb8283116223f419a88b9067e217418688c511ff049c9a348fd85de3d941a9808f01260adc15886210c4e08cc47e8335110e23fa47ec233066a1aac41787f50ee63bbc47e8f5911f53d9e2e0891f8e7a1dda458c28306823ddc0478093117a3d9449688b1105e1aa42fa82ef123e238e12a82b091630a0c45e83411eee22c444b877311c53d961a9808f01260bdc7af48e3867e0cd443188e3130b0c1c091831c91633d9411988b102320c9447188b7860e518418f48b186a62186047809103a90a0e1a08f7705062182455c355011e02447c54861867e0cd443188e3060e218444b888582464d1a430c8e3060e023c04883550d5620bc3b98f7f06390a0e7b78335067e0a5c7aa8095011e0064049802b012221841ce83910506221413f88ab1f2e3d9c13582611f5622ec04c8984915700a400c813b011e0d247c190b7053645d2442c391073a00a400c813b011e024c04888851f4e3e0c859829f1ef645c48ad832b04d64592442d0e1233a4834907832b053e481413592008507023c0498091112a0c34141888506a24384906878b053e0c047774885852e025400c8093005609fc7cb88b11ece22ec130428390b602e41098095012622dc454814f050609fc1a488b111762212141c0b9012a024c04891c9050615148e58539115522de04a80931bf222dc455836f110a22ec458827f0a6a4a4a442c895052e023c00c809300560984457823b1f2a496a430c33f066a0d047bb88611109221ea308eee910b22547c1934890c300a419f8019066a04ec14b8f55012a023c049802b01223d6c13f8fc31f763efc86390db02be221c43088bb04c2221411d90dc9f870cfc19a8029003204ec7ad80c1011e0d241bd8f489f7f0a6c14e81b923f609d48fb4fbb811e0244855829b053a450413a913a9f6f0dbc96f4fb5a2260a749324faba18e437c19590e49f4f023c0499105036645ba7cfc29d0532442a7cdc82f0ee63bba7cbc08f01220a7414c90e29f2b43e414d925e9f1f16a42e04f5b81263d6c7c781af036645327c7cf5b011e024c85981ad21d93e2e10681d29f0f26042a889749eff04640ea4f7b9ef63dfc1c8912a9f073e0c7c38861025221da7c3c125024623ca7c1c85b112a049c4534f7fa23e42a40d791209ef7449c1a4911e9eef3dbc7b9c8b50ab226aa7b7c355011e00a400c8091067e0cd40a081d48c1716a413f84310c153dae3ad87d29ecf023c049809121ba480414d92029ecb0d54047809301220ac41ce81d29ec31bdc32d4f5f8c4a0ada7aec7510f193d6e0478093012243848fc81b9227d3d662d485f50b813c7e7a48f1e9eab00a47a6c18128813d2678e9151036643c27a2cc870efd3d0699588469e3f3c7c8fe4f3b865e1aac37d88389e7302540488f3589b2151a798c355040a074a794c08f0122081c0e94f27811e02440e94f238f46211a78fd1430372439278ec1ad035e42da117c22f04621a6278cc08b0fb53c56a01835b26f93c46033821b0dbd3c3e0a2953c9e17023423787889e1307ac9f84f05843608fa781c48907f13bf615e82a31df3088c146405180a2020a694c5ef0be617ac6944ef5908220b2779c5a925c53bae97086a89dd3155c6bc4ee58b5217124c1cee512aa0f2c4c14ee5879a0f1c4b24ee388aa114485c4d5b8aae356a770c65d1dbf1bdc41a4edd9c7e1aaa76dc0f301ca) (q (ReplayFast.packedGroup 6 0x1a3e8ab918124da1ca4344925f20161b2436c86b1136a1aac41a86f70d1d25de035913f20211a3e4d985fb12ee126c2f0865a8d13157c063807100da01ac01380230d1e1a2435a844f2ade4d4428384eb0f4e26b2936c06b0046005c34f8dfb24d706240a052699dbe196a805d26900d61004805526980d649a480a500ba01649a60c48faaa4bf46048ab807100de01ac8329063080241b2920c1631133226403b5181a302103c920925f00e2463a92fd181007e103c20692410e520ff4038806d0046005c0c491e9258a07a4882924f0b12492c06b816300ee1c1438e81fd035604f2927c59f22094606920915700e246048edd2b308224ada8c0c3fd220a01c48ab92412302062403691db0046005c2cf923d02c6493c2f991131115493e8ab924100e24ada923c8350d591cc62b8872d0e614906204840708061ca4239807d22ae0ff406380bb00da01848c392bb1f6247840c484bb097a07a4275859f2486058c42791ff25363eac335523f83824df2907c27f25ad483631885e2a40b01c403686930d16141a901c63124030da436751ff81b21e2475d86ff000a01da8fec023002e0d5c1ad813aa3f308ec19085c7923e171a81cc0c7017640e425e51df8176477a8f5c0bb07fa477e06384bc9deb3bd43545037834640da8e4c7190ecd426605d80171e2a500c846c6250d91073605d8017039924ce9a193349047009c00b869d07bd1ca641183fd00e201ac01380170e5224cc2ca9099214a10041ed908e92671ca4499908d07fa47241ff806b202642428e5cfab0d9147263948933211a46ae03590a2a33b260c4b883c9134142361fe806b080a1004809908c92671ca41fe807100d6009c00b90971266102c1ed908aa1cf139c291493380d61ca4038909a8e53208c49990e70e52100c207840d00e246742ca92c8a33b01c40368023002e4b0c8f281890b32050409e9247064a06ac06b816303b64634936472992660624499882321ce46742ca859923561ca406b83fd00e201b40118017028204f419281ab2026472c20391db239249a28e5c0d700da477493591c983b646328d5c3fd00e2009c00b83db247a101c91f519d87fa009c00b919d2356101c1ed92b90b3e49028d5c071004e005c1ed92b4a33b1ca4038806d0046005c06b919d23ce06240ed8141027a0c940d5918d24dd46761fe840920264afa8c6c89929191ca61fe8027002e0f6c038806d231a101c95a91db0b321ca28c6d18d257247742cc8163247d46362ca859f23be058c9204823904624ca8b8c82f139b1dcc99a4933926601c44e6918b227e455e1fe9012939b439c4998071231a463c2ca83390be62732499c3fd018e02ec49984070812464c8cb85950975404e013801707b524ce035901300d6455c03590c712654596353870d1059455e2ca893392664042873c3fd018e02ec03585890942439c8ab84bb2021455e2c48822a28310048465093a14e1004849482387fa0ce441150e786720ff441184a107fa031c05d90e7081212ec8c950e789420ff406380bb00e212ec8c550df8176337a863c3fd220907360e680a693c702ec4f144a189420ff419c851c8367431c8ff81b321e5431e0dc81ad21cd1ca60b1923c894312840ae83fd0672149a250d0df0e521284863914109ce1044038806d23d2463c0c7803b01f6492c3ee87aea18f062486350df89321ca403580712132214424984a1018e437c0ae8189031e4034822915709ce16128abc06b00e201b481381db226703ec75d50df80e21ca4035806f20ca01b481380bb0b22411410b839121b70cac83f4729892612641fe8339018e44cc86d84e70a4e05743948582a073009c00b862307b91ca6202840700d60ce41fe8823202a45d4899872922ca063c8ab48238312149a394c1db0a5203ec411815320721ca429f8e5d205a428286dc3fd0a3940ce04683ad291610da4a1c0c7004e250a816c3ad086d275e46d89010476275a7ffc77306353ff62d385be935f26bc7ff8fe7035e3ff24d7c9af1fd606cc81949af837206b47f449438c3a11223e5c77505bd0ce61a0833921b61f2c28790dd0176057410b8023002e45c48b2917502be444c499c07100d64054202900c8f971f2c86d814f135d1f2e816919d068202ec86d815d042e0ce4247807100d646ac49981650856437c1e08943098e1f2c27251ab818e01b42c291aaa05b4724036806b018e161481651c9868202ec86d815d042e01c4037806b029e250c826903d0bb641128cec3410176436c0ae8217067245c48b28943029e45d6038806d00d640bc2029026a2e301c40368411080e47a40b1924aa2cb01c4035904d080a41128abc87f22831264435513f80e244fc203840d230144fe038806b201a0ffc805513b8dfe4e3c1f8513380e201ac89992c908224262899c407080a4292890c6270d9120ee183883aa23f527416e44c38c62130a7d5c023002e04f41ac81408673436c19c8faaa09740ac0af90109f57412c882834102ba01c40378027002e0f6c88f8fab249e491c2ed92289f570574038806d02c63eac499511f80e201ac82490a3212e423420089328427085c1aa8212a20b031c05d84baa097057405d90848673436c0ae80c70176143c2c28339209642161a082168673031c2c2815d0046005c882814106724212882c06d00d64414816815f2025) (ReplayFast.packedGroup 6 0x101c8ee40258926105420184070812455c95d83fd249e0094331841502c2213c24984090806455c07d83fd00fa149427385270672490c0f4847301ae3aea03ec663082a05842498409080600ec8ab80fb07fa16242ca924301ae01f43ee44158cc6124c8ab841502be19a2344c6870d02141a334c3fd00d61a24247924f0d1e10048214415a2ae124c20a83fd00d6441434445258cd2149220ad157004a124c03584151116142c34488790b2a13ac84784012149105601283fd0d4a148c01291570cc603ec2498873082a0ffc233854b09ce1624035887d0af2423c0f487310941105601285f30d5a20d43a088731e0a1052394c5432a791a3e03590a3249e4132334c87f06710f9e37e86cc873f0e7c86f4025a2ae278c331849307fa031c05d866913ae1ca401284ba8717141c28e402582ba063c012902507ce009c063956f01f6165442889ad07161a74347872e90a3076c0359077211e037427584731d750f9e42880fb07fa031c05d806b00c2410c83b907d03b603741bf83e729320802394c49313c601bc035872910a2418c195907c90a31004037806b20da01ac19590868e530e2c394481183b6037475d438b87162042394c49313c6275c1fe80c7017612ec394859d10a21b24037806b0d1e418c2ed909090a301ac34e89ad1c391ca6062856186f6003a012c0c700d6009c04680252ade1582012cfe9004a0ff406380bb00d612ec428872910a60f1c70e4fe9810e01ac7fa84011ff500960448087011603140358023004a402c7f48ff1051a0d6c0d1500b8176005c78a49d793c6402a3a3d31d0ec23c621f3c74b0e8e4ed43c483e702a519a64f18493201601ac8f58667212619a41a1806b00de0bcc13a833b0ba6275c2f0906c93af01ac20085f313ae4162812c06b2086100482649e3a2ae278c24984090806063c92149e3a04a124c20484030cc60ff406380bb0976035c01d815d01f6009c00b85890b2a01f41ed87dd83b603ec81b93b50e9607f40dc911480fb035c03e89e30fba40de25092be93c7208c4f1502589261024203840307fa404c95d4f05878e21aa4f1d039018e02ec00b84bb097a3c54731487f89d621e2250c1e909d6054a249c3fd09261284927887e8e1f0a7c3dc89e306fa1c3c3a98f0506320d124f1c29f013521fe062937f10fe01c403789e3250a0cac95249e380e201bc208928106564a8a43fc07100da479420891e890af21cc2ab886a8fd30b5c1c447afa3b6103420792c48397072c364458f881e3e92250c493094201c41fe9013247a103c92544a18b1e1284249841110ae198c06b803b0fd21eba250c58909411ebe038806d23d1163e42b858f0926198c036807123ca076c07d816501ae00ec1fe807724821bfc2c493a30f5e139c28f83430a39215e2c7866300e2008c0d581ad10ae068c90b48578cc606ac2498411037201c44f191188fd3076c920474983b6035c920458f8b1e076c036807103be479c2ca90c68b1f0ff406380bb0976124c331816501ae00ec2c787e90e95163e2c484930cc6059406b8071004607f40d5858f034606ca397c59d0d91163e0d589e2892701c4035852d0cc60ff405d806d002e388481380fb0e9240dc822815f03b6054c9da874b0926163c84b872f01a23fdc78a87288e5f1624035807100da409c0ed815f1c4214b40fe908503721ca47fb458f8b1201ac038806d204e076c07d815f02a64ed43a580bb002e037c812449380d601c403690270cc61d2481b904503b603ec0af8153276a1d2c1fe9105212e037c25081fd035606e42498ff68943163c250449381be01ac038806d204e076c07d815f02a61cbc378931900c2124c8399079093e125442b8c828927037c035807100da409c0ed80fb02be054c9da874b0046022c75d849310fe07f283cc0bb002e029c14b807100d60a9483c80dd05b942660dc9098a1b7022c10f86e2a133034404e5037a06e437c035807100da409c1c8907f00de0cac83250378b3e40da3a4c749206d4216035807100da409c0379065018a0cac83f838b06e540de1fe8027002e0f6c805487f835a40da3a4c87f0b1201ac038806d204e3884296866307fa031c01380170b3e41140af81db0b3a47ac1ed909921163fdc024868f135a06e406885cb03fa16bc3a484492842425422c809ca04b07f40d581b926fa3fda43fc66310fe01bc038806b20ca01b481380c5067e0de486d487f89ce01ac038806d204e0ff405d85250672441484b887f210a411243fc15f0b1e21fa331c3fd018e02ec33184bb22ae4604805c07100d61a24805908a8d1325dc84883ff2145198e8c0915700e201ac3318689211641142cf900ba12e102c84d468980d61a24821859f12ee4242344c06b08021a242cf904c8d1310041ff91aa8cc7497c8c0915700e201ac936868921164034331909a8e53167439486c8839b47f40e6466380d601c420590970b3a062429683fd239601c403591df0cc6176484e47298d7e031c05d909909791a2692f85db22ae460403590910e52157c0f686890d7e168c347c3fd018e02ec25e862313591a26394868922ae4604805926d00d61b242ce8977136a13ac34749b580da01ac81283ff205525de20291408d1f1ca42af868f240a455c8c0926d0d12402c364859d12ee008c0c4801702820c942e889ad00d642424d6c3fd2339)))) (q (q (ReplayFast.packedGroup 6 0x34f276fd3e31dbe472aa08c8350e9a1792a07c307065d503631185d28fef07443fb81d4a817007401983daa743014c13d4d539aa64e82a04cd030aa63462a03c2590ba5500616b86f4a7fb0c1c19652bf98624afc6144865804a21929fdca1f0a9628729fcc5b3049a174286ec02521b9304e2d5862b0c0d2fb65f68c12a7ef18b43a053f3a752075a5f6c5530a922fb2793c0b9042e3c9a9f6ca81086229729f5c2d707054fa615e828e91bf04bc46f81fca7cf0ecc22451dfa3be11229f2c20907453d863118e748bf720d424d85fb1ec13b8677086a8a7c718c42f7865aa7c312241f953df893e17ec934d2690d514f76900836921d94f6e1df85caa7b308ec2fa8ffea7af0ecc22652e385ae08ec41d4fff8d524b8c417867b1ffd4f5602a80a6a7a718a433753d18aa615246aa53cf86d251a24ebc12303e2275a609cbef0a9a304a66dd3cf196e153466d53cf8a92154c65a53059576156c5fb43dd80ba0f72405c5f310164c129e6c5b3049a17329e4c23b173d2c867b3832095ff4f2457f855316414f262ad85551ac94f1e23c84850ce14f161b493c38d56493c416858d10812c7e58f85530aaa2be256dd3c3196e156c56d53c38aa615545694b1f9abe156c58f53c1a782359c2ad8b22a783154c2aa8b00a77f4efc55acbef0ab62ad29dfc5530aaa2ab255bcbf10ab62ada8efc62323bd4ef631b909326094c263119308a77715345784d879b0e15242a78b069b0f361c2aa8b048deb1bd435453b98a9a32c29d9c62905a619ca9d8cd910a9a350a9d7cd890a9a34ea9d6c36910754eae7758f8aa74b15346a053a1a74215342a48d38a74334dc2a98d86a72b2ff42a68be899c7152c6714b178ab22c5a9c9c54b0aae35526e4c54b1b914e262a585571aad2c5e2a58551162d4e162a593849abb152c2ab8d5ca70f0c1ca528e4aa70b155c5f64d538a96155c2a88d52a703155c6b34a27824a289a9bdcbe90ab62aba9bcc55715fd4dbe2ab8b78a6db155c57d53698aae2dca9b3c5570ab22ab29b0c55717e14d7e2ab8bf8a6bb169ca2e535b860e1c329acc2ff0ced4d562f68c24a6a7247c190533fa80e19da99ed0ed24014cdea3a867693e7049c4f9533184764cae1839462a6530bfc06553278d5620bc3fa87731dca138c19047bf85fe1efa990c5f91f2d4c6e2ad8d3aa62f155c57c531185a619c2987c23b26170c1c18d53098daa19b2983c23b06414c162d586370c094c0e137866ea5fb12c433652f9a5e24bcc5788553160d4bce2aa855b1a714bc62ab85510ab22bda977cb0f0ab63502976ccb10ab62b52973c47726c54b9616982b2a5ab0c1c96a52e18bd61a9a96dc2f32509275e1b489d6a5ab176419652d38efa0cb295fc6370d9d4ae623c84850ce54ade23c8448a56b0bcc33b52b387721204224528d8fa22132942c2550565388e711878aa4df0d8476e525f804a25a2927c3691db94906018801f02810c7e183831ea47b1a6c36b86c8a42f4db4355520585e60aea8b2c5ab22c947f699b883ea3d70d94354932f107d477e1df83b30b95226644c8f7ea3b74b6c8b851cb8bde1a9a8d5d3390d9d46762fd86a6a30318c42f792de93af1dd499a480b93ae202a8bac809102e196a8b8c6310d99455e3188da4a2830da45e4513f8252049c500511586be3bd2882c129024e27c21c4d3351d3e0e2286fc5f91de939d634d8e74a1b71b642d150d385ea0aea863c62d25bd42668b886aaa1271d4442486cea11f18c4367508d8bb61d02842c02511cd41e612a85d2a0ef09542e65059905e1a9a821c36f2739226e012889aa07300944ac5037859219ba815c229058a0a52812c3430a3d404e1b79451201736dc367480f81b6203a48cc0d1123130ae0c08c2a8f6f078c3db40ab83c602aa3d0c5eb00f90ea61d487a09f2b3e7c7ca4f0980ce3c223eec48f0fb93fee03390da92ef10244bb42a78d8e0a9a7e8c1e51fa120f606a883c9d1b1b647464b1d81aa2c72398c0dd290915de0f585768b431194398439f8b420e7a020c04121313fd62f48e869fd30b341334fd386d21b422b0c6b3018a009c35a80c72a7a1582727c61f1c9d096e1ab825a8d070b143414f1580ae0982782c089011638ba75bc48b1ce30b240654af5890e13dc70949e385a60e8a4ebc8310d5126d6475855711e1226671386aa90ff16bc30f85cc8cc3198476f86ac87f7059401d83fa90fb0a641a54879890a0b2430986489047152c4114851879a3b92427c4c709e1208e2ac855715e91f7620387ae8f3f34a4695468f80721a3a08ac1151fa51d0696d86cc8e630ea422884368dc308a4370468f819e3b2c03b46638096102c2de83d28c8f043ca20464586b61b64846459d8442099a292c6450192191a249c6310d9e211c3c0879f065a19ec2f24415811204040f086ec80fb169c73886a8804b01f4036806b004a124c1fe80c70176105429284bb205514960129174882b01b42038409218e47ba03ec0250926198c1fe807d082a100c20485250d1e1674036806b089e1b2481c91e08d1f01b44118eb68a4b10242ca859f00da149433481df23e519a603691ac8a4b10242cf806d235a100c1fe8525017601b400b8f152026434a292c16501ae00ec2c481b911311056036806b004a40bc035802500da01bc80e85db092501f61fe8493004a404c03689b50806) (q (ReplayFast.packedGroup 6 0x9f4159499b8c4a1b6c17b866e92fb25f42ab899a845f08bc14a537782be512209cc35902714bce36e93769b0f15649794b17962e361aa56c62720f1093e313824e8e1f033c3874fe583b23f92374c0890dd1463606b918ca893076ca7242f5881a00fc03c42e785ea0b9c06553f9809e020a9dcc5cb279a3dea99bc3570d9149ae02e83daa3bf03cca2350dd86122212869d44929b1408699b866c9e4f028c86942038d3a188c101835904ae173419a833b0d1a1a5473181391e4e4374a624f3986ca4cf2719c091012a151a6fec091012a06747b74c9b85d6190c33842038c461a74101835b04aa0bcc2e985cd05761a3434a868b193532d69dc8979996a155c662466584fe20fa27cc54b0aae25e2113c5d30b9a16c41ed420f82ca057c81042038c461a741da94e704064fe4a0385d30b9616c4113868d0cca1a2c34a8233041e1b6433786770c5212bca01864f018203146fe9419068a081c09981cf032613e2332c3550db6398ca7742278c46080c13a85d2841f542c6a9941929a63ce41138584840713fc101805d24d5080e10782030db2188c33b859f041e539c10186d90c4619dca4d84ff0cc92ece1aa820d03ad19960e7934f0b2a477a27ccd5d1ab61aac96e882f06d22eca107c27505fe373c17582fd040613fc311869d0b9a1a3434a868b0742006400b805d068a081c0e7934f019612bc2bd90da8407188c10782030b9239bc71983b50d3a19941ba800f09fe093418b86990d46354c27c91de84071a7431186650b9a1a3434a868b0b6616bc1d094ef00b2014c02e86c104f6075c1a2826704064c0606482cd2a0519961aa86db298619dc10480e92601083e13a820e8aff15fc065420fa9ce0bfc6e782fd05d6188c1da869d0b9a1a3434a868b07420174a568fc30cca083c2a08d52a95b0d146a9950d0d8252b2a04d4090aa2155c684550d841e19b42a084790975542e842932b24bd3496691854b1a49093e2d9824f0b99542605e8216aa0f075c0e981091d99541602e81409e733ce4a0c8034841f5304107866ca9b7536c6805503897619c2a7ec35903ae074c09a94fca3570d948d58eeeaa03155c60454ff8af205129dcc54b27711cee39d860698f70a641c14c55979a155c5e545498a9231ec2a68c568a9315242a98c54a9fb024401a4e33a9ae38caa7dc6c103ad51e631185cc99c7338c66753c79f2a4a3c883829f24b54e06a3c9380a3bf188c1da8541278e477aa7cc365069d2ece643945126562ecaa7bc5510aa632c2a54c1a129514c0698086c8857b0af41618616a9eb39bc72754e7a9ce38caa79c2bd051953bea618fd90cdd53b61af92dea9d7017c2e5483d808a20f2a74c2230525539e31185af1cde535a980d30103a5174622685b107661742719c6231c65539607d8152a9bf0bdc15d4c2998522cfa3bac7750635537664394a50a6e0d3aa64d4c91761536e1b08ca0a9b30d941c254d78b5e188c727861b0446531aa6ac4431c9d506626e81a129a650642a354d38a82150c22481a1044d1f1e98587c71cbd530e33b94c30cdd534613f91fca9770da4a5d54cd807601e267dcc4704fe33eaa65c6230526531c7274c29978a09fc61454c99be609fc650422589e613e411254c78c36190c14654c58b9a1a542d885b3064e04d401a54c388fe12eaa60c47d097552fe81784eb213552f636c8e630cde1e1400751ff80ce47faa5dc36f188952e6660855319d9326631b8c98a96f0d941a654b586c228f2a59c36f186d52c63c088468217042c0868698a95f02fc10b54ad831e075a8feceef06ca47f283bc5af0c4241da7cdcf9b0d5102ae10f80aaa9570d9484754a989ba150aa53c36f1765528e31086b30fa52c8611d8b20a90f00a4a4345c78b8e0c6a5b2cb610a9a2d92a50c5a91f0d527e2a68bf8a93703a46e7549987620fdaa4bc5a90c09278e863825f06be278aa45c4b10ce151ee11d8ffea72b0da41c14cd38992131c6694c03879a51ea5f9cbf30aae300a9c2d3852729521e00c814110c152064239200a7632eb411d8c2c9b170da4a40467f84764c3ca2a83070eb614ac33f4d7b8aae35d26abcd570aae362a6a2cd7b0aae35126aecd5d276152166ae8d90a9071d6436654818c5a0b5c99e547f8abe4ddaa3ed0e50d9d4e961b4928d2401356e6ad854b2749356e6ad8d8ea8f70f2c688532784764c9a772c14f1fa61d663ac84ee8dfb1bf4a3449d193a23b92a3cc5510aa6350aa3bc3070f4551aea358d92a88b1544a2254758e2a1292a00c5f5280151ce2388436a8e30bfc25a8670a7cb4f94065546f879a0f2c687546d8f8e0c72a35c5571abd20567ac8814a8cb0da4316933ca8c7320c38f85709bbf18dc3158ddea8c30c1c093831ca8bb15446d4545983260742413c05b104d515e0fc8a92a8ab3f4c99c930aa127424ca26c5a90c0d512e1838e6b847639aa9a0d34128933a7c18e42b580e20ad2a22c5531a75510e2f68e86a87707440e9943980aa050296ed2dd0d5550de0898156a86b095c2e7425f8c5a3b8209cc13904be0c9a0eac05903a9141e2af8506a85b18b4900542985ae19729c0d3811b35509616a8c829ac7155c6b1541f8c621972a0ec12714c1506e2ab8c069b3315442a98be897df2ffc2ab8bee9acb35942a885531a8135966cc85571ac950662418448a82f18b41f354138aa6) (ReplayFast.packedGroup 6 0xcf40f9802904f20d041c4804f003202e4041808f0122073ca368e8d0d8e21821c4c09304f2023c13b82b1068209cc00c80b90106143c1088f83003200a409d9441071222bc44a889110b622a411d814f22450e260478091227a176c0d741f38172023c0148019012602440c88083068209e413b833d0a2a10a421382b128da013c0e78f8311a6417c830898b1272260444f886f11da19640f9838891a7023c04881cf012a45848c185bd11a642f2830c08f1dc6417e047809322c645cc85f955d230940d60478093206a0bcc158503581262374aa6827f24b5116622c89318bb6030401582670126024482f903506f641841418349120e0da4498505381820dea7f8cff120a60a7c8384459818200ac22c83410686099c83285d9213a00a4a20902706561e1483f4459811e3fdc04a90952b66422c22c8992ab6700b400c83e0ab6300b400c84b107c210aaad7d09d0bb24192ad6c03300620c5a73ac6251ce92b26ad68ac90aa22b12ad6c5550ab2319aab2c5f92ac90b9e1ad82e6ab5756ac2a7854b158956ae563855918c956a62a9855b159122ee04980951175569e15c80e726f954c61ab8251056551f62fb953086170d94a3e94d8823f0c2c08f831cab4b053c1b483832aa21e5aa90c3652a425362ad0ce312b423f529a1d343180d55ce34d869f185a55cc6d5558b880e1034ac555a38d7a1b0c33b558bab163f02ad0c4071f81567e34e869f27cb17ac2f78c22a6870f345fb46df81b603647c043819d3e0e0226bd343261511e633d831a85cf0b9c9f243d188f212f200ac3ab0dbe00543ce84d70a9a0f429bad3750b7d56761ec8fb0ab37156c52d559987660f82ac5cfb100be562aacbc3d91f4956562d3935a83ab1a7436283b31fae0f8429f81d4ab27036c17a55919636152c587558f8d3a0f62ac6cc8728a11f7e02987deab171a743ef558987b23872ac3cd1b0bea347aac2c69d0d3655f2ac1c5ef151d56065878127157555fe08c86c50d3e21847c1557d9b4217a46d5557ba88255e60178266aa4f321ca9355778bde1a74abac5eb1b3d55ce0938a9a8877038421d4351861209fc1a852e586c24b5c1c1827d25c955c627b865ea91b0364a46556f8d4a149aab6c2550c4e1732ab5c6230cd9020613d80810689072e34e81cb0c4e373a80cc1e103b24062ab4c0d9043a00f414c82db239208fa3dcc37f0f715276a4e948c91bf1ad436447598eb21b4207dc0fb03b6237aab2ceeb2641558e1b7830d0699192e245864a821b04240868542898717a4261556181260b248ef555f8d8a0742aaec29d08b20f52aadc0cf00f555661648294aaaf11ec1fc4793a5ae0d843c95555879216faaa8c7810f360cbc33e84f0a1cb439440c41af835e42ea89ed13d216106be8a981af228944f689e81af2295553e1b78f1eaa9b276446e823b1205234e45788d3053a3d6a389c7210e25552e156949a8c970b3c325554983fe1c743b555478202054aaa2c1010335550e1aa81d2a32f465c275918ea93b527416d517ba01245ec204917eaa8303d425e53e788f24f9a894c42d0a81083e894820f200d0be610e829905f10ede0198031062e0edaa9fc08b05324d92a9ec053084e020aa9dc35b0c4248f2a95c10f02ad013e0278140a8db03ac10b53b589020ee40d4511f8c3e54aa871c06500ce0cc22d0c65b0b42525a1f6c62507d92dce1d186c70ced2dbe9da86e709a25392461c12721c50f565b78b7907aa17bc5bb43d596de2de41ea946c8df3036488f807a87ab0f545998b6f16f21be44618b730c46174c119953b0d55230e5b785eb16f11be65b78b7916d60f044618b6d07aa2ccc37c8a090aa2145c5b846f9898e049c27286f90d5554ee41787731dde2d12461c8c316de2de4a36c5f316c14d0623284a6918714244614b6f96de2db42858b7107aa2ccc1a1834114122d441838b7b06d24d040938b6a96df0f545998b6b068628240938b7b060e0d0c1a08a0916a2053ca368e5e91872dc4460c55116d50f561ea833d16f10f5646088c30bd617cc2f78b7316c22ddc12b862310fe4bdc9e683d707aa3dec5b5854b0ab22dbca0c8aa2aa730da496e4f239e461b42a9bc483088d4e662b8819b27321f8aa9ac6310bde3edaa98c49b07921e4632d87910b7d4ae695c86410c29110e2218540960f07aca984af795ee155c583553385fa1b6c33b866f0b9a174c23f85af0c9e3f64166827b067e014c2128082a82b423ca0a8ff4aa6303842349364a89316a439e875128921702a97c35305ee1b6c1d15175a2ea1812a96c55119913d067a086d0886b038421a54e180c653821cbc093058a032a148c46d075a0fc2118c291051a08c430a438d872e0e3436454c1885203bc2ca94c0a25305940b19128aa5716bc30b5521aa421e52a92d525265554a606c807a80f31c1403c54699e8251a2a93c3612a355496119827a9f7f0c347df552386be4d32a90cc872a35547e3528520aa3b154c44e4885860e2212a8dc309069d50c641b91ca8c1b031c062860d0c9142362f0908c83f7035c0fd943100f154660c99450aa2f100c95d551592fa25c62a8855312e1544e2a8897caa23057c1c2550f82c2057c826550d86121c32a85c2572375374e01e8f111ba5540e06d80df02d553be7758e86a9a7139c2904ebd9d7a01eaa61c30d06c20cb2a24d44d0466))) (q (ReplayFast.packedGroup 6 0x45ea279c55117a2410c61e43178b06030c065422b8daa193c30e9303005a16543598643045613cc812422b8d3608ac13342138b2a03cc0c78212838f03bc9fc419d8c3a1b5432781890d660c8c09f81c7005a165428f84f308fa1a6c448801d00360c5c0ce86989123187436a864f03121acc191813f038e00b42ca847d0d360504085819d833a183c9a584ba8c9f00b42ca864e90c331c41b08cd08d9b31e41b08cd88d4307c49d2464f8d42371a016c64f0c3a1b5433686410c5219dc99f813d005a26f4430850b0a32223c44b855f0d9a21144488a5114aa131c2d394a5061a28aa44bcd150aae3412448c55f112225749944891898e053ca41488f9a4622062ab8d1290c7349c2a98d1290c3193ca0442ff94a2152c529402d805a0bfa327c13d0c3a1b54327802d261a1b5430e93588c9f3a9c327886112ee1ebc95d840321451ebe20383ff2121193e327813d0c3a1b543368641267e19dc430909b0f5e4ca4016c019005a22ec1ef48618c3a1b54409c2790ced193e30e86d50cee09e430e86d50cee193c84b840b211609d443f83d885ff187436a8677027a0bfc98647339cde0f62327c7af07b21b5430e86770a8b09d443f413d804a40e42ab89548123099c13d4085810a04f42a28359026e2182042c09102321ccc327934901091cce48885571219193e479855711d90246048864f1e6226742a989748c9f04f410385448123023c048864e8cff0b5c3c9413d827a0082332c6ab265e4b5a010c08f01220084327c1cf0a8b3d944534459803200ac22c413d827a13e627c89990a9a25d209ecf6f0b3204f228dd0e51fa504f605c8283042d0086010808f005a00a400c802b027a53f40a0445985e60982042c459010a22e2061c6b5018637f2042c51b08b2021405c854500320d04061802d07e6144c10b808f0122073c01491128a8b146c061802d010a0fcc22c809501223cd458b451b86820cf428d84590172023c01480190122085c0a081cf1b0e22b2287c29d0536457222cc085018600b422c850b0a2a0fca22cc9930aae26aa0d9c2f30cdd021604281b3067a24ba0d9c085050606cc19e894e836703040158267010a3d540d9809106fa0dcc19e836111020cec447854508b2143c4f54545810a0cec0d980730172023c0488257064a27642f485ed13ce25acad88217039e3d2445a4215807217f4aad81438e661c22042c1b3010a218c4a7821513ce240c060892f06e60d842a2864f05a60e0c0a195270f29193e1b08903060e024432781432421193e047809305ae23741588233273a06c43ba454583660214431894f125e0d840608373042a279c327815d1206030c05c808f116a151433282d70cb22374347911106b63ca425f4665811e024c947883b22163e7c3474545818202e4181835b1e52359210ac1b3010a240c431894f01820064015821505e624bc1b983610a8a188c30e8261206a277a2a2c2f311ba0b4c04a80930a8a2704332827f13be22ec30d89d90b4a19fc4f5466585a61e4a2a2c095012602442a386930c36277c1c0c27f0f25050e1b08903011e00a400c81ab1356050c0948f1d07024cd210ac1b3010a199443186c70d8219dc3638903129e030404a808f005200640498091125e0dcc1b0881305620d6c11988b5273a06544e085451356050c10a81291e3a4542409c3611206025400c809311ba224411988132616277c3b8827f27364b5a332c1b3010a218c4a7890301820064015889511ba24bc1b98361112208cc130930b11761dc44ef939b0cc9225604780931ebd218e32781b3010a22c47b9464f836602141418344810b00a41a1864f0682030405c801906e6218c09d82111f0602540478085012242ac8a39143228a44e4067803903ba102423694e090c700a41a1808f003202444314881a426176c903464f8686023c01480190122193c431c8630282073a431c34110c5219e18490d290c700b400c80b9042e025404893cb0b3214542a283db10b613e44ae485b88121eba327c341017208447c18019005204ec04780910c9e06bc204885b10ce145443b85511101216e1a0840910b624d428a89410aa2251242dc0c1005607c42ed82672295193e00c802902760d0444b80c1005251041b9864f0692216a327c0931eb64534327912690b7023c7a491512256193e0b1885a8a1f17642ed830b02c6475222cc063012a023c0428093012249d490390ff24f646f493c9255043a033c01c810108120eb475e41f38bb642720d9c1f304f211620d7c1b3035d07ce82981f287133fc41c48fed05323fca1c4c29b053a41520f9c1f30712116222dc6230cdd116606081f31176030c327802b04ce24c4ad743898712116c287886306ca116413b8891811e024c9e34459817200a400c833d08b223140c888910106013c363851510c24bc2431c86308b22382431c36111762794047809304fe4b5c883928f0f160a7c180925b2616095c482450f88b2116c45e88910c4624b416b8f550172023c00c8093068609dc041850f10c624540a791b5238e0a74868445b8506241c14188bb1296116445f827f1272116c1b7895088b702540478093220e116c9494891817200641a182770106109c2e94459811e024c47141f388b207cc13c905307130a0c4a78891011e024c13b838891230d84497438985624f1c46e41f38686) (q (ReplayFast.packedGroup 6 0x11d43ed87b70de206ac281837d06fe05e48564503944e2704861426d821e42ac0558af721620b2c85b82c521660d2485b8999215a0dfc51382f904da42ba014c0ab019202f408790ab004600a40f281e3218242dc46b82cb218a42c445f819f9006430a055c0ab022f0dec85b40abaaf242c4033810f2156022407c802f03c6045c55e876b272202ac231848909161214a7190bb218242f405985391fa20eb41a48577087902ae014802301961dac9c88117157a043c85581e32af242c4089811101f200c401786d30a0a02ac85e8b41052a4c54859852912e902ae01881170a0a2c8c85d8abd021e42ac04481e32af242c40338111022600a401180cb0da6538c059876b272203e401783ad01560a5485983490a6a067a055c0671c7638e42ff843d0a52140c34c86110155140e28185868a0b045c55e810f215602240f195792162019c0188111022600a401180cb0da6538c059876b272203e40178e3b1c72430439490bd0a723f441a490b3052a18442ff8699087a0eb485d850513551ca685587291683019c2ff8613015702ac85946d39c7638e45a090c108e611bc85d90bd0c1f26ac30786d2968338ec71c8b232176119c85f8b4108da42f25a0c64d096e3f0c34c85030b092c8e28089aa8ed7045c55e810f2156078cabc90b100ce02240188c83164643043b5846708ca42ec85e850127691dae0188117021e42ac0f180892af242c40338abd190600a4011846301962c8c860876b217e3b6c4f090ad216a0dfc17086510c992c8e2348473217625047ee4abd804600a40668a03019611fc85f4117aaf242c40118029218a045c0668a03019642fc23d88be8aef17fc14a90b2822f431408790ab03c655e485880670112045c641871f157a22fc273810f2156140486085770a5214e497d90bc95ef17648614abd8302056208bc111021e11dc23a8471218242ec85e811727692a962738e1321752a7e13790b08c1f12143078f0e928b077c4a2479d88d611d423890bf217642f404a87b08cc711ac9f843a5933242b406e848903b6019c21083f51cfa3a9c1d283b1217a430485c8f0b1dc61e7433190c2951710448614a71803e020a501c0db01be280a519c3ff124928ae20e8e7c93db10444f64a2781ba0364501d0ad13323f9a4f6c46929c127ae27e852293cf11d423b846b08e242ec86090bf217a1074ab849e584de42d24efcfe7216e0dfc06b826b215e527414c89d98b0242ca4e0c65505c1200e038808501960b2c40190b0935712240d4499d891219224ccc2731326245485d84211d6a007c7ee4915922a42c24c9d0c51317430c4c0c5d92161200e04285db0bb242ec40190c492eb0d240cf496ba162257619590b692ab13dc8604951871e1e124a7c15d02c6510485447eb85321faca4e415b89ce13ac0ad491183d207940ef90a9215642b470289111fcd251623492fe9283107485f493984d642ba49ac1dd0f1124c6233892f88ca42ec9da90bc925b101486149158bb6430a488c8ed00d242d4070803d00f61bfc9c7891121621784862848b090a430485e8f0b052207a40f284e721523aac855491191da42d4070803d00f61bfc9c78435218a122c24290c1217a0a4427590a902f655ea486c03d120d056e0ad90a8920f036c03d490584f242d2481c5d7218523b620383ff1fce180c85c48e385320b72470cf51216510d62f090b104d642d4203865708ce0384857803d00f61c2439584350aa612a2469c8d3215a055408790ab03c64dac85b48d383b242ac462c1810c8d22fe2f090ba917b395ca8d434b86960dfc0ee954891730d6c05181d6916b153c6aa48b18c4a0bcca9848af93ee152c4fc48ad99920d9463448a999ea0d8464a48a786d20dbc61f489f913e2d041b78b5e913f0da41b08b4e912352d452647f1a976536a3f6c36f18791f46752829d1c791f3e06b942a8eab1d5414e829921a11d56865829b23691c560ce8a7a8da7141434c464f8c9e1b4c5528127153d1b4e09181251669193e50589ed0252280a071c0db01c60c5a2c9c0dd1001147e0d2875489f73f8c7e085e11e9d13ce02f83e088b301641aec69d2b310c5e228934082e31a7400e81708457116415c4225844a17642ed8fc4844b3d4c2eb8f3e84271c54253401180220fc2016c69b0daa1acc30e802d0d9107d62048214833b44fc5138abc805b00b4247855f0b2a0674109822b06820d0c19e851f09f613dc1ae8225062e164c0fa8a73199207e4279459394e2331c5ff83691fa60c1c7a08845109a1dcc3b68583868e0e120fac1f51486160c2f68ca48b07160c2c9924b245a1fb42f08e8e8b070dd4a59917f02be47620fac4f303f207d450e89f728aa0d6c11d8a0a89e7164c3f692d91fa50c5e6918cd11b4629ec6cd81f90bda164c8d6922d0fe20cac3e8422586ba00b42ca8343067a089418b435d90fe0954a734317862e15442ac8c211a4e0d7459187cf06b64f221aeca8b024e308218bc5511bb1089601694c1005a165423e813d044a03d41758316844b1b5401685950686147c27b833d068208ac109819d0abe1874359869b0cde09ec314864306f6089411986b309e6064c1ae835b055a160c2a88c3d2a9e2bda2c1c5831e3e154457b458386ca2b221aec6b306ba073caa589bd1e2913ce279855106d21b4c4228c8728a228cc6268bbd024e) (ReplayFast.packedGroup 6 0x54c854815b02c642b41c881a882b7043c0a990a9018203340558fe703ce0df40ad870507221c7485681db0f9e1554100415b818203340558fe700ee067c001815a83cf043c0d4c3770181067e06081532152076c8568edb03d2430406680ab1fce0bd4a4890b911da2bd485d415b82b642d40a990a90182033405f80ab1fce018c3c491ff0dfe139ca4883fd07d60fe485d415b821e0e3c002808b11c100160a990a9018203c485681db01ea42fc06680bf01563f9c0318789272e1bfc002803f29223aec85c84071549043e0a990a9216e043c4f28153215242dc08780ab1fce056c0bec03d1271056e0a990a9216e079c0558fe700c60304066817d0f121bfc0149397129e42b40ad8eda82fb42dc0a990a902fa42bc195826b216105f616980ab046609ec04589d882b702ac7f380c1019a2a2c03d415380523d32060c153217603040ad848706d643020adc153217603040ad90a903ce067c85b411387620fca060c17d217e044c0a990bb00e209b406090b101563f9c5138029043e42cc0d490b9007e1034a70808d217a39f49da84811d8642dc19590a90a2251020d4c21f2166024c0898153217601c413680ab1fce289c03183b105124fc404690bd0902032c16481a88513054c85d839707ea0e5c0a990bb07ee02ac7f3806304da289c0a990bb090242f424390c11e161d940be90bf0912431432b82e106fa087c85984e705123d4485b428984da289c0558fe700c6044c0a990bb090242f404694e30e5a121c8608f0b0eca05f485f8489218a195c170837d0d961cc42ba90ad0b12063ca57421f82fa42fc0898153217609b406090b101563f9c51380630116087c78c93f10ec21c9ca17836321720ec41cb8e7d1fba0fd485e90c50192180432b843b051218fc1be836506e642da1cbc0ab1fce05f485f942f06c642e40a9841921750d8e01f840d120d05f60898153217601c413680ab1fce289c031847b0352430c04280cb059242cc045817d27e250bc70692f5217105f60d48153217601c423d90c3010a032c167817c835306a486142c583b642b20d4d0c5018226020bed0b708f6079c0f581dd2152430485685010b3616120bcca2b2175044e0ad90a902a642ec03889e7218a05e4860846908de42fc85e8113276d05e64f390c502a642ec27b8179217e1074781417982a624ba0adc153217600a46154153922a030613682d301563f9c0ad82cd218a05e485f80c1086a42ea060c0c102b60b34862826d02f242fc16590b7058a42cc51380ab1fce430c20881a9215e39f40a940c182b60b34862826d02f242fc32b846b058a42cc04582cb216e03040378a2701563f9c1fe81a9215e088448190bb218605f4071c0e3218105f60558fe700c600a40f589ed0f1200dc3de817c8353022c031803d0532087403d86ff0e0e50cc3788eb3263a238c16d83630c5e1e220bcc15b058a42cc16690c504da289c0558fe72186195413590af1002238c2ff86010ed242f4a1793e71c1a42e20a9c22104da02ac7f3815b059a431406480c100de00a485e81531c1a42e402f80350762175c85d415b82b606a485d415b82b642fc037847b02f2032a0d4c15b217e01bc8618085019611fc2eb90c482b701bc13682d32186021406581a92176175c0ad826686d7234c0f490a884db09b485a4317880e241a136c26d21850afe5508906856b090c390870684db2a7c04285d90bb6431485d82c3056905f601a83b1077242e485e840b062d02ae482817d218a2bdc055417da1860214035826d217e03bc15f847b019600a416682cf216242dc195817d21510afe13690bf217603bc861808500d6176c2eb90b1218a0b34a23426d8156430c014826d2152176c7f090ba84db430c13685db217509b686185d904ee43141d290ae82b70b4c8628485217a122c860892d075a02340348a0308c600a411090af04da4fc49f7815b07e109b60648910835342d432c8a270912120486290bd04ce088411490af1da642ca071caf5151613dc85c93b5007e42f4861826f216a1964071419782f6055a0a9c06f072e42cc38386f10dfe1dec03180850196559c16682cb216a431485b8a270caa11c470b89c106d63b1a08bc11702f2054c16189e082f302148614117822601bc08b90b082a742b485a8153216205e47f3816313bd05e6089837a82a7044c08bc32b022d044e16682cf12d50446241853f088d01e61958951216d00a601490a9022242c419590b706f601e48628111216200a485482cf12b901e608890b100f222fa088c0792176044448190c4822300bc7f440ab84e642c203cc03101560fd403c8940821f0cac8584079806202ac0d48955140600c405583f5005242a40f4846900f210847f34079806202ac1fa83fd0352139c01490a901f2043c0a98ebb2632000c03c410f806202ac1fa83fd005242a40b18419215a42e401f810f21620cac57b90b7032e4312087c5812166022ca7040ab805e03242448267132500a607c80311c7638e40878111022642ac04480ab005205e486282c3059e0b2416690b5216e42cc8588a270692019c13690bb1646430430790bd1fa211bc9c5426d815605e486282cd122905e60558179216a0afc4c5417982f242ec05580c9006213f40d4417995ee42c41368fe700c6043c85580ab059642dc16290b3144e00a405e808901f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19bc1ad86c10d8e095483c83e3049e23b23c3c3610f0e2ffa559c369189d1ee61b28e3e85eb0bd43dc835b162d287e12a82f3281a19bc127887f07c623b670888ec8e2b348c2ac8aee84bb09742e5419d833a1c545888123181127fe53c855913fd27162a58b1a84bb390c12e85d285eb143417a48af938a22a61b0836f15c50dae1b58a6f0252287a433c3fd00f50bd63dc835b06ae142c56a82f510ce2accac888af2b561aac417877305be2e9c454852f06d5219e17a8ad50a160d5c3dc835b10ce4fec0f88b0116b2152c5dd4b5983e2153c4c08c189603301c4c08bb890cf2c040f8812310ce56aa580cb01159204a45ac8ba7032a29ba580c55914f24d2451742f58f720bd42ac854f1b212b1e2a78d8e85eb1ee41ad835705ea2ace559854b155d0bd61ab850b06b61ee417a89f9a7762c1217ac54b163627e456382f526912b5628587b906a60d5c1ad8b0115b2152c56a4b018ab2290c5e68c3721ba333a570cccf0ab22b8257fcb110aae2c023dccbfd0f7214341ab835306892b265649581024a048c6034ac994f227fc0948a248f7b0d845e347b9984234143dc835306b62b6a3dcc7b906b60d5c9df47b986b61ef42aa87b88f7b13643de85430abe22a41ad95a918ad1ee62a987b915851ef61ad8bfd0f7a2bfa55acb2d0ab236ba3dec35b06ae0d4c0c98c2115922b6c3de8ba7156934165fe835b15fd30861ad93c097ff0d84a2d4bfd8a160d6c97c4bbda2b2543c8d64ba79c462bd25accb59158a049c4f74b598252048c5174b41a8a236dc3684b238b02099c166911e835b06b4a6c4af784aa5032454c3652699229e45388a895eb0d94a8d4abd8a5e3bd2552c36f0da12a860fc89808f5f10143d74a9f8c4654ca545c61d2571277e01789de94670d547934a2b88da40b2486c4111219161e34285869453119c5194a278d6654ea501d5772b090fb617b83ec928700e4aad460d928618324ecc62513b127b62148186937b187c4de49e786b253124f2c61d298d1056032841493bf006ca0c49d986a6537a4e0c62725b526ae30a861b091239c24ccc0e5247d264e0f095469317034c757809a8b0f1a2c34a868d0b0d105e1d88416930353644bacb590d5525ae1b0894e92bb1e0419643b9829e0ee247ec69d11f925561b7830d28d125461ad8e74929f0c3499949418a32055a49cc11928b124461ff891092635014a8347558c621d52497c69d224124b63ab9430924718943e94915849a1132488c5a70bda178a482c62706a60bbc94249038c6218dc6f748ff9bea18ac6f948edaab20ac2470c5210962148a469c62504aa21fca7892da917f186c30a88b9859219323aac8150cb50b1631882c48e5b1cb43aa90ce912303c410b485d829e0cc202ec05d09fe0502401cb630aae2d82400c2cb04cd1fae99d832c8fb70dbc5a645c1861a529223cc23b0fea1dcc23c85c08f9f169442e86168f7b0d94355934d107216343de47b986ca1ee49a647bd8eda53623dcc55f0b1a05140c9952085db0bb436d80e28f6f51bc68f83c91a7d1e7e24589170b0a3f3a3cec1db03f91e46091812715a91dee36a81b28b8f0c242e3476b8bd64dc21efc05d24820f7a396c0970eaa46cc14f91c68e5336d41f9472797c21c465ec83cd17b502b607280ac8da74014803829920011a6662681f9186518fe1b0836f195d0c5e18b84672275183e0e9805503a1180613f8c128b37181c7ae834c8b0f36d41fb45858db214d22bbc61d0c420c0a03cc0790be617c42f68de8838f17d496f4187830e071a226ce430b9d0efe1df844c8aeb189412992048a6b1acc73f4511a7724f347218f7b280d141698593392401140e36d862505ee19da240c643124511c62e785d30d2a1b1c193443b879a16fa21bc1f11c7d10d61ad81d087731ab40b38737106d0e962ab8d06872f155c68b438d871a04940938ab8871b2c340918c0486d70bd4582812317f90bd6092812715650336066910d21fa0a6488442c58bd2169c3c8428983260d242a3842d277909b61ab8315026a39a2114c69f266d087e31585f10cb50806355958d105d079e06e9362825b558ca288285025a066a0d4c36f061a053c79d41a3a8a20dbc0c98e532699067e13f956282fb1aac1b4883925ba1db43149311070505e618388fe82b7006c09a87f682a703a4053411788d207ac3c4410f86aa391a07bc89106d20dbc51440f583721ee2071c3550745002623480d508aa14e40cd8745272202cc388843700120272066c0cd25220a7493040cd853e0a6c92e40c1a806007c95b40ab81be2e9a03cc79f0bd617a469840298a4a1934242861a800b030400280cd217600a476d893108d22552014c005015601e406080f7005242f406681788053054c85480ab08e211bc0144079800a054c85480c1017a03d43ce90bf218a038c03c90b081c7033485d80ab1fce11a407140cd82a642a406080ab08ce11d423990bf1db600a686281172181001608781532152030405e80ab1fce00140b1937f215900160a990a902fa0b14060817d02a642a40f090ab021e056c858819f000a42d406680bd01563f9c01481a321661fac49c41a3834608247a8417d821e056c858819f018203340558fe700c605f49cb419f818202f40148e3b1c72022c04490b3215608a40d186b72056188445c838d06e5056e08780ab1fce) (ReplayFast.packedGroup 6 0x18419c85090b1221ac012893700e201bc035800903da057c0f7816320ca009c2af84eb21b626544d9892d010d009e035806f000600240b1813d02be400c7d5906924da24dc0fb81ed00c2141c2c48561018e02ec013906b0b2e1b2403690670892111c310853f171d01b6037807100d64194012806d094a1f049f7814f052105362f78e6880db02ec037806b004e005c228845520c63b047f74009800601842838589027a00942b0806f0046002404481cb02c201b4914914b24563bc406d8fab0f76165c3649219007a241c37f8709271e1cac254839f244e0a440a681be873f031c06280bb00de009c3068449245e15dc32b9220837f0234a70406d8b1206ac063806f004e1664944916b037e0724905910303c2040401c8943101e1bfc22a809f00da4a1a0e5c06f00d640f42cc906a8113000c19c8509126e21ac27586ab105a1df4a618912810f152c2b887e527de24941f884cb09c900260d580c700e201bc03580272502419491281610b32459c94181bf039207a490491010202250c00486ff24fe027c036c4470a52066a030c07100de01ac030806d08ce11a4832928302c61664912406d80e201bc03590692502058c23992290b324a22030c13d00e201bc9e5859500c2058c912847324550186038806f00d641ac2399064800724dc038806f00da000c8df806103f225f4043847308ce470c2ca91c0810f01bc036806b00064074012893700c207dc09e8023067207e44be8165224a1eec8d8803d00f61c24395886b010e470425485ef2389021e037806d096247142f7898680c321ac49b86ab10721db441b873700de01b40358003203a01c48df8507035604f401280bb00c2005c8d08167042e4f2c2cc803b0b1247048e1890701b6119c37f87010e12508439584a90fd2026c86687cd1332466a001c07100da01ac00190270bb640ba001c339126e072c0fc897d03de07dc435813d00e201b401181650006022401e8087225e1eec8db40878a12021a044c33912fa21ac012807b0e021c64044886b027a01c40368023002e17ac2ed912f02820c643dd91b704360912044c50900e201b48f4808788e60fbc84689b680070094038806d0006022404390d50bb64362043c08729c1022609e806d004600f401c80050f76432a001c86b0d5620bc38187f50112177c2ed839f000600f401f85c310d61a9409e802500da018449383452a16268426384e4873f0ce44be80890bc2142443589370d5620b43ea802500f61bfc3f094e110a621542a584c72a7215cc27740898a0e04f4012807100da008c89787bb038a46dc8cf803d011253820e5c86b126e1aac41c876d106e1cdc28381ab027a009405d807100da018400b816702d600ec0e591a7042e4f2c2cc858923ca479c06d8469120e1bfc380870928421cac25487e9013643543e68999233d072e43589370d5620dc39b816702d600ec41c876d0a0e06ac19c813d004a158405d807100da01ac01380170bb619a410b93cb073e16248f7842b01b6119c48387010e12508439583e10952072c3f4809b21b121ae4b883388a0f0ce4283850912fa155419c85070a1254744be45078a0e21ac4514507827a141c2ac88728a0f02ec09e8211126e01c4037806d03e215644ca814f2342469c2ed91ac867304f4012893710ca0ce419e89690a0e226c0f88edd06c22422283c339067a0d644af802512d204f42b085270db223f4283896492bf009419c833d12d224dc355882d25b2259c901896c86730ce409e83448673421409e8865004a01c40368023002e1abc81c8141060e518409387710efa152c4b08963029e257c28584d90671258e038806d12c60cc2753c30706d248044228847274a1dcc3c08347065d25c64b8897d0a2a269a747c1f11db939fe0a791d89ce345540b09048934b095c43f4987930e269263dc36118f64b5a283c5070f4139be1ad82b29cd318ac77049878aae261a729c62725c922761ad8627247921ae2ab889c90b321ac2ad8858827b545428b813c9c8f035c06c9216935b077c0fe49a7934e155c4c749838db208a24acc32b1db9141e4c189ad12b10ce62838338845318941144e438b4e504249ec62b0cb516fe2d385e90b7d24de49e8557126d1f7613e88b08f5f1ebc851951725891ebe3ee87af213538ee2a98c488c5f07aca3144958c5e125432d4d178c56345c32d42218b6608842e64e398e4e30041e38bf09c4f1b6c996866e9c2f18947464cc5899e3312702c4dd1c09384610384349c0b136c01a4dfd8ab634fa6e3c46b0cae12a26dbd2532496178491646078d5220bc4048ee10532181a17cc62b25c2304ca778ee1106a0be437b80e10cb5115e3fa88091f16115c7bf4d9b896e19ca6c8d4bf214916de31085b70516185a6c7c5810c2d355603d894300760012698cddf1bb5349e0498eb68f9b02243e648af81124e32454c8af11522b4268bc4510c09304e8e58e27182534560ef81e92359341609981ce9843053c5584ba7974e4bba511d0f5251527f61c689fd0252288a5fec55b1a852e9e2ac93788a1f143c0024b599bea17a46f64b1b975a17a45d149038076035c0b280768117022c9f848ff920623fa58bc0d7019e43ca580ca2b291e0a4212ec62704ba093c7bd4aefa51a423a56ac5ed0b4e5552476c6c10d8e23b23f5c7eb070923b6179825510fe)) (q (ReplayFast.packedGroup 6 0x309c46bcda3152601b464a48b38ab24c5a451ceef1d3e3cb244dc5571ad1224e2ab8a629117155c65c48818aae35b221fc57b0a824bcc21f8441256d21cea22946a90d748049d9939490cb18a4a764859a66a2fca07dc15f01f50e961198504840304f41a741cd990e06c4a2d413d81760186a048061027a0e940e6833f10b20dbc186858903563a6c35592dd1e76157c417847703d24bcc64388e109ce0cd44328a511a062f6c0a482012a352196355882f190e0dbc42f806d110e4cc441f8233140e09f41f6485f8aae2f6242ccd1b067e2954036833517c10e96691833f14b20cd40bc8be6840315349cc40618c7e223c0e68061040232ac74d86ab0dfa157c2b1882f194e32a46438fbf028908060d58201074a3462100c1ab061a1aac74d953913023cec100882f08ee077c55081a90292321c2a5939929f10e96550820080c3073409e863f111e0ce40308337888e3292030c06103560d140ae8201861a1aac74d953913023cec417883908ee321c3b694f9066e3cb2030c6d90b120c340d5844304020e9451f8ca503521aac74d92dd1e76018441784770292152c643939928b50e962c483a512b6255c68e8a510b5206a418686ab1d3654e44c08061105e11dc0fb94dd28c508061ac820090af155c52743a5861a1aac74d8981105e157c0f68c8721b653e4470819329fe0e92100c207026e07440c982008dd309fc84944bf829e15a47a0433781ba1ba218bc6dd041a038a09ec34f0176073419b81ab027a348c68d8d1f2b0e2f6c1b786a9289e3ffc9ec94231f6e3bd441781e50a5e08dc07e862d190e04b209ec1cd062e04f4694888106de1aa477a882f0abe321ca2881930a8613142d385c0866f0cdc1a7c34f1a4102ee05d84be866f01e40e6813d10ae223c354882d25b220bc643836f28a21b440c9855f028a0cdc29148578c7e0e7c8c0888e90ab21147414853807a1d2231fc8530c7e30ca429c36115650f861b083e08fd33d141a641bf837e1fa240fc27f28991fbe4f4896a8fd32ba42a68ae48fcb1f942ad85551a111f96575855315c91f86560855b18910bc617282f1019507ee0b181db007e07ea3e5c11525e51efe9a795428ef738ec626474397be154c5ec40ed81da020a397d5ad0e511c6e09489f28007000c693425d8006097238cc003135519a600187be889b000c22642ed80060bb2240c0030901183600193b68bf7000c3f742e780060b9a2e1c003103d165e00195608aff000c8ef4511800614422bbc0030afd15ce00189e68ac3000c7bd455d8006387a29fc00311ad141e00189e08197000c06544b3800612ca01ac003006912fe573855b1a0504a60948125143112a61e68a4e874b152c1d244478aae328a05dc5590175110e34f83590a690fc60f881230f950f8613f859a87a7465c89a439f810e347a1cbc4df0b810dce1868bff06c23cec7f28385020206c40cd809f0ab90d3e2ab8d108673346c18bc5571a150abe1b0883a848b18943bd41cd9892155c62541cb8b4e4dd20dfc55b0a9e341a09ec13d1a0e152c681413d8a9a0e5a05dc55715c9022615e80e70605021e2ab8d0e80e334846018d2a80df000c7028443006901ae31086c8804b000c48a40238db24bf200bc5fb2339000e00b83410005005e0018017027a008c012833502810096001806b06aa009417780bb002e4fcc001806b041a5452035c13d10b201ac044806f112605e4451406f910a1564477406b802e008c09e8089027602ec012800305de029c44588db1166240409180050132263a012c13d134e000c035806f04f600940448087037e1b742cf85090d5620b43be81cb11de26544398307110a4ccc03888a28397005c0448023028208cc00180bb039a2ecc9d482af03950736355882f0ee63e9c2ac83211125072e01286ab105e1fd404384b100060224119856106aa1cbc34e932b11f2567c74341bf846625f42a8932b11dd031e2bc8d5c810f022404340c58db60f8a044c3350005021e4d380250006021c355882d0faa0cfc42f88ef2a26000c36e850911de23d42638559029e224ca3f84ee810f269c037806b2a4901c61af80e2804b497c001802520720cfc19a886511ce049c9a4890880db049c9a44061829607ac79d402782c6057c6fd401383262ffa004c62b2851000e001813d10ad000e19c95150a120184004850710d624dc355882f004e000c0af89950a960ca4195814902c607bc0fb88390eda321c0d5813d004a0314038806b0046244c1b992d7069e402483f838303361eec2f085df0bb61cfc3a19057294a4fbc37888e30996004c9344061829e000a013c009000621ac4ac89368027119c1f84009800621ac352813d004a24dc05d807100de01ac004897d042e07e4912903d02c2452c01392290026488c01f83a729a60c5a009c13d0176085c037806b207a01c4912886b0d4a00940119505245a14843dd831909ce486401e890d062e1c042f580130e320912013c13d0176085c037806b207a01c4912897d10d60ce40128423245a488c01f83a7004e1c0438d85eb0aa60f4a013c13d0176085c03783390846488c916806b207a3bc40128561018e250c70690eb2442073433584be8013000c4358339027a01c4037850900124f2c2ca84b1004e058c91280892455009e038806f00d64194836906b09d617bc4d940098006) (q (ReplayFast.packedGroup 6 0xd2a241c4112b15075624181d49a075284ab28be899f731ec6474ce997ea2f2c57e8bf885734a94843840325410a5615d82b905ca0a5266cc3cb0792296a27cce3309f12be61e583c918a1085e57c8b50804302e410b8020998b16a49d58cad89be1c32655d45d1bb932a616b8f2c994f0dbc4a74adf95be15646654c85998a330a626c20d17660424aa14b25860e4cca586ca8519ce25ac6424afd8c5a54e2572d4131b29269e2a88557283901862f7806082fb36a46388cd1241e2e2a030c9a700c2145c0be43158bd637aa0bec31502fa55d418a8ae495d7378c09e8dea95cb05f435288f493bb11dca3149d593ba38ac4ea431582fa0c5447c49a782fa23e2473c55115d50c56030850902fa0c544738a771b0236b40d48c6c91cf05f44d3817d02f2239a18acae5010a0184189813904ae0d641938135089a0f0408c8335062a1424030431582fa1aac417882d0e061df457e8a77199a36044b58c6c86271a5418983150ac250d2585c14f1cbd2bf62728557098e35324fcc42325e5238e2ad85ef13f122d6471855b1169233e4678cd095cb05f445949f98bd62c924b6c82312da156c2a78d36938327049b68b0a938315642ad8d3c92db208c4fc48b395ca2bf2256cb0d17e110965498369148d0f561ea896d0bea2bf21eacae50bea22ca0bec17d095a140c2128c4d06b6189417982510aea19c41c386290d5620bc41c8c870eda0f542f58c9525ca33d2256c061084a05f4179825111621604214827a884b05f4626835b00c21a9425682f30c4a095483c89c1194e1604281842504f512b60be8c4d00c20bcc1ad86250d4a12b428186710c52329c11983d52656259e2f58c26910f17ac5e944ad82fa018449384ad1952266ca7883ed0466259c4438bee995305f435280610c4a31341ad82f3194e08cc493932b17dd329e0408c598b020aca2bac35b014a15d2626c06102fa249c97c43d587aa4b72625d393275d2ace634855718b1266663489879b3a2e0c9078cc8870f0214559417d870e05f43118061010a261c25885170db2008c74690211fb20b4c24592f313321442559c2570ae5261e1c3817d0c46018404285110062261a1c3c38702fa0184626879f0bd62aca3cfc6d909620d5410692f305fa038cad1879f0ce10e1e0be8c4b00c212c465386d907aa1aac96e934d105e20e4314855f190e1db433885a305a607b41c385eb1631329e97982fd0abe548c18b4c4b98960f5435592dd105e20b4643877d0bd62c642ec86372986323a625c3351895322621486709897312c1b789678bd6259a626c5eb10e5312e35592dd105a2fbc3be92d487ab17ac453417d80c24be436c84b102fa0f8c31180230a2e3f6416980850a220bf44cc417d95fe4be41ea8061096205f456943d5866a0f542f5896c9807483c646410f8c461a740874bef9b322fba5feccd9188e253c5264be390c2155c660836118c12d7e67d8b5e97bf1a941a242ed817a02fc104837b05d92bfe57f8bd18ab22ff2569d2ed0ab2155c5694afb8ab2290a467cafb16a5233646788cd26c52bee61b819f19952be661a819f19752ab61198bd087ab15642ab83d515f22bec9938aac97a32f445ef932b155d2f7e2ad932b17d12f462ac855726562ab2030c061010f17cc5e885ef010d04f631b953880c32f7c2f9813d0d4a02140308a1f8c46095c2b994790d2a04e24f3c3570c4a22c412882f30b020aec13d833b009904f6352813d0be6287c1008bd104aa15644f38aed05a60bbc2f78d2d195a34cc31b93dc95db0d6c3138aec943f17cc50f86a517c5287e2f9813d18061b6450c8625143d300e2f987e495db0aec052822690bf217c5ed49e78bde2bb209ec5f30d4a04f46018bf313ce2cc45da827f0b562a84311830d17923994314859b06de2f9a601c5f318062f4484c84e10bde4e1c2d58d2c98072f7c35285f317c7080c09e4bdf8be602ea5e8c5ef1a3d2e763528202971f321c3b68c7a967b1aac997956292ef2fcc59e8bc3033e30ba42dc85b12ee422c205909696332d5c677819f187d2c362a68c1492cf259c6424afd9bfa2c32575cddb19d22e745508c8895d304fc0024ae58ab2155c57e4ae38ee21df49914ab399ea379c5d28c95154309fc3324a638d5620e43b6953908ee493c9ca81df03cd29661e38d68947f4cd472f815f249d222e4458cc894331a9409e4a0797a2154c5e549fb86b624ba181c0bf060527ce02b805b03ad279e2f785f317c527862ab8d76936f1b7497449b38c4e1f4a4d5ca77134f155c53348f991f215446b1403584b2093401a49a18abe44a22e7cecd2a0a173a4ccc0310db2408424589990b46277c0f692171969266610885a2932b0d64731439b8736168a4c7c55b1555261e4ef8d528c8319047eb49818db60d7c1c793d325b916e62dc810a92fb1b6417986450c4a0d6c35986b50cee4fd4a5e4971916625b698d8b0892d327ec2ac8a7292cf1544634496580364ea24b1c55f07cd18660938c268c1f183c9d49542846308c430c4961895a12d4065495f85a619ba4adc58d2699256602f93a092af4d9c9bd4937a6be3022496ccd10ab22b8a440c8811b45249e1798e16922b566c4fb49139b0a155c6a8490d8aa63302484d52d19cd24063b482dc91f3365c2a98d3e91eb155c98f48ef980a239e2ab8bf491c72c642a68af891b7) (ReplayFast.packedGroup 6 0x4f469142bf80c200541888131062629cc15f8fc906c231a2189c3fd0d5620d437b813100c23bcc9d5804b026a14246a988f90a5222641d4893c826b04d441a4311999216a4353882f106a1fd440486f71f1632c4a508ca5026a345c666413584a20d5c17988b10c4a51242c08629191209ea00ac13100c21a9c4178773190e005409a899900c21a9c416877d105e202464387730fea139c7c58f8f047e2cd49078bb8847f4c3c182413599922d4c9878bcc802b0184098823f002a04d468d8d3b0aa6312c6c98df9085a202c46d413589ce1a9c41787f51f1e3e2c14b882d0efa20246438773026a0c160258e2b0b520c1c99a8237270e438c1d580ff0dde1bac3b086f30a6214cc70d8bff2639005600a9445057f14246c9401587fa1a9c416877d105e20243b987f509ce16a47158f8b1f1e00542848bee802b012c1839335046e4e1c87180ff002908fe353882f0fea332465894a1194a14242a98cc6826304c411f83051afd08fe09880610d4e20b43be823f0622069403082bf0d4d0c462ab8cba847f29d411f8cca861f480c6d443058aae352a15fc82d0efa25ac12dc55718b508fe4b58c6a834b155c532414d84b6189c2e6869508e104a6094871b155504c635281310a4504d66818bda826304c41b686ab106a1bdc41788090fea01845ef8135029a0afc030836d0d5620bc3fa8809106a1bdc0988bdf026a053464383fd034a09b4687855700122db20d2c3190d5620d437b874d105e01840d288091de616a49d58557079e35340048c130c563dfc10e85e3052205ae11f87210f5505366c085ab0012304c0a68b7d04fa0b4ca988d350c4e345c7c58d7c826b2f7c1b68131026a05ac15fc5590aae2bca0b5c16b0c46095c303947907ae1a4c27c857282d704c40b581a58aae35220b5c0610d56155c4168c53061a331209acc63154219943ee8b7c82630db435588350dee20bc40487f500c22f7c098816b034a0a0426386ab105e1c0c03082bf04ae04d41829164826b0d6426383270272046409a84e50aae0f04437844c857f0c64355882f00c216ac8b285c106220c3c51a86ab106a1bdc417880900c23bcc9d58e2b0aae0f141e782bf1472002450242bf852e08fc4348ce4834b29dc2d5800918260534505827d05a654c452d86271a2e3e2c539416b834a05aa140c5570ab227d20d2c4c70d5620bc2d585c10aae28b20b5c91510ee05ac3118257062611c20b5c0610d5620d43a686390b5620bc539816b0b8228ba0b5c06127563bcc02586ab10721db4416877d105e321c33e84d1145e0d845ff926f0cca0a041c1832f01ba1052098c1a502d60db409885590d5620b43be896b07fa01843a38acc834b2f7c1ac816b0262131c5ef836d07fa01843a39165034a0c14188830f04ae0c9c08c82bf0aae262215fc4c7029e1aac41b8737105e1c0c2728169007e34420d2c36d0d5620bc40480610e8e2754575814f0d5620b43ea84c709de213c23988370e6e4eac1e784e31a3105ae0a786ab105a1f5409884c709de157c4278473106e1cdc1fe80610ca21a9429088e10db205aa098c36d0d5620b43be896b07fa0184098874718d904c6352836d17be1aac416877d12d64b6429088e10db204c4ab58629240231c2098c6d90ca2053c35588370e6e20b43ea83fd00c204c427884ef08e6157c0b5c589029e168c0f683b902d6056401d91ef2a060afa098c31900c206944b8814f0d5620b43be867d0662099441a874d0c724ccc1b390e309a2134c41b8737105e202477993ab1c5604c402589111c8e1bb20d2c6ab105a1df44b5831900c206ac6348131829e1aac416877d0cfa0cc413288350e9a18e487184d109a620dc39b882f10123bcc9d58e2b0096346437581a502611f062ab8a1a8e8f053c355882d0efa25ac41b8737106a1bdc3a685ab0c720024609862b029a24f42f282d900ce09943a3931d03de1d741dc816b285e00ec48346078c464bda1b6c6a506da148a238c1390ae50db61fe80610d4e20d437b874d105e2024407951f0b120db46618cd70b5618ac7bf814d127a178c232829101c24fbc3e0855709490db65ef880f00c20db469385ab04ae16ec18c86a7106a1bdc3a6814f1a3e18ac0a686070bca0b4c8dd8263124209ec213847086db0184353882f0b56292c68f836d1992131c2e08c3e86db1a9c41a874d0b5618ac2f280670dee24f40a680e1182618e4416877d1de60be4a9f836d129d347e66685571979181e2d58c130c56053449e821d0c0e038416d91c90481292e2d580611486292c52384c71a3d203ea8f8bdf101e095c31194790d1a2b4c4cac69f1329203ea8f84b107fa34a4693814f00c21a9c41a874d0c72222c03093ab1de6012c35388370e6e05642c491ef08ba32c440784e302d134a666185571965349e5218557148109b612d826d04b933ee3158f7f08a6196a60ec55318392e8667d8ba09a430d847e44d1f8b820be268cc14f077205a40f781f729c118e62d5863907de178a688c6a7106e1cdc41687d5029e0ee4278816903ee0e9c4764d0f9726483c63b491183e210dc195816a843f18ac488821e9a171b646cd4d0981c2371a241c3fd09052d0e0798b4293bf00c44ef4b6f82062dba476c0631d791c3e01c870e91a723b44694d0783ca4e6249ac0dd126902ae0ef80aa82b70d640ad434b81ba)))) (q (q (ReplayFast.packedGroup 6 0xdce24c849f14cd0d9e42b8a5083e707cc83285d720dd0c9e014861683e717640f942f9903612f2117d37d017a08ba142c85b0f5d08ae20392d0842f09fc5c441ad835a15644e241ad958e2c3a0cac2c30c9105ae1e584c726e904de35a892e82632b740ca8cdc802f2bd40d682de8013105400b8bf300c200242dd82f904b61aa44178773261620e43b68c8718f604da004c415001104be5cd855117090026004815d002e04c40978bf300c2135c35488390eda20bc6438ba100c21aa44178c87105a1df4183934509ae011c871947b046e23545a5836117fe4b5c1978fe5050a1d742d38b6f2a1904f61b7908e826f1aa44178c8709ae0c1c9a280470f8a4b5a098c131002e2702098c017027a0024098812f00c21aa44178773026e3844643819317fe316a09ec12f00c21aa441780090262005c3b981371c220184354882f190e064c5ff80170aae31aa09bc119026e2162098c13d002e04c42ab813d802e2b92097c01705f1047e3128093011e08ac15b401780120cec00b816b0012005c08f812f027a085c674832715fa5402193c5571809085e3528517040504f60978009023e005c0308517173a1aa44178773266a145c18388350dee04f457e832709c2459209ec217027a2782182c55716e104be97c8bef023e005c03086a9105e1dcc99a81ab0b7620b4004815d0b564d6c270812f18ce08fe2a98c50825f135c354882f0ee64cd40238307105a1df46438aa106c22ffc332832f02020874121851f025d047e00b800906ce111c4ab806102ba16244b886a9105e1dcc99a84d7008e20b43be830721c620e43b68809190e16a49d58e2b047e512c11b82bf270e156c08f854f060a13441b986e70eba1ed498e944d28e6386a223c447089a12769b08c00889b111c1b380090a2e0184354882f0fea4eac6818726888f00241b3801700c21aa44178773266a04640ae81ab047e002400b80610d5220bc64384471c22004c5594447802e0184354882f190e2acc5509369130d0d9e1b393bf06ce005c030800902ba2c7c6c3823e86cf21cc0d5801700c200240ae8bef047f3bcc9d5804b0d5220bc4048e2b0b5220b43be8c870ee60c1c99a8237270e0afc871823f09a2134c40e415186ce0544197421f8c5a3dda0beccd31909005e569800906760f3c004821f00c2005c353882f088e1134643855702f911366438e110326155c66094511869111e35481190899005e28b8b9d196232946668cd10c5a005a10fc21f00c200241e785170d4e20bc3fa888b1f2e111a226c82f0ee64cd462a421f80c200241e785171dd6087c6644415867600221e7d4f7198e155c65b43b9850224521c6c55914150db635a8982861f314424e8c66804344143c88a4280130db4004802100c21a9c41692d9061e155c6b792031ae50c3e1878da485eb2b942ab81318aa23582010c00913820e340988623004104c6098800900c21a9c4178c8705ea0ee41e784151b3a323c5ff819329fe37221e7c061079e105603086a710721db44178c870fea11342ab8b75082a316a226cb8518d6105663d8e86879f2a346eb8d21191d0ee60048adf071a00244a58ccb143e0184353882f0fea33bc2d38ffd072e31021c6c2f500c2002435388390eda20bc643877317e60c1c18d838d077231ec1e2ca3728c231aa1dcca1128c22e121c6cbf31492518466542f586da04c417a862500c2002435388390eda20bc6438bdf04a24b9412dc25b18d50db600482f99976155c665413584661daa004c009026a05ae09e8afe826b0024569401593fa0e3453b4009802a04c403081350d4e20bc41a8c8710121bdc0b58bdf06da0ee457e82f90aa2152c1e280091bf210b47bf400980122e621e2cc03173d0ee600a813500c205ac5ef836d027a327c5508bae86db095c1ac86a710721db441a86f7105e321c313826d25ca0db457e83270753155c630436d827a327a193cd230c563ddc6a14313868e397a17cc0091715085e09e8dac82d7018409a86a7105e321c00a813109ce2f7c0b582170b12233c17c854b106a1bdc3a6882f101201842d5862b1132304c49e85e30bca19747208b5f01c21194034908d0c5e431a17ccb5b19fe067c621421780c21a9c4178c87119e239c2a894b92a6a30f20b5c257029904d600a862317be008612b94790d1a1a544ca802108e1005609a801500c2085c353882f190e05ac58c8cf4842f04c400a813500c21a9c41787f52642286428480610aae1a9c4178c8702fa04f42a88d6682fb085c6604135826a05f400a816b8aae04f46b6413582fa04c400a806117be0afc9d58ef30aae55942d486ab106a0bd414b84e702d60bcc3128135289218dc689416b8d5620d437b874d027a35dc025862b182624f42f1821d02d628a215fc6ab057e20b20bec17d00c21a9c41692d919ea18dc45386ce82fb05f4098801509ce018417c85572aca328a17cc3fd05f204d609a86a685f316a43538557105e20d43a68cbd05f218ac44c85e30b821324580417d80c205f400a42bf860e33120bec5571796290409394231869005600a817d057d0c465e88b1082fb1aac4178c87027a05f215fc0610d4e20bc64388ce843f3294a508cb0802b00540308311057e0c4c10f813d1b45087e35588390eda20d437b874d105e321c3fa825106ae4eaca50821f1a7e18949728af88627) (q (ReplayFast.packedGroup 6 0x30da0d1c335067a216419a87ed000e068c458827d052e0cf419a8651067609b41448de11916272c6758a89139e4b5c18687930f161d7c6438781109a1e5419786d124020e140a5847703cd0a261368007034622c413e833505120a543328c8c852b0cd400381a3116209f41368289052e19449a6866512362474531428999da2cf461e426d867a35940d1800711620a2c13e8357066a0cec179889504da4f0c76e866503f228f2136c90d269a157c56d8cdb0aea52a403741a3866a1fb419e8d6525f206ac19a833b0d5620bc4168839190e1df43b6829503460a241cb8c8d04da2e7a1cbc33b066a06ac355882f105a1df40d1828910721db41c2838301ba001c6438651269a4b7423b81df119a0e5c2ab826d18cd0e5e1368c5685131aac41c876d070a20bc64381f912b6285c1368a3c8347321c0d18cb719da30f4522854d269a4b740d4830d28b611dc79d81018202341a0d1cc870512243466d855309b2068c61a42958d5620e43b6882d0efa24241c2838301ba0a545868a85138e27246ec8d5f03de4d3496e854d13b90a569e2945685132ff437e8553196509b663d935c84933f64685414d867a2e9a003c33b067a0cd40038257049200240a68def153633f46fa8c9d11fe48041858845109a07c4643876d1656067c1ac8e531759053619a82490012001c19e87f1029a149447f8fa3045e0a2433f422f84ae1a7c1ab862704da52b4ab6824f07ae1a4c3458295045e1e42144c0090fe20a241cb82d7062b43b4847414d866a0cf4124800704ae0c54298814d0cfd14c619a800704ae0cf4124831503560cec0a680090fe20a248478aef108a21244268c870dee1db41c182d905ae2d9c5d48b4d142a2e242f885ab277a1704a2d81ef0aae152c24a84cd0dc90e5e9b78b88862b092419e83350e4d0a260048cf9130618b48054251867a2ad2124c9a5000f0cd419e8249001223fc3f880071bde37a467e8df5193a16ac9de86cf2126211464385c117fe131429882891ba1001e19a833d049200243f8837511fe14940038315255d001e19a824900120cf447f83750fe2149419d839704a2499c14b83190dde18e400487f111fe1f146f28c931522001c42285ab277a0c2c3a78c870b8207c40f7945b013e14c4082819a8ddf0cf419a8cf30c7317a4957439780121fc41cb867e84930cd419e824904a218e437787f10c420d5c303908f108a2134643876d12524b9444d49298fea33cc2d389c50b7d226e3fa8c9318de169c2f4843b18bd18e6124862106ae094419e83350c720c54354882f105a20e43fa8c870eda226c49492e5075124a667a8cd113c2169c65685be9137327c9728cfe87530ea4638463984920cd431c85ef0c62226c96f46398c420d5c12883351a3e24a42f586390d5524a61b486a9105e20e4643876d0c420d5c12892e51dea0a5c495892914c518e641c876d105e321c9728c9084930cf419a82490dde1fc43038397a11e18c44228849109a1bdc3b683970bd2324c5d18ca919e50e5e3fa865d0c72169c2df89c505ae2d341cb8b88938b333c1cb8c448c732e8ca148cf284930cf419a8249062a1aa4417882d10721fd4643876d0c722f8c4e246398c722ebc64f8c7b19fd271664389c526ba169c3d089d509be1c344f0838305ae17045a749e1861a311a4eacc71171631ec66849c599ea4fac5d24249913609242f585ef11ea367a44dc7af0aae229a124c6a9105a4b6441792df211e09249ae85a70f42226c2ab84df0b82317244dc8390eda20bc6438c6d199a31ec5c34249913609224ccc33d1ab52626535855714f5261e6d085571ad5260e0048cf916ba067c622467f80122ec46508df51a02532433f495d83721d224a5cd4f0aae360a488c47b2a81147e39681610711105628f8415202916d678195570cd90ae648882b8846339f411880330b692446488907d08124a72488c40f080241fa254ca5109522952483c5f30ed5239e7da929491ab014c04148cf80a608649ac8082919700245d880091be632849078d00914f0dbc1b48c34913310b473c48779412155c505486f83b620aa374ca9714762a4454e86e914291ede0048d5a8ae71edc2b9437981920de2430d3810c6e0bd242dcc991941203e40585511a62377c3188caa842f369c10b8c6e9017202c31b91568493368c3188d9e848317642eb9278800f090400382488e4302f405f864c8b6b16d439041cb898e072a3f6c7af270215441b487ec8d9b203c36648598012359242bc6130525213e367895d108d203e1b783691871202e6d6862b1b511f766d5862d1b5d1e46ad382b28ed71dac3c88da08f8b324c6f48cf3295637b23dad5751b551ebe43087ab86d252ca3c8c3c7079635aa3b5c3c90796350218ac31516b11d862f48a9a8ebb053c6df474795a60da45f1472780122e9a181c0c9060508c61fa8fdd1cfa032411847218c3a279430a43158bde0c5238dc41d0b451c4e47f88ca8de70c342cdc27f0c6e166a377cee91b5d1bae1e68daa8c733a1c6f5462f8cba367a303cd7b1b55178e534855714f115ce52c8d9e8a9f0f241e58d388a672e8c2fb8bac84574b3411590a6891b0c5c246943f2879147e5de816502c644d224cc61d0ced113682e907b053241d2223d2432122058c8f0424780860a7c05a8713048d1056a87902e86e70dcc543849b14c1) (ReplayFast.packedGroup 6 0x25c410080070d4e20bc3b988b315fe255c76f87a128c2221422e8af0887f0bec17482830195080605d82fd087e018430e8e8d0d4a17cc1004025803a00921cdc6dd07350206003808081bf01945b7406f81be2512015cf6f00dd0096015802486d706ac1b5443f887e0fb42c082fd13b20a1c13d44438fea110a21fc33f017610fc4b84443888a11e4221444597f22b545f3443f800e10fc327893312ad10fe003843e88872da456a8b7a887f51ec4ab44378c3a19ba20fc5571b510f5e455843f01950f16a3d838a872f18c47bb410188ee04021c5cb7b0aae2e2a10fc21f040904de1ad8136870f35748ed8d5886b305848d343578b5e187c30d8641223d0c3e00c8668843f4d3c4b2810e840b08341aa860e83531a742e6868d0d91003e2e8800e821f083462687be81770d5c1498007035221fc05d80090d6a277c141821f0a221afc08783550d5220d441688f917de0bd49c086f725b224cc741862d13c60dbc32d8205134e0c3a10fc293035221fc05d80090d6a043c3548835105a1bdc96c88f905ea4e04a048e830c5a087c1b793df18ad0d5e6a981a98d3a06a4313835706b200242e887d3001e50fc1b6c2ef083d0d6683b81a886af06a405d835b0c4e1a7414a907700110cee6328127146106a605d887f0012083436e835503520a4c353882f190e1dcc003833b1ab20d5c99a835902323574a8c81d086b30d546ae89e3271231aa1abc35517e60d5c4f1949e86770a4c00381a90d4e21fc05d800906aa1b74106882f06b20cec4558c870ee64cd408c8bb303a2064c1b6951b06be0c5c16980e70cc2123c979857b0b850db605d8009041a1b741aa88350dee20bc404877305260cfc1e289e319f631821accc8712ee321c3b99335023207440c98fc728a238bc6f8827f175d0cee5f9835913c64d7a0d4c0bb06760d540d44359980a278c6044357982e278c60d433d93c62f9a19dc6230d3a398c346947881774be405d81a90c4e1a741a9829512d902ee0d48a9f25f222cc191858901760ff443f81a9000e0a4c57f89c10d52097c9fb90c70c5a0c1c9959099105e20d4416837110121bdc3be833f1c82196c871864f01c211a4a7182990e56182422984a48647001c4ab40bba5f222cc0d4858910fe001c14986a512da14a44ab8aff138202ec35493f7218e18b4183882f106a20b41b888090dee1df419f8e41092a196c87184a321ce518a179c18107150b0636c88de852b1b7446f429390fe0182136c6231d19056e0d0815a84d3154c4604257a43e46ec0b1905c84a31f9c4b5422f919e09ea114c7d709e102e605c808280e31dac038420f8dd635d204ccb891a82026458741cda1c2412a0dbc0051fd6058486441af835e10244d741ad841e453c8208161234506a643f80088347143c8ad41878582003a0a6c4810c2d0526134866e8273169c2f24131891622fa057cc3d0aa230da047c55718cd001e047813104ae001ca3c868d10fe08bc4f3408f866a0cf4003813104ae21fc00487f128f21a542d28623279a50341ba833b0526023c057813902922ec459694c91af20264883414993fe05240a6830d039a166c594414d839a2a9a0a4cacf10b61a8209cc0090fe22d7467c8d010de63112047c25708e204e41c3808f11ce2372098c3350262001c0d1833d0fe2002430e86b3132a1d1a098c1a3066a0dd4003833d035204c4312836d045206b2098c1a9000e068c36c833506760cf40988ca1153a37b45d88251088653244658df31af21e2c3c687810ea2253c70d860b1b8210b46fc8dd48263001c19a83750346053419e81a90d3e0d640d581b70262162419d826d061a05240f68999030e157c2bc8f41029e252a0c3c58521b612c4291820107b2380495980c10572061c0eb4149861a0e143c3851b06161e5c29784770f02253c19781491a0d09b60d4833d18be155c63742298d3e0d642c286d9132a237c007844527ea204a0a6c1a9029907360f883850f2a321c2ac82172ac506de09881a903461624003833b067a1a7c51d8a15111a222418681b703560d642c28a970dd2067c13f863b0f16321c3c987810f2a0b54197886f070906de19d833d13fe06a600381a30db20cd400486b30452001c0d1833500121874359899502620cec0d481b7039a09b47478aa925c24d744178b8f107109b67478b26839b28040e68a92836f28f464a8ad10bd610da0d4c335067a0cec00381a30262002430e86b3132a06dc2c4830d04da388c0d4945b1d1e0a5497085eb0b4e20bc7db8ef50b82537423b81051a0d0a560c98b1529fe22d2136c969039a27d42ab89f6839b4b842f5882f039a38fa0f3c2d327a506de004861d0db206dc0f38edd03e24b84417882d10721fd496c876d10d612c45618ad50401079e7478aca836f27bc2ad8a2c8263068c003833d066a04c40db836d19c506de0d1800703ce1acc30e8995036d079e19a833d026233cc5ae8c45061a340467c85a90b3506de0988335067a2b82098c1a3000e0cd400486b30c3a26544968335000e068c098836d196904c619a800703460cec00486b30c3a26540f3826d1c4606a4a2d8193026206dc56b94ff0bd62af456c41b7866a001c0d180090d6618740f389951c46516c1ba869f036206d40db858506464544144c0ad000904c60c98cd529fe04c2136cafb13e1079e4ca8abf0ab2))) (q (ReplayFast.packedGroup 6 0x18045e24025867e20040179441045a00741c88341000e2894137827304d603040129479185a17c45f28141035a108c32c81cd1ce10306003834106be09bc131805b05da030419686fb109a14bc21b86290d9e30c2297c007257d030600380c1061a2f12066c52f02c6113202dc341000e309402d8c23019a309a062d1cd2ad2474202dc27300b605cc2c08341067e0df4137826b000e1944062852f072205cc5f88017062e307202dc00702e623ec137826b00c24f942f984370c3a1b6c5f082cd184e260400b805b01c50336a9a8bbe818b16041318007018a02ec6118a2107da2cec22681630d4e20b43be8530818b30b461280c507da5034a4d80cd167d14c6198830d177d14be826921f247255a491a450f8d4a05cc1a244bba112421c03088fe80af015ca3c44378db610da1c3c06125bd0b4619694b10da10a3610484d684c309fc39d82de84bf095405d423f86ca17ac3dc947b25be3bd437a80dd03be18c49734223833e0dbc8054209846602ea05cc06104bd006600c80b8812b082404a86230db20f8c33684850cd1082611186230412108c4de42238c4608244de85af0e65082695b93e727b5074e36d8b7282b7075c0e98109009d024e0b9800880b71b6c104838680af024c130805700b6088c146850f017a1b6436d8cdf29f504ce0038bee8193154411f409385a250140648093044653a44de856100be143ca6b86c10db64bac015815b02662d0ca8342d184463bf416886708193032436c850e8193088ca74828d017a032425d8c9a8a1f088c1468efd29d2190c21b42618446001c13042018cf608043e744b383da5362048c623279a50340298959012202f498044a9847626ea252c72f07e5128e11d830913a1113e2b584eb089d10be2328451085d12860708bc126c500469d1938f09d611cc00884a0892b4554824816123510fde1fc83f7017e29c2247c47f0c991126017801b04c1005600a863103390eee75193b507ee0eec2a044338d66187c4db43978be20e5a1c3c961070d0b46168861110ae532a20fc5872932172a1e2c6311bcd0e1e30e84810cd90c16002850f053e45ba17cc5a7098626848ba42f787962fa2176c5e918590b3e40a9428858f2da411d8be6857f1d5c272428b9af20f346d7428387960f242a78d431a6a127c2b284c285032fbc11d811484d318dc5f9425b851600aa035c6b300d5087e1e583c9196104ce00d81a102661fda063c773190e031a098c1310c2905ce00380c0805752a401540c18bd6030209ac1072875031e16f89392a3503060639381026a0304063833f02e623e42a985512a6a31420b9c6a9105e1dcc47c9335134e54d46334135818e2fba08ac269060a2e02063c115067e03041e182ef062e0d7c1068355018e157c77a837b126e0b1c1678135070e157c77a89df0af250ec0c986a7105e20b4643877d2a3628f45928c78826b188471b94a2818f045419f80c707fa0f0c1aa820d05de0c5c08f88ab0dba0df40d592f313f210a4219813502e607ee13d82cb096505ce1569506826b3c347d88e3103f63b12063c3c3022a0bbc18b833f018d047e0b9864703a1031e060835f07861a9408f855f1dea031c2914115822a0f0c12d8134822b0f0c06086a50502157c14182fb05d2081408a83d7043d0a0e1e18317222a0f12140c8ab25e6047c18b833f05f60ba4291821f0c1a15da12dc2fb05d2087c102814d91560f5c25987ca826b0f0c18b835f06aa0cfc10683c51dea157c9798429025f0dec165893104f5047e9ff82f925e5030608f83c306aa030431282f70a06266c314812f026a51249234135883e35ca097c62907860d5431282f70d524b7c41a835f289254bc5f98597060e04d41f6411f8b760f0c1aa80c1023e0bdc36d812f029a1264141899a829b0cfcab7412f867e1acc31282f70db60d5410683170c8a1a14545812f1466028ca83412f829a032a060c48f0182096c0978bef057e51ec1348b80825f2fcca3d812e84b71e7c1e140c1891e03041e285bb1432096c4308fb684b7096c57c93aa81830a041e182fd062e0d7c455848f067e1a9477a85230abe4bcc17693ff043e37e422480c124822eca247c61d0db60bf42478e650cee0a0e3218282878b0f1449b428385062582247c3c3067e1a9417e82810a4e0c5c43283550c3a1acc7318685062e4e7c30b4471a54a178493e445392fe25eca7143c3800e0f0a1eace871eb21fca1e1caad002f005c1ea434d979a51ec5a9420184fa52da00bd2f9002e08041a680bb0d4a4c7c0038ad312ae0c1c49987a109ae4b8411b823d0b4e138c41794a512e62bc44b78c87075603fc0da932517fe2be21a6c0bb11c6001c100834d0aae156c4598aaf15a622844528509060e3ffc11b823d0f424b842d38b03078611744178835105a1984a5286f70efa0b64269865b02a218cc376434d817628640d9c3c90f41005e2f58aff0402002430e86d9069a229c96f862903661aa441c876d105e321c3b9800712ae51ec5a88aa3002e2d121a6c6a9105a4b644178c870fea0804004861d0176156c2ab88a925be18a40118a191f0e19ec3e7827d069a2b120a6c61d058e0532100c20125f1110e66c84a887ab02ec4b8428188864162100c20101760f541404445829e2cda140c33f0402111405d897111661e8457f82811dbe117452d44458176) (q (ReplayFast.packedGroup 6 0xa7c32a898a8497119c22f83ff0185066e29c819a845b564ca67842e8457122c0654213860e2b8c99a41e783ce560c54841e78bd61d820e9d3ed14f905ae083950481870354109809c8117018c0ef8469011650bca4940c188be51d441e40af8372270c9bb404190860102048ce991d2e1b22047c08f018202bc06183cf012223e416b800717de074c15740c1815e030c1e7809111f20b5c17a8381011d0246048800717de030c1e78307015e05ac00482f501823594047827f1cd61e2c36a879310e60c041698623261619bc119862928f216941f0416b800e2fbc06183cf0c3a05ac6b286d52702074c9d681e70a09074e057829704660a0443f887282d702440038bef015e51ec26b8873026708cc43f4091800e2fbc05780c3079e0244439930f0ee21df414b8281060e4e0428285d92645030606183cf026602ba048c00717de02440648d64812302bc06183cf03a605ac16b88f905a61b541159479281a03042d8809107b508ae05780c3079e074c0b582d711f2188c16986d50cde18a40038bef046614149c041d381861fb20b5c00717de030c1e780af10760e0c119879510fe321c099c2f5241e023a08ac3690629030e0038bef018605cc43980c984124caa061c3411ac902be0578115068235940b980c2815f02bc08a80c902d620bc1e78d6525f20d6c047938106ca1ee40f680c7026505ae3568d64819335942f580c384be21ca057c1151aa6074c057408f8192023c62b40af91f2092c17a85ab000e4e0497c89df101e030c294816b28120974439822d0bd202bc39e874d0ea21bdc2df920d0c0a168449e865d19f6119c58080b30b1603842b78452815f2124741836f06d202ba0b5c3fd04961494407800725f20bd45f789df270212e418385ab0be205ac26c822b10e608b417c855f093e38042a7889884570ff425c80070c4e52b412a8aed044e144c96880532a0a2244a20841506e505ae2f883fd077605ac31394ad04aa089c029822a82d717c41fe887307b20a0ca3e92bd093e34e40b58d46849741dc00392f9049e095c12d8253049600aa12dc62106b60aec40280a504b5095e061800705a6095c262887311f22fbc9c083070c62169c2f4871684af150422082f0849f157c116c87311f22fbc9c083070b4e17a42619171108a21343fa94a50eda3ff426f845d1a7232c42c8881883a7045497c89510d6a354a0d6c233052504a616b93ac824704a45288ae702462f6a0d1c1170ff1054e1ab89bc819b0b4c13e80cc828f1a74219413b8a4a0b342c08326818b45045f340c182760f8a012c0c50182009209dc423281903363128e6e804b009400380cd17ca17c49aa8c2d0406001c98240cd819a001c09c85ed093904e6003885e819b09ac0038139281a033209cc6b12816099c166826f08b6001c066c0cd0aae217c2f88bf4819b30142f88bda818b00940038bf7000e0094a0d40c1800e14545f740a785da309202dce4325c100961358007004a016c354882f0fea029c61380ad8b4e2fe421d8c08814f09ac05d405b8526259a012c02504d6016c0038293110e098c2f586ab105a1df4053405b800e0094137826b001221fc354882d0efa098c02d8bd3014f530c5df405b8012098c354882f0fea20d43a6882d25b221fc02d861d027218a433786d917dd016e02d85a7027218c45fa843b1809016e5e9920318450096135802502e602ec02d4025868209bc1358263000e00940608b3f018a04ec003826b04e609bc19f8341004a030406680a704c630c405683170346307c6078955178902b61358341019a001c139826f067e009406080ad014d04ee135827304de160419f8341000e28940608b3f028e009406680a70276054c0a78c0f04c602b40d1cc31062e307c0e08bc5061a0dbc168855f0ac6051460c41538a3e0c140d1413b800e2cfc1319357018b30c45e2836f061a0cb47ca87e8814f2cfc512858106fa029c0d680c502c60e2402a815305da30946188bc510fe0dbc29284ba818b2cfc2c080c5243648c491b829d21de04ec0e281d323f503162c0822d24660314618422d967e0a6c14c90e9243a04ec0e291f703a70d245e241ad828e06b40e9816302c24524ab4914c83a7051c0d686d302be40fc14c903a814f2cfc5128581045a093c0e98267014e095c0d6901b0532407a0e9cb3f04c600745e2830d06621dfc4048153185a0bb43008c2510fe2fca0a9c6db03a6038c0a94257944a0b3405381ad04ae19547138c2c84af46bc0b29136814f02f4323944100361ffc053424f8b021cb432381cf15762f1478f836f186108b659f8581045a519c396422d82760c5c5f7413b80aa4f5409d80bd2af10336003834101822cfc012858106fa09bc139826b089a30c4066822d2ad2031494a422d818a4a62066d265018b0dbc5e240c18682001c2c0826f04d6098c1a983ed120a2014616805b17e6169c176862b0bca1ff43fa93431ff900961a08007067e28942c0827304d60e44400801d005e51040128b3f049e0fb402d82ed02821052012c33f100200bca2083910682001c512858106fa09bc139826b004a095c22680cd0189009614b833f100200bca20822d003a0e4c1af8341000e1604137826b04c6009439683330efe2024060947900b617b45f293a9280651c424c862917e630a4a2640c185da30b4612887f17e6) (ReplayFast.packedGroup 6 0x73424a42f98a12023a17ac91f1ff90ac69cf82b085e7191ca33944112ca073a176c5e90bda0e7a167c00711dd0b160f38007014e049c3da85ef2af90b0636a86252569056e003815a85730c1c3e4933480d70d6c03542a7854e28b20d6c30110624c2c0d686a8854f155c51742a18b12023a07bc3410b760f641b38cd901ee0dd42f692a0852718b41b4942d060e21144268773101252943b693350c0a0ebc07f838509c206ec40e41a38bfe0184354862d017220d42aa92df0e82156c37b81a30cb509b69a984a8817317fc05c40d581aa3b3a125c1e12a8909261798526846317a422b422786d2437a10ac61d04610826022824a84031d8c88f827d054107d61b28200836f4eb41b48233036d074e1048f9a8387080c01b87e4836f0a4c37a41a381c211a40d141af929e225a0d4c503133611fc46941a78c620da4167418f8b7e1fd440b87f325b218c484782c522e2480c583865c82fb18c42f78ee082eb38c40abcfc108063ec2060c0d50181052601a80ba8287285459f81271711048e003818f068903c61e18ac8815f001c1a240958b6e00aa046c4d704fd0176285808e80b3023c01bc1c3006e188c1da80950a8215ec71986d90cd216541f140378db2188c153803728f205f40e1814900b20b040a180af011a142c11380f1000e017409185db07d60bb48a5900302c60bfa091c8970812176c801405983860a9c0be80f10352089c160850b02ea4f5c27f81430246016408c86bb26a21e9c0e8800706d62c4a0a1c4ff0285048e04682270352113c02cc1c3054e05f4311803704920162057c08d07ca05d40be93d7054e142c1608227038606a407880af0246055c20a81a707d609b496784eb23d9069e0d3889682af13fc2858156834f10540e9887b259e493485091ed07d2077c06b9132824713fc9eb919102ae10541e981d2815f05f416081c3000e0172046c227054e142c36c8623038616d42968037049205f402cc69d07b6001c35783b6806f05f4153850b0582070c27f8157015e05f4153869d0d1a1a540e1868b0742016427f85b124d6142c2c385c90b661a941608227035203c40ba8589024600dc002808d034e176c2eb90031fd2405a0d3c5bb0ca207d2046c589201a454c897915f02c6069c13640378b121b64311817501e206a411382c1054e142c2d9817d0b92070c2c3868b0b6249ac34e868d0d2a0e8401b8059015e048c27f86a50b7602340d781b7208a057c81341b782ca0d620d7c5890db216ec311817501e206a40e1822705820a9c352850b0b6605f42e485870b6249ac27f869d0d1a1a5434583a1006e01640578123011a19440d78165081208540db41af815e162436c85bb0c4605d407881a90386089c16082a70d4a142c2d9817d0b92161c2d8926b09fe1a7434686950d160e8401b8059024602342ed85d7035e057c81e8fe9209d06be8188fe9203902360e9826d011a0fac7fb9045204e416c0dc81db12320a5c14e82f520e5023632882b9011a102417c81a712ba43ea0d3c8530356069c0d742f9a1aa06e4481942f23ce1d2c4d6426d94a6295c2188a4e811b0ae413682f9011a07d48d342f983ea4922046c08d08de07a4a44426da1ee09b487942b9962e035c06790f704db13ac8644123882a074c6c883d30246494488e91f304da49ca091cd15024613ac88c924b24e209b60dc8852824743648d691bb03724632057c2a70a16070c345800702fa1a7434686950742016401b84ff0b6249ac2c3817527ae1a941608227035203c42dd85891c12050c0919191259e4934960911b082a47b468a80ae8287142c4a041239c12194413681430356048c2049245231206e488b4143857210246aa81430bf90ae6922874923c509b67049047213e403c84a8ff92052077c0af80af89d602ba0becaf70c461b6415385d30b96142c0e1800705f209d43378175095e3f3c1878629077e16942da82330d4a089c2dd8651280a0d040be82b90f5e18fc13686cc824704fc0918005042a403a15cd2a921020ae410a910e861f0a9c1a086230db20a9c2e985cb0a16070c00382f904ea19bc25785a50b6a08cc11381750c523f3c0be830f196a14146ae430f97e610c460d8bcf061e2f720bec17d17f22f2c5ec830f86d20ae20bed30b060e1dc46ae850502fa1c32182c55714dd0be60d486d901e2168a153c1c3054d0b0619f851902ea1eda153c20312d909b61e383eb25610926a7585cc844f070c311869d04ee1734a06868d0d2a1a2c02983a0838706a436c80f10962168a0d4c1750c4606a4011955304d906a636c86230b2a19b4245867704ea0c3c11340f18db2188c2cf867704ea188c34e86d9035251e428c859f0b321a3433b839b01e208440d494790d1a1b643118f610b3e166433b869d07360b4c98486290d26070c2a18d5d27ba32d20d4c1a9040e02ec5d341a98c461b64124839d035203c410881c328f21a4c2cc85430176356a124c24902ea188c34e86d907220e64160800f11f9092613681750c46080c124821082eb1b6443f869d0a6a0254153416b82ea05aa17ac28f27d240da178cac915d10bb689a85db22490abe51186cb08e10a1e026815a85071a744d942818a2a023a13fc7c11439029e9f280a684bb0364759803d0fb105262ce82cd0291096e27e93e084af1cc449a876484a70a1c3228a98849f))))) (q (q (q (ReplayFast.packedGroup 6 0x314987877106b21df428583670c7e06bc6274105837e04140038bb4820b06fc0d18139020a01641cf8631027a404c422884d000e321c3b68b310386536412a92e503620d6c555410586de0c340df81a3018a0ce408281e1112e001c1ac8b3106ce09140a78629065e52c436741058b4e0dbc0d1839f05da18c409e941509261d54809884500ce09942e0818f09be0eac082804b066d078602e80c4837f068c06282af037e016419c835906ce0cf42d3836f060e253c25f814f0efe1bec7a08773190e1704426856f2616261426986cf046e18dc09641bf855e0dbc18381a3073e18c409e9013108a211c3b98c8710121e0498582df107e438c1978047036a03f410e81e1011e06fc294824b025a1cfc2d58f7f07360ebc2e041bf837e0d3c5b242af8346200c3f082af073e18c43bd834f86b604e4062869b0dae01ac91e8525068218fc7d142af818a1a6c1ac8341048a0d9c6198629274a275c34c897d15810a4e16b8f3883470abc0d1829306710cde22e844e8527169c0038297018a0d641b3834117924c3c18387770ee21c3439e84a909be0a4a157c1a30672001c062836906b20d9c1579201108a211c3b98781261e023c28581af17690abe1578007018a068c19c82c7073e1b541b481390c52176433782d307061e543cb87730f024c3ca618bb4855f001c06281a306720b1c1cf86d506fa169c14b813906e60cdc31486370cde2fcc016862906ea085413782ae866f068c19c85a706e6001c1b49201267a0f544228299190e558c5da42c78bd2069a0d1c059073e18c40d182d727b9068e02c839f058e1bec426813d034630ca163c0c50386068c1638367066e0cf602e8896866f0c1c31f9332858f0d6406241c3818a001c1a08bc8827304e40d183370d8e1ae40e183390d7e24bc163855716c60b1c2ab888f0d8e1ae40e18339018a3d841cf861f05ae519468e42c7911e1b1c35f86b903860ce449780c51ec20e7c30f8d0d1b162d820e1c1c3067a2da40d18caf058e0e7c31f92e2858f070c19e8b69261e1ddc39e8319058e18746898d2f10a2348a19ec1a3067a328c19e81c3069e0e7c5b0823b0c3a3434a688c48869f0cf40e18b61047604a219ec1c3034603142ab835906ce0a4e0628b63011e008411d850b0f8e053c44b41c38386023a146c14f0679070e36380c50d7239d41cf86210346070c6898d0d12a6328c183862d0b5250b41b48505067a2114426823d046e1dcc3b685830525070e36380c50d7239d41cf828d0a16146444b83670726068c0a781c3067b50b4a588e5e851b18842ab8d1c83470d04062c34f018a068c049833883470d3c062808f0346018414641a3806e0e7c00388e517e60cf455581a317cd0cf60038bf3006e0e7c03084950dba0d54106833c892b001c12f8b3117e600dc1cf8bc905ae02e45f340c5869e031450c4471809a4fe40eb443f8cbe161c38c43938aae348a0e1c557004103160e18007069e0e7c1c9843f017608cc355837d105e20e43b9876d261603149f5443f869e001c1c9839f017608cc12a8b3116d2135c282865527590e4e1a78007072620bc3b9843f017608cc9858742887f02ec119930b17922f640a3898e87271aac1a742ab8dba04dc4fd83170556003a1a6c36f018e2152069c0d3053e0b6a12cc25901750d160b98c4a81c710fc07141538c0a2fca02bc05702a507ce0f98344848307a41e8417d848211c2010ccb102fa32940108ccd19a2126c2f887af0ea905f60be8281199d05f60be80bb0466001c9958bcc82fb33241408ccf19a2008466685f50d5220b496c88350dee24ec9f19171211e05f423480e103d6001c1c9933117990086047834d124e32940108ccf006e332422dc21f0f41008634d834d006e3324003892712fa2f3465283d9043e146409f80210bda461a1a6c03719922d4c0038bcd04760d34667930f0eee1cf4a21851519490d360038cc90bd60d3222bcc7b26150bfe15580e71b9e174a149c2ff0525068e17f81a284af0bfc12b423f85fe08fa229c2ff0941113e17f9324889b0bfc531444185fe20aa055c2ff0155045e17f811688770bfca44443785fe518a219c2ff0cc501be17f806e81bf0bfc06f443185fe1bb2217c2ff11d90fb617f94e087d30bfc6e943e385fe50921f0c2ff10210f6e17f8f1087a70bfc78443d185fe3aea1e7c2ff10510f2617f86e2877f0bfca7143bb85fe320a1dbc2ff284d0ed617f878887430bfc9f8439b85fe1b9a1ccc2ff26c50e4e17f936487131c84292847f07a222fa007c6270d66003a1c0c71105ef0f2417b437384763d9c985436b800e2fb21acc519011d0d5e1ab847708d24b1a1abd2c308d64b2a14ec4f5286d0a6e14d829d053e3d5a14dcf1705363c6a192c6bd0d8a0e8c40340d1a87604fa018c0d1006230aa12dc69b0a4506e63dd8325104d034620e825a8083059406881b903be240c380870528421c7402043498cfa1d621a2d06d213617848534333992e03bc538433196562ca43168b2c831f063c17fc331105e1aac17f4331800e321c198890f1e0a23c2198cc870aae23ac782890a861f1c8c79642ff861e0bfc047431585ae045217fc315000e142c28c89b505fe24fc43a8997121e3c143c5878112d50c561a0830e85ff0bfc2ab886c85ff049c17f855712150c3e4d4855713210bfe72b8f04839b) (ReplayFast.packedGroup 6 0x11ec34440f58d36149c29185950d11036e34d818113d502263ee8da680bf004435e808f1c623cac01e8f9d004e3e24362859f07463c341bf80db1f82017c04440db80421a7497a841d1f6203141e3821f19710366013827a811307740138f8901b23f040ab807b07da1c1c23a846d0de23f8c7e6887d10f23da202fce31007a009c7c4869d0d8a1af43618f0d03ba017c2368fcd08b20ecc733867501ea024202fce31004e3e2406c80db0875004634286c30022017c044835d04d6027423f88bf002209ac02f80890a4a027611284fa81270ff41ec40118d36004434e88f51405023674585db1cf50046046841d011a0ff401386c50d7a1b0c7188f891f623f0401f83a7012602440088ec5030209ac04e87012a5102767e086c50d361a7c7a785e11fc602747b48ffb01f20554323943b01e1027623f88b88127009c7c480d90d3a1a7c1358189037204fc7a787bb052e06aca9480f90e023feca108f6901360aa473340119f8200441358f4e802305840138f8901b2533437f80111fb617841958fe3122e3e72046c0c502ea02740498e31018a08cc34e86850d8609ac0468fe31cfa185440583cb03c1023634d869f00623b1406085270b3e3c340b1808d0bc503067a7833f06561e147ce409d9f62024e34e869b00f1022634e8416810f03a40654027810e009c06280890262068c1618093013a122408982791c3a1ec4084409d8126068c013869d0d3601e4333809d0181024e0988092834709e409886850d86070c0e286151c6204c404380270cbe3884062869d07b2068a0e2c13100c238c20e1c131004e1a7434d83d900e23872098c69d004e0f6404381c30cbe01cc062869b0262057428e858903b224440e2841102123eb20ecc027010e070c35e86c30b6907167e68fd5045a3ec20e1c027037f031434e83d902af01cc0d8815682eb05d40d8c1a30b1e38820d1c40108123872098c027010e096a084c40f081638a2060c0c50d3a3ee42059596813b009c06280c10812100c04e8fb08183030404940ed818a1a747ea80d187fe5672060c027018a100404e8e1d04e2176c79e409d804e563a044c68709f1009e04386bd0d361a7c067813104de09e4076809d004e04fc0788e7b1ce637ec0b180890a42176c410871b1d15009e067813104f203b404e826f07fa021c35e869b0d3e06ac0688e07036254ac6ff80270212071429095051bee16240d18e1d085638a42d180c11f96119471241b184f209bc0688e0f0262033c076809d010e1af434d869f2abe490429081a30b462eac0b541a39c1e10740b5c5db1c410346067813101da09bc043816b1de2068c0688ea10d360cac77d838f015d068e3628e7303a20584a958ea082d7033c09880ed010e1b140b1816502d60744a958e6c82d7033c09880ed02c6035c0d5827507fa021c34d869f01a23a94290803d1b8a1624380870528421c740b58109038a050471e801d01360a5c3e894f31d5905ae06b81ab0d363a740ec81ff026b0df405740d18d8a1a7ca958134813b021c36286bd0d861a7c7868e31013a059476280912a560342076c2790d3e021c36286bd0d8605ac0df8f0d1c6203b40d5813f03760242076c0ed0b1200f43a4918d1d8a0764a958ee682d71a6c34e880705fa079a068c10701a104c6067869b073a02ba076c69b0a41036e36286bd0d861a7c7188f0d02ca058c048816b1d89033e28b808e813b058c049c2791c61022634d869f01e239b2043c1b10112068c04386c50d7a1a6c361869f071e0e747ce8f0d04de09e419f8f4f1c62178c19581651d8a0244083864701a1022634e869b05f201e2043c1b101120be4043408981121a140d880930d860af4193809d10f23f8c1378f4f0bc23f0473e841d1faa0ff443c8fe30d5220b40df85dd0d3a1a7c10d80cf0c62308c6cf935b04f2132c2668e3101b60fa2067c69d0d3e309c6d1827926b638c426584cd01b600f4217409d8d3a06c404486850d86024c15e85ff09ce0b4c09888bf1f9a18542318629091e12243448fc1075a033c35387a5106a397437b843d0a9618ba044c6850362024c36182bd064e17fc27385eb013a3f8c247864d1d2612242428fd508c61a247e08fcd075a033c3d28e5d0872115473382a50111033e7e08fd5052228a41fe95a11f62014c0bf80ec813b17ac2d386850362024c36182bd064e18a430a80cf25c220bc3fa81c3013a18c46a1409da5c220bc2f5869f11de11e404e8b86838755540e140cf8aae17ac82c85eb0d861a143148615057a0c9c067809d854a0a8c733809d1e55033e3fa85eb0d861a1431486150d3e022473380cf11de11e45bb40cf9fea027602185eb04f209bc7188f4f019e17847e08e7d07fa01ec3809421013a06ac1e140898d0a1b0c0b9808883c3078431b862b1bd5024e0d880610a4a3f8c405869d055e18dc31580931bd50abe2ab8d6f0c6235ca0f0c3c51bc5070e0478509018906fe13a8f2a83630bf40d1c1a3100d06be7ea8e31018a5684406840d1f61068e286808e831f0dbc999413d86d20c1c18e87730f2a0e142ac813986d21dfc3ca8845266605441c18fd301ba15b4220410589d20f82062c0c50682041409e8d250272031435a8863247a0d6c38a413d820a2da44318105000e2f9c65780c5027a0ce402c8519073e142c1b382d7112e18fc3f78c4e827b)) (q (ReplayFast.packedGroup 6 0x508437f809f0d3e024c789805b015239ec05a81ab027d016e789957f00b606ac05a8e4901ca070476880fd012e3ccc12e85ff0a49025e164887904563d0c7a581e50335016e34e869b0d3e3eec02d8ac88127009c36f807b0e0e1bc40498097004e1b7c34d80af06fa0b6c14b809b041a023a04dc69b0d3e03c4144409780f61c1c378870128421a6c04b813501a5025e73b81bd012e026c06a80d90345024e03d87012842009c34d869f027e06ac049870f01360a6c06a80d990f23c82049c69b015e0e4406c40878d8a1af4361869f1e9e3f8c04386ff128601ec733803b01260242043c063010e3f6c23487cd076a3b9c0f486471d89021e36286bd0d86245c2458f9d010e024401d807b0e0e1bc434e869b0d3e02bc1be82db052e1124a20811b86563b12043c0270d3a1b1435e869b0d861a7c09f81b90392521c15b82c905ce02ba037c06f0d3e23bc0138011008a1b7c01780030d3a1b1435e808706fa0cfc1d182e106be1da4183942f1b8a01ec01d803f063e1dc43be832f292a3bb47398eff248213ca043c087100d01be0138011008a1b7c0178003005201bc1be833f0722046c14b811d05c21da4a17894300f600ec054411d8d3a1a7c1708769285e37144a1807b0076036473b8e8508920cac0aa8e6c8237009c36f80630d8a1af436182e30ed21d94a17894300f600ec05480d91d223a141958117012239b474a808d0a02056206cc69f027e05bc0e48e3d06563952054c69f1c92024c73d4039807600e401e8e7701523912061c0391d96250a037c69b02450116022811b00ab06246fd4045823637ec06c80551c3a000c0148e0f00ce004471480e1005e1a7c920813f0356011471680c31c6a11ac037845108be38946fb9537022250e40e485291c0603e40839019115d030e061802f002238a40148e0f00ce000c02a8e1d01b2046c6fd869f027e011471681ab1c42119c10489171bee38640e482571c0d030e01780111c5200a470780670006015470e80d9023637ec34f813f008a38b40d580270d3a1a6c27b827b0a4206e42c48599052e381c1a5943f1c3101be06c8003002238a4070802f094e1f0c37882e106fa201a022c1ab08d201bc70381c91bee117c02280c282371a6c043869d058a38c206cc0030022036471441098436019c34e869b0d3e04245f48bf104fe4d0c08e843117f20dc48c041098212138c52d4109824e046c2274087805e021a06cc6591c61015671880330052383c34e84f3076205aa017c69d07fa00bcac48011005e38a42058e30805f004402a802f1f5a04247ea4093839204fa02ac483006700a406c40038022009c7c08e15000610447c440038022009c7c08e150dbe00a402a80030232062413d869b0bc61a7c13f8233116d000e00880271f0238540148f370dbe015434d869f1d02000c019808701e100ce0138e5100661c04a10942f0d3a06ac3478b1d01aa0a5c7ba8f7d076605c40ea84f31f0a0a6c23483d30d6e3dc2001c02700223e0470a80291e6e1b7c0018087819e0312001c0271d02015434d869f01e2009c74080330e0a1c7437f809f274650bc03180031d620cac7b8808713264ddc76b81c11ded021e01381ab0d36178c27385210b121e7477b921703820e442cc8a4d1dae3e142b4824a800723140d580271d02027c76b955f01fa03949b58f7103c6045c0cc84331f0a3d5c0018f8c80ab00cc38094210dfe018c013815d00aa3a040b281611dee3ac49b58f71022e20847c2405582ba009c34e869f248204fc0d580551ca220f433a8f7480ab057434f813f004e50e40e481071dee058c7584033804e1a7434f83631eea00cc03d94910076057474092410ce900ce01383631eea00be34e80928053004401380291f02021c01782990b023d8a017c027002200a47ea826b0d8a1b0c62c817a805307141358029052e1a0c14b869d0d36068c0d78079005e033c34e869b0d3e079c1628e7726ae01540a08eed020e058c752402f804e00cc34d869d0d3e029c11d8de90cb2194c7c682cd00f2099c01780cf004e1a7434d869f058a50e474041af804e3e2479582991ed100a62c0826b004e00440e286df0d8a1b0c159817b1f123cac7b4802907fa56840d78e7d1fc63b547e64029804e1b14361826b056605ec01481c482f71a7434d8033163500a601386850d863e24795817b1fc60b3401441c584d638c4019869b0d3a009c70a80111c5219646f4869f0d8a1b0c7058c59276105ee01e869f0cae23bc34e86f92a5208ec3848d9f0e561544684413b804e3e22043c26b1e49017e0b9808f0a2e201a019c6850d86018409d8d8e802300cc0428011004e1b14361805f02f611fc16681c5010e0aea0e2c05f0d06017c0bd82cd08fe18a401980850022071404381a2838b00cc34e81c503b22e942fa8bae83b31a7496e889f02e60dbc5a441c58d36098c34f8bb1167e0c1c3ed884e8387033c05741a3804e0a6c7288e45053239320bdc05f0022009c36286c318b20044019805f0d0a1b0c0bd86830c2d05ee013869d0d3601843708b1b11fe3e3479782991ed9017e00880d8806700cc02f841d02f611fc412417ba74e0272019ce31018a017c008802704f62004019940b192e055a0bac3d91f5d04c6165827a81e71a6c2cf80f302f6149a089c69b0b3e4c4a079c69b01e61a442cf84c10a3a) (q (ReplayFast.packedGroup 6 0x11401b820d182e2e5c6e680290d5220bc643942312720d42024c08f1ab60184a42801d000e0d5436e820d13c62fcc0e98c7e808b356c03080bb04660dac7cd854880830dbc552818f28a21b3c080832e807716bc02b403989360312019c3cb018900c641c876d105e321ca6c8f2d0b2652da017c0dd073100a6640803718f9009e6d880591b6500764118d370ab62c1200cc007184d005e30e8e8c80230044002d33d0706176400240118d4a0b4c008884f0fd60b4423b801581ba077c1cc401184c617640408233235500163cb878127f9000e00280270d7a1b0c3378011000a000c210801c8023004400280030d3a1b1435e869b0d861a7c0bf804d0a4613f403c8fe31f8203b44f680f30122075c00a40118022001400180270d7a1b0c00b866f003200a41fe80cf011e16242cc8039006600ec01780308077009c2eb8f78805f00cc001802f1d7209cc2ed8ea8805f1a6c34e82c5005d00e600280271fc63b147c48fd51f823c3403281db1a120384233872b077d00ce00280031f8a09cc2ed8f528063175c780402f80ca195400186c50d3e076c2eb8fb91d1611ac229815b027d00a600280270d861af4337869d0d36031403c8fd501a23f0200cc0ef0b2a31ca00bc01100061a6c21084f70322148a008c0030022005c214833301e90046014802f00321a2400880c5000a009c35e86c30ce61a7434d80791fc63e247ea8fb10cae15ca017c005004e000c1fe842708423e947e08f791f8a3ae47de8fb906ae195403281e901c20f3c22f84531cb500a61f2800500060076139809c8033000c35e869b0a4614740c685a2800b000c13b80050006009c35e86c3085219dc0c88019005e1a7434d869f058a3e24795801d02860a7c54c8e66803b001400180270d7a1b0c214867700321a7434d8191084e10841628f8904e63d3c7e08fb1074e012401795731faa119c0708f2b07fa1b141598879021211447e64019811e00bc00b800300321a7c34d804f005216640868d5a8033000c13980050d8a1af436180910842023200bc191000500160018191003203140178003004e1a7436286bd0d361b0c34f8277009a0a1c15d8ac9002e0bc473b8e81053e09cc0028091045e14ca00cc0c5005e000c013869d0d0a1b1434d86c30d3e03ac0c582770306020c00c804d003a014c15d80050286068c164828f0c261c64240857f0ed601e40768fa4800b1b0c01386c505761a7435e869b012239dc7408e89000a16f414f8ba2805f000c01781ed031600c400180730d3a1a7c2878da31526309c093816d0e72517a018c02f0c520f9c96e8031006607ac0018277004e09cc7c48f2b1e9e180c214842100ce086c7d88fd51f82012c0708469074e0edc1e4832b01f205dc762403380621aac41b8737005e000c0c581ed00e6009c34e86bd0d361b0c2148677058a05b40f340318c524b74001802f031603ac0628083003609cc0bb85f302363d3a017c003032200a6013943f0649005e001869f030a04fa008c0030d3a1f7a001c003002e00cc0084017805e005c062958f005100be0df8017802e1a6c00884f70b2a147200bc0390d3a0f640088039022600ec062802f0006010420780451e1a1a7434d80c50ed616242078403007e194401386bd0d86035c09d866f1f8218a40188ec502c601dc3a4870703561bc400b873104d64b7406084431525011601c80c5005e000c008803b0082103c0898f0d00721a6c2938189018a00bc00180110076010420786c50d7a1b0c048803b03be00e434d852702ba147427386870d02092406d80c5005e000c0088041081e240c37f93a329ca3b12020c1131dfe1a0434d8687008a09242938833031203a474480411cb10116022805508de39f47d4405582263bfc25784b7004e3dd4031865100aa3ecc7d8808504ae17ec7c84055804e1af436193d2808b055c062403b807200bc7ed80c50d3a103c0ba40398022000c019c4b1011d00be71680331bfe07a400880030d3600e4470815d005e0ff420e84231c4238742758473124a1ea498c94e500a900be34d851d005e000c34d851d095e30ea01cc03300221a7434d8689083a03141ec8e1d120e38c2019ce2d004e385400880030d7a1a6c361818111c2139c27e8e2100d211cc017852707fa12d4211866f1c623874042892508361eb470c81eb077e0374703857f059a176c707402f80061a7425880c507b200a60d88e308023000c01395a2800700bc06280cf00de009c00880450dbe00bc0628003005200e4019803b00f61bfc13d80630d3a1a6c34f823300b6196432b8f0d02ca178c13f80ab0e823ffc549405b8d3a1a6c34f8f071faa059432a80f10bc606ac02f83fb25ba2a4a019c03900de009c00880450dbe00bc00180290d361a7c019805b1e8e3c1c7488ecd020e3afc19481630bc64d1c13f405b8d3a1b1435e86c30d3e196432b8f0d01223d3c7f1813f1d9a06e4a439507020e0aa40518ec51ed20cac0b1808b1f3a14fc7ed4039808a00bc001802900221a6c34f80391e8e021c748813f00b606ac0e48f250e1e3982043c01100721a7434d82c51fa9016e01386df0d3a1a7c09f81b90356072414b80c31cc100e6001806f0cae19640138011008a1b7c031802f00521a6c043803900f61bfc02d8f53015e0e447d0811706563f7c4108ec880b7009c36f807b0e02) (ReplayFast.packedGroup 6 0x1504002404b82e616ec35281c3002500ee5998bcb176e32a45fc400f8a2e004a004c00f2a6a0024007836900761b3c9ee81c7108e0b5c559800704be06b4597403b8c5200ec32a805280774e5487887970abe20c47b794a90d5217d455994d50291003e1d48361001e17d400394010d5238fc1c5882f03da0d6c3fa80c70159003e44083a906c2097c025838a8007000c141800f067e1b7409b810f009a0aac1c7848c801f1b740018137050606a402a8515007602ec389800e80770954001c355067e083408f8341000e0df4001807907b20a1c0388491011a0d54003820d050e0f641a08071130e178c06286070bee111a001c07f0abe0bbc18b835f000e0cfc02a800300c23bd40b988da8007083436e833f000e0bbc001848d00d60c5c15880a300fe22ac01d857b014b04c4065407f8dba083419f800705de000c246806b062e22ac0fd92f280770d046ad4003800610a4979400384e6249c1aa833f041a0bbc18b811f068201542af864b06da01fca9e835f000e083428484210d46000c05285e3130e23fc01d85e9058a1d74107912c807700ec6db815f23e902960308ef502e600ec6d186191525000e001804e813f27a4999409d861e2bd204dc2bf0ef101ee1ee95050b5e01ea035c35b00d6541a04bc2850189025611d826c8007000c2dc40938006094a048c0030949023600189228117000c14a4087800625f2040c0030c8901f6001872880f7000c0854077800636d2039c0030cd501ae00182ac807745b48c785e12331004e00386a5002600ec05740138076004c062807900d604642fc86a9105e1dcc99a82f70f4101ae001808f0786081c0ae85f9001201dc035843529f6064c05286a9105e20b441c8c870efa2ffc03d8557176e01cc630407b80060f0c04780090d66191463885f90d5220b496c8227240201ec2af8629012901ee9018d5880ef06cc2fc86a9105e01dc5f4847916d501e606280130076116a03bc3cb0bf201f2031c6ab060e0da4417882d10721dcc96c877d0eda48047e9940f272a0e1431e834703d20b5422040138076018c00383c3111606ac0ae807711ee309c1b486ab1dba4d3496e882f105a20e42af81df08ee321c96c876d272a037422093cf0ac6302c002814500262efa03bc15d0d5620b441c877d110201ce84c932b008e0c1c871876d249e54e41b4934d1e764e54991847703be177413280dd0742037c9c3406f88ee1102031c03b0082016e003849c80831aac416877d105e1dcc46b8041052e016c0bc8a3f0041016e355882d25b2220c5238fd324061132020c8d706321aac417877300b606ac41c876d105a4b640208883084a29cc5078a471fa60e0c96e8edd03be0b5423b85510881010635588390eda20b43be882f0ee605e40108e5f1032057c99a403b866a00ec19f817311ae05cc020805f912629ca020c34502e61aac417877300b606ac416877d25b2321c294808f0b1205e4183804118d1016e7dd933480ab000ca5140458a96001201dc335007605cc0628c23233a20d437b8c27072e2fc201dc003066a05cc01d8b3b011e0114359861d136e2ada022c335184e01845f986a9105e321c0cf8bbe80770cd400186db02e60d4c31288df0959007630f822116450016002801d12f100161a08004803b001c00e9384805318b45f9401d803a0d64002401d85420072013c5f1018900760148045290a0014047801d00b226e46c48127027a00ea00ec08f003a521401383151b19009e0028029024e0114a42946104261dc403392d90a1604f49008631004d01160478005003a08ec022851528860312022c7fb0eb63bbc19d832080630c1c1b48774803b023ca42801d1192162401480310009007600180050dae0074035835b06fa011473a818727ea0b02022c0451ab252140148d45051a355a022c50b000900ee2858db080632dfc093813d0a162e32014c30514bd004606e8436800b521402280291ab6007400485ff0062004414b803b19ba0da402d86a90be603140038c1500aa00146e1805785a6005a02ac01d008a356c014800900220a5c01d8031278a3372008c031002231f402b805e8023017c01880630022015c02a40638062356c014825f19b9017e0188d5b00520024022801d00762e52008c3651ab6011400e80111f3647ac37a8233019900460148d5b0be603141b2830900620024022865120ee26e40084031800601146ad802900121874359801d011e19144ca803116aa23245a3823f167100c602f801d008a356c01480090d661874047899500c60c345e785ff0ca24b84018935c80c74cc46ad405f9ab600a40048045003a023c359861d132a4cc45dd405b905e1dcc0228651005233740038c7d182a3bbc184803080af097c6ad4055800e3052024c43d08c101166ad8029001200a40248ce1008a372c6ad9485000e305c4df823f1901012601489791ab60124a4280538d5220b496c9202809725d49f540498bde356a022c029196a52146ad8007008a032460b404586d2356c12f8007008a06dc59c93eb27ba02ec3ca862904660802022cd5b04be001c16b8b39035a02ec42382332402195426b4029805201140248dc3003a0834014804518fa001c60a8d5b290a0d541b780c71c95012601493d1008b05cc6ad4029803a00a40a3808e805301246ad8061003a097c2dd800706aa)))) (q (q (ReplayFast.packedGroup 6 0x5c0668073060e02541ad81ab011e15442ab8063014600dc08c8127024203541038e11018e064c3bf884501d602748098e5f1fa60b6431a8240806f0b7c3b892d92955005e0478055002e01bc02b80c8802f015402d800700fe00dc07080bb002e08ec02584a30b8e228c03c82d30c3a3a340774055800e02bc05d801700aa1ddc3b8873d25b24e6c054803701c2155c064854b01ea020403180b50476128c2e280790c3a07d202ac0a9019200dc0708eef0476152c07a80810149005e05d80070192005c03f805700de0154101807080af02e4047854d01ea020202ac05b00960a5c02c80e1047647f4451808f00ae032a00bc06d0192005c04780810a9603d200bc08b014a016407080d1011e0f34019808501aa049c98387770ea2005c16988a300a9005e00b948b00f218a440f805481170f04119940d01c20f340564085806e145c0424073800e03b2035c55700c501862ab80aa80070cfc0014045860e1faa014c62d1d064dcca4b401b853a004a001c06b008a006c014831725e60d541068003000e206c9ff84bd0852142405080732a0d0116014831700364bcc1aa820d0006001c25884b708e204ba001c3410006032200dc341000e00a42af80c900360c5c1af881b01e6064c030804516820232030d335117a1dc44208060810b00cc070406b86820322014c029068201ac049808b05de0bfc04282fd0682001c01d80270a22313404c80d280530d04003806b05de0bf400d861f00f2030c2d580a700520984066c04b0153155c02a40a780de02962ab80b4812b155c054409380d6151417e83410186024c40b82fd05a60d040524093812a024a052c65d01b1025600d89cc81270d04003807f068201b600380ae80d70d0417782fd05a6001c070801b00d6036c05385e9019a0252035c0e1003601ac06780e100da01bc1e680b480db169c590406b81c23ff43fa8817012647e4035941f00d9024e022941f11dd006e1a0801b019100ae1a48f40803704645d980030dba083404985a301d2006c01585090a16143454c80d901aa0bcc0138414805704645d986dd041a024c2d18003280a2a6419f802b01431b7410685a311560e3c1a081fb0a4500ae08c800317662a6419f820d06aa074475586dd07460d0413785230dba083404985a30956107406a8119082a0ba45d980032936006c32682c503e626f40b28161005646ba049c119041a0d540018bb30dba0cfc05083a301c60d0413c80e708fa121c2be80930a45028608c820d00062ecc1c7835500e5024e6e7842a80e72a6440d837b27520b2c4f9827a8037046400188ab1766006c17e831728a6024c039940502621572039c1191766006c17e8317115601cc050853f0f6501ce08c8bb300060bf418b881b2751006e08c820d06aa07440018bb321b6500c00d80a526a201ca052c20d21b604645d980031532501425784b71156029418b4123aaa2211a077c03501c100a601480ee817b0ff405e40c58826031208fc4050189047620180c48237101c0624117881a031203ac0750189044e20880c482231024062410f88160312086c4010189042e20780c482130fac06241078bee0312002c5470009040629d800481fb14f400240f989b6001207ac6b50009010e021824e81e7000c10240f188f630ea043c003010d03be03c808d04460112045c0c9011e152c1aa808a81db01fc057c557015d022e045800481d70da43ca81390709039601e948d0532087415a40bb8156155c05d40ad847602d2044c1a1000901e603c855701590026004808881c300244c340db80122c6a06cc0090c0d0266004809881ab00242f140d380120bc2068c0090515033e0049342819b00241074071801201c2065c009042d03260048ba68187002447f40c180121fc205ec0090bf902ee0048cce817300246a040b580122de2057c00917ed02b60048d708157002465f40a9801235d2051c009131902360048bc480ff002460340798012369a037c009171101b60048bac80d700245d84063801235e2030c0091941016e0048dae80ab002462f404b801231ba022c009186100ee0048daa806b17b4062402b867e0bf404782e905f6002404480070a961564002833106aa0f5c10684d909ba50ec0a6852280530024618802911dd004e2a18004801f52a400240098076003c025805f00962204004801300da012c5594013811e00d40158009009600841e1835b18d222b402286a70026249c2f78d9e808b20bc41c80c70eda12ca007c02b04be003a020c0dd00dd00ae015803b81920022015c009009600ac5c18da3133e00d466483c30356023c2c48062806b023c025802b18d2368c004836f26921aac4178c8728a206d45848355041a031a015c009009600ac020800f801e023a015c33f009600240bc889280130c8c0038937011e001c02d825f00562cd402a88ef00122fcc31680b9070e0b4c16b835f062e0082004c00700aa23bc02d802b028e0084004938480570114047805b000e0154477802b0abe505c5f9803b0c525354727811100b622eca6a80bb006a447c12c814704be1a9477c80bd275202bc1038d048077016c047805512c600ae00388ef005600ec5f9402b84b200ac12680ba80771aac41c876d105a4b6412f800701723a0c169835f062e155c01d405b800e012c24e40558096023c01b805a80a7) (q (ReplayFast.packedGroup 6 0x3f4c1c281050705011e3bf87810ee6321c3cb8456800318dc31886290002011c03b809900b9011e02c806120ee016a005c07d00b201fa000c3070c620da402380650002002c05890e30f8e1e0412187970ea624041c140478c5218c431b80b900d20da4183863d002a4c8c72f85dd04ca17642f080bd03d200bc3ca87970ee652943cc831d261603fc02382430e9e0be49d183b507b6539403a83ab018900be1c2802f070502e618386370c7a18c431480b9017502f628d802f21e102e602c836900ae026450788d1017102ee1b48057017602f483b8a1311b202e205ec05706d2274c05c8a8e8177015c1b48a9513b602e600a933280d301a46de8b9320ee36e2034c05901322e42024c30701060da431e86310c5202ec02485d9065a00544d88099118d0126041836901760c1c31b86310c5201241c187950ee60c7403480b9024e02645be406980ae2a0c0938d808093020c318863d06d202ec0348067002a397c13285a7060e18dc01783850a361e540f48773190e529418e80ff0092015c63b8a8329ba0fc409640498c7a020c1b480bb0c6201a403380151cbe00bc28d8307070a1e543b9831d0b4e52940188629009202642a98b6c805f076c01740158df61e0442687970da20e1400a838280d3169c1838369008a0cb416881df0f061e043a687970bce0e0c034802e8177169c183930f06e61dc42ec92d281730164044808300ae001c04c827f150229fc506861d047619bc16993ac816b0c1c4228847109a1dcc3c0876d063a544472f40978856025a00ec01d016702cc08f8113201902ce80a811b231d02be057810f021a4a8a057d29f023e4a72056c0ad015e043c08b9086815f420c08592aa815b4a7c83e8113254102ae0938094809311dc27481e901fe1fd411e82370a563ff42b883ab07921f8a006c5a7015608dc11e80dd015a08ec1b48307015e019c006806921c60ae4427877f0f0618c431b878f294a1d3416e898b0bce1d9c3b786f10b7a00d472e872b0b1a1384295870b08960122057c0dd0156077c18383990776480c38e858d108a211c0fe87730f020c4a056c1df060e11dc2b39201108a211c3b994a50f024cd472f815f01be1d2c3ce40ab8b4e0da418394551fa60b447a08f230a3608dc11d823d108a019c0ed80dd0ee64cd41a380df0e961da41d081fd05ba125c2614041806251543e38505275a077c032804081530fe405f843e814f4ffc1fc40a58076023a021c0430f7a018a004c0f70011000e00184248147000c50340a192a2002204ec89d001102661228008805b00b4004409580061eba049ca270011023636b800881171abc00440898daa0022042c00319dd020e0018d288043000c01040818006252203fc003128d01f6001894c80f3000c5e54077800633c2039c00319cd01c60018a4080df000c523406d80062f52035c00317a5018e0018bd680c3000c67b405d80062d5a02dc00316b5012e0018c42803b002402e808f0012007428a827322d2464c2ec91950bb63c0c8c5401d801240448c9801d0a2a042c1ec9184803b464c80885bb00b2012c8bb801d00c6462c2ed916904d6160402d401d80b2464c030918b0bb6175c8b49195003a1492030d01123260184004800300b2012c8bb85bb0686464c80884190a2a26f48c28e0d0e0e1c9405e8655232a12240ac86492a120732031c0532326018608594992309016e8b180e522e5014e14080088097464c137827522d221fc025804f032a17648ca404f80060c0a025c26f22d20b942ed85d9231626748ca4005800e001404740438006010a002c003000a010e1b494a6803f000c3d540058012142c004834304fe012c02a801f0a96014400d91d7000a022402180530b3248ec0b1815f2106013c8be405380121b5c2d1805300b6197c951404380121b5c34b80fd008500160048343003e09fc02580550a96014400d91d70aae06ac36b921504961d1405980050d2e0184021c5a30416010a030c0f90202212c9538a2b25450016004834304fe012c02a854b00a2006c8eb92ab01ea1abc00980050abe1664216865f0da248ec951884502be0434381880922fa4a7c272924100f619e41348152803700241a188c51042006a028c00306e9007e0048003068604fc02a804b04fe01440ac837706f208440e68279009a09dc139808311aa007c1f9806100c6464c8c2810d2315018e13f81251841018689891cf21ae46e48e091dd024a086c019824680a300241a1813f04fe012c8be81251562053c0ac91d68087002402d92a325563e6435781ab00fa01dc24492ad0086420c0b0810b22fa49ac94f4043a55609e40268051252e4444021926280b74aac0868111253e180c841404b80aa0024001834304fe2fec0a788f30dae012c557802b0abe15a42d1800f032e082c8f791d706f217ec1ca91f1239e19c432a8c0480af0d6400440558a2a0022025c003000e008413f8369029e07c440c87970212554201dc50b001100de1c08e388007000c0474009811e000c0044017898e1c32004c0c900e606ac00b8307019a012c01d805b0042023c2c4805506b600dc08a82d305b2018413e805700f200241a681ed06150186a5b91fd0f16321c02387810f2a397c07d94d880af201431883a480ab0c54037404b802e0254066804b00c201ac2ab80b50c620a4a025c0610182) (ReplayFast.packedGroup 6 0x36140a78dad0232057400a8053004d00563c08797004202540288c71070a476402381ed2a5610d45c54013800a003c0938011014a3614010896b18e100460078005024e00840088013002a2c2c0528d80802b00140078127004202d490086d108ee0c1c4d1877f0f021dcc643879706360e141c181ef03ee0e6463d8c6c802700440078005024e008405a92028023003c0558004801f010c0478055011e00ec0078013011e00ec0088005002e527c00d8063029e03d45e38051061a476404f808b0cb200548eb40178026053c047803b00220234002802b0abe15a404580f50036168c00ac15d00a2002c8d291d923aa059408690230432474a009c08f007600440028119182230345fd81251562020c0ae8027034e2cdc1ad828702b21052008c15d011e00ec0ac800f00223044013814f0212476405391e88023023c01d800f02ba05640f6801115de020a008c14f0025003e6178c0d000204240a781230d9d0016047803b000e00440078bf3008624dc0028c0517f63a0c4238781194e2ee2002c08f0076001c0088005001e2fcc0218937000e155c5f5854b01ea155c263814f0eb215b42b7895717ea01e4474809d1d0651945f8884705b200a48199550801f023c0038011000a024c4ab400580220b3c029808f001e4e0c027827905a6001c002801102ba00ec0ac8015003201ac6058369029e56948ec811120450056008803b002a00cc0838017230e1054709859f0039005e0ae924107be0fcc22380b7012d0056604801f18022fec0838e7e801f00140038011001e008459a8c09058e3002007c005000e00449b08011000e00140ae8107002a0f7c8bc854b011e006c01d800f2269005608380330022461c94d80a5000e24848f0800f801e0b5c222400f829e020a002c00700a6004449b8011001e0054047803b02ba001401c801700462fca00bc6b3137a187c43f8277083e02cc045924100f50016008800f002a001400b8bf3005a362c59a402d8aae008e6c58b32802f187c2d7838929e9005600880210aae01e2009c001004e04248fa8f0323d1003e047803b002205740038c2f180a30340368bc3098e0d94028814f0a963b942ac830d04a2006c2af8ab90b4a44ac00785ce8023004401080130ee25182009c01100420c1c3be87d5011e00ec0418017029e217426380148023004499a87710efa023c01d8013029e25ac72f8c70802b177c2784013a66a1dc496c8d8524063602008d3350ef21d5c3b8877d060e152c04785510076004c27284c721c6244c99a87730f2a1dc43be92d91cbe3f4c9008369029611dc1c180110709004e04793350ee24b6426f8055002600540009200802b023c01d891280271de439b87710faa053c278811d02d1002e003847b012100060038015000218dc318862917e601b430e800b0046028a005c015000218c4036863717e618740448629005a19b4337800b04de43e43658012802b0294000800700ae09fc02983690c6218a400a8c0d011e053c084808d005655442af85690f2e0e140f685a3003603c48f480251db10056000800700a618dc5f983690c52022430e866f0b6a09bc009c05102f9003627084df05ea0c72000c001001a176400980310b4e0c1caca93750ee24cd427180208027003403380130002169c183863d0c620da400a8e5f017a00bc3ca94a509d20294024400d80020c1c02d83692646084c022877f0f021dcc3cb930b070606ec006405b80020c1c029802100c2012e0198035039500c601084c700c1004e0008307261e08ec3bb87710e7a1df4aca84a91d0e176499184df0041000631b86310c52004c0188077010a022430e866f0cda0bac13780010bb2178402d802d00164b24365837b02f9002e23d8e7d07ea0ef430a40018062004c314863100ee18dc04280890c3a19bc13782eb0cda0204000800b0d96141c945400b86f649f2000c031002618a4000863100ee18dc042805700de022430e866f04de09e413a866d0102002c31e85d70baa012c11c823500b600b402e8061814a020a02ec30709ce2174054877f03e643e4a5280750ade1344269843080b701dc30e8023054201ca025c3070636414492c877125ea1df492b885d02160be40414031802618c431b805900c218a488f827d00621dc49cd9563009500c6099930a802718dc318801300ae016c183877106021df4018932280b70164985823310fe2a54a30880a806318f400080670bba09940188e5f06d21e5c423838507063f4c16a81df060e163402d93350ee21c34274852b086d016e0af81bb088100c61b483070efe1bec3c08773294a21343cb930b266a03fc7e98385070608e40ef82d507c610c438f84d109aa16342b8401386d2000418386370c6218a400993230f02011c3cb8c91191e0e0c044861d12bd004e1b483070c7a1774009878b190e0c043c087951cbe0e141a3805a802718f400080670bba00c402b805d054e558c009829921e1017631e800100ce1774018826300a20da414b83070c6e18c431480b51fa6004c6488c8f00ba022430e895f013d004e2af8369060e514463d81930f2a5294a6e84c5002501766488c8f18ea0be410a817c80630c1c18d80310f8e51549d6877103be0b549cd870d020613a41e881f9086e14dc264945118d1016e1b483070f161d7c64383010f4621343ca933501fe))) (q (ReplayFast.packedGroup 4 0x49c18384c7029e230c39a877f0fae05a40b3933310ba13bc27880d707de0f4ca178867007a00fc04d831e80070c1c5398a9300de220c0018a7f00024f74900884f098e2114423884d04ca51dc3b987810f361db42d685df266a05441c284ed0256048406e856d0861005600a800b060e004402b8a9300de000c000850527ba4804427823305a6211442682630ee61db413d9335070a013408c8fbb03da073c0c99013054d0056008800b002a005e01080131b4500560058011002a005c0528dba802f002c00a801300c1005618384c7029e04244618228801b51847b58033001a1392009c0011d4d002e047800500b2014c01b83d900ae00ec021805125423e4c045802524ee004c00585db2539004e05683f7015d004602c8004801f03d4050400580ae00144c48011011e16240098005000e09fc00a800f046604a41c68040801f001400780130022005443f80171b1621da00bc1a514e90056007808f000a55b4346809d0771004e0028012801f00440078005000e09fc009808f0076262402f85890356005452d8a5d10d20c1c1b484c701d64b8ca528a090b52024c53240158b1206ac2ab887114da0c1c1b480eb25c6282c049823114e9004e010855700e1004600289aa801f0ee4002c007001e00140ae8011033a02940098005024e) (q (ReplayFast.packedGroup 2 0x1402b800106e60c445c58087011d0026001805300ae002c00680090042004c0528d84801b000c029800b001a000c0298057001100360938035060e0032000c0210b4e000400985050022245411d84cf001e282a008c00128ee5202001c01100ae002c00a82f90006006c00c8016803736ec00980828033) (ReplayFast.packedGroup 0 0xe002c183800300a600d4004804b0b4e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38682 : (runProg 6 (evenMask 217) (s38682,get4 s38682 0) p38682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h23 h27 h28 h30 h46 h51 h64 h79 h84 h92 h93 h102 h106 h108 h116 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u115 := (R u51 Z2613 51)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u57 (R u51 (R u27 Z3033 27) 51) 57)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s38682 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3789,Z6734,(R u1 Z3 1)⟩,⟨Z783,(R Z4750 u127 127),Z7308,Z783⟩,⟨Z1821,(R Z5376 u106 106),Z1821,Z1821⟩,⟨Z2735,Z5964,Z2735,Z2735⟩⟩,⟨⟨(R u84 Z187 84),Z4024,Z6850,(R u84 Z187 84)⟩,⟨Z1041,Z4872,Z7613,Z1041⟩,⟨(R u71 Z2016 71),(R Z5563 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2949 121),Z6126,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4306,Z6964,(R u1 Z398 1)⟩,⟨Z1228,(R (R Z5011 u102 102) u127 127),Z1228,Z1228⟩,⟨Z2233,(R Z5652 u127 127),Z2233,Z2233⟩,⟨Z3352,Z6322,Z3352,Z3352⟩⟩,⟨⟨(R u108 (R u92 Z582 92) 108),(R Z4528 u102 102),Z7145,(R u108 (R u92 Z582 92) 108)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5270 u106 106),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5758 u106 106),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3575,Z6514,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3833,Z6753,(R u65 Z24 65)⟩,⟨(R u65 Z840 65),Z4793,Z7412,(R u65 Z840 65)⟩,⟨(R u108 Z1853 108),(R Z5402 u127 127),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u126 Z2807 126),Z6002,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z284,(R Z4081 u106 106),(R Z6872 u116 116),Z284⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4923 u93 93),(R Z7774 u116 116),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2048,(R (R Z5586 u93 93) u127 127),Z2048,Z2048⟩,⟨(R u121 Z3047 121),Z6174,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z450,(R Z4405 u93 93),Z7038,Z450⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5040,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z5670 u106 106),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3390,Z6378,Z3390,Z3390⟩⟩,⟨⟨Z632,(R Z4566 u106 106),Z7189,Z632⟩,⟨Z1652,Z5299,Z1652,Z1652⟩,⟨(R u108 Z2499 108),(R Z5777 u106 106),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3635,Z6598,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,Z6782,(R u1 Z40 1)⟩,⟨(R Z886 u20 20),(R Z4827 u102 102),Z7465,(R Z886 u20 20)⟩,⟨Z1911,(R Z5517 u93 93),Z1911,Z1911⟩,⟨Z2854,Z6040,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z325 71),(R Z4210 u102 102),Z6898,(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R Z4967 u93 93),(R Z7821 u116 116),(R u71 Z1163 71)⟩,⟨Z2081,(R (R Z5607 u102 102) u127 127),Z2081,Z2081⟩,⟨(R u126 Z3203 126),Z6216,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4432 u106 106),Z7057,(R Z490 u106 106)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5222 u93 93),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R Z2342 u110 110),(R (R Z5715 u102 102) u106 106),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3446,Z6424,Z3446,Z3446⟩⟩,⟨⟨Z680,Z4644,Z7222,Z680⟩,⟨Z1712,(R Z5336 u93 93),Z1712,Z1712⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5816 u127 127),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3691,(R Z6646 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z88,Z3988,Z6809,Z88⟩,⟨Z915,(R Z4852 u102 102),(R Z7520 u116 116),Z915⟩,⟨(R Z1947 u54 54),(R (R (R Z5541 u93 93) u102 102) u127 127),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6082,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4252 u127 127),Z6920,(R u7 Z344 7)⟩,⟨(R (R Z1207 u20 20) u23 23),Z4989,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R u46 Z2143 46),Z5629,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3318,Z6272,Z3318,Z3318⟩⟩,⟨⟨Z548,Z4482,Z7089,Z548⟩,⟨(R u27 Z1554 27),(R Z5247 u102 102),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2402,(R Z5734 u102 102),Z2402,Z2402⟩,⟨Z3524,Z6472,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),(R Z4718 u127 127),(R Z7270 u116 116),(R u7 Z716 7)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5357,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u51 Z2632 51),(R Z5852 u127 127),(R u51 Z2632 51),(R u51 Z2632 51)⟩,⟨Z3750,Z6708,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3803,Z6739,(R u1 Z7 1)⟩,⟨Z798,(R Z4773 u102 102),Z7325,Z798⟩,⟨Z1828,(R (R Z5381 u106 106) u127 127),Z1828,Z1828⟩,⟨(R (R Z2743 u54 54) u61 61),Z5972,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4041,Z6855,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1049 u23 23),Z4887,Z7624,(R Z1049 u23 23)⟩,⟨(R u71 Z2022 71),(R Z5569 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2954 121),Z6138,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4374 u93 93),(R Z6980 u116 116),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R Z5015 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2273 108),(R Z5656 u102 102),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3359,Z6332,Z3359,Z3359⟩⟩,⟨⟨(R u108 (R u92 Z588 92) 108),(R Z4543 u102 102),Z7152,(R u108 (R u92 Z588 92) 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5275 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z5762 u106 106),Z2454,Z2454⟩,⟨Z3591,(R Z6526 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3841,Z6758,(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R Z4813 u93 93),Z7418,(R u65 Z849 65)⟩,⟨(R u108 Z1862 108),Z5413,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2825,Z6010,Z2825,Z2825⟩⟩,⟨⟨(R Z295 u102 102),Z4088,Z6884,(R Z295 u102 102)⟩,⟨Z1108,(R Z4936 u127 127),(R Z7785 u116 116),Z1108⟩,⟨Z2055,Z5590,Z2055,Z2055⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z6182,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z459,(R Z4409 u93 93),Z7042,Z459⟩,⟨(R u27 Z1355 27),Z5052,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2295,Z5695,Z2295,Z2295⟩,⟨Z3424,Z6392,Z3424,Z3424⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4583 u106 106),Z7197,(R (R Z651 u79 79) u93 93)⟩,⟨(R u1 Z1666 1),Z5308,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),(R (R Z5785 u106 106) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3647,Z6606,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,Z6788,(R u1 Z44 1)⟩,⟨(R Z890 u20 20),Z4834,Z7471,(R Z890 u20 20)⟩,⟨(R Z1920 u102 102),(R (R Z5521 u93 93) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2874 u115 115),Z6050,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u71 Z332 71),Z4221,Z6902,(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R Z4972 u93 93),(R Z7830 u116 116),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),(R Z5611 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6230,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u27 Z496 27),Z4448,Z7068,(R u27 Z496 27)⟩,⟨Z1461,(R Z5229 u93 93),Z1461,Z1461⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5719 u102 102),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3470,Z6432,Z3470,Z3470⟩⟩,⟨⟨Z689,Z4651,Z7232,Z689⟩,⟨Z1724,Z5340,Z1724,Z1724⟩,⟨Z2596,Z5824,Z2596,Z2596⟩,⟨Z3706,Z6656,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4005 u102 102),Z6813,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z997 84),(R Z4857 u102 102),Z7539,(R u84 Z997 84)⟩,⟨(R u7 Z1986 7),(R (R Z5545 u93 93) u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2920,(R Z6096 u116 116),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z364 71),(R Z4269 u102 102),Z6932,(R u71 Z364 71)⟩,⟨(R u84 Z1213 84),Z4994,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2202,Z5635,Z2202,Z2202⟩,⟨Z3322,(R Z6288 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4506,Z7102,(R (R Z570 u28 28) u44 44)⟩,⟨(R u27 Z1560 27),(R Z5257 u127 127),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2413,(R Z5740 u102 102),Z2413,Z2413⟩,⟨Z3547,(R Z6486 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z723 7),(R Z4725 u127 127),(R Z7276 u116 116),(R u7 Z723 7)⟩,⟨(R u51 Z1771 51),(R (R Z5363 u102 102) u106 106),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u51 Z2667 51),Z5860,(R u51 Z2667 51),(R u51 Z2667 51)⟩,⟨Z3756,Z6715,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,Z6743,(R u1 Z16 1)⟩,⟨(R Z805 u79 79),Z4780,Z7344,(R Z805 u79 79)⟩,⟨Z1837,(R Z5389 u127 127),Z1837,Z1837⟩,⟨Z2758,Z5980,Z2758,Z2758⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4056,(R Z6861 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1073 u93 93),Z4892,(R Z7641 u116 116),(R Z1073 u93 93)⟩,⟨Z2031,(R Z5574 u93 93),Z2031,Z2031⟩,⟨(R u121 Z2960 121),Z6150,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4384 u93 93) u106 106),Z7004,(R u65 Z427 65)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z5020 u106 106) u127 127),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u108 Z2277 108),(R Z5661 u102 102),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3376,Z6348,Z3376,Z3376⟩⟩,⟨⟨(R u108 (R u92 Z592 92) 108),(R Z4547 u102 102),(R Z7161 u116 116),(R u108 (R u92 Z592 92) 108)⟩,⟨(R u92 Z1638 92),Z5279,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u46 Z2469 46),(R (R Z5767 u106 106) u127 127),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3613,Z6570,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,Z6763,(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R Z4818 u93 93),Z7423,(R u65 Z856 65)⟩,⟨Z1879,(R Z5417 u127 127),Z1879,Z1879⟩,⟨(R u51 Z2830 51),(R Z6022 u116 116),(R u51 Z2830 51),(R u51 Z2830 51)⟩⟩,⟨⟨(R u7 Z303 7),Z4108,Z6888,(R u7 Z303 7)⟩,⟨Z1123,Z4943,Z7797,Z1123⟩,⟨Z2073,(R (R Z5598 u102 102) u106 106),Z2073,Z2073⟩,⟨(R u108 (R u92 Z3116 92) 108),Z6190,(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨Z465,(R (R Z4420 u93 93) u127 127),Z7048,Z465⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z5196,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨(R u46 Z2300 46),Z5705,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3430,Z6400,Z3430,Z3430⟩⟩,⟨⟨(R u46 Z656 46),Z4609,Z7202,(R u46 Z656 46)⟩,⟨(R u65 Z1689 65),(R Z5312 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z5790,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3656,(R Z6622 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3931 u102 102),Z6793,(R u65 Z64 65)⟩,⟨(R u84 Z901 84),(R Z4839 u106 106),(R Z7486 u116 116),(R u84 Z901 84)⟩,⟨Z1925,(R (R (R Z5532 u93 93) u102 102) u106 106),Z1925,Z1925⟩,⟨Z2878,Z6058,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z336 7),Z4229,Z6906,(R u7 Z336 7)⟩,⟨Z1177,(R (R Z4978 u93 93) u127 127),(R Z7848 u116 116),Z1177⟩,⟨(R u57 Z2097 57),(R (R Z5616 u106 106) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),Z6242,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u27 Z512 27),(R Z4468 u127 127),Z7073,(R u27 Z512 27)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5236 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z5724 u102 102) u127 127),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3489,(R Z6444 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R Z701 u110 110),Z4668,(R Z7246 u116 116),(R Z701 u110 110)⟩,⟨Z1734,Z5345,Z1734,Z1734⟩,⟨Z2611,Z5835,Z2611,Z2611⟩,⟨Z3713,Z6672,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4009 u106 106),Z6818,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1002 84),(R Z4861 u106 106),(R Z7550 u116 116),(R u84 Z1002 84)⟩,⟨(R u7 Z1993 7),(R (R (R Z5550 u93 93) u106 106) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2927 u116 116),Z6108,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4275 u106 106),Z6937,(R u71 Z368 71)⟩,⟨(R u84 Z1220 84),(R (R Z5002 u102 102) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2213 u44 44) u59 59),Z5640,(R (R Z2213 u44 44) u59 59),(R (R Z2213 u44 44) u59 59)⟩,⟨Z3326,Z6298,Z3326,Z3326⟩⟩,⟨⟨Z574,(R (R Z4514 u102 102) u106 106),Z7109,Z574⟩,⟨(R u27 Z1572 27),(R Z5261 u102 102),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2423,(R Z5748 u102 102),Z2423,Z2423⟩,⟨Z3563,Z6498,Z3563,Z3563⟩⟩,⟨⟨Z770,Z4738,Z7286,Z770⟩,⟨Z1787,(R Z5367 u102 102),Z1787,Z1787⟩,⟨(R u51 Z2672 51),(R Z5870 u127 127),(R u51 Z2672 51),(R u51 Z2672 51)⟩,⟨Z3764,Z6719,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,Z6749,(R u65 Z20 65)⟩,⟨Z811,Z4787,Z7398,Z811⟩,⟨(R u108 Z1846 108),Z5395,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2769,Z5994,Z2769,Z2769⟩⟩,⟨⟨Z267,Z4069,Z6866,Z267⟩,⟨Z1077,(R Z4900 u127 127),(R Z7703 u116 116),Z1077⟩,⟨Z2041,(R Z5582 u93 93),Z2041,Z2041⟩,⟨(R u121 Z2964 121),(R Z6164 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z440,(R Z4392 u93 93),(R Z7020 u116 116),Z440⟩,⟨Z1288,Z5030,Z1288,Z1288⟩,⟨(R u108 Z2287 108),(R Z5665 u106 106),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3384,Z6356,Z3384,Z3384⟩⟩,⟨⟨Z620,(R Z4560 u106 106),(R Z7172 u116 116),Z620⟩,⟨(R u92 Z1644 92),(R Z5291 u127 127),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u108 Z2487 108),(R Z5772 u106 106),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3619,Z6584,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,(R Z6777 u116 116),(R u1 Z36 1)⟩,⟨Z881,(R Z4823 u93 93),(R Z7442 u116 116),Z881⟩,⟨Z1894,(R Z5512 u93 93),Z1894,Z1894⟩,⟨(R u51 Z2837 51),Z6030,(R u51 Z2837 51),(R u51 Z2837 51)⟩⟩,⟨⟨(R u71 Z318 71),Z4192,Z6893,(R u71 Z318 71)⟩,⟨Z1127,Z4949,Z7809,Z1127⟩,⟨(R Z2077 u102 102),(R Z5602 u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u126 Z3197 126),Z6206,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z483,(R Z4428 u102 102),Z7053,Z483⟩,⟨(R u92 Z1433 92),Z5200,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2310,(R (R Z5710 u102 102) u106 106),Z2310,Z2310⟩,⟨Z3439,Z6408,Z3439,Z3439⟩⟩,⟨⟨Z663,Z4625,Z7210,Z663⟩,⟨(R u65 Z1698 65),(R (R Z5330 u93 93) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2556 u115 115),Z5804,(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3670,Z6634,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3974,Z6798,(R u65 Z68 65)⟩,⟨(R u84 Z906 84),(R Z4848 u127 127),Z7494,(R u84 Z906 84)⟩,⟨Z1931,(R (R Z5536 u93 93) u102 102),Z1931,Z1931⟩,⟨Z2897,Z6070,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z340 7),Z4241,(R Z6915 u116 116),(R u7 Z340 7)⟩,⟨Z1202,Z4983,Z1202,Z1202⟩,⟨(R u121 Z2121 121),(R Z5624 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3304 126),Z6252,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4474 u106 106),(R Z7080 u116 116),(R (R Z544 u79 79) u91 91)⟩,⟨(R u126 Z1545 126),Z5243,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5729 u102 102),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3517,Z6452,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z707 7),Z4688,(R Z7263 u116 116),(R u7 Z707 7)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5352 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u51 Z2620 51),(R Z5842 u127 127),(R u51 Z2620 51),(R u51 Z2620 51)⟩,⟨Z3719,Z6688,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z163,Z4014,Z6832,Z163⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4866 u106 106),Z7598,(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u71 Z2007 71),(R (R Z5558 u93 93) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),Z6116,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z387,Z4290,Z6950,Z387⟩,⟨Z1224,(R Z5006 u102 102),Z1224,Z1224⟩,⟨(R u108 Z2221 108),Z5648,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3337,Z6308,Z3337,Z3337⟩⟩,⟨⟨(R u92 Z578 92),(R Z4524 u102 102),(R Z7126 u116 116),(R u92 Z578 92)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),(R Z5266 u102 102),(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩,⟨Z2428,(R (R Z5752 u102 102) u127 127),Z2428,Z2428⟩,⟨Z3569,Z6506,Z3569,Z3569⟩⟩,⟨⟨Z777,Z4743,Z7295,Z777⟩,⟨(R Z1816 u115 115),(R (R Z5372 u102 102) u127 127),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨Z2680,Z5956,Z2680,Z2680⟩,⟨Z3780,Z6725,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,Z6735,(R u1 Z4 1)⟩,⟨Z795,Z4768,Z7309,Z795⟩,⟨Z1822,(R Z5378 u106 106),Z1822,Z1822⟩,⟨Z2738,Z5966,Z2738,Z2738⟩⟩,⟨⟨Z189,Z4025,Z6851,Z189⟩,⟨(R Z1044 u23 23),Z4873,Z7615,(R Z1044 u23 23)⟩,⟨(R u71 Z2018 71),(R (R Z5565 u93 93) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2950 121),Z6128,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4308,Z6968,(R u1 Z402 1)⟩,⟨Z1232,(R Z5012 u106 106),Z1232,Z1232⟩,⟨Z2234,(R (R Z5653 u102 102) u106 106),Z2234,Z2234⟩,⟨Z3353,Z6324,Z3353,Z3353⟩⟩,⟨⟨Z583,(R Z4530 u102 102),Z7146,Z583⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5271 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5759 u106 106),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3577,Z6516,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3835,Z6755,(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z4796,Z7415,(R u65 Z843 65)⟩,⟨(R u108 Z1855 108),Z5405,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u126 Z2809 126),Z6004,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z287,(R Z4082 u106 106),(R Z6876 u116 116),Z287⟩,⟨Z1103,(R Z4926 u102 102),Z7777,Z1103⟩,⟨Z2049,(R Z5587 u102 102),Z2049,Z2049⟩,⟨(R (R (R Z3069 u91 91) u115 115) u127 127),Z6176,(R (R (R Z3069 u91 91) u115 115) u127 127),(R (R (R Z3069 u91 91) u115 115) u127 127)⟩⟩,⟨⟨Z452,(R Z4406 u93 93),Z7039,Z452⟩,⟨(R u92 Z1326 92),(R Z5041 u127 127),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u108 (R Z2292 u106 106) 108),(R (R Z5671 u106 106) u127 127),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3413,Z6380,Z3413,Z3413⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4577 u106 106),Z7191,(R (R Z646 u79 79) u93 93)⟩,⟨Z1656,Z5301,Z1656,Z1656⟩,⟨(R Z2504 u110 110),(R (R Z5778 u106 106) u127 127),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3642,Z6600,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,Z6785,(R u1 Z41 1)⟩,⟨(R Z887 u20 20),(R Z4828 u106 106),(R Z7466 u116 116),(R Z887 u20 20)⟩,⟨Z1914,(R Z5518 u93 93),Z1914,Z1914⟩,⟨Z2855,Z6044,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z326 71),(R Z4212 u102 102),(R Z6899 u116 116),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R (R Z4968 u93 93) u102 102),Z7824,(R u71 Z1165 71)⟩,⟨(R Z2082 u102 102),(R Z5608 u106 106),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 Z3204 126),Z6224,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z491 u106 106),Z4434,Z7059,(R Z491 u106 106)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5223 u93 93),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R Z2344 u110 110),(R (R (R Z5716 u102 102) u106 106) u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3447,Z6426,Z3447,Z3447⟩⟩,⟨⟨Z681,(R Z4646 u127 127),Z7224,Z681⟩,⟨Z1718,(R Z5337 u93 93),Z1718,Z1718⟩,⟨(R Z2584 u58 58),Z5817,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3694,(R Z6648 u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3996 u93 93),Z6810,(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R Z4853 u102 102),Z7534,Z917⟩,⟨Z1977,(R (R Z5542 u93 93) u106 106),Z1977,Z1977⟩,⟨Z2907,Z6084,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z361 71),(R Z4260 u93 93),Z6921,(R u71 Z361 71)⟩,⟨(R Z1208 u20 20),(R Z4990 u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u46 Z2154 46),Z5630,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3319,Z6276,Z3319,Z3319⟩⟩,⟨⟨Z551,Z4486,Z7090,Z551⟩,⟨Z1556,(R Z5248 u106 106),Z1556,Z1556⟩,⟨Z2404,(R Z5735 u102 102),Z2404,Z2404⟩,⟨Z3528,Z6474,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z719 7),(R Z4719 u127 127),Z7272,(R u7 Z719 7)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5360,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R (R u51 Z2634 51) u59 59),Z5857,(R (R u51 Z2634 51) u59 59),(R (R u51 Z2634 51) u59 59)⟩,⟨Z3752,(R Z6710 u116 116),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3805,Z6740,(R u1 Z10 1)⟩,⟨Z799,(R Z4774 u106 106),Z7329,Z799⟩,⟨Z1830,Z5384,Z1830,Z1830⟩,⟨(R (R Z2744 u54 54) u61 61),Z5974,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4042,Z6856,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,(R Z4888 u127 127),(R Z7630 u116 116),Z1056⟩,⟨(R u71 Z2023 71),(R Z5570 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),Z6142,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4379 u93 93) u102 102),Z6983,(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),(R Z5017 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2274 108),(R Z5657 u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3372,Z6340,Z3372,Z3372⟩⟩,⟨⟨(R u92 Z589 92),(R Z4544 u102 102),Z7153,(R u92 Z589 92)⟩,⟨(R u92 Z1633 92),(R (R Z5276 u106 106) u127 127),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u46 Z2456 46),(R Z5764 u106 106),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3593,(R Z6528 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,Z6759,(R u65 Z29 65)⟩,⟨(R u65 Z851 65),(R Z4814 u93 93),Z7420,(R u65 Z851 65)⟩,⟨(R Z1867 u116 116),(R Z5414 u127 127),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u51 Z2826 51),Z6012,(R u51 Z2826 51),(R u51 Z2826 51)⟩⟩,⟨⟨(R Z296 u102 102),Z4092,Z6885,(R Z296 u102 102)⟩,⟨Z1114,Z4940,(R Z7789 u116 116),Z1114⟩,⟨Z2061,Z5591,Z2061,Z2061⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),Z6184,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z460,(R Z4411 u93 93),Z7044,Z460⟩,⟨(R u27 Z1358 27),Z5054,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u46 Z2296 46),Z5696,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3425,(R Z6394 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z652,(R Z4584 u106 106),Z7199,Z652⟩,⟨(R u1 Z1668 1),(R Z5309 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 (R u51 Z2518 51) 57),(R Z5786 u106 106),(R u57 (R u51 Z2518 51) 57),(R u57 (R u51 Z2518 51) 57)⟩,⟨Z3649,Z6608,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,Z6790,(R u1 Z45 1)⟩,⟨(R u84 Z891 84),Z4835,(R Z7472 u116 116),(R u84 Z891 84)⟩,⟨(R Z1921 u102 102),(R (R Z5522 u93 93) u106 106),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2875 u127 127),Z6052,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4224,Z6903,(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1172 71),(R Z4973 u93 93),Z7831,(R u71 Z1172 71)⟩,⟨(R u57 Z2091 57),(R Z5613 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3231,Z6232,Z3231,Z3231⟩⟩,⟨⟨(R u27 Z499 27),Z4456,Z7069,(R u27 Z499 27)⟩,⟨Z1464,(R Z5231 u93 93),Z1464,Z1464⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5721 u102 102),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3471,Z6438,Z3471,Z3471⟩⟩,⟨⟨Z692,Z4665,Z7235,Z692⟩,⟨Z1726,(R Z5341 u102 102),Z1726,Z1726⟩,⟨(R Z2607 u116 116),Z5825,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3707,Z6664,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4006 u102 102),Z6815,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z4858 u102 102) u127 127),Z7541,(R u92 (R u84 Z998 84) 92)⟩,⟨(R u7 Z1987 7),(R (R Z5547 u93 93) u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2924,Z6100,Z2924,Z2924⟩⟩,⟨⟨(R u71 Z365 71),(R Z4271 u102 102),Z6933,(R u71 Z365 71)⟩,⟨(R u84 Z1215 84),Z4995,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2207,Z5636,Z2207,Z2207⟩,⟨Z3323,Z6292,Z3323,Z3323⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4508,Z7104,(R (R Z571 u28 28) u44 44)⟩,⟨Z1563,(R (R Z5258 u102 102) u106 106),Z1563,Z1563⟩,⟨Z2415,(R Z5741 u102 102),Z2415,Z2415⟩,⟨Z3548,(R Z6488 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z725 7),(R Z4732 u127 127),Z7277,(R u7 Z725 7)⟩,⟨(R u51 Z1773 51),(R Z5364 u102 102),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u51 Z2668 51),(R Z5861 u127 127),(R u51 Z2668 51),(R u51 Z2668 51)⟩,⟨Z3757,Z6716,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,Z6745,(R u1 Z17 1)⟩,⟨(R Z806 u79 79),Z4781,Z7363,(R Z806 u79 79)⟩,⟨(R Z1842 u44 44),Z5390,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2761,Z5984,Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4058,Z6862,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1074 u93 93),(R Z4893 u127 127),Z7654,(R Z1074 u93 93)⟩,⟨Z2035,(R Z5575 u93 93),Z2035,Z2035⟩,⟨(R u121 Z2961 121),Z6152,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4386 u93 93),(R Z7007 u116 116),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z5021,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2278 108),(R (R Z5662 u102 102) u127 127),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3378,Z6350,Z3378,Z3378⟩⟩,⟨⟨Z599,(R Z4548 u102 102),(R Z7165 u116 116),Z599⟩,⟨(R u92 Z1639 92),Z5282,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5768 u106 106),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3614,Z6572,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,Z6764,(R u65 Z33 65)⟩,⟨Z864,(R Z4819 u93 93),Z7425,Z864⟩,⟨Z1885,(R Z5509 u93 93),Z1885,Z1885⟩,⟨(R u51 Z2831 51),(R Z6024 u116 116),(R u51 Z2831 51),(R u51 Z2831 51)⟩⟩,⟨⟨(R u7 Z304 7),Z4114,Z6889,(R u7 Z304 7)⟩,⟨Z1124,Z4944,Z7798,Z1124⟩,⟨Z2074,(R Z5599 u102 102),Z2074,Z2074⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6192,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z467,Z4422,Z7050,Z467⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z5197 u102 102),(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩,⟨(R u46 Z2302 46),(R Z5706 u127 127),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3432,Z6402,Z3432,Z3432⟩⟩,⟨⟨Z657,Z4610,Z7203,Z657⟩,⟨(R u65 Z1692 65),(R Z5327 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z5793,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,Z6626,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3935 u106 106),Z6794,(R u65 Z65 65)⟩,⟨(R u84 Z902 84),Z4841,(R Z7488 u116 116),(R u84 Z902 84)⟩,⟨(R u46 Z1926 46),(R (R Z5533 u93 93) u102 102),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2884,Z6060,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z337 7),Z4232,Z6909,(R u7 Z337 7)⟩,⟨Z1182,(R Z4980 u102 102),(R Z7852 u116 116),Z1182⟩,⟨(R u57 Z2099 57),Z5617,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6244,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z515,(R Z4469 u102 102),Z7075,Z515⟩,⟨(R u126 Z1541 126),(R Z5237 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5725 u102 102),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3491,Z6446,Z3491,Z3491⟩⟩,⟨⟨(R Z702 u110 110),Z4681,Z7257,(R Z702 u110 110)⟩,⟨Z1735,Z5346,Z1735,Z1735⟩,⟨(R Z2612 u116 116),(R Z5836 u127 127),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3715,Z6680,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z141,(R Z4010 u106 106),Z6822,Z141⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4862 u106 106),(R Z7564 u116 116),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u7 Z1995 7),(R Z5551 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2928,Z6110,Z2928,Z2928⟩⟩,⟨⟨(R u71 Z369 71),(R Z4276 u106 106),Z6939,(R u71 Z369 71)⟩,⟨(R u84 Z1221 84),(R Z5003 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2216 108),Z5641,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3327,Z6300,Z3327,Z3327⟩⟩,⟨⟨(R u92 Z575 92),(R (R Z4515 u102 102) u106 106),Z7113,(R u92 Z575 92)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u93 93),(R Z5262 u102 102),(R (R (R Z1600 u79 79) u91 91) u93 93),(R (R (R Z1600 u79 79) u91 91) u93 93)⟩,⟨Z2425,(R (R Z5749 u102 102) u127 127),Z2425,Z2425⟩,⟨Z3564,Z6500,Z3564,Z3564⟩⟩,⟨⟨Z771,Z4739,(R Z7290 u116 116),Z771⟩,⟨Z1813,(R Z5369 u102 102),Z1813,Z1813⟩,⟨(R u51 Z2674 51),(R Z5871 u127 127),(R u51 Z2674 51),(R u51 Z2674 51)⟩,⟨Z3775,Z6720,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,Z6750,(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R Z4788 u102 102),Z7400,(R u1 Z814 1)⟩,⟨Z1848,(R Z5396 u127 127),Z1848,Z1848⟩,⟨Z2770,Z5996,Z2770,Z2770⟩⟩,⟨⟨Z268,Z4074,(R Z6867 u116 116),Z268⟩,⟨Z1079,Z4901,(R Z7710 u116 116),Z1079⟩,⟨Z2042,(R (R Z5583 u93 93) u127 127),Z2042,Z2042⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6168,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z443,(R Z4393 u93 93),(R Z7025 u116 116),Z443⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5034,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2288 108),(R Z5666 u106 106),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3385,Z6358,Z3385,Z3385⟩⟩,⟨⟨Z621,(R Z4562 u106 106),Z7175,Z621⟩,⟨Z1646,Z5294,Z1646,Z1646⟩,⟨Z2489,(R (R Z5773 u106 106) u127 127),Z2489,Z2489⟩,⟨Z3620,Z6592,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,Z6779,(R u1 Z37 1)⟩,⟨Z882,(R Z4824 u93 93),Z7456,Z882⟩,⟨Z1895,(R Z5513 u93 93),Z1895,Z1895⟩,⟨Z2839,Z6032,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z319 71),(R Z4197 u93 93),Z6894,(R u71 Z319 71)⟩,⟨Z1128,Z4950,(R Z7810 u116 116),Z1128⟩,⟨(R Z2078 u102 102),(R Z5604 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z3199 126),Z6208,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z487,(R Z4429 u106 106),Z7054,Z487⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5202,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2332,(R (R Z5711 u102 102) u106 106),Z2332,Z2332⟩,⟨Z3441,Z6416,Z3441,Z3441⟩⟩,⟨⟨(R u46 Z665 46),Z4634,(R Z7213 u116 116),(R u46 Z665 46)⟩,⟨(R u65 Z1700 65),(R Z5332 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,(R Z5806 u127 127),Z2560,Z2560⟩,⟨Z3672,Z6636,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3976,Z6799,(R u65 Z69 65)⟩,⟨Z908,(R (R Z4849 u102 102) u106 106),Z7503,Z908⟩,⟨(R u46 Z1933 46),(R (R Z5538 u93 93) u102 102),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6074,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4246,Z6917,(R u7 Z341 7)⟩,⟨(R (R Z1203 u20 20) u23 23),Z4984,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u121 Z2126 121),Z5625,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3305 126),Z6260,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4475 u106 106),Z7083,(R (R Z545 u79 79) u91 91)⟩,⟨(R u126 Z1546 126),Z5244,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5730 u102 102),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3519,Z6460,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z710 7),Z4709,Z7265,(R u7 Z710 7)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5353 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u51 Z2623 51),Z5847,(R u51 Z2623 51),(R u51 Z2623 51)⟩,⟨Z3722,(R Z6702 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4015,(R Z6837 u116 116),(R Z164 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4867 u106 106) u127 127),Z7599,(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2010 71),(R Z5559 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2946 57),Z6118,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4292,Z6952,(R u1 Z389 1)⟩,⟨(R u84 Z1225 84),(R Z5008 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2222 108),(R Z5649 u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3339,Z6314,Z3339,Z3339⟩⟩,⟨⟨(R u108 Z579 108),(R Z4525 u102 102),Z7138,(R u108 Z579 108)⟩,⟨(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),(R (R Z5267 u102 102) u127 127),(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127)⟩,⟨Z2429,(R Z5753 u106 106),Z2429,Z2429⟩,⟨Z3570,Z6508,Z3570,Z3570⟩⟩,⟨⟨Z779,Z4745,Z7296,Z779⟩,⟨(R Z1817 u115 115),(R Z5373 u106 106),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2683,Z5958,Z2683,Z2683⟩,⟨Z3783,(R Z6729 u116 116),Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,Z6736,(R u1 Z5 1)⟩,⟨Z796,(R Z4770 u93 93),Z7320,Z796⟩,⟨Z1824,(R Z5379 u106 106),Z1824,Z1824⟩,⟨(R (R Z2740 u54 54) u61 61),Z5968,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z194,Z4028,Z6853,Z194⟩,⟨(R Z1046 u23 23),Z4883,(R Z7616 u116 116),(R Z1046 u23 23)⟩,⟨(R u71 Z2019 71),(R Z5566 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),Z6134,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4312 u127 127),Z6971,(R u1 Z405 1)⟩,⟨Z1235,(R Z5013 u106 106),Z1235,Z1235⟩,⟨Z2235,(R Z5654 u102 102),Z2235,Z2235⟩,⟨Z3355,Z6328,Z3355,Z3355⟩⟩,⟨⟨(R u92 Z586 92),(R Z4540 u102 102),Z7147,(R u92 Z586 92)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5273 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z5760 u106 106) u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3579,Z6522,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3837,Z6756,(R u65 Z26 65)⟩,⟨(R u65 Z845 65),Z4797,Z7416,(R u65 Z845 65)⟩,⟨Z1857,Z5406,Z1857,Z1857⟩,⟨(R u126 Z2813 126),Z6006,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z290,(R Z4083 u106 106),(R Z6881 u116 116),Z290⟩,⟨Z1105,(R Z4927 u106 106),(R Z7780 u116 116),Z1105⟩,⟨Z2052,(R Z5588 u106 106),Z2052,Z2052⟩,⟨Z3071,Z6178,Z3071,Z3071⟩⟩,⟨⟨Z453,(R Z4407 u93 93),Z7040,Z453⟩,⟨(R u92 Z1328 92),Z5044,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u108 Z2293 108),(R Z5686 u127 127),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3417,Z6382,Z3417,Z3417⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4578 u106 106),Z7193,(R (R Z649 u79 79) u93 93)⟩,⟨Z1659,(R Z5302 u127 127),Z1659,Z1659⟩,⟨Z2507,(R Z5783 u106 106),Z2507,Z2507⟩,⟨Z3644,Z6602,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,Z6786,(R u1 Z42 1)⟩,⟨(R Z888 u20 20),Z4831,Z7468,(R Z888 u20 20)⟩,⟨(R Z1918 u102 102),(R Z5519 u93 93),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2872 u115 115) u127 127),Z6046,(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4216 u106 106),Z6900,(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R (R Z4969 u93 93) u106 106),(R Z7825 u116 116),(R u71 Z1167 71)⟩,⟨Z2083,(R Z5609 u106 106),Z2083,Z2083⟩,⟨(R u126 Z3206 126),(R Z6226 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z492 u106 106),Z4444,Z7061,(R Z492 u106 106)⟩,⟨(R u92 (R Z1443 u91 91) 92),(R (R Z5224 u93 93) u102 102),(R u92 (R Z1443 u91 91) 92),(R u92 (R Z1443 u91 91) 92)⟩,⟨(R Z2345 u110 110),(R Z5717 u102 102),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3449,Z6428,Z3449,Z3449⟩⟩,⟨⟨Z683,(R Z4648 u127 127),(R Z7225 u116 116),Z683⟩,⟨Z1720,(R Z5338 u93 93),Z1720,Z1720⟩,⟨(R (R Z2585 u54 54) u58 58),Z5819,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3696,Z6650,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4002,Z6811,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u51 (R u27 Z932 27) 51),(R Z4855 u102 102),(R Z7537 u116 116),(R u51 (R u27 Z932 27) 51)⟩,⟨(R u7 Z1981 7),(R (R Z5543 u93 93) u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2913,Z6092,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z362 71),Z4265,Z6923,(R u71 Z362 71)⟩,⟨(R u84 Z1209 84),(R Z4991 u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5631 u127 127),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3320,Z6284,Z3320,Z3320⟩⟩,⟨⟨Z557,Z4490,Z7095,Z557⟩,⟨Z1557,Z5250,Z1557,Z1557⟩,⟨Z2407,(R Z5736 u102 102),Z2407,Z2407⟩,⟨Z3545,Z6476,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z720 7),(R Z4720 u127 127),Z7273,(R u7 Z720 7)⟩,⟨Z1765,Z5361,Z1765,Z1765⟩,⟨(R (R u51 Z2635 51) u59 59),Z5858,(R (R u51 Z2635 51) u59 59),(R (R u51 Z2635 51) u59 59)⟩,⟨Z3753,(R Z6712 u116 116),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3806,Z6741,(R u1 Z11 1)⟩,⟨Z800,Z4775,Z7332,Z800⟩,⟨Z1831,Z5387,Z1831,Z1831⟩,⟨Z2748,Z5976,Z2748,Z2748⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4043,Z6858,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1070 u93 93),Z4890,Z7631,(R Z1070 u93 93)⟩,⟨Z2024,(R (R Z5571 u93 93) u127 127),Z2024,Z2024⟩,⟨(R u121 Z2958 121),Z6144,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4380 u93 93) u102 102),(R Z6990 u116 116),(R u65 Z422 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5018 u106 106),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u108 Z2275 108),(R Z5659 u102 102),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3373,(R Z6342 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u108 Z590 108),(R Z4545 u102 102),Z7155,(R u108 Z590 108)⟩,⟨Z1635,Z5277,Z1635,Z1635⟩,⟨(R u46 Z2458 46),(R Z5765 u106 106),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3594,Z6530,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,Z6761,(R u65 Z30 65)⟩,⟨(R u65 Z853 65),(R (R Z4815 u93 93) u102 102),(R Z7421 u116 116),(R u65 Z853 65)⟩,⟨Z1871,Z5415,Z1871,Z1871⟩,⟨Z2827,Z6018,Z2827,Z2827⟩⟩,⟨⟨(R Z297 u102 102),Z4096,Z6886,(R Z297 u102 102)⟩,⟨Z1119,(R Z4941 u102 102),Z7790,Z1119⟩,⟨Z2062,Z5595,Z2062,Z2062⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6186,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z461,(R Z4412 u93 93),Z7045,Z461⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z5056 u127 127),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R u46 Z2297 46),Z5702,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3427,(R Z6396 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z653,Z4590,(R Z7200 u116 116),Z653⟩,⟨(R u1 Z1672 1),Z5310,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 (R u51 Z2521 51) 57),(R (R Z5787 u106 106) u127 127),(R u57 (R u51 Z2521 51) 57),(R u57 (R u51 Z2521 51) 57)⟩,⟨Z3651,Z6610,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R Z6791 u116 116),(R u65 Z62 65)⟩,⟨(R u84 Z894 84),(R Z4837 u127 127),(R Z7477 u116 116),(R u84 Z894 84)⟩,⟨(R Z1922 u102 102),(R Z5525 u93 93),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2876 u115 115) u127 127),Z6054,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨Z334,Z4225,Z6904,Z334⟩,⟨(R u71 Z1174 71),(R Z4976 u93 93),(R Z7832 u116 116),(R u71 Z1174 71)⟩,⟨(R u57 Z2093 57),(R Z5614 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),Z6236,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z500,Z4457,Z7070,Z500⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5233 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5722 u102 102),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3472,Z6440,Z3472,Z3472⟩⟩,⟨⟨Z695,Z4666,(R Z7236 u116 116),Z695⟩,⟨Z1729,(R Z5342 u106 106),Z1729,Z1729⟩,⟨(R Z2608 u116 116),Z5832,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3708,(R Z6666 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4007 u102 102),(R Z6816 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z999 84),(R Z4859 u106 106),Z7547,(R u84 Z999 84)⟩,⟨(R u7 Z1990 7),(R (R Z5548 u93 93) u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2925 u116 116),Z6102,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4272 u102 102),Z6934,(R u71 Z366 71)⟩,⟨Z1217,Z4999,Z1217,Z1217⟩,⟨(R (R Z2210 u44 44) u59 59),(R Z5637 u127 127),(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,⟨Z3324,Z6294,Z3324,Z3324⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4510 u127 127),(R Z7105 u116 116),(R (R Z572 u28 28) u44 44)⟩,⟨(R u27 Z1565 27),(R Z5259 u102 102),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2418,(R (R Z5742 u102 102) u127 127),Z2418,Z2418⟩,⟨Z3550,Z6490,Z3550,Z3550⟩⟩,⟨⟨Z758,Z4734,(R Z7281 u116 116),Z758⟩,⟨(R u51 Z1779 51),(R Z5365 u102 102),(R u51 Z1779 51),(R u51 Z1779 51)⟩,⟨(R u51 Z2669 51),(R Z5862 u127 127),(R u51 Z2669 51),(R u51 Z2669 51)⟩,⟨Z3758,Z6717,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R Z6746 u116 116),(R u1 Z18 1)⟩,⟨(R Z808 u79 79),Z4782,Z7365,(R Z808 u79 79)⟩,⟨(R Z1844 u44 44),Z5391,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2766,Z5986,Z2766,Z2766⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4060,Z6863,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1075 u93 93),Z4898,(R Z7658 u116 116),(R Z1075 u93 93)⟩,⟨Z2036,(R (R Z5576 u93 93) u127 127),Z2036,Z2036⟩,⟨(R u121 Z2962 121),Z6158,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4388 u93 93),(R Z7014 u116 116),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),Z5023,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2285 108),(R Z5663 u106 106),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3380,Z6352,Z3380,Z3380⟩⟩,⟨⟨Z609,(R Z4554 u106 106),Z7166,Z609⟩,⟨Z1640,Z5286,Z1640,Z1640⟩,⟨(R u108 Z2485 108),(R Z5770 u106 106),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3615,Z6576,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,Z6766,(R u65 Z34 65)⟩,⟨Z869,(R Z4820 u93 93),(R Z7432 u116 116),Z869⟩,⟨Z1888,(R (R Z5510 u93 93) u102 102),Z1888,Z1888⟩,⟨Z2833,Z6026,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z306 7),Z4116,Z6890,(R u7 Z306 7)⟩,⟨Z1125,Z4945,Z7800,Z1125⟩,⟨Z2075,(R Z5600 u102 102),Z2075,Z2075⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6200,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z472,Z4424,(R Z7051 u116 116),Z472⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5198 u106 106),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u46 Z2304 46),(R (R Z5708 u102 102) u106 106),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3433,Z6404,Z3433,Z3433⟩⟩,⟨⟨(R u46 Z659 46),Z4614,Z7204,(R u46 Z659 46)⟩,⟨(R u65 Z1694 65),(R Z5328 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),(R Z5795 u127 127),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3665,Z6628,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3939,Z6795,(R u65 Z66 65)⟩,⟨(R u84 Z903 84),Z4843,Z7492,(R u84 Z903 84)⟩,⟨Z1928,(R (R Z5534 u93 93) u102 102),Z1928,Z1928⟩,⟨Z2885,Z6066,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z338 7),Z4239,Z6910,(R u7 Z338 7)⟩,⟨Z1196,(R Z4981 u106 106),Z1196,Z1196⟩,⟨(R u57 Z2100 57),Z5619,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3301 126),Z6248,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4470 u102 102),Z7077,(R (R Z540 u79 79) u91 91)⟩,⟨(R u126 Z1542 126),Z5239,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5726 u102 102),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3493,Z6448,Z3493,Z3493⟩⟩,⟨⟨(R Z703 u110 110),Z4683,Z7258,(R Z703 u110 110)⟩,⟨Z1741,Z5349,Z1741,Z1741⟩,⟨(R u51 Z2614 51),(R Z5837 u127 127),(R u51 Z2614 51),(R u51 Z2614 51)⟩,⟨Z3716,(R Z6682 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z159,(R Z4011 u106 106),(R Z6827 u116 116),Z159⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z4864 u106 106),Z7569,(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u7 Z1996 7),(R Z5553 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2929 u116 116),Z6112,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4278,Z6940,(R u71 Z370 71)⟩,⟨Z1222,(R Z5004 u102 102),Z1222,Z1222⟩,⟨(R u108 Z2219 108),(R Z5642 u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3333,Z6304,Z3333,Z3333⟩⟩,⟨⟨(R u108 Z576 108),(R (R Z4516 u102 102) u106 106),Z7119,(R u108 Z576 108)⟩,⟨(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127),(R Z5264 u102 102),(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127),(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127)⟩,⟨Z2426,(R Z5750 u102 102),Z2426,Z2426⟩,⟨Z3566,Z6502,Z3566,Z3566⟩⟩,⟨⟨Z774,(R Z4740 u102 102),(R Z7292 u116 116),Z774⟩,⟨(R Z1814 u115 115),(R Z5370 u102 102),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨Z2677,(R Z5872 u127 127),Z2677,Z2677⟩,⟨Z3776,Z6723,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,Z6751,(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R Z4789 u106 106),Z7402,(R u1 Z817 1)⟩,⟨(R u108 Z1849 108),Z5397,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u126 Z2800 126),Z5998,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z269,(R Z4078 u102 102),Z6868,Z269⟩,⟨Z1082,(R Z4903 u127 127),Z7769,Z1082⟩,⟨Z2044,(R Z5584 u93 93),Z2044,Z2044⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6170,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z444,(R Z4395 u93 93),(R Z7034 u116 116),Z444⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5035 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R Z2289 u106 106) 108),(R Z5668 u106 106),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3386,Z6360,Z3386,Z3386⟩⟩,⟨⟨Z623,(R Z4564 u106 106),Z7176,Z623⟩,⟨(R u92 Z1649 92),Z5295,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u108 Z2497 108),(R Z5775 u106 106),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3632,(R Z6594 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,Z6780,(R u1 Z38 1)⟩,⟨Z884,(R (R Z4825 u93 93) u127 127),Z7461,Z884⟩,⟨Z1897,(R Z5514 u93 93),Z1897,Z1897⟩,⟨(R u51 Z2842 51),Z6034,(R u51 Z2842 51),(R u51 Z2842 51)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4200 u93 93),Z6895,(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z4951 u127 127),Z7811,(R u71 Z1158 71)⟩,⟨(R Z2079 u102 102),(R Z5605 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u126 Z3200 126),Z6212,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4430 u106 106),Z7055,(R Z488 u106 106)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5205,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2334,(R (R Z5713 u102 102) u106 106),Z2334,Z2334⟩,⟨Z3443,Z6418,Z3443,Z3443⟩⟩,⟨⟨(R u46 Z670 46),Z4636,Z7218,(R u46 Z670 46)⟩,⟨(R u65 Z1701 65),(R Z5333 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,Z5811,Z2576,Z2576⟩,⟨Z3689,Z6642,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3984,(R Z6804 u116 116),(R u65 Z70 65)⟩,⟨Z909,(R Z4850 u102 102),(R Z7510 u116 116),Z909⟩,⟨(R u46 Z1935 46),(R (R Z5539 u93 93) u102 102),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6076,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4248,Z6918,(R u7 Z342 7)⟩,⟨(R (R Z1205 u20 20) u23 23),Z4985,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u121 Z2128 121),Z5626,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3306 126),Z6264,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z546,(R Z4476 u106 106),Z7084,Z546⟩,⟨(R Z1547 u93 93),Z5245,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u46 Z2370 46),(R (R Z5731 u102 102) u127 127),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3521,Z6464,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z713 7),Z4711,Z7267,(R u7 Z713 7)⟩,⟨(R Z1761 u102 102),Z5355,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u51 Z2626 51),(R Z5849 u127 127),(R u51 Z2626 51),(R u51 Z2626 51)⟩,⟨Z3742,(R Z6704 u116 116),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4018,Z6848,(R Z166 u20 20)⟩,⟨Z1023,Z4868,(R Z7603 u116 116),Z1023⟩,⟨(R u71 Z2012 71),(R Z5560 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),Z6120,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4300,(R Z6957 u116 116),(R u1 Z392 1)⟩,⟨(R u84 Z1226 84),(R Z5009 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2224 108),Z5650,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3341,Z6316,Z3341,Z3341⟩⟩,⟨⟨(R u92 Z580 92),(R Z4526 u102 102),Z7140,(R u92 Z580 92)⟩,⟨Z1606,(R Z5268 u106 106),Z1606,Z1606⟩,⟨Z2432,(R Z5755 u106 106),Z2432,Z2432⟩,⟨Z3572,Z6510,Z3572,Z3572⟩⟩,⟨⟨Z780,Z4748,Z7298,Z780⟩,⟨Z1818,(R Z5374 u106 106),Z1818,Z1818⟩,⟨(R Z2692 u20 20),Z5960,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3786,Z6732,Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,Z6737,(R u1 Z6 1)⟩,⟨Z797,Z4772,Z7323,Z797⟩,⟨Z1825,(R Z5380 u106 106),Z1825,Z1825⟩,⟨(R (R Z2741 u54 54) u61 61),Z5970,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4036,(R Z6854 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1047 u23 23),Z4886,Z7620,(R Z1047 u23 23)⟩,⟨(R u71 Z2021 71),(R Z5568 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2952 121),Z6136,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4372 u93 93),Z6973,(R u65 Z415 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5014 u106 106),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2241,(R Z5655 u102 102),Z2241,Z2241⟩,⟨Z3357,Z6330,Z3357,Z3357⟩⟩,⟨⟨(R u108 Z587 108),(R Z4542 u102 102),(R Z7150 u116 116),(R u108 Z587 108)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5274 u106 106),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5761 u106 106),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3589,Z6524,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3839,Z6757,(R u65 Z27 65)⟩,⟨(R u65 Z847 65),(R Z4798 u127 127),Z7417,(R u65 Z847 65)⟩,⟨(R u108 Z1859 108),(R Z5407 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z2816 126),Z6008,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z294,(R Z4084 u106 106),(R Z6883 u116 116),Z294⟩,⟨Z1107,Z4935,Z7782,Z1107⟩,⟨Z2053,Z5589,Z2053,Z2053⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),Z6180,(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z456,(R Z4408 u93 93),Z7041,Z456⟩,⟨Z1339,(R Z5046 u127 127),Z1339,Z1339⟩,⟨(R u108 (R Z2294 u106 106) 108),(R Z5692 u127 127),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3422,Z6384,Z3422,Z3422⟩⟩,⟨⟨(R Z650 u93 93),(R Z4582 u106 106),Z7195,(R Z650 u93 93)⟩,⟨(R u1 Z1663 1),Z5307,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u51 Z2509 51) 57),(R Z5784 u106 106),(R u57 (R u51 Z2509 51) 57),(R u57 (R u51 Z2509 51) 57)⟩,⟨Z3645,Z6604,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,Z6787,(R u1 Z43 1)⟩,⟨Z889,Z4832,Z7469,Z889⟩,⟨(R Z1919 u102 102),(R (R Z5520 u93 93) u127 127),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2873 u115 115) u127 127),Z6048,(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4217,Z6901,(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R Z4971 u93 93),Z7826,(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),(R Z5610 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3208 126),(R Z6228 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z493,Z4445,Z7062,Z493⟩,⟨Z1458,(R Z5227 u93 93),Z1458,Z1458⟩,⟨(R Z2346 u110 110),(R Z5718 u102 102),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3469,Z6430,Z3469,Z3469⟩⟩,⟨⟨Z684,Z4649,Z7227,Z684⟩,⟨Z1723,(R (R Z5339 u93 93) u127 127),Z1723,Z1723⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5822 u127 127),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3703,Z6652,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4004,Z6812,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z969 u91 91) u115 115),(R Z4856 u102 102),Z7538,(R (R Z969 u91 91) u115 115)⟩,⟨(R u7 Z1984 7),(R (R Z5544 u93 93) u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2914,(R Z6094 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z363 71),Z4266,Z6925,(R u71 Z363 71)⟩,⟨Z1210,(R Z4992 u106 106),Z1210,Z1210⟩,⟨Z2189,Z5632,Z2189,Z2189⟩,⟨Z3321,(R Z6286 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4502,Z7100,(R (R Z569 u28 28) u44 44)⟩,⟨(R u27 Z1559 27),Z5256,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2409,(R (R Z5737 u102 102) u127 127),Z2409,Z2409⟩,⟨Z3546,Z6484,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z722 7),Z4724,Z7275,(R u7 Z722 7)⟩,⟨Z1770,(R Z5362 u127 127),Z1770,Z1770⟩,⟨(R (R u51 Z2637 51) u59 59),(R Z5859 u127 127),(R (R u51 Z2637 51) u59 59),(R (R u51 Z2637 51) u59 59)⟩,⟨Z3754,Z6713,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3818,Z6742,(R u1 Z15 1)⟩,⟨Z803,Z4778,Z7334,Z803⟩,⟨Z1834,Z5388,Z1834,Z1834⟩,⟨Z2757,Z5978,Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4044,Z6860,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,Z4891,Z7634,Z1072⟩,⟨Z2030,(R Z5573 u93 93),Z2030,Z2030⟩,⟨(R u121 Z2959 121),Z6148,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4383 u93 93) u106 106),Z7003,(R u65 Z424 65)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5019 u106 106),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u108 Z2276 108),(R Z5660 u102 102),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3375,(R Z6344 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u108 (R u92 Z591 92) 108),(R Z4546 u102 102),(R Z7156 u116 116),(R u108 (R u92 Z591 92) 108)⟩,⟨(R u92 Z1637 92),Z5278,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2463,(R Z5766 u106 106),Z2463,Z2463⟩,⟨Z3596,Z6532,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R Z6762 u116 116),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R (R Z4816 u93 93) u106 106),Z7422,(R u65 Z854 65)⟩,⟨Z1873,(R Z5416 u127 127),Z1873,Z1873⟩,⟨Z2828,Z6020,Z2828,Z2828⟩⟩,⟨⟨(R Z298 u102 102),Z4100,Z6887,(R Z298 u102 102)⟩,⟨Z1121,(R Z4942 u106 106),(R Z7796 u116 116),Z1121⟩,⟨Z2064,(R Z5597 u127 127),Z2064,Z2064⟩,⟨(R u108 (R u92 Z3107 92) 108),Z6188,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨Z462,(R Z4416 u93 93),Z7046,Z462⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z5194 u93 93),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨(R u46 Z2299 46),(R Z5704 u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3428,Z6398,Z3428,Z3428⟩⟩,⟨⟨Z654,Z4594,Z7201,Z654⟩,⟨(R u1 Z1677 1),(R Z5311 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2538 121),(R (R Z5788 u106 106) u127 127),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3654,Z6618,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3895,Z6792,(R u65 Z63 65)⟩,⟨Z897,(R Z4838 u102 102),(R Z7481 u116 116),Z897⟩,⟨Z1923,(R (R Z5531 u93 93) u127 127),Z1923,Z1923⟩,⟨(R (R Z2877 u115 115) u127 127),Z6056,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4227,Z6905,(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R Z4977 u93 93),(R Z7840 u116 116),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),(R Z5615 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),Z6240,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u27 Z503 27),Z4464,Z7071,(R u27 Z503 27)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5234 u93 93) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5723 u102 102),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3488,(R Z6442 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R Z700 u110 110),Z4667,Z7243,(R Z700 u110 110)⟩,⟨Z1732,Z5344,Z1732,Z1732⟩,⟨(R Z2610 u116 116),(R Z5834 u127 127),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3712,(R Z6668 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4008 u102 102),Z6817,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4860 u106 106),Z7549,(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u7 Z1992 7),(R (R Z5549 u93 93) u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2926 u116 116),Z6104,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4274 u106 106),Z6935,(R u71 Z367 71)⟩,⟨(R u84 Z1219 84),(R Z5001 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2212 u44 44) u59 59),Z5639,(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,⟨Z3325,Z6296,Z3325,Z3325⟩⟩,⟨⟨Z573,(R (R Z4513 u102 102) u106 106),Z7107,Z573⟩,⟨(R u27 Z1566 27),(R Z5260 u102 102),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2420,(R Z5747 u102 102),Z2420,Z2420⟩,⟨Z3551,Z6492,Z3551,Z3551⟩⟩,⟨⟨Z764,(R Z4737 u93 93),(R Z7285 u116 116),Z764⟩,⟨(R u51 Z1782 51),(R Z5366 u102 102),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u51 Z2671 51),Z5869,(R u51 Z2671 51),(R u51 Z2671 51)⟩,⟨Z3763,Z6718,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,Z6747,(R u65 Z19 65)⟩,⟨(R Z809 u79 79),(R Z4783 u127 127),Z7378,(R Z809 u79 79)⟩,⟨Z1845,Z5394,Z1845,Z1845⟩,⟨Z2767,Z5988,Z2767,Z2767⟩⟩,⟨⟨Z247,(R Z4068 u93 93),Z6864,Z247⟩,⟨Z1076,Z4899,Z7700,Z1076⟩,⟨Z2038,(R Z5581 u93 93),Z2038,Z2038⟩,⟨(R u121 Z2963 121),(R Z6162 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z436,(R Z4390 u93 93),Z7016,Z436⟩,⟨(R (R Z1282 u91 91) u93 93),Z5029,(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨(R u108 Z2286 108),(R Z5664 u106 106),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3382,Z6354,Z3382,Z3382⟩⟩,⟨⟨Z615,(R Z4555 u106 106),(R Z7170 u116 116),Z615⟩,⟨Z1642,Z5289,Z1642,Z1642⟩,⟨(R u108 Z2486 108),(R Z5771 u106 106),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3616,Z6580,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3863,Z6772,Z35⟩,⟨Z873,(R Z4822 u93 93),Z7435,Z873⟩,⟨Z1893,(R (R Z5511 u93 93) u106 106),Z1893,Z1893⟩,⟨(R u51 Z2836 51),Z6028,(R u51 Z2836 51),(R u51 Z2836 51)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4120 u127 127),Z6892,(R (R u7 Z317 7) u23 23)⟩,⟨Z1126,Z4946,(R Z7801 u116 116),Z1126⟩,⟨Z2076,(R Z5601 u102 102),Z2076,Z2076⟩,⟨(R u126 Z3195 126),Z6202,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z478,(R Z4426 u102 102),Z7052,Z478⟩,⟨(R u92 Z1432 92),Z5199,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2308,(R (R Z5709 u102 102) u106 106),Z2308,Z2308⟩,⟨Z3437,Z6406,Z3437,Z3437⟩⟩,⟨⟨(R u46 Z661 46),(R Z4618 u127 127),Z7208,(R u46 Z661 46)⟩,⟨(R u65 Z1695 65),(R (R Z5329 u93 93) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),Z5798,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3666,Z6632,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3947,Z6797,(R u65 Z67 65)⟩,⟨(R u84 Z905 84),Z4845,Z7493,(R u84 Z905 84)⟩,⟨(R u46 Z1929 46),(R (R Z5535 u93 93) u102 102),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2888,Z6068,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z339 7),Z4240,Z6912,(R u7 Z339 7)⟩,⟨Z1197,Z4982,Z1197,Z1197⟩,⟨Z2105,Z5622,Z2105,Z2105⟩,⟨(R u126 Z3302 126),Z6250,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4473 u106 106),Z7079,(R Z541 u79 79)⟩,⟨(R u126 Z1544 126),Z5241,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5728 u102 102),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3495,Z6450,Z3495,Z3495⟩⟩,⟨⟨(R Z704 u110 110),Z4686,Z7260,(R Z704 u110 110)⟩,⟨Z1754,(R Z5351 u127 127),Z1754,Z1754⟩,⟨(R u51 Z2619 51),Z5839,(R u51 Z2619 51),(R u51 Z2619 51)⟩,⟨Z3718,(R Z6684 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4012 u106 106),Z6831,(R Z162 u20 20)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z4865 u106 106),Z7597,(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u7 Z1997 7),(R Z5556 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2930 u116 116),Z6114,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z386,Z4289,Z6943,Z386⟩,⟨Z1223,(R Z5005 u102 102),Z1223,Z1223⟩,⟨(R u108 Z2220 108),Z5647,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3335,Z6306,Z3335,Z3335⟩⟩,⟨⟨Z577,(R Z4518 u102 102),Z7123,Z577⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5265 u102 102),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2427,(R (R Z5751 u102 102) u127 127),Z2427,Z2427⟩,⟨Z3568,Z6504,Z3568,Z3568⟩⟩,⟨⟨Z775,(R Z4741 u106 106),Z7293,Z775⟩,⟨(R Z1815 u115 115),(R Z5371 u102 102),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨Z2678,Z5954,Z2678,Z2678⟩,⟨Z3778,Z6724,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,Z6752,(R u65 Z23 65)⟩,⟨(R u1 Z823 1),Z4791,(R Z7409 u116 116),(R u1 Z823 1)⟩,⟨Z1851,Z5401,Z1851,Z1851⟩,⟨(R u126 Z2803 126),Z6000,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z270,(R Z4080 u102 102),Z6871,Z270⟩,⟨Z1088,Z4921,Z7771,Z1088⟩,⟨Z2047,(R (R Z5585 u93 93) u127 127),Z2047,Z2047⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6172,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z446,(R Z4400 u93 93),Z7037,Z446⟩,⟨(R (R Z1312 u28 28) u58 58),Z5036,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R Z2290 u106 106) 108),(R Z5669 u106 106),(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨Z3388,Z6368,Z3388,Z3388⟩⟩,⟨⟨Z625,(R Z4565 u106 106),Z7181,Z625⟩,⟨(R u92 Z1651 92),(R Z5297 u127 127),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u108 Z2498 108),(R Z5776 u106 106),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3633,(R Z6596 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,Z6781,(R u1 Z39 1)⟩,⟨(R Z885 u20 20),Z4826,Z7463,(R Z885 u20 20)⟩,⟨Z1908,(R Z5515 u93 93),Z1908,Z1908⟩,⟨(R Z2849 u23 23),Z6036,(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨(R u71 Z322 71),Z4204,Z6896,(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R Z4966 u93 93),(R Z7815 u116 116),(R u71 Z1161 71)⟩,⟨(R Z2080 u102 102),(R Z5606 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u126 Z3201 126),Z6214,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z489 u106 106),(R Z4431 u106 106),Z7056,(R Z489 u106 106)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5206,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2336,(R (R Z5714 u102 102) u106 106),Z2336,Z2336⟩,⟨Z3445,Z6422,Z3445,Z3445⟩⟩,⟨⟨Z679,Z4637,Z7220,Z679⟩,⟨(R u65 Z1704 65),(R Z5334 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5814,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3690,Z6644,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3986,Z6806,(R u65 Z71 65)⟩,⟨Z910,(R Z4851 u102 102),Z7513,Z910⟩,⟨Z1937,(R (R Z5540 u93 93) u102 102),Z1937,Z1937⟩,⟨(R (R Z2902 u54 54) u64 64),Z6080,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4249 u127 127),Z6919,(R u7 Z343 7)⟩,⟨(R Z1206 u23 23),Z4987,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u46 Z2141 46),Z5628,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3317,Z6268,Z3317,Z3317⟩⟩,⟨⟨Z547,Z4478,Z7088,Z547⟩,⟨Z1553,(R Z5246 u127 127),Z1553,Z1553⟩,⟨Z2401,(R Z5732 u102 102),Z2401,Z2401⟩,⟨Z3522,Z6468,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z714 7),Z4716,Z7269,(R u7 Z714 7)⟩,⟨(R Z1762 u106 106),Z5356,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u51 Z2629 51),(R Z5851 u127 127),(R u51 Z2629 51),(R u51 Z2629 51)⟩,⟨Z3747,Z6706,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4022,Z6849,(R u84 Z186 84)⟩,⟨Z1032,Z4870,Z7612,Z1032⟩,⟨(R u71 Z2013 71),(R Z5562 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z6124,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨(R u1 Z396 1),Z4304,Z6962,(R u1 Z396 1)⟩,⟨(R u84 Z1227 84),(R Z5010 u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2226,(R Z5651 u127 127),Z2226,Z2226⟩,⟨Z3351,Z6318,Z3351,Z3351⟩⟩,⟨⟨(R u108 Z581 108),(R Z4527 u102 102),(R Z7143 u116 116),(R u108 Z581 108)⟩,⟨Z1614,(R Z5269 u106 106),Z1614,Z1614⟩,⟨Z2438,(R Z5757 u106 106),Z2438,Z2438⟩,⟨Z3574,Z6512,Z3574,Z3574⟩⟩,⟨⟨Z782,Z4749,Z7300,Z782⟩,⟨Z1819,(R Z5375 u106 106),Z1819,Z1819⟩,⟨Z2719,Z5962,Z2719,Z2719⟩,⟨Z3787,Z6733,Z3787,Z3787⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38682 ok38682)
