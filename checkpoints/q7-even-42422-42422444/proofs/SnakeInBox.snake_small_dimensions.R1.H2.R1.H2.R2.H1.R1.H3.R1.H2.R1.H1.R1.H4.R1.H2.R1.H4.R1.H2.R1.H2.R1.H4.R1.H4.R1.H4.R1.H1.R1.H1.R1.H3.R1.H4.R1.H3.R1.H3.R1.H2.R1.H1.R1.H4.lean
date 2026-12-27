import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s23559 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035933474257108999) (lf 57349) (lf 57349)) (node (lf 1035927981531652258) (lf 8855446056262632734764) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114362766885004) (lf 828747003226963980) (lf 114362766885004) (lf 114362766885004)) (lf 1157561459784024256)) (node (node (lf 1302673) (lf 1080958476085461016) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 9150666023434607001652) (lf 1450033) (lf 1450033)) (node (lf 2040009) (lf 8191120063133374562326) (lf 2040009) (lf 2040009)) (lf 3440955)) (node (node (lf 84023517546408279781031942) (lf 8264916049926136627228) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107986125593821334) (lf 1117002666804314170) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1603336999258325028) (lf 999900283352629284) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473785)) (node (node (lf 999887088878043286) (lf 9150593952646429409308) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 55530236715075) (lf 8412724213885960978504) (lf 55530236715075) (lf 55530236715075)) (lf 62129856716849) (lf 1080958477897957420))) (node (node (node (lf 1597603) (lf 8456421387) (lf 1597603) (lf 1597603)) (node (lf 1908913) (lf 819754096684089396) (lf 1908913) (lf 1908913)) (node (lf 16040730831) (lf 8191120057635816423436) (lf 16040730831) (lf 16040730831)) (lf 3326221)) (node (node (lf 5436219409) (lf 981884780365135896) (lf 5436219409) (lf 5436219409)) (node (lf 12953460909) (lf 8265006136212335362102) (lf 12953460909) (lf 12953460909)) (node (lf 794653) (lf 828750302701420570) (lf 794653) (lf 794653)) (lf 3227975)) (node (node (lf 85232590957989897477251082) (lf 7084369465202851627036) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685058221) (lf 123153758814266) (lf 12685058221) (lf 12685058221)) (node (lf 108203214782563297027211302) (lf 1044946175365038118) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 109960491499544)) (node (node (lf 123708011454621) (lf 9150395803058917769260) (lf 123708011454621) (lf 123708011454621)) (node (lf 1613957) (lf 1035951066443415638) (lf 1613957) (lf 1613957)) (lf 974899) (lf 1008905281906409524))) (node (node (node (lf 13221666949) (lf 123153758814215) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 8486367063997741006900) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298454544) (lf 8191291194421656813580) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3277083)) (node (node (lf 10134659219) (lf 981890277923356696) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 8265123229802647207990) (lf 12282405043) (lf 12282405043)) (node (lf 122610177917086) (lf 127555698114586) (lf 122610177917086) (lf 122610177917086)) (lf 3490139)) (node (node (lf 18143888187405) (lf 1035913683047759900) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732696716321784971294) (lf 981890277923536960) (lf 11732696716321784971294) (lf 11732696716321784971294)) (node (lf 15638257865) (lf 127555698294832) (lf 15638257865) (lf 15638257865)) (lf 981870486713761799)) (node (node (lf 12013887651) (lf 1026915279751823404) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 1008926171754922074) (lf 44535120453701) (lf 44535120453701)) (lf 8121147447) (lf 1008906381418037302))) (node (node (node (lf 1400971) (lf 136348771008632) (lf 1400971) (lf 1400971)) (node (lf 846773498580074636) (lf 8265123228703135580212) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1794259) (lf 7453232284685629177876) (lf 1794259) (lf 1794259)) (lf 3309867)) (node (node (lf 99516339626131) (lf 1117012562409111576) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447573) (lf 1080963974583681078) (lf 103916265447573) (lf 103916265447573)) (node (lf 6913040483) (lf 936849888300892192) (lf 6913040483) (lf 6913040483)) (lf 3309935)) (node (node (lf 846764701413179532) (lf 900805695837372444) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4765294659) (lf 1008911878103760960) (lf 4765294659) (lf 4765294659)) (node (lf 15973564586) (lf 1071971072872398928) (lf 15973564586) (lf 15973564586)) (lf 819749699509993516)) (node (node (lf 12148121765) (lf 8855337969871575646252) (lf 12148121765) (lf 12148121765)) (node (lf 15638077641) (lf 1117018060370149476) (lf 15638077641) (lf 15638077641)) (lf 16712130793) (lf 125351036928011)))) (node (node (node (node (lf 286739) (lf 1116998270033264704) (lf 286739) (lf 286739)) (node (lf 15637733541) (lf 1035922480751755308) (lf 15637733541) (lf 15637733541)) (node (lf 5436465227) (lf 8781343810401557757964) (lf 5436465227) (lf 5436465227)) (lf 3260675)) (node (node (lf 1433739) (lf 900818886352863256) (lf 1433739) (lf 1433739)) (node (lf 62126769446957) (lf 900819985864540214) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376087579) (lf 891813891356016662) (lf 6376087579) (lf 6376087579)) (lf 3277119)) (node (node (lf 12215050386) (lf 774704906270769180) (lf 12215050386) (lf 12215050386)) (node (lf 12953526455) (lf 126450683002938) (lf 12953526455) (lf 12953526455)) (node (lf 128108474425509) (lf 7453250308979743342630) (lf 128108474425509) (lf 128108474425509)) (lf 3219847)) (node (node (lf 53328528777241) (lf 1026906485403975708) (lf 53328528777241) (lf 53328528777241)) (node (lf 13490495683) (lf 8855464086054305038408) (lf 13490495683) (lf 13490495683)) (lf 202317723467824) (lf 94566456066059))) (node (node (node (lf 2483134469) (lf 1026940571136852058) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 981883680853540916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 1044931879968833548) (lf 14966972615) (lf 14966972615)) (lf 3260687)) (node (node (lf 14026940557) (lf 105557411708952) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607917) (lf 9150449851752004452406) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332690034767) (lf 828752501724708890) (lf 53332690034767) (lf 53332690034767)) (lf 3490121)) (node (node (lf 120407060603027) (lf 8264961085922410414108) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362559543) (lf 125352782102586) (lf 4362559543) (lf 4362559543)) (node (lf 9076870068535266394278) (lf 7453277332776530870314) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 125353654517784)) (node (node (lf 1008911880453079196) (lf 8043600165833586163756) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 47833655337027) (lf 1035953265466703958) (lf 47833655337027) (lf 47833655337027)) (lf 1666396739890462770) (lf 1116991671687872523))) (node (node (node (lf 581639) (lf 1080989264223535204) (lf 581639) (lf 581639)) (node (lf 1351106279510409228) (lf 8043681235024925491252) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15101206729) (lf 828744804740546580) (lf 15101206729) (lf 15101206729)) (lf 3211553)) (node (node (lf 10403111059) (lf 105561572507672) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 9150566945342316298294) (lf 12282388627) (lf 12282388627)) (node (lf 6510223393) (lf 8781650062872800903194) (lf 6510223393) (lf 6510223393)) (lf 3490145)) (node (node (lf 88521223397517) (lf 7379562406379015110684) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557171361) (lf 1080969471202082880) (lf 106115557171361) (lf 106115557171361)) (node (lf 16712016101) (lf 936856486981271620) (lf 16712016101) (lf 16712016101)) (lf 1008892084880637963)) (node (node (lf 29140078338083) (lf 94566456180780) (lf 29140078338083) (lf 29140078338083)) (node (lf 180325276262468) (lf 1026940570264436826) (lf 180325276262468) (lf 180325276262468)) (lf 7986798679) (lf 1116992772475125814))) (node (node (node (lf 9887580933094851559428) (lf 85765799510040) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 401455) (lf 9150566944242804670516) (lf 401455) (lf 401455)) (node (lf 14698569875) (lf 891813891221798932) (lf 14698569875) (lf 14698569875)) (lf 3522861)) (node (node (lf 10537312389) (lf 1080987063388209176) (lf 10537312389) (lf 10537312389)) (node (lf 846777897163571348) (lf 981890277923356730) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1876195) (lf 1044946174962384928) (lf 1876195) (lf 1876195)) (lf 3441009)) (node (node (lf 6375612447) (lf 1035913683047989276) (lf 6375612447) (lf 6375612447)) (node (lf 5570617411) (lf 1026926276613275712) (lf 5570617411) (lf 5570617411)) (node (lf 69826572574823) (lf 8191291226307494019142) (lf 69826572574823) (lf 69826572574823)) (lf 864785690750451723)) (node (node (lf 15369412773) (lf 1008900880974135340) (lf 15369412773) (lf 15369412773)) (node (lf 1486230763019452426) (lf 6051198665889813790732) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 16712016057) (lf 136347495383047)))) (node (node (node (node (lf 1138821) (lf 1117002668079775816) (lf 1138821) (lf 1138821)) (node (lf 1908903) (lf 7084369478396991160372) (lf 1908903) (lf 1908903)) (node (lf 5302214727) (lf 828752500785184780) (lf 5302214727) (lf 5302214727)) (lf 3482023)) (node (node (lf 1695919) (lf 1026919677798285336) (lf 1695919) (lf 1695919)) (node (lf 11216124835161333678124) (lf 1026920777309962294) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 122610245001371) (lf 127555698081814) (lf 122610245001371) (lf 122610245001371)) (lf 3440961)) (node (node (lf 1261025489527685140) (lf 7379508363183486566428) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16711622837) (lf 1026940568519524410) (lf 16711622837) (lf 16711622837)) (node (lf 127558718603428) (lf 882806693175001126) (lf 127558718603428) (lf 127558718603428)) (lf 3408255)) (node (node (lf 87045020344130017658339344) (lf 810742494819418156) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15369543875) (lf 1080973870188331080) (lf 15369543875) (lf 15369543875)) (lf 132506789224625) (lf 98959939239947))) (node (node (node (lf 1155205) (lf 1080983766665396314) (lf 1155205) (lf 1155205)) (node (lf 11745468587) (lf 1080962874132086836) (lf 11745468587) (lf 11745468587)) (node (lf 62127843434569) (lf 936849886958714892) (lf 62127843434569) (lf 62127843434569)) (lf 3162391)) (node (node (lf 11879587985) (lf 123151745237016) (lf 11879587985) (lf 11879587985)) (node (lf 16174686353) (lf 8412616117599299239990) (lf 16174686353) (lf 16174686353)) (node (lf 69825364451415) (lf 828755800259641370) (lf 69825364451415) (lf 69825364451415)) (lf 3211601)) (node (node (lf 981871590655615114) (lf 9150404801462079504412) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8523358263) (lf 136347898544186) (lf 8523358263) (lf 8523358263)) (node (lf 9076870067985174806694) (lf 999900283755282474) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 774704907143184412)) (node (node (lf 2885984291) (lf 8855256905078282829868) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 1117019159478976598) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1859795) (lf 98965375664180))) (node (node (node (lf 13422952580) (lf 125352782102539) (lf 13422952580) (lf 13422952580)) (node (lf 103915460059277) (lf 9150485879449511854132) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101206673) (lf 828747003763834900) (lf 15101206673) (lf 15101206673)) (lf 3227941)) (node (node (lf 14161240211) (lf 119852807929880) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856932) (lf 9150593966940080570422) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101321377) (lf 7453232291282698944544) (lf 15101321377) (lf 15101321377)) (lf 3424613)) (node (node (lf 103914386186381) (lf 8412580074508629049372) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197630113) (lf 8412697187890150195264) (lf 141300197630113) (lf 141300197630113)) (node (lf 16175145161) (lf 936857586492899398) (lf 16175145161) (lf 16175145161)) (lf 1035913685531148316)) (node (node (lf 55528357404677) (lf 8265006130714777223212) (lf 55528357404677) (lf 55528357404677)) (node (lf 14027399367) (lf 8486529217773582450784) (lf 14027399367) (lf 14027399367)) (lf 16712130743) (lf 109955995090955))) (node (node (node (lf 11611021453) (lf 1026906483658555416) (lf 11611021453) (lf 11611021453)) (node (lf 385063) (lf 8855446060660679245876) (lf 385063) (lf 385063)) (node (lf 14094467220) (lf 127555698065428) (lf 14094467220) (lf 14094467220)) (lf 3375413)) (node (node (lf 1237015) (lf 126452293746712) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 1080969471201902650) (lf 1499191) (lf 1499191)) (node (lf 15504007363) (lf 7453232293481722200100) (lf 15504007363) (lf 15504007363)) (lf 3359091)) (node (node (lf 6375596055) (lf 8412697168098940895260) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 1116998269160849472) (lf 15235326147) (lf 15235326147)) (node (lf 13503584176538181550126) (lf 1071984269562069086) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1008900880973791239)) (node (node (lf 8412526040113556504708) (lf 94566456410156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698504387) (lf 1044916486805815308) (lf 14698504387) (lf 14698504387)) (lf 8523735135) (lf 900825483422728203)))) (node (node (node (node (lf 1204363) (lf 123154631229526) (lf 1204363) (lf 1204363)) (node (lf 1515685) (lf 8412535051706494795828) (lf 1515685) (lf 1515685)) (node (lf 7449862223) (lf 7453232280287582666764) (lf 7449862223) (lf 7449862223)) (lf 3195149)) (node (node (lf 3288473613) (lf 98964502642712) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 100064014319670) (lf 106114751783085) (lf 106114751783085)) (node (lf 122060489179290) (lf 6051252716781923729434) (lf 122060489179290) (lf 122060489179290)) (lf 3195205)) (node (node (lf 1269787) (lf 8486313007608072929308) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 1026943867054456890) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 61029808136231) (lf 999900283486847014) (lf 61029808136231) (lf 61029808136231)) (lf 94567328481304)) (node (node (lf 123705863954589) (lf 8264952087519248678956) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369576645) (lf 1080983764853276758) (lf 15369576645) (lf 15369576645)) (lf 1085498367650955440) (lf 900818890849321012))) (node (node (node (lf 10000375941) (lf 119856096591962) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 864790090273521716) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 8191246158425383026700) (lf 62128917192721) (lf 62128917192721)) (lf 3408153)) (node (node (lf 1543675923) (lf 136347495383064) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 1008906378532274230) (lf 3959857203) (lf 3959857203)) (node (lf 1008928926708908190) (lf 8191147086930162090010) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359063)) (node (node (lf 18143888236565) (lf 85767678803996) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523309103) (lf 8486403099391829803072) (lf 8523309103) (lf 8523309103)) (node (lf 136905372803303) (lf 891813893100847152) (lf 136905372803303) (lf 136905372803303)) (lf 85765799510027)) (node (node (lf 11476967587) (lf 900814488306401324) (lf 11476967587) (lf 11476967587)) (node (lf 126457260597442) (lf 8412724223781565628506) (lf 126457260597442) (lf 126457260597442)) (lf 2023543) (lf 900819985864507399))) (node (node (node (lf 352267) (lf 126452293746699) (lf 352267) (lf 352267)) (node (lf 846773498580123812) (lf 1035926877187522612) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1728595) (lf 828750302298767380) (lf 1728595) (lf 1728595)) (lf 3162411)) (node (node (lf 29139004465171) (lf 1008926169741606936) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740181) (lf 1026920779055136822) (lf 101716973740181) (lf 101716973740181)) (node (lf 17248821409) (lf 1044931881311010848) (lf 17248821409) (lf 17248821409)) (lf 3359079)) (node (node (lf 720662262378037388) (lf 864776898818342940) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1153027620096835744) (lf 981890280339488832) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 16040681643) (lf 999910180299456586) (lf 16040681643) (lf 16040681643)) (lf 85771236130844)) (node (node (lf 12148056227) (lf 9150449846254446313516) (lf 12148056227) (lf 12148056227)) (node (lf 1646791) (lf 1080987064327864416) (lf 1646791) (lf 1646791)) (lf 25233924214) (lf 119856096297018))) (node (node (node (lf 11611119757) (lf 94561892663320) (lf 11611119757) (lf 11611119757)) (node (lf 16040468655) (lf 9150611980239078457396) (lf 16040468655) (lf 16040468655)) (node (lf 12618104419007622332438) (lf 6125039690877872898070) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3506485)) (node (node (lf 47830836387863) (lf 7084324429206577840156) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107986675685277862) (lf 1008916274136809530) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1876069) (lf 1044931881579446308) (lf 1876069) (lf 1876069)) (lf 3375481)) (node (node (lf 14966595743) (lf 981870489130188828) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 8265123239698251857992) (lf 14161633475) (lf 14161633475)) (lf 16040911055) (lf 1026915282369413164)) (node (node (lf 12282290339) (lf 9150566939844758159404) (lf 12282290339) (lf 12282290339)) (node (lf 14027415749) (lf 8781325796003048243212) (lf 14027415749) (lf 14027415749)) (lf 17249018049) (lf 981890277923356683))))) (node (node (node (node (node (lf 155653) (lf 1035933474257109003) (lf 155653) (lf 155653)) (node (lf 11879637157) (lf 1008900882987483180) (lf 11879637157) (lf 11879637157)) (node (lf 13960298636) (lf 7453178237092054122508) (lf 13960298636) (lf 13960298636)) (lf 3162371)) (node (node (lf 1433745) (lf 94566456066072) (lf 1433745) (lf 1433745)) (node (lf 35737416622125) (lf 1080962875072053300) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711950537) (lf 828759098526138390) (lf 16711950537) (lf 16711950537)) (lf 3473723)) (node (node (lf 100615985488019) (lf 8412490002516081475612) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719541) (lf 109959619084346) (lf 106115288719541) (lf 106115288719541)) (node (lf 1603336999258325028) (lf 127555698196516) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506553)) (node (node (lf 1318945) (lf 1008892086894460956) (lf 1318945) (lf 1318945)) (node (lf 1459205866317692932) (lf 8855446071655795523656) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 202317723713616) (lf 1116987273641295883))) (node (node (node (lf 873787397950750852) (lf 1008926169741606919) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1908921) (lf 864790088797077556) (lf 1908921) (lf 1908921)) (node (lf 13893198023) (lf 1044928581433901068) (lf 13893198023) (lf 13893198023)) (lf 3162383)) (node (node (lf 1187981) (lf 1008906378532012056) (lf 1187981) (lf 1187981)) (node (lf 11879686289) (lf 8412580088802280210486) (lf 11879686289) (lf 11879686289)) (node (lf 191321466421276) (lf 7453205266386399789082) (lf 191321466421276) (lf 191321466421276)) (lf 3293511)) (node (node (lf 85232590957989897410068490) (lf 7379517370382741323804) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685058205) (lf 1035953265466703930) (lf 12685058205) (lf 12685058205)) (node (lf 131407277777095) (lf 1044949473899970598) (lf 131407277777095) (lf 131407277777095)) (lf 9328836632)) (node (node (lf 123708011454609) (lf 810742499382820908) (lf 123708011454609) (lf 123708011454609)) (node (lf 15369543813) (lf 1080987063388209238) (lf 15369543813) (lf 15369543813)) (lf 811091) (lf 1026919677798285323))) (node (node (node (lf 13221798021) (lf 123153758814219) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510458404) (lf 8855301945472603127860) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448521) (lf 1044957168736649228) (lf 14027448521) (lf 14027448521)) (lf 3293467)) (node (node (lf 10403094675) (lf 1008911876090232856) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 8412697182392592056374) (lf 12148170915) (lf 12148170915)) (node (lf 1843297) (lf 1044946174559731738) (lf 1843297) (lf 1843297)) (lf 3178845)) (node (node (lf 1946329101) (lf 1080949679992553500) (lf 1946329101) (lf 1946329101)) (node (lf 1581121) (lf 1008911876090413120) (lf 1581121) (lf 1581121)) (node (lf 136905372803301) (lf 8191264192615101841456) (lf 136905372803301) (lf 136905372803301)) (lf 981870486713761803)) (node (node (lf 15235113123) (lf 1035922479140782124) (lf 15235113123) (lf 15235113123)) (node (lf 1477224663142154308) (lf 8486529214475047567450) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 8523800679) (lf 1026920777309929483))) (node (node (node (lf 1663115) (lf 774704900767711256) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 8412697181293080428596) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 828755799856988180) (lf 1728707) (lf 1728707)) (lf 3391789)) (node (node (lf 10537312403) (lf 119855223881752) (lf 10537312403) (lf 10537312403)) (node (lf 101716973625493) (lf 1116992771602710582) (lf 101716973625493) (lf 101716973625493)) (node (lf 6778806339) (lf 999900283084193824) (lf 6778806339) (lf 6778806339)) (lf 3342703)) (node (node (lf 2214846491) (lf 981870486714236956) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 8486529200181396406336) (lf 5033730115) (lf 5033730115)) (node (lf 15168258218) (lf 127558248497246) (lf 15168258218) (lf 15168258218)) (lf 94561892663303)) (node (node (lf 11611185285) (lf 9150485875051465343020) (lf 11611185285) (lf 11611185285)) (node (lf 1712329) (lf 1117019159881777254) (lf 1712329) (lf 1712329)) (lf 16712130745) (lf 125353654517818)))) (node (node (node (node (lf 548883) (lf 105561572507659) (lf 548883) (lf 548883)) (node (lf 1450151) (lf 1080958477025542188) (lf 1450151) (lf 1450151)) (node (lf 5436465223) (lf 6272613637970259607564) (lf 5436465223) (lf 5436465223)) (lf 3293443)) (node (node (lf 1695883) (lf 98961818288152) (lf 1695883) (lf 1695883)) (node (lf 62125695672337) (lf 100061329965110) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107586587) (lf 909828289865531414) (lf 6107586587) (lf 6107586587)) (lf 3350935)) (node (node (lf 12215107735) (lf 6715425576528734748700) (lf 12215107735) (lf 12215107735)) (node (lf 136902151184567) (lf 136347495612474) (lf 136902151184567) (lf 136902151184567)) (node (lf 125909316706469) (lf 1044928583178731558) (lf 125909316706469) (lf 125909316706469)) (lf 3416479)) (node (node (lf 53330676293661) (lf 1035913684658733084) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571876035) (lf 1026930674659786824) (lf 125907571876035) (lf 125907571876035)) (lf 132507192074449) (lf 94567329153068))) (node (node (node (lf 4630618117) (lf 1035947767908483083) (lf 4630618117) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 1008905279020417076) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040714439) (lf 882806691430170636) (lf 16040714439) (lf 16040714439)) (lf 3293455)) (node (node (lf 1319057) (lf 109955995090968) (lf 1319057) (lf 1319057)) (node (lf 132503030833297) (lf 864791192469504054) (lf 132503030833297) (lf 132503030833297)) (node (lf 69825498701915) (lf 7453223280784909303834) (lf 69825498701915) (lf 69825498701915)) (lf 3162443)) (node (node (lf 120407194820755) (lf 8412535038512355262492) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362559535) (lf 1117019159478976570) (lf 4362559535) (lf 4362559535)) (node (lf 8781695141208057757862) (lf 1044931881982099498) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 136348770959384)) (node (node (lf 1008911880453079184) (lf 8264961094718503436332) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 56630151028807) (lf 1080989262411497558) (lf 56630151028807) (lf 56630151028807)) (lf 2023651) (lf 1116991672963498036))) (node (node (node (lf 1187973) (lf 1117018059967332363) (lf 1187973) (lf 1187973)) (node (lf 97318390292645) (lf 8265042163909842763828) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948553) (lf 6051225691885624573972) (lf 16174948553) (lf 16174948553)) (lf 3244321)) (node (node (lf 12013723795) (lf 1035937872303685656) (lf 12013723795) (lf 12013723795)) (node (lf 819754100241744018) (lf 981884782781349942) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1585320401457250336) (lf 828752502127362080) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3514795)) (node (node (lf 103914654638235) (lf 864776896133988380) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557105825) (lf 1116998268757917760) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638241481) (lf 999906881764573252) (lf 15638241481) (lf 15638241481)) (lf 1008892087766876188)) (node (node (lf 55528894275619) (lf 7379562415175108132908) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912455614661) (lf 9150666044325327929434) (lf 114912455614661) (lf 114912455614661)) (lf 7986798647) (lf 100064014286859))) (node (node (node (lf 9887652990688889487364) (lf 85767678558232) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449485359) (lf 981883683269722164) (lf 7449485359) (lf 7449485359)) (node (lf 1728709) (lf 909828289731313684) (lf 1728709) (lf 1728709)) (lf 3178801)) (node (node (lf 12147990677) (lf 1117015860944044056) (lf 12147990677) (lf 12147990677)) (node (lf 828761849185206420) (lf 1008911876090232890) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15369789635) (lf 1044949473497317408) (lf 15369789635) (lf 15369789635)) (lf 3457393)) (node (node (lf 2080595991) (lf 1116978477548617756) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 9150620994035402981440) (lf 13356277955) (lf 13356277955)) (node (lf 62129856897071) (lf 1044949476047454278) (lf 62129856897071) (lf 62129856897071)) (lf 864785695783780396)) (node (node (lf 15369281669) (lf 1026915279752052780) (lf 15369281669) (lf 15369281669)) (node (lf 12175256455500754599946) (lf 6272559594774731063308) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1153058410315186360) (lf 136347495383051)))) (node (node (node (node (lf 1204357) (lf 109960491941960) (lf 1204357) (lf 1204357)) (node (lf 12416589989) (lf 7379517383576880857140) (lf 12416589989) (lf 12416589989)) (node (lf 6375989323) (lf 7453223273088327909388) (lf 6375989323) (lf 6375989323)) (lf 3514795)) (node (node (lf 927837191354318986) (lf 1035926877187244056) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11216124826914795126800) (lf 1035927976698921014) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 120410684874907) (lf 1071957876451164182) (lf 120410684874907) (lf 120410684874907)) (lf 3473729)) (node (node (lf 153933305790484) (lf 810733700605444124) (lf 153933305790484) (lf 153933305790484)) (node (lf 16711688377) (lf 1080983764853276730) (lf 16711688377) (lf 16711688377)) (node (lf 125909249589412) (lf 891813892429758502) (lf 125909249589412) (lf 125909249589412)) (lf 3441023)) (node (node (lf 87046200935750735069642768) (lf 7084360466799689891884) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1646789) (lf 1117002667207360584) (lf 1646789) (lf 1646789)) (lf 141303419117745) (lf 98965375107124))) (node (node (node (lf 1220741) (lf 1117012562409111563) (lf 1220741) (lf 1220741)) (node (lf 11611234467) (lf 1116991671687921716) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192783) (lf 127555697999884) (lf 62128917192783) (lf 62128917192783)) (lf 3211543)) (node (node (lf 14027071633) (lf 125351036928024) (lf 14027071633) (lf 14027071633)) (node (lf 8855301943827497320592) (lf 8486403093894271664182) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123710025195727) (lf 7674611231267590848538) (lf 123710025195727) (lf 123710025195727)) (lf 3244369)) (node (node (lf 981870491076804746) (lf 819740902544556060) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8523358255) (lf 8043681241621995257920) (lf 8523358255) (lf 8523358255)) (node (lf 136904835916005) (lf 127555698245674) (lf 136904835916005) (lf 136904835916005)) (lf 810733704162213916)) (node (node (lf 2886000675) (lf 9150404810258172526636) (lf 2886000675) (lf 2886000675)) (node (lf 127007083520195) (lf 126452293746774) (lf 127007083520195) (lf 127007083520195)) (lf 1859763) (lf 100059450884107))) (node (node (node (lf 1138699) (lf 1080990361923141643) (lf 1138699) (lf 1138699)) (node (lf 103915728511141) (lf 900818889976905780) (lf 103915728511141) (lf 103915728511141)) (node (lf 16174948497) (lf 7453178241490100633620) (lf 16174948497) (lf 16174948497)) (lf 3211559)) (node (node (lf 7748434236364146507923) (lf 123151745466392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347856916) (lf 1008906380545622070) (lf 169328347856916) (lf 169328347856916)) (node (lf 141302345490641) (lf 8191120068630932701216) (lf 141302345490641) (lf 141302345490641)) (lf 3457381)) (node (node (lf 88521223348365) (lf 8486367050803601473564) (lf 88521223348365) (lf 88521223348365)) (node (lf 869298094524989600) (lf 8486484164185122619456) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16712016073) (lf 999907981276201030) (lf 16712016073) (lf 16712016073)) (lf 1116978477548142603)) (node (node (lf 55528894275589) (lf 8412580083304722071596) (lf 55528894275589) (lf 55528894275589)) (node (lf 128107132035271) (lf 8855464099248444571744) (lf 128107132035271) (lf 128107132035271)) (lf 16577781943) (lf 109960491499578))) (node (node (node (lf 95118293049477) (lf 1035913683047514136) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 9150593965840568942644) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 6125012669280108625942) (lf 52232641372183) (lf 52232641372183)) (lf 3391797)) (node (node (lf 30238247673875) (lf 131949851967512) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691307031) (lf 1116998268757737530) (lf 3691307031) (lf 3691307031)) (node (lf 15504007331) (lf 828755800930730020) (lf 15504007331) (lf 15504007331)) (lf 3391859)) (node (node (lf 778271) (lf 8486484144393913319452) (lf 778271) (lf 778271)) (node (lf 13624729795) (lf 981894675970048072) (lf 13624729795) (lf 13624729795)) (lf 16175194343) (lf 1008900880973791243)) (node (node (lf 1368103) (lf 8265123224305089069100) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 5682272791614206427148) (lf 1663171) (lf 1663171)) (lf 1720444884563640414) (lf 900825487919087680)))) (node (node (node (node (lf 1335435) (lf 126450683002891) (lf 1335435) (lf 1335435)) (node (lf 1908901) (lf 8486322028001467220020) (lf 1908901) (lf 1908901)) (node (lf 14027448523) (lf 8191102043237306908684) (lf 14027448523) (lf 14027448523)) (lf 3244301)) (node (node (lf 5435957261) (lf 100059450884120) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 7379562420672666271798) (lf 132503030849709) (lf 132503030849709)) (node (lf 120410617757850) (lf 6125039693076896153626) (lf 120410617757850) (lf 120410617757850)) (lf 3227973)) (node (node (lf 50031738724379) (lf 8855247889082935050268) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559221) (lf 1035951066443415610) (lf 12953559221) (lf 12953559221)) (node (lf 13208400242012121219142) (lf 127555698212902) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 98965375057944)) (node (node (lf 123708011454623) (lf 8412526040109193527340) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490495621) (lf 1117012562409111638) (lf 13490495621) (lf 13490495621)) (lf 1153054011731607728) (lf 981883684142137396))) (node (node (node (lf 11074117765) (lf 1035951066443415563) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 8043645206227906461748) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502259728) (lf 1044943974596919308) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3490073)) (node (node (lf 1812111379) (lf 8456192024) (lf 1812111379) (lf 1812111379)) (node (lf 3557187619) (lf 1035927976699150390) (lf 3557187619) (lf 3557187619)) (node (lf 123160269373598) (lf 909828290133966874) (lf 123160269373598) (lf 123160269373598)) (lf 3408215)) (node (node (lf 18143888236557) (lf 981870486714007580) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523309087) (lf 8855337980866691924032) (lf 8523309087) (lf 8523309087)) (node (lf 16175145191) (lf 909828291610361904) (lf 16175145191) (lf 16175145191)) (lf 85771235573788)) (node (node (lf 12013838499) (lf 94563771826220) (lf 12013838499) (lf 12013838499)) (node (lf 126457663258823) (lf 8486511200076538052698) (lf 126457663258823) (lf 126457663258823)) (lf 8523817079) (lf 900819985864507403))) (node (node (node (lf 614411) (lf 1117024657037197323) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 1080962874132316212) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 7453205263087864905748) (lf 6107619411) (lf 6107619411)) (lf 3195179)) (node (node (lf 29139004497941) (lf 1026940568519524376) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996995749) (lf 9150620988537844842550) (lf 103915996995749) (lf 103915996995749)) (node (lf 141302345375905) (lf 882806692772347936) (lf 141302345375905) (lf 141302345375905)) (lf 3424615)) (node (node (lf 846764701413228692) (lf 8265042150715703230492) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1153027619828400288) (lf 8412724209487914467392) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15235375275) (lf 127556906319946) (lf 15235375275) (lf 15235375275)) (lf 810742494416699403)) (node (node (lf 15369281699) (lf 864785694911365164) (lf 15369281699) (lf 15369281699)) (node (lf 14027399365) (lf 1117015861346893920) (lf 14027399365) (lf 14027399365)) (lf 25233924214) (lf 123151745236999))) (node (node (node (lf 6346382602072256233604) (lf 900814488306286616) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 1026919679543509044) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248573974) (lf 828750302432985110) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3522869)) (node (node (lf 47832447000599) (lf 7379472334386467536924) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107986675685277846) (lf 1026930672914726970) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 55531981545509) (lf 882806693040783396) (lf 55531981545509) (lf 55531981545509)) (lf 3408249)) (node (node (lf 10671579287) (lf 8412724189696705167388) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 8855419050058031251528) (lf 15235375299) (lf 15235375299)) (lf 16040911023) (lf 1035922479140667403)) (node (node (lf 12282355879) (lf 981879285223211052) (lf 12282355879) (lf 12282355879)) (node (lf 14027415693) (lf 5903651734897633214476) (lf 14027415693) (lf 14027415693)) (lf 17248952545) (lf 1008911876090232843))))) (node (node (node (node (node (lf 286725) (lf 1080969471201902603) (lf 286725) (lf 286725)) (node (lf 12416508069) (lf 1026915281496997932) (lf 12416508069) (lf 12416508069)) (node (lf 13557596300) (lf 8191048000041778364428) (lf 13557596300) (lf 13557596300)) (lf 3195139)) (node (node (lf 1695889) (lf 98959939239960) (lf 1695889) (lf 1695889)) (node (lf 62125695688749) (lf 1116991672091082804) (lf 62125695688749) (lf 62125695688749)) (node (lf 16644833480) (lf 7453277321781414592534) (lf 16644833480) (lf 16644833480)) (lf 3506491)) (node (node (lf 100066162565266) (lf 8486276978811053899804) (lf 100066162565266) (lf 100066162565266)) (node (lf 12416639157) (lf 123151745466426) (lf 12416639157) (lf 12416639157)) (node (lf 195719848296484) (lf 8191264186018032074788) (lf 195719848296484) (lf 195719848296484)) (lf 3539321)) (node (node (lf 35736342749209) (lf 8486529180390187106332) (lf 35736342749209) (lf 35736342749209)) (node (lf 11953940559313576148996) (lf 9150593976835685220424) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 202317723713584) (lf 1116987274916986924))) (node (node (node (lf 1089541) (lf 1008926169741606923) (lf 1089541) (lf 1089541)) (node (lf 1044936280432230564) (lf 900818886352912436) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14966972619) (lf 828759097855049740) (lf 14966972619) (lf 14966972619)) (lf 3211535)) (node (node (lf 10805715085) (lf 1026920777309929496) (lf 10805715085) (lf 10805715085)) (node (lf 16174686381) (lf 8486367065097252634678) (lf 16174686381) (lf 16174686381)) (node (lf 1826911) (lf 6272631660065350516762) (lf 1826911) (lf 1826911)) (lf 3342663)) (node (node (lf 87421711769747) (lf 819740899860201500) (lf 87421711769747) (lf 87421711769747)) (node (lf 12684992669) (lf 1080989262411497530) (lf 12684992669) (lf 12684992669)) (node (lf 135805324288199) (lf 1044957170481479718) (lf 135805324288199) (lf 135805324288199)) (lf 119856096296984)) (node (node (lf 864779649745649808) (lf 819749694074175532) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15369543813) (lf 1117015860944044118) (lf 15369543813) (lf 15369543813)) (lf 811059) (lf 1035926877187244043))) (node (node (node (lf 188423) (lf 123154631475296) (lf 188423) (lf 188423)) (node (lf 1351106279510458380) (lf 9150449850652492824628) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15101206735) (lf 8781650055176219508748) (lf 15101206735) (lf 15101206735)) (lf 3391773)) (node (node (lf 12013707411) (lf 1026926274868150296) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 8486484158687564480566) (lf 12148170899) (lf 12148170899)) (node (lf 6510338129) (lf 8191291202118238208026) (lf 6510338129) (lf 6510338129)) (lf 3195229)) (node (node (lf 10477894764999764770828) (lf 1116978477548388380) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 4362477601) (lf 1026926274868330560) (lf 4362477601) (lf 4362477601)) (node (lf 132506789388489) (lf 1044946176036126768) (lf 132506789388489) (lf 132506789388489)) (lf 981870490002604060)) (node (node (lf 8338730055520019054755) (lf 1080958476085575724) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 180324806475844) (lf 8855464095949909688410) (lf 180324806475844) (lf 180324806475844)) (lf 8523800663) (lf 1035927976698888203))) (node (node (node (lf 1155085) (lf 810733698323546136) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 8486484157588052852788) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 828759098391920660) (lf 1728659) (lf 1728659)) (lf 3440941)) (node (node (lf 12147925139) (lf 1026943867054456856) (lf 12147925139) (lf 12147925139)) (node (lf 103915996881045) (lf 900825483422728250) (lf 103915996881045) (lf 103915996881045)) (node (lf 6778806307) (lf 127555698163744) (lf 6778806307) (lf 6778806307)) (lf 3375473)) (node (node (lf 2214846487) (lf 1008892084881113116) (lf 2214846487) (lf 2214846487)) (node (lf 5570601027) (lf 8855464081656258527296) (lf 5570601027) (lf 5570601027)) (node (lf 130857051963562) (lf 1071978769453793374) (lf 130857051963562) (lf 130857051963562)) (lf 94561892663307)) (node (node (lf 15369347237) (lf 900814491930394668) (lf 15369347237) (lf 15369347237)) (node (lf 1908937) (lf 1117024657439916144) (lf 1908937) (lf 1908937)) (lf 17249018089) (lf 126450682773515)))) (node (node (node (node (lf 548899) (lf 1026930675532202056) (lf 548899) (lf 548899)) (node (lf 15637815463) (lf 1116987274044571692) (lf 15637815463) (lf 15637815463)) (node (lf 6376005711) (lf 828750301761896460) (lf 6376005711) (lf 6376005711)) (lf 3318163)) (node (node (lf 1433759) (lf 981883680853491736) (lf 1433759) (lf 1433759)) (node (lf 62126769446929) (lf 981884780365168694) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232909840411) (lf 936849887629803542) (lf 52232909840411) (lf 52232909840411)) (lf 3375425)) (node (node (lf 100066162565266) (lf 810733698726395932) (lf 100066162565266) (lf 100066162565266)) (node (lf 16711622839) (lf 8456421434) (lf 16711622839) (lf 16711622839)) (node (lf 128108474179749) (lf 828759099599880230) (lf 128108474179749) (lf 128108474179749)) (lf 3359103)) (node (node (lf 35736342700049) (lf 9150666010240467468316) (lf 35736342700049) (lf 35736342700049)) (node (lf 1614019) (lf 1035937873914544200) (lf 1614019) (lf 1614019)) (lf 141303419363537) (lf 819754091852234763))) (node (node (node (lf 2483200005) (lf 1035947770391609434) (lf 2483200005) (lf 2483200005)) (node (lf 10994520702001000833034) (lf 1026919677798334516) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 16040845519) (lf 891813890684928012) (lf 16040845519) (lf 16040845519)) (lf 3326223)) (node (node (lf 1450129) (lf 5771837464) (lf 1450129) (lf 1450129)) (node (lf 12953460881) (lf 8043681236124437119030) (lf 12953460881) (lf 12953460881)) (node (lf 69825498701911) (lf 828753601236353050) (lf 69825498701911) (lf 69825498701911)) (lf 3195211)) (node (node (lf 711654513434574986) (lf 8486322014807327686684) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4362559519) (lf 126452293746746) (lf 4362559519) (lf 4362559519)) (node (lf 9076843046387410583718) (lf 909828291207708714) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 8455913483)) (node (node (lf 1008911880453062800) (lf 8412535047308448284716) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 56630687899719) (lf 125352782102614) (lf 56630687899719) (lf 56630687899719)) (lf 2023635) (lf 98964502642695))) (node (node (node (lf 1646725) (lf 1117018061242564708) (lf 1646725) (lf 1646725)) (node (lf 103915728511147) (lf 8486403092794760036404) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027399313) (lf 6272586620770541846548) (lf 14027399313) (lf 14027399313)) (lf 3277089)) (node (node (lf 14161207443) (lf 1117002666804314136) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 8412724203990356328502) (lf 1482805) (lf 1482805)) (node (lf 15101321425) (lf 7453223284083444187168) (lf 15101321425) (lf 15101321425)) (lf 3375461)) (node (node (lf 86322065875085) (lf 8043645193033766928412) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115288670369) (lf 105561572687936) (lf 106115288670369) (lf 106115288670369)) (node (lf 136905372803273) (lf 127556503666756) (lf 136905372803273) (lf 136905372803273)) (lf 1026906486276390940)) (node (node (lf 29140078338053) (lf 864785692227010604) (lf 29140078338053) (lf 29140078338053)) (node (lf 13490512069) (lf 1080983765792981082) (lf 13490512069) (lf 13490512069)) (lf 7986667575) (lf 105557411708939))) (node (node (node (lf 9887652997286160605194) (lf 981870486713761816) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3154468903) (lf 8412724202890844700724) (lf 3154468903) (lf 3154468903)) (node (lf 1728661) (lf 936849887495585812) (lf 1728661) (lf 1728661)) (lf 3211569)) (node (node (lf 12147925125) (lf 123153758814232) (lf 12147925125) (lf 12147925125)) (node (lf 846776247694688404) (lf 1026926274868150330) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15369789603) (lf 1071984265401319456) (lf 15369789603) (lf 15369789603)) (lf 3482023)) (node (node (lf 253979) (lf 85770363387932) (lf 253979) (lf 253979)) (node (lf 13624713411) (lf 1035933475868033088) (lf 13624713411) (lf 13624713411)) (node (lf 69826572574799) (lf 1044957172628963398) (lf 69826572574799) (lf 69826572574799)) (lf 981879282806915083)) (node (node (lf 99517413499013) (lf 1035922479141011500) (lf 99517413499013) (lf 99517413499013)) (node (lf 14698537163) (lf 828743704692031500) (lf 14698537163) (lf 14698537163)) (lf 2105533) (lf 136348770959418)))) (node (node (node (node (lf 1335429) (lf 119856096297046) (lf 1335429) (lf 1335429)) (node (lf 1450149) (lf 8043600170231632674868) (lf 1450149) (lf 1450149)) (node (lf 6375989319) (lf 1044925282898968588) (lf 6375989319) (lf 6375989319)) (lf 3383707)) (node (node (lf 1187857) (lf 1080962874132037656) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491191824) (lf 1080963973643714614) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122060489244874) (lf 1044943975268007958) (lf 122060489244874) (lf 122060489244874)) (lf 3522881)) (node (node (lf 153933775577110) (lf 8043591149838238384156) (lf 153933775577110) (lf 153933775577110)) (node (lf 1116998273120780468) (lf 1117012562409111610) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 127558718357668) (lf 909828290939273254) (lf 127558718357668) (lf 127558718357668)) (lf 3473791)) (node (node (lf 87046201075363972919820304) (lf 7379508371979579588652) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369576645) (lf 1008926169741606998) (lf 15369576645) (lf 15369576645)) (lf 1153054011731804368) (lf 864790088797028363))) (node (node (node (lf 1351813) (lf 1117012563684425818) (lf 1351813) (lf 1351813)) (node (lf 11745452195) (lf 98964502691892) (lf 11745452195) (lf 11745452195)) (node (lf 62128917192777) (lf 1071957875780075532) (lf 62128917192777) (lf 62128917192777)) (lf 3227927)) (node (node (lf 14027202705) (lf 126450682773528) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 9150485880549023481910) (lf 1466419) (lf 1466419)) (node (lf 123710025195679) (lf 8191120065332397817882) (lf 123710025195679) (lf 123710025195679)) (lf 3260753)) (node (node (lf 981871590588432522) (lf 864776894657544220) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8523358239) (lf 8265042170506912530496) (lf 8523358239) (lf 8523358239)) (node (lf 128108608659657) (lf 1044946175633473578) (lf 128108608659657) (lf 128108608659657)) (lf 819740903416971292)) (node (node (lf 3422871587) (lf 819749698637578284) (lf 3422871587) (lf 3422871587)) (node (lf 113263121064130) (lf 131949851967574) (lf 113263121064130) (lf 113263121064130)) (lf 1728691) (lf 100064886734902))) (node (node (node (lf 106507) (lf 1117019159478976523) (lf 106507) (lf 106507)) (node (lf 103915728511117) (lf 981883680853770292) (lf 103915728511117) (lf 103915728511117)) (node (lf 132506252353681) (lf 6051252713483388846100) (lf 132506252353681) (lf 132506252353681)) (lf 3227943)) (node (node (lf 1220629) (lf 126450683002904) (lf 1220629) (lf 1220629)) (node (lf 1387137825643986964) (lf 8855464076158700388406) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 17248821457) (lf 828759099197227040) (lf 17248821457) (lf 17248821457)) (lf 3506533)) (node (node (lf 103914654638221) (lf 8855301932278463594524) (lf 103914654638221) (lf 103914654638221)) (node (lf 1153027620096901296) (lf 8855419045659984740416) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9150666052579048063176) (lf 127556637884486) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 1116978478823964700)) (node (node (lf 10773132750418740527108) (lf 8486367059599694495788) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14027399367) (lf 1026943868799320160) (lf 14027399367) (lf 14027399367)) (lf 136356019617974) (lf 5771837451))) (node (node (node (lf 10537246853) (lf 1080949679992307736) (lf 10537246853) (lf 10537246853)) (node (lf 909359) (lf 1008905281033994292) (lf 909359) (lf 909359)) (node (lf 12618104422856248672326) (lf 828747003898052630) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3424565)) (node (node (lf 47830433718291) (lf 6715389547731715719196) (lf 47830433718291) (lf 47830433718291)) (node (lf 101717107957927) (lf 105561572507706) (lf 101717107957927) (lf 101717107957927)) (node (lf 1859779) (lf 1044928583044513828) (lf 1859779) (lf 1859779)) (lf 3539315)) (node (node (lf 10805829787) (lf 8855419025868775440412) (lf 10805829787) (lf 10805829787)) (node (lf 14161600707) (lf 1008916274136924232) (lf 14161600707) (lf 14161600707)) (lf 16175194319) (lf 1008900883859898412)) (node (node (lf 10846928735012479320070) (lf 8486484153190006341676) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1794251) (lf 828744804203675660) (lf 1794251) (lf 1794251)) (lf 17249018097) (lf 105558888153099)))) (node (node (node (node (lf 1335443) (lf 126453166162006) (lf 1335443) (lf 1335443)) (node (lf 1515697) (lf 8855256909476329340980) (lf 1515697) (lf 1515697)) (node (lf 14027448519) (lf 1044926382410612748) (lf 14027448519) (lf 14027448519)) (lf 3260685)) (node (node (lf 3288604689) (lf 864791188308672536) (lf 3288604689) (lf 3288604689)) (node (lf 12953460911) (lf 864791189785149494) (lf 12953460911) (lf 12953460911)) (node (lf 794715) (lf 6272613645666841002010) (lf 794715) (lf 794715)) (lf 3162439)) (node (node (lf 85231410240267290920763402) (lf 810733703289798684) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559213) (lf 1080987063388209210) (lf 12953559213) (lf 12953559213)) (node (lf 13208400242012121219110) (lf 1071957877524906022) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3892510731)) (node (node (lf 106113677893777) (lf 8486313016404165951532) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907571875973) (lf 119855223881814) (lf 125907571875973) (lf 125907571875973)) (lf 1153054011328954544) (lf 1008905279020367879))) (node (node (node (lf 13221601413) (lf 1117015860944044043) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 8265006135112823734324) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716465226540187664) (lf 8781541968785162420236) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3195163)) (node (node (lf 5570207763) (lf 900825483422728216) (lf 5570207763) (lf 5570207763)) (node (lf 3557187603) (lf 1116992771199778870) (lf 3557187603) (lf 3557187603)) (node (lf 1008928926708908190) (lf 936849887898239002) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490135)) (node (node (lf 15944730714125) (lf 1008892084880883740) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523276335) (lf 9150485886046581620800) (lf 8523276335) (lf 8523276335)) (node (lf 136904835915977) (lf 936849889374634032) (lf 136904835915977) (lf 136904835915977)) (lf 864776894657298443)) (node (node (lf 15235063971) (lf 981879282807029804) (lf 15235063971) (lf 15235063971)) (node (lf 126457663250626) (lf 8855446081551400173658) (lf 126457663250626) (lf 126457663250626)) (lf 8121147495) (lf 981884783653765174))) (node (node (node (lf 1155211) (lf 131949851967499) (lf 1155211) (lf 1155211)) (node (lf 846773498580123788) (lf 1116991671688151092) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5839151171) (lf 828752501322055700) (lf 5839151171) (lf 5839151171)) (lf 3244331)) (node (node (lf 83417800140907063963435012) (lf 1035947767908483096) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996995733) (lf 1035927978309894198) (lf 103915996995733) (lf 103915996995733)) (node (lf 1153045214564843680) (lf 891813892027105312) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3457383)) (node (node (lf 846764701413228684) (lf 8855337961075482624028) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445602263833815416992) (lf 8855446067257749012544) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15973761226) (lf 999913478834339920) (lf 15973761226) (lf 15973761226)) (lf 810742500255236140)) (node (node (lf 99517413499043) (lf 8043681230626878980140) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646789) (lf 1035953267077333092) (lf 1646789) (lf 1646789)) (lf 25233924214) (lf 123151745237003))) (node (node (node (lf 81605370723245044590002182) (lf 1008900880973791256) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 8855473082258443518004) (lf 16040452267) (lf 16040452267)) (node (lf 1843401) (lf 828752501456273430) (lf 1843401) (lf 1843401)) (lf 3359035)) (node (node (lf 84022336846697872777953286) (lf 774704903586414620) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076626847213796245654) (lf 1035937872303685690) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 195719848542276) (lf 891813892295540772) (lf 195719848542276) (lf 195719848542276)) (lf 3424633)) (node (node (lf 14966579355) (lf 8486511165991677591580) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 9150566955237920948296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1080995317645164718) (lf 1035922481624170540)) (node (node (lf 15503646887) (lf 8412724198492798189612) (lf 15503646887) (lf 15503646887)) (node (lf 13624713357) (lf 6051225687487578062860) (lf 13624713357) (lf 13624713357)) (lf 17248952513) (lf 1026926274868150283))))) (node (node (node (node (node (lf 548871) (lf 1116998268757737483) (lf 548871) (lf 548871)) (node (lf 1368229) (lf 8855473077860397006892) (lf 1368229) (lf 1368229)) (node (lf 13960249484) (lf 1044919785340747788) (lf 13960249484) (lf 13960249484)) (lf 3227907)) (node (node (lf 1302667) (lf 864790088797028376) (lf 1302667) (lf 1302667)) (node (lf 62126769446959) (lf 864791188308705334) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794139) (lf 882806692101259286) (lf 1794139) (lf 1794139)) (lf 3211583)) (node (node (lf 10604437650) (lf 8855211860285916020764) (lf 10604437650) (lf 10604437650)) (node (lf 136901614297269) (lf 125351037157434) (lf 136901614297269) (lf 136901614297269)) (node (lf 128108474425541) (lf 828755801064947750) (lf 128108474425541) (lf 128108474425541)) (lf 3187075)) (node (node (lf 35736342732825) (lf 8855464061865049227292) (lf 35736342732825) (lf 35736342732825)) (node (lf 13490495683) (lf 1008916276150272072) (lf 13490495683) (lf 13490495683)) (lf 1657386792661942320) (lf 94566456066055))) (node (node (node (lf 1409392645) (lf 1008926172627337306) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 98961818337332) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 8191147079233580695564) (lf 16040714443) (lf 16040714443)) (lf 3244303)) (node (node (lf 11879456909) (lf 100064014286872) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 8855301946572114755638) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332690034775) (lf 6493992588950267789338) (lf 53332690034775) (lf 53332690034775)) (lf 3457353)) (node (node (lf 120407194837147) (lf 8043600157037493141532) (lf 120407194837147) (lf 120407194837147)) (node (lf 864795044384964764) (lf 1117018059967332410) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 9076870068535266394310) (lf 828759099868315690) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 123154631229464)) (node (node (lf 1008894837821505680) (lf 7379517379178834346028) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1630279) (lf 123153758814294) (lf 1630279) (lf 1630279)) (lf 679987) (lf 1080962875944468532))) (node (node (node (lf 319495) (lf 1035953265466703883) (lf 319495) (lf 319495)) (node (lf 1351104630041640972) (lf 864790092957876276) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16174948559) (lf 1071984264059142156) (lf 16174948559) (lf 16174948559)) (lf 3178785)) (node (node (lf 14161191059) (lf 1080969471201902616) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 8855419040162426601526) (lf 12282388643) (lf 12282388643)) (node (lf 53332689952801) (lf 1044949473094664218) (lf 53332689952801) (lf 53332689952801)) (lf 3318163)) (node (node (lf 88521223397525) (lf 85770363158556) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926222913568) (lf 1035933474257289280) (lf 175926222913568) (lf 175926222913568)) (node (lf 16175145189) (lf 891820490707484740) (lf 16175145189) (lf 16175145189)) (lf 1008892084880637959)) (node (node (lf 1351717) (lf 1116987273641410604) (lf 1351717) (lf 1351717)) (node (lf 180325276262470) (lf 9150612001129799385178) (lf 180325276262470) (lf 180325276262470)) (lf 8523800631) (lf 1116992771199516683))) (node (node (node (lf 80999653353768227677749252) (lf 819740897712504856) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 8855419039062914973748) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 882806691967041556) (lf 14698569923) (lf 14698569923)) (lf 3457325)) (node (node (lf 99516339626117) (lf 1035951066443415576) (lf 99516339626117) (lf 99516339626117)) (node (lf 846777897163571364) (lf 105558888153146) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15504023779) (lf 1071957877122252832) (lf 15504023779) (lf 15504023779)) (lf 3408241)) (node (node (lf 270367) (lf 1026906483659030556) (lf 270367) (lf 270367)) (node (lf 5033746499) (lf 9150611986836148224064) (lf 5033746499) (lf 5033746499)) (node (lf 1957999) (lf 130857454469230) (lf 1957999) (lf 1957999)) (lf 94567328596012)) (node (node (lf 12148056197) (lf 981879282807259180) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 5682263784414951669772) (lf 1663051) (lf 1663051)) (lf 17249018041) (lf 131948912001035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035937874786959432) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515687) (lf 819754092120686644) (lf 1515687) (lf 1515687)) (node (lf 7449747535) (lf 7453205258689818394636) (lf 7449747535) (lf 7449747535)) (lf 3350935)) (node (node (lf 1695903) (lf 1008905279020367896) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681342992) (lf 1008906378532044854) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12765570287405265141786) (lf 999900282413105174) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3408193)) (node (node (lf 18143619768341) (lf 7084360458003596869660) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526453) (lf 1008926169741606970) (lf 12953526453) (lf 12953526453)) (node (lf 127558718603460) (lf 7453277330577507614758) (lf 127558718603460) (lf 127558718603460)) (lf 3383707)) (node (node (lf 53330676293657) (lf 1116978477951549468) (lf 53330676293657) (lf 53330676293657)) (node (lf 15369543875) (lf 9150666034429723279432) (lf 15369543875) (lf 15369543875)) (lf 132507191877809) (lf 98959939239943))) (node (node (node (lf 4630683653) (lf 1080983764853276683) (lf 4630683653) (lf 4630683653)) (node (lf 10994520702000933650442) (lf 1035926877187293236) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1712209) (lf 909828289194442764) (lf 1712209) (lf 1712209)) (lf 3227925)) (node (node (lf 1712273) (lf 119852807700504) (lf 1712273) (lf 1712273)) (node (lf 16174817457) (lf 8265042165009354391606) (lf 16174817457) (lf 16174817457)) (node (lf 69825498701903) (lf 7453232287984164061210) (lf 69825498701903) (lf 69825498701903)) (lf 3178833)) (node (node (lf 8043492070650799079562) (lf 8855256896282189807644) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8523358267) (lf 1117024657037197370) (lf 8523358267) (lf 8523358267)) (node (lf 9076870068535266164902) (lf 936849888971980842) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 9329164312)) (node (node (lf 2617548835) (lf 8486322023603420708908) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 1080990361923141718) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2023603) (lf 98964502642699))) (node (node (node (lf 1646737) (lf 125352782102535) (lf 1646737) (lf 1646737)) (node (lf 95119232770189) (lf 8855337974269622157364) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079633) (lf 6493947549655459119124) (lf 16175079633) (lf 16175079633)) (lf 3326241)) (node (node (lf 12013756563) (lf 109959619084312) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 8855446061760190873654) (lf 29140480991253) (lf 29140480991253)) (node (lf 17248821471) (lf 828753601639006240) (lf 17248821471) (lf 17248821471)) (lf 3391845)) (node (node (lf 103914386186389) (lf 8265006121918684200988) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197695649) (lf 8265123235300205346880) (lf 141300197695649) (lf 141300197695649)) (node (lf 16712081641) (lf 1071964475802632260) (lf 16712081641) (lf 16712081641)) (lf 1035913683047514123)) (node (node (lf 55528894341157) (lf 8043645201829859950636) (lf 55528894341157) (lf 55528894341157)) (node (lf 128106595147973) (lf 1117012562812010586) (lf 128106595147973) (lf 128106595147973)) (lf 16712130791) (lf 109955995090951))) (node (node (node (lf 10537279629) (lf 1008892084880637976) (lf 10537279629) (lf 10537279629)) (node (lf 385067) (lf 8486511179185817124916) (lf 385067) (lf 385067)) (node (lf 1613973) (lf 999900282278887444) (lf 1613973) (lf 1613973)) (lf 3309873)) (node (node (lf 810733704834072708) (lf 125352782102552) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 846777897163456660) (lf 1035933474257109050) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1892579) (lf 828753601907441700) (lf 1892579) (lf 1892579)) (lf 3539313)) (node (node (lf 253975) (lf 8265123215508996046876) (lf 253975) (lf 253975)) (node (lf 14161584323) (lf 9150666030031676768320) (lf 14161584323) (lf 14161584323)) (node (lf 69826438291503) (lf 1071984268622544976) (lf 69826438291503) (lf 69826438291503)) (lf 981879286095626284)) (node (node (lf 125905692565637) (lf 1080958476085805100) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695947) (lf 7453151215494289850380) (lf 1695947) (lf 1695947)) (lf 2097340) (lf 8456192011)))) (node (node (node (node (lf 1597573) (lf 123151745466379) (lf 1597573) (lf 1597573)) (node (lf 15637815461) (lf 8264961099116549947444) (lf 15637815461) (lf 15637815461)) (node (lf 7449731143) (lf 828753600296828940) (lf 7449731143) (lf 7449731143)) (lf 3178765)) (node (node (lf 2214731789) (lf 1116991671687872536) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 1116992771199549494) (lf 11879702701) (lf 11879702701)) (node (lf 122060489244826) (lf 1044946174291296278) (lf 122060489244826) (lf 122060489244826)) (lf 3547567)) (node (node (lf 153933775577108) (lf 8264952078723155656732) (lf 153933775577108) (lf 153933775577108)) (node (lf 3959775259) (lf 119855223881786) (lf 3959775259) (lf 3959775259)) (node (lf 1892455) (lf 936849888703545382) (lf 1892455) (lf 1892455)) (lf 3506559)) (node (node (lf 106113677910173) (lf 8043591158634331406380) (lf 106113677910173) (lf 106113677910173)) (node (lf 13490495621) (lf 1035947767908483158) (lf 13490495621) (lf 13490495621)) (lf 1153054011731804336) (lf 864790093830291508))) (node (node (node (lf 1613957) (lf 119855223881739) (lf 1613957) (lf 1613957)) (node (lf 783720904639398026) (lf 7379562419573154644020) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62127843385361) (lf 7453376395475658784780) (lf 62127843385361) (lf 62127843385361)) (lf 3326231)) (node (node (lf 1204243) (lf 131948912001048) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 900819989488533558) (lf 3691421747) (lf 3691421747)) (node (lf 123160269373646) (lf 7453277323980437848090) (lf 123160269373646) (lf 123160269373646)) (lf 3342673)) (node (node (lf 1286173) (lf 900805692213379100) (lf 1286173) (lf 1286173)) (node (lf 8523309111) (lf 8412616123096857378880) (lf 8523309111) (lf 8523309111)) (node (lf 15638257893) (lf 882806693846089776) (lf 15638257893) (lf 15638257893)) (lf 85765799510023)) (node (node (lf 11208532131) (lf 864785690750566444) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177416278210) (lf 136347898544214) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 135255098540210) (lf 864791188308672523))) (node (node (node (lf 221195) (lf 1117019160754192486) (lf 221195) (lf 221195)) (node (lf 6936768500368374268044) (lf 1008905279020646452) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8855446076609906933904) (lf 6272613642368306118676) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3309863)) (node (node (lf 29138736029715) (lf 8456421400) (lf 29138736029715) (lf 29138736029715)) (node (lf 169328347742228) (lf 9150611981338590085174) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101206689) (lf 7453277327278972731424) (lf 15101206689) (lf 15101206689)) (lf 3539301)) (node (node (lf 103914386137229) (lf 9150449837458353291292) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620096901280) (lf 9150566950839874437184) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 16040878251) (lf 1071965575314260038) (lf 16040878251) (lf 16040878251)) (lf 85770362912779)) (node (node (lf 11611185315) (lf 8855301941074556616748) (lf 11611185315) (lf 11611185315)) (node (lf 15638012103) (lf 1035951068054077536) (lf 15638012103) (lf 15638012103)) (lf 2039929) (lf 119852807700491))) (node (node (node (lf 11610988677) (lf 85770362912792) (lf 11610988677) (lf 11610988677)) (node (lf 11879702699) (lf 8855464075059188760628) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856248672278) (lf 7453178242589612261398) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3473717)) (node (node (lf 30238650343447) (lf 774704901707366428) (lf 30238650343447) (lf 30238650343447)) (node (lf 828762948696850582) (lf 981894675969933370) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1859747) (lf 828759099465662500) (lf 1859747) (lf 1859747)) (lf 3252619)) (node (node (lf 10805829783) (lf 9150566931048665137180) (lf 10805829783) (lf 10805829783)) (node (lf 15235342531) (lf 109959619199048) (lf 15235342531) (lf 15235342531)) (lf 16175194287) (lf 1026915279751708683)) (node (node (lf 10847144907794593103878) (lf 8855419034664868462636) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698537163) (lf 7453160222693544607756) (lf 14698537163) (lf 14698537163)) (lf 17249018081) (lf 105562445103168)))) (node (node (node (node (lf 1597587) (lf 131948912230411) (lf 1597587) (lf 1597587)) (node (lf 15637881009) (lf 9150404814656219037748) (lf 15637881009) (lf 15637881009)) (node (lf 14966989007) (lf 828755799320117260) (lf 14966989007) (lf 14966989007)) (lf 3293453)) (node (node (lf 5436088337) (lf 900819985864507416) (lf 5436088337) (lf 5436088337)) (node (lf 16174686383) (lf 8043645207327418089526) (lf 16174686383) (lf 16174686383)) (node (lf 745501) (lf 6493974574551758274586) (lf 745501) (lf 745501)) (lf 3211591)) (node (node (lf 85232590831888008332066826) (lf 819740897981153308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559197) (lf 1117015860944044090) (lf 12953559197) (lf 12953559197)) (node (lf 13208400238163494748198) (lf 7453367402570055188518) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 9328607256)) (node (node (lf 123705863938193) (lf 8855247897879028072492) (lf 123705863938193) (lf 123705863938193)) (node (lf 1876165) (lf 1026943867054456918) (lf 1876165) (lf 1876165)) (lf 974947) (lf 1008905279020367883))) (node (node (node (lf 11074183301) (lf 1117015862219309152) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 8412580087702768582708) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078771728) (lf 8191264172823892541452) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3244315)) (node (node (lf 1812127763) (lf 105558888153112) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 100064014549046) (lf 3959873587) (lf 3959873587)) (node (lf 123160269275294) (lf 999900282681540634) (lf 123160269275294) (lf 123160269275294)) (lf 3391835)) (node (node (lf 1946378261) (lf 1026906483658801180) (lf 1946378261) (lf 1946378261)) (node (lf 11732417493144888000542) (lf 900825487046672448) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 16712016103) (lf 999900284157935664) (lf 16712016103) (lf 16712016103)) (lf 85771235803164)) (node (node (lf 11476983971) (lf 1008900880973905964) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 9150593986731289870426) (lf 1646665) (lf 1646665)) (lf 8121147479) (lf 1008906378532012043))) (node (node (node (lf 1269899) (lf 136347898544139) (lf 1269899) (lf 1269899)) (node (lf 846771849111306380) (lf 98964502921268) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107586627) (lf 828753600833699860) (lf 6107586627) (lf 6107586627)) (lf 3260715)) (node (node (lf 10182728842672787832836) (lf 1080983764853276696) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 99517816152213) (lf 9150666024534118629430) (lf 99517816152213) (lf 99517816152213)) (node (lf 1859683) (lf 909828290536620064) (lf 1859683) (lf 1859683)) (lf 3285391)) (node (node (lf 846763051944411276) (lf 9150485866255372320796) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1597507) (lf 9150593972437638709312) (lf 1597507) (lf 1597507)) (node (lf 15973761194) (lf 127557308973136) (lf 15973761194) (lf 15973761194)) (lf 819749693805658123)) (node (node (lf 125905692565667) (lf 8265042159511796252716) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012101) (lf 1080989263351119972) (lf 15638012101) (lf 15638012101)) (lf 3080313) (lf 123154631229498))) (node (node (node (lf 1187979) (lf 1035922479140667416) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 1035926878798266420) (lf 16040452263) (lf 16040452263)) (node (lf 2040033) (lf 828753600967917590) (lf 2040033) (lf 2040033)) (lf 3391803)) (node (node (lf 84023517438318590189256710) (lf 8043555121041219354652) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1107986675685179542) (lf 1080973869248479290) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 195719848542244) (lf 936849888569327652) (lf 195719848542244) (lf 195719848542244)) (lf 3449251)) (node (node (lf 14966579351) (lf 8855446047466539712540) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 981894678385999944) (lf 1613893) (lf 1613893)) (lf 1974385) (lf 1080958476085460999)) (node (node (lf 127005875298467) (lf 8486511174787770613804) (lf 127005875298467) (lf 127005875298467)) (node (lf 13960298692) (lf 6272586616372495335436) (lf 13960298692) (lf 13960298692)) (lf 17248821441) (lf 1026926277485690944))))))
set_option maxRecDepth 524288 in
private def p23559 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1902082c137181e04f462d80c101de0b341718ccd0052075203ec07d197606cc02c8269043232ac11d8635045501f60d98059008e09a40b68317045e196c33087090d8e189432486430caa0d6c09080b70d3609a466f809d068a0654082807d02fe12a46ac469b8cb61c24324862500b2011c1348635020a08ec10c817f199a341404e83451c5d195605181371bfe08e431a865b0e1219b41348cdf0c8302741a2828e8c6b196c384866d044618d404e8ce88c6b09a4147834519d1095e0d9805904d202ac0bb8105016e030431a82571806314c04c823d004e08ac32d86610e121b1c336861f051e019c1a18e5084af06cc02c8269062e0d6c11781370cb63674384866d04ae30bc09e8c6a84af0d0c10c8349061e095c320823d0476304a320c28f10f2264404c80db17dd18d60bb8105016e06cc1348635026e0d6c65d822319850d6e02c816d062e0d6c08e4635815636746cc8dff0bfe0c7472c8354801b09a46848caf02da0c5c0068cd1068a027418b82691a2a016410c8cf1036208ec32c822e845b37d432d400d80b205dc082801d002602dc06580c118c2003460c8099047a009c09e8e29045900360558051001a36746cc8dff070b17fc6d3400d877e016409b8155023a18fc32086f70dbe1a6c32f822f045a003400281b1047233c410c82e903e213e41ca83851a3d040632a8cb71a1e34a4642805702da0c5c05f804704e206cc179822f1cc6197432d86610dee1c2436386350d0e190c71981011c8a0d0408e8343030e12c409b8cd71cca350a32ace6b0caa31de69682231a6919561348c8b18ee0bcc0d98059008e378432a86f70cba08ac11d8c979956086465d4c8b836601641348317045e197437b8655008e09a46f08c8b05e6088c64b4e3382da011c1798e329cd734541118d209cd3135c0d44e6380ae398a733c17909a2069a732c4d10351398e091835b86b608ba730c4d102f212fa716c085097d0d6e716864086a70d6c2f68352991734541798c8a93cf12b44f3471788960ffa32bc00f0e2e195a07ec0b9021e03f272bc05f02fa395a72fc17701250f6e01b83da83ef011c0fb4e5d8a82014272dce0b08e1396610c82588c5318a403e4e57816a107c0494e559c0201aa48fc91f066224d214ec29d0125394e14f80928ddf1bbc34b8695068d394609b81a49c9f017403184029c9b0d9c1f54e4b84da3782356c7090d5919be03e866f01fd3926357843a887b160421e462d8c5a01f2311c62300f9378e6f181f69c8f03ac23846f38e161bcc2d44e45862e0cfa721c32f15191a2636f86889bcf003c03e8de70c09390636386609c7f030471ec17f020d38ee37b869a9c7306e412e46a58d161a92700ce0100f938de312807c9c6b09e42ca4da99b520d1a719c0bf01f908a618b82289c6301641144e2f80fa12a40ca467f8e1619fa716c6df0cbd38ae35b868b0c4138a60338e278cc21b1c30f4da98dfa1a42307c60f0d6d1c5e363860a8d7f1c2c35f46fd8dfe1bf2315c62b00f91af635e86cb0e2d1a3615c82d28cb319646d4828e8cfb1a3433e4e25883e10942014e239b960b42710c44f0b35387e15c82d09c3b19ec34b87051afd386e2dd8e0c9bd702946f54e19814637fa6edc081010e376a70bc7070cb1385637b86549c27011403e866f02013846387867c9c1f0154120806a9c1b372c2ed4e0b8066368a30cc7090c3138266c186cc9c0f194c702c7090cb5380e0d0835c9c03188c38386169bff0174018807a9bfb241448c81cf1309183e03e860f0c59189e313807c8d431bdc35046a38cae1b1c3514dfb884a13026fcc067051e37de30c8df58e1219b26f9c0631be3106c0494def8dee18d2337c6350dee189a306c60d0cdd37b61c7850e9bd701740a98dda8c631c1c3184de98dbe190231ec7090c791a76383869c9bcf1c2431246478c8e064a098c05f026137960d084dc9bc7195c03e860d0c5504d602f81349bc306cc0fa4135819204d26efc54b0a1d3776147807d0cd61c1c3114ddb807201ea375c30d0bd5184630886ea9bb30e7c2874dd783d236ba6eac05f026936f622485949b7336f433e470d863e36e230ac6150e19374e03784069ba316f42ec4dcf857237362ee82d31b971bec339c70b0ce51ae635c86158c2a1be42ee4dc98b920eb423a4dc785820ba26e2c0d505a5370e2fa854f0bd537062dd85dc8d1b18543464dbf8a9a16526dec70f0ce118ee15b82d28c27184c31d4dbb8e1e1ae233ac6ff0ce936e60ce806f02b936de2e68db581f611da0c6c28d031a0d1a6d9c39f07fd36c61fa83fe8dcb17cc2c1870d0e1e1b926d7c30f1b5b0c6c1734dab818203ba6d4c7070cd5369e18e85ee9b4b021404781a69b4702ac02841bd8116008a0ddc1bb037a16da6d0c4230769367e05983e300a1367605581770349366e0bc84b89b3302ac0bb81a69b2f02ac0d6c3dd00a106a60d680810351365620f84569b2710ec34e87070d5d364613c857c89b7136c2f744d389a617ba25dc5ff0bdd12de25d808f096d0f6e05783db00a1363e20e83d50769363619285ee9b170c7c2f741bf837e08da6c4c5db09fe361e37d86cf8e161b3a6c2c5b50b5a05ec17d4d838e1e1c326c0c5bf0bb935fe2e085dc9afb118c23280229af717742d082d09af30a242c44d77837e09ec1004d758512090a6b9c3ad0785) (q (ReplayFast.packedGroup 6 0x18c02f870e8e570c7c031805f1ca2068441f849d1cc90d3602e805f0e561d5418f830f0f5639ac6268785069a018c0308ca5039e1b744264ca580ba018402f8bfd194a08f46534e6b861e018c00880610036396436e81f09ccb1c3c41a4c4d863e0174030805f04b60d361a6815c8e573994735813700ba0064008806100be0c3c39580ef0f56036c5f38c4b047e3132735c13700ba0064008806100be084c187872b01de1eac06d8be7189e08f46264e658f0a01740308e630f0a0c7402e806104260972731c2a104b5396618e805d00c2396264ec05d00c2017c5ff8c9d0282313272cc2a104b91d2e24f874a9cab115c201474b893a1d2a728c05d00be0572726c019010e04321aec31d06b9392e0e081c30b6d391613881730c4d38ce21583ba849709dc1258d7b837208da37ec6fd1af538c601a80509b0f14146c385da9c5f1614714c6110e01381624683ea9bff08f40338e271c6137e66f4861d00d101ae014806a895312a430d40cf819e3752337c0450cdd37de02180229a3f13c42e985b6851f0a9c18e807104b908b6132828f045a38c2651c265036208ec115406b848201ac6fb829290b305ec064810c90ab10a41dd4853884637e2423c2c106460ba241dc6750d21200e03c81608fcb138427f47c58a3a1e9633386cc86bb0a841ae477b8bf217ba3a7c77b0e9e1f1442a84a108fe20ea3bdc7c510aa1dec2f785f910061f9419788588ef71f1442a805700aa016419283230ef61e943f282b906321a0c0828ca3048e214c0e381cf1a3e211a6fcc373076d37862fa85ee9a3f150c64b481b8cf60b423e2c8590f8a1bec6e047c58d7e19fc36787c5108e347c02b8059103611c41bf87e5063220ae2d284fc9037216402b805b08b2118440d882a9a0b12c424747c59a3e341437d867f1bc21f1441d4da186fe36c23e2c7c50e9e127c6d04df588c211c23e2c7c50fc9378668f8de09bc715142874d978b7613a41fa84951b2e15726f0c49d1b4320ac2308d9d873e11c26ccc5fb0bdd365e2b38d5b894a17ca6acc31b0bdd350e16082ea9a530fd424d4d1f9a52347c415846107ea350a6a2c39f0a25350e3a784a11076347c4158495093612d469ac0c3025934a607587a501aa341437d86730d1a1f9268fc0d510b2015c02d849f0e9e03ac3d28d050df619cc35f82d30b4e206e24784b110351a0634086750d191f1642c805700b20c6419b82b90f8a0cbc3d2880306060c8c2ff8d0f83420d5a684c3f5092934166e088588cab19543584cf18bfa17ba674c37f09f9335e074847099a313b42758022999b0fd4661c461092932de26e8caf833e06640494cab81d60bb2651c05500b20c7c19288030ef609161448244992f13a42884c8b85720c62642c2a106a931de02e80a501251c36386831f012601740ae43cd86d60f341da469f8c321a7a635c6310c2d3186277855c98b705ec064812c98a7033c0964c19813600ac0354c13825a04c40688494981f01e40ae435b89ee0d6a5f7c41f097d1c3e230849a86ef0ddc1ba85b686a30c8c173434b86a20d2c2f7470b883a0eda384c3d107751c1e16082e68dff0f6402846f7881a188a37ac17f02191bc6274850e801b003410e82211ab5164e2c985ee8ddb15f4371c4ef0ac51b861b083ae8dbf15d40494649832601a430c86488dbb13a42b146db89de14b236cc0c1020d1b4e20e83b48c8f188c32346d18ac613a427b81f08d9706ec0f8436586ca13f21d8c36107611b26225859c895318bc06f437180b208ec0d884a886df0dc41b785b68d8f026401482410d8d0bfe30d8068801b39ac00682f10d9232dc694826f062e06cc117865d1c2a07d217bc2f70b5e0bfa364c6c918ed1a8e35183b08d9339ac133800d05e206cc32086531c0a08bc115823b062e325a254c26509511b1e02a8df88d8b015472a46c3808e378a114c05904511b0602d8e4c81fb059407e411d80ae04720fac04703e901ae02a806a84570164115411f80ae047a091c05702450ec602483b080cf015403343e980b60fa21d7c049075d03fe02280fe80d30154034406d80aa01b2117c059045d0fae02d83ea8d6f1bfc36d46ab8dfe1b42331c70b0cc5191638586448c0f1bdc303462f8dee18ba311c7070c45180e38386028d2f1c1c35546958d2e1a5233dc6970cf519a634b86688d531b2c36446a78d961b0234dc6cb0d511a6637686dc8d171bb4353466d8dda1b4a328c70f0ca1199e38786d88cc31a2c371465b8d161ada32cc6c70dc1193636f864c8c171c2430546058e12181232ac7090d3116a637a85a88ca31bc42d444a38d86128a305c6c50945003e305800e8c13182400746078c0e003a302c605001d180e301800e8c83011c725423780c208da0dfc061037d01ee02e807a825f017c097412d80be04b2099c05f026518d61b98da08c4b00dc6cb44a98cb208aa1adc4f50045095e060810883ab18042f741218cee0416376866682030d3c2f7407d82ee042a006c00d1a76088c6a2400d8202003463b826900b206cc12b807d020a300c651823d0456196c384866d024104160d98269020a30bc66f8099047a04ec0ea41058366041411e823b0432304a082c26900b20c5c117865b0e1219b432e86f70ca20484607809903aa04f4082803318b5075602c8317045e1984363861f06b6000c033412184d2) (ReplayFast.packedGroup 6 0x11340494ee38bee17ba6d4cda90bb93b8615282609dbf0dfc2178ca69dab113c2fd8ed49c37386c346434d872a0d3276ec17b019204ba76dc0b308ad39be71185de8a6714cc7374ed98b8615a42f94ed78b9e149a76ac2a50b353b4e29786fa907720ec1a34ed1811a06aa6dccc8b1b72387a767c32f164d3b3615082608a7b14f42944ecb8a6e1442764c043080d3b1e1d181ef0a253b160ba80929d870aa474b4ec18a8e144275fc5690c293af60f285109d770f841e8852a9d730a8c1304eb78b761704510400584d20012324c0970c91398e2e18e629c8b011c7224e0f8052383a75ac09b00d1341622d8d049cbb02ac72e422984de08a2360c4110d8132a60be8ca89cfb009c73e4c4f82ee041a13dc0c9189d03f602280fc837f09ec0df4eb3807607c2758cead0fc13abe10e82230b313ab602b805919153aae216827d01250f3621483cc9d53073c1234ea78b8a17ca752c5b30a59132e0c184ca9d4717242df85c517c53a861f18c4a9d3f06bc13881f49d3b118424b4d3582fa34d274dc4f3004518562dd86149d330dac3694e978bfa166a74ac5230c85124e06884931ba932a62128ca89d2713d41f9855c9d230c946cc47c589c21f942b487c49d1f00f403d46558706195421d43df806e0f7c02848278b7a138441385da989b146462646158c2a17ca324c0270c913a3632981f49d1712440974e8984e2188a743c36707d13a160b8847301fd3a0e244811e9d030a241a34e7f82aa17ba35cc5bf0d7211d273ec141012e01a273dc62f0c7d19260a086489ae3009c04b8d709cf30e7c2878e778b6211c273ac4071ce713542f74e71829e125a737c4e70a1d39b638085de8c1f1ab41f4443f8c1e10fa735c2f303e939960d781f49cc715a428d4e4d839e0b5c70ecbf30a0938362e08dff9c1a18ea6fcc69b0e0514be33982d68a5714bc2d5852a9937059464d4d71828203da692c5bb0be532fe1fa855c9953124425e4ca780f2101a652c67305a1327e27084fc8427084c2ef44a9839e141207bc4a900d103ce07b80f31bcd0c2e2e8830b0e751cd639a87e4993b170c64cc5690dc932066fc811e98b334946b685191ae1200e192880298ab139c2964c4f82f6041a626c27303ed312e01880a300a1190e21583b68acb13bc2b240098af213bc2934005862e08f4002811d0006002462540058c8637a4720861d045200140334c4b84ca37fa5fec14d1a6920fe23784069057041c00c8092904f1bec36784fc90370c4c39d481987ea10121a6c4e70699205641582d28f830fbc20147bd89aa101a3c2c2c501ca0bb21cec32500f209721c5c38b073a008a3bac06300c21b8a3b0c2810b091d5635586e88e7f173c39dc5f90bd51cd640d86d68e4701740308e628e33003402e80610542078412d46d183c20bba006c00d0e321f7c5f3873b093e1b4238cc49d0da31c3c3ec44b99a6630cc11e8d40869336ec23b400d801a11fc00683490f0a2f9c24f8754801b0d24006883f0e1e127441a434d8a6a143a080c241183d0036080800d0116021c030805f0e1e12e465f83171a610036031805f094a126436881010e4a20542fc871900c6017c030800d091a021c03f805f10321cfc1a687228e4b0c7c3bd46d18da21294392872980c6017c24c46d18da20404726808b010e12fc39447198112006c10087190e5f173c2f5472980c2017c65f8337062e1cbc07d8c808e4b1c9441384ad10711c9625384b110891c66044801b0a7e0802368c72906921f2408087190bf22f9c39a811b0da21d8238cc70f0f790d26080871906921c943ba87350f8217fc38787bd02361b46031805d0022018402f8cb1180208fc6548d590da11dd638c83490e4a17043878775093e209c2ff85ef06361c3c3cd806300ba10141bf839f17fa20a23bac7750b82018c02e85ef06361ccc202837f073e1d345fec1cf1b0d1c965f387c10b822f9c18f805d00be057c06a80eb1b9e1e821a4c4a106921c3c392849d0e891c96387805d00be0c7c0af80d501d61274392879a8eeb022c044806300c217f4376c6ed0ac11d76157859c8e6315cc2cb472b98b2314409d8bec8e331c3c3b7849f093a1cc45f38774869b069c0c48ca084271bec339868c82030c4c1a68101042639643b0870f0ede1c645f3849d0ee91c66187875d0e320afc395873097f713fc5f9c66d0ced084e189821306992fae18e805d00c20aa412e4be9856e036c16947b580ba017c0af410186260d34080821384261ed25f3c31f00ba017c6264213861e1c7c3c982b704261cec395c0db1c3a0b4a109c793056e017402f831f1afe1bec339872b05a5040608082128e531f041a4c70f093a1ef2080c31f02023942109c21306920402109c30f06260d34031806104261cd439986dd0e9a073c70e8e1e8e4b387434642138032004418780ef04723934031805d00c2006c02f8beb0e4a2f9c1098bf317f6043c38d86dd03e21ca40e78bfc8e4b0c3c08d870f0f36046c00c801101de08e4031805d00c2006c39286dd01b607c441481cf18aa04ec5f44213847a08fc0a08c9f042632625f3c05d00be2f9c11e823f189e084c6254c578df619cc70f4c0b80c60174227840297d7018464e8beb027604f462b4beb993a01740308beb0272302a626c1a102b91cae06a815e869b1fb41a6872b0eaa046c3c2c8350e1f))) (q (ReplayFast.packedGroup 6 0x5d402f80b31be1412e0ba812c887b028421e5049955a1274557504788220d9c1d74c6b8176058c08f41c3846e070c2ae40fd9cfa31ac07e4ebd89d23af2822c4e90abd410e2df8dcea08303546fa46a3882e06bc351503f872611c21a4c3491b01378e1cc8de2a07b1614714ce290bb540ee2d582fc8ca30ae432850398ce60ae46e28650a06f16dc23682ec9cef39dc2894657835e195c74f47c58b861f1241dc10f107540d603c84049f2315047c850338aa23c826f2c5ff1bc9383e04c8e0ea063030462740f3808a03ca351c5190d46313241dc16501fd0a9e41d868c85330a9c14c8092a05f036c346502d80660142815c50f1e5a0e2a814c5670b05409e19085eea04b071c28250238572408606d8dcca03f157c0df8530a03b0e7c37843a5874a151c796839f1bda143c2d8847101c6008c80dc05d00c6101280cc05f00c6126a80bc087097e1ca214fc29f0aee166280ac5fd1b15404e2e981fd085537b62758dec800b02640024f73865e28921d2c3a51ee540462d9900f8b560bea806c1f90389402e18f81a102c1226e197889aa013174c296500788c211946ea4feb81063b427eac1751ba93cfe79f8fd5177d3ece7f58b709d473a8c7d940e1864605840ae80e11ffd347e1608d1e829f118424d814f08e140161d68bb6a0070e7c20343918722118c23850018ae6157a7ffc05f00453ff60df8ff699e717b40b041019a4e04046794ee59dca08da7fdcd4b0be2353a1b6c06306d93fe62f685969fef18d42954fb582523ed27fac27704f2157a7f9c277046d3fc6021850e9d6b00ac75a436d86da008a07fc0b901fd3fbe1548260836f11c42d685b51afa06dc17c4fa181023e827b5cf6b09353fb6092815b02ee034a7f5cb3106522b8a7f4c127092d3f5e2e98fdd0b6d3f067e08fd69fcf0cbc5444fe5819a16da7f1c5630aee08da7f0c0e100453f7e16182c500453f7616382c900453f6e2f985c316562dae1978b6a9fb309fc1004fd795e60cdc5544fd5895a2e6a7e9c78505da0b0c0114fd188b612c46e44fcf894a18527e6c07908053f2e2da82f895170cbc1988a8a9f932234258888a9f8f0ca445d4f879f0e236425888d29f8b238c7e1c4a711ad3f061988fbf865e2a5a063c5d11f75031606280c70b6d171e2dd85c69f7b021404781aa9f770b2417c4fb9835605627dbcc571b813ed623484969f6716f45d94f6f8bb637047b74f29839e3ca270ece1d05a13ec60fe8f98994b073c6524faf8b0210fa7d6c36b07713eae71882249f3317147cc4fa589623e927d4ce6f0b4a39b27d3cf9305cd3e9622d8db49f470dfc41346698cd209222e3c5c50b8e2af27d0c08509813e7e228844501253e762df8bac9d37118c21544f189e23a6a38bc3930e2d3e6e2318f949f3336ec22d84b108ee03c41804e6d9cda13fa790c44b1e410d261a486f89f2f0a246bc84c9068d140e355867505ae0b4406a85a50a0611c27cac38d08e13e4e0ec81e700453e462e981fd09e20ecc2964f8f8cc61a3a715ce2b087539b63368e6c9f1b01d40b04f83839e3e0a7c5c69b0da91cfe189873e8a070dfc2814b99895612b45cc4f89886a18e24f3c4ab13cd3e1e25584ad11a13e160e784a9048e19a633486d68ddf12744cb46398dde1622226c6730c71110e221844c9f070adc39a46938c221a4a7c0c0cd02113dfe2568ed89b6f116c2538db69efb0a242c24f7b8a92206a7bccf551c5237427bbc7010d3214727bac18f068d3dce2a38f7183d614527b7c5bd14fd3db620f83ed07fd3dae21284be9cab0174031807f01163952470c49d11c13da62dd85c10b7a2b727b3c10705ed3d9627681db0a253d8e24e8a669ec33d7c53584a714bd3d7e25684ab14a9394603f8087035639427aec0a908ad3d6e1be80229eb3174c0fe84e70a6e14a26e2c4590b4e3712753c4b11d4d3d5e2588d249c5f38bc6e04f558ad2160a215c52d0a5210ac1da4f53893a27ea7a8c4ad0c2937166e284708a670e7c2994f4f8a7e17aa39fc53f0e7d3d361d68e629e9710d42e18569095a1b927a4c1cf0b7632926e5cdcb05ad32966e08d890df616946524f47894224727a2c4a113bd3d0e2e984f30b6d3d0601c80a700f53cfe25884ab17493cf679e8bbf093e260279ec49d094225da79dca6b093a29d279cc0751e6f0e842034f359e6a245c24f8a609e6b127425089149e672b3424e8ac29e63274424e89ce9e5f26ac24e89a8929b253424e894e9e5b13b40ed85109e570af41694f2997f60b5a793c043007e11c2792c5f51df53c8e2a78313055e0892790c5fd0eb93c261408f089e3f26d44f880fb11053c6e1d68f1b0bb93c7633386f89e371c0434c851a9e3313842de8d889e2f0adc2e586509e2b0ac42ce4e359c6a1672789c5470b393c4604681a49e1f073c711ce231afd3c3615880929e0b17d47824e97855e3a5a785c44f09b93c260c183469e0f113c2ca4e538562394a6dfc44b1b7d3c162e8854f0dd53c0e21785670b353c060e78eff856e0b4277ec42701253bee2a785949deb0adc77a4ef983fa14c277bc5bf16993bd60e382d08a7314e476b4e23856e388a779c41b08ad3bc634682d3056e2a42777c49d11b53b3618e8ecc9da73b4c2ee4eed81c6008a6e5cdcb0bbd335e1d08cd69dd70c2417b4ee9863a1dea773c11919153b9600e8dd4889b) (q (ReplayFast.packedGroup 6 0x1bfe01986fe99eb33d4695823f19f133d6120823d19e9163e13c858f05651bde04f86f6a19b0c6c82850cb8afa109c2b150c987de31826cdc4d11b350ec620583c10761431e2748512879f0dac1e750c5899a32a2861c4910981366e2128d9aa183103c13a8626a17f0f6431a50bd87b20ed285cc3c10dc13f9627785590a5137de204836307d1363e0658fe4852716041494bf182ce09a4311437386e6363a1b7c36f1bed2fb65f8822317d90f3e1e78e94a14f0ac4057859c9f67262424f8bc89943374478e90a68e5732843954ecf9d9e2d9a596d0b921762a944138fb2954b2a9456ecb2d06522b7285dcad916d20ca459450b99f822a4c4138aa3a1722a8c19b8aeca1730cc41978a9095272a94198832f15253f1e44d8fc71191226e44d88a6a16f3f047d950b59afe2b62550caa1066e2baa853c4e10a3d1cee1ba8470875f15cc39d400b80160eba44dc89b11393f9e1978331151d3c36057902c9c6b0cc47f34b0d961a2afc1948b4c9027204c20f847f216a12dc0be905e902711fc4098db1096d204e2fa85950aea38d42ce90a7102605f4786481388fe204c25b50b588fe12fa859c5590805204e1fa846b09351f4e409832f0fa542c60f48746a0af017402f9056845b31b462e8c6518c6028411650af864603ac3da474d9052127c3a650178116405a856c5ed1ca142ae02e80610bda097a2b2c06300c21592854c05d00c2097278bc45b1e2d429e04580870e1e1302752c5af1d494296031805d0801428e03180610ac5428609d8192990b0c74642470b90a61c2c20142cb8042007c1654731854a14ec62582610bda1cc273bc39f1ced427e00f8467025b126c0968494a137426c587909d894224ea84dc49f093a24f284cc97909422f024a6c94d0942127c5a75097871a0fc4202509587da12cc24a509380c2018c36e509189da077c6a2508f83ca351206cc2bd01b20b4a846c3ef07fd422e0558e30a11312946844beb97d600326cdc4911b3506d60d781b505a1421e2d282d0a10b154415286c8a10700c44c141f784ce07da840c16f01fd3f167c38fc511d941fe2e98300a0fb13bc2af507b818a008a83cc49b1a6a125283bc1cf1f5141d629b84e71bb141ce05581a68dd717443755069898e0652363c34504d21b1a82fc4611a5140062779000994341a4650905e887b103c21e50718ca61864707506f860a1c1a836c44f07fd41ae2b98c60a0d3050482f50678b5a3f2a552cb6d15de0cdc552506582ce027c3165063883a0eea830c6db0af9417e60681391801328609e8ca09c5338a42c4505b818a03ba82cc57b046a157a82bc31f02b9413e72582368c9f193c32d843a87970f2c74c4ef5933e1a344e2412d82fa04b2771c17f02152ffe02c805717fd08b60d8823b045906b601b81ac9d970c947714e83911e222c25688989baf02ac0bb81aa9b5700cc6d54daf815606aa652c10b021202040098050877b108c1b983bc90d712b4652818f031621aa652c8bf0312252a43bc87716c223240c4895890ef21dc4c1818711d921de0c7818b10ed12be2b684af0be5260602181f092b703ac42347558b061d5427e494f8a1e0fe47f1474983fa174c39dc4ef0a511b5e0f982f88d871a6438a45218636413a018c94f0dae1bec38086cf0ce61a6430880310e7e0c4c2fc897d0b861b0c4bd84e10e7614844bf85690fca16141408355063a4182290c73f12fa17e4157854f1e4616742cb81f307c6159c290895b075a259239dc6d70df619cc361897b0e7e25f436781c70fc91b0e189854906161cec49485af0b56375c2888ef5122d00c6018893c89cb17f415785470b2d00c6018897b129e1b5c37d8673066e24a427289171c3e071c82e897f0d8615a44be874789d23b2a361c94f006225ec36b86fb0ce60cdc49484e5122e387c0e3905d12fe0ae44c08e1b06720cec37c8d830e0218443a487471a4a1b0c2c1904d1c5d1b0e33f85831c5e1034145823b1c6e0c6431e80bb1d05139618d81e9209d00c64a789810b761b5c37c8d830e02184437d86cf0e921d1c6d7897f006224046528917061e0c6c82b85831a4a1614206817305020a1414583531c6e186449e83371252413c82881c71bd613fc3f28d8709ca25f43618eb503fa305a82bc9810b7636bc4bf8901194a245c18785670ad225f4277855f127a06fc19b892920ab0b0472ec5d305f100c64a78daf12fe260436b86fb0ce608e415090551d9a24f44a787490e8e0cdc19c833b12520c241a990570ad225f40fe82250062397282bc6f91b061c0430885831a4a41342c25055838e078482f505382e60cf48264daf9b5e240415790530612416a829c31d0bfa0d526d7c9810bfa16ec6528d59122d1b5e82b890120b21b5c82983130e7616bc2d58daf0a22245c4bd81cf1a051b5e1108dc113021cfc4be854912f613842fc831320ae418482a84ff06361b5c49e89170cf6387a830c901039e245c18d8354a0bb151c64b5059a0b225fc8298f0520b5416682c897d038e15a46e08981062617e482e897b0fca1b5c367867b0dce161414083550636417e49e8e1f122d41762a4830b20b724a419b893ca0b31cfc829505785420c746e0898120ab0c4c2fc8354a0a737044c041cd839a387a828c3031b8d413e1818706a09b02842068ddc86b30c7415485fd06b137c6021836c8167) (ReplayFast.packedGroup 6 0xc8c893c4710b6a0ba283dc4e1075a13f43d28e629eef13847bb4ddf8732377a825cd910abd3d862ae856304fa413a762c96f12ca12c44c14eab80be3b120b6cf6102da29826c2cd85186202846124d858132026c69e4d2f986605046724c1184763042601c05500b6300a639c05f1b0a31cc0974d1f931e25dc258896a993716fc8934c799afa11c2639c5b708cf11a4233802286f30de468f4441881e16042204c5789d2306689991108dd715243754b779676247e5c8826d865e2bfa0d9c1b304da08aa0b5c91f02c605ac63c491f993631ca37ac4f70466157a368cd770abd1a7e19086d08c5f42e434f8c188c53018475542ff8102023c22b42c5923e44ac4a3416d94ea12c452b411d8956129c5bb410d98ae176206ec03320f50016002915d1a8500168af831b0642458406e8c6d021a032c175862f1862316c65e813d017605b408e8de9058a34bc0029164858b316c65e8057049606fc6bd827d1a7a345c1318d610132011c31484191dc6357208ecc5b197a05b4895811c821b458406e8c5b197a31b4086813922b504368af831b0bda03748b0810d0dea05dc26e8ce1123e21da06ec0dd058a0bbc0f0862e858b458c06ec0dd22c231b461882ff19fe0bbc1758d4306420c6c16282c3209632f409e91691a7a3fcc697823f22cd45a66368c3101ba458417f82eb058a412c65e813d05de0c6c1908d4319fe09048b3c8f511ee0ca447c5165842a34f217fc0dd21160f946af40dd98da323405c82cd19c2043c17f80dd18610bfe17f91638642458470c462fa2c200ec051807a85ff31b46468ce122c20b3417782ff186200ec05181e100f50bfe08780b901bb009c0a0809701ba18bc17f51618646457e177915d8436357a8adc10d02ee33828acc0b508ad455e1828846a2ab16d423184651f2632aa8a9c5af0b6614a2747c4031d1e0ffa806c23309ee40328a8c3f518c1453e1cf81e5218d3c0e192831d12ae2514197898e8ccf0eb42e485ed0d9a1b54333869b22323c0c6b9514d89ee07128a5c49f14cd4526250888e92f725ec24f8bb892fb25f424f8bba985330a42cd51479c6a2c0a437c49f10dd451649e80db1161450e49b80db11554506488849f149144fe24f8a8ca27b017412d4a239446247289dcb15093e251289ccb17093e251a89bc935093e2ba289ac957093e2d5a899c57b18c1247e895891ea263075c0f18022a25744ac4ac83371241288e24f8a6a9423288c19b8a10a25f036c109512d865e2432650c5bd19413d1e7a38a74a2570cbc1948932a2530fd420150bb831e061c49e4e6b8ab616da137c27104de341a463c1af20e239aa43acc4b080d062e47488c7031621d2551caa3217511d622d84b108e9449e2e085bb157d449679f8bcea143058c8504e6b84e239aa84fc3f1213d00160b68004a24717f46d350b9881642e22c7c0b50b1d416627990589bbf13a46ef4c6b827231aa751c5d71d453fbe1f18f0c97ff01545ff4fdb9a4a3f6a78dc5bf1e3501ae04c806a9f4b17147d24ea38b763a8a7a1c31d1fdd36fe1638f4296f317d46df473b86d61cea5b9cb7316fe12b45bc4e998c6a3a6420150a1812e42822b5c2870ad61612890c281085e1622870c49b02a2100a776c39f1bda143c2d884ed08e2335c7764ec382f24382265c3251bc10d667618359085e132a88fc4df09f90e2e2a5838aa23b18d41ff4eeb8a960e5207cc1fd1dd503d607c80f51bcd446e2318c231f293c2e2fd8f0aa233138428d42a9863a17f415451178b7a209c1bf8dd10df640e437c5115839e1cd2098c3f50261444e2708ed90d86398a888c5630aba09f42be510f8bfe35620d5c5690ea902c605881aa86ef0b2c1bb444d81f6113216ac2b905a91c1e2a4830a860f0c1c3834f4591f611fc7a2510d8bca17ba843c1cf0d9e19cc84384fea21743542d88d28822b011408a5109a00e0562883c35b0ac54416074846f1eb516a627085c90b51387615c8e1ca20711841fa907908e102a627490d5218e206401d824f01510e561ca8514a203019411e8100a1ff0ddc1da4f1181063c4287ec53f0dd543ee1948337167d38162098e04a1f300fc01d815e825f030c097444d81b60444226863aa1ef0c1c6e34a9d95162a727e0cfc115c543d624e8a6aa1e73cfc5ed4fe9896a3fa2878c021046e09f4749502b89ee4352640c02b012e04ec64046698cd213fa770c1e31dc1404e18482fa9ee3118c809438ba0563cb4668838b1ee11b7e2bb86dea1df0e8423850518636148401f9050a1db1b5434d83c4a1d70a94874c44f0b393bf62dd85bf173933d619081e120dd30a6859825a9847007c00b80ee84ff018c13f8efc982b33d46148c150476308a873c4a717692f365de8b99179941ce0ba9072a1cb0e4c24248d191a2127446950e38726101a870cda5097d437e2d685b505f5343e2ff831f1a1d437613d84850ba20bea09ac17b02690aa6154835493bf08341aa49dd93be12744ee475589c21d52810c2b72041048609082d0a1b7159c8224cab864632aa86cc3230b5e16b4075847105da40961bf90248ec341f412c85670ec1435e03c8ecca1ab0fd42b140a980f602a46d850d387fe1014868c0a900f5433e03a83a108093f1e79f85f29a5716cc2d582f899f307943a34623881a05cc3114c7598ea04ec5fa489b91363f1c19883371151)))) (q (q (ReplayFast.packedGroup 6 0x1bc22b477b8ef6443c242477b86361dea82ac1fd20a92f367ef8bcca4070fcc7b04ea58442082c75250cba196157a900c27d046d47fe5ba8d91219613d40de4b758abe1584031835a96e7323c1798d188a4b149487f411d96ea2dcc08e8b86a3fb38c402880ed05dd364e1c68d9283ef06bc83881f6974711cc6ab4b9997322e8a496c4a11259439e2d9837c979b45ac1744ba397462f642588bcc97332e648738bcca3f7369476d51f988da16da7a7c5cf06223d3a78ecf1d0bb51d36387874ca13f427c7ee50e5a1ca37d28fbc1c7048d41068208dcaa3eb387c54651f3838e3ea2848ce77073e42440f78c78a3e3018402e825ea297452c48d51959ca6166a488d195122147862ec86fb0ce647828f7c49102fa37ea8f6c5370a1d364e6c982e8a3d7061c4aa51e99cee3514668c0e901c633428f3ce771a8a03a4071909319a10db6653836d1f994486890915c902b0dfc06a8814a3cb09a482651b7a36e29d2813c4a111ed3e8e300902698ef3c4463b4eaf8ace3aba723cfa316ff2dfc72351e3929612845a151e19dfe477431d4fed8212042c0658feca3bf388c70691dd838e45828edc547203925fe0f484eb9a8a424c2758e7692ab25540c7897e9b2716d46c94ebd8a8e3af214dc32505351106050844088eb171423a4eed813e3bb21cac5450729441622784069807015c60140f5808a03d2880c46d2209195e0238656a04317048105069850244025f8c09d17e11bde0b486f69ddb05a4834492ba1263bb21c0c38109c613f2452c8a501b624aa8eccd4d1aaa0f046af515581d642bc18791549f2701c475c4e9b8b5a3a6a231c5b508ca118c7c982eaa3af128416248df91be127447451d5958e127456751d3893e2b2a84cd099093a127c4c151bf893a12844b85155a2aa46fa8e8c2eb1f2b16d47ca8d92a39f24ac24f8ac2a39b23dc24f89bca39745ac7c982eea37f3e548df51c991ea12844d54d93858645ac8778fde8763102c1d8809b1b25470e85791c2a38f0c3c18d85b508ca118c7d3487191ca128443846f388ba1bca8e2c5ed04b1470e0759155207d3b8625088ec954b0c940398ee095272a4c55251c188960e4c8d9439b87360e247ef4cb7894a32da8dfc0e703ce07647b640e786460d4417780e71fbd3db619182ab1fbe0ba262ac5d7057d139e2858f6c86d7139c62a836b085546f65188a83065e290a1c5ce7901c60e2a8ddc5ff1b15380e1508e0289db07ac0ed802289d713ac276916aa3730c8c6cc51b794560cbc51e4f6d88d616da25fcf6d097d43ae2fd90eaa36b112c1c990852367386420351b19c5a3a3a8d7c49d11b946b62508968a35740c417b51a9832e0d5a0e1c1c30ac1469e160830305f538b60408e2ca34b15cc2ca51a388c216da8d0c03308e1467e6be8fd6a2d703b48b5519d897e05f424d4f078bf63c1a874c5fb21d1466e26084dca33312844b051818942252a8b8c30312b545ae0728022a287068c18482ad06a5436653d88ef20462ca2824c951093e2d42812c1ff20113f4e0718c789b9b0fcc8694b7596e612ac2588b7496ff42bc8aa469f894a3c2a15fc2bf160212ee5c9833715690afe34f84bb16fe3f4c15f83370b8225845298dcd01b6233a7e9cb7f156e284c4918e1b01b6227a5bfca89144a170415b91431b991a7e25d84230d3e466c5bf833714a641dc7d4917113c92dfe55b8a131e923ea48b889a68d3f2bec5128b031e923ea48b889b889772dfc34f919908460c6c19b8961094212ec5c34b7f8d3e108c88791888d3f1a7c8cc84230b82176437d86cf066e466c85780eb064645ac5c3849d16fe118466b8f9508e240947e9469fa332466c8578ab71b82108c37d86cf21b21a7c8b5904908c2335c8c0469f8d3e108a8cdcab1066e2e2a8ccd19915ee443c2115199884645ac242469f81d61a7a8cbcc4b1d991a7e187869ea28f13bc86a50fb8ace45422bdc5790af6024a211d1471536451c87d8ae4801315e4004842318c1451e8a383291c6a2ada8bad17518c146562508a4aa3270c9c2f7511789c2445a226c18908994646250895ca31f061c740518d88b6122423b518b9292128459a5189924612845574af7926e128457c4aad9246127c55642a3926e127c57b4297852e0a8c04944479aaa30cc6b18d5f1922111c6a641a5810a023c0d242298452057a8c3c1c71e1144868908ca6a30b1c140e380d50d2a3c228c1c1cf1c39460669483f502520d6c7b042fd9fba0bf2784c8031e1245728b3c32522cd45fe2aa917da2f208928bdc225006e45e60568050a2af03ac8ab42cb859643fa526cf1914993dc62d88f70853b0ab414e51778942257a10bc2170b35232e87e88caa2eb18d42984c13982612628b9c0791006329c81a80b302bd45c60e390d6a2df0c7c6f0516d9e0a269a80fc4ef203d45ae1878d0ea2d304143368d7509fe089c26f855ea2cf01e412f50db807211c27f0cff5014e0aca7eac6e71ef91a4e74086931ef9389e11390da8c5f0c944dc42299faa05820d8c029047e06c40338e270451111e239862e8557039c7f0429b80f2457414d82ab1006057c755844707de3f326dec5fb1b79363e6c7810687070d841c146a386c21a8a03dc07b080d380e2ff831f1c0545962da8470a2c73664242516181aa39da8afc28122bb0c9403c8260a2b717ec813512b81d6) (q (ReplayFast.packedGroup 6 0x3a8c2ec86fb0e021b3c30885051f6641243c2c8630f0a26161978b2490c70cbc591482d88c21bfc0ec8109053e256c16083f51a52190c62d900e8f4b1d4480d837f193d1bfe084829f1a86039407685d7037a428c05acd4301da256c16080dd0dfe45ac0fc81c522fe08d41c980b507ca08923a8c751093e20b23c2c32f0ad23df44e046ab8af6157a231c4df0c850e6e2169110864315a47be42e1893e250a14fc3050211078643e84a110c504264bf829f0212456c0f0429f81ba04240f0807b062242dc8dc8aa30d562a4c413837f1b32118c1708df483c30374084829f03c20a943d282e700f2475a173ceb91fce2a8214fc07b01ba0c4485b80dd15460b9c14f8e4715250a7e084853b200215cc5e681bf0896454c14f8d7b19550b9e08491c105cd0bb670c840285b3112c871410992fe04220eac4a108fa2b42084c0dd00f60c4485b80dd02122a4c06e8aa3104e0dfc5bf910308c504ce74780831b7a070a084c10923860b62084c1d505b204240f083210eea0e6c176410983aa0b642a080dd072611f46fa84710eea06a425b85ad08ca042409981810856013c2bd442b89de157c0df852883ab01ec06e82e105b20c4423e81d485b301ec188842b01ba1e145bf807b062210ac06e82d90f0a37d4231478586fe2cb216cc07b062210ac17182d905c200cc028807f0f0a0d6c2ea9036885701ec1078219043a088c1738c4b08561e96190826088571e944c285af09de1bfc215498598960bb42f68985006e0f6c02880ab09ba44a47d0498589de3a6c23847a598960b842378e7488c70b1424f846316b244e41948aca88c7118c1988337226d118e7218a9e85d7263c24f8bce85cf01ec188848485bb38cc831859485b71b7c8ca413192ce0eb44c2407b88c60e4c098846300f617b416d854f05cd0b6e231813105ba0bac1bf82db01ba2cb2175c1e91d8216cc17546d599863f12368cdc30b5a11c21e2ce31042a0f12231c2b305bb0b6c231807b08fe04c407680e505ba1754605835b23f1118e03d832301da0c842f6813108c6429c8e0805088c704c42a8854f09090b6e03d85ed064204c429d82db0ae640048d281bf1d75115601b8050878b11542ce42e7806e0f6c78a805085b701ec1908bcd02630b6c1c9813085670acc23141bd89ee06f216dc07b064204c419182e685871bfc8b542b383b2079c7ca4131856601ec16182e5078a037419081d903ce3e5416d83230bda0bbc23f85d50da206f470c8e31194a0f6c04080d30262100a368cf6105be0fe41f783f51e9d0b0e159847f058516e637f8022858716e41e282c3073e1552161c3c5058611bc17542c380f60c8406e85b305860b7c0418ff5161a1b4411245b988c6039407683c51b2615548be8d7716ea36f40284463a2ca0baa1e2d0b1056601ec3ba84ef01ba1e941e2846308e20dfc36a81c705b616e27a7c08d1e22466a6c3c4ef226635ec2b146d5878a1dd48e843c580f60c8c190846f1ed90ace03d82b303b2361c0f381e905ca071c06e8f9506fe0f1234dcbef23610f162118aa315261f9436a8a8b0d360eb41e24d878bda3d3c27780dd03d2395416d81e703b20b940e38c791afa0dfc2dcc5b70b722a8c6c390b69f2b0bbc23842b385660bac72a8f949de73bcc20242b3856601ec06e8321064613ac2118a8b15462a4c1d68f6d06fe43b464f4f6d9c323c3420342b380f617b47a78484816b3d0415980b5080d06f61ad81bd00c22dd2394c72908ce125a586cb0d1fb208923d2c5f71e9d146e270851b0f4a13fa730cfbd1cc13dae2da90e69daf14fc76b4d9383d2431a27ac4f50dff43c437f407b80f6364c895807a9d732c845b0832915a536f604180850af906f61ad8557011206f2586c27905652a767b48d8695172c3454e833715162b9a38cc5d90e06044e30981128d5714ec5e685731b7914ae0df852a8c87158c900855c842f085c2ca42ef8b62428c6be407b8d5601ec1ee912680f701ec0f086ab08de0b9e70c83e3080d01ee17382c305de1aac23e848100f61c6415290a922d60fcc38b407b8d560f8c17782e701da01ec03f864280f70bbc23780ed00f51aae355807f23f91c6606e8fa28d571c640f091fd18963ae2321cfdf21e21aaa1dbc3b70c86214c04881c2979b14ec800906b0ae63ff238cc71903ce07645e68dcd871a373279fcfe30ab936b6046808105651c6617382ef058645ac2d985af0b6a480a355c5b30dfe3f7a18dc6ab0b4a13fa187c49d15910ba627a86fe85bf08dc86540dd861e0b7c06e81e10ef60c6c17490cd001a0e6e2da839b08e10b7e3bd903305bd0dee8d58352837b13d45ba81bd0af90bee2a9830a85bf0394187837b20aa03740f381e103b20b7c2d582fa8dff0fcc2b142fb85f60ece17b8389837e07ec86542fba062041c1a9808d049647fa16fc30f06f6037416f920920620bea1bdd15506f50df67b5849686f70df43bd84810baa039418d871901ba076418791cb0712471c16f81e103ce16dc1bd90d286fb039418d871901ba076418791cb0ef60ecc8e3838903ce13c41be41ed9e7e43cc89284a7176d03763bd830f1b5a0c6c17785af0b660b0c290871901ba0e6c2da804f0dfe0df2073c0e703ba07b47b6520b9caa0d6a1bec3f306f9482617c820306a5481e64682f31a2d42be0be857a9b2742bc0758d92a40b) (ReplayFast.packedGroup 6 0x20646ea433d9b821be46c185bb095e3afc2b48f7902e640f421c833d1bb9227654a8a748dbf22044d889f71f4a27ba34fc69f144100c600280308b97307428c8c3a858b11f425f403180621b7c44e85c10bb61bec33982c517d2172c19483311175172e2e085db0df619cc5f488a9066e172a44ec6df113a26be37d85de913b22744d782c5227e0cbc8e949af8ce6227416289af065e1a3406d88a6935f1b3c4d78a989243085c50d489d80622aac54389211c36036c44e46df80621b7a162c031058925f62708f1a928f0cc4499c329162d1b7e36f893306620ca451a493394420cbc50746df9422291a12aca6b142a0cc451d403d9816113c2fd83f50bde36c4201803d00e20954128859b2216441c09586de925b16ec2e0869f1d6d24062fd91928eb314ec8d244639dfe2652018c0050062118c1c2831d1e8e17bc3ac8fa9038e42ac84c84a108c20fd46948d09164205f488b8f9317ae15ec63047598eb2251c4998e23038e445c7c9898b213213bc2308d291a1242bc65f48f5844e0c62231c463006241dc4da89090b8237fc06d888288c700c475b85db0df6288c096c6cf08c20fd4881812d06fe007423184fc8f7f27fc4d589e9154227ca34fd077136900c60028030897f0fd42308393198634a40be84be80631a7c5d88031066e426a3b0c761093a127c480476193e6128447f4031976223d434f8dc10e02184437d867f0ce60d0c5f98239063a475479a8fa9038e1efc4968761044e426c3468c8b027e00c424e89268f7f370437c8d830e02184434c84e11eaa15a476c8e63098a38bc0b980490f7e4792496c92d12f92fce8e48f491e692ec66e086fb0d9e26ba553c4ef16fd23d600285fd1b4e1a7c6e086fb176241dc8e48673154e23d25d8cdc10df61b3c79a89af88c2286c10b910292170cdc4de48f5976223d234fc3850d3e370437d910f0ce626bc277890b093e2fcc19b8c4d20ee2fa443c4c4d96fe28a25f9cbf320ee2dfc4d44bf3942a2dfe2308a1b997e34242b38fce935f370437d910f0ce62dfc24f89af143641dc553cbe9066e21e250dca1b154e0cdc5174aa789f22a9c23e8c5494370cdc51849af9b821be46c18a1b20ee26bc88b89a49437287450a8a1b1db211848444b7fa21e242e4858b7f20ee2ec619b88f696ff0cdc486490b91ea3d24485469f9816113c74b856703361a7c30a41a3895a258a0cdc19b03452cb62dd896c961b13bc7eb4aa79b821c04308869909c2209c7aa83c11cc52a862708f1690ff21e488b887e952b41dc501497f94163c3c570497b89c23d324adca5b143a36d444a495980a206b40198df4929f0c948b948638b6a31ca416c58b129d20ae07191008d97001436547a58122315a3c2c16319011bbe377899889532fcc25446ff84d63eba2e6c70f08c23f5a1fbc4b307ee330a2e5caf5148e232481789588b1b116c32845758b62334423844b986120aa2223c01301d208a221fc17705ed10b60bf8e9c8693065c1a94311952a2b841978aa68347068c36f43059c963fcc1a942ef87ea32fc888842d011e304a176ca8b08460bae1d68a9285870fd465f91111b7a0ace2108e8e83d306bc8388c4c83cf16fc1a441c5838a16da0ecd01b06b507160e28d7c836738f418041158c82381c0d941098972111a076c4ef22e903960728abd0b922b6a072c5cb0b9a2ec206ed1bf12f50016084830505821bfc002848101ba001408485d11e0a0b041888e55022a039407682c2822b001408485d105820c446e38d430bda17ac10482f881bb11fc00240b5894212744ba407b9f3e100a002c00522ae0422002c10919ea01ec8e082c1060a001407280ed0f0a04541ad802103b207e40e28fa722fa17b4176400580f60424160830519ea350c0ec81e705de00141fa90e51a523cfc05a8c5b2075001606e800503d1080e8028b9283d344d4175832f227502d6101820921d101ee03d8109060a33d407280ed0f0a06f408a81d909d602d203dc109060a350c0ec8cf5056607a41c98555058201ec2d5843e8a370e8c289443f840e0be203fc07f00a10d461d6851a85870d6c17c85b703f20bba14fcecf17c101ee1c482df01063fd47d54005800a33d4084400592fe0a7c16180050a7601ec2e981fd075d085e26f8ce882071634201400586a2079c0ec82c302120a7c2eb895b2382045400c80e5000a121478390e90aea080c729810305ed04563c285b8800b0d441048ea30bb203740848351038e07640f382c3053e256c8e082b306fe371c2f685d7090a113c10b8577046e1e944168c0b0b720bdc13d8575020620ac2608f0b014a2ffc0c180950ace130c2bf86fb0df21b3c6c180050a0a2da45a88f571689001638186130df61b3c002826f022a14147d98615066a103421f482d9d46176437d86cf0a0a1f1647788b3065e23123d2cd2b21a90d46084906f0bda0b0414f83511a860b0c07680e5236a1e142dc835b03f207148be82ed8f4a15642c582ec8f4b1e947a08591107d16e61ad85b88f4b3c342cd4785810e428c08390108daf1b5c3e2475187ea04b2161c10905820a7c16186ff8ba607f417c42c381ba042414f86ff03b2079c41681c712b6218c0728ea30bb21bec36782c3209237343d2802285873a8c2ec87010c221bec36782c30f0a3eca161ce6d0fca137c3a882c290c7071c4ad8f9506fe))) (q (ReplayFast.packedGroup 6 0x11fc0d1420980a20f7c8d041a39dd23c1439f85d10612068c4ad80c7087e34ac04683052195068e78281fb0e7e0c244bf830b041a0d4c6d2857d1db63b0c1048ee9037e0d0c4d4855f0b66404486e8e5f2062025411683171f8a05b406d8ec50346426218bcd3f1a620dc4680422d98c6314418b822c953333ac676858119b1068e25581a2816305d40584a95a262096a543c5d31df1283e5c083ad17a127d662790df08e11af62e885f70bd50ece35e8ed885bf0ef48318fad07fd0b0e27482c2836f0dac1cf8f6509d2431c16f83b303d6023436c81b6905b3d542628ed889cb151c79682af0bfa139478984e9105927a606a8cf293cf16fc2de8ba089cf3f7427343a389ea008c27683a3218d0dae2e9853703fa0dac37849df89d232fa283c5070ae926d68848470888f111c7be473b863e0d5221fc43f018d0ace611873a838702141f782b3038525fe2fc897f063e0c2c4ef80c6935310b44d2c9a505ed1c36163870c934b40441c440c7818e3d9a259c4b307da304a19dc33906764132222c08507de111474741bd837a18a21cbc39700ea20624bfc31f235106ee16381f90376392c8a641bd9a5204a40de4351839e0d424adc5d11f9510b613d842d06f924b61f99034851f174c0fe828e921727940e78a52846b206411a92051b6122a631a8e99080922767048c9e8f7f0fd47b0470d83ae4032314cd09197e43546948e2d02fa18a2377c20317c50df6230837c8dbf34241fa834e8d3f1e8424e879a8a57238c24e88ec8a530fd46d888190c86005486844af87de070a223c56722d10ebe2dd8ef6851f14ec1d74073833e0c741308073189635f41ee828f08e10f468bd91a122f90ba6039844685b707fc17c424f85d20e341f9824f0809024e80c909501250a3e1508ecd02a60d4a0cfc0612279053e018819f029e2a94147844b08a60142147c19f029e00c4152915d038e0e746538fcd06fe15642cc853b1539067e0a7819f089e112c0c0419f829e0a3c018847d1b3206641e883f508c243820ccc199033e0b6a1e8cf391e163e8402843b7871a0fcc1ff428f830200140a7800d0bae0b142a885df062a12dc37c8d631b7605b483b828f1e62279c19889aa85b717b40aa840300c60fbc16d431180ea3b22175c23322cd053e01882eb00f20c940a78d8d1ce6136425742eb829e00c41e882eb1e72368c1db42eb806200342eb814f07a213e462a82eb0eea13d42778005085e111422886d3099a22a41888567203e16b466b8050862324b42ec86f91b761c0430886fb0ce600342c18311237a3c0436f897e876f312c2018407095e0fbc1fa846f0bda056426e817d09810bae27c8005062a155427a83b71aaa0bac54544af880e110e237816087a311f40a7406f880615742b1806f0c510e6e2d8835b025234a21a7c39b0ab9053e002814e85330fcc011414f806200340a785d70c02363212ac1d703c63f4c898414f801a175c018825508c20fd430085ef029e0f6c87042558bae177c14c8485001a175c18a82550a8212dc0b68d62853341dc14c849d113a26fc19b89aa853327ec48589a884ab1be4006829920ee0cf424e8254867b28f450b832914550a6637787bf093a27d488b89bc81cf406c81a83f301cd0036002800c851f27c44418a03136a36dc4fd427f8a620f5c294423581220fbc0e1815b87de10841ff400d8062003480a83850062003403c85df0df61b3c0ad8197033a08d41bf83931caa0d2c1ce915d0462071c04985010f820fbc26f84210ab908d6018815b033a065c0069035194e406c20d8df3053208c41ce415b8062003418f9057100611b4071815b07260e340118233051e01420adc031001a200c071831f08da415c81a83f3004608cc507400d80620c7c678803102b606841e8800d0062056c0d085d7033a065c18f8343088611c4872810b0b62119425b822900ea31e42f784af07fe0d3c1f78093046a41645ba856704fe14ac30a833d1e9205b2295c69f113a481c2628b7288870034018815b0342177c37d819d032e035407180e902a616e42028819080e37cc54a823516ea159c221415b82b617fc6c58030891f27a4028446d81d23e320adc15b07a30e4c0c0c5d70909056e0ad81810bbe1bec2eb84711bea16b424283d10886159c80f83d70855110e30a816d210e3cbc4f38337137d0f4644e8f3b210e3d4a0adc031063e06040ad81610bbe1bec3678cf10bae17541e8837f07fa447c7b09111011e401a1e8c031063e06040ad81191f1a177c37c8dbb0df61afc33f8cf106863e5454384711bea13dc046808f08b2432c888822707ce0f4422190870f7e322c24e89bc8887326c0b6895b1d7e123c532433d867a0cdc79743d18cfe3cec8438c8b0679060623784f50062415c07480e3004611b482c835b04ae035418f85df0e02184467885d7090a12fc25b8a95088606040a68407085e0f841e8852b0ace18542c18b988a5714ac2af44439baa110c846870c88db13d4018905701d2038c011835b01aa11b42eb85d50bbe1be437d8f611c960fd45ba8a950ace18540b6908713492a5634f889d1c1a43d2543c15b1423401c2384a0f85420e724f4c0af1ba526964f387be867b26fc4e28763134a1d944e4833d138522a61fa8cbf115215ec88848a987ea049c24c44af87f6158c321855d046a10842bd857c8873) (q (ReplayFast.packedGroup 6 0x28c05580490816343460b8ccf1a36015431886190b8e34741358e370d3b058c0b28667995a190e13d8c7e8b8f02b468680af1a2e102c0518c170c62185c34b85c71d0e34522e3c0ad1a1a156468385c71c2e328a318ce0f0b8f086c6774557826e04ec65680c31d1513de2378c5e833b0674755434987ea0d221b7c5b30b5613dc2ab836f22cd0e3e03c881908d20fd465f86f50ac216c42d985ab046234a41c7836f04c115f60af82271dcd0c6615c85df0426461473742a78d1a19c470882b9064a459c8ae822705020c6415381190306303a234c12908d234a22bdc3fd093507c60d28f111d56397c069418b83e2062a2a2c6231c910e3e7e68e570929077e29680e3071e13a4763909303be0bac011438f871e24b2296d093212112fe1ad86de88872cac2218be288a71a348ee8e1e889311843a8444388722daa21fc545071510e6595843915b60cdc5f14439800a215c08443d19aca2e8c64943c5a16e053c55143718b6216cc069433b85e203ec188c3bf05be32942f48c94861f28f4538828913310c162de8f771ba10bf650c8a7b066e28b217bc487096d0ace00290930211006e2ff8309190a0c240028109003600640318087020e404432142a981d235f212fc25f172109b62748d4484bf09b44ae82b3171e247c59d877b04be247c59d877b149e0acc5c78dc10df619cc17b81c705510bde48f8b3b0ef6293c1598b8f15fe458470d42a99c3e2bfa136c2a904da2e241cf82b3171e127c5bd8df501aa084c57f426d89422e0c1598b8f172241dc4f0838504da2cea159caff08fe2e0c8c88b91065e1c9459d42a9800a293a12fcb891722293c7a489e104be071c7db8afe84bf01e47668b7684973afc2b48583067638ba11bc313055108d68438fd4845b43fc296407f8ba607f40764011802201fa114c5db1b8216f45c641ef9ee628da0efc1ef03be008a106cb93167a0cbc580420b84ce39920f8c955031247ac5ae41d5851e053a0dcccd7161906862748de2807706840dc83a50152004c021803f00760c4440c81d5007600fc009822883ab114c40c831f046e02346ea8fb8834307542278311034107560dc8005046e092c04685771ff20e9405489811d66004c21c90f88343151c054c1b9000a07c2053c1d5014e2b7c05485fd1f8102a66c58fc0814f029c49881a1045a029c4988ad115c6082c55480a91366001450f82b31b16097c10689e8815308b41bf8ae3060a02a456b857f014e24c41fa8fcd085e1d5456d8c61084201e41058aa9097e362c76d846f19e508b62bf80a7126208b41fa9035097e08d2116c0a705ed02a62bf83f509d20e7c0548513206a0d220eac0a7126104b644e8ed8814f04dc25082fd03aa2b445648ab507ea118484a8d09157a12940968adb075a0c3c56f8d99089e00f48368db308063a3c4d9837f15ae029c11686670a090c3e56d8ae30afe444c88884e915ad04b62508ad105fa2b242308d09096a0fd43e48c61226615ec03d812d00e2361a096c13709de1f2417e8ac91a8a0fd42308cbf1a122b5c8998ae30ace12d4187809300f61c44038812c86931b743d28d7a845b073c116430f894a171c2f942fd893a0bf456842cb85960ed2182c5670ad2454456d42fd893e0bde0d0893084bf0dfc1cf825e856701941bf8393073e0ff455a8ad7086a06ac7c28adb044e1b8a106c1a115a20c7c4d987c9033a065c10680651bd60acc1bf8393073e2ad456b843515c606ac7c28adb044e13bc35542b39bea0c3a106c197041a057c803862508e108360a381a115a2127482f8ac8834308340d08fc0841b083418f8fc084bf393456b420d841a097c203820d0885097e224820d1e1a402c7e0422d800a287a106c47d1895082e7df8ae2801718c434e8473082a002c74242079f7a36f4768857c83db23b44518331118506de118825e81630584058815e83473ef476d40f985660ee2063c26701f1012e025848512b604240db80c70066068a063cc4b090a17440d885eb018e08220dbc4850ba2012c0db8dab0066308c17e41b7890a256c238803703470144063c081018d012e0258f050909012e24285d1021208442f58c4b0096068c0d8c5ed19e6057c0ba8dae8097312c02581a39e1a20fa025cc4b03f2068c63c840700963bca0d1c4852236042462582070416174401b83db08d63f742018d850b6e156c0d490dd0e56340c6198d33036233020a9c4210af904260608ddf018204242ff81530a8e0f1482e4153861203040848385036d0426383848481f341c473240c180e611f407c407381f2013418480731f2207f47ee8e5c80e703e417d8309034601cc157820b05ee085406a83bf01e21b6421680c11c7a023c6c8839307b204240f68fc51d461c62084cd191a0235946a986a31a9501ce039830901f20dec0d14073861203e40d18207042207e41848353206208341a483dd00e6051c0a983e307b20df40df84b7021108361848353206201340fc8d7d042207ec7618da520e6125c10682a90afa0f8c6b18d671a82357c2c08b98841b40cc18489a4834701340d181f920ce40fa0d1c3dd18f103e610683091a1e068c1168353060a174c0fe80f91f760be4083808f22360ed475243179a26105468c430586120d4c15791430aaa38c4105906707a108b610691430612382c0288625002627d2106c4850347) (ReplayFast.packedGroup 6 0x312c059400b803e001c667800b02ee00a40008c4f00320334065804f03e1007e0038ccf001605dc01480010216041c423801900260144084847d1bad002e6898007199e000463f800b08e634647338137015a001c6678625005200040648c168017000c68a8d1306ce10440058c7f0052317c00f90808017183c3194007800e002c0224007800e002c68b84c7013e000c68a84130052317c1df83dd1a2200bc1b1865480170f8c0148c5f07b6344401780070006345400f800b195a02ec09c848d012e037a005c01f0052317c00381690016130c324809c8017002c0018d150052317c003841302d2016c000806d08ae10746898049013238dc30c8e7d013b3a8460b4099813a08f2036c02918be007c04c817b18fe02e46b88c1700da02746868593054a054470c406d8052317c05c800b00063454003841302d2016c00f866f08e601b204cc3db0052284204bce7b18d501b66898f9b0da5002e134823c800f001c0058045808a312c60b400b9a32001c0018d150016344c1b384110092016c000841f099a115c34e8d1b0b22162c6868d1d013a09ac3078e36808b00a462f814101ed002e036800a806b467425b400b88520ed41ba8029079a11c2001c003182e0264667802918be050404b80f68007069c0148c5f0132333c0058cad0272058c02b83fb1a2e007c01a8275000609ba01ac40b0092027c26486468017002c01a817d218500d61fd8d17006a34441e0840b0132333c04f802918be007c68c804502d2131c0c9843b02721acc65686a102d642e2005c3fb1a2e00d468883c108160264667809f0052317c00f842507da34640228169098e064c21d813702721abc656800b1dba31fa022c1a7006a344432586a11a3202646678029217205ac0224099813202b460b409980ca00d40148c5f00020264656813d019303dc059c4d71b3e0f8c097409980aa00a462f801f019231fc05c8d9b1a3205c40ca80b304c60dcc689831708e619bc04c823d9a1a088468d4195819231fc6cd8d190052317c05c80351a22007c68b8195034f42fc68941958782102c74284730c6e1a9437040358052317c1fe8c1707f203dc0a080348193032462740f78052317c0ca8d17013600a462f8027003e03da0cac0b90176199a07fc5f50a761cba04bc3f907f606546888c170c36187430c8055012e37bc32681a7195a0dcc07f41a78052317c00f80bb214212743c240ffa18a344c024802918be007c0008d19062e05a40b58e3701fe098c63f817b1be506560148c5f07f639f460b416b88e6190a09dc46f2239013e00281090215007e056801f1a2e013c667800107b60f8c7f784d71b3e04be7188013025e121426b86d10346365422b82ff063e106c0af8cc31ba904be26b81a703520bfc7918484803f007c056c007189501b61eb8d1a803f007c688804f006b1894667401f982e026c000801f077e0f046898d1b043601441108cef002e34341208e0f1d2a187c68e860d04d60a4a00fcc17003e005c01a8cef1a3600ac1f282211a1a383c30d86211c76196c21e8d1d1d2a0e0c689404f809e31fc087802918bd013e13d8029008b001c62f8001195a04e47188c4b19de305c68d82210d8e3432014c033003f000400380508007156468e40018a46011468c80ab199e02bc68b84c7081a007c04a805508761ac435786b50c3219340018eed00d2000401486f719de0854686828300d9000e0278c5f0156333c0018081026e04ec097404f815e345c0228d190156333c263840d003e025401381411c5601a2001c045000616d424b804f026e000c0408c52809f013c0228d19015e345c0568eed068a171a056c0451a3202bc68b84c7081a007c04a864e808b02b40558ccf000602040518c17008a04ec6298cac815b04dc022c23d1a22000c0558ccf02ce16cc2d780af1a2e025404080ad0146343460b802b1d6a05ac30e861f0c9a18341a28269032a0a542198d8f008a1b1211ec0ab199e007c0578d17012a02b40518d0d182e0f341ee8d130092102c11e846f18be009c0b5806707d2185a11ec14109ed05ae00185af0b6a020c11c823d209e341a097c12f1959001e1f28d1a8007028c60b82651a26001c0558ccf015e345c205801f012a02047168fa10986121c21d86b10c7a1ab430c83cf0d8239f40018d1518be12442ab8e3f195a05ac08f43cf812a020473e80690d820f3a1f4c34517e20d4c3f84265810a001c68d83d70a4a2152003c0071a3202bc68b84c7009d001e68c80071a26028c60b804f00aa01240578d17081a007c04a8631088202bc68b840d003e02b468682651a0e0fa435986b10d421ab42ac8d1506ce411c70283eb08e632b4243813518fd110668e84410b8d18c637b8e488883015402480af1a2e007c04a826b0882188c3574007800e09a42e3c0ad1a19001e00385238146305a1f4c01f015e345c04a843a800f001c027c0ab199d001e02a80af1a2e346420685230d2e1bdc003804f07d23452027c04f0c69148e00f80af1a2e02547244045808a31fa1e7cc5f0aae345200fcd1b0b8e0efc0578d17003e0f3c2918d1110a602b40518d151a1a305c31886170d2e37da00fcd1d015e345c20785c7077e025404280810c6a34541da805b003e005c6d180ad0146041c6678d0d182e31fc318826b008a059470045c7815e345c04a8d13015a))))) (q (q (q (ReplayFast.packedGroup 6 0x3cd46c184f5037216d452b8f570ace157c0df8f9883e3209c53941a786120abc39d414783e203346ef8b19034e051a0f8c0cd033a1544066819d0fbe07c458c81ff071647020ffc19d03e23af458c41f1819a06740f88aeb03fe2c7c0028a2b04aa3ea20ffc54d061507c60028a2b019a120458f81f103fe2c6411e86fb0a5e0956066819d09022c7c0028a2b20ee26fc15281c722ba0a942a8844b0e2e46d42cc8559238908f66e08b2083ff03340ce8481163e0014515834d072a2c6c0e385bd1da507c60ce8005145603343ef81f1163210fc8a241f181aa03342408b1f000a28ac7d481c703e106760ce8b1f034f1204066419d963a001451580cd033a2bac0d38393160a16fc2ed86fb0e0219cc30882d7038e3bac58c9077137e4484881909a83e32c142df85db0e0a1a542eb90e51cee07c484d41a7834e035458285bf0bb61c1434a81ff03e307c458c41ff80da03320f8c005145641dc7d49187137d069e00291451455067600287df021103f62f48c6c819b033458f8145000a28ac07e91df151d03f60a29075028a2c6c07e8b1d0a8e033458f85bd0bb21bec3398c97038e001451582d701aa39e207ecb05019a2c7c2de85d90e0a1a5437c8dbb0df619cc33182f1000a28ac0a28af9075a13a41598d4515d6071c0f282d105ae26fc2d382891d0211e407e8248828b22c40028b19019a2c7c57c8a2b033a2bac83b85df137e1bec38087050d9e19cc3088695034e2c747d48381038e074c0e5814503cf448440a8f08828b177c38286950e06184c37d86730c8a1f6c3ee893d2176036c06c83470222181c0b7849f0c3618fc091ce0f024605120d3cb19000a28ac0668b1f033a2bac2ef87030c2641dc4df82a5034e071c8ae893d2176036c08b41a78bbe1bec3679077137e1f7c7378dcb0b4a035406d85011f3624f41bf82550535068625c814e833b033458f8005163228ac83b89bf1f52071c8cb40cd800a03343ef8197861a012a066c0cd0e7e0b9a066c0051456065c2a98af911622c6c5478b05019a0eb419d4197916212045828b1b151e2be41d68112832b327c36786e70d9a360c2b481ab1db20cc48298584828f053c58f40cd819a22c2089c0fb06220b7c6aa40cd960a2a3c07d80cd1dc6044c1738147127a3b0c06d8c7b06ae0d4c0ca831d1a6a3d0463a4147819a12dc1738113063e0d5c0cb837d028e0682066c0cd022717e417340cd960a2a3c07d8481019a24f45f480db022619e2066cb21160a067458784b1191e0b9c18f80cc833b10b474e8cc3191e18d417385f107a20c7c213835506ae09e40ce41a18bf222c40ca80db127a0c7c1aa834b06ad06564588a8f160a03ec6248ee310b231bc74e8b2109622c3a0c9c5691c5d051e18f814706ad05de2e58c468273052463b406d8a9624aa017c48108fa0e4c002802f11d604f4470402f805e01b423e82c511bd00be09c8395038e378c00280091b9603540174139827211f443890150f8a04e60bb847d0902065400280090326439406a82130271065622583930bbe1bec0ea8ca702d2421c43f4193893a058a0bdc49d115e0cbc460417788fa234c6c086fb00da23a40d088e505b21c5c1fa817710fa421c0b4417791b201e4437416b881a09a4050854480db11f403688d31b021bec3678ddf11ca05ac47388ed02ee13fc2d188b11f6e00241628fc5065e079c19b88c301e2228c2e991a682ef01b423e8ddf11ca23b40e388b102ee0cbc46141778e4e0034290810882d723b475f84a5199a3e1a036c00502d601b423e8481001222ec821852b01aa43920b5c06d11ad05a6002800882731284434406d80da0e642dd85d90df2360c3788535027213a47a88f7f0ace32fc8d7413988fa23541628fc51d7d01b623e806d058a2342036c2c50b76176437c8d831ea2159c7bf84ad00da11f425b849d11ba15942778e93093a053c2e9827f03fe467c09c83e11e72058e250886c8273174c6b1852705ea0e9c2db84590d7101b61628eee801301b444a889902d2222409c8163111e10d40b588930b9e14fc4458e830b8a1b942b384ef00123b5c74983b482d722642e18169111201b444a8163111e10d47418c9882c711fc09cc1691112225c09c889120ea0e7c449813d02c505a624088970272377c4484163911601b444a8899111a3f2404bc3b31fa101b604b806d112e04e48ed8890812f219404b914880db45bc443806d1131025e8ed8891012e04e62eb8139113104f640c84611bea00e4694413989f2225c0368887001a1c6c060412f9256141c2898f6503d631e407183a282173fc428841079a5e31c207bc005064d03be2e185c9176d039e4e38a0d065e276206fc173067d033612b8f811fd9032e0028a1c816716ac6ec409981321e9c54180b314e203247b140c381863ffa059c099237602ca064c46108d22dfc66b835a8167290c1978a30815b11846cb409d88a2374a04cca831b821be48a58d8308c202646cb8a7681331e9c27c803114620cbc0608a42807300e4061814d01dd025e23f889680db0cbc442404fa022083c180404592d60eb44af402f8b62142c238402989622d4200fd03507e6039c17182eb0555002e19280790afa459a003c5bd1e3a1472001cd231ade14646b540018002002c0038ccf00060f643128c4b080100060058007199e00a400083d50c4a) (q (ReplayFast.packedGroup 6 0x66c7a48005225a243a157c00520ee06820cdd07709420d6a045c2af0116006c2278beb0bfa166c0cd83528117022c819848481170abc2fe8dc30a9e022c2d6859d1e1a0f6c238408b8a9e3c82044c3630341018e03080630112022c3764383821629421b9c0791de6329a051c62500a2028c0b043719c72098214cc06305310dae1278022862b12a47804253808e3a220a9c1530ab9094624f8966849b15245cf4209800a29620d2cbad02732c1c1978b44814b17b46c6831d1e2206940d48209049a302c836844f074211bc2018251027202942b191071cbe0dc2126c209063a17b46c68f11034a0dac3768251080508268a7820906e90896594858d14f50826112820900c616c418e85ed1b1a3c440d281a9049a43a4865823304a235f41d084d7080d093612682a520950896104831d09de089412983151ee20f1218ac37320120c548bd8e5a844b082418e84ef06e6402418a908b04490dd670580ab04b743bc02842098412096a1b9c1fd0789082618e85ed1b1a06a42ac8251041103b62e980ec841302ac104821107be16b407691050aa9096e8458c4b0442096a1b5c5ed1b1a0c747344367800a0c421b1c68d028d0d6e00281a086af11842bd8df486ab387c0a34139827205240d242e382d2051c38f849d094222bc434846119ae0b8a1a6d0870d1e1b9c7cb417b8a9224aa0b4c47f015b22b445d8169115e12c4056416982d222dc45d817b0ad243ec45a40ad917222ec0568169116e05ec2b488b509de159c456845b0ba61ae41d38ef8815b22e4056814f11650c56002831482f722e40b488b706aa1bec36780ad116622ec37c8d83115a3d5c45787010c22160c217817b09be2dfa0bdcda109f902b605683550df2360c0b488b7115a22ec1a688b51efe11f40a340ad82ea22e41aa86f91b0622ec0bd80ad115d05ee45683550df236ec45d8fd120ea22d20b4d1db117222cc0b49123116622b445c88bb0e3e0d5c0a38f510942159c434835b064a0e3c0bd88ba86b722e40b4c16910f10d5e45983550df2360c45688bb117205a443c803d115e3d5c2b38ed482d341dc0b443559176370445c434b861a0014240804a867b153c875417582d205d4466833d04c6233c7a4887b1f52071c455832f232e22f219ec4e9067a0cfe0e38d44867b13e40ba88cd1c46042a0bac1750bf20cf444f86eb02ea17e46d3887b067a227c455877b00120ae4131911511950cf64678337115505d645e81750662233a0bac89f000a1c84186847f009504e60ba813886770d341b542e9864a0ba218bc4f3204903be2de80ee81cb3da4072431181322a02187c5792191042e131810b02d50bae6be82d701aa3672085c2eb0a9217446f684e92126325c378810b09cd0bd670f8651038e137c6a242eb85d6424c2748d45038e07ac0ed8dcb01aa0e7c63c42eb856608320b5c26302d60b0e8ed825e82d7098c17a8ab702d62ad449582c282d724ac3dd87b912460bac0b581c70e8e2aca17acab70f761ee42a385490a6e097c55a8ab31b823afc380861105ea248c0b5cdc10e02184475f81931eaa12840b542f5894a15a40ef89a71efa3d5454d842f098a379455742eb873e410455642c388fe4622131c2c31562098c59b877b101a0302171c39b0c510b0e5c5833715f5098e5c5832f15f5092e2fb90fc83430a6c53991b703e229c40b68ebd034229b20f8c29b236e29cc0f8800d14da13a4847816c83e329cc2bf91b702da098c53784ef14ea33e453681f10496245a131d1b702da145c2de8262853705b477491b685270cdc0a3427fa0d615cc277853916f218d20ffc4e10ad21c4438987150d9e1adc3088c9f1cc60f042c1416da36e044e3d08293021207fc53981130a92292c13f8a6f14ae0eb4536829b14e229d483d911306fe08f40b64113942e09fc5378a4b03fe29cc52b83ad0226223a14dc1ff14e6153c13f8a6f0536292c0ff8a73102617d452b82dd075a35b4666816c853707fc53985f505360abc364429b83fe29cc782833c84ff09fc8db4295865e051a149c1ff090229ca13fc1ff0e7e29ca13cc5db0df61c04331861104cb35d47138f7c83ff07fc53785bd14ea099453882790bb6064c380830f0c22069c7aa8a6d085e0e7c3d085751a8a07ac0ed8c7901c60edc276427984f229b413281ff05863cd213cc1ff04f229ba132c1ff14de09948ed8a6d04f3209c1bf823d1e69069e0ff81a70019099653a81ff14de16f43d085db0df236ec1328a4b019229847e88a5684df038c2dc426594ae154453785bd0bb61be46c18a750f4203242258a61096e05b47ab8eaf1ac507fe83a8a6d029e41d453685d7051e07fa131c1470686176c37c8d830e02184453882390f3a1e7c5378a751db215a40b98339207a41347aa41f1893e2dfc53041a794de3dbc38086110bae07c41bf81a7122e127c8818a60834f3c640e385d703e20dfc0d3807922423d0c53841a783fe17f40d3424b8bae092c0ea81fe8497370437c8d830bae0c7c3d0828f09de092c53082e914ae3d5c2b38e930dea467a125ca7314e208e40a383430f3a1e7c53a824b154e29ba125cdc10e02184412541ff94e613e40ff826314de13bc5bf8a7484c729b40ff81f104ab0dfc11ec4611bea2064881814d1a5107fe5398a7103fe29bc53a816d1d7d07fe53087a10ba613bc53a8dc10df2) (ReplayFast.packedGroup 6 0x148486681dd038e1f9427f874f09be174c2db8103197630bc0a688628207174c0628379004502a627c805700aa01643b28ead0eb641441818521219a02a460f8cb117fa05346ed40eb8df60acc33f8005019f3ac43d1403b807600542ed85bf0fe900ee37d867f000a00ea058c38f07ea040a01dc7951d5a1f3200ac01501621d5c058803b094211fc42140b1819e128405840cf80760a6c067847f0ff5033e01d832f08fe051a058c01505361ce4197873c8077217c14d8807065e1faa00ac0150fd60a6c00a8807000a1ea401d878300ae016475683991b7219fc06a81c70d1e3c2201dc0150536201c02b805500b200143d487eb1d5a36e434181c7039e0414425824520ba216a00ac29b08fe00ec18680b10076005402b805b00aa30bc65d8151029a43dc07540b18076174400a80b100b6015402c80cf061a30bc6968149037e337c17c834503823fcc69d40cf80ae016c1868cba807700ec09480cf0fdd04a601d8129065e00ee3e681bd1015005600a803b04fe005401d832f019d00ee00a80b1000a03ac01d832f0ec903ae05887690f9a1e5402b8059073236e40e780d5038e39dc3fe403b852e005401d868f1e0a0cbc3f382891eea1c7201dc05500b2198c122832f1e0a1f9a00ac0b1002a015402c880b0f121fbc0bb80eb0d1e198c33f82451d5a0e6c3d7803b06460c1a075c8431e0a21741448f750e59005600a8ca901d6202c3f78135025103ae00a8ca900ae016413b80eb04ff06f43e64277802a32a41978135019f0cc43d94015852e016400a80cf05d20154610814919a609fc13b880a84ff016400a80cf05d20154610814919a609fc3e6818f0e3909fe0678059002a0cbc0de830d1a6106f619b87b6819f005417480b1072a09fc0678151029a06f213fc4ad052d033e3f7880b00aa016419480cf0f9509de0c7872c837b015402c880b0f121fbc19487cb21ee1ebc7568683020a09146f0839a82ef202c3f7812986521f2a093c4731515005617480b10ab206fc2ad8129002a049c0bb837d0e9e0ef462c41779fee1d3c4298c58824f054488640158162156409481271e4a0ba402a8c4518820e6c2c08c43184e3fcc13b8dad002a14fc24981bd1dc9049e094855b016215640df82e900aa106c1fd81270bea09fc3a7817706c6165c1e98852824f015462280b1037e049c62182ab0746115a155c05506fa0f4c1b1874e825304a41ad4127852e049c17f838b06fa1d3c2b482aa86fb173c29e41298ab6156465f812882ef15640df8ff30b220084225870b02ed0d6e2ad80b10ab20ba414b839d02a205241fd8f250bde3f841be835b07350e762ac839c8747020c65f8ee4873b015462385e918690df626385e51add0d6e2f28a9885d30ba42ac82e90162015c02a855b06b6301466483fb198a3c947f08cb90b020e6a1adc35b06fa0fec02b8055180d0df61fd805700aa17a4600435b80ae0d6c66380570bd232f21adc2e90ab602c41ce829706b63bec1be439d8bea0a5c1ad837d90ba12b440f435b898e0df41ad880b095632fc3fc437d8f1232fc255876c86b7015402c835a85d3015c02c8bff196a0fec65984c5052f1fec14a8842826b016402b80eb861a32c2067c30d183d02c602d80cf00aa01e40588c03026a2fdc0758c3f080640d41ca83cb08e630da067c3ef00f2033c5ff805322ce0e7414b812507e644c2155c49d106d033e07580b100f201542ac80cf0ba2173c3a783bd1aee0ba41b1813506f9033e058855905560ba406784931cd50ba607580b100f2015c02a8c0502523022155c0eb0ab201e4192805300ae015437a8e9305d23014604815f0be2035415583a285d33a4c37a80b100a60494174802286fb0e5402a8129187a11cc5fc41298be20e5442184a7106d03ae03c832501d605f40bc815c81d702c403c8e25097902c62658079064a014c240909708c20df466b812900460dc414080b101aa03ac1d183b3028e1f343f382e30fa2063c7c443b387320cbc3ca43a38fde0e643d7439b900a217419787e6872b1fd4410832f0fa90df60ae8e9d02f20df21c5c49d105d0d8e60d8c450a3230e21adc2451f1e3a0214dc29b08fe0e2c1b1878300aa01643f58ead0d060414754884b06b647dc8634363870a0a6e14d8363072a12744194395893a0e521ccc6811d590e5625087250e850a6e1b1883d000a209440b805700b60a6c0a38ead0d0a1a9c682884286c70d8c77484610e4a0fd42248d091a5204ac34d436f89421ce21b1c395109600143d483630ea60c7c02a80590fd63ab434181051d521e0c0298461047a11a41c7836f0c510e5642f82b30f8e0cdc3f5438b800a1ea21b1c4a110790d6e02a80591d520e7c42541a7800a28e20cdc35b0472053c0cd838b22e241dc0d38363029e41dc11c882714fe1274535846119ae177c37d86cf09fa137c27a85cc871741dc1ad800503420024523818f0bbe1c1434a8e811506075453f882706c70dfc24e813d14d5066e1ad819b20ee001448e435b800a370437d86cf06b61184490823c86b73d2479a836306b600347a4823922e2069c18f8dc10df2360c3808611093a1a7c27a8cf1013220b453285d3037211647af8a550c2a1ae42b383a7203d0d8e80b80c886b70d6c1b18f49000a46dc3cb849d019228ea1b1c0051e920d6c0d0849d065e1e4c0648a2886b7))) (q (ReplayFast.packedGroup 6 0x127483a86df149104a627c811b09d20aec0948a36857713a48dd8d45038e0d247119140853b083427c80051afe046a145c20d09f2001408d85c10bb613e4002811b0df619cc13681c703ca118a142cd45073e07ac0ed8fd309d908361068b010ef62e4c14284f9066e0e0a142c28512be127c5be84610ef6294458082b90516278c13182bf222a110c2e984ef0f7d0a2e145838517090a2e8bb828596021dec52891bb050a0a2c15984ba8517278c15c8b851022098c15f9115088612745be846119ae36fc23485b8850b46ec3bd881103be01cc15f41bd8ace38820b8c17108e606f213fc1eb0a35040659381cf146502a608080a9182230920bfc29d02fe404a12cc4a10341082e5488be9127d08262a1901c82d70d540d0411b82d6284a072c0e5168e2ecc1978b0881cb046c5d091ad0e4a039208dc47f01cb0824221811b175200342ef86fb01ca2e8484389ed06123a8c7018b0911aa408c4b4411b8886001452c820b13da03941c28ba081cb110c08d8ba904b22aec07291e10411096608d8ba9088609644f6820b14b212848b8896884b3077c8d6411b88860824261819b13da0c741508bb31612130c2ef86fb0cfe066c4f68e1b1f6e03540e3825922ba089c13089691916046408d8357172d091e189808a8417082c8ef8aba8417177c37d867323b62ebc1058e1f1611082e2ef87050d2a0b3440e81c7192e351446a8507021225a48c78b46800f15a427082f10bbe001c75f81931e321c0410586990c2238547318f550816028413f422f83fa09ec83f420597aa066c501414393720014580826316063d2451240df838e0c1c33286e904ca037c1138243048e0a14145822f0566071c1d785db0df619cc16882d70b4a0aec0a18027040908be15981c7060e1ba42c185671eb20c1c37483af0bb61bec3398e1f15de3d5457a420585660ebc2ed87010d320194178842f0b0201a430d86171c2a07d428e90b31eb22db440082e30c29037e0e383070cca1ba413282b305e241142b38585050a0a2c1d785db0df619cc16882d70576037c1238143004e01a430d8e1503ea08bc2868d33040a342a06fc1c7060e19943748265208a159c2c2828501bd08be274821b0a1d037e15981c705e20ebc2ed86fb0e0219cc34c8e1f05a2169415d822f0cba197c70a86890c82147418c80df0c290c6619d8b6c860f19d437e430394a60cdc512425384ee3a3200ac01504a50ba600a86fe85cb005432340f5802a03d2171c0150c450b0600a90c085570054832429b802a195a14bc0151bcd0a0e00a904c81e70054079427f802a391213ec0150c1109de00a860484df00543014269802a18b211fc0151c6d08f600a862684530054315400f802a003a0eec0150c0d06f600a8e128323258406d868d160502960de81910bf60014052890b1b1a2c0c8978960814b36640c881bd039e0a3c11487030c261be46c1801b0bf6175c00285bb03ba03e411e8ed5014a159c6ad8f0a847b272c47d80db030e045a0eecd8d0c5e070619789ca837b006c0028195946e3dcc52941919f5200140ca81d5032106560028a53132a0e140f74191a0ee29320bbc3a11af900a60148b6882b741f42214151895612c455c414d8b920d420a4c1cf17f63bfa09ac4a112c5048e53389f720ee2f12090ceff23e90366005867d1e11033e0908d748173001453588e301722f3c067897901b6177c37d86730d1a2c5a067c0cf16b202e45e7800514d603640e391e7179241dc86b89fa81b302e45e7800514d6177c37d86730269033e0028a6b01722f3c4718efd0bba1bec38186450ce6184c067897917d2061c06d80d9204636a40888ed302de09a41a086870c7a186409140cf81722f3c0028efd0bba1bec3398a6b019e2f248f381c7026b387c58b40cf81722f3c77e85dd0df60014535908713f60c6458b40b9817211fc5e08b9d000a238c535883902122b2c226872512f102e641c847f06962d644998aca81530404834823f19ed019e00a8165017220ec33786331bde186432580670506064202dc005018101661fa82c508d21184867920b0c51015e00a819480ab0cbc171405381aa002a01cc7bd099e00e474e403b89aa11fc01d914f073e3d9401f90931ce609bc8a7901d0a1241d401f909320b617540848326807713ac17285ee802b00544d78053007600143c8832f0f5d014e33f866300aa01641668ead00a61d9475480cf09d202a46a24053859a19fc09a81c700a609b40674053802a1b3c029814f0e1a015c1bf83a1071a35f45868c9f0e9d015e33f8ead0faa1afc02b805b047a1f5c68287ee826b19fc00a82cd0ce60b5c16880d50b4a16842968d89019d03ae1f7815b0ab900ee01d85df002902a63b2866300aa01648fb403b807602a400a800d01d61f0c42883370fc104a619f8efe81d703ac09a8385025104d6002878d0f5e0cdc3c841298df619fc756814703be0dba075c015001a03ac3bb875f09d2351437d8673038e04a43b681350bfe12743b941359ab23bfc3ad412989d2277c86a827d1af503ae094800501d504a637d866300b2015412381c70cfe3ab400a800d04da1f82075c015001a1bec331805500b21e8c8fb826c8153005401d80eb0152040e00d819a815300ec37d867f01d602a437d80eb0d9e040c27c80530181040e029805700b6015482883030582) (q (ReplayFast.packedGroup 6 0x45c7e683f307de01e41bf8b150e2220d42c2828122ba071c0218e1d14d22e6c07085c5195e3f1a054c37f0152071c58a80051c3a29a2054cb150dce02e405a916713f203640ad83371efa16141fe8ac916ae0a0418480a882b72c5438886e7017203642b183370b063df42778ac916ae10e400d8ed9098a2efa09fc00514d1045e1bf80b9085e0fe42c181ab0ace318422140d98ace15a40ad40cd81b20a9a05ac13f016a045c46080cd02d1045e09f8117028505165618209158d045e0b180b5022e04d65ab80cd1629045e77e8135028a036c05a85df1b9e1c0c3098117030e2ba20a2c0051452001405a80cd147504d609f81450986058c4bb8efd000a177437d86cf0e82245409a833b12e23ea41c081cb03a624ec6e784a301ae09ba0a2c16312c625dc4b9813505e20eb409f84c31dfa177437d8673000a24540a2897112fa328413981b503ea182c3294145826a001448a91db12ea13a46a281e501be23fa09ac005122a051409a416388fe04fe05a894d027e1284066893a827f02d40a38b4f019b0cbc05c40b5819a058c0f785df01721bec37c85bb0ce602d409f8173032a27cc7a48bb902ea0e7c6e282f5033905d605a819502c607bc05c813f13e605cc7a484e5177105ce05a80cd000a006c0d0413f870a04fc11c80b502c607bc2ef87010c2202e41a1882302ea2ef40b985f1028e0ce42c182830b0905d625c80cc827f033425c80b5027e0e145de413f82c607bc05c86150ace3afc05a816303de177c37d867f0ce600141c281a112de051c0448bbb057204fc47a907c816b07c418e8175098602d46788b98816b07c40b181ef0bbe1c0c35480b90c2a159c1ac8175016907c610684c302c607bc002822d0ec2130c0b181ef03e202e2116c9970336298a106c2b3019907c67a480dc82eb05d426180cd02c607bc2ef86f91b061c0430880b9213a386c7db80d5038e1284416874512c639dc7cd89731ea225c4277856720ee41f43b082331d9a01dc8cf4175898605d20b1c0cd1e0a033417d80a503e211fc2fc90fd0dd6058c106822d0e8a0d2a116c0b9000a036c2508b9501122eec5dc86770d3225ea106c8310695058e0b188d883e3001423f8f3483df3cf40cac01b0199050e23e80a4819b050c0664175800a3cd20a1c135000a050c48a8145a3be249a0a1c0b90b7600140a18a15151a408c4504143826a00148ef80f981f202e209ac031000a298c56189711c1a036c46d40cd819a2b2405c83371629033623f8135019a02e209ac1351729033600280cd142a03e619b8a28819b033425b814301f2036c4938337127503e624084ad014a001439f831311ba0eb407c8d528287058c25685c509020294250892701f618ec3388dbb08f60eb40a140cd89022b0419b80cc82871cfc4b9412997a2066c4ff411d8bbe37e41e3410b84623fd412e40b380f20fc41c38404814b029423f80b30252042c08e8b39101e04b600281088253047408580a502520c2c3f9834a825314fc052411d821602943e9834a81b3035406c411b81aa253a085c0a502161cfc211410b81662acc5c6833715f902ce059810b014a17e46c5811c821702cc052810b025202e424e811a8253029423f80a5170e12844b084cb00b1042e21180b3160602cc4f2800514a60ae41789115021504764b084a1023502ce08e80b3014a00144ca8ee903dd047608e8337016626e408e80b3014a04a423f8af6825304a412f87cf025a050c0ef826282870c9415b873500ae071c1bf8f9306e504b676580a48253029411b833115c90476059811d04be04a40528f05046e108a094d16d0149047605980a5023a04a44e58f450e4a0292094c0b3023a0cbc4dc411d823a3634094847f014904a657b80a51dd204a208ec0a50bee17e408e8af702530cbc8c5411d814a17dc0ef812904c6047464e8edf025904a62bf80588167050c094825f016602940859115039e0ad415c8a890ba20c3436b4143800a02cc5098a25065e28dc3cc8108825302cc0528f05048e38d454d40b38166098c0028f83060502ce05982f1084502ce052854901663dea08dc47f170d0296106811b04c6029412f8005025205147d481c702ea180412f8005028a098c0cd85df0e0a1a5438086110df619cc3678e550bde06540a180c9064a27720cac263167e27945c381e7233105d662a8e5500b505163cc8a5303e2244424e80c9149104a6106811b18aa006c0028195041a046c13180a520ee051409482631f52071c2ef86fb0cfe19cc0ba8ae50323014c346417584be3ea40e385df0df61c1434a87010c2219cc36781e6828b083408d80a518aa097c0ba814512c105d60028195093e05d415180b9065e2cca0bac2630bbe1bec3398175000e08b45538b3882eb06440ba422d800e0cbc5538afc838307f42e984ef0459029608d8263041a02940a741438286051649b832f1291050e2508145065e2cd2052c20d02360294242412993ca07040a140a584c602940ba411b841a001408d828b0586177c38086110df6198c15d826d038e099409442bb89d2037c6a2428b82360bc427c810b000a13a4847899482530acc51b411ba3b60014274820d04be04a408d85c105160a766a281c704f1046e27c811a8253083412f800509d2424c27c811b04fe0a2c11c829d0df619cc0948d45038e076c77f8d7d03e2) (ReplayFast.packedGroup 6 0x1b68c0817b009b2d2c45f804d168a175c0364075805e0292026c5df0df619cc02687f7000a28e48f481c705ae0e7c06a857507220a12036c1a71696013483b85df139a1bec1d78ae7021a001451c81c70cfe19cc0c8404d929600145a68a3901b6386c573402f8902377c026847d00da053c01782c501b901b6017847d00e900be23e806d005e0134162800b01be12740a38ad1066e2f6a06fc14f01be1be46dd849d173e2b347d28bd480eb0b1479e404d87c611f40028393203601d40848ca707fe438c1f98121009a377c08d85df0df619cc37c81230342279c09481471b8a19442708b5b02570cbc1024123872636c401f407580ea0e4c80d8db10016046c2ef86fb0ce6001423e81230e1a31e4068c0d501a1048e1c9847d1b62377c091811a80eb0e4c8718ddf023601d423e80771b62048e005849d01ba0abc3b041218b6a436c7ee404d8726406c2a085d303fa0ffc7f284ef05f2086402681c4823711f40028393203604242408393027a002c24e8b5f052a2f6a068c49d011101560688055022f312c71880af200503e6454841d1eb9010e1cf90930aea03ac02140d184da01560a78054818b3c9c36540559546034407c8055001a46ec06240d181a203e40068dc1022e002c37c8dbb0bae0cdc5838fa50159045e2ff800d1b16473a07cc00d01a23ccc00680d1001612741498bd481a3003402a80df0df619cc068868d1c1a2a42068c00d01be034437d40df9b8242d2068c055001a037c33980d1202a0162068c5d701a2229419b80c481bf003402a80df0df619cc77885d7001a015406f86fb0ce646ec06888a5066e262406d88ee81bf326c2ec40d1841602b2048c0910385031656c8989204223ba05cc49f001501563bd800d05f900fe24e800a803f12d40958728801702e401f801f00162a7c19b8ae88017015400540b583fe3b6201fc00b007e015639280b4807f007c5a0800b061a17446e18b55007e2d4c07c80a508fe2d3c7a580b8807f007c005803f04962d3a01fc00b000a02d42618116803f001400f80c50171007e4a3801f007e002c29980de803f007c06880b906620cbc02a811b069a2b1a08dc2cd016a002c1a1801f098600fc08bd0fd061a1204856804a807f02e4197803f06622c4c02ac00b1e0a2a3201fc01f01a20d3405c833100aa00fc00f818f01a202e40058145158a15a4349401f803e02e408b833115820cbc0ce41178172002c0a38f05066e2b0206fc03f1585034600f8343016a03441928e5100160d2c06f40f98902002a06fc0b9065e0cc454640d1822e02e202ac055017100fe00f803f10520d2c005403f807e24ac05a403f8a92002a00fc47f001702e406880df007e002c00f80b501f2273c7a4819b237228ea07cc0df022e00fc00f80b501a23d240cd91b901890346068803f074a02d206fc0b5007e036603c82d9064a458a054c67f0ce6014e70f868d038e014a01fc01f000a00fc0548123000a02a4533800b16aa007c05a85df0df62c4c33982b905a2071c06640a9816a002c00f80d901be41dc07c89cf0172370437d867f01522ba40298e1a81f3007c06c80df20ee02e407c8117865e26f207cc0d9003e02e406f8dc10e0a1a5438086110df619cc36780a903ce02d206fc0b9001600140628a3a81b302e401f80d180162d441978b108153071c054801f007e3ea42ef86fb0ce6387c58840a9838e007c01f80050016298c51d879b1e32299427780a90bbe1c0406881d703c6093c8cf40d18c22298c2238996818b0cbc51440a9803e053c5618e2314c500fe002800b003e02d40ef803f16aa28ec4e780a9038e037c7118a9e807f02d48f3801f007e177c37d8673000a299c274827f2126031201fc0a9038e007c01f80b90b7609e400f80b503be3edc4de40a9a3ce02d201fc0b503be00144cb85df0df61c04331861101520992005c0b9000a00fc0688a631622036400f80b51b82386c7db86fb01aa071c33f800a81b3036427a80d1007e02d418f8cf1178a2ee45888829003e02e46e087010df218446c1882d17860cdc561830901c307f483381b881b346ec05a40d181a2007c006803f00b5034600f8005017202d45f3879b0fb2066c7db876f038e1c8a01fc2b3000a034401f8a1481a30acc05c801f016a370437d867301520482062c1c703b60baa054c1c723cd00fe00280f8803f007c5e580b5202a04d200fc0b5003e2f1c01f84e901d620d48f684e90afe010e88883f3050900fe00f839f178d007e58a803f0ce61b3c00f89f9000a421c534401f803e071c021401f816a01e41928835003e13fc2828a6909be0dfc16a810b0235010e06280b4803f01e419284ff0a0a137c1bf810b003e253a01fc6e7017202d402180a9206a4484653842f0b06159c06c86f50462253c01f80e3053102a658a87110dce02e405a89f9000a29a40e780a91c3e19dc33680d909fe160c7be859f16ae17cc26291bb177d02a653489f9044e06fc58a81cf017202d41978e1f1b722d5c33b8119063e04147548243066e01941408ac902be0c241bd4043962a0dfc02189f9230604fa021c0a90dce045c58a80b9016a3f342ad823301c215a42218043018b45740028a69054203345ab4043816a3f341f98079064a02e441a80431be2031419b8ac8818b174c58680c501a2057a070c0a9016a02e411882330dce)))) (q (q (ReplayFast.packedGroup 6 0x57402080c2801f01e419284ff0a0a137c1bf810b194e448420280eb195e3e7c0f18299024a0572006c14f000e13e418e82a12152016a003c007001e0034184808a800f00c40078007141616ec3bf87810bae0014188800d0612177c38086990df619fc33986f90686006c50089c51dea387c01681cb00d207cc0df81fb03fa0e2450384df0b6616ac182851f0ca2159c2b780bd06d21584257826f03ba0fd4335865d00160a4411584ab1a4e05fc6984069805a0bc400081151916046405d829b20ce138c694865108be002a02cc4950015001e034800f001a00c42ef86f90df6006c0038075013e16ec0398059028d01ce184867f0ce61b3c17884f91c3e1a340ba81d300e627fc0fe8001022a322c05d829a80e7001424e800b202e01ca04fc0591405001e0078031001a001c88b89c880eb003c00685df0e0218442c185670062006c27c8075025228243be84a1028a046a03ac00f001a177c380868b0ba607f427787490a6215041d383c7014901a6007800d000a00c42ef87010c22268c003899d0ba607f427780690b06159c3a485310a820e9c08e80a480d3001400d811300b310d403a4031801e040c006400f800a0164007819b006204dc095814f05e2177c83b86fb0e021c1404c86cf0cc61a6430886951af23df47408567081e09d40b3809f02420c84197878f145e08fc83e91690c32089c0e880690489048613a840f20ee066c26187ad047a08a41348e150cb2196c21d85710b7a138441387e507823a7c28f411f9d3a002a02cc00500b2002c08f814f0bbe1be46c1812b0132291c0038a4109de45441fa8a1b0ace16d469284a5045e126202cc11f029e177c37c812b001e066c018800501321e5c52380071482174c0fe84f5037216d47cc8058823f41dc007c005001e26dc4c9814f0bbe1bec36786730d1a035409089d1093a445c08f800a8243003c0028993136e053c2ef86fb0ce61a3406a812b0df21dac4eb80310242002c88b8f9b13aa01642e981fd037216d47cc89da8243003c0028993136e053c2ef86fb0ce61a3406a812b0d9e275c4ed8007023f27542e9810c801f00140078991065e268a007c5df0e0a1a543808611025605cc505800f051a0d1c04f8588801f04ac0a785df0df605cc4e4832d02b619cc346817b05e21b3c0a18fa903a6072c3c38a0b0656094c0078e4103ba1c043088297030e047c2c183050862102450480a50ba607f42a08ca30856342c2ac8d20823f130c09085df0df619cc4e4868d02f61e1c7d481d303961b3c0a1800f1c8209f46f4867f026e106420b8ca31916047c24586b913e1061e2c282c10b11050e1c0814282f7035c441417589c60d9432841738256053c7d481cb03a6177c38286950df619cc367815b0986048409b85bb065e27143b18007138605cc1a38e2f1c520cd419985670ada027c0bd41738bae04ac0a785df0df619cc37c8d831f520cbc0e589c50ec6001c4e185bb03a61b3c146828702ea17cc19a85670ada1d2411f8541014a0e04056829702e63caa0bdc749047e0b942a08173014a0b4c1c082bd052d05d609585d702b6130c2ef86fb0ce63ea419789c5050e0a343b185bb0396074c38086110d9e0cd42f8858305c61034357823f015a05cc16982bd04ee0e0421d41738ec6072c0e982cf01ae09dc27186f3137505a62df858c821b11843878df51f3643bc1bf8fdd021a13f20adc15b0ece051c4e484a1093a23dc064800a82b7053c2ef86fb0ce61b3c002832f14061e2c4d1849d09421a3488b800b1212035450484611f3637d466b82171fad04ae095812102d2130c0cd815b02561284090416982560484261819b204d04ae095819b02d2272427c812b033605a4102849d00160fd48358a09000a066c88b89a282d304ac0cd8169028e1d9c0a241698256066c19789d10ed60516064803e8257177c37c8d830bf63664227812b0b76066478584a50be6159c2ca82210b3504ae0a78145025600bc05291b90bbe1c0434c86f905e226bc33987871346387c34681d303960a3c50485bd09c2194405e89f112fa0eb422e851f04e6094a0a2c12b089e00bc05291b9135e421c0ea8f39028a29fc413837f091d051660591b90bbe1be46dd80c900160cbc09fca411fa20132095c02f014a26bc09590872372302c51a85df0df236ec0ea80c9145e002c09acfd1144d04ae60580a50bbe1be46dd89c903aa03244e1800b1fa226ea090c1210063001419380310bbe1bec367812b027e073c0b18d9907ea04d4222837f09fa137c0a241638016473424f815b91f20cbc484413f800a0c9c01885df0df61b3c09f84fd09be11146cc812307ea051686a82ef1832174c230904e827f00141bf8327024604d62948db10b62134c684412b800a177c37d86730d9e13fc28284df0b4a0dfc16885290247002c24f890d121e0cbc48e412189f2066c4e8812b028d046e0188909120a001c48340dd805e0152060c0dd059a2c9c08d8b6717c2213419b80c115ad046e1a1829e821b137c8d140df9ae6029206ec00514f1025e017848480db259c4928f8311f900a65b4800b0052025a026c1a700b22d240368b45009a037400580df039e2734265833d23c50376026849d01b9037e0368b4515ce095470e405981be2d0c2bf84a1093a252c02c800a81bf11fc026406d809a01b406ec47f1685) (q (ReplayFast.packedGroup 6 0x453c017806303fa174c0168013002e0e8403b82f9080a101c20d80ed0382156410f8a9480c7001c00c874c805b037400280192236453c038800703fa174c2ef86f900c613c42e6800b005a167c0d28f9900b9018e06e80050032446c2328b0c80bb43644c4402d803200b42ef86f9000a001c2df8f990449015602a85ed1f2606b202ac5ed005e016c739887480533ed40054019805e175c242802f00520e8400c804388de028a00cc0190b5a00bc01483750b5a00bc02a85d30b56010c02e85ed07b6137202ec5ab099a01bc1fa8dfa808717b4046807f09ba11bc0be85ed011a01fc26e84a51fd2002c0218007005e02942ef86f91b7605641fe834f00ba018c2d18bad1b922f7203fc3f9089e054a00cc02908d600a401785d700321214030cd8d08de13644014019805e01540dd8029071a0e8402185df0df2001400389810032022c7ee84690b6e002c26f806100fe266c4e0816913d501fe0218071000e177c37c8005013201fc51f8aed02d2013204cc0430bbe1be4002800701322c940b48baa80ff010c2ef86f900e2001c04f81a502d201fa030c02f00aa00a41d0838d000a010c0dd898100323f742db84df011611a4005805b00bb010c2ef86f9000e3664031809f165205a45d640198086177c380861100e2001c030801900ba1ffc3bc8e4f16ea10bc2c78d79182a162c424408b837616e2014c02900b501ce192807922ba329c7c982a51de500a6045802f00aa02b4014844f220a366479c815702aa31e42388f0b003a07e416385ad036500a603980290086001c03880b113a500a6021802f014a001c02a85df0df201c400280b7147e01345b48aed042603546fa8471001600a42d685b51f622d8a05bc043005e029400385df0e0a1a5437c8dbb0e02184437d867300e200146bc8f7d1d0210c421b81a504ea059c2df807f065e213c53d88ef1b8a387c10981cd0392035c0878297075211e203fc02f00aa177c38086111efa159c021800716520c8403f8b228167118400540b193820cbc5024073808601ca056c0430bbe1c043088071000e42943ff8779181610bc6bc8848813f010c0388005000e28fc53d832f1459022e192807b9ce6329a021d075074a010a031c02f00aa0a3c05285ed0bbe1be46dd87010d16027c03180ad075a3f4400584610e1e3fa41fb808b1ca60dfc03d842f0785022e2f684610e1e3fa41fb8e53011601ea056c071000e0cbc5b1406380e2018a04fc02f00aa0a3c05280070bda177c37c8dbb0e021a2c3f18b0716463f4400584611fd20fdc729807b085e35cc1bf808b9bea1334738407b805e015414785df0df2360c03885d70b36159c2bb8cb71fb501d60038005164a084c04c407380e2001c5b2898517bd01c6002800700e203742ef83090df619cc33f807500f601cc18f808b19e202b40b5816d033a2f4c4fe820509ea0324070800b02523afc0c98489013d02b606e8073063e33c4038807b093a024c005409f8476322a049c46109ea11a466b81b9097d022e15980dc80f701d4387800b0e961c3c0058075000a177c37d8673063e03443da407581ba00140848be700e7001406e8109000e424c3a6407181ba001472c810880d317ec7104063800e04e202fc0791b1a0c94058405389de428c041808d04621aaa027c09908a6250a016c00704a1003e274829c801b37d40054007805a47cc0178011005a0b34007911b001a053c027802f014a177c38086110df61b3c17885d700a6004c05b8465161a001c020800b05c23ea41c0849f03a6072c49c89350e6e25042b583ad04a63282020c3f5198612142668c4b0805001e2eb802f009e00b4166800f2236053c029801308ca2c3416480070e1a121402f800b07ea126c020801f18b607ec180405f805a003c006849f222e254c197898a80a700b4166800f2236053c003870d0892008c005802500ee0e8479b8405085e0f9c029849f0bbe1bec339802d1c3e00bc05287010d161be41e484fb207205a45964053885e002c006802d001e013c01780a50bbe1be46dd87010c221bec35f86cf0bae02b41708fa90b060e0424f8589039609ac49c8935051a16fc89c8d050ada03d48c6400f800e013c006802f005a177c38286950df619fc339832500f2014c8b391f1115208cc0078af11e12038c07482a908de076414c8f5a809f001c152804f044643a402d404f800e0a940cf802f005a0b340a7804b054a113c625804e80b700bc0c0404f84c217b4614403d872e02cc1198469004500c6119902a805b0034002814f000e1c34016803100b6017c01e804f00261122027d09f08ce34a43148c5b0b56013a02fc00d000a002c018805f0bf612748db405f801a0014005814f00620a3c00382a50bbe1be46dd9085014a017c53f8a5f09c2127478d81bd236d017e005813f065e04d4517405b8f621e4c1978796806300b4002803100be0184399910b017100c60028099001a00b40a780070e1a177c37d86cf223600c4009812307ea119c83c8b0d021a01062d582ee8063177c88d87010c22008c03b812307ea1d4420185b1085e40a465f401f80260fd4233801f00f601c4049402d800e00342eb800f01b20d9a007c007029e1c342ef87010c221bec367857f000e363403c83250bae018c300800f038e457489081b7050216142c48567085e3a4c3e08caf02c2) (ReplayFast.packedGroup 6 0x3c1d38013064a01e401e8cd700b63a4c011405b801e038c164822f01a500a619280b31b1a39cc66b84cf00520db202ac019006a003c1d384a5005e01541978cd701b2013419b84b10126027c014810709e202e202ac035016612c4197804c8033014c00c80d1020e00bc0494053806a038200cc00f003207f40e385d3006a004c1d3802f22ce1cc427785310ab2363481a80610c0100f62e98317058e0b6c10f83708033001c0078017002601e402a8d8d061e014c00c8caf1006035416b86770cda14141bf87bc8033051c005c49d0015004e00b83a7000e0064009807701a200bc0498107007a16c405980ad210e1c4201ec00f0026005c0038019039e01dc02d80d1005e024c0838055074e335c281803d0e2602b405c405b806a02f4198805a8173174c7eb85b7071a023c7b540ad806a02f40688ea70662159c543805a807b004c01780d1012613bc0834013805e004c00c80ad01ea00d40458017000e073c70f86770c22041403f8289069a09242c4803d1c3902b60098bcd0205004e1978012803f1f940834013803200bc00b8007039e387c33b8611006a013404981071c3a02d400f80b90b06159c00980e0803f00d48008573021206fc0764019806a039a00bc019000a007c00b4019800a08e408580c3015a00bc00c80930062041a085c0c303421274017809301d7002c08340dd811a001c0e780ea816300d4002803b01620cbc056400b861e002a05bc2f71ab900d601780dc801702cc0058035016d037606e8484816f002c05b410981160cdc04f40f9893a003207bc63501f20ffa00cc01901620cbc01d4019801e46ec00c40ef846a01142b4810681bb46ec23f800e819f30c469e824119fd0326646810f19c102de059805880d3159c1408068814b0eac05240b587820292053c4310149028621a80a481270eb4052400b87ea002a047c3f10015017e20a817080830934064402d814200b201fc02f06e900f61e083b080731074384402d881e0ba200fc01f062200e401681a0807300fc00f831101ba017c007402d9d22003a00fc00f003e0374056802d0ace00ec2bf801b000e01e41fa88191f9a0dfc21784210356041c8a3803d0b061b9c3678505038e0cbc8ae80b1070a4562016c00f064a007c06e838e803f00fc0d0800f003b0c94030807a8037077c0074019815a068406e800f093a002c01d80930081004e0fe87490a8203b2007c005001e025c00c800b0036004a00cd11b0eea04f422483f522a2451c1d0801d2266007c9004013893e004c01683370031006e002911b001e025c00d808f0016127c0168039065e0062047c4ef027a0e842e64045839e08d42b3907d044e35d4067831b0cc900c62fd844f0eb1003e01780a50062041c04b80ef001e001c053844f008a023c6cc80b5011a01d405b8567029a03ae002803a816b302c2fd8107199a129425a80b50ace394c71040b58be61c443678255193d011604b80a7089e00bc083800f000e03bc018800b093e006408480451b3202d42b380b79d2e03da05ad1190d8617ca053c02f014a041c0078007016e02d4005849f014e006205ac031016a025a05bc031012e02dc24f800b016b118468483f5099a04ca018c0970062002c24f80eb016a366405b40b58016127c00c802f014a041c0078007014f042405a4041866e029a018c02f0081007e018801f0045023e04784b2801f025c1cf90c7073e3d9484981eb03ca003c63c40c1a05a11c2003c00701810406003810081cf001c0734045800e0112084c0071a3d041e00384428207001c37740a7800e029a07ac007040503ae0038f0281c3001c85b40dd800e1eaa06cc0071011035e003886081a3001c58540c9800e2e92061c00714b902f60038af28177001c5af40b9800e2dba05bc007131902c60038a44815b001c519409f800e2aa204cc00713b102360038a0c8117001c5b8407f800e2f9203bc007166101d60038bb680e3001c5ed406f800e2b8a031c007138d01760038b2e80b7001c54b4055800e1fb2027c0070fd100ee0038a848073001c4ab402d800e251200cc007131d005e00389a0802724c4003c05b000a004c003801900e22402007c03b2365001e00c80710026001419385d7000e0e7c00785ef0c0237d40028038801f002c0039075005e02942ef86f91b761bec3398019000a127c0278ea3001e288c48c8fd11225003e005849f0ce6004c00c807108a6058c0078934800f00640388007002e002c824849f127e0cbc7d9401780e2001c002802d002e28fc1978a7a805b01c400385df0e02184400989c115da2c945948f7d0642159c8a88b22802f001c00b85bb1f39005e00c8071000e005c19788c520462542009c013043200bc009818103c600b42288050805b00b400981e5003200bc052800700aa0b7c8ec8d5508de04c48458c4b020d015606e8013000a006488d8e4f2262174c0fe8fba805b086c009d14f003200bc05280070bae004c01683a100ee1214203842f08a2256408e800b093e04c2016c5d7005e121402a8da300a2312c040808508a2100c26e83f50981005e0038019000a0172009d14f01ba006400280630026005c88d8fdc802f037400982c90b6616d42ef914f005e1cc403181fd0ba61c043088017074201dc87788a9080a101c06a8531085e01d42b385590b0e0a0454a401381ba))) (q (ReplayFast.packedGroup 6 0x2d46448c2d1aa635540b7809b1d6a10341088617002a000202cc63510aa016200cc01905d9001e07f800680db00640d140698032081a033c01903d9019600c81b080c70064173406180322a2a02fcdc3000d017600c818a80b7006454940578032226a02ac01910d5014e00c8876809f00647de404d8bc6001a024c5cf000d01162fa800680830064026403d803206a201dc019119100de2f48006806b17ac003403380322aaa018c01916d9009e00c8b60804b179c003401780323982009c0070902001c018847f006a001c01d80331aa211fc0188c6d004a004c625803708aa18948bc8c31012a38b46708d3d004e05046ae811f082a005c13d809300ce323201dc00f1abd00d60068013804a004c05b4031827600c2019c0070c6a11fc01288550daa3572018cd510092357c2378d491896382c018902d04360884618821119c2323404a8cff019e34f4015800102ca099c0fb80a50d8900960038481000e009401a80c918da00cc8bc8d3d189630c48168095191a11bc6a4802b1abe14fc108821b05be000467f8d51035e07dc133907106c2029407981f4806b001c23f848100220d2c6524031800e120436c8081205900960038019004a00c46d78087069500c6003802505e2120c35e908b189608441108cff186200040638d3c804b001c23f80191b5e375c0bc8c8d1aba009462583d9024e3542012c0ab186200c4012802b00a20f746a44031806200041088d5e806300646eb8c8d1b5e0bcc1388fbd01563fac7558cbd017e05e46ae86251a9200c467f82151c6236141ec805f1aa100c6179829b06be0d8485e8d508053001c00c80291e0a0b9a014c005034200a40188bd5006a00641bf8b610076071c0e78a03019a051a01dce1d028d00d600c8bd900622f545b081a1108223b401a8a03039e08d414490870d1e1b9c0c68e811af2061413a80a7055608fc330861900763ca473e8668807713842b840358052329c057837280630e7c01086f08053260c00c8007005221dc77080db09422e9c42280310cf2184c08880fb032e2b4a018c0db011100b623f80068053001c23f825880470c3400340218a92001a00fc00701fe0b746aa401d896212ac4b24019800e0c4c00385f91b4e00741ed801f0046008400385f9003222042a7875c8033001c00c84810ef611fc12389b113de28044cf844d120d008e003801f003a1cfc010839f000e006423f81e1000e0074237801909021dec23f802313fa266c4d68903089a27aa011c37f00461dc44ff8a0300ae26aa011c0a11abe3294011401f803e00860038481002204b200fc01d073e001c00f824709021dec00e873f1f5a0dfc00c847f004200a4016891b019629f452d8189012603ec66e807d191100b60168ad5130e11345d5402d862a393406d892e80530684567831517a5008e00380fd0c4a0322010c007003e00842f084810ef6007439f8fad08de11ac1bf801908fe0d0c0119083014235440628cff1bfa024c03689128047096406d8c6d18d239340508a0f00810086003824709021dec00e846f06fe006423f834318e2008401480db00460682014d083004702846af40218042261c49783151235008606d8258803f001c00e839f003212043bd80090e7e0dfc23f8871003e21cc7c18866803f128418a88a2803b001c00e848110ea001c23f80190902153c8fd85e9003e45641a9401f800e120423f854f0bf217a400c91fb06ba024200ec007062600741a98007103616b424082ad01810076003881b0b5a120472d401b9a9e358405a8d5680331c94003401791ce23c425680e48027004c7e188ec802712c425588d2801f14fc003400b8a9e001e005801b000d002e002803500160364003839f025e003a005c00b000e0e7c849800f0aea0a140039093073e15d40598d9d005e0084047907505be20aa005c00b00ee003c003808d00760e948f3807f038e387c33b81050c220994003400b801e1274003832f028e00bc1cf91e7013a38c2003c00f0162025c0098007003a002c00c808d01ba387c33b866d002e00c4022807e8033004c197800b803a00bc0318019089e002c79c848e803301dc009800701de0172005c007003a018c06880770b8a0b34080800b00ca0064785846b094a140c3328713049201a42f940198bf639fa005c44f0bf6001c00e8077059a018c080802f01a2004c027800b115217bc00c814b0306130c23584d10a06047c348871309620d1c7538d69066a00b200cc44f08063c2c23791ef02b1004e04b801d006a02f415c808b009a036400580070132073c16886770ce219b46dd833708ea027c0598cd700260dfc23880e3002e36fc2dc4017803e001a009c035017a460c04c400b8032004c0178017065e01c40058102802f00bc01a804d0176024c24e80ea8027003c00983250046035c014801708fa040c029807919ae3e6c0af8fdd045d005e00780130046006401a808b002e0ca403780e901c6035c19283a7005e01e40668103007a0daa014c00f0026008c03a80d7006a022c00b801905720c941d3800708b200a406a82a90d1a19ec2d48329020e01e401e806e8053003c009832508d6200c26d8ca68047015400c800f00260c9400b83a7006a00bc0548079065e1aec38880d9009a0cdc2e28093013e17cc0838567007a00a422d847701e2008c0bb807a8047) (q (ReplayFast.packedGroup 5 0x214004c4550181000e007800500060ddc1dc4003802611c4007800b00220024652800d00061152009c00f00160044004825708de003406080038002020c042859d20c2018402d801900ae000c62c8c9501f602842568ae0802300b40314001841e0002007c04d0001003610e8000801700dc0004009804a0002003c023000300b40178001000a00440254001800200bc6524001805e001c08b8000800f0004010874700123cb428a800722f500267758000800f080404184548003015c0178009000e00b4000800d1c16004c017804f077600f409b8017001601a46258625002a3fea005c02f008a002c02f859d0b5a0ac412d400d805a00bc036805f0b5a00fa000c009005a00047f783db001a0bdc0078ce3096201c40a8400f805e00047f78009005a0f6c00682f71896003c5fa8c49191e0504648801d00160bfc4da400f80023fbc017810f00de31c2000c007005e0b7c00980011aaa00bc05a8c9119ca3534087846f18e100060098007005e0b7c625800b0422088410d80011b0a003c00f80270036335466d8c0d199611540f48dbd19cd009e0178c4b190e2fd46418c7d08aa07a46de8c92803700bc16f8c4b021e009c69b8c2b18ce33ec0f4902d1b7a006a013c02f08de01ba00fcc891a8e3374237810f18d1003e02380b5191233746168d3919fa05940158267048201ac05386c4801300bc018800f000e00b4014801f031e00240498035004e002c67280331aa9009e0148ae10142004c01c806d19b900265d6802d005e009c018800f003e00242708029031e2afc5da82b70292028439a89f1094218e40e3915f12d9009e007802d005e00a400f818f001200c4022800b157e2eb427081491922339478f8d8d0079007e46b8009005a00bc0148031000e024c47788a709c2052415b8883003e23cc05087350026009c0e382df00da0dfc039805319b9007e022800b003d00260178031001e001c0168005144200240148005031e297c01ac09301f6322463d8033809e0eea018c00f000e2b72007c041001e00ea013c0df1f16327a007c033000e00b407d8031004e127401780b3012601646444007805e01540168049001e00d42f68007008601b42368fef0146123a021cf3900a2012400780351e7217b40218dd280ab01940078007005a017400991fb05fe2fbc6728d6300aa014a02ec0a1007a01746724065805a003c017800700ca31c42378d4d00ce03dc6aa4067816a3c340094065805a003c01780050342012401a80d500ce228c06d892918960192033c02d00ce00b4007802f0052324407d807186620102037cc4b17da086c110821118ba31944638000802b) (ReplayFast.packedGroup 1 0x7005e004400083db1e1a03e2000c0110986000417b8e2d01660022000c00108d621d2000c003000a002c00780010db5001600780050596))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23559 : (runProg 6 (evenMask 217) (s23559,get4 s23559 0) p23559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h64 h68 h76 h84 h93 h102 h106 h107 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23559 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4449,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z969 u67 67),Z5295,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6922 u28 28),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u71 Z320 71),(R Z4781 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,Z5415,Z1182,Z1182⟩,⟨(R u108 (R u106 Z2282 106) 108),Z7235,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3593⟩,⟨⟨Z519,Z4930,Z519,Z519⟩,⟨(R Z1393 u95 95),(R Z5530 u93 93),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7528 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3862⟩,⟨⟨(R Z754 u95 95),Z5040,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1715,Z5687,Z1715,Z1715⟩,Z2888,Z4244⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4619 u107 107) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 (R u68 Z1015 68) 84),(R Z5326 u127 127),(R u84 (R u68 Z1015 68) 84),(R u84 (R u68 Z1015 68) 84)⟩,⟨(R u71 Z2013 71),Z6979,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3380⟩,⟨⟨(R u7 Z344 7),(R Z4805 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1219 84),Z5436,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7297 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3645⟩,⟨⟨Z623,Z4953,Z623,Z623⟩,⟨(R u126 Z1544 126),(R (R Z5571 u93 93) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2639,(R Z7621 u52 52),Z2639,Z2639⟩,(R Z4004 u76 76)⟩,⟨⟨Z800,Z5206,Z800,Z800⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5797 u107 107),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u57 Z2941 57),Z4288⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4669 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,Z5347,Z1088,Z1088⟩,⟨Z2055,Z7028,Z2055,Z2055⟩,Z3446⟩,⟨⟨(R u65 Z415 65),(R Z4830 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1265 121),Z5481,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z7360 u28 28) u52 52),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3739⟩,⟨⟨Z663,(R Z4974 u93 93),Z663,Z663⟩,⟨(R u31 Z1579 31),(R Z5617 u107 107),(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨(R u84 Z2702 84),(R (R Z7695 u28 28) u52 52),(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z4089⟩,⟨⟨(R u65 Z854 65),(R Z5229 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,(R Z5822 u127 127),Z1819,Z1819⟩,(R u57 Z3022 57),Z4344⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4732 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u118 118),Z5390,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7101,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3524⟩,⟨⟨Z472,(R Z4881 u76 76),Z472,Z472⟩,⟨Z1326,(R Z5507 u127 127),Z1326,Z1326⟩,⟨(R u57 Z2509 57),(R Z7448 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3824⟩,⟨⟨(R Z704 u110 110),(R Z5001 u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u1 Z1663 1),(R Z5637 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7762 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z4196⟩,⟨⟨(R u84 Z901 84),Z5255,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u108 Z1861 108),(R Z5862 u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u108 Z3105 108),(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4464,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1000 84),(R Z5306 u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1981 7),Z6931,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3323⟩,⟨⟨(R u71 Z325 71),(R Z4787 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1197,(R Z5419 u93 93),Z1197,Z1197⟩,⟨(R u46 Z2299 46),(R Z7250 u28 28),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3610⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z4936 u127 127),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u84 Z1425 84),(R (R Z5554 u93 93) u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2590,Z7572,Z2590,Z2590⟩,Z3868⟩,⟨⟨Z771,(R Z5046 u127 127),Z771,Z771⟩,⟨(R u106 Z1740 106),Z5695,(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4628,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R Z5332 u93 93),Z1044,Z1044⟩,⟨(R u71 Z2021 71),(R Z6990 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3386⟩,⟨⟨(R u71 Z364 71),(R (R Z4813 u76 76) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1223,Z5441,Z1223,Z1223⟩,⟨Z2403,(R Z7310 u28 28),Z2403,Z2403⟩,Z3658⟩,⟨⟨Z632,Z4959,Z632,Z632⟩,⟨(R u31 Z1554 31),(R (R Z5576 u93 93) u127 127),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2661,Z7637,Z2661,Z2661⟩,(R Z4028 u76 76)⟩,⟨⟨(R Z807 u76 76),Z5214,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1767,(R Z5802 u107 107),Z1767,Z1767⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4307⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4684,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5355,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z2067 102),(R Z7043 u28 28),(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3470⟩,⟨⟨(R u65 Z424 65),(R (R Z4837 u76 76) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),Z5486,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2469 46),Z7396,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3762⟩,⟨⟨Z680,Z4979,Z680,Z680⟩,⟨Z1644,(R Z5622 u107 107),Z1644,Z1644⟩,⟨(R u84 Z2707 84),(R Z7743 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4095⟩,⟨⟨Z869,(R (R Z5234 u93 93) u127 127),Z869,Z869⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),(R Z5827 u127 127),(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,(R u57 Z3032 57),Z4364⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z4737 u76 76) u93 93),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5395,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u121 Z2128 121),(R Z7130 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3534⟩,⟨⟨(R u106 Z484 106),(R Z4886 u76 76),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1337 u122 122),(R Z5513 u93 93),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7477 u52 52),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3828⟩,⟨⟨(R u7 Z714 7),(R Z5024 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1674 1),(R Z5642 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2830,Z7824,Z2830,Z2830⟩,Z4203⟩,⟨⟨(R u84 Z905 84),(R Z5278 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1894 u38 38) u53 53),Z6887,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u108 Z3117 108),(R Z4413 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4508,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 (R u68 Z1006 68) 84),Z5314,(R u84 (R u68 Z1006 68) 84),(R u84 (R u68 Z1006 68) 84)⟩,⟨(R u7 Z1990 7),(R Z6949 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3335⟩,⟨⟨(R u71 Z332 71),(R Z4793 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1204 u20 20),(R Z5425 u93 93),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2336,(R (R Z7255 u28 28) u52 52),Z2336,Z2336⟩,Z3616⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4940,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1435 84),(R Z5560 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7589 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3882⟩,⟨⟨Z779,(R Z5194 u93 93),Z779,Z779⟩,⟨(R u106 Z1746 106),(R Z5706 u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z2923,(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4640,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5337 u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2036,(R Z6996 u28 28),Z2036,Z2036⟩,Z3422⟩,⟨⟨(R u71 Z368 71),(R (R Z4819 u76 76) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1227 84),Z5448,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2413,(R Z7333 u28 28),Z2413,Z2413⟩,Z3690⟩,⟨⟨(R Z649 u93 93),Z4964,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u31 Z1560 31),(R (R Z5586 u93 93) u127 127),(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨Z2665,(R Z7649 u28 28),Z2665,Z2665⟩,Z4056⟩,⟨⟨(R u1 Z817 1),Z5219,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,(R Z5809 u107 107),Z1788,Z1788⟩,(R u121 Z2961 121),(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R Z4691 u127 127),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1110,Z5361,Z1110,Z1110⟩,⟨(R u102 Z2071 102),(R Z7058 u28 28),(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3491⟩,⟨⟨(R u65 Z431 65),(R (R Z4868 u76 76) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5492,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2487 108),Z7417,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3778⟩,⟨⟨Z686,Z4985,Z686,Z686⟩,⟨Z1652,Z5626,Z1652,Z1652⟩,⟨(R u84 Z2711 84),(R Z7749 u28 28),(R u84 Z2711 84),(R u84 Z2711 84)⟩,Z4104⟩,⟨⟨Z883,Z5240,Z883,Z883⟩,⟨(R u108 Z1849 108),Z5838,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u121 Z3048 121),(R Z4375 u93 93)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z4745 u76 76),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5400,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z7135 u28 28) u52 52),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3563⟩,⟨⟨Z493,(R (R Z4897 u76 76) u127 127),Z493,Z493⟩,⟨Z1341,(R Z5518 u93 93),Z1341,Z1341⟩,⟨(R u121 Z2547 121),Z7495,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3833⟩,⟨⟨(R u7 Z723 7),Z5030,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R Z5652 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2851 u53 53),(R Z7852 u52 52),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z4225⟩,⟨⟨Z915,(R (R Z5284 u107 107) u127 127),Z915,Z915⟩,⟨(R u102 Z1902 102),(R Z6899 u52 52),(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u31 Z3231 31),Z4423⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4596 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 (R u68 Z1010 68) 84),Z5321,(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,⟨(R u7 Z1997 7),Z6965,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3373⟩,⟨⟨(R u7 Z337 7),(R (R Z4798 u76 76) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,(R (R Z5430 u93 93) u127 127),Z1210,Z1210⟩,⟨(R (R Z2345 u110 110) u125 125),Z7293,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3633⟩,⟨⟨Z599,Z4947,Z599,Z599⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5566 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2632,(R Z7594 u28 28),Z2632,Z2632⟩,(R Z3984 u76 76)⟩,⟨⟨Z788,Z5201,Z788,Z788⟩,⟨(R u106 Z1752 106),(R Z5793 u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R Z2927 u118 118),Z4268⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4648 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R Z5343 u107 107),Z1076,Z1076⟩,⟨Z2050,Z7019,Z2050,Z2050⟩,Z3433⟩,⟨⟨(R u1 Z389 1),(R (R Z4824 u76 76) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z5474 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2449 u107 107),Z7350,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3716⟩,⟨⟨Z653,(R (R Z4970 u93 93) u107 107),Z653,Z653⟩,⟨(R u31 Z1568 31),Z5593,(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨Z2697,(R Z7690 u28 28),Z2697,Z2697⟩,(R Z4067 u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5223 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1815 u67 67) u107 107),Z5817,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,Z3018,Z4321⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4707 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5385 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2083,(R Z7072 u28 28),Z2083,Z2083⟩,Z3517⟩,⟨⟨Z446,(R Z4876 u76 76),Z446,Z446⟩,⟨Z1317,(R Z5498 u127 127),Z1317,Z1317⟩,⟨(R u108 Z2499 108),(R Z7442 u52 52),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3784⟩,⟨⟨(R Z700 u110 110),(R Z4990 u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1656 u95 95),(R Z5631 u127 127),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R u117 Z2761 117),(R Z7756 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4120 u127 127)⟩,⟨⟨(R u84 Z892 84),Z5245,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z5851 u127 127),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z4770 u76 76) u93 93),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u71 Z1165 71),Z5406,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2213 u44 44),Z7189,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3569⟩,⟨⟨Z500,Z4924,Z500,Z500⟩,⟨(R Z1389 u95 95),(R Z5525 u93 93),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2560,(R Z7520 u52 52),Z2560,Z2560⟩,Z3858⟩,⟨⟨(R u71 Z740 71),(R Z5035 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),Z5680,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2863 117),Z4232⟩,⟨⟨(R u84 Z945 84),Z5290,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1951 102),Z6916,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u126 Z3303 126),Z4439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4451,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z997 84),(R Z5297 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z6926,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,Z3317⟩,⟨⟨(R u71 Z321 71),(R (R Z4783 u76 76) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1184,(R Z5416 u127 127),Z1184,Z1184⟩,⟨(R u108 Z2285 108),(R Z7238 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3594⟩,⟨⟨Z531,Z4931,Z531,Z531⟩,⟨Z1421,(R (R Z5531 u93 93) u127 127),Z1421,Z1421⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7529 u28 28) u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3863⟩,⟨⟨Z758,(R Z5041 u127 127),Z758,Z758⟩,⟨(R (R Z1734 u38 38) u42 42),Z5690,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4247⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4621,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 (R u68 Z1016 68) 84),(R Z5327 u93 93),(R u84 (R u68 Z1016 68) 84),(R u84 (R u68 Z1016 68) 84)⟩,⟨(R u71 Z2016 71),(R Z6980 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3382⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4806 u76 76),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u84 Z1220 84),Z5437,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z7301,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3649⟩,⟨⟨Z625,Z4954,Z625,Z625⟩,⟨(R u126 Z1545 126),(R Z5572 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2645,(R Z7625 u52 52),Z2645,Z2645⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨Z804,(R Z5207 u127 127),Z804,Z804⟩,⟨(R u102 Z1757 102),(R Z5799 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u57 Z2945 57),Z4291⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4671 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5349,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z2057 102),(R Z7034 u52 52),(R u102 Z2057 102),(R u102 Z2057 102)⟩,Z3447⟩,⟨⟨(R u65 Z418 65),(R Z4831 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z5482,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2454,(R Z7386 u52 52),Z2454,Z2454⟩,Z3742⟩,⟨⟨(R u46 Z670 46),(R Z4976 u93 93),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1606,(R Z5618 u107 107),Z1606,Z1606⟩,⟨Z2703,Z7720,Z2703,Z2703⟩,Z4091⟩,⟨⟨(R u65 Z856 65),(R Z5230 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5823,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u57 Z3029 57),Z4347⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4734 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,Z5391,Z1129,Z1129⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7108 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3528⟩,⟨⟨(R u106 Z473 106),(R (R Z4882 u76 76) u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1328,(R Z5508 u127 127),Z1328,Z1328⟩,⟨(R u57 Z2515 57),(R Z7450 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3825⟩,⟨⟨(R u7 Z707 7),(R Z5021 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z5638,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z7766 u28 28) u52 52),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R Z4197 u93 93)⟩,⟨⟨(R u84 Z902 84),Z5256,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u108 (R u68 Z1862 68) 108),(R Z5868 u127 127),(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,(R u108 Z3107 108),(R Z4400 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4467 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 (R u68 Z1002 68) 84),(R Z5311 u127 127),(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,⟨(R u7 Z1984 7),Z6934,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3325⟩,⟨⟨(R u71 Z326 71),(R (R Z4790 u76 76) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1198,(R (R Z5422 u93 93) u107 107),Z1198,Z1198⟩,⟨(R u46 Z2302 46),(R Z7251 u28 28),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3613⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z4937,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨Z1427,(R (R Z5557 u93 93) u107 107),Z1427,Z1427⟩,⟨Z2596,(R Z7576 u52 52),Z2596,Z2596⟩,Z3875⟩,⟨⟨Z774,(R Z5050 u127 127),Z774,Z774⟩,⟨Z1741,(R Z5697 u127 127),Z1741,Z1741⟩,Z2910,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4631,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1046 u53 53),(R Z5333 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2022 71),(R Z6993 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3388⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4814 u76 76) u93 93),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1224,(R Z5442 u127 127),Z1224,Z1224⟩,⟨Z2404,Z7314,Z2404,Z2404⟩,Z3661⟩,⟨⟨Z638,Z4960,Z638,Z638⟩,⟨(R u31 Z1555 31),(R Z5579 u93 93),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2662,(R Z7641 u52 52),Z2662,Z2662⟩,(R Z4044 u76 76)⟩,⟨⟨(R Z809 u76 76),Z5215,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1771,(R Z5804 u107 107),Z1771,Z1771⟩,(R u121 Z2955 121),Z4308⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z4687,(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨Z1103,Z5356,Z1103,Z1103⟩,⟨(R u102 Z2068 102),Z7054,(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3471⟩,⟨⟨(R u65 Z427 65),(R Z4844 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1282 u93 93),(R Z5487 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7401 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3763⟩,⟨⟨Z681,(R Z4982 u107 107),Z681,Z681⟩,⟨Z1646,(R Z5623 u107 107),Z1646,Z1646⟩,⟨(R u84 Z2708 84),(R Z7745 u28 28),(R u84 Z2708 84),(R u84 Z2708 84)⟩,Z4096⟩,⟨⟨Z873,Z5235,Z873,Z873⟩,⟨Z1845,Z5835,Z1845,Z1845⟩,(R u57 Z3033 57),(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z4742 u76 76) u107 107),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1139 7),(R Z5396 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z7131 u28 28),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3545⟩,⟨⟨(R u106 Z485 106),(R Z4887 u76 76),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R Z1338 u122 122),(R Z5514 u93 93),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2541 121),(R Z7481 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3829⟩,⟨⟨(R u7 Z716 7),(R Z5027 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),Z5645,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2832,(R Z7825 u52 52),Z2832,Z2832⟩,Z4204⟩,⟨⟨(R u84 Z906 84),(R Z5279 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1897 u53 53),Z6889,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R Z3119 u122 122),(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4512 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1007 84),Z5315,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1992 7),Z6953,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3337⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4794 u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1205 u20 20),(R Z5426 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2339,(R Z7256 u28 28),Z2339,Z2339⟩,Z3617⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R Z4943 u107 107),(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨(R u84 Z1438 84),(R Z5563 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7590 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3883⟩,⟨⟨Z780,Z5195,Z780,Z780⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5707 u127 127),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,Z2924,(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4643,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5338 u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2038,(R (R Z6999 u28 28) u52 52),Z2038,Z2038⟩,Z3424⟩,⟨⟨(R u71 Z369 71),(R (R Z4820 u76 76) u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1232,Z5449,Z1232,Z1232⟩,⟨Z2429,Z7338,Z2429,Z2429⟩,Z3691⟩,⟨⟨(R Z650 u93 93),(R Z4965 u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u31 Z1562 31),Z5590,(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨Z2694,(R (R Z7650 u28 28) u52 52),Z2694,Z2694⟩,Z4060⟩,⟨⟨(R u1 Z823 1),Z5220,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1794,(R (R Z5810 u107 107) u127 127),Z1794,Z1794⟩,(R u121 Z2962 121),(R Z4315 u93 93)⟩⟩,⟨⟨⟨Z194,Z4699,Z194,Z194⟩,⟨Z1113,(R Z5362 u127 127),Z1113,Z1113⟩,⟨(R u102 Z2072 102),Z7062,(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3500⟩,⟨⟨Z436,(R (R Z4869 u76 76) u107 107),Z436,Z436⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5493 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2488,Z7431,Z2488,Z2488⟩,Z3780⟩,⟨⟨Z689,Z4986,Z689,Z689⟩,⟨(R Z1653 u95 95),Z5627,(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R u84 Z2712 84),(R Z7751 u28 28),(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z4115⟩,⟨⟨Z884,Z5241,Z884,Z884⟩,⟨Z1850,Z5840,Z1850,Z1850⟩,(R u121 Z3059 121),(R Z4376 u93 93)⟩⟩,⟨⟨⟨Z290,(R Z4746 u76 76),Z290,Z290⟩,⟨(R u7 Z1148 7),Z5401,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,Z7175,Z2207,Z2207⟩,Z3564⟩,⟨⟨Z496,(R (R Z4902 u76 76) u127 127),Z496,Z496⟩,⟨(R u31 Z1358 31),(R Z5519 u93 93),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u121 Z2548 121),(R Z7502 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3835⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z5031,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u65 Z1698 65),(R Z5672 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2852 117),Z4227⟩,⟨⟨Z917,Z5285,Z917,Z917⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6901,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R (R Z3232 u61 61) u64 64),Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4603 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 (R u68 Z1012 68) 84),Z5322,(R u84 (R u68 Z1012 68) 84),(R u84 (R u68 Z1012 68) 84)⟩,⟨(R u71 Z2007 71),Z6968,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3375⟩,⟨⟨(R u7 Z338 7),(R (R Z4799 u76 76) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1212,Z5431,Z1212,Z1212⟩,⟨(R (R Z2346 u110 110) u125 125),Z7294,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3635⟩,⟨⟨Z609,Z4949,Z609,Z609⟩,⟨(R u126 Z1539 126),(R Z5567 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2634 u52 52),(R (R Z7595 u28 28) u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z3988 u76 76)⟩,⟨⟨Z794,Z5202,Z794,Z794⟩,⟨(R u106 Z1753 106),(R Z5794 u107 107),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R Z2928 u118 118),Z4284⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4655,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,Z5344,Z1077,Z1077⟩,⟨(R Z2052 u38 38),(R Z7020 u52 52),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3437⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),(R Z5476 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7356 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3718⟩,⟨⟨Z654,(R Z4971 u93 93),Z654,Z654⟩,⟨(R u31 Z1569 31),Z5595,(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨(R u84 Z2699 84),(R Z7691 u28 28),(R u84 Z2699 84),(R u84 Z2699 84)⟩,(R Z4068 u93 93)⟩,⟨⟨(R u65 Z845 65),(R (R Z5226 u93 93) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1816 u67 67) u107 107),Z5818,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u57 Z3019 57),Z4323⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4723,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1125 u118 118),(R Z5387 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2095 57),Z7076,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3519⟩,⟨⟨Z452,(R Z4877 u76 76),Z452,Z452⟩,⟨Z1319,Z5501,Z1319,Z1319⟩,⟨Z2500,(R Z7445 u28 28),Z2500,Z2500⟩,Z3787⟩,⟨⟨(R Z701 u110 110),Z4995,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1657 u95 95),Z5632,(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R u117 Z2764 117),(R (R Z7757 u28 28) u52 52),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4191⟩,⟨⟨(R u84 Z894 84),(R Z5246 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u68 Z1857 68),(R Z5852 u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4393 u93 93)⟩⟩,⟨⟨⟨Z294,(R Z4772 u76 76),Z294,Z294⟩,⟨(R u71 Z1167 71),(R Z5407 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2214 u44 44),(R Z7192 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3570⟩,⟨⟨Z503,Z4925,Z503,Z503⟩,⟨(R Z1390 u95 95),(R Z5526 u93 93),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2570,(R Z7523 u28 28),Z2570,Z2570⟩,Z3859⟩,⟨⟨(R u71 Z742 71),Z5036,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z5684,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u117 Z2864 117),Z4235⟩,⟨⟨(R u84 Z948 84),(R Z5291 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1954 102),Z6917,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u126 Z3304 126),Z4443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4459,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z998 84),(R Z5302 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6929,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,Z3319⟩,⟨⟨(R u71 Z322 71),(R (R Z4785 u76 76) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1186,(R Z5417 u127 127),Z1186,Z1186⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z7242,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,Z3595⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4932,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u84 Z1422 84),(R (R Z5552 u93 93) u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7554,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3864⟩,⟨⟨Z764,Z5042,Z764,Z764⟩,⟨(R Z1735 u38 38),Z5691,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4248⟩⟩,⟨⟨⟨Z35,Z4623,Z35,Z35⟩,⟨(R u84 Z1018 84),(R Z5328 u93 93),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u71 Z2018 71),(R Z6982 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3384⟩,⟨⟨(R u71 Z362 71),(R Z4807 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1221 84),Z5438,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2401,Z7308,Z2401,Z2401⟩,Z3651⟩,⟨⟨Z626,(R Z4957 u107 107),Z626,Z626⟩,⟨(R u126 Z1546 126),(R Z5574 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2647,(R Z7630 u52 52),Z2647,Z2647⟩,(R Z4020 u76 76)⟩,⟨⟨(R Z805 u76 76),(R Z5208 u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u106 Z1758 106),(R Z5800 u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u57 Z2946 57),Z4295⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4672 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5350,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z2058 102),Z7035,(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3452⟩,⟨⟨(R u65 Z421 65),(R Z4832 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z5483,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2456 46),Z7389,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3743⟩,⟨⟨(R Z673 u30 30),(R Z4977 u93 93),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u31 Z1614 31),(R Z5619 u107 107),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2704,(R Z7721 u52 52),Z2704,Z2704⟩,Z4092⟩,⟨⟨Z859,(R Z5232 u93 93),Z859,Z859⟩,⟨(R (R (R Z1842 u4 4) u44 44) u52 52),Z5825,(R (R (R Z1842 u4 4) u44 44) u52 52),(R (R (R Z1842 u4 4) u44 44) u52 52)⟩,(R u57 Z3030 57),Z4351⟩⟩,⟨⟨⟨Z247,(R Z4735 u76 76),Z247,Z247⟩,⟨(R u7 Z1132 7),Z5392,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7118 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3530⟩,⟨⟨(R u106 Z476 106),(R Z4883 u76 76),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1331,(R Z5509 u93 93),Z1331,Z1331⟩,⟨(R u57 Z2516 57),(R (R Z7451 u28 28) u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3826⟩,⟨⟨(R u7 Z710 7),(R Z5022 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1668 1),Z5640,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7767 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z4199 u93 93)⟩,⟨⟨(R u84 Z903 84),(R Z5257 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 (R u68 Z1864 68) 108),(R Z5872 u127 127),(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,(R u108 Z3114 108),(R Z4403 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4492,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1003 84),(R Z5312 u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1986 7),(R Z6936 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3326⟩,⟨⟨(R u71 Z330 71),(R Z4791 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1202,(R Z5423 u93 93),Z1202,Z1202⟩,⟨Z2310,(R Z7252 u28 28),Z2310,Z2310⟩,Z3614⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z4938 u93 93),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u84 Z1429 84),(R (R (R Z5558 u93 93) u107 107) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2602,(R Z7578 u28 28),Z2602,Z2602⟩,Z3880⟩,⟨⟨Z775,Z5054,Z775,Z775⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5701 u127 127),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,Z2912,Z4255⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4632,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1047 u53 53),(R Z5334 u93 93),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u71 Z2023 71),(R Z6994 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3390⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R (R Z4817 u76 76) u93 93) u107 107),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u84 Z1225 84),Z5446,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2407,(R Z7322 u28 28),Z2407,Z2407⟩,Z3663⟩,⟨⟨(R Z646 u93 93),Z4961,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u31 Z1556 31),(R (R Z5580 u93 93) u127 127),(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨Z2663,(R Z7646 u28 28),Z2663,Z2663⟩,(R (R Z4047 u76 76) u127 127)⟩,⟨⟨(R Z810 u76 76),Z5216,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1773,(R (R Z5806 u107 107) u127 127),Z1773,Z1773⟩,(R u121 Z2956 121),(R Z4309 u127 127)⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4688,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1104,Z5358,Z1104,Z1104⟩,⟨(R u102 Z2069 102),Z7056,(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3472⟩,⟨⟨(R u65 Z428 65),(R Z4847 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,Z5488,Z1288,Z1288⟩,⟨(R u108 Z2485 108),Z7405,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3775⟩,⟨⟨Z683,Z4983,Z683,Z683⟩,⟨Z1649,(R (R Z5624 u107 107) u127 127),Z1649,Z1649⟩,⟨Z2709,(R (R Z7746 u28 28) u52 52),Z2709,Z2709⟩,Z4100⟩,⟨⟨Z881,(R Z5238 u107 107),Z881,Z881⟩,⟨(R u108 Z1846 108),(R Z5836 u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z3034 57),(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z4743 u76 76),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u7 Z1141 7),Z5397,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z7132 u28 28),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3546⟩,⟨⟨(R u106 Z486 106),(R (R Z4888 u76 76) u127 127),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1339 u122 122),(R Z5515 u93 93),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2542 121),(R Z7488 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3830⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R Z5028 u107 107) u127 127),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u65 Z1692 65),(R Z5646 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2833,(R Z7830 u52 52),Z2833,Z2833⟩,Z4223⟩,⟨⟨Z907,(R Z5280 u107 107),Z907,Z907⟩,⟨(R u102 Z1899 102),(R Z6891 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u126 Z3203 126),(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4592 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 (R u68 Z1008 68) 84),Z5319,(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,⟨(R u7 Z1995 7),(R Z6957 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3341⟩,⟨⟨Z334,(R Z4796 u76 76),Z334,Z334⟩,⟨Z1206,(R Z5428 u93 93),Z1206,Z1206⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7276 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3619⟩,⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),Z4944,(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z571 u4 4) u28 28) u44 44)⟩,⟨(R Z1443 u76 76),(R Z5564 u93 93),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7591 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3884⟩,⟨⟨Z782,Z5196,Z782,Z782⟩,⟨(R u102 Z1750 102),(R Z5789 u107 107),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R Z2925 u118 118),Z4263⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4644,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5339 u93 93) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2047,(R Z7000 u28 28),Z2047,Z2047⟩,Z3425⟩,⟨⟨(R u71 Z370 71),(R (R Z4821 u76 76) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,Z5452,Z1235,Z1235⟩,⟨Z2431,Z7340,Z2431,Z2431⟩,Z3692⟩,⟨⟨(R Z651 u93 93),(R Z4966 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u31 Z1563 31),Z5591,(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨Z2695,(R Z7676 u52 52),Z2695,Z2695⟩,Z4064⟩,⟨⟨(R u1 Z825 1),(R Z5221 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1813 u67 67) u107 107),(R (R Z5815 u107 107) u127 127),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u121 Z2963 121),(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4703,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1116,(R Z5382 u107 107),Z1116,Z1116⟩,⟨Z2076,Z7068,Z2076,Z2076⟩,Z3501⟩,⟨⟨Z440,(R (R Z4871 u76 76) u107 107),Z440,Z440⟩,⟨(R (R Z1312 u28 28) u58 58),Z5496,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2497 108),(R Z7434 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3782⟩,⟨⟨Z692,Z4988,Z692,Z692⟩,⟨(R Z1654 u95 95),Z5629,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2713,(R (R Z7752 u28 28) u52 52),Z2713,Z2713⟩,Z4116⟩,⟨⟨(R Z885 u20 20),Z5242,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u68 Z1851 68),(R Z5842 u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R (R Z3069 u107 107) u127 127),(R (R Z4387 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z4748 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5402 u127 127),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R Z2210 u44 44),(R Z7178 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3566⟩,⟨⟨Z497,Z4922,Z497,Z497⟩,⟨Z1369,(R (R Z5520 u93 93) u127 127),Z1369,Z1369⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7510 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3841⟩,⟨⟨(R u71 Z733 71),Z5033,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1700 65),(R Z5673 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2854 117),Z4228⟩,⟨⟨(R Z938 u20 20),Z5287,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z6907 u28 28),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R u126 Z3301 126),(R Z4435 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4604 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 (R u68 Z1013 68) 84),Z5324,(R u84 (R u68 Z1013 68) 84),(R u84 (R u68 Z1013 68) 84)⟩,⟨(R u71 Z2010 71),(R Z6969 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3376⟩,⟨⟨(R u7 Z342 7),(R Z4800 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1213 84),(R Z5434 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7295,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3642⟩,⟨⟨Z620,(R Z4951 u127 127),Z620,Z620⟩,⟨(R u126 Z1541 126),(R Z5569 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2635 u52 52),(R Z7596 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z3995 u76 76) u93 93)⟩,⟨⟨Z798,Z5203,Z798,Z798⟩,⟨Z1754,(R (R Z5795 u107 107) u127 127),Z1754,Z1754⟩,(R Z2930 u118 118),Z4285⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4667,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,Z5345,Z1079,Z1079⟩,⟨(R Z2053 u38 38),Z7021,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3443⟩,⟨⟨(R u1 Z396 1),(R Z4826 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1245 57),(R Z5479 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2451 u127 127),(R Z7357 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3722⟩,⟨⟨Z657,(R Z4972 u93 93),Z657,Z657⟩,⟨(R u31 Z1571 31),Z5596,(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨Z2700,(R Z7692 u28 28),Z2700,Z2700⟩,Z4071⟩,⟨⟨(R u65 Z847 65),(R Z5227 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1817 u67 67) u107 107),Z5820,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u57 Z3020 57),Z4340⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4727 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u118 118),(R Z5388 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2097 57),(R Z7085 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3521⟩,⟨⟨Z461,(R Z4878 u76 76),Z461,Z461⟩,⟨Z1320,(R Z5502 u127 127),Z1320,Z1320⟩,⟨(R Z2504 u110 110),(R Z7446 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3789⟩,⟨⟨(R Z702 u110 110),Z4999,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1658,Z5635,Z1658,Z1658⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7760 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z4192⟩,⟨⟨Z895,Z5250,Z895,Z895⟩,⟨(R u108 (R u68 Z1859 68) 108),(R Z5856 u127 127),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4395 u93 93)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4777 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),Z5409,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z7205 u28 28),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3589⟩,⟨⟨Z514,(R Z4928 u107 107),Z514,Z514⟩,⟨Z1391,(R Z5527 u93 93),Z1391,Z1391⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7524 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3860⟩,⟨⟨(R u71 Z746 71),Z5037,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,Z5685,Z1706,Z1706⟩,(R Z2876 u127 127),Z4236⟩,⟨⟨(R u84 Z952 84),Z5292,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1957 102),Z6918,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u126 Z3305 126),Z4447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4463,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 (R u68 Z999 68) 84),Z5304,(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R Z6930 u52 52),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,Z3321⟩,⟨⟨(R u71 Z324 71),(R Z4786 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1191,(R Z5418 u93 93),Z1191,Z1191⟩,⟨Z2295,(R Z7249 u28 28),Z2295,Z2295⟩,Z3608⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z4934,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1424,(R (R Z5553 u93 93) u107 107),Z1424,Z1424⟩,⟨Z2589,(R Z7568 u28 28),Z2589,Z2589⟩,Z3866⟩,⟨⟨Z770,Z5044,Z770,Z770⟩,⟨(R u102 Z1739 102),(R Z5692 u127 127),(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R (R Z2903 u52 52) u64 64),(R Z4249 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4624,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R (R Z5331 u93 93) u107 107),Z1023,Z1023⟩,⟨(R u71 Z2019 71),Z6989,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3385⟩,⟨⟨(R u71 Z363 71),(R (R Z4812 u76 76) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,Z5440,Z1222,Z1222⟩,⟨Z2402,Z7309,Z2402,Z2402⟩,Z3656⟩,⟨⟨Z629,Z4958,Z629,Z629⟩,⟨(R Z1547 u93 93),(R Z5575 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2660,(R Z7633 u28 28),Z2660,Z2660⟩,(R Z4024 u76 76)⟩,⟨⟨(R Z806 u76 76),Z5210,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1765,(R (R Z5801 u107 107) u127 127),Z1765,Z1765⟩,(R u57 Z2947 57),Z4304⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4675,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5351 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z2059 102),(R Z7036 u52 52),(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3469⟩,⟨⟨(R u65 Z422 65),(R Z4835 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),Z5485,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2463,(R Z7390 u52 52),Z2463,Z2463⟩,Z3756⟩,⟨⟨Z679,(R (R Z4978 u93 93) u127 127),Z679,Z679⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5620 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u84 Z2705 84),(R Z7741 u28 28),(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z4093⟩,⟨⟨Z864,(R Z5233 u93 93),Z864,Z864⟩,⟨(R (R (R Z1843 u4 4) u44 44) u52 52),Z5826,(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R (R Z1843 u4 4) u44 44) u52 52)⟩,(R u57 Z3031 57),Z4363⟩⟩,⟨⟨⟨Z268,(R Z4736 u76 76),Z268,Z268⟩,⟨(R u7 Z1135 7),Z5394,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),(R Z7129 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3531⟩,⟨⟨Z483,(R Z4884 u76 76),Z483,Z483⟩,⟨(R Z1336 u122 122),(R (R Z5512 u93 93) u107 107),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2535 121),(R Z7452 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3827⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5023 u107 107),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u1 Z1672 1),Z5641,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2825,(R (R Z7768 u28 28) u52 52),Z2825,Z2825⟩,(R Z4200 u93 93)⟩,⟨⟨(R u84 Z904 84),(R Z5277 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1871,Z6885,Z1871,Z1871⟩,(R u108 Z3116 108),(R Z4411 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4496,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 (R u68 Z1004 68) 84),(R Z5313 u93 93),(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,⟨(R u7 Z1987 7),Z6940,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3328⟩,⟨⟨(R u71 Z331 71),(R Z4792 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1203 u20 20),(R Z5424 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2321 u61 61),(R Z7254 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3615⟩,⟨⟨Z547,Z4939,Z547,Z547⟩,⟨(R u84 Z1431 84),(R Z5559 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7582,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3881⟩,⟨⟨Z777,(R Z5056 u127 127),Z777,Z777⟩,⟨(R u102 Z1744 102),Z5705,(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2914,(R Z4257 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4639,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1049 u53 53),(R Z5335 u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2030,(R Z6995 u28 28),Z2030,Z2030⟩,Z3415⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z4818 u76 76) u93 93),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u84 Z1226 84),Z5447,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2409,Z7326,Z2409,Z2409⟩,Z3689⟩,⟨⟨Z647,Z4963,Z647,Z647⟩,⟨(R u31 Z1557 31),(R Z5584 u93 93),(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨Z2664,(R Z7647 u28 28),Z2664,Z2664⟩,(R (R Z4048 u76 76) u127 127)⟩,⟨⟨(R u1 Z814 1),Z5217,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R Z5808 u107 107),Z1787,Z1787⟩,(R u121 Z2957 121),(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),(R Z4689 u127 127),(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1108,Z5360,Z1108,Z1108⟩,⟨(R u102 Z2070 102),Z7057,(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3475⟩,⟨⟨(R u65 Z430 65),(R (R Z4848 u76 76) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1296,Z5491,Z1296,Z1296⟩,⟨(R u108 Z2486 108),(R Z7413 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3776⟩,⟨⟨Z684,Z4984,Z684,Z684⟩,⟨Z1651,Z5625,Z1651,Z1651⟩,⟨(R u84 Z2710 84),(R Z7747 u28 28),(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z4103⟩,⟨⟨Z882,Z5239,Z882,Z882⟩,⟨Z1847,(R Z5837 u127 127),Z1847,Z1847⟩,(R u121 Z3046 121),(R Z4373 u93 93)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z4744 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5398,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z7134 u28 28),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3550⟩,⟨⟨(R Z487 u76 76),(R (R Z4893 u76 76) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1340 u122 122),(R Z5516 u93 93),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7491 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3832⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z5029,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u65 Z1694 65),Z5650,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2843,(R Z7848 u52 52),Z2843,Z2843⟩,Z4224⟩,⟨⟨Z909,(R Z5282 u107 107),Z909,Z909⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6895,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R (R Z4419 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4595 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1009 84),Z5320,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1996 7),(R Z6961 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3372⟩,⟨⟨(R u7 Z336 7),(R Z4797 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1209 84),(R Z5429 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7281 u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3620⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),Z4945,(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨(R u31 Z1461 31),(R (R Z5565 u93 93) u127 127),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2613,(R Z7592 u28 28),Z2613,Z2613⟩,Z3885⟩,⟨⟨Z787,Z5200,Z787,Z787⟩,⟨(R u102 Z1751 102),(R Z5791 u107 107),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R Z2926 u118 118),Z4264⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4647 u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1070 u93 93),Z5340,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2049,Z7016,Z2049,Z2049⟩,Z3430⟩,⟨⟨Z387,(R (R Z4823 u76 76) u93 93),Z387,Z387⟩,⟨(R u57 Z1239 57),(R Z5453 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7347,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3696⟩,⟨⟨Z652,(R Z4967 u93 93),Z652,Z652⟩,⟨(R u31 Z1566 31),Z5592,(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨(R u84 Z2696 84),(R Z7689 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R Z4065 u93 93)⟩,⟨⟨(R u65 Z840 65),(R Z5222 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1814 u67 67),(R (R Z5816 u107 107) u127 127),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4319⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4704,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1123,(R Z5383 u107 107),Z1123,Z1123⟩,⟨Z2081,Z7070,Z2081,Z2081⟩,Z3505⟩,⟨⟨Z443,(R (R (R Z4875 u76 76) u107 107) u127 127),Z443,Z443⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5497,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2498 108),Z7438,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3783⟩,⟨⟨Z695,Z4989,Z695,Z695⟩,⟨(R Z1655 u95 95),Z5630,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u117 Z2758 117),(R Z7753 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4119 u127 127)⟩,⟨⟨(R u84 Z891 84),Z5244,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u108 Z1852 108),(R Z5846 u127 127),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z3071,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z4750 u76 76) u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1158 71),Z5405,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2212 u44 44),Z7182,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3568⟩,⟨⟨Z499,(R Z4923 u93 93),Z499,Z499⟩,⟨(R Z1388 u95 95),(R Z5524 u93 93),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7512 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3854⟩,⟨⟨(R u71 Z736 71),Z5034,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1701 65),(R (R Z5679 u107 107) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u117 Z2855 117),Z4231⟩,⟨⟨(R Z940 u20 20),Z5289,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u117 Z1911 117),Z6911,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 Z3302 126),(R Z4436 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4611 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1014 84),Z5325,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u71 Z2012 71),(R Z6972 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3378⟩,⟨⟨(R u7 Z343 7),(R Z4801 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1215 84),Z5435,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7296,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3644⟩,⟨⟨Z621,(R Z4952 u93 93),Z621,Z621⟩,⟨(R u126 Z1542 126),(R Z5570 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2637 u52 52),Z7606,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨Z799,Z5205,Z799,Z799⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5796 u107 107),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R u57 Z2939 57),Z4287⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4668,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,Z5346,Z1082,Z1082⟩,⟨(R Z2054 u38 38),Z7024,(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3445⟩,⟨⟨(R u1 Z398 1),(R (R Z4829 u76 76) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R (R Z5480 u107 107) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7359 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3735⟩,⟨⟨(R u46 Z659 46),(R Z4973 u93 93),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u31 Z1574 31),(R Z5597 u127 127),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u84 Z2701 84),(R Z7694 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R Z4088 u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z5228 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z5821,Z1818,Z1818⟩,(R u57 Z3021 57),Z4343⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4731 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u118 118),(R (R Z5389 u107 107) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2100 57),(R Z7097 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3522⟩,⟨⟨(R Z462 u42 42),(R Z4880 u76 76),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1322,Z5506,Z1322,Z1322⟩,⟨Z2507,(R Z7447 u28 28),Z2507,Z2507⟩,Z3823⟩,⟨⟨(R Z703 u110 110),Z5000,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1659,Z5636,Z1659,Z1659⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z7761 u28 28) u52 52),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z4195⟩,⟨⟨Z897,Z5251,Z897,Z897⟩,⟨(R u68 Z1860 68),(R Z5861 u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z4779 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z5411 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z7217 u28 28),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3591⟩,⟨⟨Z515,Z4929,Z515,Z515⟩,⟨(R Z1392 u95 95),(R Z5529 u93 93),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7526 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3861⟩,⟨⟨(R u71 Z749 71),Z5039,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R Z5686 u127 127),Z1712,Z1712⟩,Z2878,Z4241⟩,⟨⟨Z958,Z5293,Z958,Z958⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z6920,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,(R u126 Z3306 126),Z4448⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23559 ok23559)
