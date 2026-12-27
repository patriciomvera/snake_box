import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s21019 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035922480349102124) (lf 155653) (lf 155653)) (node (lf 12148048020) (lf 8560009908611962896406) (lf 12148048020) (lf 12148048020)) (lf 1008928926708973774) (lf 85770967646236)) (node (node (lf 14161207443) (lf 8855419040162426601526) (lf 14161207443) (lf 14161207443)) (node (lf 125907840311491) (lf 7969885243834116915238) (lf 125907840311491) (lf 125907840311491)) (lf 9076870067985174806694) (lf 1026920777309929496)) (node (node (lf 86321998758028) (lf 8412697198885266473044) (lf 86321998758028) (lf 86321998758028)) (lf 112713566560397) (lf 62129856913457) (lf 810733702887145500)) (node (node (lf 1044931881915957412) (lf 7305586267904576503816) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 135804653068487) (lf 3359035) (lf 7527091329569755938856))) (node (node (node (lf 92368641532038) (lf 7896161325630509187124) (lf 92368641532038) (lf 92368641532038)) (node (lf 450601) (lf 7674737329858134196246) (lf 450601) (lf 450601)) (lf 1013431976446263456) (lf 756690501989793816)) (node (node (lf 1237015) (lf 8043735281518988918842) (lf 1237015) (lf 1237015)) (node (lf 5436399685) (lf 8560145030894435418160) (lf 5436399685) (lf 5436399685)) (lf 7047258153) (lf 981901273039798296)) (node (node (lf 14966579351) (lf 1035944470581657684) (lf 14966579351) (lf 14966579351)) (lf 16040714439) (lf 1085498367650955440) (lf 8412634117704157593628)) (node (node (lf 128655344124075) (lf 8560081958509419560968) (lf 128655344124075) (lf 128655344124075)) (lf 5973401625) (lf 3506533) (lf 981877085797302312))) (node (node (node (lf 112161729937549) (lf 8412724202890844700724) (lf 112161729937549) (lf 112161729937549)) (node (lf 12752216218) (lf 7969786161343779700768) (lf 12752216218) (lf 12752216218)) (lf 1603336999258325028) (lf 963862685005709336)) (node (node (lf 1677893641) (lf 8043735291414593568844) (lf 1677893641) (lf 1677893641)) (node (lf 7047159889) (lf 8781541996272953114686) (lf 7047159889) (lf 7047159889)) (lf 1630363545429098570) (lf 1053962166686400536)) (node (node (lf 125905692598437) (lf 8634103167064992415834) (lf 125905692598437) (lf 125905692598437)) (lf 1080987069898653840) (lf 16577781975) (lf 8486484144393913319452)) (node (node (lf 11879702699) (lf 7969930263337716285448) (lf 11879702699) (lf 11879702699)) (lf 15034163412) (lf 3482023) (lf 8043600165833586163756))) (node (node (node (lf 3288473609) (lf 8043699250522946633782) (lf 3288473609) (lf 3288473609)) (node (lf 175926021586976) (lf 8781587015776552484896) (lf 175926021586976) (lf 175926021586976)) (lf 128108608643271) (lf 918833285130780696)) (node (node (lf 981871590655615122) (lf 1008918474770874444) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 129207314800843) (lf 8560262135479863541828) (lf 129207314800843) (lf 129207314800843)) (lf 7449927759) (lf 6715371533333206204444)) (node (node (lf 2751782921) (lf 8855491123045232099428) (lf 2751782921) (lf 2751782921)) (lf 117112149942421) (lf 3227913) (lf 6862963506918730334248)) (node (node (lf 132503030849709) (lf 8560226075896518934540) (lf 132503030849709) (lf 132503030849709)) (lf 794653) (lf 3506559) (lf 918828890037256236)))) (node (node (node (node (lf 1597575) (lf 8264961099116549947444) (lf 1597575) (lf 1597575)) (node (lf 4228309015) (lf 8781397859094644441110) (lf 4228309015) (lf 4228309015)) (lf 1004422578034032798) (lf 819754097288069172)) (node (node (lf 29139004497941) (lf 8486529194683838267446) (lf 29139004497941) (lf 29139004497941)) (node (lf 125358017388738) (lf 7231979454286396899370) (lf 125358017388738) (lf 125358017388738)) (lf 7047274597) (lf 100063611633688)) (node (node (lf 6375596059) (lf 981901275053113428) (lf 6375596059) (lf 6375596059)) (lf 936861435992506508) (lf 1657386792661942320) (lf 8264961085922410414108)) (node (node (lf 1400875) (lf 7010483398720960593928) (lf 1400875) (lf 1400875)) (lf 9076798002144061571222) (lf 3547567) (lf 8486322021404397453352))) (node (node (node (lf 106507) (lf 8486457135990288580660) (lf 106507) (lf 106507)) (node (lf 434201) (lf 8191327228716233981974) (lf 434201) (lf 434201)) (lf 7181492323) (lf 963856087935844376)) (node (node (lf 118208171532435) (lf 8855392020763685584954) (lf 118208171532435) (lf 118208171532435)) (node (lf 5973352519) (lf 8781623053369664536624) (lf 5973352519) (lf 5973352519)) (lf 8121032745) (lf 1053958868151468056)) (node (node (lf 6509830173) (lf 981902374564741206) (lf 6509830173) (lf 6509830173)) (lf 6510223437) (lf 2023635) (lf 918820093944234012)) (node (node (lf 1351104630041640972) (lf 7969849198544423469064) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 8120901717) (lf 3424615) (lf 1026913082071089192))) (node (node (node (lf 1302673) (lf 1026919679140855860) (lf 1302673) (lf 1302673)) (node (lf 516151) (lf 7674701306558673305632) (lf 516151) (lf 516151)) (lf 125909316706469) (lf 1053934678895296536)) (node (node (lf 1269787) (lf 8634031101774372962380) (lf 1269787) (lf 1269787)) (node (lf 12101532535098593296452) (lf 8560226103384309628990) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 131407411962059) (lf 1035951066443415576)) (node (node (lf 125355869667493) (lf 1035947769116541018) (lf 125355869667493) (lf 125355869667493)) (lf 14698586323) (lf 1693419988264484952) (lf 8486511165991677591580)) (node (node (lf 11745452199) (lf 7969660049559096819724) (lf 11745452199) (lf 11745452199)) (lf 122610245066907) (lf 3424633) (lf 7527109346167288709164))) (node (node (node (lf 14026940557) (lf 7896161326730020814902) (lf 14026940557) (lf 14026940557)) (node (lf 15235326147) (lf 8781695102167609573408) (lf 15235326147) (lf 15235326147)) (lf 131407277777063) (lf 1008905279020367896)) (node (node (lf 1286173) (lf 1026932873280389196) (lf 1286173) (lf 1286173)) (node (lf 1053962173398221003) (lf 8560226107782356140102) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 132507192090799) (lf 756690507358601244)) (node (node (lf 3288670217) (lf 1053968764695822438) (lf 3288670217) (lf 3288670217)) (lf 117112082825364) (lf 3162383) (lf 8633850937998068514856)) (node (node (lf 132503030800529) (lf 7969669061156398088212) (lf 132503030800529) (lf 132503030800529)) (lf 1826911) (lf 98965106622488) (lf 8412670155297269645356)))) (node (node (node (node (lf 73735) (lf 837768494790950964) (lf 73735) (lf 73735)) (node (lf 135802505322647) (lf 7969849206241004863510) (lf 135802505322647) (lf 135802505322647)) (lf 15101321433) (lf 100064618807350)) (node (node (lf 99516339626131) (lf 8855473083357955145782) (lf 99516339626131) (lf 99516339626131)) (node (lf 1630279) (lf 7969876238833885413418) (lf 1630279) (lf 1630279)) (lf 8121032807) (lf 954875276826345496)) (node (node (lf 10805829787) (lf 8855446078252865290324) (lf 10805829787) (lf 10805829787)) (lf 14027448523) (lf 132507192074449) (lf 8855256896282189807644)) (node (node (lf 102816082665643) (lf 7969714090555602108424) (lf 102816082665643) (lf 102816082665643)) (lf 1777753) (lf 3359063) (lf 7822338313941447966760))) (node (node (node (lf 42334217805837) (lf 8265105214304626065460) (lf 42334217805837) (lf 42334217805837)) (node (lf 991273) (lf 7969714100451206758426) (lf 991273) (lf 991273)) (lf 15772475619) (lf 1053928081825431576)) (node (node (lf 963857191810515078) (lf 8412697184591615311930) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 5973270537) (lf 7453367415764194721854) (lf 5973270537) (lf 5973270537)) (lf 132506789388457) (lf 1008923970718318616)) (node (node (lf 88521290514576) (lf 1026938370838528086) (lf 88521290514576) (lf 88521290514576)) (lf 132505178595533) (lf 991351) (lf 8486457122796149047324)) (node (node (lf 95119232770189) (lf 7453367386077380771848) (lf 95119232770189) (lf 95119232770189)) (lf 6510288921) (lf 3441003) (lf 1080956277599633448))) (node (node (node (lf 1433735) (lf 1080962874669400116) (lf 1433735) (lf 1433735)) (node (lf 105015844192430) (lf 7969876233336327274528) (lf 105015844192430) (lf 105015844192430)) (lf 125909249589412) (lf 819749693805658136)) (node (node (lf 102815008792731) (lf 963882478497087564) (lf 102815008792731) (lf 102815008792731)) (node (lf 113813212455107) (lf 8781623061066245931070) (lf 113813212455107) (lf 113813212455107)) (lf 130857655943338) (lf 1035953265466703896)) (node (node (lf 127005338443943) (lf 8634103170363527299168) (lf 127005338443943) (lf 127005338443943)) (lf 14430134467) (lf 210014640521278) (lf 8634103132980131954716)) (node (node (lf 16040452263) (lf 7969687071156861091852) (lf 16040452263) (lf 16040452263)) (lf 122060489179290) (lf 3187075) (lf 8412553061706957799468))) (node (node (node (lf 11879587985) (lf 8486457137089800208438) (lf 11879587985) (lf 11879587985)) (node (lf 14161633475) (lf 8560081975002093977638) (lf 14161633475) (lf 14161633475)) (lf 135805726941383) (lf 1080962874132037656)) (node (node (lf 18143888187405) (lf 1080976068808933452) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535388921869) (lf 8781650087062056714310) (lf 44535388921869) (lf 44535388921869)) (lf 131407411994799) (lf 7822194192156302082076)) (node (node (lf 92919941079177) (lf 7453115184498247565320) (lf 92919941079177) (lf 92919941079177)) (lf 103367511432038939215151126) (lf 3277083) (lf 7527082322370501181480)) (node (node (lf 1080961229026295952) (lf 8781623037976501747732) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 6376054815) (lf 119855827861528) (lf 8043744281021662281772)))) (node (node (node (node (lf 1368199) (lf 8265060178308352278580) (lf 1368199) (lf 1368199)) (node (lf 135252682399894) (lf 7305793441184017317910) (lf 135252682399894) (lf 135252682399894)) (lf 15101272273) (lf 123154362990688)) (node (node (lf 98966516703378) (lf 8412634134196832010298) (lf 98966516703378) (lf 98966516703378)) (node (lf 1035941177349128326) (lf 8560262121186212380714) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7584161893) (lf 1053954470104891416)) (node (node (lf 10671579287) (lf 8855464092651374805076) (lf 10671579287) (lf 10671579287)) (lf 13893198023) (lf 132507191877809) (lf 8486340029205837201436)) (node (node (lf 102266259734699) (lf 7305658325498614562824) (lf 102266259734699) (lf 102266259734699)) (lf 6510288983) (lf 3375461) (lf 8634031081983163662376))) (node (node (node (lf 112711552868493) (lf 8412697181293080428596) (lf 112711552868493) (lf 112711552868493)) (node (lf 1414164371814629402) (lf 8191327230915257237530) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1876069) (lf 810740295393411096)) (node (node (lf 2214797335) (lf 8634103149472806371386) (lf 2214797335) (lf 2214797335)) (node (lf 5436383241) (lf 8781532989073698357310) (lf 5436383241) (lf 5436383241)) (lf 131957033582760) (lf 1080981565829988376)) (node (node (lf 2886000675) (lf 8412724223781565628506) (lf 2886000675) (lf 2886000675)) (lf 1080987069898670284) (lf 974951) (lf 8043744272225569259548)) (node (node (lf 95119165653132) (lf 7674737322161552801800) (lf 95119165653132) (lf 95119165653132)) (lf 123159866687700) (lf 3375473) (lf 810742498980167724))) (node (node (node (lf 1695919) (lf 8855274924974350483510) (lf 1695919) (lf 1695919)) (node (lf 516145) (lf 8560181050895361425440) (lf 516145) (lf 516145)) (lf 108203214782563847118798918) (lf 1008900880973791256)) (node (node (lf 120409073885339) (lf 8855419052257054507084) (lf 120409073885339) (lf 120409073885339)) (node (lf 129206375243971) (lf 8560181070686570725444) (lf 129206375243971) (lf 129206375243971)) (lf 62129856929895) (lf 1080990361923141656)) (node (node (lf 1035923583082487942) (lf 1080987063925211232) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 8043744303020015894674) (lf 3187075) (lf 8855473069064303984668)) (node (node (lf 7583703085) (lf 7969849200743446724620) (lf 7583703085) (lf 7583703085)) (lf 745549) (lf 3383707) (lf 7822338316140471222316))) (node (node (node (lf 10134659219) (lf 8634040096878999814198) (lf 10134659219) (lf 10134659219)) (node (lf 5704884293) (lf 8781505954281794551846) (lf 5704884293) (lf 5704884293)) (lf 9076870068535266394278) (lf 954863182198259736)) (node (node (lf 88521223348365) (lf 8486466160781729382484) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535388872717) (lf 8560262142076933308496) (lf 44535388872717) (lf 44535388872717)) (lf 1080995317645164718) (lf 7822230220953321111580)) (node (node (lf 128104984289445) (lf 7969660047360073564168) (lf 128104984289445) (lf 128104984289445)) (lf 135804250415303) (lf 3375405) (lf 8486313014205142695976)) (node (node (lf 1482805) (lf 6493974572352735019030) (lf 1482805) (lf 1482805)) (lf 123710025162959) (lf 131950455947288) (lf 981879284820557868))))) (node (node (node (node (node (lf 286725) (lf 1053936878858616876) (lf 286725) (lf 286725)) (node (lf 12148048020) (lf 6272640665065582018582) (lf 12148048020) (lf 12148048020)) (lf 1008928926708973726) (lf 810740300963545128)) (node (node (lf 14161240211) (lf 981884782378696758) (lf 14161240211) (lf 14161240211)) (node (lf 125908377182403) (lf 8560226090190170095654) (lf 125908377182403) (lf 125908377182403)) (lf 1908841) (lf 1035927976698888216)) (node (node (lf 87971467526284) (lf 8486484175180238897236) (lf 87971467526284) (lf 87971467526284)) (lf 114912724033677) (lf 62129454063665) (lf 7527091322972686172188)) (node (node (lf 1044928033423917192) (lf 7674521149379438624776) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 122609976533143) (lf 3391803) (lf 7822239234749645635624))) (node (node (node (lf 9664798854) (lf 8043735278220454035508) (lf 9664798854) (lf 9664798854)) (node (lf 450585) (lf 7969885235038023893014) (lf 450585) (lf 450585)) (lf 1859683) (lf 810733698323546136)) (node (node (lf 47832447000599) (lf 8265096210403906191418) (lf 47832447000599) (lf 47832447000599)) (node (lf 5973270597) (lf 7969885249331675054128) (lf 5973270597) (lf 5973270597)) (lf 8121098345) (lf 1008922871206674456)) (node (node (lf 14966841503) (lf 8855491114249139077204) (lf 14966841503) (lf 14966841503)) (lf 16040845519) (lf 974947) (lf 8486421093999130017820)) (node (node (lf 1417261) (lf 7231979435594699227144) (lf 1417261) (lf 1417261)) (lf 66526426882073) (lf 3539301) (lf 1008898683561574440))) (node (node (node (lf 112161730035853) (lf 8486511179185817124916) (lf 112161730035853) (lf 112161730035853)) (node (lf 12550750362) (lf 8191147090228696973344) (lf 12550750362) (lf 12550750362)) (lf 1603338648727093284) (lf 1008898681950502936)) (node (node (lf 2214797321) (lf 8265096220299510841420) (lf 2214797321) (lf 2214797321)) (node (lf 5973352457) (lf 7969903271426765963326) (lf 5973352457) (lf 5973352457)) (lf 1630363545429098538) (lf 1080983764853276696)) (node (node (lf 125906229469349) (lf 8855464095949909688410) (lf 125906229469349) (lf 125906229469349)) (lf 5839167571) (lf 16577781943) (lf 8855419025868775440412)) (node (node (lf 11879702695) (lf 8560226073697495678984) (lf 11879702695) (lf 11879702695)) (lf 6376087627) (lf 3252619) (lf 8412535047308448284716))) (node (node (node (lf 9731940489) (lf 8265060179407863906358) (lf 9731940489) (lf 9731940489)) (node (lf 13356277955) (lf 8191327234213792120864) (lf 13356277955) (lf 13356277955)) (lf 128108608643239) (lf 954862082686615576)) (node (node (lf 981886983952629915) (lf 8486529206778466173004) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 129207314768067) (lf 8781695121958818873412) (lf 129207314768067) (lf 129207314768067)) (lf 7449927727) (lf 7527028272577902870556)) (node (node (lf 7046766631) (lf 1053967665184194660) (lf 7046766631) (lf 7046766631)) (lf 119311307415701) (lf 3244301) (lf 7822194198753371848744)) (node (node (lf 132503030849705) (lf 8191327223218675843084) (lf 132503030849705) (lf 132503030849705)) (lf 696397) (lf 9059893259) (lf 7896161321232462676012)))) (node (node (node (node (lf 1597587) (lf 8486322028001467220020) (lf 1597587) (lf 1597587)) (node (lf 3691307031) (lf 7231979443291280621590) (lf 3691307031) (lf 3691307031)) (lf 1843297) (lf 918833289090400308)) (node (node (lf 46731190542357) (lf 8634103147273783115830) (lf 46731190542357) (lf 46731190542357)) (node (lf 125358554259650) (lf 7969849217236121141290) (lf 125358554259650) (lf 125358554259650)) (lf 57731273498665) (lf 954865381221548056)) (node (node (lf 4228112407) (lf 8412724220483030745172) (lf 4228112407) (lf 4228112407)) (lf 114362968260748) (lf 13577312605488242360368) (lf 8412535038512355262492)) (node (node (lf 58827831877675) (lf 7231844327605877866504) (lf 58827831877675) (lf 58827831877675)) (lf 9076770979996205891734) (lf 3457353) (lf 8633895973994342301736))) (node (node (node (lf 221195) (lf 8634031088580233429044) (lf 221195) (lf 221195)) (node (lf 991285) (lf 8560262110191096102934) (lf 991285) (lf 991285)) (lf 15504023779) (lf 981870486713761816)) (node (node (lf 118209782145171) (lf 954865383637680186) (lf 118209782145171) (lf 118209782145171)) (node (lf 7047094343) (lf 8560289146082511536176) (lf 7047094343) (lf 7047094343)) (lf 132506789404901) (lf 1080980466318344216)) (node (node (lf 6509830169) (lf 1008923972329013334) (lf 6509830169) (lf 6509830169)) (lf 7583965261) (lf 1859795) (lf 8043735265026314502172)) (node (node (lf 1351106279510409228) (lf 8560145008904202862600) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 5973385241) (lf 3457383) (lf 8855473075661373751336))) (node (node (node (lf 1433745) (lf 8855473082258443518004) (lf 1433745) (lf 1433745)) (node (lf 4228341815) (lf 7969849211738563002400) (lf 4228341815) (lf 4228341815)) (lf 128108474179749) (lf 1080956277062172696)) (node (node (lf 50031738724379) (lf 8855392030659290234956) (lf 50031738724379) (lf 50031738724379)) (node (lf 12101532535097922191368) (lf 8781587032269226901566) (lf 12101532535097922191368) (lf 12101532535097922191368)) (lf 129207851638955) (lf 1053965465221333016)) (node (node (lf 125356406571173) (lf 1053962167626055770) (lf 125356406571173) (lf 125356406571173)) (lf 14295916739) (lf 7449862207) (lf 8634085118581622439964)) (node (node (lf 12819226795) (lf 7231799293808627335180) (lf 12819226795) (lf 12819226795)) (lf 122610245001371) (lf 3449251) (lf 7822257251347178405932))) (node (node (node (lf 10805715081) (lf 8043735279319965663286) (lf 10805715081) (lf 10805715081)) (node (lf 13624729795) (lf 7969849213937586257956) (lf 13624729795) (lf 13624729795)) (lf 135805324288199) (lf 1026919677798285336)) (node (node (lf 18143888236565) (lf 8634112166567665778764) (lf 18143888236565) (lf 18143888236565)) (node (lf 1053962173263995074) (lf 8191327255104513048646) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 132507192058063) (lf 6715389547731715719196)) (node (node (lf 7046832169) (lf 1080990362460094566) (lf 7046832169) (lf 7046832169)) (lf 118761551593620) (lf 3244303) (lf 774711502937882664)) (node (node (lf 797232803100295312) (lf 7969687075554907602964) (lf 797232803100295312) (lf 797232803100295312)) (lf 6510338139) (lf 100064618266648) (lf 8486457131592242069548)))) (node (node (node (node (lf 188423) (lf 7822338320538517733428) (lf 188423) (lf 188423)) (node (lf 135801968320663) (lf 8191210135125922136086) (lf 135801968320663) (lf 135801968320663)) (lf 123710025179297) (lf 1008922873824018516)) (node (node (lf 117108525670547) (lf 8855491097756464660534) (lf 117108525670547) (lf 117108525670547)) (node (lf 6912925767) (lf 8560172049193664806954) (lf 6912925767) (lf 6912925767)) (lf 66527500754985) (lf 963882476215304216)) (node (node (lf 10805829783) (lf 1008922872817385556) (lf 10805829783) (lf 10805829783)) (lf 14027448519) (lf 132507192074417) (lf 7822257242551085383708)) (node (node (lf 129204361732267) (lf 8560009900915381501960) (lf 129204361732267) (lf 129204361732267)) (lf 5973401685) (lf 3490135) (lf 918826691014000680))) (node (node (node (lf 80999653353768227677749252) (lf 8855401024664405458996) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 991257) (lf 7969849208440028119066) (lf 991257) (lf 991257)) (lf 15504007363) (lf 1080949679992307736)) (node (node (lf 963870385950048390) (lf 8486484160886587736122) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7047012361) (lf 7674728344649111994430) (lf 7047012361) (lf 7047012361)) (lf 131957033582820) (lf 1026938369496236056)) (node (node (lf 123156108132508) (lf 1035945570093285462) (lf 123156108132508) (lf 123156108132508)) (lf 132506252353741) (lf 8121147495) (lf 8634031075386093895708)) (node (node (lf 97318390243469) (lf 7674728314962298044424) (lf 97318390243469) (lf 97318390243469)) (lf 66526963769369) (lf 3457387) (lf 7896017206044386557996))) (node (node (node (lf 1695879) (lf 7822257256844736544822) (lf 1695879) (lf 1695879)) (node (lf 105015844192414) (lf 8560172043696106668064) (lf 105015844192414) (lf 105015844192414)) (lf 127558718357668) (lf 954857684640038936)) (node (node (lf 120407194837147) (lf 8265123241897275113548) (lf 120407194837147) (lf 120407194837147)) (node (lf 120410416455883) (lf 8781695118660283990078) (lf 120410416455883) (lf 120410416455883)) (lf 129207784521898) (lf 1080989262411497496)) (node (node (lf 127005875314855) (lf 1026943868396666976) (lf 127005875314855) (lf 127005875314855)) (lf 14430134419) (lf 210014103650366) (lf 8855464061865049227292)) (node (node (lf 16040583343) (lf 7969714092754625363980) (lf 16040583343) (lf 16040583343)) (lf 120410617757850) (lf 3219847) (lf 8486340038001930223660))) (node (node (node (lf 14027071633) (lf 954863184614424630) (lf 14027071633) (lf 14027071633)) (node (lf 15235375299) (lf 7453340380972290916390) (lf 15235375299) (lf 15235375299)) (lf 131407143297191) (lf 98964099989528)) (node (node (lf 88521223397525) (lf 8043744303011894837332) (lf 88521223397525) (lf 88521223397525)) (node (lf 42336231399437) (lf 8781695123058330501190) (lf 42336231399437) (lf 42336231399437)) (lf 1080995317913796814) (lf 8043555121041219354652)) (node (node (lf 128104447402149) (lf 7674476113383164837896) (lf 128104447402149) (lf 128104447402149)) (lf 119311441748167) (lf 3293467) (lf 7822230227550390878248)) (node (node (lf 1080961228892078224) (lf 6272586621870053474326) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 123710025195735) (lf 123154362794008) (lf 963864886311043116)))) (node (node (node (node (lf 1630343) (lf 8486421107193269551156) (lf 1630343) (lf 1630343)) (node (lf 135252212498582) (lf 7453367393773962166294) (lf 135252212498582) (lf 135252212498582)) (lf 123709622460577) (lf 126452897874022)) (node (node (lf 116558702747794) (lf 8486421110491804434490) (lf 116558702747794) (lf 116558702747794)) (node (lf 1035945575395639430) (lf 7231979457584931782704) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 62129454227497) (lf 1080976068271767576)) (node (node (lf 12819095707) (lf 1026937271326900308) (lf 12819095707) (lf 12819095707)) (lf 14966972619) (lf 16175145169) (lf 7822338307344378200092)) (node (node (lf 128654538801323) (lf 7674593206973476683784) (lf 128654538801323) (lf 128654538801323)) (lf 66526963769431) (lf 3391845) (lf 8855392010868080934952))) (node (node (node (lf 112711552966797) (lf 8486484157588052852788) (lf 112711552966797) (lf 112711552966797)) (node (lf 1414164371814563866) (lf 8781695098869074690074) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1603338648727339076) (lf 819747494782369816)) (node (node (lf 1677910025) (lf 1026922977675739194) (lf 1677910025) (lf 1677910025)) (node (lf 7047159877) (lf 7674737351848366751806) (lf 7047159877) (lf 7047159877)) (lf 131957033566376) (lf 117655797940248)) (node (node (lf 1351717) (lf 8634085152666482901082) (lf 1351717) (lf 1351717)) (lf 1008921229322190992) (lf 974935) (lf 963856090218020892)) (node (node (lf 96768634421388) (lf 7969885227341442498568) (lf 96768634421388) (lf 96768634421388)) (lf 123159866687700) (lf 3408241) (lf 6863008545114027376684))) (node (node (node (lf 927837191354318982) (lf 837769594302578742) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 516129) (lf 8560199065293870940192) (lf 516129) (lf 516129)) (lf 108203214782563847118798886) (lf 94566053412888)) (node (node (lf 120409073901723) (lf 981896877006602316) (lf 120409073901723) (lf 120409073901723)) (node (lf 129207314784459) (lf 8560199085085080240196) (lf 129207314784459) (lf 129207314784459)) (lf 7584211051) (lf 126451891093528)) (node (node (lf 1035927981531652230) (lf 8634112179761805312100) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 12544182333624451366932) (lf 3252619) (lf 1035913684256079900)) (node (node (lf 7583703081) (lf 8560145011103226118156) (lf 7583703081) (lf 7583703081)) (lf 745501) (lf 3408255) (lf 8043699245025388494892))) (node (node (node (lf 10403094675) (lf 8855401025763917086774) (lf 10403094675) (lf 10403094675)) (node (lf 6778626117) (lf 7305793449980110340134) (lf 6778626117) (lf 6778626117)) (lf 8781695141208057757862) (lf 963870381587218456)) (node (node (lf 720662262378037388) (lf 8855401042256591503444) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5167947789) (lf 8560289168072744091736) (lf 5167947789) (lf 5167947789)) (lf 1076488969238724782) (lf 8043591149838238384156)) (node (node (lf 128104447385737) (lf 5903633718300100444168) (lf 128104447385737) (lf 128104447385737)) (lf 119311441649815) (lf 3391789) (lf 8633886966795087544360)) (node (node (lf 3557072917) (lf 7010483406417541988374) (lf 3557072917) (lf 3557072917)) (lf 123710025162911) (lf 9060679704) (lf 1008900882584829996))))) (node (node (node (node (node (lf 286739) (lf 1080958476622889004) (lf 286739) (lf 286739)) (node (lf 1499191) (lf 7453232285785140805654) (lf 1499191) (lf 1499191)) (lf 1008928926708908190) (lf 92368037412904)) (node (node (lf 945840594210685075) (lf 8412724203990356328502) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 125908377247941) (lf 8191327237512327004198) (lf 125908377247941) (lf 125908377247941)) (lf 62129454243941) (lf 1053942375476805656)) (node (node (lf 2080595991) (lf 8634058127770183745620) (lf 2080595991) (lf 2080595991)) (lf 114362968260804) (lf 1657386792662138960) (lf 7822239228152575868956)) (node (node (lf 1044931881915957384) (lf 7969669054559328321544) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 9076798002144061571270) (lf 3473723) (lf 8043600163634562908200))) (node (node (node (lf 92368641532038) (lf 8265096207105371308084) (lf 92368641532038) (lf 92368641532038)) (node (lf 991287) (lf 7674755344256643710998) (lf 991287) (lf 991287)) (lf 6913040483) (lf 819740897712504856)) (node (node (lf 84022336846697872777953286) (lf 8412670162993851039802) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7047012421) (lf 8191327243009885143088) (lf 7047012421) (lf 7047012421)) (lf 66528037642281) (lf 1026937269984591896)) (node (node (lf 1318945) (lf 1053958869091172436) (lf 1318945) (lf 1318945)) (lf 8781650092566125297862) (lf 811091) (lf 8633995046589074866204)) (node (node (lf 26941055131661) (lf 7305766411889671651336) (lf 26941055131661) (lf 26941055131661)) (lf 6510288981) (lf 3359079) (lf 8486529186987256873000))) (node (node (node (lf 81605370723245044590002182) (lf 8634085131775761973300) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1564735) (lf 8781442900588476366880) (lf 1564735) (lf 1564735)) (lf 128108474425541) (lf 1026913080728420376)) (node (node (lf 5972959257) (lf 8412670172889455689804) (lf 5972959257) (lf 5972959257)) (node (lf 7047094281) (lf 8560199081786545356862) (lf 7047094281) (lf 7047094281)) (lf 1630363545428901930) (lf 119854821228568)) (node (node (lf 125906229502117) (lf 1026940569861783642) (lf 125906229502117) (lf 125906229502117)) (lf 6107619411) (lf 16577650871) (lf 981870488727535644)) (node (node (lf 12819243183) (lf 8191327221019652587528) (lf 12819243183) (lf 12819243183)) (lf 6376087579) (lf 3375481) (lf 8633895976193365557292))) (node (node (node (lf 10805715085) (lf 8412634131997808754742) (lf 10805715085) (lf 10805715085)) (node (lf 13624713411) (lf 8560262115688654241824) (lf 13624713411) (lf 13624713411)) (lf 135805726957799) (lf 963869282075574296)) (node (node (lf 981886983818403986) (lf 8634103159368411021388) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 981897982156300482) (lf 8560199086184591867974) (lf 981897982156300482) (lf 981897982156300482)) (lf 132507192090855) (lf 7822176177757792567324)) (node (node (lf 3288670245) (lf 1080989262948466788) (lf 3288670245) (lf 3288670245)) (lf 118761551708356) (lf 3260685) (lf 8264916056523206393896)) (node (node (lf 97318390276241) (lf 8560262104693537964044) (lf 97318390276241) (lf 97318390276241)) (lf 696349) (lf 92368036757528) (lf 8043735273822407524396)))) (node (node (node (node (lf 13020315782) (lf 8855256909476329340980) (lf 13020315782) (lf 13020315782)) (node (lf 105015642742935) (lf 7453340372176197894166) (lf 105015642742935) (lf 105015642742935)) (lf 53332689952801) (lf 1008905281637974068)) (node (node (lf 46732801155093) (lf 8855464076158700388406) (lf 46732801155093) (lf 46732801155093)) (node (lf 1026937276964839618) (lf 8560145027595900534826) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 66528037642343) (lf 963872580610506776)) (node (node (lf 6375596055) (lf 8486511196778003169364) (lf 6375596055) (lf 6375596055)) (lf 112713499443340) (lf 1657386792259289136) (lf 8486322014807327686684)) (node (node (lf 90067113590792198824411146) (lf 7305631303900850290696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 9076798002144061472918) (lf 3391829) (lf 8855256902879259574312))) (node (node (node (lf 352267) (lf 954862085102796852) (lf 352267) (lf 352267)) (node (lf 8120606745) (lf 8560289131788860375062) (lf 8120606745) (lf 8120606745)) (lf 15772459235) (lf 1026906483658555416)) (node (node (lf 118209782210711) (lf 8486466146488078221370) (lf 118209782210711) (lf 118209782210711)) (node (lf 5436399625) (lf 8781695110963702595632) (lf 5436399625) (lf 5436399625)) (lf 128108608659625) (lf 116556286296088)) (node (node (lf 123705863954589) (lf 8634103164865969160278) (lf 123705863954589) (lf 123705863954589)) (lf 7584096337) (lf 16510632146) (lf 8265096193911231774748)) (node (node (lf 97318390292645) (lf 8781505937789120135176) (lf 97318390292645) (lf 97318390292645)) (lf 66526426865689) (lf 3359083) (lf 1035920281325846568))) (node (node (node (lf 1695889) (lf 1035926878395613236) (lf 1695889) (lf 1695889)) (node (lf 105015911309487) (lf 8191210140623480274976) (lf 105015911309487) (lf 105015911309487)) (lf 127558718603460) (lf 92367030124568)) (node (node (lf 85231410240267290920763402) (lf 954875279242330188) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1663051) (lf 8191327250706466537534) (lf 1663051) (lf 1663051)) (lf 130857656139978) (lf 1080987063388209176)) (node (node (lf 1368103) (lf 1080983765390327898) (lf 1368103) (lf 1368103)) (lf 14295916691) (lf 210014640652382) (lf 1008892086491807772)) (node (node (lf 16040452267) (lf 7453160222693544607756) (lf 16040452267) (lf 16040452267)) (lf 122060489244874) (lf 3473785) (lf 7896044227642150830124))) (node (node (node (lf 11879456905) (lf 8265096208204882935862) (lf 11879456905) (lf 11879456905)) (node (lf 14161600707) (lf 8781623046772594769956) (lf 14161600707) (lf 14161600707)) (lf 131407143526599) (lf 1035926877187244056)) (node (node (lf 18143888236557) (lf 1035940072535146572) (lf 18143888236557) (lf 18143888236557)) (node (lf 1053962173398212802) (lf 8560262136579375169606) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 132507192058031) (lf 6862963500321660567580)) (node (node (lf 7046766601) (lf 1080992561483350122) (lf 7046766601) (lf 7046766601)) (lf 52232641372183) (lf 3162391) (lf 6715425583125804515368)) (node (node (lf 1080961229026328744) (lf 7969714097152671875092) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 6510338135) (lf 116557292929048) (lf 8855392013067104190508)))) (node (node (node (node (lf 1122439) (lf 7896125296833490157620) (lf 1122439) (lf 1122439)) (node (lf 104465886920854) (lf 8560145016600784257046) (lf 104465886920854) (lf 104465886920854)) (lf 15101321425) (lf 117656804851798)) (node (node (lf 117110136283283) (lf 1053942376416755766) (lf 117110136283283) (lf 117110136283283)) (node (lf 127008023044291) (lf 8560181056392919564330) (lf 127008023044291) (lf 127008023044291)) (lf 7047274537) (lf 1008918473160097816)) (node (node (lf 12819112095) (lf 8486529211176512684116) (lf 12819112095) (lf 12819112095)) (lf 14966989007) (lf 16175194321) (lf 8043618171436002656284)) (node (node (lf 129205167038635) (lf 6494001586253917896712) (lf 129205167038635) (lf 129205167038635)) (lf 66526426882133) (lf 3318163) (lf 8265096200508301541416))) (node (node (node (lf 95118293082253) (lf 963869284357554228) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638576050203) (lf 8191210137324945391642) (lf 34638576050203) (lf 34638576050203)) (lf 15772442819) (lf 85769960259608)) (node (node (lf 963870386419851398) (lf 981886981401952314) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 5973352517) (lf 7969876249829001691198) (lf 5973352517) (lf 5973352517)) (lf 1080992019110461608) (lf 1035945568885194776)) (node (node (lf 123156108132496) (lf 1053959968602800214) (lf 123156108132496) (lf 123156108132496)) (lf 123709085556881) (lf 8121147479) (lf 8855392004271011168284)) (node (node (lf 96768634470564) (lf 7969876220142187741192) (lf 96768634470564) (lf 96768634470564)) (lf 8120901657) (lf 3539307) (lf 8486313016404165951532))) (node (node (node (lf 1433759) (lf 8412553067204515938358) (lf 1433759) (lf 1433759)) (node (lf 105015844126878) (lf 7674737335355692335136) (lf 105015844126878) (lf 105015844126878)) (lf 61029808365607) (lf 963864884028997656)) (node (node (lf 102814874558611) (lf 8412697194487219961932) (lf 102814874558611) (lf 102814874558611)) (node (lf 129206509478091) (lf 7674737355146901635140) (lf 129206509478091) (lf 129206509478091)) (lf 1071985919098699946) (lf 125352379449368)) (node (node (lf 127005875364007) (lf 1035951067651424352) (lf 127005875364007) (lf 127005875364007)) (lf 14698569923) (lf 1974497) (lf 1026906485001322524)) (node (node (lf 1450033) (lf 8560009903114404757516) (lf 1450033) (lf 1450033)) (lf 794715) (lf 3416479) (lf 8633913990591875072044))) (node (node (node (lf 14027202705) (lf 8412679167994082541622) (lf 14027202705) (lf 14027202705)) (node (lf 8338874188302428700867) (lf 7969849215037097885734) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135805189808295) (lf 837769590141796376)) (node (node (lf 88521223397517) (lf 8265105231896812109908) (lf 88521223397517) (lf 88521223397517)) (node (lf 5167996941) (lf 7969930299621600002122) (lf 5167996941) (lf 5167996941)) (lf 1080995317913796782) (lf 6715425576528734748700)) (node (node (lf 97318121824393) (lf 5534689829625983565832) (lf 97318121824393) (lf 97318121824393)) (lf 122610110881991) (lf 3195179) (lf 7896017203845363302440)) (node (node (lf 3959857203) (lf 7010456384819777716246) (lf 3959857203) (lf 3959857203)) (lf 123710025195727) (lf 125353386082328) (lf 8265123224305089069100)))) (node (node (node (node (lf 1122313) (lf 8633995059783214399540) (lf 1122313) (lf 1122313)) (node (lf 1107989974220062870) (lf 7674728322658879438870) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15101272225) (lf 128651921129578)) (node (node (lf 116560313360530) (lf 8633995063081749282874) (lf 116560313360530) (lf 116560313360530)) (node (lf 1035945575865442438) (lf 7969849220534656024624) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 8121032805) (lf 112158239719448)) (node (node (lf 14966579355) (lf 8634112170965712289876) (lf 14966579355) (lf 14966579355)) (lf 16040714443) (lf 16175145137) (lf 7896125283639350624284)) (node (node (lf 1053944579064430763) (lf 8560036922513145774088) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 53332287348761) (lf 3424613) (lf 954855488033030184))) (node (node (node (lf 94568470151309) (lf 8634058110177997701172) (lf 94568470151309) (lf 94568470151309)) (node (lf 105015911211163) (lf 7305703374689027883040) (lf 105015911211163) (lf 105015911211163)) (lf 1603338648727339044) (lf 918826688060915736)) (node (node (lf 5972893719) (lf 1035930176930496570) (lf 5972893719) (lf 5972893719)) (node (lf 5973254153) (lf 7969885257028256448574) (lf 5973254153) (lf 5973254153)) (lf 1925227) (lf 1008926169741606936)) (node (node (lf 55528894341157) (lf 1008926171352268890) (lf 55528894341157) (lf 55528894341157)) (lf 1080978823360118928) (lf 974903) (lf 8265123215508996046876)) (node (node (lf 3288719403) (lf 8560181037701221892104) (lf 3288719403) (lf 3288719403)) (lf 14564376788) (lf 3441009) (lf 7822239236948668891180))) (node (node (node (lf 1140957193) (lf 7822338321638029361206) (lf 1140957193) (lf 1140957193)) (node (lf 4228259873) (lf 7969930276531855818784) (lf 4228259873) (lf 4228259873)) (lf 108203214755541699262988326) (lf 819754091852234776)) (node (node (lf 120409073868947) (lf 8412724216084984234060) (lf 120409073868947) (lf 120409073868947)) (node (lf 120410416439491) (lf 7969930296323065118788) (lf 120410416439491) (lf 120410416439491)) (lf 7584211047) (lf 128650914381848)) (node (node (lf 1384489) (lf 8855473108646722584676) (lf 1384489) (lf 1384489)) (lf 119311307530437) (lf 3482023) (lf 1053928082765594652)) (node (node (lf 91882494582086001678942224) (lf 7969903243938975268876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 794709) (lf 3441023) (lf 8412634126500250615852))) (node (node (node (lf 14161191059) (lf 8412697182392592056374) (lf 14161191059) (lf 14161191059)) (node (lf 6778691653) (lf 7674728331454972461094) (lf 6778691653) (lf 6778691653)) (lf 9076843046387410583718) (lf 981884780365135896)) (node (node (lf 87971467575444) (lf 963886876543598676) (lf 87971467575444) (lf 87971467575444)) (node (lf 114912724082885) (lf 8781695132953935151192) (lf 114912724082885) (lf 114912724082885)) (lf 1974385) (lf 8264952078723155656732)) (node (node (lf 128104984289417) (lf 7010438362724686807048) (lf 128104984289417) (lf 128104984289417)) (lf 122609976631447) (lf 3522861) (lf 8855247895680004816936)) (node (node (lf 1482916) (lf 7305631311597431685142) (lf 1482916) (lf 1482916)) (lf 122610245099727) (lf 810733703893778460) (lf 1026915281094344748))))) (node (node (node (node (node (lf 1204359) (lf 7822239241346715402292) (lf 1204359) (lf 1204359)) (node (lf 4228309031) (lf 7969741119849947774998) (lf 4228309031) (lf 4228309031)) (lf 1008928926440472734) (lf 94567060668460)) (node (node (lf 1220629) (lf 1008906380142968886) (lf 1220629) (lf 1220629)) (node (lf 116561924366530) (lf 8560262118987189125158) (lf 116561924366530) (lf 116561924366530)) (lf 66527500755045) (lf 1080963973643681816)) (node (node (lf 4228112411) (lf 8855419056655101018196) (lf 4228112411) (lf 4228112411)) (lf 936861435992506508) (lf 1657386792662138928) (lf 8043600157037493141532)) (node (node (lf 1044931881915941000) (lf 8559964864919107715080) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 8191327264458147414166) (lf 3522881) (lf 8264961092519480180776))) (node (node (node (lf 11275411590) (lf 8412670159695316156468) (lf 11275411590) (lf 11275411590)) (node (lf 434217) (lf 8560226081394077073430) (lf 434217) (lf 434217)) (lf 7181475939) (lf 954848888546885656)) (node (node (lf 100615985488019) (lf 8486457139288823463994) (lf 100615985488019) (lf 100615985488019)) (node (lf 4765294601) (lf 8560262124484747264048) (lf 4765294601) (lf 4765294601)) (lf 7584161833) (lf 1035944469373550616)) (node (node (lf 2214830105) (lf 1080980466855444564) (lf 2214830105) (lf 2214830105)) (lf 1712209) (lf 2023651) (lf 8855355975473992138780)) (node (node (lf 1351106279510458404) (lf 7674701293364533772296) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 66526963769429) (lf 3408231) (lf 8855464068462118993960))) (node (node (node (lf 1187975) (lf 1008905280631341108) (lf 1187975) (lf 1187975)) (node (lf 516155) (lf 7231979448788838760480) (lf 516155) (lf 516155)) (lf 128108474425509) (lf 1035920280117379096)) (node (node (lf 5972893705) (lf 8486457149184428113996) (lf 5972893705) (lf 5972893705)) (node (lf 7047159817) (lf 7969930293024530235454) (lf 7047159817) (lf 7047159817)) (lf 1630361895557480490) (lf 1026943867054456856)) (node (node (lf 98967590600869) (lf 8634112174264247173210) (lf 98967590600869) (lf 98967590600869)) (lf 14430150867) (lf 135805122822326) (lf 8412724189696705167388)) (node (node (lf 16040468655) (lf 8560262102494514708488) (lf 16040468655) (lf 16040468655)) (lf 6107521051) (lf 3408249) (lf 819749698234925100))) (node (node (node (lf 11879456909) (lf 918834387595395126) (lf 11879456909) (lf 11879456909)) (node (lf 14161584323) (lf 8560289137286418513952) (lf 14161584323) (lf 14161584323)) (lf 131407277777095) (lf 981883680853491736)) (node (node (lf 981886983952621714) (lf 8855464088253328293964) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1053955576194228418) (lf 7969930297422576746566) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 132507192090831) (lf 8264898035527627112476)) (node (node (lf 2751766537) (lf 8855491124144743727206) (lf 2751766537) (lf 2751766537)) (lf 118761551708308) (lf 3293453) (lf 8486276985408123666472)) (node (node (lf 132503030833321) (lf 5903633724897170210836) (lf 132503030833321) (lf 132503030833321)) (lf 630813) (lf 94567060045848) (lf 8265096202707324796972)))) (node (node (node (node (lf 872488965) (lf 819754096281436212) (lf 872488965) (lf 872488965)) (node (lf 135802505322663) (lf 7674701301061115166742) (lf 135802505322663) (lf 135802505322663)) (lf 123710025179345) (lf 98965107179572)) (node (node (lf 46732801187861) (lf 8634112154473037873206) (lf 46732801187861) (lf 46732801187861)) (node (lf 125358554316997) (lf 8781505956480817807402) (lf 125358554316997) (lf 125358554316997)) (lf 7584161895) (lf 102262634922008)) (node (node (lf 6375858207) (lf 8634085149367948017748) (lf 6375858207) (lf 6375858207)) (lf 114362968211596) (lf 16175194345) (lf 8633895967397272535068)) (node (node (lf 90068884478223274941366282) (lf 7674566185375712411656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 9076798001593970114710) (lf 3490133) (lf 819747499211669544))) (node (node (node (lf 1155085) (lf 8043744285419708792884) (lf 1155085) (lf 1155085)) (node (lf 335897) (lf 8781695096670051434518) (lf 335897) (lf 335897)) (lf 15369789635) (lf 1035913683047514136)) (node (node (lf 819742003734659206) (lf 8265123232001670463546) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7047159879) (lf 7305793463174249873470) (lf 7047159879) (lf 7047159879)) (lf 132506789404841) (lf 981902372551442456)) (node (node (lf 123705863938193) (lf 8855464093750886432854) (lf 123705863938193) (lf 123705863938193)) (lf 123709085573325) (lf 2023543) (lf 8412670146501176623132)) (node (node (lf 97318390292621) (lf 7305793433487435923464) (lf 97318390292621) (lf 97318390292621)) (lf 8120967257) (lf 3391851) (lf 1053934679835361320))) (node (node (node (lf 1302663) (lf 1053941276905127988) (lf 1302663) (lf 1302663)) (node (lf 105015911309471) (lf 8560145022098342395936) (lf 105015911309471) (lf 105015911309471)) (lf 127558718603428) (lf 810742494416699416)) (node (node (lf 87421711769747) (lf 8043744298613848326220) (lf 87421711769747) (lf 87421711769747)) (node (lf 58829979623499) (lf 8560262132181328658494) (lf 58829979623499) (lf 58829979623499)) (lf 130857656139946) (lf 123153356161048)) (node (node (lf 100617059377319) (lf 8486529217773582450784) (lf 100617059377319) (lf 100617059377319)) (lf 14698602707) (lf 210014640652350) (lf 8486529180390187106332)) (node (node (lf 12819226791) (lf 7674521151578461880332) (lf 12819226791) (lf 12819226791)) (lf 122060489244826) (lf 3539321) (lf 8264979109117012951084))) (node (node (node (lf 14026940553) (lf 8412670160794827784246) (lf 14026940553) (lf 14026940553)) (node (lf 15235342531) (lf 7010528451209908797478) (lf 15235342531) (lf 15235342531)) (lf 127008828350631) (lf 1053941275965161496)) (node (node (lf 15944730714125) (lf 1053954471044661324) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535388921925) (lf 8781623065464292442182) (lf 44535388921925) (lf 44535388921925)) (lf 131407411994831) (lf 7527046286976412385308)) (node (node (lf 97318121824421) (lf 7231754255613330292744) (lf 97318121824421) (lf 97318121824421)) (lf 103367511432038939215151174) (lf 3227927) (lf 6862999535715749363752)) (node (node (lf 1080961229026328720) (lf 8191327227616722354196) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 6376087639) (lf 117656804573208) (lf 954857687056285740)))) (node (node (node (node (lf 1237127) (lf 8043699249423435006004) (lf 1237127) (lf 1237127)) (node (lf 135252682399910) (lf 8781505945485701529622) (lf 135252682399910) (lf 135252682399910)) (lf 123710025113761) (lf 119855828107354)) (node (node (lf 117110136348821) (lf 1080963974181027894) (lf 117110136348821) (lf 117110136348821)) (node (lf 963883583311200390) (lf 8191327239711350259754) (lf 963883583311200390) (lf 963883583311200390)) (lf 66528037642341) (lf 1026932871938015256)) (node (node (lf 14966595743) (lf 8634103163766457532500) (lf 14966595743) (lf 14966595743)) (lf 16040730831) (lf 16175194289) (lf 8264979100320919928860)) (node (node (lf 129205167055019) (lf 7231871349203642138632) (lf 129205167055019) (lf 129205167055019)) (lf 48934106603545) (lf 3514795) (lf 8486457129393218813992))) (node (node (node (lf 112710479126669) (lf 8265123228703135580212) (lf 112710479126669) (lf 112710479126669)) (node (lf 1414164371814629418) (lf 8560145018799807512602) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1053968771944571074) (lf 774711497837576216)) (node (node (lf 1677910037) (lf 8486529196882861523002) (lf 1677910037) (lf 1677910037)) (node (lf 7047094341) (lf 8560172060188781084734) (lf 7047094341) (lf 7047094341)) (lf 128108541542568) (lf 1053959967663112216)) (node (node (lf 123156108116112) (lf 1080981566367072342) (lf 123156108116112) (lf 123156108116112)) (lf 132505178579089) (lf 8121147447) (lf 954848890963263516)) (node (node (lf 96768634470540) (lf 8560172030501967134728) (lf 96768634470540) (lf 96768634470540)) (lf 123709622509781) (lf 3285391) (lf 8633886968994110799916))) (node (node (node (lf 1695903) (lf 8486340043499488362550) (lf 1695903) (lf 1695903)) (node (lf 105015575691422) (lf 7969885240535582031904) (lf 105015575691422) (lf 105015575691422)) (lf 61029808136231) (lf 981879282806915096)) (node (node (lf 120407060603027) (lf 8486484170782192386124) (lf 120407060603027) (lf 120407060603027)) (node (lf 120410282221763) (lf 7969885260326791331908) (lf 120410282221763) (lf 120410282221763)) (lf 1957999) (lf 1053968763756265496)) (node (node (lf 819750800968704134) (lf 1053965466160939104) (lf 819750800968704134) (lf 819750800968704134)) (lf 14698569875) (lf 1966304) (lf 8634112140179386712092)) (node (node (lf 3288703017) (lf 7231979437793722482700) (lf 3288703017) (lf 3288703017)) (lf 745557) (lf 3359103) (lf 837764096744439852))) (node (node (node (lf 1812127763) (lf 8486466144289054965814) (lf 1812127763) (lf 1812127763)) (node (lf 1613893) (lf 8560145025396877279270) (lf 1613893) (lf 1613893)) (lf 9076870068535266394310) (lf 918834384642424856)) (node (node (lf 86322065875085) (lf 8412679184486756958292) (lf 86322065875085) (lf 86322065875085)) (node (lf 5436448837) (lf 8191327260602071187536) (lf 5436448837) (lf 5436448837)) (lf 1080995317913600174) (lf 7527082315773431414812)) (node (node (lf 97318121808009) (lf 5903624711100845686792) (lf 97318121808009) (lf 97318121808009)) (lf 135804653084887) (lf 3309867) (lf 8264952085320225423400)) (node (node (lf 3959873587) (lf 8191048005539336503318) (lf 3959873587) (lf 3959873587)) (lf 123710025195679) (lf 126452897726488) (lf 8412697176895033917484)))) (node (node (node (node (lf 79790579942186610048679940) (lf 918833288083767348) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 450613) (lf 7969876227838769135638) (lf 450613) (lf 450613)) (lf 15101206689) (lf 131950456012912)) (node (node (lf 116560313417877) (lf 918836586618650682) (lf 116560313417877) (lf 116560313417877)) (node (lf 8486466157489704943750) (lf 8191210149419573297200) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 66527500738601) (lf 963886874261880856)) (node (node (lf 12819095703) (lf 8855473099850629562452) (lf 12819095703) (lf 12819095703)) (lf 14966972615) (lf 16174948529) (lf 8265060165114212745244)) (node (node (lf 128655344107691) (lf 7969786148149640167432) (lf 128655344107691) (lf 128655344107691)) (lf 8120901719) (lf 3457381) (lf 8265123222106065813544))) (node (node (node (lf 112160656195725) (lf 981883682867068980) (lf 112160656195725) (lf 112160656195725)) (node (lf 12752216234) (lf 7674638256163890004000) (lf 12752216234) (lf 12752216234)) (lf 13134550210374361710628) (lf 954855485616750616)) (node (node (lf 2214797333) (lf 1080966173204283450) (lf 2214797333) (lf 2214797333)) (node (lf 7046995977) (lf 8560181067388035842110) (lf 7046995977) (lf 7046995977)) (lf 61030076604459) (lf 1026940568519524376)) (node (node (lf 99517413531813) (lf 8486529214475047567450) (lf 99517413531813) (lf 99517413531813)) (lf 1080987069898670224) (lf 7986798679) (lf 8412697168098940895260)) (node (node (lf 4228259887) (lf 7674755336560062316552) (lf 4228259887) (lf 4228259887)) (lf 15034163414) (lf 3457393) (lf 7896026213243641315372))) (node (node (node (lf 3288473613) (lf 7896125297933001785398) (lf 3288473613) (lf 3288473613)) (node (lf 401441) (lf 8560226086891635212320) (lf 401441) (lf 401441)) (lf 108203214782563847118569510) (lf 837768490630152216)) (node (node (lf 837756402579759250) (lf 8634085144969901506636) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 129206509461699) (lf 8560226106682844512324) (lf 129206509461699) (lf 129206509461699)) (lf 7449960551) (lf 131949449314328)) (node (node (lf 3288670247) (lf 1035953266674679908) (lf 3288670247) (lf 3288670247)) (lf 119311307530389) (lf 3178761) (lf 1080949680529866780)) (node (node (lf 97318524526761) (lf 7969930265536739541004) (lf 97318524526761) (lf 97318524526761)) (lf 794701) (lf 3473791) (lf 8486421102795223040044))) (node (node (node (lf 10403111059) (lf 8486484158687564480566) (lf 10403111059) (lf 10403111059)) (node (lf 117111747289283) (lf 7674737338654227218470) (lf 117111747289283) (lf 117111747289283)) (lf 9076870068535266164902) (lf 1008906378532012056)) (node (node (lf 87971467575436) (lf 8265123246295321624660) (lf 87971467575436) (lf 87971467575436)) (lf 114912724082829) (lf 62129856913489) (lf 8486313007608072929308)) (node (node (lf 792726454291169416) (lf 7231799291609604079624) (lf 792726454291169416) (lf 792726454291169416)) (lf 118211661586583) (lf 3211569) (lf 810740299956912168)) (node (node (lf 1482900) (lf 7969714098252183502870) (lf 1482900) (lf 1482900)) (lf 122610245099679) (lf 954848891969896476) (lf 8634112148975479734316))))))
set_option maxRecDepth 524288 in
private def p21019 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x300e1db8bb09803109c21e4a338906113a4ecc34907a516162d6858493a728cc52580ed13b103be07789d297ff07240ac4bfd8a4614941b74bfb82e605625aec5390a9d29c6190829c934307040d6819882c3002c5f68b090135057e0af89a102c229c24cec06b16b9057e0b5815f02d226725fcc56b0b892fde2488afd150e115c576438186a20e04137852c8baf005c2eb4bf5869e29ca5a3c3b7068e2d1a220c42708812fce2838bf18aba17322ebc01b0719159e0d280330ace175a239c47302b5157e2af803297df072c02d4bed88662fae2a1852c97d3013402584f697cf0c7c14e4bd186322f425f2c4c303e709140c4823e83db07cc02581ec97c700ec0814a078412281a5f0c42508792f7e22d80770b312f761a783ce97b701ec06f4bd989b6153a5ebc52b08992f560e5825697a70d241b24bd184d60a625e7c43b0b1216c25e6c03b03752f2e09d81fc979316d42be8b00978f01a40204bc586022f0e132828697830d241b34bbf85b62e5a5dec0d904852eee1a48368977300ec06c8100976f15141c74bb58a8a08625d9c52b089a099c1434bb1868e0d9a5d7c14304012eb61ab835500192eae06c8ba985b60f4a5d3c28508a12e960a281fc898b136c2624ba3885a13325d0c0d904812e7e123823a973b0b6c1e64a7381b20f3a51ac1cb04a9284e09f81fc941b10bc0064a0586920f324fbc12f025a016a4fac195099d1636216844e821f065411f410d812e080a085c58d0b6104265068a05041629ca083c427098d041608381050211041e08389f5021a28d2083c10b020e043c4fb41098212041c5094b9b88621332506ca0514190ff61fe834f07992e6608c807f01bd052e296800d085e052a5cbc34f07e60f325cac07b022203cc06f40e381be038c04183cc88db11b4238852c972704540984b9184de09b42964b8f963e0a1a5c6c31305312e2e1a383649713045412a4b8786420a625c2c017023e016a5c1c121015d2e06216844c96ff016419d4b2582462c925bec1fd013d2dee27c84f70862134a5bcc4e700b52dde036802296bf2c7c1454b3186461702108c2110a592c960e98b24965f0c5420345d9863e0a5a2eac3130675172e13182868b83074c27c45b3812200320eec11f0ba1063e0de81dd031d16a60ff814a8adb01a41818040802700442b680128b3b074c12b407380e60cea1c3c0b100c3151410b4029805201820c6c387071100b6016818c819b120c598401f85862cba008c011003d00ae01580cc831f00b40c74033805200ca2cbc5cb0b5116262e5859c8af717542bd45878b12161a2bec5890af9163e2cb858e8b5b17042d945ab8b8216aa2c5c5c10b15167e2e0859e8b4b17642d640778bb21692009c07700262d7a5bac06316b9055e00c815682b700640ad41598032056214cc01b053102be00b80ae816b005c05a40b3802e02ca058c01701610a6e00d829a853b006c14e429780360a5a594c26b16512c0e00c8b0296e7018c0114b718226174600b85d096df10d40064b6d885a134a14fc01b053d2dae202840716d30d3c1e94b6780e60cf2502c207041228123f8c3ed0fe12d96005828c96c7047444ec075062a016a44dc89d09be226a5b0c0190386016a3b4c33700b5165625f87688aef16542bb45638362051a2afc55f0ac5063611a818c8b2700642c945e1838a09522ebc02d0319174e08881028b93176c2c1c5d50b05170e0e782548acf15dc2ca85668b6f019c0d9803c8043012402780208b27070c0ab458d8b9617222c0c5930b2e17822bfc5d50b1915d608f821a8adf14ec1f685508ad717642eb8b4a8ad3018c01e4561809200f22afc5c30ac1156e2ec858083bb15d42bf81dc8ab32c2c2cc40a5880a0e12030c013001e017405d85b6808b004c0308169017601142b4856b0ab2156c2af856f003e0004052457f8ba615fa5abc31100b51ed626f87b48b6f007c0228b570abd15c62db857096bf04140524023802a008a5aec0150041174603c80ae8adb15b42e8855e96b7073c10d4b598bb616be2ea85ae96af17442b44027802a009a5aac019039e05622dfc5df0a0e15762ae85be96a714c42a78b51961a15225a7c3270609094e0a181fc84a3094c02a8250969b14cc2488548969714c42a84b498246095402c8406968f025c1b34b4587320a4c57745918bb216425a1c00b086d2d060e58198967f07240cd4b3d850a0c1259dc2db06090d062a685050bae17642dc4339867201341a04b3980160a1a59bc24104862cd60e5819a96670c6413582ec94bb01e404c4a5594aa295c1558a5c94ab0b041578a5496632cc44e082ab13752cc659789c3055e26e225dc55509752cbe16082a913792cb600a806b00452cae029800c870f15041c3801b06320a62594c01b06320a5a593c31b05d92c96191805a964701f41ac4b218a4e14ac1c44b1f84ce09a4296413780f2026a099c137009204ca012c01500da05dc0124b1d838e13e21c6c38d0a520e1a58dc14308a52c561328b1496330c4c201c01b04c60a62200c40300ae100258bc01500de008a58ac2fd06220b92589c35106a60032588c5c70b3717542cd4b0f8a52046408d8218961b1714585c5d90bad2c261a5834d00192c1e0a081450ef92c160ec850c960707240ad42c987320ca41644b0183b2069a57fc32b065a2382164c2930591) (ReplayFast.packedGroup 6 0x21cc41648078456201a5a2cb450df1221e10f88869a3b155468c874c8eef1ddc67fc22b19fd346e0f381410369346611586fc9a2f10ec5888c049a2b09cc21b4d138782306a688c22b0e51343e21584ab089d343611887709a170d5c06e83ce9a13150423b4d0784d60c641734d0589be2d72681c0d9079e0d5c1388d0196560b9a439c21f10e533fe11387a299fb087c441477f8efe08844074cfb849e08fa67cc23f0236090a17fc2ff0a3e06da67bc27101062cac1764cf585fa0c441b2834b06920bb2634cc69071933ce25484910f4933c609481270d8d33be2a0848099632c241b2836704ca024c0064a31807633445848191166628c46768c3d06220cdc02d80d1196203fa676c26506c6003406a810095e3137c5784c0f981e042c6664ceb85da0c441874a3186ca0e341328a31001933a602b825699cf04a431846c184661b02653c023030906fe65381be99cb01641764ce382360952670c00b0139337e1188772927f137c49f4cdd844a2232668c00919a1336e11486dc99b30d440064cd7889a11440a084b899ab16942dc4cd38a7a09242a74807844a201a668c05305d932ae01d8c3d19560c44226827305d919ae119866a999f08cc3374cbd8a86085a411ccbd104533362468c28999714ac29383849993128c2a44cc789ba12345a9480b844a202a404c2251011331624b8506998730e41764cc18b761412578c3ef15e132fe29c84dd0a9932f61ea8824991f04ec6474923997a248a578c29315e132f626e891c9977136c26f891e91e70fac1f688f29973003465bc3530a5903361e08384803f033400f465d9242197447e4cb580f2086a3bbc7770462211a41dc3d5107532ce1a980ab176d32c66588337061d32c65f782408f5f089c11587ae995f109c26385b10b12308a656c44d1957146c1874ca98a361132653c22b043e1842652c05502692ee601d819101b22ee45fa80ff079e01f463e8529190e09045f781150032325a651c39f16a532861498458993f136c24b855e993b091c45d4c9b89b62d4a64cc21f1129325e10d82568b5b16b42ef854e992b12b40f84b0784622c1a649c4dd16b932461158912991f07540dd4c8d84561862645c0dd001932260858c28990f011c0064c858a3a113a641c499184507260e481a0990308542a3480d901a08944284c538322036c02d4b4584561cda32ec4df168917262e4854e8c1319cc112865c837f183c1128608800306fc00045a980f216a24e8c48513a1313e29c8c5298970c9c6254c478566311a626cc4d189d30c61198c3098ff05c40a343cb823a0f2a63ec113016131ee2428be088e707442394c7982461672001c11d000531de0e4819898db31b40204c7585d20b9c1a4826506d131ce17482e704e229cc0cf4c71833601641734c6f81b20f42636c04b033531ae06c8c5c98d3306c5b84a3180f2002c5d8828a8b2705bc2c940ef846608ac32f40eb81d603bc51849798c06261405b897898cf1a841ed862698cb01d4038842098c7126424784a312bd0e0e1c185450a862f9a1c1c31f0a5a2e4414b829908de0e0a625c2ad18b131262a1842b08ed033662480cc803f31244e1801f138d31266258c48870715141c1821a8023003c0084c618886317e50b85068007020c0014c5d86920f3a62dc11d17b52d4658f800c8abf14c45a8854c802301742af801087970c6c1e5840497bf10d416c84cc89eb005c109852d04e60032279c4f300b213d24f4c195036927462128be109ba2f7a2f9c979017627a21cec397073a0e8c48940f18be60e9c2fd40eb81e203ac4e84c5998b20ae415f8ae898b32b541628ad898af113462ac52b06d1263e4c5898f054226324c1c2a11305311e1558c4697e32fc42824c5389ba1162628c2af057626ba627cc4f15ae0b1c56c4c4f857a0afc5764c4d854e0acc1588ae098970ac415682b315f126fe4de82a3136d25ce4df82f312e5312662482c3058a2bb2624cae7058e2ba2623c2a513653116215844e988714ac293838a88ff109421d447b88fe149c23d4c418a62153261fc2db099930f601d830e9877091c5a5497b80a6013c00d8017080e25ec20249e78036005c1a3838a92f70d3c1c54977817a25ea4bac0b912e9188e4bd80b712ed180e06180c10176279a2bbc5f7052617ba2b9c0190ae3005c10d45678ace08bc11486028acf17a411385e48acb006c00c83c9885611f20dec6350456188a019c057009a04d2016c04d009613ea015c301000b099417240038792039a000c235034a000c0158001000a06f2001c5730ae215dc2b2802d000600ca0dec1bd0acd30e61a88c3784e614b261ac265001930ce16983fc986308bc114877e8d0f08cc3434c2f81fe040c03d80e689930c74264827305cd0876058821c806319440188624985b1a0c24386809857166c21d4c298a661522613c347184b15142964c2384fa3086213843a972b09ec24e843a88370d2420b841b079e2e545e04bef822a2fba60fc2db06192f0e5e1844c983b10b40c984ce983715141c24c1985aa0c2a60bc30f08320d9260ac4db084e2f3c2604c13812a0802608c4270b3216942604c0f89b210a42604c0d807606da605c1d50a0d285e2c485bc9413285c1038a08939f0cac28249cb9816273c17789ca98170bc41798a1c98132c2c2a74c0789ae153a602c5310a91)) (q (ReplayFast.packedGroup 6 0x20c44218af11089041e59e8107012e2cdc67b83689abf00346aec0d5166d356e1da839f0d613566115821f04521a226abc0fd0202019409a4d55844e1e3a675cceb0619052e5dc814a9aa30a145e7c26505cd052e5e7814b04560f541ef8d509aa715045a84d51850a236a6a7c42909be2f945ae4bcf84562f3c2ab8b3d05fd34262a18153085612b423c4b3d967a0c3428d844d0a5634226a2c317067d052e0a58556991b1374246850482972f3c0a58c8c9a572c2c68f4d278456221a646c22b05fd07e623e847906420a5a0a5c1f9191a0a1459e851b089a114c2958527166e03540a54bcf979e0f2e18d83cb080a33d60918240979f07e45e74ced89b61304291854e920b0f741ea890499cb0a4c6274cd187c20f7c3924cab894612744b04bcf820e155a2fec4830899041e2aa810684e702bc1c741078bfa041c13981070bfa08ac6954273907a0f5442241078aaa17f4139810705fd20e611486c485ff0bfc1ec83d511c10bfe49e83df11b5041e13985fd020e20fc1ea8846820f20e45e7803b020e17f466882ff19da30f217fc10719560bfc67a4bcf9072041c13985fd179d322612488828fb31f6411f4bcf9a9e33f41ea88869047208c1428ce506d20c3c07b8242966725141ea8952907309cc2fe85b49033019c01e474d87de0fac49545b585da24f41ed874c85db0f541f0874485d320641ec883684e7155411585fd05da0bac139827105d20c7402c8cd11666041c16685b50df632c41c88c8914622fb469386fd8a820efa2dac1070bfa2ccc11582ed05d20c4418e82eb04e20994166883906ca16d437e82fb02163512518c2330cd920ee21382fb090e2f3a37ec83b10850bb608385fd0aaa334417686fd007632ac6588ced061e0bfe17f8a31077d353611887749a03340403d824285db041c11585fd0aaa1bf46a68cd110722c246a782ed19a235441808cec9aa30c3c684c36901ee2cda176cb33059a0c4467a851b0a2a0bb41c88273077e3224684880a9a9f33446a78b3701aa2c240068265061e03dc1b44d4f862233d41768273184e0efa41cc83907aa21026a6c87319ca0bb412180d516551bf611585fd0aaa1bee37d86fd07b620da37dc3d507c21bea6a5cb110a9132ae1428caa99cb21cc672819a99db33b465842af85820aec1578ad48c1b0d243064d498962114a6a3c42b095611326a2c3911699350e11481bc9a83155469e4d35843e1f1a685c5410a5918361b28265051117f60838d0b18d634d416b85fd0c1a0f84300800c8c1b0b5c2aa8619001917f669a810706920f3c6858c6b04560b5c30683e10bfa322a306c5550c1a003269fc24d047d34d6083855518d634d469ecd3d0e520f7c3a64d3d87ce0f844704d35845634d269dc311063a148269ccd3907be0f843904d3991ba0f9c3a34d378a862d4269ac1070aaa31ac37b4d338b62165c22d46f78dee20641f386fc8def0f7c1f086f69a332fb40064ca992060f644634b1589be0bec5ac8b5c8e5b1f941ea87e68e571cac1ea83db0e591cae47f83e10e55208e1888b1505da09cc65441078aaa34644118107045634c648483d5122534be0f381ba904715544114c8985f6121c6444823820e34644114d2d85f62d6468f4d2b92ae0f544a5473d87ca1cf2694c3d707c62352693c477090212bc0ab493b87ae0f7449d473d87ae0f7439e4d198aaa3462692c2330ccd3486132828a9a3f137c29c854c997b054c65e4d19820e34641158d1d87ba0f5c49e4d19820e34461eb83dd106d234e1eb83e307ba234a681c545187134061218cfb01c131ce0f58520968b042c26045ff87ba1c22083c5ff020e31cc5dc8b44992f10a426f8ca099230f844894c738aaa041c63883e1192131c61f0882498db0f7437e4c538a86086a61bc34f1835041e2aa8106984701540984bef87ba255a083c10707ca17fc4158bb981b22ef459a824090570f743a6410784560f9408382d30aaa342c1ee809d0dfa183406c8bbd01fa0904080806517dd209e0338520902707a40f1805a8fb32cfc10b471b893a308a083c107177a1c6c5a281070e360f9c409822b11991c6e5de83e307ca1bdc5de83e507c63442378c271186d16d62558d0f08f61484624859285f710a426f84c0820f17fc166818918a62ee441587d9104e06a408387328353314c6368b3f18e1041e378871b0e5e04f408385b10b6a16242be844105f606a23ecc0e907ce34843ec8813118a23342138107027a16c42c4849d087920ae1f183dd10561554470482b8bfe31b462983e307ca08ac4154c7198e603645fa80ff00b2015c1e782410a5231f464b482b98e21bda413c5ff18a62ee40c482cd102620ac4138427020e16c44168589172931c606c809d0201314e0058c7097733404439c27304ca114422684b1028d17fe2ff824301b215544398bb907c22d125dccc91104921ce1ee83e51a3917fe43982d305ae342c0c88bb9190e340c68c83e10e6e17fc02d8c530482093c11287049a33340c439855505ae342c309800c9a0721cc16b82d307ba0f946818bb90aaa1d32681c3e507ba21cc16b82d31772155468c471f8e3e340c38d83df0e59340e1f083e711851c7e1f183dd07ca1c7a439cd0310e6347c691c73707ce2332690c8c907ce1cca68fcd1f04561be268fc3e70456204a439c3e307ca344437b4807900e) (q (ReplayFast.packedGroup 6 0x361e078814b082231ac30e8d8711df252c1ec88ee9b0f2d146b0c61f19a708a4661c6c507b21a7230fc8510f722d6441f461d86be0d8c07b8c168c0f187c30b861d16b2181a3d7c7af109d33065a2880e9943098c14d4c9f884e13025a2cbf10295241e244896a8fcb0f5c1f188608297052c360c55501e1052e0a58bb90d811b0e48383d911951b063f283d70d860f5c36084db092e2d4c60282450b8e36ac11f46c384661b0a3f2c7e50fdb08cc35447e5884e32843f287ed092e327c26d8c0507862d12650cc89092e07645f9c4db17e63012644c2330d55318626d8c830ab2334a183c4d91941052e0a5830701e20cd45fac3f317e90c1e183814a97cb166c66043079772184c183888387ae252a183c0f10aaa184c5dc85091772184c183813d87ae184c5dc883f129a04f40ec84db108309f463043f988420fe4661830a860f0c1c284c3d70ff10c1e183832707ae25340ec84db1906285c28443078a7a0f5c2a28d5d0c2e07fc59b800d01ee30e458f83068a7b0f5c6448883129a14f442046139772249448487ef01e22d643094bc9845220b25acc49903b2136c262850683531314282414b82960cd40788555179206a41f188ee835303641218189048209145e481a907d22d6426d83e311e12f2619a892511fa14ec07880d90482090c12281890b5a136c309c555124d052e0a5892507ae2ee44a5414b81e215540a541ab9b0e06aa0a5c61317720f5c017c7f9125225340ec853b09b6052c41f813d005e153c122823f03122f246b0414b925214ec3fc8d5d108209146448241047e034459f814a9083136c0ec854f179600ba309c8fd0fde249c29d8bb912120fbc309813b027a07f441644c589b62f941e184c48b0301342044335866a0f5c1ec88cc866b24241f188da820f0cd4197805a81e3041c0788da512a621045f880f11b4a041c48583d7177224e2078c58101e1366e295834b03f103c60788da51b2308a43674d118a8214b4412c433001908766ae823f04822cfc068821c8c27136c0ec802f0a99160611580f181e23694422858081e32fc46d280f10b0208cc36540f181e236944128bb91a2103c66d485811b4a35746d681fd027636440788c010b322c2c2d28d4f07ae184a078cd91090e184c1d680f11b361b22309c613121a366e6cd800c9b5b36a42c08da5166e036447f83ad0d7936466c888f507461a8a6d4cda90b01358e13f83688b0336946b1884686e316041b84d6397e2358a328c2250ca136ae0c485af1ac136961ea8dab1b4a08ac59b80d91a4935665f68d5e901f35644074dab87aa369459b80d9107320e441f4da597e20f746d24da98a6212746cb4da7966e03cc0ff4da59772358c1ea8da384661a826d0c2330ca5367e11287829b3b254c1ee891a9ac7358c5dc8d1c9b370d442198d0a9b330d445f64d6392262ee46b1484184562102443c887108d34d669a87b8993332644274d979796364a6cac2230db9364e2a48b11180136461d683950d61363e1198678981330242dc4c5f8936076c62f8c00805f109c2ed85df0b3615ec2d7855d088206ac260802f0a11240e09a890294e70d245394d8189b616b25accd6116b2154a630c49918c100be0178277059a3602130c1d904c207cc5e58b009b1b136c6b04d8b87ba1cb23f8c3eb0fe136261f583ed0d5d16b62d68d61884e130a0d4c0d903520f42539c0d914e60f4c67a8d609b0f15f42d14d8587ba0f544804d81864e0c1a6bfc06b020535d62448be093b303644ec4d6997220a7a5a7c38907160c7c2024903813a03f23cfc04d080d041e5dc81068f2b015c19d45f1859a2d3a2f6c3510a59041e0838d810aae240c2f889130bda12c411887948be3240c6c0855707ae24f42f884b104621e7a481c107120a0f746c08557020e0f5448485ed075e120c2558c051afe240a2f6cd69046617b22f8cd69046617c26b4cb3701aa35d46b4844c9b070b3413b83049b03041c4604d7f8b8e17142d78b0b1a9d2f561218bd5048135f60ec85069af701dc2dc4ced838208fa5f2c5bb0b7216bc585854d0aa6148c5f244c58b7616e42d78b0b098a07cc6764d7989b614f42a648d386360b9a460c8d31181230e07e810100ca0102460c8c307be0f5446048c391860f6447f4d7788562faa6b8c4911ae135d62178d5e9ae70eac6b6476d844a08c43b64d7189521e5a6b7cd6f108e0e944164d6f875e0ea44124d55843e35526b6c6cf074a1ab26b5c2270c9918266ac86088cbb0ee4489865d124935a6140800c9acf0c5416983049acb0f744164bf997f230126b0c31b080d205e4e28aeb055a2bda206caf914ca103457d439d902e0e941d786ad073a23f240bcd610752205a6b1c3d51211358647a839f122533de185803700b5205e1c9892a829702c410a410797e2041c0a5834918d603641e9831b1aa1052e0a58107050a0ba640b82e8990310a426c84c2901f19cc111880e820f2ee40834bf1812e07fa59ec3ed07d620ba411c32b17e1041e2ab814b020e0d1c1b4809710462cf41a38369012e205a59ec845108d208e1b4809710462cf2578cc810a592116119866887370e6c33483a310610e6e1d9839b0cc91df66ab8241022a03f21b5c4a309521df2083c5570802041c6a3814b077e0d941b5852b0696025c226829b0a1e211440bc3df07aa205a422c401106e) (ReplayFast.packedGroup 6 0x32c460983bf184e041a284cbc5006a00ac284810d0acd14261a4805b1962034c1b18509079d206e40d881d0a2e06d240ec1cd0341206e216850f089d1e162a28cb687d71e141f587868f672c24006809306cd1e4e118822b09221de21d2cd6f045635bc29e83a519fd1e3e2a98b5d12920fac4aa477f80760c2a3bac39f0cf517261158233073e199211dc2470b9208ea3b9c66707de19923b8c6c507de1aea3b6c25904b6290235ec8f507de23fa337cd890d7a0fbc35846578cae096412f8a4c8caf2a7c12d8a428ca315d4110463b8456157c1188773072a1dd231ccd87186235aa303cc31046218e22cecb53048e03ba110c59d0442088c326459d8d1208bc3c7457584660894118863a8a7b1e74113882c8a270924123885a82db034c1e9416b815a2eda0b1c203020d057e0af816d02d6058c4ca450b80fa14b2284c11701f90ffe10b857504a907c658780fe836f01c421684d3063a1424226844f04ca05040a281f109ca13a40ac850b05ca145c0db8513006a003402d80d706ae0f3c1ff8b2502422bc2289c5b9020d142e28b8c0c83e307c42ab4509885a134c18e8509036a144c29e450983e2112c2848d470aad142621684d3063a142428784f88a1307c42748556898b091c649413d865204f20f8c42d09a60c7403885550a7a05040f885090a16113413282e5098a150c27885650c0d13162aa844d04ca0c7417284c509f2014400680d7079e10446588bc28a1710b4269831d0aaa14f4038814103e2142426b84830b3a13e42a1846908ce16e4328850b0456089c3d083d90f25142e0a2850b107d16e600b804f04aa0852285c141028a2c1c172800904e2184c2dc86570462142c19587708caf076c12c8ca30ee91946171860793ee003430380d7006a03fa309c9f700b600d4617460780b6034c1fb800d0b830d5c1e745b987f602b41c7459d885a134c18e85550a7a050427884b88a1705140a08b070a1614c42dc8b0b0a9e08c4123876e83e300ec60682db038e07c4024812f185d14f60dc844f036a00d40e38c95163914260a08145020d131618e852906ae0034028856509f1041e083850880e306545de8070827b09e41d28adc80e310b40ca84cf09a60c7403882e504e20994226813d08a205140a084c50a1335543bf4071885a065426984cf0076303416c81b9038e145c0a081f1008e01c400680d501fd13162168195099e134c18e82e504ca09c4228844d0282051409e81068353090c11f80d10b3904f6004819519f62fb411f824d0b82016c2898035036d041e115876c805f03c42aa814b027a00bc0838bf1045619ba083c14b072214f4017813d0a1224d41d086dc805f052c1c8853d027a14245dc802f17e213141cf87b2805f109c0a583910a7a04f42848bb9020e1fcc01788050a7612641f784db0352153415a8c2b0bb514261a38545184e0d944f38d5904fe10da262c4c504560e7c41944c5845613141cf882e820f03c40a58391027a14f45dc85091806151459b89e701a203dc0798107049a1f62284c14b0a1224dc1d086de8a132ee45ac802e827b052c09e86a91772194409ec14b177204f42848da1075a0f5c32b4509875232245dc84c51b4504f65dc813d0a121fba09ec613029614f4303813c8f6708ac3d9480387461aaa262c1d909b61314662465191062492303c391177203c430383930a8a07fc3ec8b37049e093407980f7020d14f607885550a7a19443f1cbf10c1119be1da866e8f8f0ea41da86528ca31f1c29e814b0fc60eb432847e38f7a088c32947c781e214f40a5869f17ea1f1c354c3a9076a1aa23e3c3a9076a1aac5ac86a08d3f0e7c1d483b50d3d187e30f8395075a195230fc7e30746194a29ec53d1a6a32645dc861f19fa087c5ac88968a7b2fc4309853d1006201463087c68a7b206c0a58bf10726184c0788bf50a790eae2a08478872720741d58392903b23f41d086ac87270e4c35d481b9b2a225230ec19b047d182e3f787f3072e196a1fcca1d12fe0ab450c438587162e0c1c2414b81e215540a5421d884e2e520a5ccc10c160fe45a2814b11de333c213849d043a0d1c1b282771a2d087624e8c050b8e166c6108277043a0d92305c3f90456182c0a580f1076e0fe45a288ef199e127460285c70b36308413b8369043b14a410e82450466326c338460b82960fe45a2835f0c3a2ee4477822b093a30142e385c50b3616bc585881d084e353c40d8d59172a182a40dcb951035330611583f88c3b03c40a5861d166d23be1fc8b450c1308cc30443f981e215541fc483d81b20f4a40ec81d07b220f21fcc8ef029633046ae8cd3068e15141b289e716a1041e08383f899a72d146af8bb919a620fa6afcb451abe336e66d884e9abf2ee40178d5d11de36ac6af80fd020603445b980b112f21b7c5ac865a9abf052c5dc88ef166e03dc6d6836504fe357a6d6c34b06c233aa6d5c14b177223bc6d583670696357e3038d5e9b5703cc59b483f907e0f6440f4da9825a03cc5ea48ef81e215544774da58a7224ca6c3cc310ce523be07888ef02960edc6ae8241047e034459f80b1042a33026b0c04b0092095a477c14b01e22d1420c8411083a31ac6608b371b0e040c6d288ef020636946358d609b4b03c4126824f18d6181c1db803700b636946ac836909e609fc180829b0649369663586071611)))) (q (q (ReplayFast.packedGroup 6 0x23040b2c35701ae059446983d282cb0f341e782e701ae2caa09ec555085e00ac22881b1036e05142268d47074a041c3bb803b11820d5428d852d0a8a0ee409e8165059a09d41c183cc827b06bc09e41e181a60f3a0d7c22b0c7105960d487af035e089c0b241af9a5a1eb20d4c22b0ede08c43bd84df0ef104f61f68821027a20520b2cd2d1099055e123889e805700ac2aa81eb050a0594255815701e215b402084e5104d055e2558d0f0aaa00d40d881b302ae13b427582430352034402d85430ac905960f58283050a00ac2aa81af01e201042168047009201340f082e502ca025c164800c83c303641a483cf0f6e2f520d7c1eb035e051408641af805601c401a81eb05060a142aa835d035e06c40d981e10a42112c19d41e1848608fc0d480d5049a2cac27d41af86ba00ac038803503d60a0c1428555089e149c225833b035e06d4121823f03c203445c2825702b2086a0d7c1af032220fa225cb2b088b024c164435d805607ac141855509061114225851d036a2ffc2b3839106c60d74296852f0592003400b8777020e309c10a824508ae1814113860e859303543be41eb805615545e281eb1a1e0b240d880f109ca2e8a164c4ab1a1e2f142aa8b6d01e200ec01a81b3050e2ecc0ab8bed035107ae5e2802b0aaa2dd40f580f10ada2e8c28783c10f2615b45ba830082cb2e8c287816483d700ac01d828704ce2f142aa883d118100ae2aa82c903d615b401584ab16ea1d8400f801b04c613223b0c2c903d600ac0a38d0e86e7085c5c2821a83d700ac21584ab1a1e05141b982830f66159429481ea86e700ac2558d0f036600d401d815709d60cec5ba82870603098c00f42c98056343c1e08363059207fc0a342c987820d74015842b1a1e05140f5cbeb020d055e255852106760164189847b1892055a0b3c3730a5900ae2aa87610056068c2b6830102ce11241648bc507821d9c5b687c900ce07ac0208051050213223e4c1a30ada2dd4290802d00820a043c9cb87003d0b262b682850506025c02088c3008e0134033800d0a42035c01682e50591059e2278167085a011c028805309f631ca180c7610056068c2b68301050a0104033852102ca00b23b7c7930ede091c5a943018ec200ac0d1856d16ea0c04033804103d60a0402c829911dd0c0601581a30ec205942b68521005a01041408b8706011d8622581fd0ec11ed62d284c28ec315543b081068ecf067c3b2c19d17451d86222802b0346170c14282830082011c61383bf0f6518ee1d78d5a8b871ddc2e1853d87ba14f22e1c3dd0b2b08ac66f455f848e22aa22bc5490b8a2c2c2b7845686fb086c0b1c0810a590196025804904a900ae0b1856d0056019c02081eb050a0a0402c80650aaa0df2264c00d080702440ff437d85320c065ba88ee80cb1474015c1630ada0194290837d178a0994180831d008213240158047089e051c04b800d01ae230a1bec06502c615b42aa852109ae2dd4164802d00820a14284815f0ec21d943b1876b0ece091c1d3849116a50b26216819d89a613a40cc4167889e10bc2d9820082cb10b40a3844e80cb058c13b8445089605945e283010082012c024804d00ca043412a8d510056041c61385550692120c20383cf019203dc1b3850f0722133c0c48167180a195c3f983ed0ff5059e2e385cd0b06162c5cf87d30f9e1f3416487c882cb112c0fe819d11fe112c22281630abe2e9c14085550906143c3bb81070ada2dd40b2816705360ee41ce881707da115c3f941678b72151465c4165820e0fa41be83b9073a2d240b3863b14da2aa40b2876a82cf100c1238a6b158626a454581670b290df62a2852d06fa2ed410d81230b8516e600c80510b71157e47f84450906058c020804b0092013403282550aaa041c3bb855f0f6e309c1df881b0f691ede61384068abf1ddc083828704ce157c47a83cd0f6b1fc432b455f87d218e4479822b0abe1ed43db47d580ae0a62201c7d309be1f520cec8ff089611140b18b75167e0674025805500b201042018303174e15540fe81070eee20bc2948545080e0ee41ce83cd0fe2205a47fc50f174523ce3e3885a82c7058c0d8844b036611244798bc5036e34ec6a841b7836e133a479c163089206cc22581450076155447988ff05060efc2b348ff97660bac1e688c091e723cc1a38bb291eb15141438263019923ce612810691df0f0400f4315862a0cea41fc4fb0a4120ce07b8b6a8a1307440ac42eb88020f4c069840706460c542904163807614240b18bc504ca3544175805306360d241e780d70019115e1158d4c82c71554477845703c20a0c0b1883f012e159e2b387b282c70d8c1df81630a8a20ca41fc3670a56321240dc34907a603dc5e044578a1200ec40d8035036a115c2cec83f0a41115e4778283088a120c0da8bff03fa18e4083877704560ebc613882f05360efc294836701ee0f4c2008b3d146216745758457150920be10d882f042d23be284803b050e10bc227851d0aaa0f0401d828704ce098c59c8b75036a2ffc0d0851b00aa01640e588ef073a02c42038817042a0f343378233044123be47781fd013923be030816291070fb449446bd91e61af242dcd731ada0ec4489483f96fe0682419c15907fe058a3b7c22b04621dba417c1cb023e0952284c81b085a2e8c60e8555178a099428480531656) (q (ReplayFast.packedGroup 6 0x1672001c555005612c40018009000a03c4069816500a503ee2a1815303f1018e031804081a716e40df405385fe08ac1744009885e0a0c22640058056000c258842d089a0a0c00283490e9a00240d785b9196230d4170837306c60e9406b8407014e0212004c349107a31ac2228c2705c217b2002c4b1085a113414181a1088a005400c8053030a001428b8ba2800700ac2588bb30006351c687842b17861554143826300122ce46a988c107a60f3406982eb080e05bc275847a80671db454e825f1495000e2aa802b096203ec001863900650406131844c8003278c54b8aa514722b3402f8000813b349c4044003805612c407d80f103d2078c020860707fe16e459c809d020200ac258860703c603ec0788bb3078207a42dc83ff167230d4143826300060b940bb832507a60f345b1801e864b100428b851f06490ff65fb884280070ff42a28d130716000c05689028c0f00ac25881e303d203ec5d981bf1182181c226842f02c9181e59c8287186a2c7c1fe854685cb114c227842f050d03ee1e0802b09622ecc2168607089a2f0c59c82871746134c13184e70eca0e7417282eb18de02743b38119178e01cc58b80b112f203ec337823d0cad1d9e00f802316e635fa3b2c2210e9b182440743ff88a611340b783fe8ceb08540b7844f0cbb149c10c46178046060a019c6170b86012c019463980822f1c22343eb8a620faa004c009050d186612386748c2f170c65280328c0f10b45e181ae8ba7048c12a410180b6174c08043fd879a0f4c1fe811d00b518162a1847c805700ac5d28050888b111400645f384562cf22f6c04f080d0ffe29383fe8b87040c2c0c0ff00f60272019c03300e620fa2b8c3310ed1159e3a68883127905960b2800c8acb248426f892486bb003406a8240844315142f6402b80562fc4028c6390456181a015c02b0ae215542e1805101e20d742c0822086bb170c2aa856c836f08bc35640518ae2170c2b28051036e159c1104051885a15c42b281af1786143c267802b0aaa0664028835d118115962e185710aaa1594302822f0bf5170e2aa85c1846608c432183dd0c7d16062b3842f050232b22b8c5550b850b3e0c58b9e834f062c0d341b387e62f720d4c2cf162906860d781a903660682255c541196d0eae21684ab09ca06bc2678c77075515960158565085a00342b8844d0a36143c1ae830f118115c6140856d8ada244c1ef88cc8adb0f741f188e0888f00b4290435d888e0d74006456581aa024408045638492091c3dd451d885e112e140844c888f024406b8100880b003406b80fe875711ec1d58b28874b035c2e04373869e30920e0c1c1038e133a172c42d0a3a145c5e18ba2823301243ca40c1823202c205bc5f3018202dc4c241cb823201fc05740038802000c08e854501ce01fc5a741b380b206620d4c42d099e134c27381a190e60b92083c1cb034103d613882e4805703d45f880f50056351c0d481b30aca155401a8107074a11442c08527085e2ffc0c8844b06e50e962b18243047e03dc126836917f614a42b88b08835315540d442d18436085c08f80b0835300ac6a3877705a2114421681a885a300ac2b1865d0eee00ac6a381a98c720ebc0d4413d96120da207ac02b027a155416881b3090603d40fe8ba503fe111c07880f70782146c120850f074a0e7442d856d184a15d21d2cba503fe02443b280f7080a185c1d288c08c2f18641ea86168ecb2cec1ae8c87008110165d18245078207fc07b8ba5080a01040238d6109921d841ae82710a5a14bc3b28548880b0e9459d82d5009e101460285d70ecb17145858b4b046619ba07ac0f901ea1df23b0c761184906ce2aa844d036610b407847618f0a33621d2cbdf0b6603f2168c13d0aaa00ac6a3856500e206cc2418107074a1d8422885810a4e2ffc10b824505a218e23b0c03b0362090c06c88c0836701c401a803b0aaa351c2268453085e06c40d9824301aa0b222c0c51d036915962aa856501e104f62aa813c8a7b01242c043eb8a76369209ec13d0a7a0e942b383ea8cbb10b4267850f089915b62948b1312f6175a29ec53d027a19442b3c1ff0b7216ca29ec02b0a7a15962168451089a158c12e453d8056351c29e41a9835218e229ec777035214f21f6c1d309f50c7e18f8298819b149c29580cc835f10b43b2413d827a00ac6a3800b085e11340d7851b070e0104025804900ca05641c183ed0441115e3ce83dd0f450fb611882250f060f743c3438785ae0c121aec2e3174506be09e802b085e11442268d4706ba06bc1ce8351070e0fae1108231044a0ea43c14387984a0e720d7c48300160e1c0d7824504a2146c287830517a209c4296854505a2347432e42d1846208cc5a9864709be19220d7c00b070e0b440a383ed090606bc1108c05046208942e2878907d634ac3c541af83fe0f0407c851b0a3a0c140d78bd104e2306c3378233045e1d343d043ed87da1012168c33105a20c121f6c0550242056410a8650870f0104025804900ca05643288383870e08521aec13d005610bc22681b70082012c0cc825d8a1e133a0dbc42f05b21d920d7ca63159a0974552413d8aaa2e940db842d027a00ec0d740a580aa016414c80a485932cac006833b00a220fa113c2a5137507ae5c68b870a4106de09e803b005611440a281b1036e06be08385b9001a) (ReplayFast.packedGroup 6 0xbec2148d3290af01540ac48558fa60ae44dd4445890a109422246ff80322d4230fc61f0dfd210e1a4853117820da41c882770e2d08d6064823507a60b3458a483f868e1cf2417c76d036a135c605482b893a110a413c19509a5207e60f827f0019205e16d84d280d300f402580691676066a38ac71507ca324240acd1d1a61203e182830d101301a401e47fb8a4e085a2bcc4d9085215e23f9c14105d5186612486188a33071c28c81ee863b13cc27c831d09a51fc6216845086b311bc23a852c867f015c024833e810300642968b1f01022c241ac47e788622faa27bc32309ed0c4609080b085fb0bf418847d38fa626d41568adc8fa70a8415389c08f9f216c351c3a9076a0ebc35147cd813607fa368c2330da118be31782290466207a3c7c54f0a621e3a3e4c3ad0766242a3c5c1e70f151eee124824710a90de6124824710ad059e1bc81668dff1bfc4c880bb13fd1bfe06389768c8702b41c4c545071118be34e822b0cc1188e06d824087fb13941fe408d8c5e1cc404686fe8c07180c09581270dcd180e32181290c4102fe30180bf0c451ede15682a1136d1ed615b8ae68f5f0f941f388c68f4f0d1c685448d82860baa075c0eb091915e60d3818b0f6a15e23d2c483056631623d0c36305151e561428c55174d1e4e0058355024b0f4c09283cc8e2f352c6104675893a19d238ac82b0e6d1c4e1f083dd0e5d0fd61fa83db07ae1c4a1fac71507ca2282169c2d3115e0f8438a42d387b60f5438b406785a60fd41e6403f832a27a40dc8067007d1e2e09f81b48f0f126422447698ed207f2240c481165213323c1c90d07661a9a3bec3a7075a1b223bdc737011a1c023bcc3a7075a1b323bbc1e3029e06123b7c3ad0d651db621884ce8ed306540a44767842e086c08f837d184e02c23b2c34906ce1d261e98c5b079905160a28c448e7b0a141b2472b85b631ba2a8c11d19e90c1e247830686e314ec1b885508ceb1c6c1d48d4a8cb301ec03e83ce8caf13945cd46538c6a0894312439792661b6c1cb8920894b15042ce800c86270c4c14e449f8962163224bc1530301124e13d843a891b27244f580ed13d9121e3298493090e1e9c24687a4890f121c24b87aa8927124c24f84a512b9194e32987a909321ec2329c4a70942259231cc1d309ed187e05c80c3018a261230bc11b047a038a305c0750679181e024805706790c461888bce8be70b341e64125823a037a05fc0bf024a180c4ba45f180160a22089ca6f097e29e207ec749025618ba060cd57022603f203fc07f018101ae0358134816b02d418cc04900450a7e18c826b053d17b609581290c510bae21582ea8b872dcc0bf45b980f202ca2cec433052a11f22a6c53309be15322b9c5730cb20e9c329457387660eb43f344eb8c3e182a224c32b04f611162828a170875101624b827d0752110c5888cc887ff137463d8a1719890ff6218847887572c241b2435d848a053410b43258b56177a181c5f1181d0bae256844e84730b8c1e641979926156463d4191832e0644078405d948628f41b689f8802710b4267400f80ba003c00941f583ea08e2174c2a715bd0b965858cbe85c30fa45fc42c989ae2d4a113c019002e149c10d41bf97c22c4461441af8a8615ca08bcc5508a1034e29c89d0819f00ec18640cd8e7a1caa052c07918f900ae0f3813f030d001611986848007015402b84f6800300ac129802b0006000401d81411a5d00062aa802b000612c40028001050a0024226852b06d2024c069800c80030014069802b0006001425880011a8e1134293842f01060294066800d074a359c20381210e9a2d2410c40cd8782310c00680ab0e99029600180011a8e00ac258844d085e020c21683c119d600dc5b980a5073a02a662689b5044e271a052c44d085e10b400680830a4e14ac1e080a5019a06846218b2702b6329c054889d0609020e5e88b8d060900061e0802b000612c4140800d000214ac21584490106033c1d280d7063e0f4c5e282d30342101c08b8404834302ac62140cf8a4e14ac00683c103420e74200829b019e2bec575810505562c5c57b40838106012c0f18023030d06860528083016f02ac1c5831f0711020e0ad861703d20602000c02b0962000c140800d078200041ab83a501ae0f4c17e82d30e9a0dcc041840705360124011801e800300ac2588003050200343a680830f0a0e74000408381f6014e2a18153006b02ac10d4001800a00ac00183c100a6020c140800d0e9a03a40008079014e355a000c28107821d343c2829b080212c40cf844f00020194011801f06620fb408280350cde083c28580b6820b2bec57582b313890006200874d0962085433a810518fe007c1818001019f19bc1198566810712c41d581af178a0bf45e8801f004601ac07f4053800a00ac25880030502003403f80cf089e0f04029874d01f60a6c041821500ca338c0f18ca6810731fc0a78571003d014e041807f019e0f045a785450e9900d61ce83b90ace08ac2f983fc800f0a142264005800600ac25880f1085a113414283c10e9a001400a80190036061428f801e800b12c4216844d05020a141ae800d049a093c3c280fb053600145d184e70a2a33da002cbc505fa170c596801e800700ac25880030282079c68d8d0f08a6113c0dd8527085e10b401a8555171e0b240038445103a))) (q (ReplayFast.packedGroup 6 0x2c2c2e385af1b1a07cc5ec4a61966e07fc52dc07b013529362fc857694970b644074523848a148a511c5f906cd28361db8b8a93fb0b8c26649f7831616b24eccbbf05f9274627784f100b525ce1a3881e83cb108c44141df83be079402d4131809a015c09849718bca1352183c90701760c1c4b982ef05f225c24e5c9c7017628aa4ddc2db13b1263613f85e292df1834502491383062ddc0c040c18396030244ec52b113904f601e8308802b005409e42f3802a0bca2b8c0150ae1220e00a89ca909f00544e84813802a204a2a9c0150aa520a600a8bac904b00544414585802a1612411c0151049207e00a8d10902f005441447b3802a3462274c01509d11d8600a8b568c37005450643ab802a0eaa252c0150949059600a81648c2f005461a44c9802a132230ac0150ec1184e00a87b28c230054309460f802a2d42300c0151961058600a81608bf700544fb405b802a016a2fcc0151611168e03f821881c7038c1e841a7834e30020dcc03b0371069e0d385a28bd709fc2f545f7802a2ea406e82db047a154a2fac015103d17be1918b6a84732e74395852b05b6205c30b83d0801b00545d68239001917ae00a828919162ea22f4c5e50a59179e115884e8bcb00545b745e3802a00322d9c015001a10d44e5457784fe0d92271c0150b65138666484a31045115603a8b6087e301e4058416382c602c2183c91312dd089e1538a7c835f10a418341ab930e030c500404f817602e44c94047884a345a022c0a3120d00a604b83688037137c2d6401989b235f200bc4d71af900562f580290bd2013c023801b0032005c00a880d044e30940d781ff008a185430d8293077a17ec04b81310c02049c4c680bb13f9011600b8019042a09140d7880d044e30941198391077e17dc66385550bf100a62f4801b0032005c00a85eb040a08544068227184a06bc12281fd0276183c11982310bc617bc2fb85770bca0e7c24889bb1502288c509814316a62fe42f385f509c6138422a83f1008a00a40d5460f8036005c00a85fb0c2a186c1d08293137602ec51145eb8c1e089411985ea8c1f184411185fa8bd317a4114822b0bf517a630782330bd1262e05c898a8f6f136428244a1987e14ac5ce443b884a121421d44958f6e1254250895e8f6f1ea424487ac85d31edc4e182e915d129164b58ad2937b09ec41547b798961edc4de4a43850a315a520c29315e520de5698ac5097e2a32418ccab12c612644b6457d967a20c441b41a78afa069a512c171004d1ed615287b4939b2b8457682a115f114f629e842085e7310c3b041db85e6296a0ebc1d703b620124e5cbad0a5909c61388bec920f272c48389cd05f2289251fc4db15a11dae3d881d90ed50d861b08b2285d70504175842d19ad28f650e8671845619c250ec6df0452214250dc3bf0c19286609f820290070e54401435786ae0212418c3ef1061042e666810b190127fe5718a93097e2b6a339c673164127e669183e507c61ca2400c7fd100a065c400493f886a0b8c26a482d869224fa408cbd504a1190e01e830a89271224212849282d70a640b543fb87f6190a3bdc19309a11c0607787008ce70c7c621408f89e22e6a045c54516b62ed2044c08f0ef6022c044882c811f1ab431a808f0ce51c0640882290d1d140e6c888468a032c2c5ae44ff89fe28fc2808a6089ff140c27f8a4481d703ac0dec1bd1a8608cc38049ed845634324abc9551a3e255a4e4c24717f11b2e4e4874b024e1b2a4f5c6cd025218ca4f3c1411a9119c6119867092eb2124335c22b0cd507d612381f490931b5411488488e2f14c438b48738a7225d2192c48506491ede15587b68f270b5c3c9402f887200ba34fc54110e5146603a85188b3b15042ce411181e604421c9c69f0725102e2058d8a93ab1274679431980160c64057480d8a52086a3e9c80d0fa60ac415482a31365203640689d5057a0ad44dc49d595aa0b0c4d7480d901a2b5a4e8c093104927260958ce69363135c68449959a0e28124c2c3270a1901860a6806092ff1374481484f999e213a4bdc25919892156212848908b1203642a8ae6839f073c581823e843f203410f822b112d25ae4bd896b09be25b24bdc4db09ba25a24bbc541071525d621484df08b5105e20b8a4092830b6c3a4893f86ae026a192c425197e0c94627493d89b62f9461041cd89a613340e684f892073024282444589ba11122ebc36312050bf61a48c03076e0fcc0d98b9700f6175c13282fd031a10845b88c691a6e2f421c2c38b00f20e1249ac21912672d5410d41cf839e056a08dc11b04ad24a626e80e48b7f05240fe45238846148c60384ce8adf091c2b7455396de134a072c5bf0aa501a621688170fe2307c0d8806881bf037c072811d0799244e4d982f11361241e4e58a1a9207338414548ff97220a5a47ac04b184520a60488824811b0234414808b011e19b2414c6a7011220a2479cd790ab31564610458580fa336211bc4c30b0a08da443c07b01c10bce4ea82f314a5044603d811101c1027604e888691c3318c1fb849d092225721fbcc6311c225920f0c3f703c1238621c8c63120d20ae415849d1a95234e0cc819f039a2f7a0d5c1ab0879231e49f8940913b0d1c1a580fa89d313a45bc4883976a02ac006487388660a5423b4783801602623bec77d0f05117e149845e90b7) (q (ReplayFast.packedGroup 6 0xa06112828107c20f9c43144a98466089433c83e50c49124611285ff10da0f84382444b87ca0f8c3904031806219da08dc61d02362cda217c1c519d90a0638183df0e110836668874a828f051c42e83e70e09051e1f283e30e05002622583e5085d001e00480070db2238412981468013001c0048491093a020400086e683d71d3c1f388e2816f14d429b8876801302dc36c84830c8600240f5814306e208020f5c4910952001c04086e0816f124400380b7041a2b8c39840b78922127425486d9000e120c2aa86f50ce62c6c14081eb0f9e0f04099808d14aa295c58b80b68ce719cc6b846f58e262452373c22511111b8611287888db3124400380810456202a343cc030f06181210fc2250d0d001e25180070dc212a410f86d88dcb1b9439383d90e851b961f383db11b1087e129821e821b050c08646d981021b62370c49d000e29f21bfc7a5188e26bc15b89b8800f1554003409d87ce0f6c43040078c860dfc241842b000e343c00084a9010202740a182250dc11b8e08e84068dc31b841f38780813b0894040864300021b8c1f0809c8dc708ac37a46c986e207fa1c2cc030c0a0a541c24643893a020432146638e7e0f64390464787b623521bfc6c90cc6191c04084a909460dfc0a186d9844a1e32364c663043f0204251821e86ff0dfc32346a587ca0f8c39346638c8e343c33186a48d4f21ac1ec885c8d4b020440381430952367a339c3e507ba1b9a331c6470aaa000404082250bff0f942ff46478102191c32ec49d09463372323c49d044a0204301c86f07ba180a321c2250c4308cc34046038aaa2212285c3b507521a92284c04d03dd102e205872d07ae1fd21e4c1c703090516285809a82032a4c63886f88103128c4108081028a08ac30181451042120c2a18153079210ac284810101f5114e68f845305f517f608085e28a13128c4108145010217f428486038922094c42545fd8946051441080810a12124436c45f3972e341c54645b78ef224441d986aa8a13120c21581530b3a1e142f1445387d217ca227c3d707c62362225c79107ce1b92217c3e30dc505160408145028d0dae217837081d711345218527126a01e40588055023e03aa0a3c4a9094612443d54145890620840a38081028a08ac1b54147828e113c410842b0a86220c6bb844b163e0d840ff444f9042111e2158614828f051c223444b904210ac2fe444790420dfe2158a32866f10ac54f428797d235120b8c22b02e102062aa8080845b0f6c1f388d6841b12443d741f981260da20bac42d0f09003e30f866f001d05c61198662801f278c4e28a29001e28e2094c9e3147203b453140fd97fe142426740eb82b21fea05fc2310c41020e01e85b7088d020641080830c06020424181431636113c100842f06e20a1a040c081092228c205bc2b31321029e2a280b6811b03f409381290d91021611586f6810702040fc88210c0608b4005829b0002020c099863b010a01fc0538079011a050c05f8b7301d502fe241877706fd02364108483045a029c005829b1226053c1068571003e05d401940859042120c30180010102020c225813303f218ec0428143013e114c05f8023004a05c419b879f0a4220340168b9d0119114e248822b0cd908b624182f2810b07f44108483089e19743018913029e14ac04081f908a60004041844b0c76027c0428ce301ba1004046c22d09220232301c081046612a4248864688970a145eb873c83f3020c04088210002120c30181f901560bce2f1861b089507e624181f905e6113413181ea8c072084261c4c30156178c21786148987151449a44538906114c14085e281070204410848307820efc0048285148615142268b810106186c0558cb300f624d44f385450432022c59b85d2819b1964066437f8ae2007a0fcc42f0ce507ae5e88b1903d607a40f38642810320842158a9f1042351c040848317662ce43d9408186fe20846a38d0f0856150c0008483050a0a041dc839d03f203ec5128883080235dc040813312f2298c254860286ff20846a3842b0a86120c6bb87850dfe0dfc10d442991c61f7447284df0852353c261818b11310d161a2876f11ed0e8e57388f907461a9a573c3ad072a1ad2571c3e30e452b6e5a1878493d3079c4f44ad58f3e190a410c49110411b1e36383a70d49208624e88210da128c61158a30958b01fc10a49ef87ce23124a7c94f07ba2452116c22d13dd0c6e62e831b0af92aa61f1890a89a30664268457d86921d22116c66f045a15f23cfc0490f3d2a961a4852c953f17e45f546bd8d7a31024bccb2312f219ba54ec24d049e016a54bc0b100f207fa427c52b109e0d9a2d1c5a30481208e5af83049043208c41048af87ae0f744574821846208cc24e8644871f14ac237838e8c0b0a245c5437f8a560dfc30245d98bb2198c1d188208bb30e541d6866488f311e423d84330bb1208e411849d0cd52a4e1f28c6c8db308b436c4a8d87e630da1b8c0950bc50d161d183950d4902861f78345042e086c12280a106e10d5e06b8356802b024c00a4a8587be0f744624a8190521eca411c1fd1426120c2a18153043616a42f188231722181253ec4a314f308cc3694a6f86fa0b42389c71307ca1d1a199c3330efe348461e4a6d83fe284c2c28a6d103e205c218809514c129b62c28d0a94d70d4440f41f38b8a) (ReplayFast.packedGroup 6 0xdfc58e831d086a2caa1bfc5e5099d0b165708add058a26d2103c4711721044e0898209141212fc50141ab8356082c1038a108357281c53a404f809e06aa113c22706fd1c2e29884048e132b844e380a905720c4c57c470782862df45d74703841628aa377c6ef08f90a5e14b87d28de711ac377cb91165623fa1bfc37f13351bae6088c0086ff265c1508998844f089c15c82ad14f5089e1138a7e85d30dfc17446c381761acc1fc46b793160fe2359c2b9054e2882357cc4d137d1aae5798ae5097e2a52353c6a7093224c41f789448d4f24dc1f7894c8763136c48143998d4e0ec41cc86ba8d4f1b3c1d0892a8cc307fc330869988661b22349c4a7091e1eb2348c18b0fdd1a161f283d70e891a0e19488f08cff04dc0ff467d88de086a33cc7a10ce7002c04d466186be14b2101cb7d0405191e1da8c66889f113c361461b8c36309a0fcc28503f10f6629883d9045a325c46783db0e390f661ec83e70e72325c3a0422d845a1c8a318c66107b2199a1cfc3b5073e1aca17ec2fd141918a631483e707b21bca314c6ef07b61f6a310c59b0b5e30846c18c9e8c0722c41eb88a485f3213c61342ef85de0be44ee45c384b2141a2bac7e50d4d0e161c283e307ba237a085c3a90215158e3758d8507ae24e229fc4db139d09ce2fc873c800b1c940028225046609cc1d4867884e708941198005072209cc29f883f0cee1f8c1f3862484e7089411986810a7e1f8c31286090ca203043418273141a09dc41d83db059a2e5c33e453f844a08cc3ba800489530e7c34983d90d5d12561cf869288170e7c3144005800a15d2086c795174e02de049861a805330f430b877e800b08940028225016e001c014840b0c0614fc2548609018204342e684950aba191c3398d8f00320f9438844a9844a1824060840b005202dc003810d0b8e166c2548a0d04ee308438989d90e1514fe2aa840a892b0edc506883f05fa0272205c02904e50436614810c8053089405b80070c1203040148b47092a180c60285cd0b8a15745858d8f0a7e2d1c5fa856307ae22042058d7c8ac71ef41eb87c08a7f158c42c8891048e341224ac555005308940148d8f04660f7433f410d84661a0a014c007044a18240148277021a1c5c310440b9102136443f438591920f7c487421f8a820d1c1db8384816f1c942058007077a089430480c1016e15242e685ab0aba14fc30184950b86087c11981af0d05125600384b1163632845768001092a21a414988708c07284c304453f800e182406080b70a9217342d585c70b360894205853f1b1e1c6c301453f816e14fc33a8d8e836b079c0da45c390f621dc00c87be892b0f941ee85550e11027604e870307b21c1a014c5f90051102e30482250c62102c05b80070a9217342d585c70b3617e404b810d06d20d9c13b83bf092a30842aa853e892b17342d5888b0aaa12520dac1b503762c0c2e14631881602dc00385490b9a16ac11282330cf61a1434181af043e1554139436b974e0dac3ca453f911a222444581af10e91256447889310f212462128ce4871f149c1c7448d93aa12521b0c26706c10d2e1a58d628747137c42d439787460e5a0d7c53f035d102e0608608825733c4316812b0e8d0e9e09d85311b250c6e34c83e70c610b9e2be82e700ae2f6c18d426184fa09ec34840c19426123422480c083e709f442e40c1818215540f940c184c2030407884a8818309840f984af000e1244060839d0776094456782330c3103062578007074e0f042a0819f1532102c1a780c0874f08941d3426197e209ca0f9c1f30a86054c10b821b023e2a5c13081f383e6087a346c91907ca1d4a345c3a9076a1aaa0f9c1f30893150c0a982170436047c54b82618a86054c10d80ab03ef36642f141f38d1607dc22480070a62152411285cf0b0e171c2bd81f30d0a222c3e2814b04c2049c38741f38b9a157426d81f31afa1f0a224c00707220e4c1cf83b50d661adc21384db08921a4c32ac5f903fe0d9411bc095131907de393839f076a1a3433d86550d661adc0fb824b0316136c21382368e4f001c2b18725844a00122b1cc9b17e607642b1468b8aae0d5c536868b000e30142e3859b044a1884002871b1b1d1a2e1d483b50f8e142c35486790d16062c29b824b1b010d5e1a38c03012a207a060c52d0866205c06083570bc51c1638283e507ae1c1a382c86b07b61c12385c70b07b621f235cc93b0d711c8604b8a228deb091c64d440b88161bd449d818b115d1bd635c818b11420f5445146eb9b0a242a35cc905121d198e09382608c8f1ef41f286ea89ef0d2c2f1420d99a208341f388de84e70894119862507c219fa0a8c34b06e1000e0a8800309ee09ca1a6c0b30b720d341b343b38cc60f9c32343ad900623ec1d686b8874f1bd41d383b30cf11b6636c87af15c51bfe37f873307c61c9237fc3e507ce2322352c6a50dfd1c4e43283e70e151c3647383e70ea51a5e31683e70d2d1bfe46583e70e690f46120823f01a2064402d40db81b615441e846f981b60f4a0adc15b03091bde69488c507b22402370c8a507c62262225c44b0dc102de29980b683f314ac0fc861a8deb19fc1d6886c8dcf2a1455488dc8dc327bc39746d98f5e1cc2363c081044a08cc616467390e20f9438646438f921b1a2ffcbdb03fd048e091811f0719164e290859308f5))))) (q (q (q (ReplayFast.packedGroup 6 0x106433e411383fe02541b88a1304d62e44502854708ea072c23581dd0309023e04781fe81bf098439a408f811e1c1c04786730516006c089841f01bd092e5618a8b097e2b4206fc113011e19fc00d809b082a196406f411382261f4c15d808f00361554259846108d60512089c08f0226286409f8b7c843f127438e41478492051a089c01b083a044c0ff41378c5a0f6c35f4113811e1c1c0478679011e0ef4089867f00361064268830f060a20641ba8bd08227023c089800513f1044e0478137077a006c06f81b307e601ec00640df84a2031c061862a8197128c24e86d2818f1c1412583f4811f284c0ff80cb012a13dc1b2898d04a60a24015826904ca023c47a8b710332134c00282511986144c05dc0c7142202ec4d440c7817a031c4be408f8036032c04a84f706ca2634129828904ca098c134802b01be0d3430f85550c32094408981e309a6023c0cc41e3800a330a06fc0950196006c1288a0d131a172c10f80df0c3e18642aa811391c212cc4d58abf05622b3a06fc5d1170610842aa8606819707fc00d841d00360edc1b1835f012a178c089819f083200142dc825109a209ac137812501be14b4359854708e20d6423581851032032a089c09503fa178c00d83b70b720d8c1af85e50a5a151c0c68112813b088c04e418d8a5a09ac23883590de613544d0818482271064268408d8c0e0cf402c81990c4900ae306857c803700ac00d808d000a1c5200dc08d000a04cc2ab801b03fe046c095804b0046044c30f8024822707fc04a811b00aa072c025803d0046078c0958005026606341b181cf030a146c1df830f058219f4012c63507c21b3a00dc1ff012a006c04685e30bf215dc0028d3c803707fc0fe86c90286155c0468133004a2c5c28d851f02260efc0058251000a29ac14b80c30cb61a3c36a86dd0db6062c00d4113801602cc0578a6b00aa056a012c1fd0d92002c2ab808d000a044c011802502f62894290802d0d321bf42ce86ee82270d8c0058133022613441378167077d0a5e30c8379009d044e1b1825101660dec089401b8a72006a140ca0f017229220c6c6fd0cc104a6259815a8227144c15c408d811a00ae09f81130056155a091c6190466144a061c123018602e44be412393f602ec4c4402b827e06d4257802a8227008c5b9806d03750236140808d078207f408981ff013601f403d8ba9001619fc0a1871302661f3c0918401031a2f5402485610046187c33781290ca506363e783c1013601ec099872f16e60c02091c7cf0782050c326812304820a641638b170a3602a2046c1fd02860a04389811303fe19fc1e0809b00f601f4005808d17aa012402b8551067e15840118309031a0a5a046c2810f9e07f40a1811303fe19fc1e0809b00fa01ec5d4813b0266023432687310e5d023609988e10966299434d808c86f30de424487ba89a3094415c867d0c310a6614c8b8717a20164268411383fa050c14087130cfe044c38885e303fe01ec3e783c1008604cc1808bd50092015c08c8023052d0c0612882c7162e187c30c89d30ca5044e0fe814305020f04089867f0f9e04cc38885e303fe193403d8301024720443ea812286030b1c18081e983d200ca163c739058e05e40194113826607f40a182810e260ce433f81ff0f9e0f0408984310c9a051439882c708d61f4a398c023004a35843984739804a00ca089c33911c212cc57c8a65145602e408942818d921ccc1408d3c8e6b1b5411286808e6709fc525419d833a1332398c717077e00ca38dc00b0e351cbe1288717077e187c30c872e83bb015402481ee839703845ea412b83960774120408d84a204cc30c8a4f13d604ac0cb808c8e5f10043378acc8e5b285405c8a4e899f0664267471b85c6049236bc44b0d4a065c36c462b98ce0f941eb862a8d8724fc598800c8d6f14e44bf454185b2134a252c5f90289000e2c284a50a821934001869e8d6324641eb8942895723b41f3875a871f0e3c255440d9b262f8436b436d94562994576840d15f60db405c86b08063289c5418a5f13c2082c05c803087172e441c542c7858e0aea357c4b314d61322302c3b7141a2c7c302467d8d861ada2e5c3b7141a098c302446f886a14ac2f283c1014d0dd6255846108de061218ac1450cfe19f2180c5d5062a0e32163c30105150b061ba8994857f059c17442bd803e172c15dc2bd057e0b1c15d82c1136502a60548c4d18a21aba15cc72d0e360a9c15c8aba8e5b2acc4d182ad155d193621884ab895629ac2f1464988621e9a161c6490c990af615f82c3057a0ad44e142c3936e0b0c56f4727860a2f4417447258cde2bea391c9c70186272c0528a648e431c8414742c597ce09d215fc2c5057e0adc15c89c6857f270415f8af88e37269415089a68c93192464d864a8d9b299434dc0b914551a564e580c7017a261a194c2650d910c1e4d0870e82270ca4366832b0d290426337869a81970c2406583070212082c08943078612219c18386888d671d741ed894a8197241c394889f0fc2236c0c580cb13e50fe61fc86b30e351c7636f84990da91ade4c786b701721c6e4c189808d37100457d432986520cb434d47178c760e62389c28b0e23002c3e64633841600c2313c61709a5189619e83170ec225c2267c31d099d07ce0f988648a6f18cc31686350c4a189c29b84048e1f) (ReplayFast.packedGroup 6 0x6761ce83b9156a071c545413f942600b2020c557003e094400d8483095e12c40ce8041005a001409f828704ee2fc4132826304ce367428d830b006e008c0da8565054a11fc2cc8b0b102a0f741e683e912ad0a961ee8954850f155c09f801b0082007c016800517e2146c1c3881484732ae454781c784fa04d209fc01b0aae010400f802d027d06d65608acb055a26b209fc00517e215b2016c00b17be08fc1bf82e300590106257813e805b06640258055008200b20cec513000a2f7c21a84cd05c62fc44604135924a1a4445541299976248a07fc91509ba2462057c5290a4e09d2016c0e7026a03fa00fc01b003e092401684c904c60a5c0578515060902be1318287060900b600d84c90036007c124826f17e204a40ce881d0f160014289881d04da098c19082510002028c5588a89015e0a5401684fb0baa01040e38ab313ae2a6c17881a50fc1067632b819d027f04fc0da41298036007c5f8826d04920944094800509e6144c14a80af847202ba094c01f04c604a40a187f082530a9400f8473025204fc4894129854a006c00f8bf108e609b4190833907821f3c0a38063063211b409442a5803e119c259424984d6132200fc01b003e09242ab850f0a2a0c2c5f882a485572af456382ab159d097e527825f15410a965b988ee852f033c145c4c9050310d413cc8d30a81092600d801f09920b64002826517e2144c2ab825107821f3c55a8abd05420a942878515159108e61e683d306461b8a104c1cd00b2133a037c04b009a13e200fc01b0412094400f806f047108fe21a819c84732fc4000828f0152088e58b813080df2fc428884b10f9e0a3c3e98023009a01ba00fc223003d089e0e381ee803f006c1048bf1067204c400f828f0046050c2c68be88447006c1048bf10672087c0bd81fc843f1f4c129828e8413006c5f883c083a308240e883c8841313e4284815a818f1eec28980c704fa14c441541158fa605ec098406f822a0ce419d851100de02a208ac7d302622cb408a420392360f943aa41f38cba1a9a0f1c1d91081076e23d85190309051e15e860b030904c60a382af02622b7c1548ad8839729a412f8aac828f051c4e6417d89ca13b408d41478f6a2b741558ad682630ad41518ae88253238414789cd15f22b845438bd105de1c0c0f9412783b20ffa092c17b0de61f4a08ac17d0065044e25988e1148902be1dc839d0802159c56640a3814602bc48d40ed8d0a24241ed873681c3144c1d480c68197110441840c7848e092442940b59aea11044b440af84f209f447440a384f609f4466408f86961c6c09282dd18e9017638d85e280931b7c36d81970da901162d480b280631b1c5a9401d94ce097c555401b803601740118b73165a01246b0806f003a080c09f814302f6155438980a3040601142ff813b011e00c41878146811f1864057401d80360174596802300de00740268d6116e60124025806d03fa050c0bd8a250d9217e4005857706ce0d9413b832904c609a4307852f027e04ec2aa8421008a023c0e58b97006602d41138208816b0e841da88d107ce1cea047c1990056134c5bd8409000a1acc677851307ee20da00ec01d040604fc02e802300920074101817b028601bc6b08b73165a006c05185ff040604ec04786190aaa02be29b809d149e276c0768a36811f028c04783bc814707fc52d8bd4811f080c02285ff0366023c389830e811f0a3c0638030808b16a4057403185021cb415b8a0b0172291a00ec39100ba008c0378d6116e60124025806d165a007400d83b7016a00c40fe81ff17aa08fc509813b028605ec5128371012a0d7c1b180e1033617d421a85550b660b8c006852f0a8e09d41f4829108da011404e808f14ee285431989da813b032c38e408f841215242e385cd0b8a166c2c585910596023c39a40458226011404e89070146126427f81270ea9028e44b80a3126d011624e84a311ce2234022892e822708cc04e89070172076a04ec22310cd023e21e827b17fa092442f403180ba008c5b9806d006204fc0dd403180ba008c02485ff00360edc05a806f16e6012c59681fd03fe050c0bd8a2503320dc41af83630aaa0edc60b8d610822317404e8619026e078c21a84d31652087c55b8abf054200c202ec08f03fe04ac509801b00ba044c04d807b166e2f541208551022a108430f85550c0e08e431541138036155404781ff012a07f400d805d0bf20d94307837104c60ca42bb8143142604a40898130844f082c41581ab0d0104c613b81310c0e072c20a896e841712541f3840a8263108400f83e9090612cc2328b9b000a1b7436f86d511e61a22094c08f03fa17e402e81ff06e215dc0a18a13012a0d943078263065204ac30f8113826223d408d8b67003e12cc2328b9a80bb023c0ff81fd0286284c00d805d01360ef403d8b3717aa19342aa805503ba04a202ec01b0aaa006c20e801b0822023c0fe8a1300ba358401e828b03fe0d8c00d83b70bf204ac089841905d20fe460b81730ca6089c10583e70ced017600d841100b9082638e869d0dbe0cac018405d811e07f414581ff06c6006c1db812b0226106417482b907f205e4104867b04b2096c02e428b8036155414b8d6117260a2a14bc08f1426006c120828b03fe025447a84130222003408d428b811e07fc00d812b082207fc1b183b70226)) (q (ReplayFast.packedGroup 6 0x15242e3859b046610320e7c13b0a6207fc04880810a92171c2e2859b0b2210f42218be10846149413b83730992003441482e307d209d4148836f139222b20e3c7e907ae1fda0dfc5310a92364c2e3859b17c2251c1eb891c835706a40df86f6835332a41eb83e311ad0676299853504661ad20cdc5490b8e166c0f2843c8253000c09481530cfe314a094c12903fa07fc3e6813b00fa01ec1208b37048a1b5c0c8cba9031904a6094818d846618aa0bec3030f6d059e212845a82b70c8c0e6413f8a66364a094c003010214c42a485c70b8a166c585813f0d4a1a340ad891f1152091c61d8b5d07d2135c250812882b70f943ac827d08fd04fe29885490b8a2c2c2e6855d02ce0f9409f84c5048e30ec0a3817d0db104fe09f815b114d059e29885490b8a2c2c2e6855d02ce1bd4262824718761b643ab817d81962d4a0b3c13f0e32056e26e8d7c828f04a46be87cb098a1faa09fc6ed07ca1f2a098c505025f0c9c31040978692025c3a4412b85ee2c12092c73306e1048e1f48a0482370f54362411392c623a44af81a9128904165e88a05063e0e045f340f3966e037c44340e19026148206fc055033633e2068c92107ca1d6a065c3e909ae1282062c8d107c623f205dc6dd09b61b7a059c367176214a46cd40a997a208fc14c408d8dba2c5436d407587222e2c38b40598c2e1794104404d8196110a022c8bb03161ff200fcb2f15a9006e2b48b17061d000e00f85550005001636680bd018a2802001c00300b207f40ff801b0256007c6d481430276284c5f88045000a046c0258023096623844b5804f011901160548075003601640ff809103fa179400f8da90286284c2648bf1000612cc470804517be013401181771ac2097a026c1fd02860a3c0e78185085e013203ac075015301640ff801b0256007c6d481fd0286284c2648bf1000612cc4708547077a0e4c0228b5f15c21b345ef80de80eb016400d81ff012207f42f284c9000604ac00f8da90286284c5f884b311c201145ef828f01521cd4130825b14a50136509815b03de013403a82bf028d02a61a8852d009e2c5c04e80a90702059c21040a9851e04c41bb854b02f902760ce8a6880b3000c02c84f3000a094428982530225016600d81ff012e02440fe8143000602742a380b300b22cac6b48123015101660488547012e2c7c37885b3052e016419a40a9896602ea04ec01b0992007c00d81fd03fe02440638097028604ec509825100061abc4708045013a2f7c14780a9156d031e1f9800c8153028c37b823304c1027607080c680e7137436d4059844a15d2022c13f0007007c00d8003008a2fc40ff8a1304a616e46d48059000a046c0258393077a008c0a5861f0da9016600d801f008a07fc6d48bf104a6000c2dc81fd099206d402c807301522f7c1c983bd051e028c50f8a5115c202e404e40a98006007c00d804517e207f4509825303fe36a426481b500b204ec26b85b9077a023430f8023162e14f2046c6df0daa1ab40f1865a80e705ec1de861f0d5a0f5c3624059803613240fe825317e2000c02c807317be02341248b9a811b11ec51283bd051e02a2039c059008a094c00d84c903fe2fc400f8003040e06d41c983bd011a358463c8023020a07cc039408d877a090406884ef13a2102463280f280b3000c00d804503fe02440fe825309922fc4241817907260ef40798d6100b201cc5ef8721067a0492039c2450591011600d84c9003607fc04b8003142607f4129804504a204bc046826d07260ef42368359035601ca046c01b025e001428981fd142602340ff80970006094c02280bb84a20e4c1de82ab03222c5c05d412f8866006c0ff80970122000c0fe812f04da06341c983bd038d04be219808d003607fc04b80910006284c0fe812f144a11ec2788199077a189c111412f8866023400d81ff012207f4509812f03a231dc31380a883a306140ed89a10c4e0452097c01b03fe025c00183bc811b006c0ff80970006284c0fe8253008a09440bd817307260ef40d5812f000a0234264412f84a2144c05d8688811b006c00f82510006284c0fe817902f607fc04b8393077a00cc097812d01221bcc4e88bdf011a087a0e3c177165a0944019419184a2186404e8ace80e709440028513112a28fc44b4003803607fc048807309920a540014073803607fc04882530d5d010649383d71299007e00d801f17e207f40ff84c914260244078843500822f7c2ab837f099a064416f86f100e6151c00f801b17e213240ff812b142603c421a8041099a06d41e5826b07820e32039c26b095e1a7c2c9847b07760e7408c807302de095c01941b581b20d5417183d2833b02e4517417d945a02e4533405980b233a2079c24101e600ca09fc06f00460742020c01f0036284c07884c90082155c0be81cf027e0b6428a8517061600dc653413f803e006c50980f117e207f40a183c10082155c273828f027e3584011833b057504fe00f801b17e21f3c1e081ff04820f4407981e88083143c2ab401f80361324509801b0aae000400f8041027e00142898251033e0674132826304d206d45f88d9d038e15941528489106e2fba0e3cad3151e12241528134836b002c34f847b08ee07f437e8a25073202cc05d824b0db906760cf800504a22fc458d85131b3a08e40ce869f0aca09f41528489156d) (q (ReplayFast.packedGroup 6 0x1640df86f680b30dcc68a8b96808723043738531033500b6001801d000a07f409d8081005a0e4438f85f3010200b41d48646805b1bfc225813f0db100760fe813b000a000c04083930a62003c37b85310a92171c2e285af1616003c368842907c607a448b400f8a92171c2cd8d9317c223ac1f1891c800b00740ff800517e20492002c0170aaa000c002846f0c29001600b801d000a15540ff81fd000602041dd839d001e00b43918a2500c6093c1f8806b0d9900b60ff802d03560422016c7cd14b601f45d4862a801f07fc0b9817b00c6093c1268571001e13242878bde801f19cc389829b0fa5001600e80170006001430a84350d920a2c0ff809b0152081a002c01d000a079404a81fe800b00740fe8017000602041c983bd0aaa07fc14581331282296c33f8401000a04cc102815d02e605ec10a800f00ca00f2002c0050e4900760fe801700060204102815d003a01640168bf10bf2010c02e81ff06e2155404a843502660134200863b077e018c127821100be2c5c0bb817b0a4229c41b64063958a090202fc3f1110e003a02ec1fd005a17e40018bf1003a016400b8081015207bc0ff80950aaa017431d83bf03d6045426b8119024e0dfa016c1390006007402c802d002e15540d588c080b3151430a821b086a02ac2f1402d802e07f40f9801d097a000c04084fd02ba017c1c983bd005a0614653806300960162016c017000607f400e81f303fe0ef4054817b01ce155404885e3005a14443e940e78cfe085410d8b410a4e097202fc17902ee07da02cc19900bd00760fe8017000602040b78173144a08245f885f900b207fc2aa86c9012a04cc21a8c270a5a084c027804d080219bc00e404d809a003417186f909ce101a02cc1fd0412000c040801700b231dc512817302de07fc2aa8bf1026617e404a855301ce13d4200801d009e19ba104c1fd144a05cc00180170102082430a855508dd082614781f6840f07fc30a8435025632cc208846e83ef0e4c1de870883df0a242f881ee834b2a74120418f849e188a09cc0170aaa1c7a02fca8713ca2a64553805f027206940c741f396ca0a340f7c617047d003e200800e8243048c1c1821502422e6462e41eb8a6215242e28b0b05a6091c3c741e58bca09e42f141478bca1852091cce30ba60f3a073c5e305c6154a026c5e513fa178a00bc00301ce048c00180e7009a005c0ff80950a8a04a63078347025101660ff8095026d013600b80e7072217e40ff83710aee078c02c80e703fa005c1c8800303fe025409d8bf117a609dc1948a050eca0e7c1f4819d009a09142b5859880b307f400b800301ce0e442fc81ff06e201642bb814703c708cc254414797e20e440ff83710aee025400682e30aa20c441e984b3038e051c1c141c7847a1b0a0a3c3910102289434a820a80b302542fc805902530e441b24127946a0e0a073c00301ce150c0a980c108620df40fb8a6e81cf005c0018081038e13cc093854501ce1f6456d85e3166a2c7c61c8b9109661aa44ff82a30d55039e00b850b002e1a2c0018081002e071c09481fd0276049c0ff8091028e1514279839103a21df42c283fb09661f1c35480e703b2136c3758a3b034e0f1c45941d1832e0d74069414786e634545cb87ce8253071c0018017024e07f409d8129031a1e4c21b837282530e440a385f30251073e2e98bb4824f2f2c09341c7802e0e4400181fd03fe04ec09386150b0a10d405385e4824f0d1427583ad024e0e5a0d5c1b50991051e2db85730efa049c321412b80fa029a094c3f5048e1b5a07fc82900b9005e001801701fe048e2a18153018210c43b340ff8006005c5f8808101fe07f40ff813b024603cc6808125031214c42a485c70af61b945808628824703fc0ff801703fa0dc404a813b00062fc40408129033a091429885490b8e17142d78b0b0256051c5fc82d70245067606f861d029e0e0a0a3c1eb0852353c1f38750825715242e785870b8e15ec2cd8d93081a2f844b387ff0cc61d5a094c01703fe07f41b885f9012a04ec0018bf10102179409285b3001a0b8c613852f07d215242e28b0b025207ac65f870c825315242e3859b088609dc16240ff802e000c0fe81290256020409d8bf103b603fa095c13b17e202040ff8095025604de2f28c26825714c42a485c5161617342ae85c70b36051c221803117c2108c1b882790dca18a4095822c825307f409d8003002e2fc40408137025214bc2a485cd0b8a157458581d1028f1b440f28a78811f2eec1a482890be2023a09bc01706922fc438d86c882530d2455281291a2a1d22094caa517762d0c30740ff846604da018c43d0b3e17340ce8548802f000c2248003025207f409d81ff012200c42648081002e052c5dc8c050b9a157435881c71afa078c07f4017810217940da85310a92171c2e6855d028e1ac437b81c7002e2f7a0a3c59b08862f8413b81a905b2155c182832f039900c6001812903fa04ec04081cf03560a2c0df8603180a091c0a3803103c70f5c46341cf8006020409481fd039e078c60285c70b9a17142d7855d161607bc4ad88b70dea25720f7c1e512c207a6414845283cb131426e8d7d0fa1051e2e28b0b0b9a15740a3891883c704a400181ff012202042d985270992003413c83e903c62c3460241e398761b820e7c13b0102073c0edc53103a3) (ReplayFast.packedGroup 6 0xb5c00f4041805a00742aa8a1303fe04941ce8005013619fc09983bb14b601f45d484010ace28a453180b902361b3a016c01b03fe094c509801d000a00b45f8840309920104021c02f1772246c1eb8944808317945ef82d90aae07341918317077a306407c8420805b007400d800303fa07fc509802b01e620a459b807b0bc60b5c1e680df000a25ac279813b04a619cc03f819d131a017c1228049005a1e7c597813c805b104c47084b3013900ae0028a1303fe0074092809b14b601f45d480ec80471d7c1f089588037007400d802d0046000c0ff82530a8a02440158555099216141e086150c1e30e45c8806b0716332c1868331015a20ca015c045000607f409d802d04a6008c2a28a13000a00ac02083dd12b2254c0e88954808300140168045000607f409d8a1304a600ac011805900820f5c02140458036284c145801c804700b400e801b000a284c0ff825303fa024409d81e5004615542648815007b20a416b83d3079a05b407b8b2f0615008e4b58023117e20144b2896d07d6091c4fb402392d600f40118045009625a41f582470b59012e63d859916161312022c96b007a008c1238801032e062c4b44023917a1f5c0118485142e35f201ec8bb12be1ff401e89628087252445a87f9129600f60ec8578805722ac0158920805b2fc400dc02d003600142aa8714805b006c01681ff0086000c2a2801d142600f2021c1ff012a00b409b8002805b07fc00d801d0aaa0efc02f401b800a00b450981ff003607f40a180ed01a2080c04d80430cb21fbc493855f07d2076424289288087026c41686590e920fa416680d107ca34b43ae401b803a006c3c986c8803707fc0fe801d00860014016896b09e6238425985b5046e02540018a130756006c20e804502de072a021c14306d500b600e800503fe010c4a080ec80571fbc48d8927124a076424281a6804722f445d8c7b117d0076002802b142600745f8802317720cd2015c0230006284c00e81fd033e04ec0ff808704a62fc4002802b066a01642b6402b851e028c1c983bd152204d401680b50b42163c1ad83430189008e00e8023000607fc04881468047008c00e800504a607fc04884c9009a0cd2011cbf1003b000c01581fd028600740118059000a34f200ec01d000600ac30a8545004616cc06e824309962da2015c0051a7a012c00e81fd1426008c59b80dd00060674122818f03fe0fc40a1813b000a1554279804912d612cc4708a2f013a02f4596841d0055012e0258064809b0b8c2d9800d051e2f9c057404b803a008c41481ff012a1b2402585550099012e011801d10521b2417183d303fe025400181c700c605340fe8005028604ec025875f07ce23c2025c07501a612aa015c9cb15fa01cc36f4023803a000c0118a1303fe03cc30a84350d920192011c0051a7a0014001801d03fa050c09d855511c212cc01182450dca0ecc0cb84aa804700140fe81ff0482018c03f8111144a013c661401d804600144fc80030a8a01740ff809501fe0072011c00513f201740018005020a07fc04a857d04a600ac50d836301fe007429781fd00460534109820f144a05cc174857d059a106c041402386c615f416683490242012c02a88f500462f6c1f88383079e0914207867d0119020e0418075011e12243ad40838106023e1f3869d02ae030a041c75b07461d7203ac8e907ce1d5202ec00500ba07f40a18a130276020c69e855500ea02d42cd85bb12d623843728d7d0c51020e03a827b0e520f6c46d4075993a044a02ec05d00cb00144fc405d800a35040ff8043800602542f28a1304a612cc0214045830a07742f083828087010c267804b0382329a021c14f099d00b60228962803b0b9c378857c800b284c1298004802f0a0c1b84005802e001425780c10006150c0a983fc800b00740018545008607fc0028b3700f6178c61c80170d8203cc5cb87d9048a183c040802d140a01d4170402d800a2984021401d800a010c06f81ff166e01ec2f18017003a155436080f305ae20a400fc01f0799007600b8555000600140fe801d17e214c409d80810c7600b2021c0050006005c021805d011e2fc42a281ff007b025401e88090bc609fc61c830c807b07fc04a8bf10a8a178c13f830f03fa00f4041817300ca085a047c0170aaa000c02e8545002e010c04781ff0122178c2c283c1071601ac28d80ad162e1ddc2b8408f80ba000c1e081ff0ce604ac04d406b9872208a02ec0170aaa010c02e83bf0ca9017e526837080bb005c02e85550739017600b8555000a000c0fe813b010214c42a485c51616171c2d781db129e158c4148453125a25442b788b8808700140018017003a010c2a2855500ba07fc04a812880bb2fc40408d39041a14c46cb4043808600741c88bf10bf20d9c01581e280870014001801d17e2020402f813b00ba0b3402183b30afa023a021c5311b26010a02fc003000a007429880810a9217342d58bf104020174166809707b2010a02ec5310a92171c2d7859b00ba08cc34b405d8086109c26384c105f6087444d818b0fbd010e119831a805b34e46c9820c803b000c00281fd02760074016804300ba0164285808103522f842cc82331616169435483a90a9a0bec1e186a080bb010c1c880810efa190c4608be106e605942cc838504de332c58583e90a99010e04085450086)))) (q (q (ReplayFast.packedGroup 6 0x2a040354031802a07f40ff8003014e017404d807d0fce0414018405d80ba1b22053c015008f000c05b83e70171005600f8051014e037c00a80a7010228c42aa8671019605c41d4827d008d032e2998a0d04ee1374065847f088a1664154807710a900560538051003e005406fc1530b3a03dc2f1401580e2040c5188071075e2d342e3859b092618bc2e6855d0a661094028808101e600ec06f867103ce2f3409d8d93002a10fa06fc32d18f6323c28640af87c206f202bcbb50116015a053c01f00a2029c0a980af122500562f3827700ba0052057c081003e172402880a702a6150c07f86710276301429885cd0b8a364c2ae8b0b01f1029e05385550b9228c421280810ce233342e385cd0b3616ac2ae80af0875029e028801f0102029c06f854302a6155c07fc05103ce0ff40c083a70bcd037e00f808101be01c451880a71852171c2cd8425172a18bc1df8a4d05362bb414980d3026617b4532405784aa174c02b816a81eb08ac37d40cd84e22e6a060c2310f31007e00f80c1087212ea060c0c10a8a03fc0fe813b03fe007c0408531019a03d432687cf021202b402080b88213364c1f187ec820b15140ff86730cfe24cc41240cd887202544b984b68183007c07f8105073a07f409d81ff0a6203d42a180ad008226f405c4031873a02041dd87cd0cfe04cc0188bf9048a08540ac81c3006500c61f480cc801f0e7460285c51616171c2cd853101720f8c007803117c2030447c890d0ade229a082c0ff03fe1b245f8816101e903fe00f805081eb10e400f84b6815b150c33f87cd18a601f4231852c806b1db426984ef01e9007e01a8555087212cc0a98035003e000c0408671015a03fc298810502e20ea433a8c050bce17345df855d031a20bc07580e703260cbc2fd41058a6215140408649042e179c12280d081ff000c00f803502a604ec298840502e20edc60180d3013203de0558c52815b000c040862f01ee02b41f18171076e0be207bc0030c5e09ec19584390276110c2cf859b0b9a16ec28284d7180a0f8c29f839102e2179c3438601173500d6001803501bf040c038403581be007c001808100e20ebc2ab84af03ce28c460284250a6617342d5803503762dcc0bf814d029e21cc22e845b0bce0a4426b89e917be178c05581cf196500d6001801f0a8a020409d81731b26179c02e80350bc5037e001807101470f7c317401f820a028c07b8439003e0ccc00f80030b92041405180f7010219c406f81d5180a2fcc2e685e70aba261407340df800605c45e6813b0e15007e08285550006172404080f7020a028c60285cd0aba171c01d8439096619c42a1815301fe179c00f84d709e213bc28285fb064e037c069410581ee028c00180710202040e1ee817082030efc06940a3800618bc001827b0b92020405184af008e28c2051c00304f617240408439096619c42a18153065614c449e84e10146179a07bc0030102172407b84af02a619c40548c050b8e17342e2855d161603fc07cc0f90bcd03fe26d813081f314c42a1801f09ae25ec2a740f7887212cc2aa800301e706f41f0807081e3054c629405d80ba09fc16c81b1061903be115810081cf000c3bf82d501d604b407340eb807616045f140e78bf6077c0c98c0c81bf0c3c2eb810281b706d414040d982b6133200ac0150bc503165d5852b018903561d2800c81a7293430940d189b62f641d8812f0bb5032e60285cd0aba16ac2e3859b0a62109423f8c8d09ba0a8422c40c585b630fc39580d901b617ba02dcb5301962fe201cc2db069e30cc5b48b9d023a0314185803900b613a43bd40c58a2a1dec2b840c3869217ac59d40c1821e065429140bf97c214042cc40bd8a8a181205cc233046218f205bc233017d00261188008816b150c21881530ecd02be64682a1189d028e26b801e812f1dcc65f866c811f000c013407b823e2a5a036c9e705d5017621a854080b30a14075404b89ba273a003c00700960cdc003805903fa1fcc04740598096001c19b804b000e01640fe808e80b3343c256807b02a634240c1806d044d001e02581fd015a02bc000862f146219c402c8533000e179c26c805d09c101c6115884480bb025c03885c8800f07f4057804b015a00045188007014601742e48c050b8a2c2c07784c50ce102be0fe80ae811f023c2ca40af82e2020e1f1862e80e30a0c1a383b7010501763f8807100b9025e0fe83b5075e025a056c1fd015306f41f3862e814f08ac1cd40a382ea186a04ec3a902e1025e1158668811f0f8c4f6408d8aaa12e2043c3470506020e053861a80f712b424b407598060d1c1db8783014e0262039c44f198e06a2035c4d70d7901961d7866880bb0a0c30985e306c60354461405988a202dc08b404d85b630fc41381cd0646015c071404b83fa1822022c22b0bb1010e26e85c316b9010604884e30c1e09c4067403784621912016c6f1019d00ae0eb876a803f10c4240401d80061da2008c9c700222792002c641072a18fa001c0050892000a00dc48308f1001600e80050036000c5098253003e18540158bf108061794021402b8006007c30a854504a6284c00e802b15b63454307880e803f006c00181ff142600740168555003e13240788bdf05b2139c28a830b01ee00dc0d2401f8036284c016801d0aaa07fc02080f3166e037c414807b0bc6) (q (ReplayFast.packedGroup 6 0x2d5465a82d080b7086410b885707e1011e4ac83d5129900b64ac83df11e1006e2cb81ae8023003c0018011003601d401685550006003c50e804719b6136c007800319b6287402d8427172e0b3426085b10b12320a023c00f0006011c02dc3d71071011e5df8082805b00442aa800f000600b402f8a1d0036023c03a803906860e4c13e8491008e016c2d3402d801e000c50e801b0a86054c0308cdb001e000c03a803919061664585853b005a2f62030c4310a86054c537402d848a085a00dc0110aaa003c001801b002200b417e883919b6283413b8c03076e2874030808f00be10ec60a859907860b92030c00f0006287426d842700d602643c380d30c5d00b600885550022006c50682770006003c50e802d011e017c29c84dd0876166458580771926059c1228060805b006c1a387e6803700442aa80110036000c033800f007200b40078003143a024c0474067801e000c01c853b0a86054c65e8c530ece091412783f10a5610c41b48cdb04ee025c26d854f0932156200dc00f000600e4008801b011e026c2aa802d801e000c66d808f00722874279802d001e000c02f8a1d011e137c01c801108720d24050862f00ce12cc14e8a408143137c21287868137000c0078093012f155450e40938006003c049802d90720fbc01640938006137421280930f0e18ba049c349173a0fa4016c2930649006e2aa800f000602d466d84270a86054c01c8a1d09b61e1c317801b10720f6c0de80d30722028200dc003001e336c50e84db084e150c0a980390a761c041a48067042e091431c810702462f642d68055038a176c0c585af00f2130460682cd01a2006c0714011801e00440018070802300b40078003002210e40498347184e140c1ef83e107aa18bc0de8839107a0b6c68a402d801e000c008808f005a155a01cc83504521aea016c003001e140c1ef862f012612241f081bd07aa20e41a4802d19b6137c29c8701048e2d7405f85ad0bb604ec0c4818b046a160c0dc81f50f7100b601c802c8127000c007850307c206f41ef81010c5d023e36d8229109901f628183e107aa06f4539883880bf287402f848504521b6a008c0110aae12bc06f40118006003c0388011077e12bc2a18153016601ac16840798cb608a43dc407597921ab2008c003001e0044038c06f04523594423406f8d9e0f7435640118006003c1df87170bf20d9c0358011013101ae03c80f08023034c300862f05fe0ce40088af510360bd44ef40658a76034202fc851090a2132023c0471099016e2cd857f088607ec1ad4053981235f2023c4910b56165c2ef85bd008501162cc859b161616ec021402f8f6e35ec0d7401f80de089a008caff0d062562007c01f0022003c0178031837a01441f28171180601d40298098805f172411582330cca14d404085490b9a16ac00781bd07ca05c41ed866707ce18bc0088051087200c432f802f0bce210c64b8a310a86054c01dcc5300f20b42017c34900ce020402d82db173a2ea42fb80c304b6096437c80dd0706103c22a8416801f00440078081045608cc327802f02e200ec119822b07c60f5c3178667177e2fd45cb85e70e020b340c58cae807705c41158233008a0f8c1eb862f0cce08cc115800f010200c432f814b1742091402d4031848e016c02385e6805f003c11582330c9e004404080311806283404982770076179c17e8c210cce18c42cc802f1616156c38082cf078a30ea01dc3b70bc6293406386308063172411582330cca14d400880810a9217145858031007608ac119805101021dcc5fc82450aaa32f404b86708077003c040803b0bce00bc38080478dea00f62aa8670807726ec02d82470e0100c61158233002218bc318834903c208ac11986650a6a02042a485c70b3601442498b951462108c2a1815302c6314a008c071002202ba016c3471752036c06b85e2802301c4115823300220f54333401180e2040c03880a3001e08ac119808100ca08ac119864f0022301438085c7048e160c5fc805b07d2179c62e80c9059d007e001800f002b10e42df4011818a00ba007c00f002a10e40188047002207fc0018545003e1f3433f810518a6185418a838f0822068200fc4c916be00b2008c015008e00c40ff801f010210e404783bd0726271c008854300822d7c18a8c4c8023007c00a808f010207fc0188393077a1c8c00780470aaa068c01e80e9007608c4008403d802a000c05b8531006207f409d8081007a364c02f83e50181017e00a8047006207fc3e68a5b00fa0642023c031002a000c05c823304620f8c31f403d872e0eb41ff84dd04b202fa004c003001100c6007801503fe007c36480950bf2023c3d9803100be09fc20c8726806300545f88046801f005429881fd027607fc040800f00d62fc404884c9006200f42a28d030c1e033a01ec39d007a364c35c4031802a14c40fe813b0006020401880b880d7003c00a853103fa04ec0ff801f0102029c035809b0cfe19cc03e80cb104a09143e783c117f20fa41c440cb82660e741dd8d930d962992035c13303fa04ec0ff80810d92017c13f83911b261b2c529808f077e264c2a28b91054e2962018c6a3021100a600183e7016d003e00a81ff00622fc404884c9001e155c014851517bd003e00a808103fa1794110839d180a1714585813b000602e400783e3019a) (ReplayFast.packedGroup 6 0xc5d28d3d0aaa005625c81ed005602845c08693012d00360078007174a007400a8081000619fc1c983bd004e17042aa81ed097200344e58aa70c96076431b4015800e003c00e8ba5000619fc1de80270036155400a401d800609cc02c808d077d006e22b8133036e187c1ee86ce802b12e41c981ed0056028455384a7004100460ff8006801f002c003400d954e05a44e3400b8006003c00587a9045e1b52005c233006d001e02880070aaa002a003c00d0022155c00e8015004605043f980070ce228c400f801b037205c42f381890215008e0128015947a00442ab800d004618bc00a87f300a5008e0068011002a1fcc00e802d09ba050400d8bcd0372336c0ea8189091e141c66a8c80803b155c0068031015200540068557003e06f41f28074803710b430a400d802200340f3801b028212c40dd8b73030d006e012800d0aaa004400681e7002a05042588d1b093e06040e4807d00e10036008801502821fcc00d8007003a00b451e862f00720fac26e832b091e14141a085bd07d20fbc2cb8839192e0e940068cda803b004400a81410036001c3f9802d147a18bc01c832b091e007451e862f091e0cac0178cda803b28f400881410fe600b401f8701048e1ada00dc557002a00443f98141005a28f4247801b00462f340ea84dd021a0e4c1de801d09e62bbc149803917e6179a00ec0e7083e03aa00dc0150022006c0de87f3003a01041f28170803b1fcc216804d01da00d41eb8170803728f400887f3005a050414282730f2a2e9c03683910a4e00741228c93198e177401c801b19b500b6518808e803b297410c4015801e25d2008c015001e19ac0168001002a19c400a8051001e19ac00e8049146200f431784dd0a62004427083a9009e05c201ec0150102011c60285c5161617342ae8042803b00b400a800f0cd6000400a801d0c5e02042e48c050b9a1574338800f0cd60144040804b139e26c4518401d805a0054007866b000200543388081001e19ac2e48c050b8a2c2c2e6855d00a200740218a30805b02a400a8011007a011c00a800f0cd606f4298805101020f6c1f2803502e20a1403485e7193600b41228cbd1461011e00a800f0cd60e44139809c802b005402840458176039200ac045002a011c024c4ad01bd011e0238011008a0054024862f00a7013c1f18074809f0edc0438a0c8093287404784dd0a7201e400f807507ca06f41eb883917ea2efc0d9870119b603240c5823a803f0edc41f4015808e011400a8049007201e450e8075011e13741de83930526020c0118aef003e07645514023853e0c4c0114049802215540228049095a22746bb40498072287403c808f0a7613742478d7d00a616f412282470b2e1c0422f814d00c5011e2aa8010808b003c4244041877a02241c9809f12d613cc4f8402d8a9217342ae817c80230144005c041005a155c02480010022002c04284b10c2a10b4024804701562ed4045824f008a03d2024c4b101bd002e020802d0aae0004008800b010a011e25882f28083155c008802d000203bc2ab802d002200040208084805b003c33580108047328418240118a06003c008804707ba0f84011800f109200040de402392ca008c0168927008207e41b94047808e0bb40008b32808b30cc2b883ed01c101061df8272806b08ac6924025801e19aa00ec4ad0856147407d40158a8612b4215815308fa0df42fe401189fa155a005c00b01560d4c02b400f80ce005400780111b321322008c00f002a0094033835703fe161433f8c530a860c541c7841112ed003e00a854300ce00440078439003a2fc40ff80910b7e2a040208334803b007400a80250022003c01a802100de003c0db80670a8619fc10c824503fe07f401d8a2500220514231804507c6029a022c5550142126c02780650d7500d60338015013607fa010c0b10dd1007600a8543004a019c0088439086229bc2968155003a07f40ff80910b7e138c0208a8104e2033401a882709de06c42fd81f10c21007603380150a8610c429684a503fd005601280670022003c00a854503fa04ec00e802100d6016a010c7ad03a215543d8401d80ce00740ff8091002a15142c285e8803b00740088067004a003c21c855503fa121c09d8048803b00540128067002210e42df810503fa017405e4015804a019c008800f087207f409d801500b61554243401588720044033801500c2149c29481fd027607fc0488025001e15540508487096a01140a484c9012601dc01089f5003a34fc18e4021812a057c5ba899d004230ba04ac1c1060d0056012801108720054246800f00ce00440fe813b00b71554024c0a112d6011462f806e802b00440518099004a004400a805b0a4e155403381fd002203f409d800f0872028425a8045012a19fc10a8245045e0122027c695083a013a04ac0fd012a009c0af81ad03821c3a00ac06700220052022c0450f5902c61f2879c815f2fc404d40a7845e1a72035c48b00d5028e21c848c80df08bc36e406b845e1b6a012c0670022003c0128bf108ae08bc0374025801e0044035822f004902863d8822f0dbd026e0b08370812f13cc04b409983fe019a01dc5430075025e4b58aac81270b8c06c80d480ef1ecc07e406b8f460f84374406780220142030c05b03fd01160228be080bf0b445aa815904320154058405b80b6))) (q (ReplayFast.packedGroup 3 0xe4c0018ba503da08640528032800b001c0008011015e0ef2000c00700120014000800a800b0054003800300122fc4264800d046208cc002400d80162e9400181ff0122017c040852f17e215242e6855d001a02e4009823107c603043cd876300321e5a009cbf103fe000c048805f0a4e002c00680fd0026018c0da824500e5004e00180fd174a07fc04884cf00aa0e0c5a081d300250056003800900160004003800917e20e4c00380030012002c5d28bf1005607b41de8027097200544cf8aa719420acc551400d800612e428e4009800e003400b8009001a27e400bc007001e00340088003002e006c01480b88037) (q (ReplayFast.packedGroup 2 0x146a388831aee0d840ff40058002150c007842b002200144418d7706c21132002c0070002004401d8469090600140078003004e05545d285431aee05441c980ad099220a41388b9b00122cdc2d18da700fe091400540098726000c0138ba50012091403d8b890017187c1618231014200ac3b880448013) (ReplayFast.packedGroup 1 0x2800300021942002c74d000300140008447001d0016003800f0002000c26140018002150c007842b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21019 : (runProg 6 (evenMask 217) (s21019,get4 s21019 0) p21019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h54 h63 h64 h66 h69 h76 h81 h89 h94 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s21019 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5305 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),Z7200,(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,(R Z2448 u127 127),(R Z4114 u124 124)⟩,⟨⟨(R u65 Z428 65),Z5485,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1744,Z7614,Z1744,Z1744⟩,Z2665,(R Z4807 u76 76)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5762,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1957,Z2885,(R Z4950 u124 124)⟩,⟨⟨(R Z1018 u92 92),Z6757,(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z2232,Z3589,Z5091⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z5373,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z7273,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R Z2502 u110 110),(R Z4733 u76 76)⟩,⟨⟨Z493,Z5543,Z493,Z493⟩,⟨(R u36 Z1819 36),Z7703,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u36 Z2682 36),(R Z4860 u76 76)⟩,⟨⟨(R u71 Z749 71),(R Z5781 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u71 Z2022 71),(R Z2927 u118 118),Z5006⟩,⟨⟨(R (R Z1075 u69 69) u81 81),Z6837,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,(R u36 Z2251 36),Z3782,(R Z5170 u124 124)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5397,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z7440,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,(R (R Z2585 u54 54) u58 58),(R Z4759 u76 76)⟩,⟨⟨(R u28 Z560 28),Z5709,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u36 Z1835 36),Z7781,(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R (R Z2740 u54 54) u61 61),(R Z4879 u76 76)⟩,⟨⟨Z903,Z5824,Z903,Z903⟩,(R Z2082 u100 100),(R u121 Z3058 121),Z5031⟩,⟨⟨(R u71 Z1158 71),Z6874,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R Z2294 u76 76) u100 100) u124 124),Z3830,Z5214⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5456,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7482,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2642,(R Z4788 u76 76)⟩,⟨⟨(R Z647 u69 69),(R Z5736 u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1911,Z7813,Z1911,Z1911⟩,(R u63 Z2842 63),Z4906⟩,⟨⟨(R u28 Z978 28),Z5857,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2171,Z3353,Z5059⟩,⟨⟨Z1212,Z7029,Z1212,Z1212⟩,(R u62 (R u46 Z2364 46) 62),Z3885,(R Z5266 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z1347 28),Z7226,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2453 u127 127),Z4254⟩,⟨⟨Z452,Z5494,Z452,Z452⟩,⟨(R (R Z1761 u66 66) u100 100),Z7652,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,(R u36 Z2669 36),(R (R Z4811 u76 76) u124 124)⟩,⟨⟨(R u7 Z720 7),(R Z5766 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1973 u118 118),(R (R Z2902 u54 54) u64 64),Z4959⟩,⟨⟨Z1023,Z6784,Z1023,Z1023⟩,Z2238,Z3620,Z5097⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5377,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z7287,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,(R u57 Z2518 57),(R Z4742 u76 76)⟩,⟨⟨Z532,Z5548,Z532,Z532⟩,⟨(R u36 Z1823 36),Z7729,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u36 Z2686 36),(R Z4864 u76 76)⟩,⟨⟨(R u32 Z774 32),(R Z5794 u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,(R u36 Z2041 36),(R u121 Z2956 121),(R Z5010 u124 124)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z6852,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u36 Z2256 36),Z3787,(R Z5181 u124 124)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5406 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z7456,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,Z2596,(R Z4764 u76 76)⟩,⟨⟨Z599,Z5713,Z599,Z599⟩,⟨(R u36 Z1839 36),Z7789,(R u36 Z1839 36),(R u36 Z1839 36)⟩,Z2757,(R Z4884 u76 76)⟩,⟨⟨(R (R Z913 u66 66) u81 81),(R Z5830 u124 124),(R (R Z913 u66 66) u81 81),(R (R Z913 u66 66) u81 81)⟩,(R u121 Z2115 121),(R (R Z3092 u58 58) u64 64),Z5037⟩,⟨⟨(R u71 Z1167 71),Z6897,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2334,Z3860,Z5224⟩⟩,⟨⟨⟨(R u71 Z364 71),Z5464,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1695 65),Z7488,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2646,(R Z4792 u76 76)⟩,⟨⟨Z652,(R Z5741 u124 124),Z652,Z652⟩,⟨(R Z1921 u69 69),Z7825,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2855,(R Z4919 u124 124)⟩,⟨⟨(R u28 Z987 28),(R Z5864 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,(R (R Z2187 u110 110) u122 122),Z3382,Z5069⟩,⟨⟨Z1227,Z7049,Z1227,Z1227⟩,Z2401,(R Z3986 u76 76),Z5271⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5338 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1386,Z7261,Z1386,Z1386⟩,(R u128 Z2486 128),(R Z4362 u124 124)⟩,⟨⟨Z472,Z5500,Z472,Z472⟩,⟨Z1765,Z7663,Z1765,Z1765⟩,(R u36 Z2674 36),(R Z4849 u76 76)⟩,⟨⟨(R u71 Z733 71),Z5771,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u71 Z2007 71),Z2910,Z4963⟩,⟨⟨Z1051,Z6789,Z1051,Z1051⟩,Z2242,Z3716,Z5138⟩⟩,⟨⟨⟨Z267,Z5383,Z267,Z267⟩,⟨(R u32 (R u28 Z1412 28) 32),Z7303,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,(R u121 Z2544 121),(R Z4747 u76 76)⟩,⟨⟨(R Z541 u76 76),Z5560,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u36 Z1827 36),Z7770,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2705,(R Z4869 u76 76)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5805 u124 124),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,Z2059,(R u63 (R u57 Z3019 57) 63),Z5016⟩,⟨⟨Z1108,Z6857,Z1108,Z1108⟩,(R u36 Z2260 36),Z3805,(R Z5190 u124 124)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5415 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1601 u96 96) u127 127),Z7464,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R (R Z2611 u118 118) u122 122),(R Z4769 u76 76)⟩,⟨⟨Z628,(R Z5723 u124 124),Z628,Z628⟩,⟨Z1898,Z7793,Z1898,Z1898⟩,(R (R Z2769 u118 118) u125 125),(R Z4889 u76 76)⟩,⟨⟨Z950,Z5839,Z950,Z950⟩,(R u121 Z2123 121),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5043⟩,⟨⟨(R u71 Z1174 71),Z6928,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2345 u110 110) u125 125),Z3866,Z5229⟩⟩,⟨⟨⟨(R u71 Z368 71),Z5468,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1703 65),Z7586,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2656,(R Z4796 u76 76)⟩,⟨⟨Z663,(R Z5750 u124 124),Z663,Z663⟩,⟨Z1928,Z7831,Z1928,Z1928⟩,Z2864,Z4927⟩,⟨⟨Z999,Z6725,Z999,Z999⟩,Z2212,Z3446,Z5077⟩,⟨⟨(R Z1233 u96 96),Z7169,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u63 Z2420 63),(R Z4018 u76 76),Z5277⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5366,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1390 u89 89) u92 92),Z7265,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,(R u128 Z2497 128),(R Z4666 u124 124)⟩,⟨⟨(R (R Z487 u66 66) u76 76),Z5536,(R (R Z487 u66 66) u76 76),(R (R Z487 u66 66) u76 76)⟩,⟨(R Z1814 u100 100),Z7683,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u36 Z2678 36),(R Z4855 u76 76)⟩,⟨⟨(R u71 Z742 71),Z5776,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2016 71),Z2914,Z4974⟩,⟨⟨(R (R Z1070 u69 69) u81 81),Z6811,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,(R u36 Z2247 36),Z3775,Z5153⟩⟩,⟨⟨⟨Z289,Z5391,Z289,Z289⟩,⟨(R (R Z1470 u30 30) u61 61),Z7392,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2560,(R Z4752 u76 76)⟩,⟨⟨(R u28 Z552 28),Z5573,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u36 Z1831 36),Z7775,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R (R Z2717 u100 100) u124 124),(R Z4873 u76 76)⟩,⟨⟨(R u1 Z823 1),Z5817,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2077 u100 100),(R u63 (R u57 Z3029 57) 63),Z5021⟩,⟨⟨(R (R Z1127 u94 94) u118 118),Z6864,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R (R Z2289 u100 100) u124 124),Z3826,(R Z5206 u124 124)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5428,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7472,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2634,(R Z4777 u76 76)⟩,⟨⟨Z635,Z5729,Z635,Z635⟩,⟨Z1903,Z7801,Z1903,Z1903⟩,Z2826,(R Z4895 u76 76)⟩,⟨⟨(R Z966 u81 81),(R Z5850 u124 124),(R Z966 u81 81),(R Z966 u81 81)⟩,Z2131,Z3318,Z5048⟩,⟨⟨(R u32 Z1197 32),Z7005,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u62 (R u46 Z2356 46) 62),Z3881,Z5258⟩⟩,⟨⟨⟨(R u65 Z415 65),Z5477,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u36 Z1723 36),Z7604,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2661,(R Z4803 u76 76)⟩,⟨⟨Z689,Z5756,Z689,Z689⟩,⟨Z1937,Z7844,Z1937,Z1937⟩,(R Z2876 u127 127),Z4942⟩,⟨⟨Z1009,Z6744,Z1009,Z1009⟩,Z2223,Z3527,Z5083⟩,⟨⟨Z1288,Z7191,Z1288,Z1288⟩,Z2432,(R Z4038 u76 76),(R Z5290 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5308 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7215,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R Z2450 u127 127),Z4126⟩,⟨⟨(R u65 Z431 65),(R Z5486 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1746,Z7625,Z1746,Z1746⟩,Z2666,(R Z4808 u76 76)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5763,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1963,Z2897,Z4955⟩,⟨⟨(R Z1020 u92 92),Z6759,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z2233,Z3591,Z5092⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u76 76) u100 100),Z5374,(R (R (R Z189 u66 66) u76 76) u100 100),(R (R (R Z189 u66 66) u76 76) u100 100)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z7274,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2507,(R Z4735 u76 76)⟩,⟨⟨Z503,Z5544,Z503,Z503⟩,⟨(R u36 Z1820 36),Z7714,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u36 Z2683 36),(R Z4861 u76 76)⟩,⟨⟨(R u71 Z751 71),Z5783,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2023 71),(R u57 Z2939 57),Z5007⟩,⟨⟨Z1076,Z6848,Z1076,Z1076⟩,Z2252,Z3783,(R Z5176 u124 124)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5398,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z7441,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,(R (R Z2586 u54 54) u58 58),(R Z4761 u76 76)⟩,⟨⟨(R u28 Z563 28),Z5710,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u36 Z1836 36),Z7783,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R (R Z2741 u54 54) u61 61),(R Z4880 u76 76)⟩,⟨⟨Z905,Z5825,Z905,Z905⟩,(R u57 Z2086 57),(R u121 Z3059 121),Z5033⟩,⟨⟨(R u71 Z1161 71),Z6876,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u46 Z2297 46),Z3854,Z5216⟩⟩,⟨⟨⟨(R u71 Z361 71),Z5457,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1689 65),Z7483,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2643,(R Z4789 u76 76)⟩,⟨⟨(R Z649 u69 69),Z5738,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1914,Z7817,Z1914,Z1914⟩,(R u63 Z2843 63),Z4910⟩,⟨⟨(R u28 Z979 28),(R Z5858 u124 124),(R u28 Z979 28),(R u28 Z979 28)⟩,Z2177,Z3375,Z5063⟩,⟨⟨Z1215,Z7031,Z1215,Z1215⟩,(R u62 (R u46 Z2365 46) 62),(R Z3895 u76 76),Z5268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5322,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z1349 28),Z7257,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2454,Z4270⟩,⟨⟨Z453,Z5495,Z453,Z453⟩,⟨(R (R Z1762 u66 66) u100 100),Z7656,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,Z2670,(R Z4816 u76 76)⟩,⟨⟨(R u7 Z722 7),Z5768,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1974 u110 110) u118 118),(R Z2903 u64 64),Z4960⟩,⟨⟨Z1032,Z6785,Z1032,Z1032⟩,Z2239,Z3656,Z5098⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5378,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z7288,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,(R u121 Z2535 121),(R Z4743 u76 76)⟩,⟨⟨Z535,(R Z5549 u124 124),Z535,Z535⟩,⟨(R u36 Z1824 36),Z7730,(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2693,(R Z4865 u76 76)⟩,⟨⟨(R u32 Z777 32),(R Z5800 u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,(R u36 Z2042 36),(R u121 Z2961 121),Z5013⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z6854,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u36 Z2257 36),Z3789,Z5184⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5409,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u63 Z1566 63),Z7457,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2602,(R Z4765 u76 76)⟩,⟨⟨Z609,Z5714,Z609,Z609⟩,⟨(R u36 Z1842 36),Z7790,(R u36 Z1842 36),(R u36 Z1842 36)⟩,Z2764,(R Z4885 u76 76)⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R Z5833 u124 124),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,(R u121 Z2117 121),(R u63 Z3231 63),Z5038⟩,⟨⟨(R u71 Z1169 71),Z6909,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2336,Z3861,Z5225⟩⟩,⟨⟨⟨(R u71 Z365 71),Z5465,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z1698 65),Z7535,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2647,(R Z4793 u76 76)⟩,⟨⟨Z653,Z5743,Z653,Z653⟩,⟨(R Z1922 u69 69),Z7827,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2857,Z4922⟩,⟨⟨(R u28 Z988 28),(R Z5866 u124 124),(R u28 Z988 28),(R u28 Z988 28)⟩,(R (R Z2188 u110 110) u122 122),Z3385,(R Z5071 u124 124)⟩,⟨⟨(R Z1229 u96 96),Z7064,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u63 Z2404 63),(R Z3990 u76 76),Z5272⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5363,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1387,Z7262,Z1387,Z1387⟩,Z2487,Z4562⟩,⟨⟨Z473,Z5503,Z473,Z473⟩,⟨(R u36 Z1773 36),Z7665,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2675,(R Z4850 u76 76)⟩,⟨⟨(R u71 Z736 71),(R Z5772 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u71 Z2010 71),Z2911,Z4969⟩,⟨⟨Z1053,Z6791,Z1053,Z1053⟩,(R u36 Z2244 36),Z3722,(R Z5146 u124 124)⟩⟩,⟨⟨⟨Z268,Z5387,Z268,Z268⟩,⟨(R u32 (R u28 Z1413 28) 32),Z7366,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,(R u121 Z2547 121),(R Z4748 u76 76)⟩,⟨⟨(R Z543 u76 76),Z5561,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u36 Z1828 36),Z7771,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R (R Z2713 u100 100) u124 124),(R Z4870 u76 76)⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5809 u124 124),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,Z2070,(R u57 Z3020 57),Z5017⟩,⟨⟨Z1114,Z6858,Z1114,Z1114⟩,Z2261,Z3806,Z5199⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5421,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1602 u96 96) u127 127),Z7466,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R (R Z2612 u118 118) u122 122),(R Z4774 u76 76)⟩,⟨⟨Z629,Z5725,Z629,Z629⟩,⟨Z1899,Z7796,Z1899,Z1899⟩,(R (R Z2770 u118 118) u125 125),(R Z4891 u76 76)⟩,⟨⟨Z952,(R Z5841 u124 124),Z952,Z952⟩,(R u121 Z2125 121),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z5044⟩,⟨⟨(R u71 Z1175 71),Z6942,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2346 u110 110) u125 125),Z3868,Z5230⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z5471 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u65 Z1704 65),Z7599,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2658,(R (R Z4797 u76 76) u124 124)⟩,⟨⟨Z679,Z5753,Z679,Z679⟩,⟨Z1931,Z7832,Z1931,Z1931⟩,(R Z2872 u127 127),Z4929⟩,⟨⟨Z1000,Z6726,Z1000,Z1000⟩,Z2217,Z3447,Z5078⟩,⟨⟨(R Z1234 u96 96),Z7176,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2428,(R Z4022 u76 76),(R Z5283 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5368,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1391 u89 89) u92 92),Z7266,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,Z2498,(R Z4702 u124 124)⟩,⟨⟨(R (R Z488 u66 66) u76 76),Z5537,(R (R Z488 u66 66) u76 76),(R (R Z488 u66 66) u76 76)⟩,⟨(R Z1815 u100 100),Z7697,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2679,(R Z4856 u76 76)⟩,⟨⟨(R u71 Z745 71),(R Z5777 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u71 Z2018 71),(R u128 Z2921 128),Z5002⟩,⟨⟨(R (R Z1072 u69 69) u81 81),Z6813,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,Z2248,Z3776,Z5154⟩⟩,⟨⟨⟨Z293,Z5392,Z293,Z293⟩,⟨(R (R Z1471 u30 30) u61 61),Z7397,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R (R Z2581 u54 54) u58 58),(R Z4753 u76 76)⟩,⟨⟨(R u28 Z554 28),(R Z5575 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u36 Z1832 36),Z7777,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R (R Z2718 u100 100) u124 124),(R (R Z4874 u76 76) u124 124)⟩,⟨⟨Z864,Z5819,Z864,Z864⟩,(R Z2078 u100 100),(R u63 (R u57 Z3030 57) 63),(R Z5027 u124 124)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),Z6865,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R Z2291 u76 76) u124 124),Z3827,Z5208⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5429 u124 124),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7477,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2635,(R (R Z4782 u76 76) u124 124)⟩,⟨⟨Z641,(R Z5730 u124 124),Z641,Z641⟩,⟨Z1905,Z7806,Z1905,Z1905⟩,(R u63 Z2827 63),(R (R Z4896 u76 76) u124 124)⟩,⟨⟨(R Z969 u81 81),Z5853,(R Z969 u81 81),(R Z969 u81 81)⟩,(R Z2160 u58 58),Z3322,(R Z5049 u124 124)⟩,⟨⟨(R u32 Z1200 32),Z7007,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u62 (R u46 Z2358 46) 62),Z3882,Z5260⟩⟩,⟨⟨⟨(R u65 Z418 65),Z5478,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u36 Z1724 36),Z7605,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2662,(R Z4804 u76 76)⟩,⟨⟨(R Z699 u94 94),Z5758,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u46 Z1942 46),Z7849,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R Z2877 u127 127),Z4944⟩,⟨⟨Z1012,Z6749,Z1012,Z1012⟩,Z2224,Z3528,Z5084⟩,⟨⟨(R u28 Z1302 28),Z7193,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2434,(R (R Z4042 u76 76) u124 124),(R Z5296 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5310 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1341,Z7221,Z1341,Z1341⟩,(R Z2451 u127 127),(R Z4182 u124 124)⟩,⟨⟨(R Z436 u89 89),Z5488,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1755,Z7627,Z1755,Z1755⟩,Z2667,(R Z4809 u76 76)⟩,⟨⟨(R u7 Z716 7),Z5764,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1971 u110 110) u118 118),(R (R Z2899 u54 54) u64 64),Z4956⟩,⟨⟨(R Z1021 u92 92),Z6760,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2236,Z3594,Z5094⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z5375,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z7278,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R u57 Z2509 57),(R Z4736 u76 76)⟩,⟨⟨Z514,Z5545,Z514,Z514⟩,⟨(R u36 Z1821 36),Z7727,(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2684,(R Z4862 u76 76)⟩,⟨⟨Z758,(R Z5784 u124 124),Z758,Z758⟩,Z2024,(R u57 Z2945 57),Z5008⟩,⟨⟨Z1079,Z6849,Z1079,Z1079⟩,(R u36 Z2253 36),Z3784,Z5178⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5399,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1553,Z7443,Z1553,Z1553⟩,Z2589,(R Z4762 u76 76)⟩,⟨⟨(R u28 Z565 28),Z5711,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u36 Z1837 36),Z7785,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4881 u76 76) u124 124)⟩,⟨⟨Z908,(R Z5826 u124 124),Z908,Z908⟩,(R u57 Z2095 57),(R u121 Z3060 121),(R Z5034 u124 124)⟩,⟨⟨(R u71 Z1163 71),Z6878,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u46 Z2299 46),Z3858,Z5218⟩⟩,⟨⟨⟨(R u71 Z362 71),Z5458,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1692 65),Z7484,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2644,(R Z4790 u76 76)⟩,⟨⟨(R Z650 u69 69),Z5739,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1919 u69 69),Z7821,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2852,Z4911⟩,⟨⟨(R u28 Z981 28),(R Z5860 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,(R (R Z2183 u110 110) u122 122),Z3376,Z5066⟩,⟨⟨Z1220,Z7032,Z1220,Z1220⟩,(R u62 (R u46 Z2367 46) 62),(R Z3978 u76 76),Z5269⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z5324,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z1384,Z7259,Z1384,Z1384⟩,Z2463,Z4286⟩,⟨⟨Z456,Z5496,Z456,Z456⟩,⟨(R Z1763 u66 66),Z7658,(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2671,(R Z4817 u76 76)⟩,⟨⟨(R u7 Z723 7),Z5769,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1975 u110 110) u118 118),(R (R Z2904 u54 54) u64 64),Z4961⟩,⟨⟨Z1044,Z6786,Z1044,Z1044⟩,Z2240,Z3708,Z5099⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5380 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z1410 28),Z7290,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u121 Z2538 121),(R Z4745 u76 76)⟩,⟨⟨Z538,Z5554,Z538,Z538⟩,⟨(R u36 Z1825 36),Z7732,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2696,(R (R Z4866 u76 76) u124 124)⟩,⟨⟨Z788,Z5803,Z788,Z788⟩,(R u36 Z2047 36),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z5014⟩,⟨⟨Z1103,Z6855,Z1103,Z1103⟩,Z2258,Z3801,(R Z5185 u124 124)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5410 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1590,Z7458,Z1590,Z1590⟩,(R (R Z2607 u118 118) u122 122),(R (R Z4766 u76 76) u124 124)⟩,⟨⟨Z620,(R Z5715 u124 124),Z620,Z620⟩,⟨Z1871,Z7791,Z1871,Z1871⟩,(R (R Z2766 u118 118) u125 125),(R Z4886 u76 76)⟩,⟨⟨Z917,(R Z5835 u124 124),Z917,Z917⟩,(R u121 Z2119 121),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5040 u124 124)⟩,⟨⟨(R u71 Z1171 71),Z6911,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2342 u110 110) u125 125),Z3862,Z5226⟩⟩,⟨⟨⟨(R u71 Z366 71),Z5466,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1700 65),Z7563,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2651,(R Z4794 u76 76)⟩,⟨⟨Z654,(R Z5745 u124 124),Z654,Z654⟩,⟨(R Z1923 u69 69),Z7828,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2858,Z4923⟩,⟨⟨(R u28 Z990 28),(R Z5869 u124 124),(R u28 Z990 28),(R u28 Z990 28)⟩,Z2207,Z3422,Z5073⟩,⟨⟨(R Z1230 u96 96),Z7078,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u63 Z2407 63),(R Z4010 u76 76),Z5274⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5364,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1388 u89 89) u92 92),Z7263,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R u128 Z2488 128),(R Z4614 u124 124)⟩,⟨⟨Z476,(R Z5504 u124 124),Z476,Z476⟩,⟨Z1805,Z7671,Z1805,Z1805⟩,(R u36 Z2676 36),(R Z4852 u76 76)⟩,⟨⟨(R u71 Z739 71),Z5774,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u71 Z2012 71),(R u128 Z2912 128),Z4971⟩,⟨⟨Z1058,Z6807,Z1058,Z1058⟩,Z2245,Z3756,Z5150⟩⟩,⟨⟨⟨Z287,(R Z5388 u124 124),Z287,Z287⟩,⟨Z1461,Z7367,Z1461,Z1461⟩,(R u121 Z2550 121),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R Z544 u76 76),(R Z5564 u124 124),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u36 Z1829 36),Z7772,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R Z2714 u124 124),(R Z4871 u76 76)⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5812 u124 124),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,Z2071,(R u57 Z3021 57),Z5018⟩,⟨⟨(R (R Z1124 u94 94) u118 118),Z6859,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u36 Z2262 36),Z3809,Z5203⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5425,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1603 u96 96) u127 127),Z7469,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2626,(R Z4775 u76 76)⟩,⟨⟨Z631,Z5726,Z631,Z631⟩,⟨Z1900,Z7798,Z1900,Z1900⟩,(R Z2771 u125 125),(R (R Z4892 u76 76) u124 124)⟩,⟨⟨Z961,(R Z5845 u124 124),Z961,Z961⟩,(R u121 Z2126 121),(R u128 (R u126 Z3304 126) 128),(R Z5045 u124 124)⟩,⟨⟨Z1182,Z6944,Z1182,Z1182⟩,(R u62 (R u46 Z2351 46) 62),Z3875,Z5231⟩⟩,⟨⟨⟨(R u71 Z370 71),Z5475,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1706,Z7601,Z1706,Z1706⟩,Z2659,(R Z4799 u76 76)⟩,⟨⟨Z680,Z5754,Z680,Z680⟩,⟨(R u46 Z1933 46),Z7833,(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R Z2873 u127 127),Z4937⟩,⟨⟨Z1002,Z6731,Z1002,Z1002⟩,Z2220,Z3519,Z5079⟩,⟨⟨(R u57 Z1242 57),Z7179,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2429,(R Z4026 u76 76),Z5285⟩⟩⟩,⟨⟨⟨⟨Z141,Z5369,Z141,Z141⟩,⟨(R Z1393 u89 89),Z7267,(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R u128 Z2499 128),(R Z4714 u124 124)⟩,⟨⟨(R (R Z490 u66 66) u76 76),Z5538,(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨(R Z1816 u100 100),Z7701,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u36 Z2680 36),(R (R Z4857 u76 76) u124 124)⟩,⟨⟨(R u71 Z746 71),Z5779,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u71 Z2019 71),(R u128 Z2922 128),Z5003⟩,⟨⟨(R Z1073 u69 69),Z6816,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2249,Z3778,(R Z5155 u124 124)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5393,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1487,Z7437,Z1487,Z1487⟩,(R (R Z2582 u54 54) u58 58),(R Z4757 u76 76)⟩,⟨⟨(R u28 Z556 28),(R Z5579 u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u36 Z1833 36),Z7778,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2719,(R Z4876 u76 76)⟩,⟨⟨Z882,(R Z5821 u124 124),Z882,Z882⟩,(R Z2079 u100 100),(R u63 (R u57 Z3031 57) 63),Z5029⟩,⟨⟨(R u7 Z1132 7),Z6867,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R (R Z2292 u76 76) u100 100) u124 124),Z3828,Z5212⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5454,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u32 Z1614 32),Z7479,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2637,(R Z4784 u76 76)⟩,⟨⟨Z644,Z5732,Z644,Z644⟩,⟨Z1908,Z7808,Z1908,Z1908⟩,(R u63 Z2830 63),(R (R Z4899 u76 76) u124 124)⟩,⟨⟨Z970,Z5854,Z970,Z970⟩,Z2164,Z3335,(R Z5052 u124 124)⟩,⟨⟨Z1205,Z7023,Z1205,Z1205⟩,(R u62 (R u46 Z2360 46) 62),Z3883,Z5262⟩⟩,⟨⟨⟨(R u65 Z422 65),Z5482,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u36 Z1726 36),Z7607,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2663,(R Z4805 u76 76)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5759 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1951,Z7851,Z1951,Z1951⟩,Z2878,Z4945⟩,⟨⟨Z1015,Z6755,Z1015,Z1015⟩,Z2228,Z3534,Z5085⟩,⟨⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z7195,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,Z2438,Z4058,(R Z5301 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5317,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z1346 28),Z7223,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2452 u127 127),(R Z4246 u124 124)⟩,⟨⟨Z440,(R Z5492 u124 124),Z440,Z440⟩,⟨(R (R Z1760 u66 66) u100 100),Z7628,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,Z2668,(R Z4810 u76 76)⟩,⟨⟨(R u7 Z719 7),Z5765,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1972 u110 110),(R (R Z2900 u54 54) u64 64),Z4958⟩,⟨⟨(R Z1022 u92 92),Z6762,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2237,Z3619,Z5095⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),Z5376,(R (R (R Z191 u66 66) u76 76) u100 100),(R (R (R Z191 u66 66) u76 76) u100 100)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z7285,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R u57 Z2512 57),(R Z4741 u76 76)⟩,⟨⟨Z531,Z5546,Z531,Z531⟩,⟨(R u36 Z1822 36),Z7728,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u36 Z2685 36),(R Z4863 u76 76)⟩,⟨⟨(R u32 Z770 32),(R Z5786 u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,Z2030,(R u121 Z2955 121),Z5009⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z6851,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2254,Z3786,Z5180⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5401 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z7453,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,Z2590,(R Z4763 u76 76)⟩,⟨⟨(R u28 Z566 28),Z5712,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u36 Z1838 36),Z7787,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R (R Z2744 u54 54) u61 61),(R Z4883 u76 76)⟩,⟨⟨(R (R Z911 u66 66) u81 81),Z5828,(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,(R u121 Z2112 121),(R (R Z3069 u124 124) u127 127),Z5036⟩,⟨⟨(R u71 Z1165 71),Z6879,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u46 Z2304 46),Z3859,(R Z5220 u124 124)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z5462 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1694 65),Z7486,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2645,(R Z4791 u76 76)⟩,⟨⟨(R Z651 u69 69),Z5740,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1920 u69 69),Z7823,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2854,Z4914⟩,⟨⟨(R u28 Z984 28),Z5863,(R u28 Z984 28),(R u28 Z984 28)⟩,(R (R Z2185 u110 110) u122 122),Z3378,Z5068⟩,⟨⟨Z1221,Z7038,Z1221,Z1221⟩,(R u62 (R u46 Z2368 46) 62),(R Z3982 u76 76),Z5270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5325 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1385,Z7260,Z1385,Z1385⟩,Z2485,(R Z4306 u124 124)⟩,⟨⟨Z459,Z5499,Z459,Z459⟩,⟨(R (R Z1764 u66 66) u100 100),Z7659,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,(R u36 Z2672 36),(R (R Z4824 u76 76) u124 124)⟩,⟨⟨(R u7 Z725 7),Z5770,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1976 u110 110) u118 118),(R u128 Z2909 128),Z4962⟩,⟨⟨Z1046,Z6788,Z1046,Z1046⟩,Z2241,Z3713,(R Z5100 u124 124)⟩⟩,⟨⟨⟨Z247,Z5382,Z247,Z247⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7292,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R u121 Z2541 121),(R Z4746 u76 76)⟩,⟨⟨(R Z540 u76 76),Z5559,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u36 Z1826 36),Z7769,(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2699,(R Z4868 u76 76)⟩,⟨⟨Z799,Z5804,Z799,Z799⟩,Z2058,Z3018,Z5015⟩,⟨⟨Z1105,Z6856,Z1105,Z1105⟩,(R u36 Z2259 36),Z3803,(R Z5188 u124 124)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5413 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1591,Z7459,Z1591,Z1591⟩,(R (R Z2608 u118 118) u122 122),(R Z4768 u76 76)⟩,⟨⟨Z626,Z5717,Z626,Z626⟩,⟨Z1879,Z7792,Z1879,Z1879⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4887 u76 76) u124 124)⟩,⟨⟨Z948,Z5838,Z948,Z948⟩,(R u121 Z2121 121),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5042⟩,⟨⟨(R u71 Z1172 71),Z6912,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2344 u110 110) u125 125),Z3864,Z5228⟩⟩,⟨⟨⟨(R u71 Z367 71),Z5467,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1701 65),Z7569,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2655,(R Z4795 u76 76)⟩,⟨⟨Z657,(R Z5748 u124 124),Z657,Z657⟩,⟨Z1925,Z7829,Z1925,Z1925⟩,Z2863,Z4926⟩,⟨⟨Z997,Z6723,Z997,Z997⟩,Z2210,Z3425,Z5074⟩,⟨⟨(R Z1232 u96 96),Z7167,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u63 Z2413 63),(R Z4014 u76 76),(R Z5275 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5365,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1389 u89 89) u92 92),Z7264,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,Z2489,(R Z4642 u124 124)⟩,⟨⟨Z485,(R Z5506 u124 124),Z485,Z485⟩,⟨(R Z1813 u100 100),Z7682,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2677,(R Z4853 u76 76)⟩,⟨⟨(R u71 Z740 71),Z5775,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u71 Z2013 71),(R u128 Z2913 128),Z4972⟩,⟨⟨Z1064,Z6810,Z1064,Z1064⟩,Z2246,Z3763,Z5152⟩⟩,⟨⟨⟨Z288,Z5390,Z288,Z288⟩,⟨(R (R Z1469 u30 30) u61 61),Z7368,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2556 u81 81),(R Z4751 u76 76)⟩,⟨⟨(R u28 Z549 28),Z5572,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u36 Z1830 36),Z7774,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R (R Z2716 u100 100) u124 124),(R Z4872 u76 76)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5814 u124 124),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,Z2072,(R u57 Z3022 57),(R Z5019 u124 124)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),Z6861,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2269,Z3823,Z5204⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5426,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1604 u96 96) u127 127),Z7470,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2632,(R Z4776 u76 76)⟩,⟨⟨Z632,Z5727,Z632,Z632⟩,⟨Z1902,Z7799,Z1902,Z1902⟩,Z2825,(R Z4894 u76 76)⟩,⟨⟨(R Z964 u81 81),(R Z5848 u124 124),(R Z964 u81 81),(R Z964 u81 81)⟩,(R u121 Z2128 121),(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),Z5047⟩,⟨⟨(R u32 Z1193 32),Z7001,(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u62 (R u46 Z2354 46) 62),Z3880,(R Z5233 u124 124)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5476,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1712,Z7603,Z1712,Z1712⟩,Z2660,(R Z4802 u76 76)⟩,⟨⟨Z683,Z5755,Z683,Z683⟩,⟨(R u46 Z1935 46),Z7843,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R Z2875 u127 127),Z4941⟩,⟨⟨Z1008,Z6733,Z1008,Z1008⟩,Z2221,Z3524,Z5081⟩,⟨⟨(R u57 Z1248 57),Z7185,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2431,(R Z4030 u76 76),Z5286⟩⟩⟩,⟨⟨⟨⟨Z162,(R Z5371 u124 124),Z162,Z162⟩,⟨(R u32 (R u28 Z1395 28) 32),Z7268,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R u128 Z2500 128),(R Z4722 u124 124)⟩,⟨⟨(R (R Z492 u66 66) u76 76),(R Z5540 u124 124),(R (R Z492 u66 66) u76 76),(R (R Z492 u66 66) u76 76)⟩,⟨Z1817,Z7702,Z1817,Z1817⟩,Z2681,(R Z4859 u76 76)⟩,⟨⟨(R u71 Z748 71),Z5780,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u71 Z2021 71),(R u128 Z2924 128),Z5005⟩,⟨⟨(R (R Z1074 u69 69) u81 81),Z6835,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,(R u36 Z2250 36),Z3780,Z5165⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z5395 u124 124),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z7439,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,(R Z2584 u58 58),(R Z4758 u76 76)⟩,⟨⟨(R u28 Z558 28),(R Z5584 u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u36 Z1834 36),Z7780,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2735,(R Z4877 u76 76)⟩,⟨⟨Z901,Z5823,Z901,Z901⟩,(R Z2081 u100 100),(R u57 Z3032 57),Z5030⟩,⟨⟨(R u7 Z1137 7),Z6869,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R (R Z2293 u76 76) u100 100) u124 124),Z3829,Z5213⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5455,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7481,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2638,(R Z4785 u76 76)⟩,⟨⟨(R Z646 u69 69),Z5734,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1909,Z7810,Z1909,Z1909⟩,(R u63 Z2836 63),(R (R Z4901 u76 76) u124 124)⟩,⟨⟨(R u28 Z975 28),(R Z5855 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,Z2166,Z3351,(R Z5054 u124 124)⟩,⟨⟨Z1209,Z7027,Z1209,Z1209⟩,(R u62 (R u46 Z2362 46) 62),Z3884,Z5263⟩⟩,⟨⟨⟨(R u65 Z424 65),Z5483,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1743,Z7613,Z1743,Z1743⟩,Z2664,(R Z4806 u76 76)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5761,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1954,Z2884,Z4947⟩,⟨⟨(R Z1017 u92 92),Z6756,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2230,Z3546,(R Z5086 u124 124)⟩,⟨⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z7198,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,Z2440,Z4082,Z5303⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21019 ok21019)
