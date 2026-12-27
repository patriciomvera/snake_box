import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s26147 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116978478555529244) (lf 90117) (lf 90117)) (node (lf 29140078370853) (lf 9150639001836842729524) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053955576194228418) (lf 7453223280784909303834) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 16175177957)) (node (node (lf 112711552868493) (lf 1117010364392734806) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 8855446078252865290324) (lf 26941055131661) (lf 26941055131661)) (lf 5839167571) (lf 7986667575)) (node (node (lf 10537312403) (lf 837768490630152232) (lf 10537312403) (lf 10537312403)) (node (lf 11363716796102272647188) (lf 1103489670241091596) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 16711950553) (lf 3195157)) (node (node (lf 15944730714125) (lf 7896026213243641315372) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 134704670769240) (lf 14161584323) (lf 14161584323)) (lf 7181475939) (lf 3359067))) (node (node (node (lf 1597587) (lf 1035922479140667403) (lf 1597587) (lf 1597587)) (node (lf 1026919682161262724) (lf 8855401025763917086774) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 112713566560397) (lf 7453250307880231714852) (lf 112713566560397) (lf 112713566560397)) (lf 1925295)) (node (node (lf 81605370723245044590002182) (lf 1053968763756265483) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907620) (lf 9150639020528540401750) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 12544308436063486623812) (lf 141303956299993)) (node (node (lf 7822230220957683957892) (lf 1026920777309929512) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220161174) (lf 1103500665894404116) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 999920078253801626) (lf 3522845)) (node (node (lf 2214846491) (lf 9150666019036560490540) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 6125012663782550487052) (lf 117111747289283) (lf 117111747289283)) (lf 13134604255219359170596) (lf 3539301))) (node (node (node (lf 13221601413) (lf 1035926877187244043) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 9150503897146556252218) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966989007) (lf 8191264189316566958122) (lf 14966989007) (lf 14966989007)) (lf 974947)) (node (node (lf 5436088337) (lf 8412526031313100505116) (lf 5436088337) (lf 5436088337)) (node (lf 1433767) (lf 8634112179761805312100) (lf 1433767) (lf 1433767)) (lf 119311441748119) (lf 2105567)) (node (node (lf 10805764233) (lf 1026937269984591912) (lf 10805764233) (lf 10805764233)) (node (lf 32439015923739) (lf 1103490771094913056) (lf 32439015923739) (lf 32439015923739)) (lf 53332690034719) (lf 3522869)) (node (node (lf 14966841503) (lf 7896125296833490157620) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106338197510) (lf 7674611223571009454092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15504007335) (lf 3539313))) (node (node (node (lf 9740061023700435124228) (lf 1035940071326973963) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 58827831877675) (lf 9150539935839179931724) (lf 58827831877675) (lf 58827831877675)) (lf 132505178595533) (lf 1108019663920054450)) (node (node (lf 10134659219) (lf 9150593952646429409308) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 1103486371437723656) (lf 3959857203) (lf 3959857203)) (lf 66526963769431) (lf 3318163)) (node (node (lf 85232590831888008332066826) (lf 1117015860944044072) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325111) (lf 909820591069544490) (lf 12819325111) (lf 12819325111)) (lf 53332690018385) (lf 3293511)) (node (node (lf 2617548835) (lf 8265123228703135580212) (lf 2617548835) (lf 2617548835)) (node (lf 14564335753) (lf 7674566191972782178324) (lf 14564335753) (lf 14564335753)) (lf 1925227) (lf 3375485)))) (node (node (node (node (lf 548875) (lf 116557292929064) (lf 548875) (lf 548875)) (node (lf 88253503491431971867082756) (lf 8265060179407863906358) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1679437) (lf 7305676349792728727578) (lf 1679437) (lf 1679437)) (lf 15906676909)) (node (node (lf 112711552966797) (lf 1080983764853276683) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510458380) (lf 9150611997831264501844) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 14698586323) (lf 16712130743)) (node (node (lf 117108525670547) (lf 981883680853491752) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098977826827436180) (lf 1103503963892465676) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1558297154224275530) (lf 3211543)) (node (node (lf 1279038238836817932) (lf 8633895976193365557292) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235342531) (lf 6272586614173472079880) (lf 15235342531) (lf 15235342531)) (lf 15772459235) (lf 3490139))) (node (node (node (lf 1409359877) (lf 837768495797583924) (lf 1409359877) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 9150566945342316298294) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8117504253868195217548) (lf 7453340379872779288612) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1974385)) (node (node (lf 1695889) (lf 1080992560946429963) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 8634103167064992415834) (lf 3288719399) (lf 3288719399)) (lf 117112149942421) (lf 140754200461528)) (node (node (lf 10671546515) (lf 1116992771199516712) (lf 10671546515) (lf 10671546515)) (node (lf 450613) (lf 1103475377260806166) (lf 450613) (lf 450613)) (lf 14832853205) (lf 3195173)) (node (node (lf 6375596059) (lf 8043600170231632674868) (lf 6375596059) (lf 6375596059)) (node (lf 15369609413) (lf 6125039685380314759180) (lf 15369609413) (lf 15369609413)) (lf 125909316706469) (lf 3457383))) (node (node (node (lf 1105927) (lf 1116991672695062580) (lf 1105927) (lf 1105927)) (node (lf 7046766631) (lf 9150539925943575281722) (lf 7046766631) (lf 7046766631)) (node (lf 1695947) (lf 8191291225207982391364) (lf 1695947) (lf 1695947)) (lf 679987)) (node (node (lf 14026940557) (lf 8633895967397272535068) (lf 14026940557) (lf 14026940557)) (node (lf 3288703017) (lf 9150666049822886068324) (lf 3288703017) (lf 3288703017)) (lf 122609976631447) (lf 16577716415)) (node (node (lf 14563942549) (lf 1117009263874179112) (lf 14563942549) (lf 14563942549)) (node (lf 105015911276715) (lf 134700912672800) (lf 105015911276715) (lf 105015911276715)) (lf 123710025162959) (lf 3473723)) (node (node (lf 53328528777233) (lf 7896161325630509187124) (lf 53328528777233) (lf 53328528777233)) (node (lf 14430101703) (lf 7453277316283856453644) (lf 14430101703) (lf 14430101703)) (lf 135805189808295) (lf 3473779))) (node (node (node (lf 1187977) (lf 1008922873824018516) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 8855464088253328293964) (lf 102815948431523) (lf 102815948431523)) (lf 15101206733) (lf 958549)) (node (node (lf 10403111059) (lf 9150611967044938924060) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 1103500665089097736) (lf 12282405043) (lf 12282405043)) (lf 14564384981) (lf 3178761)) (node (node (lf 120409073885339) (lf 1117018059967332392) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292319) (lf 1103496269726875696) (lf 12819292319) (lf 12819292319)) (lf 1585320401457315920) (lf 3440973)) (node (node (lf 2886000675) (lf 9150566944242804670516) (lf 2886000675) (lf 2886000675)) (node (lf 118760544960648) (lf 7305649324896429572116) (lf 118760544960648) (lf 118760544960648)) (lf 1630361895557480490) (lf 3473789)))) (node (node (node (node (lf 1106053) (lf 126450682626059) (lf 1106053) (lf 1106053)) (node (lf 125906229436579) (lf 7896161326730020814902) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388872717) (lf 7453232291282698944544) (lf 44535388872717) (lf 44535388872717)) (lf 1974507)) (node (node (lf 918828892453732493) (lf 1053965465221333003) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318390292621) (lf 9150566962934502342742) (lf 97318390292621) (lf 97318390292621)) (lf 14430134467) (lf 16577781975)) (node (node (lf 14295474325) (lf 1053941275965161512) (lf 14295474325) (lf 14295474325)) (node (lf 7986470967) (lf 1103473178103300116) (lf 7986470967) (lf 7986470967)) (lf 12765570287405265141786) (lf 3162395)) (node (node (lf 86322065875085) (lf 8855392013067104190508) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 7453250292487068925960) (lf 1613893) (lf 1613893)) (lf 15504007331) (lf 3440993))) (node (node (node (lf 2483200005) (lf 963869285364187188) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 8486529194683838267446) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854109071898083468) (lf 7453277330577507614758) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 202317723467824)) (node (node (lf 1433759) (lf 819740897712603164) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 9150666044325327929434) (lf 11879702699) (lf 11879702699)) (lf 9002984002601856041108) (lf 2105565)) (node (node (lf 14429708439) (lf 1080966172666970152) (lf 14429708439) (lf 14429708439)) (node (lf 991287) (lf 1103475377529241626) (lf 991287) (lf 991287)) (lf 15101305037) (lf 3162411)) (node (node (lf 10805829783) (lf 8633895980591412068404) (lf 10805829783) (lf 10805829783)) (node (lf 15369543813) (lf 6272631652368769122316) (lf 15369543813) (lf 15369543813)) (lf 1099004218327990436) (lf 3457387))) (node (node (node (lf 581639) (lf 1035927976698888203) (lf 581639) (lf 581639)) (node (lf 2751766537) (lf 8412724206189379584058) (lf 2751766537) (lf 2751766537)) (lf 1712209) (lf 2007251)) (node (node (lf 11879587985) (lf 8633913981795782049820) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849709) (lf 1103458883646619656) (lf 132503030849709) (lf 132503030849709)) (lf 8191327264458147414166) (lf 2105585)) (node (node (lf 972865490509791368) (lf 1117010363385823272) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 104466155454634) (lf 1103489671851704356) (lf 104466155454634) (lf 104466155454634)) (lf 15101321375) (lf 3375425)) (node (node (lf 123705863954589) (lf 8634031088580233429044) (lf 123705863954589) (lf 123705863954589)) (node (lf 14027382981) (lf 7969903243938975268876) (lf 14027382981) (lf 14027382981)) (lf 57731273498665) (lf 3375481))) (node (node (node (lf 614411) (lf 1053958870097805396) (lf 614411) (lf 614411)) (node (lf 129205167022243) (lf 9150639015030982262860) (lf 129205167022243) (lf 129205167022243)) (lf 123709085556881) (lf 2007253)) (node (node (lf 7748434236364146507923) (lf 9150666010240467468316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 1103464381473275916) (lf 12550856883) (lf 12550856883)) (lf 1777879) (lf 3293449)) (node (node (lf 837756402579759250) (lf 1117021358502264872) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228259873) (lf 1103503967650562116) (lf 4228259873) (lf 4228259873)) (lf 9445746397716005191888) (lf 3244369)) (node (node (lf 15235063971) (lf 8486529193584326639668) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 8191291198819703324692) (lf 58829979623499) (lf 58829979623499)) (lf 15772442795) (lf 126452897726475)))) (node (node (node (node (lf 1204359) (lf 954857684640038923) (lf 1204359) (lf 1204359)) (node (lf 125906229436549) (lf 9150539923744552026166) (lf 125906229436549) (lf 125906229436549)) (node (lf 1495239061920055308) (lf 8191237162221244547104) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1974479)) (node (node (lf 253963) (lf 1080989262411497483) (lf 253963) (lf 253963)) (node (lf 97318390243469) (lf 8634103164865969160278) (lf 97318390243469) (lf 97318390243469)) (lf 8043744303020015894674) (lf 66528440295513)) (node (node (lf 99516339626117) (lf 954863182198259752) (lf 99516339626117) (lf 99516339626117)) (node (lf 65425170161687) (lf 1103489670777962516) (lf 65425170161687) (lf 65425170161687)) (lf 122610245001371) (lf 3375389)) (node (node (lf 990879889489084556) (lf 9150593961442522431532) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042021381) (lf 6124985642184786214924) (lf 55531042021381) (lf 55531042021381)) (lf 1876069) (lf 3391845))) (node (node (node (lf 10000343173) (lf 1008905281637974068) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652230) (lf 8855473083357955145782) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6376005711) (lf 972868785957175334) (lf 6376005711) (lf 6376005711)) (lf 1153054011597390000)) (node (node (lf 1140957193) (lf 1080949679992406044) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 9150612004428334268512) (lf 11745452199) (lf 11745452199)) (lf 52232641372183) (lf 140753864851676)) (node (node (lf 7896026205551422750854) (lf 1080976068271767592) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8120606761) (lf 1103472079396962336) (lf 8120606761) (lf 8120606761)) (lf 14832738461) (lf 3457325)) (node (node (lf 12819095707) (lf 8412553066105004310580) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 7453232280287582666764) (lf 125908377182341) (lf 125908377182341)) (lf 57731273252903) (lf 3408241))) (node (node (node (lf 1630343) (lf 1035930175722176523) (lf 1630343) (lf 1630343)) (node (lf 7046832169) (lf 9150611983537613340730) (lf 7046832169) (lf 7046832169)) (lf 12396716465226540220432) (lf 2023603)) (node (node (lf 1204243) (lf 8634031075386093895708) (lf 1204243) (lf 1204243)) (node (lf 131953275027600) (lf 1103469878763061256) (lf 131953275027600) (lf 131953275027600)) (lf 9076798001593970114710) (lf 17248952545)) (node (node (lf 118757994430600) (lf 1117012562409111592) (lf 118757994430600) (lf 118757994430600)) (node (lf 1564735) (lf 1103500666968145956) (lf 1564735) (lf 1564735)) (lf 14967038159) (lf 3522881)) (node (node (lf 123705863938193) (lf 8412679166894570913844) (lf 123705863938193) (lf 123705863938193)) (node (lf 14564253833) (lf 7305604288900155785236) (lf 14564253833) (lf 14564253833)) (lf 66528037642341) (lf 3473785))) (node (node (node (lf 81000834017446539126980612) (lf 1008923973335646294) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053944578930204834) (lf 9150548947436481200212) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 16174948497) (lf 8121147479)) (node (node (lf 46732801187861) (lf 1026915279751708712) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 1103473177566429196) (lf 12550824083) (lf 12550824083)) (lf 16711885013) (lf 3244301)) (node (node (lf 981886983952621714) (lf 7896017206044386557996) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4765294659) (lf 1103500669920936016) (lf 4765294659) (lf 4765294659)) (lf 9445746397715736690848) (lf 3424597)) (node (node (lf 12013887651) (lf 8634112153373526245428) (lf 12013887651) (lf 12013887651)) (node (lf 129207314784459) (lf 6125039693076896153626) (lf 129207314784459) (lf 129207314784459)) (lf 16175177963) (lf 1026906486007955484))))) (node (node (node (node (node (lf 155653) (lf 94560953106443) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 9150666023434607001652) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053962173398221003) (lf 6494001596149522546714) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 16175177933)) (node (node (lf 95118293049477) (lf 1008926169741606923) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 9150593983432754987092) (lf 24741897609229) (lf 24741897609229)) (lf 6107603027) (lf 2040055)) (node (node (lf 12147925139) (lf 918833285130780712) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 1103492968776024076) (lf 99517816152213) (lf 99517816152213)) (lf 2040025) (lf 3227925)) (node (node (lf 18143888187405) (lf 8264961094718503436332) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 134705073422430) (lf 15235326147) (lf 15235326147)) (lf 7181492323) (lf 3391835))) (node (node (node (lf 1597603) (lf 1053936877918584843) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 9150548930943806783542) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121509793849485) (lf 765702103586127908) (lf 121509793849485) (lf 121509793849485)) (lf 1892559)) (node (node (lf 1187975) (lf 1080990361923141643) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907596) (lf 9150666042126304673878) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 12544308436063486623764) (lf 1153058410315284696)) (node (node (lf 1237015) (lf 1035927976698888232) (lf 1237015) (lf 1237015)) (node (lf 1107986125593821334) (lf 1103503964429336596) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 990912328639266970) (lf 3244321)) (node (node (lf 2214846487) (lf 7527091336166825705524) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311491) (lf 6272586616372495335436) (lf 125907840311491) (lf 125907840311491)) (lf 13134604253569890156580) (lf 3359079))) (node (node (node (lf 11074183301) (lf 1053941277911760948) (lf 11074183301) (lf 11074183301)) (node (lf 3288670247) (lf 8265096210403906191418) (lf 3288670247) (lf 3288670247)) (node (lf 1712335) (lf 909820590197129258) (lf 1712335) (lf 1712335)) (lf 974931)) (node (node (lf 9731940489) (lf 8633886960198017777692) (lf 9731940489) (lf 9731940489)) (node (lf 1564847) (lf 8855473108646722584676) (lf 1564847) (lf 1564847)) (lf 122610110881991) (lf 2105535)) (node (node (lf 14563942551) (lf 1035944469373550632) (lf 14563942551) (lf 14563942551)) (node (lf 1414164371814629418) (lf 1103496268653133856) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 53332690001999) (lf 3359035)) (node (node (lf 8191210140627843104918) (lf 8265060178308352278580) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13893165251) (lf 7969759128750899150860) (lf 13893165251) (lf 13893165251)) (lf 127008828350631) (lf 3359091))) (node (node (node (lf 1188972292462395396) (lf 1053954470104891403) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 90068884478223274941366282) (lf 9150548943038434689100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 15101206735) (lf 2007157)) (node (node (lf 10403094675) (lf 8486529180390187106332) (lf 10403094675) (lf 10403094675)) (node (lf 3557187619) (lf 1103489669972656136) (lf 3557187619) (lf 3557187619)) (lf 66526963769429) (lf 3482023)) (node (node (lf 120407194837147) (lf 1035953265466703912) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325103) (lf 1103496269324222506) (lf 12819325103) (lf 12819325103)) (lf 53332690018337) (lf 3342663)) (node (node (lf 2885984291) (lf 8412697181293080428596) (lf 2885984291) (lf 2885984291)) (node (lf 118761216065732) (lf 8191075026037589147668) (lf 118761216065732) (lf 118761216065732)) (lf 199018786078794) (lf 3391869)))) (node (node (node (node (lf 286739) (lf 117656804573224) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 8412634131997808754742) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921925) (lf 7453250302382673575962) (lf 44535388921925) (lf 44535388921925)) (lf 15906480301)) (node (node (lf 774704907479523460) (lf 1117012563415990362) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1351104630041640972) (lf 9150621005030519259220) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 14295916739) (lf 2023655)) (node (node (lf 117110136283283) (lf 1008905279020367912) (lf 117110136283283) (lf 117110136283283)) (node (lf 134152566636692) (lf 134699570495500) (lf 134152566636692) (lf 134152566636692)) (lf 1558297154224275482) (lf 3227927)) (node (node (lf 1279039888305586188) (lf 9150404810258172526636) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161633475) (lf 7453223270889304653832) (lf 14161633475) (lf 14161633475)) (lf 15369789635) (lf 3318163))) (node (node (node (lf 2483101701) (lf 918833285130780683) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 8412724203990356328502) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707800064226900869260) (lf 972867686445547556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129454063665)) (node (node (lf 1302663) (lf 1117021359509012586) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 9150612001129799385178) (lf 3154468903) (lf 3154468903)) (lf 121510330671253) (lf 3113076)) (node (node (lf 12282159251) (lf 954865381221548072) (lf 12282159251) (lf 12282159251)) (node (lf 3691421737) (lf 1103496267982045206) (lf 3691421737) (lf 3691421737)) (lf 14832853197) (lf 3260709)) (node (node (lf 6375596055) (lf 8264961099116549947444) (lf 6375596055) (lf 6375596055)) (node (lf 13758931077) (lf 6272613637970259607564) (lf 13758931077) (lf 13758931077)) (lf 130307497435301) (lf 3359083))) (node (node (node (lf 73735) (lf 1116991671687872523) (lf 73735) (lf 73735)) (node (lf 57727112241161) (lf 8634040099078023069754) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972615) (lf 8191327254005001420868) (lf 14966972615) (lf 14966972615)) (lf 13651122103079349665842)) (node (node (lf 10805715081) (lf 9150404801462079504412) (lf 10805715081) (lf 10805715081)) (node (lf 62125695672361) (lf 9150639029324633423974) (lf 62125695672361) (lf 62125695672361)) (lf 118211661586583) (lf 1827007)) (node (node (lf 14563844233) (lf 1008923970718318632) (lf 14563844233) (lf 14563844233)) (node (lf 105015911276699) (lf 1103473179177041956) (lf 105015911276699) (lf 105015911276699)) (lf 15101321431) (lf 3506491)) (node (node (lf 6509830173) (lf 8265096207105371308084) (lf 6509830173) (lf 6509830173)) (node (lf 15503843527) (lf 792710507210866700) (lf 15503843527) (lf 15503843527)) (lf 1108012517094375590) (lf 3506547))) (node (node (node (lf 106507) (lf 1008922871206674443) (lf 106507) (lf 106507)) (node (lf 129204227498147) (lf 9150611993433217990732) (lf 129204227498147) (lf 129204227498147)) (lf 16174948557) (lf 958517)) (node (node (lf 14161207443) (lf 8855473069064303984668) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 1103503963624030216) (lf 12550840499) (lf 12550840499)) (lf 15101272279) (lf 3211529)) (node (node (lf 102815008776339) (lf 1053968763756265512) (lf 102815008776339) (lf 102815008776339)) (node (lf 860289795624386718) (lf 1103500667773452336) (lf 860289795624386718) (lf 860289795624386718)) (lf 1585320401457315872) (lf 3457357)) (node (node (lf 11208532131) (lf 8412724202890844700724) (lf 11208532131) (lf 11208532131)) (node (lf 118761216065672) (lf 7674584206371291693076) (lf 118761216065672) (lf 118761216065672)) (lf 15906726091) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 136348502523944) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 8265096208204882935862) (lf 99517413499013) (lf 99517413499013)) (node (lf 1495239061920104516) (lf 7453250305681208459296) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1974503)) (node (node (lf 918828892453707908) (lf 1117015861950873696) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 95119232770189) (lf 8412724221582542372950) (lf 95119232770189) (lf 95119232770189)) (lf 14430134419) (lf 16577781943)) (node (node (lf 12147925125) (lf 1080962874132037672) (lf 12147925125) (lf 12147925125)) (node (lf 3691307031) (lf 1103475377126588436) (lf 3691307031) (lf 3691307031)) (lf 121510733439179) (lf 3195163)) (node (node (lf 88521223348365) (lf 9150539918246993887276) (lf 88521223348365) (lf 88521223348365)) (node (lf 46734412128323) (lf 7453277314084833198088) (lf 46734412128323) (lf 46734412128323)) (lf 15772442819) (lf 3490145))) (node (node (node (lf 4630683653) (lf 963869282075574283) (lf 4630683653) (lf 4630683653)) (node (lf 819750800901554310) (lf 8634103147273783115830) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 792724800862027814) (lf 1695823) (lf 1695823)) (lf 1657386792259289136)) (node (node (lf 1695903) (lf 963856087935942684) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 8486529217773582450784) (lf 11879702695) (lf 11879702695)) (lf 9003002017000365523092) (lf 2007277)) (node (node (lf 14429905047) (lf 1116994970222805032) (lf 14429905047) (lf 14429905047)) (node (lf 8120623145) (lf 1103489671180615706) (lf 8120623145) (lf 8120623145)) (lf 15101304989) (lf 3244331)) (node (node (lf 12819112095) (lf 8855256909476329340980) (lf 12819112095) (lf 12819112095)) (node (lf 125908377247941) (lf 7453223273088327909388) (lf 125908377247941) (lf 125908377247941)) (lf 9003074083391570215076) (lf 3506539))) (node (node (node (lf 1122439) (lf 1116992771199516679) (lf 1122439) (lf 1122439)) (node (lf 7046766629) (lf 8634085135074296856634) (lf 7046766629) (lf 7046766629)) (lf 62128917192781) (lf 2007219)) (node (node (lf 14027071633) (lf 9150422815860589019164) (lf 14027071633) (lf 14027071633)) (node (lf 132503030833297) (lf 1103463281693196296) (lf 132503030833297) (lf 132503030833297)) (lf 9076798002144061571222) (lf 2105569)) (node (node (lf 118757994446996) (lf 1026940568519524392) (lf 118757994446996) (lf 118757994446996)) (node (lf 104466155454618) (lf 1103490771363348516) (lf 104466155454618) (lf 104466155454618)) (lf 14967070935) (lf 3408193)) (node (node (lf 15100813471) (lf 8855392017465150701620) (lf 15100813471) (lf 15100813471)) (node (lf 14564253893) (lf 909804097522712588) (lf 14564253893) (lf 14564253893)) (lf 66528037642343) (lf 3408249))) (node (node (node (lf 1155085) (lf 1053958868151468043) (lf 1155085) (lf 1155085)) (node (lf 837765199746654370) (lf 9150666036628746534988) (lf 837765199746654370) (lf 837765199746654370)) (lf 132505178579089) (lf 2007221)) (node (node (lf 1220629) (lf 810742494416699432) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 1103466580496564236) (lf 12282388643) (lf 12282388643)) (lf 16711885015) (lf 3326217)) (node (node (lf 981871590655615122) (lf 1117024657037197352) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 401441) (lf 134703328591940) (lf 401441) (lf 401441)) (lf 8302034753247350751392) (lf 3342673)) (node (node (lf 11476983971) (lf 8634103146174271488052) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 6493947550754970746902) (lf 120410416455883) (lf 120410416455883)) (lf 15772246187) (lf 810733703893778460)))) (node (node (node (node (lf 1335431) (lf 981879282806915083) (lf 1335431) (lf 1335431)) (node (lf 810742502000967812) (lf 8265105215404137693238) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912724082885) (lf 972865487422292000) (lf 114912724082885) (lf 114912724082885)) (lf 1974447)) (node (node (lf 385035) (lf 1117018059967332359) (lf 385035) (lf 385035)) (node (lf 130304007577765) (lf 8855464093750886432854) (lf 130304007577765) (lf 130304007577765)) (lf 48933972369477) (lf 8121147497)) (node (node (lf 117108525670533) (lf 963870381587218472) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 1103490770289606676) (lf 105015642742935) (lf 105015642742935)) (lf 120410684874907) (lf 3440925)) (node (node (lf 990878240020267148) (lf 9150611975841031946284) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13758931139) (lf 6272559594774731063308) (lf 13758931139) (lf 13758931139)) (lf 55531981545509) (lf 3424613))) (node (node (node (lf 11074084997) (lf 1008905279020367883) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 9150620988537844842550) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989319) (lf 7969786166841337839658) (lf 6375989319) (lf 6375989319)) (lf 974965)) (node (node (lf 5435957261) (lf 1116978477548240924) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 9150621011627589025888) (lf 12819226795) (lf 12819226795)) (lf 103367511432038939215151126) (lf 2105591)) (node (node (lf 10805764245) (lf 1117004865827602472) (lf 10805764245) (lf 10805764245)) (node (lf 991273) (lf 1103475377931894816) (lf 991273) (lf 991273)) (lf 8265136760400524181660) (lf 3506477)) (node (node (lf 14966579355) (lf 8633913994989921583156) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172895966150788) (lf 6494019602851450667020) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13208400238713586335782) (lf 3441009))) (node (node (node (lf 1122313) (lf 1080966172666970123) (lf 1122313) (lf 1122313)) (node (lf 7046766601) (lf 9150620990736868098106) (lf 7046766601) (lf 7046766601)) (lf 12396716473473078771728) (lf 1859795)) (node (node (lf 1543675923) (lf 9150539909450900865052) (lf 1543675923) (lf 1543675923)) (node (lf 131953275011216) (lf 1103472077786349576) (lf 131953275011216) (lf 131953275011216)) (lf 1777753) (lf 3187075)) (node (node (lf 1269787) (lf 1026943867054456872) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 1103503965503078436) (lf 4228341815) (lf 4228341815)) (lf 14967038111) (lf 3547567)) (node (node (lf 15100813457) (lf 8486466143189543338036) (lf 15100813457) (lf 15100813457)) (node (lf 14564335813) (lf 6051252713483388846100) (lf 14564335813) (lf 14564335813)) (lf 62129454227497) (lf 3506553))) (node (node (node (lf 86321394720901) (lf 1026938371845161046) (lf 86321394720901) (lf 86321394720901)) (node (lf 1053944579064422562) (lf 9150566961834990714964) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 132506252353681) (lf 8121147447)) (node (node (lf 46732801122309) (lf 1035922479140667432) (lf 46732801122309) (lf 46732801122309)) (node (lf 1482805) (lf 1103475376589717516) (lf 1482805) (lf 1482805)) (lf 1777877) (lf 3162383)) (node (node (lf 1286173) (lf 8633886968994110799916) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 1103503968455868496) (lf 5033746499) (lf 5033746499)) (lf 9445746396616225063072) (lf 3490133)) (node (node (lf 15235113123) (lf 8855473082258443518004) (lf 15235113123) (lf 15235113123)) (node (lf 120410416439491) (lf 7305631313796454940698) (lf 120410416439491) (lf 120410416439491)) (lf 15906726117) (lf 1035913683047514123))))) (node (node (node (node (node (lf 286725) (lf 98965106622504) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 8264979114614571089974) (lf 55528894308389) (lf 55528894308389)) (node (lf 1053962173263995074) (lf 7453232287984164061210) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 16175177901)) (node (node (lf 112710479093893) (lf 1035947767908483083) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055082509) (lf 8486529211176512684116) (lf 26941055082509) (lf 26941055082509)) (lf 6107619411) (lf 16712130791)) (node (node (lf 14295408787) (lf 954862082686615592) (lf 14295408787) (lf 14295408787)) (node (lf 134152566751396) (lf 1103496267310956556) (lf 134152566751396) (lf 134152566751396)) (lf 1794139) (lf 3277077)) (node (node (lf 1279039888305635348) (lf 8412535047308448284716) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13624729795) (lf 6272523563778688778248) (lf 13624729795) (lf 13624729795)) (lf 6913024035) (lf 3440987))) (node (node (node (lf 873787397950718084) (lf 1080958476085461003) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1026919682631049348) (lf 8265123229802647207990) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 114912724033677) (lf 7453277329477995986980) (lf 114912724033677) (lf 114912724033677)) (lf 1892527)) (node (node (lf 1302673) (lf 1117019160485757030) (lf 1302673) (lf 1302673)) (node (lf 1062944631225090188) (lf 9150593986731289870426) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 12544308434414017740820) (lf 140754200477940)) (node (node (lf 10256632915856606773254) (lf 1053942375476805672) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107989974220062870) (lf 1103469879702585366) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 999919527894007962) (lf 3277089)) (node (node (lf 2080595991) (lf 7822239241346715402292) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182403) (lf 7305604284502109274124) (lf 125908377182403) (lf 125908377182403)) (lf 13134604255219358924836) (lf 3408231))) (node (node (node (lf 13221666949) (lf 1053941275965161483) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 8412670162993851039802) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893198023) (lf 972870984980430890) (lf 13893198023) (lf 13893198023)) (lf 811091)) (node (node (lf 10805715085) (lf 9150395794262824747036) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 9150621013826612281444) (lf 1450033) (lf 1450033)) (lf 122610110881943) (lf 17248805055)) (node (node (lf 14563860617) (lf 1053958868151468072) (lf 14563860617) (lf 14563860617)) (node (lf 1414164371814629402) (lf 1103500666699710496) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 123710025195735) (lf 3391803)) (node (node (lf 1318945) (lf 8633995059783214399540) (lf 1318945) (lf 1318945)) (node (lf 14430036163) (lf 8191120057635816423436) (lf 14430036163) (lf 14430036163)) (lf 16577781927) (lf 3391859))) (node (node (node (lf 1188972292932182022) (lf 1080976068271767563) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 102816082665643) (lf 9150593979034708475980) (lf 102816082665643) (lf 102816082665643)) (lf 16174948559) (lf 991349)) (node (node (lf 12013707411) (lf 8634103132980131954716) (lf 12013707411) (lf 12013707411)) (node (lf 3557187603) (lf 1103490769484300296) (lf 3557187603) (lf 3557187603)) (lf 123709622509781) (lf 3514795)) (node (node (lf 102814874558611) (lf 1053967664244621352) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325087) (lf 1103500667370799146) (lf 12819325087) (lf 12819325087)) (lf 53332689952801) (lf 3375437)) (node (node (lf 3422855203) (lf 8634058110177997701172) (lf 3422855203) (lf 3422855203)) (node (lf 972891882010476680) (lf 720657311219318804) (lf 972891882010476680) (lf 972891882010476680)) (lf 199018786078762) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 123154362794024) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 8633995060882726027318) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388921869) (lf 792718203792261146) (lf 44535388921869) (lf 44535388921869)) (lf 8855504637150434525356)) (node (node (lf 918820095555379332) (lf 1026943867054456843) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1351106279510409228) (lf 9150639019429028773972) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 14295916691) (lf 2023639)) (node (node (lf 10537312389) (lf 1026919677798285352) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 1103469879568367636) (lf 1499191) (lf 1499191)) (lf 1558297154224209946) (lf 3293463)) (node (node (lf 88521223397525) (lf 9150422824656682041388) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235375299) (lf 6494001586253917896712) (lf 15235375299) (lf 15235375299)) (lf 15369789603) (lf 3375457))) (node (node (node (lf 4630585349) (lf 954862086109429812) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360931) (lf 8486511180285328752694) (lf 100617059360931) (lf 100617059360931)) (node (lf 8707854109071898132620) (lf 6494019617145101828134) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 202317723664464)) (node (node (lf 1433735) (lf 1117024658043895920) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 9150621008329054142554) (lf 4228243499) (lf 4228243499)) (lf 9003002018649834406084) (lf 2105589)) (node (node (lf 14429642899) (lf 1026922976333217832) (lf 14429642899) (lf 14429642899)) (node (lf 8120623157) (lf 1103469879971020826) (lf 8120623157) (lf 8120623157)) (lf 14832853149) (lf 3162407)) (node (node (lf 6375858207) (lf 8412535051706494795828) (lf 6375858207) (lf 6375858207)) (node (lf 15369674949) (lf 7305631306099873546252) (lf 15369674949) (lf 15369674949)) (lf 1099008066820260036) (lf 3391851))) (node (node (node (lf 188423) (lf 954863185621057590) (lf 188423) (lf 188423)) (node (lf 3288670245) (lf 9150548933142830039098) (lf 3288670245) (lf 3288670245)) (node (lf 1695943) (lf 936859780147445834) (lf 1695943) (lf 1695943)) (lf 2023669)) (node (node (lf 11879456905) (lf 8264979100320919928860) (lf 11879456905) (lf 11879456905)) (node (lf 7583703085) (lf 9150666050922397696102) (lf 7583703085) (lf 7583703085)) (lf 122609976533143) (lf 140753998954686)) (node (node (lf 14563942537) (lf 1026938369496236072) (lf 14563942537) (lf 14563942537)) (node (lf 105015911211163) (lf 1103475378200330276) (lf 105015911211163) (lf 105015911211163)) (lf 123710025162911) (lf 3522875)) (node (node (lf 10625756950164884652048) (lf 8412670159695316156468) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15503909063) (lf 7453340366678639755276) (lf 15503909063) (lf 15503909063)) (lf 62129454243941) (lf 3539315))) (node (node (node (lf 221195) (lf 1026937272333533268) (lf 221195) (lf 221195)) (node (lf 129205167038635) (lf 8855473095452583051340) (lf 129205167038635) (lf 129205167038635)) (lf 14027432081) (lf 2040053)) (node (node (lf 12013756563) (lf 9150620974244193681436) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 134699302060040) (lf 12148170915) (lf 12148170915)) (lf 15101272279) (lf 3227913)) (node (node (lf 120409073901723) (lf 1080990361923141672) (lf 120409073901723) (lf 120409073901723)) (node (lf 516145) (lf 1103492972534120516) (lf 516145) (lf 516145)) (lf 1585320401457250336) (lf 3490125)) (node (node (lf 11476967587) (lf 8634085131775761973300) (lf 11476967587) (lf 11476967587)) (node (lf 118761216049288) (lf 8191093040436098662420) (lf 118761216049288) (lf 118761216049288)) (lf 15906726059) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 810742494416699403) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 8412670160794827784246) (lf 125906229502117) (lf 125906229502117)) (node (lf 1495239061920104460) (lf 7674728328156437577760) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16175128783)) (node (node (lf 139275) (lf 1035953265466703883) (lf 139275) (lf 139275)) (node (lf 130303739125925) (lf 8855446079352376918102) (lf 130303739125925) (lf 130303739125925)) (lf 14698569923) (lf 16577650871)) (node (node (lf 14295408773) (lf 1116991671687872552) (lf 14295408773) (lf 14295408773)) (node (lf 34638307680279) (lf 1103478675661520916) (lf 34638307680279) (lf 34638307680279)) (lf 121510733373595) (lf 3244315)) (node (node (lf 720662262378037388) (lf 9150548925446248644652) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042086981) (lf 792708308187611144) (lf 55531042086981) (lf 55531042086981)) (lf 15772442787) (lf 3514795))) (node (node (node (lf 4630814725) (lf 981883683873701940) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 8855464076158700388406) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 7453340380972290916390) (lf 5436465227) (lf 5436465227)) (lf 16175177905)) (node (node (lf 1695919) (lf 1026906483658653724) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 8634103170363527299168) (lf 12819243183) (lf 12819243183)) (lf 9003002018649834291348) (lf 2007261)) (node (node (lf 118209782145171) (lf 1026932871938015272) (lf 118209782145171) (lf 118209782145171)) (node (lf 434217) (lf 1103496268250480666) (lf 434217) (lf 434217)) (lf 14832804045) (lf 3375405)) (node (node (lf 14966595743) (lf 9150404814656219037748) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289221) (lf 738667311682322444) (lf 117111747289221) (lf 117111747289221)) (lf 1099008066820014244) (lf 3539307))) (node (node (node (lf 1237127) (lf 1116992772206690358) (lf 1237127) (lf 1237127)) (node (lf 57727112224777) (lf 9150593969139103825978) (lf 57727112224777) (lf 57727112224777)) (lf 12396716473473078771788) (lf 2023651)) (node (node (lf 14027202705) (lf 9150503880653881835548) (lf 14027202705) (lf 14027202705)) (node (lf 97318457409680) (lf 1103464381204840456) (lf 97318457409680) (lf 97318457409680)) (lf 9076770979996205891734) (lf 17249018097)) (node (node (lf 118757323341960) (lf 1035947767908483112) (lf 118757323341960) (lf 118757323341960)) (node (lf 104466155389082) (lf 1103492970386636836) (lf 104466155389082) (lf 104466155389082)) (lf 14967070927) (lf 3440961)) (node (node (lf 10805813393) (lf 9150539922645040398388) (lf 10805813393) (lf 10805813393)) (node (lf 13356277897) (lf 972854492306014220) (lf 13356277897) (lf 13356277897)) (lf 62129454243881) (lf 3424633))) (node (node (node (lf 42334217805837) (lf 1080980466318344203) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053937981860438178) (lf 8412679184486756958292) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 16175079633) (lf 2023543)) (node (node (lf 46731190509587) (lf 819749693805658152) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282388627) (lf 1103469879031496716) (lf 12282388627) (lf 12282388627)) (lf 15101272277) (lf 3178765)) (node (node (lf 981886983952629915) (lf 6715425585324827770924) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 175926021586976) (lf 1103496271203270726) (lf 175926021586976) (lf 175926021586976)) (lf 9445746397716005191840) (lf 3375445)) (node (node (lf 12013854883) (lf 8855464075059188760628) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 747680008495218710) (lf 120410282221763) (lf 120410282221763)) (lf 129207851638955) (lf 963856091224653852)))) (node (node (node (node (lf 1597575) (lf 1008900880973791243) (lf 1597575) (lf 1597575)) (node (lf 1026919682631049378) (lf 8412679167994082541622) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 130306155323595) (lf 6494001601647080685604) (lf 130306155323595) (lf 130306155323595)) (lf 1925351)) (node (node (lf 647179) (lf 1117018060974129252) (lf 647179) (lf 647179)) (node (lf 130304007577741) (lf 9150611998930776129622) (lf 130304007577741) (lf 130304007577741)) (lf 46734814781461) (lf 8121032793)) (node (node (lf 117110136348821) (lf 981884780365135912) (lf 117110136348821) (lf 117110136348821)) (node (lf 855784546461073558) (lf 1103492969312894996) (lf 855784546461073558) (lf 855784546461073558)) (lf 999920078253867210) (lf 3473693)) (node (node (lf 990879889489035404) (lf 9150620983040286703660) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14295802051) (lf 7305577262904345001996) (lf 14295802051) (lf 14295802051)) (lf 57731139018789) (lf 3457381))) (node (node (node (lf 10000375941) (lf 1026919680147488820) (lf 10000375941) (lf 10000375941)) (node (lf 2751782949) (lf 9150639002936354357302) (lf 2751782949) (lf 2751782949)) (node (lf 14027448523) (lf 792726999885283370) (lf 14027448523) (lf 14027448523)) (lf 958563)) (node (node (lf 2214731785) (lf 9150359765465805717532) (lf 2214731785) (lf 2214731785)) (node (lf 1433771) (lf 9150639026026098540640) (lf 1433771) (lf 1433771)) (lf 103367511405016791359471638) (lf 17249001695)) (node (node (lf 10134659209) (lf 963886874261880872) (lf 10134659209) (lf 10134659209)) (node (lf 1531963) (lf 792721503199559712) (lf 1531963) (lf 1531963)) (lf 1826911) (lf 3522861)) (node (node (lf 12819095703) (lf 9150422829054728552500) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 7305676342096147333132) (lf 1630279) (lf 1630279)) (lf 108203214755541699262988326) (lf 3457393))) (node (node (node (lf 9740061023700435124228) (lf 1116994971229945914) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 9150639005135377612858) (lf 1400875) (lf 1400875)) (lf 14027448525) (lf 1859763)) (node (node (lf 1812111379) (lf 9150548916650155622428) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 1103473177297993736) (lf 1466419) (lf 1466419)) (lf 53332287348821) (lf 3195139)) (node (node (lf 50031738724379) (lf 1035951066443415592) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148527) (lf 134701181108260) (lf 34638576148527) (lf 34638576148527)) (lf 8265145767599913156766) (lf 3162439)) (node (node (lf 1008894837821505680) (lf 8634040095779488186420) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14027366537) (lf 6125039689778361270292) (lf 14027366537) (lf 14027366537)) (lf 66527500738601) (lf 3187075))) (node (node (node (lf 95118293082253) (lf 1035945568885194763) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 8412724220483030745172) (lf 1417261) (lf 1417261)) (lf 8855446076609906966672) (lf 7986798679)) (node (node (lf 10182836931262867980292) (lf 1116987273641295912) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557187605) (lf 792710508083281932) (lf 3557187605) (lf 3557187605)) (lf 16711950553) (lf 3211535)) (node (node (lf 18143888236565) (lf 9150395803058917769260) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 134704133898320) (lf 13356277955) (lf 13356277955)) (lf 1859683) (lf 3539285)) (node (node (lf 8338730055520019054755) (lf 9150620987438333214772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314768067) (lf 7969714100451206758426) (lf 129207314768067) (lf 129207314768067)) (lf 15906726093) (lf 1053928083772227612))))) (node (node (node (node (node (lf 548869) (lf 100064618266664) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 9150422830154240180278) (lf 55528894341157) (lf 55528894341157)) (node (lf 1053962173398212802) (lf 6494019610548032061466) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 15906676941)) (node (node (lf 112711552835717) (lf 1053962166686400523) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351106279510458404) (lf 8855464092651374805076) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 14430150867) (lf 16712130775)) (node (node (lf 99516339626131) (lf 963869282075574312) (lf 99516339626131) (lf 99516339626131)) (node (lf 134152566751380) (lf 1103500665357533196) (lf 134152566751380) (lf 134152566751380)) (lf 52232909840411) (lf 3162391)) (node (node (lf 1279039888305635340) (lf 8486322023603420708908) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161600707) (lf 7453115184498247565320) (lf 14161600707) (lf 14161600707)) (lf 15504023779) (lf 3473755))) (node (node (node (lf 872488965) (lf 819754097288069172) (lf 872488965) (lf 872488965)) (node (lf 56628540153895) (lf 8412697182392592056374) (lf 56628540153895) (lf 56628540153895)) (node (lf 8707854109071898132676) (lf 792723701350400036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1080992568866095278)) (node (node (lf 1433745) (lf 1117019159478976523) (lf 1433745) (lf 1433745)) (node (lf 1062946280693858444) (lf 8486529214475047567450) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 12544308436063486509076) (lf 1153058410315284696)) (node (node (lf 10256777031044682629126) (lf 1080963973643681832) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653868811560468630) (lf 1103472078725873686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101305051) (lf 3178789)) (node (node (lf 4228112411) (lf 7896026217641687826484) (lf 4228112411) (lf 4228112411)) (node (lf 14295867589) (lf 7453178237092054122508) (lf 14295867589) (lf 14295867589)) (lf 130307497681061) (lf 3424615))) (node (node (node (lf 13221798021) (lf 1080962874132037643) (lf 13221798021) (lf 13221798021)) (node (lf 2751782921) (lf 8634031091878768312378) (lf 2751782921) (lf 2751782921)) (node (lf 14966972619) (lf 972874283515314224) (lf 14966972619) (lf 14966972619)) (lf 811059)) (node (node (lf 11879456909) (lf 8264961085922410414108) (lf 11879456909) (lf 11879456909)) (node (lf 62125695688745) (lf 9150639028225121796196) (lf 62125695688745) (lf 62125695688745)) (lf 119311441649815) (lf 2023615)) (node (node (lf 10805747849) (lf 1080980466318344232) (lf 10805747849) (lf 10805747849)) (node (lf 1414162721943142426) (lf 1103503965234642976) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15101321435) (lf 3440955)) (node (node (lf 53328528793629) (lf 9150503893848021368884) (lf 53328528793629) (lf 53328528793629)) (node (lf 15503777987) (lf 765688909446594572) (lf 15503777987) (lf 15503777987)) (lf 15503777959) (lf 3424627))) (node (node (node (lf 1122437) (lf 963886877550231636) (lf 1122437) (lf 1122437)) (node (lf 129204361732267) (lf 8486529206778466173004) (lf 129204361732267) (lf 129204361732267)) (lf 132506252353743) (lf 958565)) (node (node (lf 14161191059) (lf 8855464061865049227292) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 1103496267042521096) (lf 3959873587) (lf 3959873587)) (lf 14564384981) (lf 3383707)) (node (node (lf 120407060603027) (lf 1080989262411497512) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292335) (lf 855780694075883568) (lf 12819292335) (lf 12819292335)) (lf 53332287299617) (lf 3391821)) (node (node (lf 6644080675) (lf 8855419039062914973748) (lf 6644080675) (lf 6644080675)) (node (lf 114362498449544) (lf 7231862348601457147924) (lf 114362498449544) (lf 114362498449544)) (lf 199018785882154) (lf 3441021)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125351036780555) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 9150503894947532996662) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 7453223284083444187168) (lf 42336231399437) (lf 42336231399437)) (lf 16175161575)) (node (node (lf 918828891648401540) (lf 1035951066443415563) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390292645) (lf 9150666041026793046100) (lf 97318390292645) (lf 97318390292645)) (lf 14698602707) (lf 2023607)) (node (node (lf 12147990677) (lf 1035926877187244072) (lf 12147990677) (lf 12147990677)) (node (lf 4228309043) (lf 1103472078591655956) (lf 4228309043) (lf 4228309043)) (lf 1558295504352788506) (lf 3326231)) (node (node (lf 88521223397517) (lf 9150503889449974857772) (lf 88521223397517) (lf 88521223397517)) (node (lf 8338874188302428700867) (lf 747672311913824264) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15504007363) (lf 3408225))) (node (node (node (lf 4630618117) (lf 954862082686615563) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298467) (lf 9150593966940080570422) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854107422429315212) (lf 765703203097755686) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 202317723664432)) (node (node (lf 1695879) (lf 810733698323644444) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 9150639022727563657306) (lf 4228243495) (lf 4228243495)) (lf 9003002018649834406036) (lf 2105581)) (node (node (lf 12282224791) (lf 1035930175722176552) (lf 12282224791) (lf 12282224791)) (node (lf 450601) (lf 1103472078994309146) (lf 450601) (lf 450601)) (lf 15101305045) (lf 3309863)) (node (node (lf 10805829787) (lf 8486322028001467220020) (lf 10805829787) (lf 10805829787)) (node (lf 14295801989) (lf 7453205258689818394636) (lf 14295801989) (lf 14295801989)) (lf 1099008066820260004) (lf 3441003))) (node (node (node (lf 319495) (lf 1008906381149601846) (lf 319495) (lf 319495)) (node (lf 26940786647049) (lf 9150566947541339553850) (lf 26940786647049) (lf 26940786647049)) (lf 1827023) (lf 2007267)) (node (node (lf 14026940553) (lf 8412553052910864777244) (lf 14026940553) (lf 14026940553)) (node (lf 7583703081) (lf 9150666053121420951658) (lf 7583703081) (lf 7583703081)) (lf 9076798002144061571270) (lf 2105593)) (node (node (lf 87970997764232) (lf 1080981565829988392) (lf 87970997764232) (lf 87970997764232)) (node (lf 102816351084699) (lf 1103486373316771876) (lf 102816351084699) (lf 102816351084699)) (lf 15101321423) (lf 3350935)) (node (node (lf 10805829789) (lf 8486457135990288580660) (lf 10805829789) (lf 10805829789)) (node (lf 8486466157489704943750) (lf 7453376395475658784780) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 66527500755045) (lf 3252619))) (node (node (node (lf 352267) (lf 1035944469373550603) (lf 352267) (lf 352267)) (node (lf 102816082649251) (lf 9150621000632472748108) (lf 102816082649251) (lf 102816082649251)) (lf 132506252353741) (lf 2007269)) (node (node (lf 14161240211) (lf 9150638988642703196188) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 1103463281961631756) (lf 12148170899) (lf 12148170899)) (lf 16711885015) (lf 3260681)) (node (node (lf 120409073868947) (lf 1117019159478976552) (lf 120409073868947) (lf 120409073868947)) (node (lf 516129) (lf 1103496271069052996) (lf 516129) (lf 516129)) (lf 1585320401054597152) (lf 3539277)) (node (node (lf 12013838499) (lf 9150593965840568942644) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 7453250299084138692628) (lf 1663051) (lf 1663051)) (lf 15772442827) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 918828887084204043) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 8634031089679745056822) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495237412451287052) (lf 7969876233336327274528) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16175128751)) (node (node (lf 253969) (lf 1053967664244621323) (lf 253969) (lf 253969)) (node (lf 130303739125901) (lf 9150593984532266614870) (lf 130303739125901) (lf 130303739125901)) (lf 14698569875) (lf 2039929)) (node (node (lf 14295670933) (lf 918834384642424872) (lf 14295670933) (lf 14295670933)) (node (lf 34638307581975) (lf 1103486372243030036) (lf 34638307581975) (lf 34638307581975)) (lf 122610245066907) (lf 3326235)) (node (node (lf 990879889489084564) (lf 9150566939844758159404) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 46734412128261) (lf 972852293282758664) (lf 46734412128261) (lf 46734412128261)) (lf 8634112179769926238370) (lf 3375461))) (node (node (node (lf 9463472261) (lf 981883680853491723) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 9150611981338590085174) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465223) (lf 855775195645329446) (lf 5436465223) (lf 5436465223)) (lf 16174948529)) (node (node (lf 927837191354318982) (lf 1035913683047612444) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1450159) (lf 8855464099248444571744) (lf 1450159) (lf 1450159)) (lf 52232775721031) (lf 1941725)) (node (node (lf 118209782210711) (lf 1035940071326973992) (lf 118209782210711) (lf 118209782210711)) (node (lf 991285) (lf 1103500666297057306) (lf 991285) (lf 991285)) (lf 14832803997) (lf 3440941)) (node (node (lf 10671579287) (lf 8264979113515059462196) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311429) (lf 6494001588452941152268) (lf 125907840311429) (lf 125907840311429)) (lf 1892455) (lf 3285391))) (node (node (node (lf 1368199) (lf 1116992771199516683) (lf 1368199) (lf 1368199)) (node (lf 3288670217) (lf 8486529196882861523002) (lf 3288670217) (lf 3288670217)) (lf 12396644407632502292496) (lf 2023635)) (node (node (lf 7674638256168252833928) (lf 8412670146501176623132) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 131953275027628) (lf 1103466580228128776) (lf 131953275027628) (lf 131953275027628)) (lf 9076798002144061472918) (lf 17249018081)) (node (node (lf 118757994446984) (lf 1080983764853276712) (lf 118757994446984) (lf 118757994446984)) (node (lf 102816283967642) (lf 1103496268921569316) (lf 102816283967642) (lf 102816283967642)) (lf 14967070879) (lf 3473729)) (node (node (lf 15100813469) (lf 8265105214304626065460) (lf 15100813469) (lf 15100813469)) (node (lf 14027382921) (lf 6125012668180596998164) (lf 14027382921) (lf 14027382921)) (lf 66527500754985) (lf 3449251))) (node (node (node (lf 80999653353768227677749252) (lf 1117009264881107028) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053944579064430763) (lf 8855401042256591503444) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15101206673) (lf 8121147495)) (node (node (lf 46732801122323) (lf 954857684640038952) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824099) (lf 1103472078054785036) (lf 12550824099) (lf 12550824099)) (lf 15101272277) (lf 3195149)) (node (node (lf 981886983818403986) (lf 7822230229749414133804) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1597507) (lf 1103496271471706186) (lf 1597507) (lf 1597507)) (lf 9445746397716005126304) (lf 3391829)) (node (node (lf 15235080355) (lf 9150611980239078457396) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 792716004769005590) (lf 129206375243971) (lf 129206375243971)) (lf 1062978719843958954) (lf 1008892087498440732)))) (node (node (node (node (lf 1335443) (lf 1026915279751708683) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 8486466144289054965814) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871749) (lf 747687705076613156) (lf 130305886871749) (lf 130305886871749)) (lf 1925327)) (node (node (lf 647199) (lf 1117018059967332363) (lf 647199) (lf 647199)) (node (lf 130303739076749) (lf 9150621006130030886998) (lf 130303739076749) (lf 130303739076749)) (lf 48933972254741) (lf 13872496543863466164312)) (node (node (lf 117110136283269) (lf 1008906378532012072) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974220161190) (lf 1103496267847827476) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 999920078253867162) (lf 3490077)) (node (node (lf 1302559) (lf 9150638997438796218412) (lf 1302559) (lf 1302559)) (node (lf 15369543875) (lf 6272568601973985820684) (lf 15369543875) (lf 15369543875)) (lf 13134604255219359170628) (lf 3506533))) (node (node (node (lf 11074117765) (lf 1026919677798285323) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 9150666024534118629430) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448519) (lf 7674755355251759988778) (lf 14027448519) (lf 14027448519)) (lf 958547)) (node (node (lf 5435957257) (lf 6715425576528734748700) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 9150666047623862812768) (lf 12819226791) (lf 12819226791)) (lf 122610110882003) (lf 17249001663)) (node (node (lf 14563860629) (lf 1008922871206674472) (lf 14563860629) (lf 14563860629)) (node (lf 34638576050203) (lf 1103489671583268896) (lf 34638576050203) (lf 34638576050203)) (lf 53332690034775) (lf 3424565)) (node (node (lf 14966579351) (lf 7822338320538517733428) (lf 14966579351) (lf 14966579351)) (node (lf 12027664488512300269574) (lf 7453250294686092181516) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 15504007367) (lf 3482023))) (node (node (node (lf 1188959098322862084) (lf 1026932871938015243) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 58826892337187) (lf 9150666026733141884986) (lf 58826892337187) (lf 58826892337187)) (lf 123709085573325) (lf 1728691)) (node (node (lf 1812127763) (lf 9150566931048665137180) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 1103475376321282056) (lf 3691421747) (lf 3691421747)) (lf 66526426882133) (lf 3227907)) (node (node (lf 85231410240267290920763402) (lf 1080987063388209192) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309471) (lf 1103496269055787046) (lf 105015911309471) (lf 105015911309471)) (lf 1843297) (lf 3211591)) (node (node (lf 1335331) (lf 9150548929844295155764) (lf 1335331) (lf 1335331)) (node (lf 14564237449) (lf 7305631310497920057364) (lf 14564237449) (lf 14564237449)) (lf 66528037642281) (lf 3219847))) (node (node (node (lf 112710479126669) (lf 1053959967663112203) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131685) (lf 8634085149367948017748) (lf 26941055131685) (lf 26941055131685)) (lf 1728595) (lf 7986798647)) (node (node (lf 10182981059645083369476) (lf 819754091852234792) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3557072917) (lf 1103486371706159116) (lf 3557072917) (lf 3557072917)) (lf 1843417) (lf 3293455)) (node (node (lf 18143888236557) (lf 7822239236948668891180) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 1103503968992739416) (lf 13624713411) (lf 13624713411)) (lf 6913040483) (lf 3359063)) (node (node (lf 1351717) (lf 8855491096656953032756) (lf 1351717) (lf 1351717)) (node (lf 981897982156300482) (lf 6272631660065350516762) (lf 981897982156300482) (lf 981897982156300482)) (lf 15906726061) (lf 1053928081825431563))))))
set_option maxRecDepth 524288 in
private def p26147 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf0203bc06b00ed0efe02883be8457013c1154127809a049a092c04d02491ec62298412860319ac18044a78cd2129a252c6690949128e33484a2894319a425045a58cce16922cfc6670b3d168633385a089df19b427747a78fae1f1a3cdc7d70f4d1e563eb879a8ecf1f943f1475b8fca1d9a007c7cf001d1c0e3e7870281431f7405047598eb61d623a6c75b0e991d063ad87408e7b1d6c39e47218eb61c823c9c7950f251e263ca87888ef71e543bd476d8f2a1db238fc7950e3d1eae3df87b08f531efc3d4476b8f7e1daa3cec7bf0f391e8e3f787aa8ee71fbc3d1474f8e9e1dca392c7b70e491b763ef86dc8e531f7c39446ab8fda1aaa3f3c7eb0d551f8e3f186aa8f9b1fa435547cb8fce1aaa325c7cd0c951f263e5864a8dbf1f24325400f8dbe003a36ec6dd001d33760278cdc99db037c0268cec998b14dc6624d2f834234ba679c05719e532963368ca48d5319b435445af8cde16ba184c673061108ce02b8232846f015c11b423580ae08d211cc057047112be33884ae8273015409c45ad8cde16b22dac66f0b6916c633785b08b6719bc2d944b58ce212d2258c671096112b633884ac896719c425943078ce60c1a185c67306150c1633983048d4b19b43524c9d8ce6327269ac5311a671b4c35c4c6f858631ba698c6070d7134be03680dd02fa057a39cc59300491a8e3df873889df13bc34386a298230dc46084d2d8c16109a1e7c059079d34ae23584268e231f743884d2980420eea693c1b1016d349601183ba9a4707ac10f4d21879a135268fc4ff0af5347624087609a37110405b46e18dc201e268cc4750af5345e06680b68e0b1edc3824d1588ea18e2689c0c9033934463ae86e89a1f13fc2b84d0d81920242685c0c9011533761558cdc9a130ac405b4d0785a602da682c041011933be02b82b3016d0c5e01f809284530c5c1144ce788da02da3e2c02700f11cce376873286f710d4025837a8f1711cc05b46fb857a09ea18cc6ed0ee10c5618c83150ec10d061a0876081431bec050406580960192112c22504551cbe3f287c50c95017e025805e8e1b012c016805e8de3159422d422980961bc43c5872f0452002c0028ce68de3012c378870d19dd1bf600780a10dfa1b723b1c74f0ec51b8637080a09a0707b410d4ce9867e0284674815e9a03010c0f5821a99fb012c05c8cfc99ff029416a4cfd80ee017c67dc6ed0df133e6242853f0a151d163f2874499ef031c14c82d48deb031c14c86f499eb07cc15c827a99e70acc1194cf18d561f4c3f287e28dcb1b943bd47838fca1e0a3eac7d70fa91dde3f287768e87032431c46e78dce1d0a212c425011d338e241876098df110c05b406181860182398c7dd0e611bb63e786ec8f871fbc3a146f78fbe1bda3b0c64b0d5631bc3e1472d8c96338c3cb46f5807e022a370c6fb0fba1bd236dc041011d018601b808a800f1cb439786db0dc21ba43b0800700c10dee1bd83c099df017400181248e171f3c3854007800e0f02383c7dd0e0d33660508cd90dd133b60d2812499d71f7439647138fbe1c4a3aec7dd0eb933a638986fd8fbe1bf2673c12500ba339638387dd0dd11c063ef870099c71fbc3e147278e4e33860f18cdf85fe00c410447ad857e0c8a37fc7e50f59089639780a10dc21bfa10ec21d002a089266ec1e90451336e074817899b31f7437d4cd780ae0afc0f5823299ab015c15f81eb04691ef631786e38dc61ef23edc0170046086a0fbc671074e14d425641f583ea07dc33046e58dca1f6a3f0c7e10d55334e099832299a301fc2184ccf82ba0612666c10f198f19cc17483068adb1aac2b68cc70fc5332e33686d50d451d4664a80248dcf1b9c3a84cc9807e087a663c7e50f1d33160ea8111032d330e338848709d214dc08884ae998319c41758117060d1f1e3e3864a8ef31f5c3bc47818f021fbc38c46858cda1a143524cbf8f121e543a547758eea32f63f787809977034416a4cb98cda1a8a65bc50b0f0b192c3c287d70f8d1dfe3f7877e996b0d4c1aa82f704e91cfe3eb873e9967007c0108596996307ec657c2bd04e932b615c8274995714d430383b3084d32a634f8569194f1f543eb8790994b1b3c35241ef83de07b41ab4ca386a60d5c650c1ed193f0aec13a44d7870a135a534c445070a101a36bc6d714d217342ec8a6e94d329cc2e78a6c8daf29ac53485d314cd1aa636b86a8993b0bac1824c9b815e009264cc6670b4a325e355879b0fae1f9a64ac1ef03e21982649c447080d324602c86a30d0a1a1c1e74c8f8c720adc646c44f016d322e07384989913195432d84d2990f14c42184c85814602ac0ee46a78cda1a0c3534c8385b2320605881dc98ff040c106802489af11141ff44d189ae195c2684c7d87a2134263dc4910926197c328830518f3086410880248993182c63c44bf899212fc0a94c798ca231de29c86b898eb0fc4639c50918e31aac3c08c6f8fde1f82636c5ed18d70af413b4c6983e609ca633c3f10bcd31963e987998fca1e62631c28718c31aac39c87bf0fd1317e328860b18bb14c435c4a9587e2143a231c46308ee02da540c0ef02e529de53b8a8109be2a5253bc4e109c629da62dc48b091a009262cc2cd0c65315e173835b0685315629f84850a11314e198833b123e138448d4c5186620cec4934c4f859a0a1a34fc6650d3d) (q (ReplayFast.packedGroup 6 0x1b3c45386650da2228c369888f0d6201c4035851d07f221842298895864a1052410c4890a3917b60c386cf114e19940ecc7e10f4617b20c3cd7103b2228c0c387870f5634c44508d73112a19bc35c86091a1e20826b8c1870f123614447852f10de19a43f34d31830e076445187891a62343c2ff88209a631ae433187e69a1f061c3c386a31a0f01ac037875a8bdb01c403785e6883b0b4468341d9830e1e1c3d58d70830f01b4038818708fe0764287888483b310746c2888f0bda061c32b86110c32186c3668d9d0fe201c4035806f092a0764290840108de15dc0d981db016d076624b86570c32186c366851b0372076405b817108f60d342bb8d6d177d061e20e8d85111e17b46ce87f100da01c4698886f030e1fec6b788850a3e058c0ecc61b0c3202dc0ec847b0aed061e20e8d85111e11d40c3471d8c3602da0c3cd85111e36742f6841d0aee07140c38d0f1ae9061e20e806d00d619bc44a8611030e228438e87ab1ae535d66c2888f1b3a1ae2698cd85111e17b46ce8da9083a361444785ed1afa186430d86cd1b3a1fc423d80b70372147c6d2888483b307640e880b69a1f01b4038806b0c0635d443087b50f661c843b68415030e11440e2857699230444257475b859a0a222f6c06d00e214f42a3854b110a21f424285108bd70b0c313441d9b0a223c6ce8da5110a151c20e85210a3a194432b86cd058617ac31384431a1d17ae0dc82c31b0a223c3f8807100d601bc30f80b70d7217b45df80c91ada15da20ec8a3083a21843ad886f0cd2361444785471a6217ac6d38c91114d36ae07c81889b4f1d9c3dc87d3102218b4228857109b613ac34f867910f920462ef88109b131cf41454d319b0a223c038806b00de22842f387b30eda1054420c4511a1d19d60798307108110766c2888f0a8e34c428e83f907e6228c31382c30d9a193433a8683083a229a698cd85111e151c32b86cd058634c41fc83f30c4d34c66c2888f0a8e195c36682c308fe1d6c437807100de34c445086270bce110c3d787ab0ae21de426d84a1072236242134d318ca21faa3adcd85111e151c4518671091214746d386750d1e1a0c42888a71b5a34c43e9875b1b5610744304dad8bb2225427a83ad095934c634f84db065a12bc08b8840883b3614447854707f2228469887af0faa1ae420e86070ae2225426d85d90d3d34c66b98d31112936ae038806b082a11446d4c4f50ae1369e6c2888f0a8e122428e86710d9a0b0c22486270bd61ae26d2cd85111e367403680711ade1434287886f0a7a11fc242887d0d1a139426785711b430f442564d9d80da01c4293852f110a35bc4374d95868e1f0c38c4d859b2a2284036807100de36146d086ab0fce1f8439087890f4617a4322850f110a14b46ce4da180da01c403786690c7a18fc43785e90a521ecc44287890a1d36166c28da10cc61ae26d1c34710b136866ca88a11b0a1f843d18d73112a367e33786b89b2b36146ca86b90ce619b44208337114d36766bf87fa9b3336643f04d9b8fc20b846ccc7c3068d33c6678869e9b2f09b41a84d959b321fec6ca8d969b3301b40388d7f0e3a1c64390876b197a3664442850f0c7e1aaa6ccc52b10c2360c6cbc6111145365603680710a6e14b429c886f110a21846b78d831b271dac3c34d9185c20d1a6c2cd85114635d430087a3112a363e33387e09b1b0af46c5c1ed04e936166c28d8b1b0621842fe8607114235cc44a4d8380e201ac6c14d8b80e201bc3b58d8b112a17ec45085e90c7a1f326c5c76d0cce1f9a6b9c07100de35ca6c2c07100d61ecc3d5876d1b0a362630388950cce1f326c3c11d061536164308d8388a610526c0c6c906a535fe036806b1af535f634188a70d1e0cc44284d7b8396061a6bcc77909420e441ca85ad112935de23d80b69ae301c403786111ae135d6038806f0c0217e444a88a11ae716042f44d718bce22826b7c4830a1d35b606280b69ad7004c10d47a98a56148a36fc5bb0f521b7a6b4c403080e0dfc6434d118782344402e4d678ce619bc1104d658a6606726b1c1b701d205c26b0c60b085d15e627f85738af21ac42b94d5f8cc23254012858b0445357607181af031a05c26adc21d043e0bb41834079817600bc20880789ab305c40ba80ef0a39355e2ce8bd28e73165439c45978b2e1982674c5370d710e261c483870cc10ab603782ad19d135561f081529aa70ad416a4d5185d20c126a7c0dd0061019612380649a9b1a34369854b0d99352e2fe85f69a9316242d64d2780aa349a6a3c5350d7132360e08c8c9a8b139c24381f69a870de41df4d418c0634fe36886b89a7b038409c4c6f837a0154637403180620bfc07e4c8d8586323269dc5b917a534e62b381cc853f0a7c35c4d378f861f8267ecc95043d324633686b899071d343254c7f86fa0f3a21fc43f079d1fbe3ac86aa8fdb11ac31c47eb8bfa1ae23f4ccbd0a111096064842487070e0c1c086608fcb01746728cec8fc71b0c35c47df8d9e1a9a3eec2c306d51f5e3f387930ad10c963b687e6863b0c7432c83248dc31bb402e422580d61b82027c04f0449001e02880068f9f044c63f46f188721bc23e3c06b19f91f163368c908f7f034464147b780d61f1202ec04b00b9018e02580628b47199c2d1415f80da057a03cc06b00f1098e037826282c301b40b043c180a2) (ReplayFast.packedGroup 6 0x1bc342883f0c122054144807100de369439a46858d5e17342ec81870d0a212a27cc06b00de17fc40a82890bfa20ac2fd883f0d6e01c403587350e761cf465e876d0f8213e442585d90c66114c41d8737882e01b40388391072a20bc27a8ecd095913e639b87950bfa20ac2fd883f0d6e1abc34281870afe17342cf8391072a20bc27c8cb89d9b11fc244850f106d3b2e2448dd89d931bfc763c7b90c5d3b1627884d09d8717441018de29d830acc11c4ebf803e004c1104ebd83d608da75dc5890bf616ba75cc65f06453ade17583529d6b34f40ac400788920af42f98626800b00140034eb38d1a123c2a984ce9d63154c6eb4eaf8da61b32756c04302413aae1ca8df49d5314bc2574ea781aa03442b9451795160e545374077804e01da077c0ef0a2d3a962b3845a9d4707b410f4ea18912147a74fc59100493a762718cf0995b07cc6564077817201dc02e4e9b83f219842fa827a9d3302f402e4e9784da0a8243cc87910d21384433487989c6137c43c4e9585be1d82749c53903393a4629a84b283c3120c250404f83c2013a747cdf30add3a3628c81729d1701ac0388bb89d1312643304127835612e40934e8780b2004400d8d6716a53a1634a83268e071c0c38a4e838cb612ca740c05900ae1a442e54e7f84c2315a73ec05900aa196c32a84d8809f08ec0274e6982d239a2688c5870b5d2fee3398c76975b15fc2cf4229855e08a25d2cba517f606045d64ba5830605f45d2400d8c1602242184005801a00146884e7b88120eea73cc6010b5939de30486b89ceb12042504e738d1239b2738c52d0d7139be3418ca49cdb015c02a82e906450aa62c385ca8457359c152404f8552013a003c007045539ae13d8e6985e20d4a22bc4570dc31b843b84e67884239961bf83fe8a2f145c0bc4e6383ea08ca730c4911cbf0e343304e5d81460dfc02280249cb7010c2d94e598cc217be22485ef071a10026d0c54b0da613942b884871b42133a72bc7cd0f56178a3a5c74b0f12142a72ac7ab0f0d394e117831e9ca3015405b4cb785ce057465b4e4f8b02160c5334e4d8cee1a7a725c6950cc110fe1f4843f07d939262c0859e9c8f06cc6f8449d8c8a12742d14e4587f210ba721c5870b5937366e685e29c830bbc08583088f630c943d84e3f8b06178a71ec60b01120a8a71dc39f07620092694c0131a5138e627b8dbc9c6f01040494e3581e60c2a719c027044938c633f85830ec138be2bf86670ec138b622987d69c5737cc2b547c98f9238a63bd84a09c4f14e42164e2589f612ba711c0f3033506263558721031138862c085a09c3f0fc42844e1d8906128a70dc58104c20fc42f44e198f9a1b8c3164e178f561d2270ac7bd0f99384e3e68e118f3a167a707c8610bc938363e686e30c6133ee2a585748f6f009c02f8cfb0f6d1b9637284a28fe31fc43e54e0b9b7e1282678c66519e1382615c81f30469381e1598e0583d608d2701c26106871f843e183429c031ab40fcc1f903f619826ffc6ad05ee37f633081fb06ad312e62a84e10a7e1e0c3c7856a983314ac6eb4c17982e15842b38c18982f312c2b28c169bf706e41a681709bf303445cac1b3016d2e3e06881b5016d095e0f68272848f095c5ca82471865095e12c824304ae2e3a6fbc48f0ff537d62c085a280ef33ec03b4df38f261f9a6f8c2bb016d37be02380249bdb163c6f5c6930cc137a604082a29bcf06dc074813885b706e41a682bb06d50a7614e80c7011d0b5e16d80a705ad379629c808903391aa63548de5122a176c4fb4de58bbe176448646a99406244c2ee89f48a0314043544de38afe16826f0c48109ba128a6efc10f060d377608b83069bb714bc35c4dd98a5e12b26ebc48f0a3d375607181709ba716241d685ac9ba312242564dcf8bf21ae265cc4ad0cae32e26e6c59f1b971e543d74dc98daa1ae26e3c6010c7137163e686e30c65370e064808e9b8319742d94dbf8ef61f9a6dec529091212ba6ddc7811add36e60ff830a8eef1ddc3cc859f0c8a12826dbc4810eee12826dac489096536ce10a83089b630bac1844daf85d60c1a6d6c52b011205a40cd4da78fc236963d185e69b470ba44504d9d8d2a0c826c2c3ad1aff121c2584d7d875a12d26bcc0d10ae206d46474d198db234626bac7cd0f5617a26b8c487095d34c617483089a1f1e8c39a48a789ea12b2451c3b30b65228634a81330641223e10a8c9c910b09b41ab487d8a7a147a437c52b07f2147242cc52d0ff521462c585ac90231a5409984f109a51fee0b4851e8fe31de425141d98e421aaa0c3c18703b21f0c36788a70cca1f820ecc18703b21f5436788a70cca1f2a33ac11b096517b62c6858b004907660c386cf114e17b40ec88850aa621f433c86d3111e138436888a310221a7a2f6c5ed110a07663f881870d9e229c33286ad0662214434787fb0cc219d442c836106a217c40ec88a090c31e8c3f046758cca01b4038806f068e192433a47fb80da01bc16e82f11b451fc60c386cf114e1994036807108fe19d6638850e8bdb061c369888f0d621abc3f885ed1142343c23f865b0cbe123c244887d10de1374698886107f214842fb82bd0c3e19d438d8d7f0ff6058c05b807f08da10b233ac1870d9e229c3bc84a3066e19d2698c1870da2228c369888f0d5e01c403584531af21da420a4d0f830e))) (q (q (ReplayFast.packedGroup 6 0x1adc35780c50aee030c06380a7053a0a5c353840900e201ac03786010a1a01ec11d8c41187e304c2b2881d0eca223211dc0a7053a32b413a827703da08ea370c6450a1d143604a800100e201bc0498015007e09d46208c21172230fc60982010dc21bc204cc29d052e1a9c20486b700da01c436d8091011e00f404c88250c1a20643a487870a1a216c40a88890a1e35bc23f84b310e9026635386010812023c01f8037012205ec335809500020264036807100d601bc40b8c41181630845c8818f0402304c02e86ef0e4a07342b28894902f1024047803f002a024413a82bb0562205c122c2010489205e036807118023094614818f06e2303a40ac1690a410a5e35386b70d661abc038806b00de1824302829f052e22646108d730f661db420b859d1885203e27c875b047e1a9c204880f01520324061840106fe0e141f3480f8d4e102428886db011e005c01b8401087a11141f347d98d6e1f060b4873b8a3e1cde32f835684030814100881e8a230a743358510853b1a9c35b807100d601bc45487c10c02225c103828b0e6a1cec65e876d082e10541c8839508a221cc14e87d909f612b4243848910751436036806f1b210a7635b86af1b51093e05380a904ea008c200423f8eb613e435386b700da01c4035806f0a7a08fc45487c10c02225c103828b0e6a1cec65e876d0a1a105c4438391072a21cc2448814847f13e43ad853d0d4e1024335807100d601bc288824f047e2efc14e81ff007e024c3558d89102d0a760378071184201ac5df866b0d4e14442048737012600f414e473780e201bc0368c0b00d62efc0c8829d85fe2fba11fc24f09f21d6c41186010cd61444038806b195a1cdc053827504ee00540f6823b018e2f4c7458bb30482091211dc60100e201ac11f8e8b04762eca11fc6010d4e102403680710186024c11f834d05391cde27c866b0eb61444656824f10461cdc31a8d8d00d601c45d98e8b0c0208ee5e4823b0489200e038806b179a2f241b88bae8e6f32b430086a7081201b40388091011e005401b803f04ea0aec158829d047f3014600823f04890a76038806b00de063c14e823f101e200c39b8245901e081c401423f847e2e2c1228c24847f08ec11f8b92853b30d46088c30849f13e43ad88230c0219ac3538511081202540048001013a01b4038806b00de111c20084030046005c1c28519044632bc5d18bff1812023c14e80c3180e2e24127805d0dd21d741e0882b8b0635d2411c66b0d4e1444204881b904a18343e6881980e201ac03786a30ed61eac14584170bd207fc1c8857d0b61144630486050a22226240bc6a70d6e01b4038806b10462094300881f1ae61ecc3b68789082e14341c883951036205c40c48238d4e1adc036807100d6182430288991ae61ecc3b68789082e14341c88395111221d440bc489022212ca3e0c8a90c0a208a3adc4f9106e1d6c29e86a70cd601b4038806b0f8217fc40b87cd0fc21dac65e8d83082e14343ec8391072a221c27f8ecb10e51f063ad853d0d4e19ac036807100d62104683882b0f9a1f843b58cbd1b06105c28687d907220e5440d87c1103121063358c60906f13e43ad86a70d6e1abc038806b106e360c20a88410fb120fe2248400906f1dac41b483b80e221fc62a8886906f19ac3e648338cb20d42417c207051520ae40b881f0bf6208a40bc6090bfe225a3ecc6a70d6e01c4035806f112217fc2fd881d111a081c14587350e7632f43b6841707220e5443587d9102b13ec25647d980da01c423f84890a1e220a3e2c1691d411d6e038806f0bce19ac43046a78cd601ac03786a70c12180430388650eb6205a3dacc6105111a9e353866b00d601bc42f860b0c06207c44c875b98c21d6a3b2cd73040e36243da47378516343c6b946a78cd61cdc35385ff0c16144443147378cd601ac037820718c20a2a353c66b102e17f428888228d0b0bc418f45038a061a9a27cc7c5107e199c27c882b0bfa2114288c8611ae513e628887c5107e1a1442384f900e201ac20a87650f46319a288c7c5107e1444342884700e201ac3ec882b08a620ec39b876b082e0e441ca87c1105d1f66333807100de17f46d388448e6f1f6427c8685108e18ac22885110d6e1abc39b47c58d0a211c27c860910291cde2a3857109b613f4275884b106619e434f451180de20dc288882b0f8a1e1c39b87ab18991cde27c8685108e1cdc3d98c679ae621142ff8815859a20523e2c8370f8a20ec633882f09ea1adc357806d00e2143c286847f090a14f46ec8ea9106615c42ba813b18f91cde288882b0f8a20ec35b807100d61db43c487368a231f1441d883718ce20bc27a86b70d5e01b403886070bfa07dc234883f108a11fc2b88d730a7a1ecc3c4851098cf01b40388d6f0f0e1eac65c806d00e235bc3c387ab0ed601ac0378417072a313641f8c670bf621123e2c83700da01c46c787870f8a35bc41747c5906e01b40388d8f0f0e3154419868d0a1a14f4357850f08fe1a1442386b709f607dc256882b073a133c229844d079a135c3e283d1030e212c2e98c4c9b1f1a14423876b0f56360c65cc82b0c0e17f441f8d7310891f0627a8eca8d0b180441f85f9108a35cc3d18d8e89f301ac03784f9108e18142fc8601102a211441f8d730f6a1cf414444f980e201bc27c88450bce3b2427c884500d6) (ReplayFast.packedGroup 6 0x9744db89cb13da19a43558d750e9a191c1a3477d87e60fd43be881510721b3c19b8892902b09a40b7852b104600941db84308fef11b4218477d84ba0fbc36788250836012619b8abc805f028c295802f1b3e01223adc3a90b6501261f780488837217c157c3371571012612e815b104a01243358d9b14a5012633588171b362942017c0a30a5609741f786b90cc619bc0178a7d102e29fa017c34d01460fcc204827d055e106c42d815b00220124029805700b220e43fb8815106e03e401742af84d20d340b780a306e214ac1fa840904fa10c415783ab00490abe0ad80110092014c02b88390fee205441b80f90eb5028e1b882af0146106c3be846b1c86001a430c1cb1d1d1df643583f31082207c1f7877c903b0cdc546477d82b6097440e8cf51ac6056c12e88710efa19a40ad825d102e218407c815b10e91df6334815b0efa03e40ad877d10eb07640c248718cd221c43fdc6ab0f9a1d343d587fa90e319a44dd86ab0e9a0d1c173831d1361208e134816f1046009406a8217054d21ae0b680a307e611b44118011106e015402981dd029d21a640b894106722a22432c2cf1b89216e2368822903b206c335881d102e366c52240a38146216a431c7d30d3d21866cd88ce90b7146c35d8e010df51ff66cd8a5c8ff3054c1ef814e814714ac21883f504ba05bc13488610a5610c41d4866904d205bc29584310722056c1fa825d07de0eac41b802501461ecc42d87f901f210ec0e58be30ac22f823fcc7f9102e1ff2430c3ef07520eac012882d10e221b442fc66b102d10ee07c843a90b720f440b8842855f089442082ae9097231419888be908f1b3434580069083029c052827b003e05c2196ca8d065a285a41dc6830d9920de0718120855f0fcc29582ae8efb366c468443b894e1df4390818583960612157c81f0e910896295834d0e9106b65a48b830aca2df2017cb23162e2c645888b1b15a606b401782af087602e4112475b96462c7c58b8b1115a610e405d81ad055e38ca1b8c51b02b614ac1f983f504ba0fbc03982930522108404380810eb60dc43568815104620dc2d9865d0caa0af474d4837904a19ac41d866b031220da412c9eb103227b21b8c15b04ba0fbc35c86630cde2054411882506e220ee6cd8a4286e3056c40a866304ba0dc407c88379b3623321b8c81f106e02c46ea81dd06e120de40f827b016e007c0d7812106e32c3458b8371162920964f5881713d9208e132816d016d205641c87f7031221a23adc29300e61d6c40a85b502b609741f7881b0cd6209440b88d7104629123e2c7c50ac2159c5a34825948e2364411c2e11b2a35ea40fc2bb1bf606e400c80b6903b19ac6cd8a46903727344e888198cce205a40ac25d07de05bc134802510e220b433588170b6a21b23adc2930b6a01cc3ad866902b609741f788150312366c4688817119d2056334815b04ba0fbc132816d016e20540c487f9102f16046ba481583121ff2408c33711d1203e19b88ee90070cdc44e41898cd203e40c4475b8a361d6c00f816f0df5115e26d84570ac2159c60b849f17c5115e22b8c490ac630523fdc5e90c8e16041a389b88fdb138c26e89de8f8f212419888268f8b2d142b28b7e8f6706bc0ee475b9bf619a43ad87488f0f0cec488476594020cce488833313611d6e12e83ef0d7638040128da710851d2635c864d0d99115e24f8bf10ac62f82156c0bf08ad069e0d382ac8de302fc752422b8d6608aa353c48f102118d62ff8e968be314ac72242b5856a37e2288c6d319f5143636c8d1489f3180c3f643bf81821bc214ec0270f8d0a5e29788a6849f14b440a42458a521f1211fc1bb1d19003629c800c84031a346d041878b9a378a077c52d1bed02761758350813706ec07740958be232c203dc2b918d101c630285f90c06001403880a90122023c3ec8017080901c630285f90c06001420184010fb2005c0494005849e08ec0474001800217e43ad85fb113213e42ff8825040e01ac037882510820a2a000c75b09f21a9c204866b047e0a7403d8001000a206c035806f00e22efc3538609052a22645d98d730f661db46ab8416800b01ec0358071000201bc5df8605195a3a2c002807100d618542268bd3030e16e45e7400580f60004002806b00f601bc0388001177e181430084f9014e09d40f68245176500160358071000a2f3c02c8094800b01ac0378071177e181465684f9000a36345d940059d161804302807100d600145c38053012b1814036806b00e22e9c0378bbf0c6a31b415e834d016e06bc40140058402025404e809b00e201ac69d8004800313e43ad823f053a1a9c204866b0a22000440d427788061004244837f09650266224800988061004011838b0ff609e2000c4f90d4e19ac038806b013200042288894800313e403d875b047e1444300827700d601bc5e286a708122f040048017080211145de8001170a00ec01c8bb105fe2e6a004c07b09f21d6c11f85110d4e1024224829680030254000800900b90a5e035806f0c0213e42008023044609145d8427780d601bc100821d1761002604a8009013a01ac03786e90de61d743a783bf0de212e425b8bab173e050c5e1423b802a005c13a80b50801026627c875b047e144415e86a7081209d4011883e80f713e43ad823f053a1a9c204866b101e0a5c40d80990192)) (q (ReplayFast.packedGroup 6 0x101c345801d07160e341bf800d13660d3c1a686610d5a211a4d9c19901a626ae0e780b6911b022429c84c90c321ff41a689b90dc307540cc40af815e101a024c02f00920aba367c23d0b7518fe3bd879e855f112415e82ae8bd31b3c31e863f0bd2395428746cf8fc235d465e86e088370e341bf85ac83f707ec44642af84f6008c2034049805e0abc367841b0091233e2e98e4c919b0ea47214883864203a60db80e902e5106e441866b119e106a3bacc550eea378245fc329147d220e20d825d07de1df46d34825866226ba407c33113551fde19889b2883719bc69a841b103a19bc69a841b101e19bc69a841b066e19bc69a841b0cd62af455781cb0fee1a3455084dd102314fc71547f78cde112400384070b0e0e2c33086a185e22102211c3611081106e33783ef13da280446181cb0d421a3422484071cc20206178833280931b3c157802f00921b4c42383650892101c4dc837f08e20204643404984d20994534825d07de1fdc4128049083622fc211866b102e2042211c66b102e03e43e58d750ef219142518de109b6138c54e84d10266217a024c81d101e012407c84230906220c1b08e6b02b636ec0c2488381f219ac3e587790946138c42048258d5a1df446683ef104a220c46182f10d1e072c35084491cc2101a44bc6451ae91fde423836508921b1c20389b907160e341bf8081112e1ad43fb49b9880e00746f848838efa2804412881b1362138c33d8882936f056c1a948d98afe173470946cf805e1b3a06ac0d505b122261af83208d9f19b4367844911110abe22482ae91a3009417c87c78926198221dc90b067627ba211c337155d0abe017825d07de101c00e838d06fe0abc211828f083a16cc3e386b10d6a222421d866b11b20d7c46848d98cd609a4132825d07de39ac468c8d108ad10ee12e83ef0875235e1948a1491a3205c194833512412226203838b071a1a0c44b47c7880e0dfc1488888884700bc21182930f8d225e33083490d992226235843090d30ca450b48238d9a19641a94423805e101c00e82a70846099404080b70ffb0d942644781904623ba3a4c32914451a864f289ed1402312c4ee4457866a0cdc4b8443b8efa1e1c40b89f706870cec48642af805e101c010837f071a09741f7815b069e0d340b981af06860a4414787490b661ff43c0846b0cd616cc12e845710d2115c3358021002e048412e8817055e10ec40844578042005c090881d101e012421dc45701f2072c21d818517b62f942ce86a08f030dfc1c6838b07de11ac21886b50cc21df4347868d0eca1e0442547fd8daa20ea3c6ccbd0f191f1e203837f08d61f1a3c0c81713c627ac4fb878113b11f8e3368dc88f8f10c435886388f03072c625474988de35a2350c719197a35bc19b8aaa8d0f1b642bb45e78f0236aa264c6d10e910d0e36884f8805f00bc04484c911a20d0c1fa83f30a56022426485e702c6146c3e386871a12035421886a10cd6056c12e83ef0752366c19b866b102e2962350c15b0ff90d0e1fa83f30a56022426483430bcf066c0cc851f092e179c15381ed0086225a2f3c7c701a2073c6844343868613243e380890a560fcc12e83ef0a36058c3f182bb05b637c413d868f03da07e4153866d0cde0b1406a86a908620e443c385e70f5e1bfc3ca87b91c9218bc4fa46878cda1ae43e382b11a1209ec06880cd1c021a8434486870ff73ad40ab47e381120fbc42387e311120a9c367877d02b61f1c044825d1a12035421883a90ff52346153888983da1bea3f1c6cf0f0f1e1c50047c7803602b413d44c9811214ac1f983f502d209a46d681990a3e039c09d86570cbe13241a987e300ae0c8c36787c7066e21c619488548fdf1fbc1ba47e3804a0ad402182a686870fcc1fa887106860224295819b0332147c073810d112e073c3f1487187ea0fcc1a1808902ce058c3f1827b112e0ac4153804708d600323f1c01b03da107415343438a5605a428f86d1099100be01788710a56147c32d84970fc622241a1866b119f0974466c3ef1b4d0d0e52383430d9e20721a1c52b0a3e19ac32b825d0d9a0d641a1488987ea222245fc66b10d1222612e83ef1112206a455c583190521c644c887091531e9c3d785e8914f07b42d9489d81f2378244cc3ef04ba19a46d34871805e1f8c295851f1bae21c2444c8151112225e13d8891815a009243fc123097521c643f86570a5621c475783590cd2097419b889106862972448c6d308d213f42b8487191221b3c4388049112a03e440748958cd22262448c25d0d9a0d643348891112a03e444b88999b7e378244bc34314a522561a188d0912319a4525834385c20d0a446c1ed0b5d21fe24b865b0ca221fc3698c5e90ff2774421866907ea27b426e887f0da21b3c500867911062054012888983da1d6a441c9ff13e61d9c2ec886290ff14ac35c47e38a56147c32f86510fc60d4a438c337154121ae19b885f865228da42dc33710830ca451e48238662232240fc331135920561db82170b65028e23583a907cd00be051802e8ffb0cdc335825d0ff9089619b88aa81471b4c1f982251082207c051477d8cca19a44ea43718676244a051c52b07e6211c15e846f04f615dc00d81af016d00be0ad83f306e2028c017877d1ac6210467a881f102a1b3c4114837866e2a0a411c33706520c74517481587de) (ReplayFast.packedGroup 6 0x23043ec825d1709013e341883b0c3210042f7838b0a3e0d2c330400182f6002435786130cd2180c30080710002181435b83ef03121f843d1818b009e393c2f1418b970e19a42f389848313184c3348601107d013e03a80f90cd2294c1f787cd0fce0624351876b0e3e056c20a818b0a3e1cec0d080c107160974656823b080220ac144828b024210cc0278b98844b129c3cf4009844a00242958a5313fe002436887af0a062e1c11288690a561b4442d861b170e0fcc19483ef12fe2854426878b0dc1216e0b683650a3e195c36646e18b02081c2f18dcb0dc11ebe28180090a56184c529822507de25dc4e889cf0b06178c3d7879510b627fc4e6485b8c26273c76189048a0700242958a53044a27fc281484387de179a281c009044a210c1f7886b0da22e1c42d86d10a0521ae3688b871cde19a42f3886a90871b445c3861307e6212c42189b1172620ec1b18365016e11cc488c9f9136225ec4f98639043a244476082030ba2089c60f4b938662280241fc5e7107d2e4628a897c94a311447474a33856e18e23b7c52b07e605a43b7851f0cb6197c65183530b660aec2108275033201fc00d8e4693ff14ac1d489ff0b5a16d40b48a0d8cba328a505c693064527fe1d4846b086216b4030865d014601644ff451b8a3619824ffc66f075210c42d685b50cb6195401f8d5e938b19a470549af80e60a32370c5811bea0e44218863900e60b142f18d0f051901fe03f86e093130ca44c448c9891e221e34a813309a5205e15e83508a2711bc2b844fd995a1a12004c6d1102e00245c384fd10d219ac1f78513106f19ac2f345138c260fbc41b8a8489fb205c00483ef13a22734192c6670bcd002611280090da22e1c19284fd0a261f7e19488c88a270fbc00486130a2619a441b88e289fb19a400483ef1186179c46040098a5a1dbc30c8008864b1b445c382250fbe13f41f78887135e0ca44c48075064926be1948a0c910f0ca451946d5872a01d436a44fd844a1f7c3688b8707de0cdc33486ab0e42179c07c8887130a01d40c581cb065228dc515868309fa332a4c2c3291309221e1948a0a8fbf184c36883ef109613be4e2897b13e627e41ca80750afe105c3b487950ef2167c2e78a010fbe13bc26d8e7513b9212e1f786690c26144c41fc9f1106f160c72b4817883620fa3e0c3950cd21f9c3e588170eda1e5420b82831d551dbe29687c0864b19a41ca8325082d1d0e1c58e5e8dab03e420b87690ede1de439084a51b5611fc0ad851e8a2b0cc44ba45138cd2179a211c7951d550a8e41b89ca844b089452884231726144c36a87e30a2a0d5c32e82f710961864200801d083a02dc3a182a2909702940598401002e0dfc04682a50b5a0882289c5130da22e1c419c81b148a275240dc337108d144e21186d110662e1c28989ff0ec9144e112842314a22e4c368883306ca206c2898b8710960cdc443481b8a4e1864200801d016e107423d82a31ada1a1a289c423044a1b445c3861307de144c33786b90a2a0d5c17b82f90c32100400e8b908a27144c19b881b103b0ca451745138cd2207428984e30ece0cc43e989ad135e290e2e78e4c887710ec19b8a429727029c05a82d108020a8c00b808c913313244624823866e27b2289c66913d6144c4e1481b8cd2072c40e86ab01f21d6439081850316056c039835505460d6440d481d8cd227dc4e385138fce1f341ca876d0f3a105c2898df490370b141ba44a78ef6129a289c1ff00e60a92211c25d044a0fbc40d866f0da2184c28986b90a2a108c5c9881c88471b444118899174e108c5004ba78da22e1c44c8ba3866e0cca5cfc329141d2e6e19889a2903b20744e84b93972619ac19b882b15152e4e3be882b139d2e4671d85ad0b6a0e3410b802497170cd449d4b898676240a5c1ce3b0b59294e24b816f0a3d206e12e822507de1b445c385130c26206c529881910b5294e309881b1706279240dc81b14a62e163348b8510320cca289c6d10cda1a0c41d87e30692144c72c4b8786c21a3c3664b8593e620ac4f84b838cd620ac19b8ac496ff0e545a3cdbf094d2c6e55c84dd15392c561ca8e7494ff0e14222840094a727dc40c8a0094a314b40b4851f0e76125c1c582690802326c041810d0335292e1948a47866e2862522c3291431290e19a8960910f0ca44654873865228a241ec915065e26d2036c007044a02bc41e86b110660d9430c806c906720cc366483d8ffa20f2422c4850ec120f6003883d06ae194c69f483d844a05cc0108619080d132619a88ba844b001c112852b07ea0fcc39d816f02da132402980590145132620e84c9041e0a82401c5810fff325c2d0406d858601b2264c41d004a021c15142258a561f8c1f9800707de1ff436884c906c61ae4331806d044a179c401883c8bcf160472b406d883a37a405b406b80da01ac44388450ffe21cc2f38d6e942f1a34330457d8afa16b2408c1cb102127fe19b8422887b101c21e843093eb15ac653869e93cb0cdc56346758a6a0ed433a4225844a210a4f1c6650cd621221a3ccbf068d1dd607c8774855f0cd44b9402f86762412003c02f000e0aba024c0170441001e024802f000d276624087a6815f007405749bb892200924dcc1331d892236228800c800f223400349b393aa211e19889a4869f0cc44d4400784ca022429c8449000e)))) (q (q (ReplayFast.packedGroup 6 0x56c3ba88fe812b138c1988095134513be4df882d12ee1f9c3f087cd0f121e8c37184ef13a6150622982cd0c6113be1f880f702b62a5432285e2882b23944e884e3066202544d8433d91ca272c24187e70f1226240ad82e58eea203a07bc601076e20dc17b82f91c75003e0358337001e230c439400f8cd61f9c3b687891222120c07b84db067a1af42778b9f152a0fc463a815b0a7a15842098415093e150439b832913160e5c1f8866b0f961cfc0078a3b05ca20ac14183008a8319ac46044ef8eea056c07d88a6867b2af426e8aa104bf210407dc13309dd03de48884830cd61f9c3c4877b0512128c1c880f301ee03ec50686bd012a20ec12f898f13162a541f88c751c62056c62a853d133a27ec4ca425f8cd60ca4007c4830fce1e240bd833d141e214c42b8891152a0e4c1f88c7509e2056c29e85410e6e057c51d87151056097c007483b85ba0b7c4fc883b141d1af633588e50fce1e2435e815b14971dd440e4a0d922219ac04a8840922323944888a44909b161c2d840958cde1dd40ad87e705121e241c889f30a7a213404a49ff8a7a1b324fdc4f10e6f1dbc1e686910b96133c6568736912f1804688441787e2104c20b85610506225c28449f98ede328c20d85b3002a1adc4f649f38906142a35eca650d7a2a9454a8abc93db065c0cd80c5011d27960998e84922329ec5468a6107e21ff63ba87fd0ed521462418a948f5f190c4e243b78ede328c2d7426f8cde161c6f5406b84de01ac077c55301dd01ae30383a910a21ebc13783b700d616b432e858d06a224443628e7c93c30e8c2d948ff86620cec47f43b78a72181c00b8085076e10f23b7c65d0b1a106a35ecaa509062a0a137c7af0a72181c13781690ede1b141a9865f0cba0be429186bd010a0edc72d819a8edf181c3b7824e84df0ea413749cf91ae0d42421c05500a60552137c60711ca214413786070a720154029801b10a210f44e7818f108509be3d785390c0e10f413780850cb21afc0358350939f053c0c888438b5a197420d426f8a72181c21e89cf010a210c48840ad800234aa035c06b015a09bc48849cf8cb6197c24c85b302ca328a36dc5370222331436d819a8ebf14dc26d875e939b160c2f249c38cf619e44d349b3823a0c1a4c4c9e113862a544f649858bbe175c4fd497f91ae0d4a4bdc487142d244646b802502ca106a472c3ad107d235e17b82f9004923360ea819d01860542461c2f109fb0d8434784fc91830ca444848a7952a33e453148919452288c5078a3d0a7e31d2435c6070b5921a61948335125110f621e842e8d7b05a43d783f50d7a1b146ff8891196913be17883610d1e13bc193409585e20d843478351012a1982426c65f06c20d4415e884c90b71f8465e8a94909b197c32b86cd06a21abc035484b8cde180469f48438cde0bdc2c68660907f14dc08884fb096920ee0ad8a94906f16b450685b48ffb056c12e85e88fc70cdc40e47df8582172a3ecc60711991ebe337860718ed1e7e64a821a8f170bc427e428b8cd61f2c3e6873f0d460c0414580731c451e1e0e281968f03056c3bac2f106c20d4a3b5c2f106c20d423b2c2070b451d7e08884b48c8f18042da4051840e0142289c73f0c8e0c0227ec4fd06a1140e34985910cc113be656835088af0cec483441b86ae327c1a9422398ca1a7a028c7cb0e7e1e5418080510b4502be2c6820f0b5d0266194898a80e31a443304051872203cc25940078a521224023804309650006003809913a200040288449080e0e2c1c6807110d1026600084ef0c0602640578051000e0004224840707160e3403883ef0cd6179c46b40af800e2734333884280e319b417886890cc101ae20d827480a3014400386d1170e292a028c00713aa1b445c38846800f000428985030da22e1c3098001015e29a41f7875f0cda1a0c41d861900e20d8c1b28407080602dc22b80230042005c1bb837f0c06001c63b806b08e6088c09089110eca1f7c07c805113111d965548ab515321dd4472475f8002184c3688b870a061d9433489e50ebe2b2c51e8aaf0afe19fc2418e948ebf140c3688b87174501c600086190806180c038471f9c921b86714879e8dab120c324c4811521144e30080988a07140c30080010131140e3688b870c260fbc42586690bce19a43f087a30bc60ca42c18a3088af0e2c22b406d8a723342003c603000202bc03680070ffa13ce30c841c89df000417144a7901e27ba22bc4f3099d106e2c688a68733115c3c3432d872a2712036c53900d90b8e22484028513120c4e2423b872a1dda003c06d000e38f20c5c33512b1062619d890880a319a410387cb17d62fa45f38bed0e7e1de421c805107320c0432482e505c6128c36e84b70ebe350a038c44900e2100a04cc41b0892101a038c5310fc5013e1038802801314c4289400187de002435786b30d6e18043018001170e013c038832d13a101c64d98337106e2a22000c0090c06180430286b70d661abc1f78613170e013c04c800100e21e0419b8a71158e1b544cf407189de230a000c0090c0a180c04c86b70d5e1acc027800100e20624301860107de0cdc47487c111a9026635b80990fb1062630986690c0a0fbc19b88bd133a1f6412e882a80e31adc35786b30c06013c5c386130c0218141f78b9100e2271c3e089f680e301c43e08b9a80e3) (q (ReplayFast.packedGroup 6 0x15a44fb8ab90cd21f9c3c480ad1556217c07d877510a62a7212fc36110bd02b60b4877510bd013e0278569015a208c2c08667066e097c40740ad809e02b47378abd0b02199c15189ef0b02199c40e825f84be1daa151c09d04bf097470740ef8f461792056c04f1cde0d842b4807f903a27ba027c07f0ad2013c05680ef0d1a0cdc198878b12e903be1b083370a2902b6151804f00fe15a405683370d1a1e2c27186670ece1f4c52183311362209430987f70bb20cca056c2a3009e01fc2b480ef06b20d84036833709c6199c3b387d314860a241ca83311346209405686130fed02b633387670ea60b34188837480db0cdc1a7404f80fe15a4737804f12fa03ec04c404f809e39bc03f82a30ad21a3433387fd0f961f9c3ca878904be1f0416f8541040e0ca46fa839101f6200c42a88bf0a72180c056846b0da2156c0368c8e8a83280c4e386d1021a1b34329853d0f0e0d4a12fc25f14010b7e33387cd0d461a343e08541040e313c12e876b100614e416f45418f82160416686670906271c188830f0f1626d2188c539059a199c3f387890f9a1a8c3e587790ece1ee424181c50a82128c40d80f3105e3162187c7670ea60dd418783110ec11ff673780ef0ad21a343c587fc809f39bc2b48361009e02644be404f86c239bc03f80ef054615a43fe884106c203bc1ac836506c6224433387cb117e1e542c087c1100614e430189a5009e292c424839108ba02b40368559016d2696301895d040e0ca42d188550722117430c806d016d257630989fd0ba2245245fc8bf140522463fe88911083210450048918906199c16687e70ece1f343e0877b0f121d4c3518375038a200c29c85410946206c0798dc5105f065c2b287868a83159c2a0481b89461284079859d135e3a4a401cb9f138d1ff643989e88f0f056c4f943f389060b9219ec33d0f2d0cce33387670fc2200c3dc87a30c5e09fc54c42a380fe39bc151856907e61a343c5833287e70d84199c331148e2692151c07f01de39bc4c98a8d14f615a44ea82070cce1f2c3e687950d460ca46fa8a1907221dac3fe825d07de0fc44178c4f14c201cc54785390c0610ba086c6d113f503de2e785dd12b901fe2b4807f1cde0a8c07b8337118639bc2b4807f0546203c07bce6f157a2a5c4f780f7118628ba07bc4810b02199c3408e9480ff03dc19b8569103603dc46183330a2a270c08684e30cce1f9c1988cf10f12209c4d489a70bb21f0467c87f71736056c03f410d866e138c0b4877513860cc467889a70bb212043fb89c5148a0e545cd40f7903615a4737810d01ee0fcc26e83291186288a1f9ce6f01ee230c33387e70ef621cc24184a301e60ca451189f9112214fc0ad85390f0e38aa07bc66712fa277c4f487ed14021f9c29f87c10ef61e2471589f3138e37840e2815b0a7203da086c81b0ad239bc0b4877517562104737856910362eac0b487750cce16043e58795021a081c4ca89d91315043673781690eea14b440d8eab0652283c42a83f30cbe04342914bab82d21dd433389b513be1fb45008681090216044e28761072a0b741f989c680ff1b444fd86530a720d5c1a9836500fe18646f844238cce108a5d3c6190ab9291636889fb0ca60fca40dce6f0ad22914461881a87e705a41f94a458cce29e44ea8a4502b605a44e88a7a948b1dd452249fb8c0631da4fcca2313a228a246bc1691d6e0bac3398a690d9221623f4c63f1d55104e6c984128ceb14dc0b4848907e6148c33a89fa8bcf1fa43cb42df8cce27e42f3410d8a5a05a41fa810d11ad0a2e10382df0515276616f868113b11f061f887c0974707fc1844b9388a63a3a5c8c2cf15692e160ff8304956b176c31749f987de0b3433386ab0e7a0a3403987cd0f3a37d41c889f90a812aa63448ca4953316042f24a699bfa106a525cc971c91283639e87a093f70fd446b410d821a02140cd49f988a210a24e9c5830b7719fc11385ba93a331c467c49bf874e20fa1f9c53907e6106c1ab835300360aec1b2807f016d0fce2aa83f30a4126262ac83c909a124462248743080d117622e8ce6918335bc453ce550bc5215e252863f1c91214e0ad8cf88847108c3e548478efe1f8241dc4850d021d8241bc389079d1dbe33388028e3f0e5438f4757872239e23a4c2c11cc51cfe1978a188e770cec49e47378dc61d5a002c569000912462488c788e2b07b464e46bd8922285a2b4c2eb1bbd15061668e0c8a171f2c172c77905ca128a277c2cd1c2910566518c9c876f32f4285433d997a2142172c0f3060d00167378004812b0b34317406b876216c2007c3a9084d0016472806b001e14b40b48095067a1df417289c713aa27bc50184531d621fb400242e591ca003c0b4806b012a0cf43be82e50eea211c27187f71736114c00242e5801e05a4172833d80d6003c0b488e5012a0cdc19e852d0cd63ac43ba8a45117e2e7c229800509ba1d22002c7670f1e05a42968e8f0ad2071429e81990e760014290433d866e003c0b48a4a812b05a4296809485f3111c20040f781e6065a04ac76f0c0239e41db83b1073e197c17b82f919361004291400f801e02544f48331118626a204ac8e5001e02544ea806b138e27bc3be8a0107e225f442487e70f9a1e243718d6f02b603dc2a08a02812b01ac00788e50efa0cf4472841509de025463883f11ade) (ReplayFast.packedGroup 6 0x15c02a83230cbe20e441684fb181120e641888391cde212427089e300aa014c6df8de11cea03cc1c8814f1be6071441c84e100b2014c5f5856e981301540298157180a32124ffc35913fd21e61d686091c8521c626d8c0510f1216632c865702d2360442c468398121a0c424868f10e1302619b83310d1e209a602c537192130060ae8cf8813314dc04c4bff89f636f25f8c12102a920e641c880c97df015c02a82e917db1a3c19146e58dca1a7a449ca9903fe0974150484f9b6e1f4a41cc33b066a0cbc44988391ce6213a5f5c45107cd2fa61d68e4297cf171c4804be5998e08820b3c52d02cd209604488248d4314b435048158c162052451c607114517c62fe85f08a8b149c2a2481d8a5a2072057c609015d2f8e2948dd0840314bc100442b8cce38aa214c42b0d6e10a25f0cce500c52f6e01d875097a70f3427883ea924b199c3b3457d8da6149c2be45018a0228f41aac33b1249014615e805106aa03b40b94bcf89ee3aa25e6c2cd06e91c7630c871c856f0adc5c7457d8a8e15da2b5c1cb0ad50bf63e587790946271417e83910afa1d820e8c6d90ae215ec0e88c8e979304d41914bc582560c8a5e1c0c3011d203e2c583a50b591f8e3f1880e97831a5426a4bbf8cba195419047138e261baa5dec53d0ae92ece34985ca83f707ec13d4bb18c1e185c13d482b87e220aa5d7c58d14852eae15282a705a209ea4d2c21913492e2e5c589c6973f062c4f44b9b84362e5e0f580fa971b0ba46f6428784c20a1a2a2c5451bad291e1d2848b09652916197898a948718042d74a2783820d4a0b3c10702ce066a40ec16710390b5605a82d4941b02c467f42d581520b52500c1b902f127ee00f8d6a93f30dfc01249eb87160ffa4e1c055037a03ac4dd81388f8f197c183477d8cd2318a248c66f138619bc3e384908cd719ac3be49dd826603ec6ce89d9857e08d24e1c2e91c9527061fa8426936f28a419789588c930a2c3248a7a934b31e44bb89a4936b1a4c4ba866093670df44bb49b193be26be19a8950805f0cdc01749ad864626ae0758660935326f41308a00934b041c18347c78d2a1f1a4cfc5af0cba0c124bcc107004925de17682ef004925d61798974884b0104212481f891e207a4bac2f500492406160823491ff0cdc22b48d7866e0cec48048bf9c820c2417680249123058c0e7819690e71a5424982f50cc121a60ce819b039e05e242fc0891c4d0c76099831c90a7043c18548418cbe0c7a12dc949066a2752123c24704b609641248b8c907b03940738660905f07544d548258a723582411cb97053a2f5240fc52d0a39207624b851e90371fdc401c86910791ff650182cf12291fde19b88fe8f171254200478180220074029805907760fa23a9c44b07d51a9624183b68d4305a42914689840e081447e467583ae15ea2aac4671aed15062c085e28a2b13fc68c45118a6613b40eb851089fb151c42c43b7876e1f82253c4ff07d911c60e08c8e88bf2834146425f8d12097a20bc6d30a66075c199c4691a3d0b7e3408d1c8517120c2428a7884bf1b4c35242458b9a0cca028c363102d013e238845f016d00160288005009e39bc16f8ab8815b395454a408183da3322027c081000a014402782f105d60c42040c081066e013a040c4fd009e01440028541103d013e00280511cde02044fb804f05e2217a027c0511cde001404080ad155627dc027824519862a72122c66b0fc232f467c825f136d02b600280511cde02b44fb408185d61502028c05105160bc473787e305160bc41758e6f094e014604083370102014473786a1051502660888e248103014414582eb1cde020450040518fee014419b805105160bc41758515009e0264028828b05e20bac03684170f150266145865f02d214b402788590a461554088867480a3013c6618e6f048a0a2c1788099048a013c29b858105160b7432f866700a119d629b84b30336108413b4245809e14dc14582eb0cbe39bc424875313d209140b485230aaa19d4088827685171e0414546a38b1e3a7a145ce6f05161a8c461881c8f830f3429e89b88f030cdc351476d8a0600923afc16906a51a8e027828b1cde26cc46184a68ad30e84259428b8f020a2c2a086a309c2138c3af8569009e330c4ee475f92f2330c4bb456985161a8c2b48541009e330c20bc58109c2199c3af89bf07221f9c3e589c10eda1e243ca84170b451a8e2b4828b0a82199c3e087e70f12013c661833113621a8c4ee47c18f821fde661804e8f83230c2b4828b0a82013c3c5c6711386199c19889a70a7e12146788c750bb22e6c08687f68f030cdc14545699186013c14585410ad201b2145c04f1986230c14546a38f0233e2145c6a31cde15043a9878b02b60a2a3c5c5050cce0ca44fc428b9cde15043518753009e14dc1ab825d0f0e267c1458a3c8f0f16043338e0e8ea7013c73786671402277c29f848518ea26fc4e346a391861504351804f1cde15a443946a3809e39bc4f4856982d20d4c3388489048a1b2453445419366013a1f9c4e71ae10d3e1c8883e85470cc448c40fb8d2a334a027c04f000a0a8c07d82df8ad20cdc4f542a381f6001402782a305be230c188c331066e26b216fc4e3000a230c33287cb06620bac16f83f3144d0b7e17588d708fe0b92151c3311186285207dc04f1cde001454480051cde))) (q (q (ReplayFast.packedGroup 6 0x19b4339857b16fa159e2b3843a8ecb159c5ab472d8cde19c43398a7d127e08144e546758e5a167a30bc4db0f8a2d0c2b1856716f5108621083ba8b4715fc70944458cda19cc22245498b461934329865103a2221c6698549057e02da2d1c6b50d5a074c0e08574888b277c336867114f203e446e444188f620c220cc0b30d5a1acc2208c8e87af20bc05b81bb18390cae3268651036a06c426941d18c9a194402a805909a9073e232844d07d5030e35a86ad0d660caa03bc4db0cda19c403b849f1012030a03bc4db0d6a19bc33686b30ce601dc0e783d71016241c4a8894d01f2138c2ec88b3129607444a743d78cde19b41eb8a9d0ba2176c54f861315450746433847503a10f5e26d86b50cde1ab435984e30bbe17745498a9b10f60cae23a850d1af234620e7c66d0ce2030e53a8a7880ef136c404832b00ee138c06188090cde19b433981cf01f21aa448686170b9e243a0e7c66f116a17642e788b90c2e22da061c6b50d5a073c33a866f101a256c06180f6839f03cc3268651039e135402a866f0cda030c633847501ee256a0e7c6b50cde1ab40e781d70aea13341eb8150839f256c1e680f680ef0cac26d880901e619bc356866d0cc61acc339891512d2204c07c88bb088a319c4b7857f039e168c3ef841914661da41e883d715c61f3403b879d0ec91da6326866d0ce6194426a81331005168e32686ad0d66194405483c908ca323c26744198cda204c33789690ce6245435686b30fbe28cc228846b127610643b487950b4607fc10388fd083a0af415047df8d5a1acc43b80b70c9f11e431c44458cda136c4048673122a03e445d8813018703cc35a864f0c9a19441e684d5099e172c09880c28657136c19584448c2f19341e68651099e113c26a81bf0d5a1acc30b8cc91ca10cae40485d10bba176c079864d0d5a19b435986730ca20cac3c08a330c721f7c4fe88a501f223b40e788770792113c26748778d6a20bc05b80c703391f7e3278e8117a6185403488768f0319bc327864d0cda19444568c67079a2f4c26a84cf0b9601a4098844f058202da195c8090ba217742ed80f30d6a19bc327864d0cda19cc328832b115a319c35483cd01f2135426785cb11e204c422082c1105e344c05b432b81e619bc33686710ce6119423c846b0f0221dc4fe80f911da0cac0e7c64d0ca204c40e784d30fbe1352195c66d0ce627f432980b705820b0c4f2832b147521de3268651079a13540988617016d111622288768187113c1608e51018620bc0ce40c38192030c1f548778cda19bc339886d866a27da3efc6b5119a1ab43598151183a0f5c0dd8c8e888b136c40484e30bae177c3ef886d00b2136c2eb866f0d5a19b433886b3079a11146338a8710ce1534647486d89b61ad433786ad0cda19c41e68445150e15c23efc6510c9a136c26784d5037e19bc327886d10ee110472887df150f19bc3368671088a11d4633487788f211dc55b486d837e015435a866f0d5a1acc1f581410af62adc0348c8e901319bc32686ad0cda19c43598651101221dc544886d0bae177c5428cc519962a1a43bc64d0d5a19b433886b30ca217442ee85db151621dc6688a8e901319bc32686ad0cda19c43598651101225044a485d90b9e251c4a18cd1879a332e26a84cf037e113c30b80b7199311e431c80cd07d533163378671079a2a1253ac66f0ce229d42ee893c90cf1ad435684771063076c2bd47f58ce219cc43387f501f220c2193c693064d32fe1368271043d32e603e82a691270b144494cb58ce233a23bbc77710c532c62c083f11b9932be01e8092995b0bb41824ca98c1208546884ca78a6a0ecc25642b7889e0ada127c3f9049d3296346855b0d99289e0dd8a26993f13d41dd499191ee0b3c4c84c978bb2238a648c4870d2a04cc26a4c858ce214a435c4bc38cf214fc6544037806e2f0a63ec03f1b85179e2418581072a167c1f885e698e301142564c6d890a387a28dc51b06ad31a630385b4983f14dc2594c1d8d6a065a5d0c18302fa2e825efc3f5071d210632b884080bb02e402e4bdd8c4e113c366423d847a09641298249183908f65ee823d049a30ca5eecc270486307a5ecc53509692f5e2b880d30ae92e76334876682ff05fc5ce4b9997ae2e620bfcbdf02fe2f625ebcbd702fe2f72633cac318ce25a44b985cd12dd2b0e5618c6912ce174c4b14c698b9e17644b64ac38bae17742ef8ac28f3f00ec3cf4c6798ce2b242ea8ac498cf17442ed8acc98bf00ac02f47498e92172a62ac1f904e531360dc834d1ab1312e2238e64989303ac09c434585ce0d12621c1bb02e1310601d8221043618242d642b9818234e20f9c1f3057208ca222cab3150a138c5624385888a0e141e74c3f8a4e151c28f4239858208e24d1c331066e268a61ac13302ad30a608b830a984b10d422c4c2192ee00940818306972f0ba45cb89dc982f176460ac66719e219043ff44a788ea129a609c11709f612c21c6c65b0a3e148c1c682f89823197c32c84d2971b19cc5c64c0f87fa1472449c5810f3a1eac44985a08e330b9c6bd835b0e321f0c1a24c0b808e27e240fc553103d30260d7817097d707d411b483983d608ca416c02901ba05f405e871382c21c4c02f40cf819e014c0e08d1a904f17ec6e946839cde1a0c19b833510251a0e3418827066239bc42446838d06) (ReplayFast.packedGroup 6 0xb4431487630e9e0efc5ad844701be049c0068087024208fc5878b2f1a5e1b2c19f8b4e824f049c5ae40df8a0a146406f8b2e824f0ffc26b840300460ddc5a9860f046a10dc1e085b91695037e0d086710ce6017c41686e90dde2c3c3888725007a04840bd82b902c22d6406f813f164d036613e82d10c6e03840168391006a1ad433886730c0a18a421880d9160a2bdc147822b00be1bcc3a783bf1612113c0788b0307fe141428c8af3033206844168ead15dd03c62058c2481b300d413e802d01e203645ab40f1805a19c4339805f053a1bac0bd81830dee3ab403c8b1e81c300b459c8b4319ee2bd406cc07914ea1be205dc337121d025e3378671002a349201ac2d1003e1934329803501c219cc336881b0646184c11a4035806a016c3298651012e04a407881af029d025e339866d01760364339866f1d7e00d40d58019083a119404b84330042004c338862906322d5c5878b270052113402f8b530dd21bcc383874f024e11645ad8409088e0eec5aa840b16a10c6606c86730cde3afc01a81ab003210742328097063200d4015843300b60084009866f0ce218a4226805f0de61d3c22c840910190c6601a80d90ce619bc75f81ab00321074232809705a6181459583190dd21c1c2268b75024e2a4c5bd431998be00d204bc66d0ce609f404b80bf017a02e458f8b43160a050c1488b2b16c6206c18681250e0e2d5c1288726835700d402d81aa848302fc22d831900bd06ae339866d017605520d2c66d0ce219cc0d281ab09ba13844ea41ab834a19b43398b690e590696337866d034a1cb426f8ab9040a25820d2c66f0cda19c426e84e11015030e32686530cda19cc4d7403585a600d433980190cda0b4431b81a50c2a02dc09480c30356206a061c1290c2a006400f864d0ca633cc12080c3064200643368673191a0ad422ac3790c2e10ea1bcc66d0ce62de43e2843a848304a432686530ca2052c19081b901e106ae326865306450696168801f046a200c3268653064619b433980bb8256206a01ac0350c6e2b9a026c2b5064100d6338866f006a34a420481a505a6200c0958ad5061a036400c8629056e2bac21c81ab024a1c3c3a7845908aa02ec2b08ad115d202240a48a7c806b0694401812b15aa013418686730cde3afc56d80d90032007c13e8ae3006a2bb42ce82b715d606ac09287090dee1ca403c8ad105222b7c03781e30dba082c1bc824115ca2f9c56e41a595b20304401830d05a6036416886290aee0384071810115aa2b5c0d281250e1e1d3c54d8aeb02022dcc07080c100321934329866d0ce6116421980b703822e06190881a96e70084009866f0ce210241dd808d15c61044568457788a20b4c3028a9315b2114435a86ad0aee2bac2b28b6b8cda19cc21d4b6989be27ba54dc4390042004c3378671077e1164204808d07762bd42088b3e9527006432986ad0ca2323c0df8a87837603c253ec0190ca619444fb81b1035e03c253ac6ed00bd27de0ee84ff0185273e7048e07054908ae01180170455271e186881a935f0c8c40d416d82da3ada4cac35703720d420e9c1d30ae525fe0e98574920f03b40b848cd82ba120c42d48b38396333a038c48700e10f461e885ac915b14cc0eb8514914f0ea463448a585ce0d6c70142fd89020bf2440c3ad109921ee2998d3290ef0fc445385088e6b182c63b40ef850e0984077873490e31f0c62b486783022ea20bfcba502fd20361dd83e6825b041409684e902a91f7e29a83b31d06228a3d4c021092a1ea4621851c8447088c72446b38d6609a44e746b3804a05bc4bf463584da18d422bc2a5018e0232107c58d041e228a222cc9d1b5e010c65f407789c201da039c6b3066e1acc17f81d10cda0cd40398b5909e22542195c565191a2d6a039c07306561acc19a84450cda19c4339825a888b03cc35a80f908ae11140ce44578cda22ea222c66f0ce60a6410e40738d660bfc19581d101e61ad433686630fbe203427884ff088a2a5c0ce845700e62a8c2298a631bca2654166880998c20a32359c32b0cda19cc40486b313bd20365b5837316892026404832b0d6703cc33686730d651f7e5a1837316d11ace40d81330d651e061ca8e488d6713c40a9432b901a19b4339832b0fbe277a195c6ad06561acc31c886703a21e042788b7887af0f5c4ea4781901a0cac0e884f116d618ac3c0486783a213c45c0480d866e0cac35686b30ce60cec40686391225203619581d1101213c45bc8b6b0c562e02404c67311fd115e35686b30c710cae19584568feb0e5448144578cda19cc3ef845713bd1f7e3368549866e26ba1ebc395138d0cae06880f309e2032e326866d0ce6194c40d8cd300ae22842a480ca83a303cc26d8077101207443ef80cb87ae0cac33686731036077409980cb02a90f5e32686530cda19cc32881d5103604cc4508cd3110e135415f844b07ad1f7e404866d0ed319cc3b487df0876138c4d741d19012136c336865103a21fd443888808fbf19b433886730fbe2722404c07703b6136c329866d0ce6202440d85491141202e54482051291202603b81d70ce623fc22248038cda19cc40d407789b603cc03b81588fbf1fb44eb407789b603cc336867302a601dc3b4813310351da633686710ce624f453c8339139101de24f80770ed20f745b9476980ee2d2426d86b50d5a)) (q (ReplayFast.packedGroup 6 0x3cc0c8802d03c600c45968b2517c233b2018c251005619b433886631d321bac394820b04120cdc49d8b7f129100b65988b29167602f43f2400b84a200ac09f80630dd21bac67587010e5200b45898cdf001600c2016c30d04a2078c66e8cdf16222c3418d836f162d009e5b18ce1163d006e339866d0876000c40d805b02ae01540978133083a005400d863716f1006e22787c4802b19b40d287688003000c01586b50d5a19b433982d30c0a005422880bf00be1ba4383801b000209440168b070096009c57a857b0acd009e0eb8026809719b433988af066e22ea013c6730cda206c1868451087606942b0807316122bbc0da813b03ba2bc40c68026805b02fc015805f0de61d3c37587010ce613c427f8683005a2bd40a4814315de2bc406d8030805b11443568629077e0dbc584847115fd009e6768af2800305ec00d8015017e000c015805f0de61d3c37587290e02114430281ff054a00d435a86710ce6194413e862904a2009c1c880f108622c0c0148aef0242005c00040298cde19cc66f82ff001624343fa80fe804f05ec33686710cc619cc58080df15de337c17f80730016079c0f280ff122a120433c84df0f91006e00a80bf000600ac02f86eb0e521c0437b84510cda198c339827d0f6e0a7403c8409081a05ec12880270036337c17f80730016079c0f280ff122a120433c8760804f19cc30281ff054a00d435a86710ca2048400b804500022db200dc27d053a05ec00a80bf0f6e103420480030056017c37586f700f218140ff82a5006a1ad433886730ca22c6458e837f00010056302800303fe0a9401a86710ce609f400a801b0242005c022802701721edc20486b50ce219cc3288637005a00062f98000804f19bc336867316022c2c12a859d12d2007619b890c803705ec14e8028802b005431b8b1e802b181400181ff054a0b4c13e801500b61934329866d0ce6206c17f825108ca2014684812f009a053a00ac66d0ce219cc582829d02f6060c0c08b43166a1ecc17f807304a2245448284ff09be2de2001c027017e005400e828f0456000c16886290096017400d8b010e1a1bcc3a78459086610e421b8b091d0e2e3a00dc04b002a00743378673008e08840f58af90c0a009c22886b50ce20a3c11583bb085a006c05f800305a60b442248b0b1a4e107415a824b15e2067c1148afe80bb19bc338840900ba019602383ba80bb1024228805b1602102c581844907ce0fb420084f10c1e0f3a025c027002a0074147822b0ce6000c02d80350ce20b4c13e804b00ba104414e817b1d5a2c640c08b33094e1eca02ec0bf0f6d012e05f866f0ce2011c0324027802a0074147822b0cde19c413e8027008e0eec204846b160a02e43db402d96de103c5bb4027802a00a413e80b90f6e005401380298c6e2c12013c409002a0074147822b006a09f40138029005a103c31b8b6e805b18dc5bb40298d6a19c43398651000205ec14e4027804e0a3c13e85e10c1e381c31b8b5f16fa2d8c0f482ab0496098c399805c8003100417c8405016600040b8851e803b00b400a8af7004e02e402f86f30e9e09f414e817b0f6e1024001866f0ce20b4c314840d08222d545a8837f003a0eec5a98045086e2c3c22d81810abe1ecc597401d80b2005457b8027000618a41e98b59056e2d6c21c85610481005600e80e1013e0a641488b4d00de000c16982d1002a05ec0c78193165e2c3c01480dd00b2012c22682b700be35b469382b516b61ba40cf8b27169e10e438387110142057c1ae8124802b007402c80e1013e0a641488b4d00de000c02580350ce219cc1688041161e00a40468015089a0adc5f38d6d16b62d2c02f819f08720aac66c408d85a6023400e805901c2027c14c8003006a18a40938439056e2d6a00ec0e108a2027c14c800300b600d4169862916a600741f34041807a048200ec437053219bc338804101b22d5409383bb1a0a00740bd818f03260adc5978b0f16b60374014850703521c4a093c6710ce61024044845902421dc458786ed0052017a06cc0410cde19c406c40e1853200b204fc299017e00b631b8b5680070b4400180bd01722ce467b8af4800700b431b866f0ce20b4413e800316ae2dbc67b828f008e2c1411580659cf61eda001c02d0c6e00d4338867304fa000c0708065167e2c0414e817b03063ab458c4065851e08ac35a866f0ce2181413e80470776102421680650f6e2bd2032c66f0ce6011c11081eb03be006c338828f04560eec204803504fa18a40328ead0f6e2bec57c8aef055600a402f86e90de61cc43a78263077e116409385e11612027c5798c930a0a20b2032c66f0ce208ac1dd84090d6a09f40bd8199053a2be409387710dda0192093c629077e1164584843303761072070c6710ce62ce45a88af7053a05ec0c18b0f01bf01140904003805a19bc338829916a2010400180d986fe1082001c02d05322d440208291169a2ce402580350ce219cc168862916aa10d406c805f000600a45878121032205ec59781a703422d3c070871702c2141c06f40e18e9e0efc06fc6cb16b5036621a86e90de61d743a786f108b22d6420483d3012e2d4c1bd8b5d0b6e16e411a8b4a805b18dc168827d0c520e4401680e101b20a645ab805f0dda1bcc3b880df01e22d5206fc29900be1ba43888b5705222d3401a86710ce6) (ReplayFast.packedGroup 6 0x220a1dbc15d076d0f263378e768783110c04643bf8c7e167a0d2c6710349001e244800719f905462bd83dd02a103b617880ed18110dee6108113198d0de61fc86b10d5e17dc32d86c10a390dde03a880886df0ea473c42b7856e18e21b5c53509590d7e4fd8eac86bb17544e9433f84e207f2180c2e106010cae0b4841a80df0c8419182bf00dd0c6e1f880ad0bc50c660ae8344861b00dc0a742d185d21242161c5fd18ed0ae619a88fc856b154c46440638bf6018a156c1330fb6063c4ba8b9a85570b9c397429d8aa61a9a14cc553091e21ba148c7bb0f3616ea142ccc71aa2044c691428189ba2c5213fc65d05ea0bcc71d8e7884fb15fc33e864a84f701644d942638cd22d1a12ac17102ee06ec28e4251818a0242125c4310a56101c21442418d161b3211fc7dd0d99066e021803f033508ae0d981dd014e0daa114c2611399082e1ca88568413039c4dd41f585d22e343b6412d878a1a542438671075e0f544ba812d01f607d401241f98bda085406d41d983b2333a0f4c215117d079e071817283cb0b745d140ff8d6e03fc6e0830883c7125c24a8c7883bf13c4690407f8fc601fa0e8c5f7054a112473341cf86b6315c3738374839b008c0dac2bd04e506c600f8013043d06be22f85a0835b17fc13682a48357114c31641a78c061b6462e41a58db2376a0d1c12f05e222220d0c9770611067e1ca859e83270ed4748406b8b0e01aa0c8c6430fe1063e021803b02a9063617480fa83070f34154418183b615e20b0c2cd179a1cdc317414d89d604cc4c441458c0a18e20a1c4eb09a101f603e8bcb176a09fc5e3414188d2321a093c6570cbe0c82092c3f1082631b2083c6d30c32110405b407780ae01da07fc3a5077212ac45f40f185de041c6d940ef8a56038633986b881bf0e9c5ec40db8c1216ca06cc5fb04e238ec6a440cb8bfe09b42fb40c3823e001c6d840c187f2352a05fc213023e0c2205ec6b10d5e109c685842e817319a435240a18c16217a04fc65d0caa0c7a04bc58301dd02361618b9480fb01f461e8283184d01f61428281184501e6358819c80ef07ac020407389820faa037c1f50469018e2c485b280bf170c2e4866080bb012c1f3405b83f209ea026c6b70c71012e0298d1680830e0c6f74035825e0c82015c07d033900a60888dd4804f25d46ce401b8b9e33c200ac539084d000e3688ca48003193432980010006200c00a832300aa00a456c81b1083a009c0e74015800600040148ad91006193432982d305a2015c00a84651a4e013200ac027005200040018ad9100600d416982d10c0a00541178be70055005657486b50d5a19c433989cf1c0e006c56d815501960054693844f0ae100ae00183eb004f000c000802915b2200c32686530292050c569832306422b5402b81b3083a1194039844d15ca12e42278aea800719b4339881b005600a433686730082012c0a08003161a009c5a2404b808200ac326865302a60c8c190805303661074232865105a6181430a805b089227dc480885f012d0106020802b00a600a4326865305a605340a28b0d16822c94191832100ba2ce41f083df00e62d2425c8076808300ac029864d0ca60f64226841d025e01340a9402b80a600a435a864d0ca619b43398651028e04f40a58515168a206c191832100ba2ce400a84d309aa0f240e0841c805319b433989c7038a012c015814f0c9a194c02580010056200c1908ad50c6e2b9c0148057006a0b4c3028041139e08bc02f80431acd017e01488030c0a273c117805700c60a92020c1a3018219c43398041032205ec56b8ced0e161c8c0e68c8d0aca2baa015c02b029619b4339881b00520174015804b0c6e015c326865305a6017c19040638c2a2ec41af841c80bf071435a851507b20f7c02f8c8d00f22dac037806280f319b433981ad087501de646806280df159458f8b2b16ea12e4039406384a619bc3398b2316e20bfc2ce890c80bf19b43398b57065610ea02ec03b0061012e015802900020514401831b06de2b82015c6370d5a071435a857b005600a402b804b00be19b433980670062206c099805c80bf1ab40e286b50af60b4c4018379025e106420e404b80521934329866d0ce60b4c5c081c5009501763368673087600543b2405b80ae32341f188870059012e35686b50af6015c3368673191a1152015c1c50056055a016c44d005900c6337867303d60882016cbe70b8e008c1e74027804e10ea015c0550002200c097841d038a19b43398ae9000611942b38ae68053030c02a866d0ce6206c09784f2804f19b4338867303a201dc005c4dd04b5000e02a86b50d5a15ec2ba8467037e1072000c6730ce200d4000800b00360a44001866d05a60b4413e881b04a200a40a18d27036204cc013817b031e075c00a8b6516422cdc0f18cdf1a9e1c1439540278866094401586b50d5a07742af84670ae2112c0168d050812018c15686eb0e52009a016c05b07c900a6339866d103619343298321064606cc30c8cee8037064c020400b80161ad428a400b80020a44001802b00b600d433686710ce60b4c13e86291036094421d800b0082012c0a78055025e1074219846500c61bac37987010e521d3c01380bf08b2102468281cb161a00a459f400b8ce619b440d830d0006094400082910056016c13e817b0112006c26d800b029e))))) (q (q (q (ReplayFast.packedGroup 6 0x13a2aac0110aa91fae00888be8fcb00444ba445d802211723f1c0111c751076008841c8f9f00446b647c980221f3a3e2c01118f11ede0088c7a816f004405b44638022118a012c01100491ece0088c5a8f5b1b441b08b871cd22e9a3d4c6ff0f491e8600886190a963534276861b06ca155405b81db0ae51e361ac837481c3182c070478b85e20d84450477783fe1dba3b8c547187e1e2c290452594fe14921dfc395077d1db60ad8eb08ed30b7418446e19ab21482248c3950922190432186e10b3d08ee11d88628e6b22342b746298a7e18a237dc6d10e6a00040148e3d03da184437d47658a7a31ca34cc6991c4110e60ae84388ec7182c04482a48dc71b8c449862e8ebb098462747119d86080c16486998e221e821a0c2e71c61093e2c083f109060e544e28a4b10b6206434c8340818321bc127865b0a560fe40608c4d0a411d5e0088497181e009239cc0110e711d46008854701a51d3e2748dbc8e97076c2be47378a561faa356c5470da615d20b2c55309a504060b281008d070e841b54329802204644bc42b181a20ac416c41d989021062076c2150c12267a055c6030d59014e029830880b314bc699405798ca2eb202ac5291b69014e32f84b28053022430582a6802303b4198833b100e015c02a84a100b2004427f8bef0d05004602a80570942016407683370cca02ac029884302ae03cc0e2868f1cda0c8c34182f10022075c41480290fe630fc0ec883481db39bc02b805500a61cdc4f188490652215425080590d0613fc008884302ae0f640798bed1002071417880ed10ba30fc0ec888a80b3016402a84f117811cde7378813065e2fbc42a47338afe3842008c05500a600440ab47318db21cb2397c11d0f8e307a008c1d700211cb630280e08e57199c46c4729890a288a393c65d0cb2197c3a442bd8bee0af462a472585761592186c19d1bce0c32391ce090d091c5e29b84b48b5f16340f585ae8e270da4001470389da074a0afc70302bd1c4639e82868e1f141465f470d866223d2385c2c9059e2682384c6670cd22a222e3c6050a1913d627a852f0969171662d84b28887110c198832f12a1110e48d833b1445088619d8918806300c40f58443027a171438482208b8b04f40f5803b00a63af40958be50bda1712221c03103d6110c75e89d9177e310434787008b8b331c62044438e1607ac018822100d2014c16088390b8a1c042e382c107c6110c1b480b68e1707ac018822102961c2618382e90dd51c1e34987008e0b0f04258470185d20c8237cc38b06f51bde3308497892e125401246f18de228dc19d89208de30cc419789688ddb28fc1ad8a5e8d4b1a94197833b11951a9645883311175088601d82210b0e31021c5c38b17190f7e3058140806307ac48086ed0062014c03486f10d2600ec1cf897507be0c84311808c87bf014c01d81eb0dda00c41cf89751c761bc41ef80e702a5170626f84e3129500c6029803b0dda1704349803103d608845f283030d491bce51f832f12e51bc60f5803b00a604f43758be5025638ea377c973059a23f2073c0e7020609bc11046ed83d61bae1608232895312a464546e98b0621da069c6d31d5e15d406985708dcf112406546dd83b6035a35aca77157e2a8c26e8a8e869706e41a589068d5b19c46a34195832a22ec2e788b6832b17442ee88ec820304040ca46a787361302352c661060e039c020466d923e24a427189188033182400c80af1c7506be1648203035d08961ca8225033d0c6e242815d0635198e34785471d5d1946653865b1145037e27d80de8c9f19fc717464d82ba178a31fc667149518de241815d01721fc42b181d8807313c409981530072007c24980e503be2772316c3a90a0918a64f9878d0ad5185e1d480628c2b0f3428c412189a232241e840198c2a16b2008c0110032014c5f840398266054c61a8039024118562f682170b69183e0578b82868b0574241874b06890afe09382bf094117ce4ba86950f5a009a2f7c4871bb1178e1ad83448bc3197417a8b8286870cdc1a145c9855e280a2e1c86d12d10f861f084308b770cdc5c445b7891e154c758868d1ac6134a2d0c1b9047d167655f81cb11e115de2f7851c8ad30cd449944c5898a358c6eb456782b621f22b2c6590ca6197c02d425584aa148a220c53f08a604921e0c105022a0092069c0d307810b0e161844083bf1a440ef40718ce201c22b0c3f50f51108627d8420830311dc0c040ef8c1603ba040c2930101157e29a85688a3313a4648451589ce3612283c529104114162fd8d48836f06dc66d405186c60142281c05317b513ce33487c889af0bd44d644d58c0a2eaa260c52b13810cce2988332897314b444844ab85e6140a253c0430ea1128632b8eb8801f14c43038469001d002636c8008877f15fc2e784df077d12461ca84e30eed0fce08b83f288e31ebc74e446789f635f200ac45107de005222fc47f0cb61d5c250445b9cde0e6222cc4e108ab19e4678444f858a1144319444b8afe0a042e6863f033d111e3028cb488831cd400244398f860d1221bc6010c9d006e33b801a877f0efc73a443587da31fc1f5443388fe21fc093442f89120262210c115075e12c20fec22f03f9106633487f08827312469e84ae881f0e74256440d82220562204c4ff02b10f6627b8c0487a71a3c3ba82f106c2) (q (ReplayFast.packedGroup 6 0x180436887130c32186c13f8465016e18e406680730012180430d88730da21c4c23286390c3202dc066868f098d21ce34780090cde161c1e68873055208bc3f1884d006213c41f4414d9a9a0d9c0a686268997197403740738762118433781350bda285c2658072898f39e41f683e70cb6131c45a41438266050a496c5b10b6a196c2c5858d0d6e0f04259490d8b4e0b4247dc1490ae123e64a185d3128d23d609e84a091c7038c65148d9921e174c48948638b6216d432d886291a3182430748cd842e230638285ac856708d415982a090bb29dc2ef85c18b822172444c8890b61175e004866f09fe175a0f4c82f03d122fe3f185ed0b59142e09a850a916b09fc337806e915304d403748a38c0216d45d787e2910f0eb427d85ae813f163411a809e87b711e41ee83db02b205544068d268e0b142c09585ec87ab0f5401882a88baf04ac1918031107a0552051c0a3007e0e1421445af901e16b432d858d0e09142e32e850a8aa319bc2f680411cf1142e32a8460897b1f142c582d088c30c8c19085af13b10b162398461016d077605480b303b9093e34783690aa21b320cace37006e0fb20a2c03107d1035e04980d681ef13ec6de84bd17c5007619b89da80131a3c0048361110e00743428e090139002607b88870a16199445684ff0012184430c861b0d1e1d443c6852f028a22a40ca85d714ae238c5608aa7119a2a120cac92d12c622d44b289531282160c1f8815d1181051633285cf0bba25ac4a1892f126e093c4aa40f7910e03dc451833b0a1618444968965110e258c2c1868f0a161b44332869d003a333445a81cb10c2383c0ca845104c20b140a288f8832b38ac4ff87ee81ef142c44386190c22173c2ee80f7125e25ac2e788870bba1a3c28586d10d2e199434e801d199a065445f88611c561e1c228853d04c21b3447d836910db181405dc41d0c71007605d886d0bae007205dc5cf0bba02ea464c023002e087a45fc6970396065245ccd55029d228e451895a916f121c26c48a994ce175c49a48a38bae2aca0e1c4890a5209540718522826f04dc0e14893822e331a448c36906ce1192446c67109121982445c82f060d216e0ae885a911300c41f3446588ca11e405b405f878e126402f485d927a138449f482f823e20ba1d0c535076a12bc25683a107810ed629a848b0f660f041da84b488df164432d858f078212ba15bcc71095d013636c8ea708f601345eb40098db2180c2378009056e2172443c6130a171a5c2858c6690270f3409981df13721b2c093450b8a161a5c1e689b9066e1b2c6d186a88a17142c561440d83ae1032315c0f30831142e31585d90bba253c2858813128e220e29786f8902712042ec85dd09be0cb449c87918a621be631186250f19142e37c862b0bba176434b866512be253c285894709f60cdc3548cc1022e24c46de87910a7e255a3c8c4fb1b7a204c4ab450b8d2e0cdc35482e909021384332850a8df318ac2ee85d90df222e2315c62b0f2213ac6a6854b06d20d9c2318573029a21fe0ed808c90df152c069482f821600923c8c87f158618ac31286230d26177c34b866509fe25343a88953090a1e34297894109be0cdc3e586a905d20b923c6c4ff0da620d4231882e8ea3149c3a844bd873a0f021dec3bd024612f23aac2f517891c6e1b08e688c5718ac37ccccd10dd18ae3158ab70bbe256a315c87f0bbe22d437c8ac310de32746d7804301e619cc34e85df05e2072c6608103128207d423f82e50e361d543c881850ade056c315878d1d6d21be34b83370d511c1e1c48bb28df31a5c332869d10fe177c561886f12b624b434987e10fce32f43c98337039621842b586a90c5614f417487ef06b2368c18f8707129a08bc6b186cd18021ac44a986f90a4121fe19d8966860307fc07983008c530574314487d8f920c12437c8e70bbe22d2436c33713e1218e35b84ac90bf1ecc34145ef82060c22272c4e50bdd217636c846f0a6215ea42ac60317f5212608b8e3881c314c407041b78a66075c0cb81b702a50d1e1308346908714fc65b48398a7e121465b450f84c222a2056c15d090a02b21a3c3f1090a05741a3850e906b15444bf4831872203cc6bf40ad815a386a3cbc7970f462a62417c831016d20b61c88c9890531a2c35186609043045c6984813890a0eda029c4b300a612342458213041a0092406c0a7190115662ac80b6901728040bc85511d5d1c5e08885370da6075c27b819d0af6109438b444f889e0032152c08910d1031e15082a5018e0b622e2c0471ab50f663f88306813714dc1ec811109ee075c2ba809b032d05ce0b981e7036236c2048c0c7012106be2bf8075035d004600885c48def004437b44978022125a069c01101a51be600886f88e0b004438244a78022129a1e0c0110781006600880188be700442f9460f8022183a2f0c0110bc10ab600882ac86f700441bd42b780220ada096c0110259036600880d883d300440f4427f802209fa0d0c0110341078e00881e283f300440fc420980220822351c0110d4503fe00880fe83eb00440fa41078022041a020c011008120260088c0a811b004404640278022009a359c0110d65201e00889b48bdb00442f6480580222342401c01118411c76008871c9003004441747f5802227e23f9c01113490b4600882d08fe300444bb404f8022) (ReplayFast.packedGroup 6 0x194e2c783c7073612545ef460f8d161bda2f7c4fb022e1adc6be45e189d621ba2eec2ef0fc50b0601680090cca08cc0c1804d0bbe1f2c34e82c0830701ac1ed81828467002434b804d0bb21bc2026c04d0bc1060e119818287b719cc2ee42e58cf6246a160c00905461de4035867300121a5c22184811cea0e44426821105ca0f6c4014233858208cc2f5c211060901ae10c806a8bc3002462845dd8e4e0f1c3f845a78b4e174c64b45b99216138c48245ab88a621820bfc5ab02fe284a2d5c4e309c228422d3c8eb0b9e239a2b9c009146a173c51c455189c6137c4eb44cd8bd63532257ca1509be287223cc0af086f1bac0c1440f875e010c25a43c18f6613ec25784fb081e0f021edc3c70e4d092e0de86cc82ff137c50d414f88f21b444364149829236ba026c04d0b4e03b401641298662247a090c019042a175c2f740d18426044c6d8409385d621f46d7408d8ca61c9a026c08d009a169c300861908ea184c36885e109fe10d2046c5a7011a00242ee87f6811b169c04680090fee04a46d7408d8012184c2d386010da208e430c81570d2e1a943fb85ab0bae023409483090432084404988bf00420f3c0908069086e03440a78d6302fe16e45cc8ba110ce2fe2090c1290da204841158d531b8e31bc45c41298c02044c08188a3042222fa090c5d70c321b440908dc70e3a04a41cf83db02061f1445141298da239e4323865b0caa163410c85510d9a04a40818a868243283438e408d8da21a342788121014a11e4034843701a20232090c6010da2092c6a98dc718de1b2c090424b8da2329438e41578c0211ac45383a906de13e437a858b049502361f5823f099a055a026c4750a9618642758d4d009a02342b9400386ca000a2f0c6391466283402543878cee0e1a2eecddf0baf197417682ef0fc639e22d7c009145a173c51545a78012184c34b85a68b570cec1a545a78de200242e785dd069515de1088ca302de22fa2a7c3070a1f0ebc1ce87f08a170e542794119860a0c2c08c87f0838307040de84d086531fc41948306897b0bac64e8d8b06a111f608b8bfe88c313ec5f141838d22060a0cacd0d032910ce173850e870f19e433d8a1e86eb07fc496434b8662248a066c52701990d1e0e18dbc864f151c1a58eae85f319bc3038d3482c7202c0b18547047d0ace24987c485530cdc4d3421b85ce0d1a0a2c0431b5d00b63fb8009801200b4413802d112600b400483ad09f616bc30481450d6e119c0218d030ed6086c0ff82f8843700b400481bf8c02221a0cec61b0da214bc12784f7020d0516016800901af0eb449640cd8cb6151c2bb409f806e067202ec3a310d500d61b48034805b00b402e809f0012033410882e90d1e19bc06b85ab0b5201044d5846081af13fc10c821105d21a3c33788c10d6e169c069837b198e19842a783870f1a0fa409e82be80bb002401686d3049e027c65486250c4602dc02e82d71aa208643ec8463199a01a40ed80d680e7187c1ff402d80120334337868f013e0ba4039802d00ba0514330847f10ba331c0798419067623e20a2c2190b4e16a446041279c120aca066cd51013d00b630e809f001232a402e82e904de11fc039885d0cca35440ff802d06b20d843e582e50cca1aac39e8759019a0cec1b988f712560a1c4a240eb828a0aa2066c375067626441668946805b002404f82e904de01cc6a881e3019a017407585870d1e1abc2d586cd0c46157405281bf08fa0c9c016888881d7002404f82e904de354410c82110d1e03ac45f40cd8fb2002204fc05d019a12f4219809f06d20d9c09380730d1e002433785870c4602dc10d8609015e17842eb88be84371a3c10d8547030112f602e80cd001212f4057860900ba01cc42e85870b5a0e442f0826f08fe142a25ec05d019a049c04f836103fe017430e82f88867017409381ff013e0d840048217008e141417cc665066e116c355873d11ae0cec489875d11e5086e4fd87db0436126464a409f813e017406640eb81d60c8204fc12705f2011c004866f0b0e0e7c40385ab0866027c3074433824e0be402380090cde0e7c3f2868f13f612f217cc0090fb2161c093868f0a0a16b435786b70c121b3431286f91b161f6c29e86230ed60be4219880109ae086c3f28e5289af00fc021819c88671a5c02e807310ba049c4fd866511fe10ec01783990b7610cc2408c751c5a095419b89e6886701cc332869b11fe211c21944c790020672093c05d024e033619b80cc85a31e342a780d2824f002402e80730cde161c688884d0d6e0e44035839f100e11fc37c885d0a15027e075812680bb01cc34780090cde180430986d10c36186404f82e9106e0b4410882191202154402e8369112218e402583e70b52135a02ec6130d1e19bc3008619106e186c36886cd08c2131c0df8e5108ca017421b42d1813e0024300899e813f002430086190c361b4430980730d1e19bc168809f072216a413f866108fe131c1b488910c72012c21a84db0a17271401744c78cde1a3c2d4827f0cc21804309846101d612f603b831e813f002430086190c361b4430980730d1e19bc73c865d106e027c1b4889100ba18e204fc09f1cf10b46004864714860ec400486010c261c12039c337001221cc03980cd098e12f4168890d0a15131e4398073066e3544066c98511b101ce439868f0012))) (q (q (ReplayFast.packedGroup 6 0x1a342db81650d62092c11f4573870e1a5c33287670fa605fc34f86d70b4e199419885af0b5615ca315c50f00a9183e29484e70b6d180e2e784908bd317f469a40c181821b1439b45c58cce168a13ac41b03ce02c60588275132916965ce859f951a264c5248e7f1431164e03a87b4893b1f34399849c8467047c11943b9877217122c7ca5904c2266a2b7c56f1481147e1c48c9b106d05e624b851e814b27b4047c869011e02940bc456f941e263c73f8a70893b18fc565420f951a083c52443f78f9a098c4e2879d093907362c981cd07ed0e3e2c7838e83a7289c0e9456b95062a3c2298a608a4b057438c445788ae0a8228ac5e314f6057446d41b5836a352a261c4c30a49142603185fb0fea0af2268c52714a508ce3d98232887b0bac3f881cd087912be33387fe894f38840c38aca89371b5420c44618b4a378c1ca8a6c83870ff40e143cf879e0f920c8c191151110f632e83f70fe11046567876f1591102e1ca85a287ef0fdc6a5408b811629c2203c395151d10062298dc481172a34565808b158d090e61c8243188d0ca608c820d04260ca21ecc4d9027e133a1d9c4c314fe141a1aac22512e10ace3398a170d7a0aca1a2c04506fe1fc444543118cd20dda10fc043192a1984253858b043d0b561c38cf0855319a45c94045808a011c1854291924a3b1a112c93b07e22562107c261132506464748a59146e0d1455540c9852206aa045c5cd0afe089201fc68f0ea100463ef83b30a6a181c523843d007e0044107808b015203242038caa820f14c4127861b020d05c612785270322151c370844908021dc4010817083230d843314131849e188c312804f0e9602da04acded0d46201a03fc40b08222f42036c33106aa06443fb809500fe01b407684ed0da61a342a587510f6e04c20c8c0950a2201b204ac191066200b4332846106220aa43b38cf10f720252154c07f05520b540364311855203b403f42a983220cc4016869705520f64419407f80fe00b4188876f03fe01b424d8c9d0b960c1224dc191066200b423084af062211840c88331005a1604678863f0ede07fc24d409586760a8c26f80948937199418282dd0ec2126c11044af895e33c2188c1910d2e20cc198802d0622268c268875900d9134615483d98cf2137c678431186220e5431f419180da1fdc0c1c1170f8e2f3a036c331030601b4271823a80db01b40c88331005a0cec67886770fb2248a0c1c183074b0cc411041918662064411dc33b123d064619887f7030600b4110869709c61bc43b78cf103fe190c315830a83071fdc11d806d866206440368697067619b2036c06d0fee00b4678833b08c219dc0c1834a832301b419887f7022e07a43928cc1074a136c6de8191118e28244c18a25140a0fc40ae82610bd1064608b84e10a2a06421d2c06d005a1fdc08b8cf108c213a46bf83a507720f62230c67903231a5c221406d80da01fe34b86f080db01b4016833100fe0cec34b876f03fe0c2c079866d066200b46788191123101fe016806d0d2e30a43bb86f080db00b403f86650f9a1eac01689a3062218fc1c8846100da0fc42a0407f8d2e01fc4d18311092220ca11dc11701bd07862938d328353149c3564165891e1a340b2415f8b3e1914252410d89c615ba080c4df047500ae10a802b0226040c0fc83a30e4d00ae10a860b061200ac32e89e08057085418481a10cba2052006c53507e5000e0ea802a8003022429c86030df6043430c861b000600042b58801058a38f426b810103da0032098c68d0ce6134c09880e9047e0bac53440fd8db213b42a580fd08ea074a07ec68d0a961e8411f40dd93861342019c4831c3a078442883f10a1200cc06e81a902be03f22b5c41d197202da2b3c5870c1d157e08b855f0326377a007c60709fe1f641d4800f08d205041c2806107c906162b58567030915462a889c909c2272a286c3270cc10b5609086010db213fc23a850d1466283416a8cbb00961fea3f9c2dd17091db61c283e48ebb0ecc02a42f785ee09a4078c357132a079a06dc21501e236cc32e82ed0fc6036a3acc5310bc11cc61ca8cb083d308540f4472f8a4e1cc2396c0431d450476392811c8e4f1fc418242b180520ac43b147258e5e0e9434d45c5874a1fc208dc05d0d35042608d81090bd9028666b81f30139003600687f5014104766c3811d0b8a1cba2b2c605014e0b4c2b282a0889f113c01447099966285a382c52b0ed91c0e36888548ab71b4439645598ab6156204ac0951441119623286388deb03c400c46eb8da2111a0f4c609101e02bc2da83b903d1064e32f81928bc31a342f0469d8da620d2206c4f70819124627184908a9b13845e143278cb20c9a254c54d0e050e061c084a88ac314ac2b0424f8da6093a02ec58b00b918ee332870886930d24392455f8916157a238c4e308e1064631d819083eb19cc0fa405181620142003c671000d09f6333827c8c6b17fc31a469b8fe60462348c65f0a1e0a5a2e5c4ed1a9a152c3ee81bd18210e3e1c786570b950c9e32f8327187d0eee1c18045077508ce11982968bdf197c2af819385da20bc0c987f08bbf0d941b180b685830d945138240812b02544c0417f866205fa085c10b0f6620a2119c3af073a20bc3d98bce809b189405b402d805a01342e985df066200241608922805b08cc44385ef0059) (ReplayFast.packedGroup 6 0x20241838673022e18ec1828ebd11920c440d3861100da101436a821b10ba0b2431c8091102a1c443f84311860a0c1c0ff811710121b4c27f83110a620e92188c24b06210e961998469028e1902125c4430496137c1d24809801e0c1c08b8809009613fc2d7c1a90b5e35740f18c3e809701b410d885d106619a43de804b0e4d1ef616487e10f9a1f0c3e385d50f790c464398a450d4a21cc164832f10660c445074873929224ec37788fd062222ea404c3071d7608442c485fb04ae040c40485048f77184443941af94b6234c0d78a4081931c9c3f885830452262c4cc80c9131d08a6165862f0f721eec37f879b04520d7450348878f0e0cbc4c58a3b140e1c4451e487380da1d2c352844310e6221a444c933106b0cbc50345a798a6169a230cc670c763af40ff83170ae61f343ce844b106a2a3c2308ac8889725244b9893b12c225bc4b4844b12a1221e419832f140e28bc314c629145121f64c58a19141e0b241884097812e297c51f8a8f05ce19a43764097859e0cbc4c58a3b140e025c51e487390660cbc437c4dd145d20d6167886f106a1a92438ca9f09ba2a2a41ac2d7106a110c19784dd143121be16b82cf0d4a0cbc41a8a19141e0aa60e582a88437086c47e486b92e218fc4b448678b8225844a884dd1291155e6b185230a42155c6244863865e28ba3a5c06d0e9623f242fc4dd14c520d64cc8a2f157620d453248438afe210a0abc6d10c32055a408ca4f149a204452a421b92b225c445d8951125224cc10d893a902b0cbc51e463991be235446e88d311da232c477828b07e219f440a409194b6281c5278a4114ba089c1f88075186202445dc404b8c021b4427f84750c7228cc30c8a0d009610d242eca4511f91d2e4b88949125224cc13086690e9521564b8896f11fa24cc377809690a3137446e46278c4e2972423c32f147d20d61138075176d20ce50c832f129120be46f88ef18da2372413c583019120964ac8a29155a293c4cb8aaf044e098461748158b0610ca056c999152e29545528abd11c202b4532464f952e2a942428a2f157629543278ab88f6b291c464416d86ca05b22c7c3890e860e3a2a2cd4d0a8a06e43ee41cf91d22b244cd858f1572296451b81cb059a073a0b8ca2f19f2288a098c1310c3a05c23b8ca3f15462b3c547831905ce120434085811905189e28088ef0c9a2aba2d0c6d314ba281c4c68581059a0c3c0e283328a2b145452442418da6188c345824089e71a04240858109e509062a385270ee2168412044c18396073a253c60b013a1acc0b6826508ba1302059ceb703ce02cc31344118f9610443ca84a70f69203e02083e88f6b2964562899b158e0b3404b464f85ce193a376ca5f13421bb47018ace8edb1db470b87b4901717f429c86730cbe196432e82ef087a0af404283f910d100d634780348dab18ec52c8ac5151228dc3b68ac70daa19fc17388aa900f296c5038a49149e15fc33f8ce28b9b1f2c35585cd0fcd06465558a9d032214fc55c45158a2a28620c3c7cd0d561e743a68186900714c416847ff8cf616ca3fdc8ed153e2ab46008aba8b9b1de43c4874d0b9a1fec46d88dd1bc223823fdc7b70ff618dc0ae85e3145d1fee5488de115491ede53c8a7b18022a0a2e6ca49149a378452a427d959a2a8c52f8a8f159228fc18c848104f90da63e686ab0f3a1d3418581ff030f0c643e381870f6d0c664788a5f0dda28fc18c8ab0830f061c1b485cc8f6f1f1c3fd8de311d11906320857083231edc0c847fb8f8e378c1b4ca59146e19345554137816e15641b481368feb17a436b47538c2231aa320c7530869155629685530ead12f63688daf0a4e151c32084bd06c615522a7c6c706a112f630d84bc89cf0eb4431449d8cce1272258c11709ce121c2a784b08fe3296c4768a9f155a28ec537821b13391f7e52d8a4d1482296452f8a5508962922140ca9f151629bc1408aba8f8f296c4768aad0c9a28ea203c40714e510e652c88e9146e2aac3db84390fc11ede52c835b146d1ed65638ac50b1e2732168c4ff05a11e1e5638a59146e22944cd458f8b1e2b1a3b6c76d146d1dce5358ac714b223a451b8aab1336086c54e476d958e296473f899a8a4b29ac52c88e9146e2ae4555899b00ea149212bc5f70c42095a3a5c8710fc11c261ca872a80a3014430fc61f016d136635584190e9a167a249c4930e11130e3468553091e059411f86cd09b206e4261438d8a5a21640b48357071a09a437b4733940e28dc4c58a291c3628f213ec2e70e9a09f231ac547103a197c32c86348a1715fc240850a848b22f447788ed048a23a22e6c8ed0b9a23a2393cacf14e628fc55189a111e22ac410d8a5e8e331e1c04546e1847e06cc36646d984c2073a36bc4cd1a9a02cc3ee46ad8da2373a31ac6d302c630fa0ddc175037206ec36641ad8736209201ec635007a06b2039c5ff08ae17dc00b80728d0f19cc1dc897a8cf70e0c74446638da6197c32c82bd06fe0c9c1ff8c4b016608fa08fc11f10be20ba322c24f0e390dce1b98c1a8c8323ec34341c3838620ba2ecc7730fc116de39c80250e8617dc139c62104e5109e32084ae85ab1db4213424b84960b522d7c32703521d4418485ab8cae357461f45a78496199467886770cf6261c2778a388497092c1988a350ba628c2125c5d90b9e0cc451c41658aa6)) (q (ReplayFast.packedGroup 6 0x60c2ad85290c0a06940d7804700b207a40bb8193080a02ac3338ddd0b020b740f281a71446211451441e594b6281c5268a4f090a38c20c9c933032625a20c1c059035e00440c181e484772b1c5648ab9158a28dc4138a6a83cb07a4633823b0de20cbc0f28a3e847b297c2ec835c847707a44b0886b126625a40c983910a5208ce08b805283cb0b3c14841c7846e3af465641af80b201b20cfca19147606bc50740f5808e0b9c07a86f082ff217c53240f5865e25bc4a8894910ce142c49d40739232247c48b8603124501663088673002217fc03981e100b203b431d8c6702fe011c11d80f50392067c12a8a18833f19cc2ff81e110ce0b9c0e382e7033e1ad4545856b0479072658d8a8881eb08ec0bf8047002201cc02c80ed18ce18ec07a8a371432288c51d84810afe1064257876101e6079207ac6730bfe078431d82e701ea071e0778379046609740ad8d9881eb0b9c633863b0896091407a819f8f9a1f2c3ce8779050215fc717819f0da903d655c889b11d22b1454e889f159229ac2408453138a2e4c71681d90ec237141c98397038e07242a180f50b0a0b1c37e42458c762a2c2b58a89151e08f62bf8dc5049a12ba11dc673002217fc03981e100b205fc0768c670c76296c4998a07149a296452487df0afe089c24080ef0a560fe41bc82330aae07cc16d8bf5062a30da0bfc059002201cc33985ff03c205fc1c3801101da319c34f87d3124a1bc2119c3f90a561b04290407380b20044039861101da319c119863b02fa064411e823b10ce091442888e0848b08f412a82e7008e192412287a5049609cc717887084e72aec54b857f044e32dc25b85bc84ab21bc511424b9c5e2ab2122c0470f061fec2bf82ab144628a46008a2e847b011c3248a8b1506236c50c8a79108629ea11dc0470c9218ec41981870b9a1f2c4e281ff0b3603cc3b487a682fb234c5278a4d14b22954524853f09ba126c215817d017108ce00880730c2203b462986f1070e319c0dac69f124a1f4a03ec2150c2d01ce03e80730ce617a402c81b50c22319c41980ab008e192431d827d046628ec3848a0e84670b9c0e183950cea15fc110cd370f8d070e197893a836b01f402c80730c7619cc2f48a5b126629645248a41035f17442054097928e253c1df896c80fb0e1c02c807d066233c422184df044101f6039861118cd01ce33980110bd208542c4807304d6085403185dd042a0c1202ccddd0cbe0bbc176801100b214a40e18255068a014a02ccddd05ba004403e86730bfe016404b804702ee22240558667034e288c5148a3b11961214600857f0f09069e1978193808e24a44ac866712de254445d857f107105de4318960815725a41978a36812f004405580968193246c493891708a61532055c6730bfe0164198823b06760e1c48e88b11236248c0e584e10a7e173c4fa409780221bc403ec2150e220c12023c047144619f451d40478cfe1a0454f401180220c44023807d00da025c2b08193035d025e18886730cbe19645f58011008e01f404b80c90da202ac3dd40c980da0bb413c8c67039e199c064856103261d2c31c8410819301b40e7866718ce209442e81870c9e1f9c10187891266254460088ba812f011c33981a706220bbc193817700fa004403682ed04f2011c339865f0cb22fac16b8c670eda2094333885d012e09f41458245059a16840ae8c0c812f0c4402381170bdd01f6023801106220bb432e8611039a06d463383f9032618ec03e85a704fa13bc42e407d8622196402386211005011e008831100fa01b402380970c3203240d7c74b0c76221a064c2ef0cbe14a412a811704ed025e03e806d00221dcc10d86a50cce2174164832f04060ddc5074047808e01f4036801118ce073c0648667093a1f843e1856f072a11f42cf407d808e004433983110cbe19645f5861105ae01f40d7809708c208f422541af8ae6025e17681c30c5501f602383110c22004463382d705da09cc04b852510ba199c03e8368812f0e1c6298cf0808f00441888327008e01b43b9821b10ba101416480970ba21fc204bc2030d3206ba023c31105de0c9c0bb801105da0b7432f861104e60b5c633809710ba01f4023863b04fa10e41668187100e303410186a502ba256203ec303195e01f204bc01106220bb432f80970466011a04bc0110c22092a023c52f1d5212cc18587b5008e327a025c38507c50046188804b09b207fc1818219087a01b40088157012d00463ae801089b3181c32e875a80970c4402584d903fe14242eb806d0cc6025e04b88548a131c9c26cc04b0622142440484d90615202632e86630c020ee42d9466381920ee408b8054819301b410d80c90809142617782ed0cba196432f867300c60ec4284404b86220bbc1938663060620243e2804b0a5e291a404c6630e4f086418882ef05da1a462fd88be8cc719cc1888663064e1a4402546638cba17ec33180628e230ee403146d58902298a2d5caa1157a137454640c98e4e1fc42ea80c88623377418885ab060d1366036874b01e6110c1978a19145e19a424084dd09b113065418a491432083c26046418baa08a231cc32f04a628fc51d898b045228f22d5c0f30b56110c31c832f14322254517463990ce07644a445ab8886314c19d81d905451016036881486230c1c18883a589fe06a42d587508623) (ReplayFast.packedGroup 6 0x44444800d0c761d9c35587b90e9a0594167832f156a28da0b2c92904661c142f1404d80e2061c008804d0c3a05f444481910c761f2c125879502ca0cbc5078a371432176c3c041658d561d3445d893b12c208cc229816509b621820c8c011009a061c038861d0d1a06442a98165076614a426288b68323064433386f0832322240c884870f96092c21c87950bb6073c724419192d2199c3f087c30466045c3a7417d8402151430e863b08721d9c35587e10f721d343d186270a822e441124071809a1f640be81870322013400881c108f20b3c03886a509820cbc5ce8a0f145e21f43dc845304a618ca038c58700e20bb421b41c1809a161c00885cb05660c120bec191030e013400881c108f205f20e0c04d00220804654874a832318740264187844201360c886f3032201340e0802b18ce182c0c386f10cce092c37187cc830f19cc008804d03821fd40c8829900fa05dc05586670d56061c44487210e9a07fc119832f0d4a28a471a88b28383064400881c303820b3c633832f1476283c51b86671b8a102c2298a19040228ba0e1c191002224a449d81c1117624cc4b78c6712d2199c3f0840b0f862524307823c8323314419d8190838303b402641918386199400881c1001a0cc43e587d503210706115804d01da319c0e0422b809a004424380ed0662248c490872b039f0e4460941c3809a004410086d301c203b4633833b038319941988923123224842058916809b004402686d700da07044d08a3f14be25cc2ce8acf05921b620e0c011009a1b5c036817d015b01b45228815065e190451d404d815a1bcc02680ad02fa00440e08a45065e00344198a3b0cd205c20e0c0ad009a05f416781c1065e286451d8a2f141e19a42ea8400838312c4008417d85ae2584494893311761bbc1ad81cb0fde2cf41158b66815b314419d804d0cca1f2c3ea80ad02fa0cc40c8c9230cda233a0bec00d002102b6026870d015a174c1a540ad8cca1d9c3dc8c590662247c2298916809b013437980110402151441986691a9a1b4c3ee81bd0d1a06ec11c80ad0f7a29120b8c5d509dd02b616b8929126622ec377895902ba2fcc1898c02809b00440268c67015a114462886651c3102b66a684a90fb9013600885fb0b1235343ee84a909d60f440e040118022184c0c8804d02e20044056861d044e211c125832f1432288c12a8a37090210642c085db01e636e425740ad815a32a4008417188fa00440568191009a070c0be8649195218ec3f081cf197a1a944db832f02ba05c20becca902f9070e0c880ad03d2070c13986f10cce1aac3a683190bb608ce494823d1175070e0c88011015a1874026824103d21bc433386ab0fc21d3465e81c30a6a092c31f83910465070e0e1824b04ee237c47088dd0a7e20ba13bc9b702ba2a542f18728849720544b8424183220044056861d03d2281c5268a5d149e296434084850cce16043b787f30ec1013605680110da6038430e8241009a004405686d301c21874654863b032209dc139824b0c921dc42ed89711176256442d893a84ef01340c88011015a1b4c070861d195218ec12587cb0d561e543a685150c4e1e040e142739266297c2ed8a5884970044056804d195218ec0c88438847b19344ac42278c7625c4494893312a225244b4858105ce0b7a0e7c96112a222ec1138958832701ac1ed41218cf20b92056c0110c2602b40088193044204843a588470e9608f42ed81cf0d4a094c3ec832f10f909161308c3a847b1d2c52282cb0c5e1ee43a285a4844f14fc1db41c38386283a110c61d00d9064e008868b0326069e27f875083271a2c369861d18d601b416b81bb034e086c3528a4505960cbc2808a07032628a210dc9a114be23c45678ab104c205741648c06815b02b4309801083cb16042ed8203095d02b623e80ac82a3161c1dc888c815b013409081910022045c0a881e5039e199c3f087c30632176c06f80ad0ade0b3c20041e5822e119c35b8be882a3045c06f821a809b0044369852f0c4613dc08b869d082612d40a881db0099069e16b88fd12e224cc45d86ef12b2064e130815d180d0646090806c8307256c22c894c8243187400840f5927625644b489710e62252202cc5810b06258a023ce3f0f520d72008c18300b2004403681930da2011c07a8a191446281c51788cb04aa04840778628824301b450c8a23090209540908a0f065a28da07ac01100b2060c0c986d1008e079403680f501de20cc0bb82210322069c33488d3149a13744084221802201640c181930da2011c0f2802b01eb01b409080f514b6293452e8a5914aa2924520848109ba174438f41e580da0692023c06d008e038439788330c9219a40d78405024202ac1978a3b140e232c5078a290ba2057419e8780835f01b44b8896f125224cc45d89590b060b9c0ae864b0e9a178a0c9c05900da060c0088193034a06bc31d8c670ece1ee41978a3f059e18ba0d7c06d034a00ac1978a19145e232c51f8a0f04aa0aa20d2c04712e225bc494893312a225242c182e7090219a43b041938306016400886d301c2064c19383a5060d064e0368047106619243348193080a08842c181a51446281c4658a0f063628a20d2c583034a0b9c0f287a70baa06ba0f2c2270b061b7a0d7c7470631069611e8a5a832701b44b8896f12520d0449941838022)))) (q (q (ReplayFast.packedGroup 6 0x22ec49d86ef00ea2f2a00bc53f0171004616b824710a9003600680170e06004401d810f00a601cc6f282b1041a084c329802480a70034008803b002e14b40568053021e377c6ad808d010a0f2c06d403b801a005c3818011007602240b3810f1bca0ac41068213004a0fd40d6403b801a00ec00b8703015a07fc029806d0eda199c633841080a7003408d8016808b32542cb403b802e003400886730e6e0de40e680c902323a8c04080450be1005e00b8011001a207c01d8a7f09e23aca01dc011001a005c2a9881d091e1a3408784b90a5a19cc0568c950aaa135c0ea8120802f003400886730076014c0328073002e0294035868b010608341098497004a1a8c1e3874881070034008852d0076014c0328017014a01ac0878305011a0f1c1e581a10106036e31284c6815b214c006406b80da01ac31d8128814b003408780110a5a19cc36981d70c6a359414f8304802f005c01d4065801a1bd401d4053801a10bc008403b82c600ec056805300ca184c036806b0c7603fc3c3406b90ce03f4499406580da18ec3c380a5044d014e0b1803b015a0044006852d10960474029867300c9019e16b897110ce23f449986ef0489014e08e827905ae01b411b81a500a6019c522881504b209241308c2c80cf01b40264065832601ac2b3403b801a02b40ab803b0c3a043c42988c900ca10fc0338d5a8077055c0568673001a004429686ad02c6187426d82d7021e036c4298ebd0076356a06dcc6701b6112a0b1c00d021e00440eb86350afa359463e830482af003406480108243188430f411d85da17aa07ec929127625a44a8894912e20b9c1ca84f2802f0034008852d0ce617fc73883290046008400b86c10ead036e0908cf080a7297c52d898d0baa014a064c6730bf6162434d8e7107fa125435d82bc815725c42ed8ace812f2ac42ed895880fb252454485db151d011e50c8a8f1516011c54640718dfe1d9c334863d151a083c2f2405394be296c1148a5c8067259c04b89388023003400886d10e06014c019844700fa01b4309863b025218ec4b78929126625244ac89690afe19fc1738ce280670044309800d00fa01b4008870300a605ec06480ab00e218ec17d803281570034055801081930034456801080fb18440084053801a1bd40088601001a1c0c339887b0c220b8c309806d109614dc038817b05f61d4c02980338fc21f0c40a859f0ade00cc5228e7f04c2061c51d4033949e120c01940538cd229ec5308a8d041e0fc45b04033902a1f8465e87cb0ef2296c503898d0066160c164830e8023003408780110a72014c152807380420ca2029c011001a01f403989bf0c76036c3c387e10f86014c052c0a514be28fc17386ec814b20540f28a4480a724a449988fd1cfe25c2008c00d00221a2c03e80a500e6014c064861d0de61bc440a88530bb61dda064c63b12e624ec4a4896112d20e543d8861d06a9014e0648073001a0044345807d014a043c66185370c3a014c1c880fd023a297c51f8ab115922b3c55182e70cce160441d411d823a199c55c8aab14d62a742208ac6823b0b3c37885db0c7e37145388453157903f64b9893b12c225644a8844112e10326039807d002202b431d87cd0f56036c3f087c30ade1ccc19780c881b7187400840c9925224cc47e8e7f0c3a25c2056c11d0019029608786730da614cc0eb8d65032e058c1778309053e06c203ec0110fb2003437a800d0022161c0878ddf10a60bbc10c808d04f616b435b80a4809b1bcc03e832f059e283c517804d143101f649d894912c21bbc026c669080100ce3348a55149e29742418c750ac600ca008c073001a01340088539021e157c31d86f31bbe0bbc06482a5015a01f2008c00d009a01cc01586f310a600440ff80ad10a9013606d8c6700e6003407e863b009a04a637880ff865e067a026c63b009a25a207ec0fd18ce043c29b8053072204a407f832f0de21cac51d4129959a171456440ff92de1cac4b440fd98ce043c16b811d0c761bc442981c71ab6013401dc03b048d036e0068853021e036c6ef82ef00e61c9410c82ed0de61a44056807080e70034087806d00e60c1c064c10f0a720bbc152880a80e701b430e80fd001a03fc06486f106760cc403940c99986319c19d83310252032448e40ff80da00342fd8ddf10a60bb41778219117d03f6036800d021e19cc299887b03ae17a428881970bfe0c32055c6eb023901f64b78929126625244ac81af12e101364b7893b08162522008c07d039a1a6a006c0110d1a0134368800d0aa61844366823f037205f2006c04d0c260032048c06d0e7d0036026801101fa059403686d10d1a05dc048800d106619a407f840509e2055c055819111be234c47688cb035f120c1a041918cd206ec41a832f147628a42e881cb0906057431b863f076e127c29e86e117f903fe334806d12de24a44ac867f090606ba048c04d002203f40b2806d0c32100c07f88330a7619a42ad874b00da29142028239012209841978a3b141e061e4158a2881ff004427481171afe0fcc24381650ce603fc210850f073a1fac249802503e2285a07fc0ff0b521a1a0bec1bd1832130a0b2c61100990246036898d1266234c1648090808f0fc4023407192de24a44998971129225641aa88fd0cfe160c33484830865013602681870de50136026818700e2) (q (ReplayFast.packedGroup 6 0x45c3aa867301da0b5c02285af007a07fc108824710ce0134008802d009f0dcc623404d8bf616da022c00d0d1e0ba41918033027a04fc08981170eaa19cc01e82110086147c1f440438b5219ea01ecd51001900ee3398cfc8067331c006c00d05d6377c015c02b0d1a00341758673007a00cc24785531b5e0f641c4809280670034175803b007a00cc015868d001a0bac33981f304da09a4132805301a2045c081807300da082441486bd1cc20e241c1858b07b2289c2ac81e706a61b1464e81ff05260a3c14a86b90a7610a423980cf18ce091c02c403d80561a3400682eb0ce600f41ab8043091e05bc029821f1939010e00682eb007600f6015868d001a0bac3398c9d1b5e010c0f682091d46198410f858911c500ce015868d001a0bac3398d4d0a960d9401980d109da1d4402287a1007a0d5a022ca8101d2134a01ec54b1a9a1a341368269007a11341c484cd0b7e201201ec0dd099d00ce019802b0a4e1782019c00d05d600cc01dc0f11b5d00ce006802b1a9a0d94175854b069a06040288414805700341758673005600cc182875f02d214b442c835703de066c37b849702f213f435086c50bea0b0c1c6832a806700ac00682eb0ce600f4041820d0426125c01d852b01de00cc414802114a61b143594033807a00ac01d8033001a020c03280ef0c16084c106849702da0bac339804d06c61afc22e86a700890136359839b094d00ee01e803b001a00ac0b6804d05a61c72026c03d001a00ec30286d1005605b430d8464807700346d780f300ca00cc01d808303fe02b401e82130056083424b82eb0ce601340818828809b01b40268c6704761dbc045403b801a00f404182130056083424b80a103fe00cc036806505d619cc369854703c2149c07784d10a3a0a5414d802507f60d442ef8bd709b62124035803a807b00cc036806500560034339803d0a5602146a0808303fe013c37884431b5e03cc04088150ede02442ed86b503b1013e295816d0da6151c0468363009e15f40a48570811b363404e4085807a0194006802b05d632740618489000e3a8c1a886bf0d923214283841f022e3a4201ec065006601b4015800d05d6020c0ff8ca302b602b431d803d1b5e03cc35286f110ea2a0c532842315790136433803a807b05b433981e1097a183201dc971127625a44a489510fd22c52019c065005600341758673006609b444285ff06a205bc060803b0426021201dc03d1b6100ce032802b001a19cc01980c1011a0272019c065014a17e4056803b00661874633804c8067187400680830142019405285f9015a0b5c0ff802b02da00cc1238069024100ee03280ad0c7602942fc82d7001a00ac0b68083036204e418b80a10c3a319c058803b0e162fdc6198313033e1bc2058c00d014a00ac03285f90c3a02b404180a105ae07fc6d78033048e051c0a581a8806700cc37884430546137c60b40ad99820032052c00d0056019404181b1028a021600682eb0ce632fc39c83510bee1b1c28d40658056003417586730106085410c8065194605bc3e280850a56181c1fa83a3017a1ae2042c673001a0bac015808303c6086410a8065194605bc2f686610f8a01b405081ff014a1adc30082d7010a21cc6c683510d9214741fd85df00d2091a052c0650106085410c800d05d615dc01540858a52045c523406b848e052c6d7406581060034015867305d6078c2c486610a9e014c08180d8805700ac0878052808f24ec4a4897312c2019443386691c5900ae029800d008e00ac36882eb01e201ac64e828f09f102064a4895110ce0762039c10302260092015c00d05d6014c07880470ce600ac039868b00d6187417b82650106020408187c900821d0c214808505821172039c02b001a0bac02980f103e60974023867318ce01ac30582f704da34d40368c9d03fe02041478059048e02940a580730485029629a811f074e0f82035c02b001a0bac02980f1011a1c54035408d888a0032015c00d00a6011c01582eb01e232740f6862d04e90216358860b0d8624441a98d61085a01040b5845c80e716ac03981c880b325c402c84af12d101964ac89510a7e2582023c673001a0bac023868b00ca014c04282f7011a0eec07881f30106163c3e4408d85d619cc05f810a810b19cc30482150b0e07a441e87fe80e71e5c7104065808e0034175805301e20194396808280cb00340328c9c80d70bac035841a80cb003434582eb0ce6161c10886610c3a106c0588a80808f0034175867300ca0344029811702060bdc01280470ab614ec447807301e2099423a84ff03a6079c1a986cb030215e405b814707860f92039c3bb08ea13fc0e981e70d8e0d4a023c053022e019400682eb01e209b4036864905ee0344081802504ca0974079808518ce01cc023808d0476022c42b820b080e05fc38c408b8b56022c567408d81660d9404684ff08c60f8c1f683c300d202da046c365022e0bac33983bb06fa13fc23186c907d6051c2bc4085873e07e2039cc6701e90196029800d05d603c4032871504e90196308806480d702c40b94065801a0bac02980f1022e0974032806b010607fc0394083993a0032039c70b148a0cbc3be8a18808f29ec0238a6080d723f44a488bb12761bbc334859280cb0bac0788113020601b41388c9d0e1e1f8c75140539b5e003201dc2d711fa) (ReplayFast.packedGroup 6 0xa9c18e81b30f9d029e0048599013a00ac2748026814b007434b843b11fe1384050c00919e101163aa8024802300441cc834f1c9100462ff8537022220fc2178099075e0e7432d848d0f66011400840918d1e0242043c08707560f7a013c1330046063c01387e519aa03ea000c4f10266181400087130c36186401c80b7083a031403482a702aa3afc756408b801223fc33c808a81271a5c0048093000e027634b804d08761244017409391261a5c0ff800911fe10ec2708c1481231bec0d187ac800714dc0888002811b0d84342408b809233c2042c53303ae347a040c0890bfa14e41588763005237940cc826704d6035407182d91c4e397421840738f96144c25740498b820ce42a840458bfe011443482930bee11244f540238046012202fc667040e318a02bc61108b500ae02b8d51001a1a5c01586f080af00ac0068342807b19e4080402b807a3544015405180ae393201ec5bb00563544028803d00be01cc27088fe80e71a5c21d405f805600240288337007a017c22c88fe80bf11544eb403d86760cdc028802b00be00f42dc405f8056002402f802f007b185401e405180560204410805109ee14bc34b8665066e0cec347807311fe242406984850a7a31d41cc80838d1e0b44053807e810300ac6a880090d2e00bc1ca805f0c7e011c1cc803903b601fe127812080f70e54252405180a2139203bc671091212ac07b40738ce21224066850c80571fdc34b802a80e315fc3ca879b0d9e378a02fc39500bd01be2ca833e80831644020406d89161a0a035c0e501cd01460968518809b16ec5c5404581961b9c1ff403d8ce2121c34a81330a32108403783c50fc900b623b80690db900360068881001a00cc016884d1a220e4435b86f900d90036006804d007a01142d8403d875a003601e806b001a00cc33780470d2a04cc02185b0807b00cc0358647005a1a5c332805108761d9c3dc833b066e00f2028c033005a0134288805080d701dc0358609001a00cc1cf83b100e200d4039804680ef0ec41cf806b0c120e440068033005a01c401780350fca03ec00e88ff109e1a7a039c7e501f501c63048a43175e19543f181270ea901ae1c88033005a01ac036c697005e11c421d406b80d6013429980330bc2011a035c06d009a14cc75d817b005a075c27f86d318d601aa036cebb11860032035c57b07ba10946158c4517aa0a0c4114035806a049a033c4e909cd019647f84e10875013606b804c809f1a3c1788361102e2f72026c033005a013402740538d1e0d84391876a809b3aec006804d00ca0534278805280cb1e2c5d7861b0e26186426a8059120e1f3c2b2813680bf19943b387d30f5e1a7a02ccbaf13b9014e3048133056a14ec1e483d300a616cc32e858d1912049c36289e480a718241cf83b108ae1f9467a89e506ce07ea028c01d19e101360268033005a013e00e804719e1013675d8033001a00b434b866509e204cc15a8989080601340a680390fce07141288793087600bc238810d09c601fc2dd404d94862ebc026401d8cf219dc00e404d8cba2772023c02f09be23fa022c65b0212307a021c65b0995010617981fc807b240c0d58912806b382411680c680671a5c003402d9d7600b2006cebb00d9001e0068ccd000d004613581d0800f0034347800706c21dd464e8daf07a61dac342816f03d6044c0278e08800f001c309800d0082001c309800d000e186c17480350d1e186401e8e05063e004405b8891006301a421a4011800e00f4006868f05d2186c70280450645001e0068011000e368c1e686cb1371001e008800d007a00c40038cc7041a084c081804e800f00f4008800d000e08bc01988c906f500ce01e8007001a0044117803105d219cc10c8566800f00343478011007a00c400382d7026207fc174831f141618746508043006604fc09e824710ce019c0168cf1084e060a021c00d05d2004401e803103c609ba01dc70b0ddd001e08b800702a20152018c03d0022003434782e90ce600ec66381170206011c018805f00a60fa40068011007a00ec023867305d21a3c1098cc7022e040c02f803100a2014c26d80f3042a07d423f804d0085014e339807680a319cc00682e90d1e004401e803b198e045c081804700be00c410a86d301c213fc1dd83e8808f003466381030426083434782e90ce61a8c3838072808718ec02184db10ce1ad41f2845110c9010e31d841900861f8446d8a49197a1eda021c41900b100ee00682e9006a05d401e80110d1e19cc16b805300f608c4018803301e6045c08181131a4600ec30e8051008611fc64586af0d6e181c1c486230f1a1574366835900ca0024023821b0e1601c43dc83e708a218c2032c0eb09b61064032805911b6072c541406585ae0164023821b02c2264a02cccf10cf21cea029c03d0022003434782e90ce600cc08b81130076322c1c0838b07120e3a01dc2e904de00ea028c587008616b2027c49703e9013620c800900f90046006801100832e5c6a84011801a1a3c1748673002200f466a81eb0062381438080b50256010441b83e9008b04fc1834011801a1a3c17486730eaa0c8c0198113027e04f40088c67007a0114106851f101d0116006868f05d20c8c09d813d027e044c08b82d7119200ec1238c8b007e219c0274011801a1a3c1748323006604ec09e813f0226))) (q (q (ReplayFast.packedGroup 6 0x43338599066a006c3c580171266186c30887130c320b841cc80b7029e009a00dce6f0a9210ec000866700360074178871b06c20d4c0c5815b13a1007600d8e6f00020074308802901221bac026894910ce0e540204029873224cc1708667004f0ae41308e0306da017a00ec93308761524333859918ce007403e886709021f2c0ec832d0ef203cc02680271cea182c04485391bca0e440e28a510861009e2cc8c670cce1a2415c803b18c6098430e80aa803b26fc2178099009a062c30e847f0a7e31d41cc401b9cde152421d801b003a39bc21d85490002006c1b082f10992199c2cc8c6706a60f4c0ad807710ea03e403e401b800239bc264893305c2006c3088613073225bc33e8e2f09021214192894903160fbc27d8346803739bc00086670b32319c3e587e70ef21e24600809700ee227403e40179026319a001ce6f0002000c00b801b003a009c37586fb13aa0f5c3098060804f0004737801b0006005c48a86050876199c462861103960e643b787cb03fe09343f783590c2627f405989df0cfa01c200dc0171cde000c000801d00361bac37d804d00e6096a00ec61300a5006e7378003002e18441cc861b0d1e181400d87130c3210743b7805503fe19c4243805b0541006e73780030c220e6421d80010992199c2a4801b03161dbc31f87670d56015417f83910f1e1c84244852917c6136c0c2401b8cce14fc2428335076e24ca00bce6f0006000400b891512fa080c3b78056802f000c73780010d121dbc008c6110731000e737800100061ff41488a028007020400d8011066a000c73780010876252438d87750f1625640ad80170a91000e0018e6f0002014c013871b00561dac1cc823104ba1dbc16c881903fe08140148224802339bc21d801b0102000400e82af00a20cd4492878f1292004464c8087093e0e441ca81c50e6a0132028c2af03fe08144a4808700a20ac41ca804c803b020400d8e6f000210ec00e8cc30a92044429b82af0cce07fc102808b085e2562045c7e70f1214fc67c815b032e0714158856d08a60132043c667129224cc3b386ab00a21ee43a08391072a24ec22783011bc9006e0408e6f0002199c21d84c90036015401387750732056c3b782ff10e90156737843b0002132433380870d561f2c10282ff0e421de44a489331bc222cc2a4829d12b1006e737843b00020abc00d805300ee0f4a00dc0011cde132419a86670d561c843b3878f1cde0004499801b12b2022c07982ff105a0152045c4890a5219c43338875030a056c26d852317c636f415b837f072204143f2872b012a25ba00dc6670fce1e24355872102ba22cc67c82ff0a9213a400d40878022096c19a80f91175020673780010b3208740408a03122a25f4165820305ae309a040ce6f0002166410e868905ae00ec613401b80363262039c39500a101be17a8bc880cb1fa403d40618cce168c4fe80518cce32643e582ff0f2a1de40af40418cce098c17f83f6806727bc3f689d480571a3c046402785e20d846cb401d869e326200dc8310023199c0394001802200042cc801b050a063200dc027003614c42f08010803716640008011003a00bc34b843b0056138c3338337067622bc0e5801b1c561f04011402b8d2e10ec2cc80010022007401784e30266002433384f11312006c74e87e70046190c3bd81df079a128c15f89b901e6200425f40278b320004008801d0012087404e8511005500766a2848709d2330c33881330d2a00ac0c78cfc802300cc00888ff008e002433c81b48023000400e801100121a5c47f867909f6037c1d3806d004e10fc030814719e2138421d83330d5e0502013c01109f607dc32b83a105e6037c08a80010b32087429a822f0082282c18f82bb025e1174013403d815211b41e7401d937e0046019801100121a5c47f804d007a00ba008c01100020074015852f09ee103c04082f3014d007629781d70222027c20640119126004434b80010012166403b821d0056044429b883f013210ec47f8391075e1b6c32f848d0f6619e42708223011e08bc037839880231a5c004801103fe00ac41f843b11fe008c1c884e100a1004627d80090d2e00440328c2a802300042cc821c800300cc00888130001004600880010f220072013c3a707820fb411780a4803b004447f800100121a5c026803d110600ba008c00911fe19e434b843b09c21a7c3e8877f00020044045853509f607dc237847f076a08bc25083bd1765004600488ff0cf21a5c21d84e10d3e1f4c3cc809d0126004401540018b32000400e84ed004e14443ac802a803b000400e85c705a6191200ec8ff000200740eb80870da60cca043c00109fe002434b804d007a00bc088842f00a606da011c3370676243a00ec01d0002008c01a80470141012e0258d2c806b021c30584ff074e01b404080ad045a381401a402389fe23fc00486970b320134015803d004600bc297840f07821f94053c1eb014d02b614b84f511ea10fa053c68f05a20d9c18f40a586d623d425a40818a5e0f02000c009014a0004661809d0162000400480a5198602742cc808109e2009a040c60b01021d8c0598035069203ea000c0a50b32029c00080ac8167228418e82f3024d02c630587130c36186436882c5017500066a28000815b02940538d450b32182c2788039004e20340ee87bf006a) (ReplayFast.packedGroup 5 0x93c00886130c36186405b847b09fe00c200bc399009a08941f8833513d10046002824f002e0b5c00886250c4602dc17c84ff00350046002801704be00ec44c801105ae1b4c007804d00ea13fc0ca802d00fe0e640278c6b177626a41308568802f0014000825f0b8500160028e6f00020d0c00a843b004e23fa00ac4f1002a0ab400640059cde000400285c309e20ab400b827f112e016200bce6f000a00042e180170cd60054026843b007600ac2e4401587521f64303866f0d2a04cc2788043055a16ca002ce6f000210ec00885c3002a09fc0df866b04b600a4026803511321f9c355877b0e7a00f448a89df006639d416483910c8e14140ff8399000a0a1c4de403d8fce1dec300854909ba0bf422f867d04de0cd44b740358002170c0df825b0cd610ec03a87e70d561dec39e8035122a277c0198e7505920e4414681ff0c8d00d644e8548805319bc23587d90752229c1b7805d13f6196c32a85ed0a06028a00ace6f0b9200ec21d80290cd60054026802b88a6383200ac25b0cd600442e4803b0002170c21d87d9075200ac01a80010b86181c008854909ba00540c5871b007a0e6435581d90e7a0bfc1438568807b181c2c4806307f2095a00ac4dd0a7e0052015c7d904b619ac00885c9087600ac01ac91502e227f2015c8990a9203e444a40299cde004416b803b0002170c1d688e509f600a444c804d032a01d457e837506ed00a627d83ad0c0e194406f87d900da340427d8535095a029442084a1007a31bc16a40278012116200ec33706e1005e03384e90559005624182890fae31cc1c8801480230ae44be40039cde001a000ce6f000e000c12784ff000211d4456819d0c32186c05b81db00d2184c01c8434800339bc00080110cce16643548a030ffa3852008c00309fe00fc3698e6f0002062c00881d70a6614444568085066615d437c80830a921144026853d0732013c24281250dd2026c28b401180061b4c1278011002e11d430c886c802f00440008e6f0006132427f803f0316199c2cc801704b603e4241801d18ce1be429887cb009a1de403d401d800239bc00184c90022005c12d80f909fe00fc0c5801d0a6201cc026401d8906000c27f868f1cde1be42f0808301a60e6429e85e710ae01341c884690095005e0008e6f000613fc01f818b0d1e14bc10086f90106034c2a48035073214f4242804d0b0221da008c0011cde000c26484ff007e062c2cc821d0d12005c0ce810704b6013407c848300ca004200bc4ff049e00ec16b80170c46189437c80b70a62006e0ed802d00d232bc0ac401798ce309a001ce6f00021664001801712ba1aa200bc0031cde)) (q (ReplayFast.packedGroup 4 0x182400485b50b5a085c007400987620e7c00487e2801b182446685b48017002c309800d000a00640108013015e006a005c005001a02bc002800d0c1219bc00a86930b0e2aa443c87d91c8610ec00b866b009a204c468800b025620f43fc81c51725002e21d8049001626c200ac00d000a007448086090b5a162c00a401d873e0ec400dc68f0021005e00e85c880231f94008400f8cde196c2c5800e802b18242d685b50caa085c0224011804a04ac3aa89d90641003e34a87e511520092004c135001217cc11a400d80020d0c55480010b85002634a806e800b00040088005002a0d0a002c005001222b400080110686003c00689fb0fb60014004866f0d1e093c30d8619033a02dc1af847b03b615f424c879f0811002600888ff0cf200041a18009000a13fc00780170a6623940eb802f008e1204372869f01e61f440ac81530efe00dc0918079177a12ea00bc00100220d0c007800d0b76001427f82d711fe19e400486970cca0c5c016803f00fe005c1cc8cf10fc20fc402387a31c7e14bc37c8022801f00140088001068611a400786d30109005e19b81888023001434781a7000a097c5cf80110e2e096c00d85330bc226c4240866b0d1e13fc04180d3002e1d9200dc005082e004600280110402152c6a68143089a21fc01c4011800a) (ReplayFast.packedGroup 2 0x39bc000800710350006001800b09fe0014000825f001e0044004800c802318243498e431a22161c05783b107aa2344095806b02a90036005825f09fe000400780050d1e00fc006866f075a0ec41cf87e50022007c2c6867a801f0d0c2e14009815e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26147 : (runProg 6 (evenMask 217) (s26147,get4 s26147 0) p26147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h61 h64 h69 h76 h84 h94 h96 h100 h116 h119 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26147 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4114,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z875,Z5413,Z875,Z875⟩,⟨(R Z1920 u69 69),Z7314,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u126 Z2809 126)⟩,⟨⟨Z289,Z4614,Z289,Z289⟩,⟨Z1079,Z5771,Z1079,Z1079⟩,(R u57 Z2086 57),(R u57 Z3034 57)⟩,⟨⟨(R u76 Z467 76),(R Z5074 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1313 u30 30),Z6070,(R Z1313 u30 30),(R Z1313 u30 30)⟩,(R u76 Z2287 76),Z3413⟩,⟨⟨Z657,Z5213,Z657,Z657⟩,⟨(R u65 Z1694 65),(R Z6694 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2512 57),Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4235,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z914 u84 84),Z5478,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1957,Z7506,Z1957,Z1957⟩,(R u127 (R u119 Z2866 119) 127)⟩,⟨⟨(R u7 Z317 7),Z4695,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1124 u94 94),Z5812,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R Z2157 u46 46),Z3103⟩,⟨⟨Z491,(R Z5096 u84 84),Z491,Z491⟩,⟨(R Z1390 u92 92),Z6154,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R Z2345 u125 125),Z3458⟩,⟨⟨(R u7 Z707 7),Z5310,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,Z6919,Z1743,Z1743⟩,(R Z2582 u54 54),Z3783⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4295,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z974,Z5540,Z974,Z974⟩,⟨(R u71 Z2012 71),Z7675,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z343 7),Z4946,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5853,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,Z2219,(R u127 (R u119 Z3245 119) 127)⟩,⟨⟨(R u76 Z577 76),(R Z5151 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1464,Z6322,Z1464,Z1464⟩,Z2405,Z3570⟩,⟨⟨(R u71 Z751 71),Z5364,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1788 u36 36),Z6977,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u119 Z2652 119),Z3832⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4535,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1032,Z5715,Z1032,Z1032⟩,Z2059,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u65 Z415 65),Z5040,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z5994,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2248,Z3326⟩,⟨⟨Z621,(R Z5176 u84 84),Z621,Z621⟩,⟨(R u127 Z1592 127),Z6469,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2459,Z3649⟩,⟨⟨(R u1 Z814 1),Z5390,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1862 100),Z7077,(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2719,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4150 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z885,Z5457,Z885,Z885⟩,⟨Z1924,Z7336,Z1924,Z1924⟩,(R u126 Z2816 126)⟩,⟨⟨Z293,Z4639,Z293,Z293⟩,⟨(R (R Z1100 u30 30) u54 54),Z5777,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u121 Z2115 121),(R u121 Z3048 121)⟩,⟨⟨Z473,(R Z5080 u84 84),Z473,Z473⟩,⟨(R Z1339 u94 94),Z6090,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R (R Z2316 u46 46) u61 61),Z3424⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5218,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z6767,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2538 121),Z3739⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4258,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z938,Z5486,Z938,Z938⟩,⟨Z1972,Z7533,Z1972,Z1972⟩,Z2878⟩,⟨⟨(R u71 Z322 71),Z4711,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z5824,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2171,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u76 Z520 76),(R Z5100 u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6186,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R u126 Z2380 126),Z3489⟩,⟨⟨(R u7 Z720 7),Z5319,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1750 100),Z6933,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2596,Z3789⟩⟩,⟨⟨⟨Z88,Z4306,Z88,Z88⟩,⟨(R u28 Z979 28),Z5549,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z7809,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z364 71),Z4962,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u32 Z1193 32),Z5860,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2228,(R u127 Z3256 127)⟩,⟨⟨(R u76 Z585 76),(R Z5155 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1484,(R Z6342 u116 116),Z1484,Z1484⟩,Z2432,Z3594⟩,⟨⟨Z773,Z5373,Z773,Z773⟩,⟨(R u100 Z1796 100),Z6986,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2659,Z3839⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4562,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1054,Z5740,Z1054,Z1054⟩,(R u100 Z2067 100),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z424 65),Z5045,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),Z6014,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u76 Z2272 76),Z3351⟩,⟨⟨Z635,(R Z5181 u84 84),Z635,Z635⟩,⟨(R u127 Z1598 127),Z6514,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R (R Z2475 u46 46) u64 64),Z3674⟩,⟨⟨(R u1 Z823 1),Z5395,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u100 Z1868 100) u116 116),Z7088,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R (R Z2744 u54 54) u61 61),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4171 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z899,Z5464,Z899,Z899⟩,⟨Z1937,Z7417,Z1937,Z1937⟩,(R u127 (R u119 Z2853 119) 127)⟩,⟨⟨(R Z297 u69 69),Z4659,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1105,Z5794,Z1105,Z1105⟩,(R u121 Z2123 121),(R u121 Z3058 121)⟩,⟨⟨(R u76 Z479 76),(R Z5084 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1348 28),Z6118,(R u28 Z1348 28),(R u28 Z1348 28)⟩,(R Z2321 u61 61),Z3441⟩,⟨⟨Z683,Z5274,Z683,Z683⟩,⟨Z1712,Z6823,Z1712,Z1712⟩,(R u121 Z2548 121),Z3760⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4278,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z961,Z5494,Z961,Z961⟩,⟨Z1976,Z7582,Z1976,Z1976⟩,(R (R (R Z2902 u54 54) u55 55) u64 64)⟩,⟨⟨(R u71 Z330 71),(R Z4906 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),Z5835,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2186,(R u126 Z3202 126)⟩,⟨⟨(R u76 Z526 76),(R Z5112 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6246,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R u126 Z2388 126),Z3517⟩,⟨⟨(R u71 Z736 71),Z5323,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1754 100),Z6947,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2610 u116 116),Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4351,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z984 28),Z5566,(R u28 Z984 28),(R u28 Z984 28)⟩,Z2030,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z368 71),Z4975,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1212,Z5954,Z1212,Z1212⟩,Z2237,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u76 Z594 76),(R Z5163 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6370,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u127 Z2437 127),Z3614⟩,⟨⟨Z788,Z5378,Z788,Z788⟩,⟨(R u100 Z1845 100),Z7023,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2670,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4574,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1067,Z5748,Z1067,Z1067⟩,Z2071,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z436,Z5054,Z436,Z436⟩,⟨(R u121 Z1274 121),Z6034,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u100 (R u76 Z2277 76) 100),Z3357⟩,⟨⟨(R Z646 u69 69),(R Z5188 u84 84),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u32 Z1614 32),Z6618,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2501,Z3691⟩,⟨⟨(R u65 Z847 65),Z5403,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,Z7164,Z1879,Z1879⟩,(R u119 Z2758 119),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4215,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z910,Z5471,Z910,Z910⟩,⟨(R (R Z1950 u46 46) u54 54),Z7465,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u127 (R u119 Z2859 119) 127)⟩,⟨⟨(R u7 Z308 7),Z4683,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1114,Z5803,Z1114,Z1114⟩,Z2131,Z3079⟩,⟨⟨Z483,(R Z5092 u84 84),Z483,Z483⟩,⟨Z1360,Z6138,Z1360,Z1360⟩,Z2336,Z3451⟩,⟨⟨(R Z702 u94 94),Z5296,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1732,Z6888,Z1732,Z1732⟩,Z2560,Z3776⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4286,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z968 u84 84),Z5500,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1986 7),(R Z7628 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z2930 u116 116)⟩,⟨⟨(R u7 Z335 7),(R Z4918 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),Z5841,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2207,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨Z545,(R Z5145 u84 84),Z545,Z545⟩,⟨(R u28 Z1409 28),Z6294,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R u126 Z2394 126),Z3531⟩,⟨⟨(R u71 Z745 71),Z5334,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1758,Z6965,Z1758,Z1758⟩,Z2623,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4403,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z988 28),Z5575,(R u28 Z988 28),(R u28 Z988 28)⟩,(R Z2053 u36 36),(R u121 Z2957 121)⟩,⟨⟨Z387,Z5017,Z387,Z387⟩,⟨(R (R Z1233 u84 84) u96 96),Z5970,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,Z2241,(R u126 Z3304 126)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5170 u84 84),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1553,Z6386,Z1553,Z1553⟩,(R u127 Z2444 127),Z3619⟩,⟨⟨Z799,Z5384,Z799,Z799⟩,⟨(R u100 Z1853 100),Z7061,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2677,Z3862⟩⟩,⟨⟨⟨Z270,Z4594,Z270,Z270⟩,⟨(R Z1074 u69 69),Z5759,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u100 Z2075 100),(R u57 Z3021 57)⟩,⟨⟨Z459,(R Z5067 u84 84),Z459,Z459⟩,⟨(R u121 Z1280 121),Z6050,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u100 Z2282 100),Z3375⟩,⟨⟨(R Z651 u69 69),Z5199,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u1 Z1663 1),Z6674,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2505,Z3710⟩,⟨⟨(R u65 Z854 65),Z5408,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1905,Z7294,Z1905,Z1905⟩,(R u126 Z2800 126),Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4123 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z877,Z5415,Z877,Z877⟩,⟨(R Z1921 u69 69),Z7321,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u126 Z2812 126)⟩,⟨⟨Z290,Z4623,Z290,Z290⟩,⟨Z1082,Z5772,Z1082,Z1082⟩,(R u57 Z2089 57),(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u76 Z469 76),(R Z5077 u84 84),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1322,Z6078,Z1322,Z1322⟩,(R u100 (R u76 Z2288 76) 100),Z3415⟩,⟨⟨Z663,Z5215,Z663,Z663⟩,⟨(R u65 Z1695 65),(R Z6702 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2518 57),Z3735⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4239,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z915,Z5479,Z915,Z915⟩,⟨Z1959,(R Z7510 u116 116),Z1959,Z1959⟩,(R u127 (R u119 Z2868 119) 127)⟩,⟨⟨(R u71 Z319 71),Z4699,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1126 u94 94),Z5814,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R Z2159 u46 46),(R Z3118 u116 116)⟩,⟨⟨Z493,(R Z5097 u84 84),Z493,Z493⟩,⟨(R Z1391 u92 92),Z6158,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R Z2346 u125 125),Z3471⟩,⟨⟨(R u7 Z710 7),Z5316,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1744,Z6920,Z1744,Z1744⟩,(R Z2585 u54 54),Z3784⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4298,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z975 28),Z5544,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z7676 u116 116),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z361 71),Z4948,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5854,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,Z2220,(R u127 (R u119 Z3246 119) 127)⟩,⟨⟨(R u76 Z579 76),(R Z5152 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6330,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2406,Z3589⟩,⟨⟨Z754,Z5366,Z754,Z754⟩,⟨(R u100 Z1792 100),Z6978,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2655,Z3833⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4539,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1046,Z5723,Z1046,Z1046⟩,(R u100 Z2061 100),Z2965⟩,⟨⟨(R u65 Z418 65),Z5042,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),Z5998,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2254,Z3335⟩,⟨⟨Z629,(R Z5178 u84 84),Z629,Z629⟩,⟨(R u127 Z1594 127),Z6474,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2461,Z3651⟩,⟨⟨(R u1 Z817 1),Z5391,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u100 Z1865 100) u116 116),Z7079,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,(R (R (R Z2740 u54 54) u55 55) u61 61),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4154 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z887,Z5458,Z887,Z887⟩,⟨Z1925,Z7337,Z1925,Z1925⟩,(R u126 Z2818 126)⟩,⟨⟨(R Z294 u69 69),Z4642,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5781,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u121 Z2117 121),(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z476,(R Z5081 u84 84),Z476,Z476⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z6094 u116 116),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R (R Z2318 u46 46) u61 61),Z3425⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5220,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z6800,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2541 121),Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4271,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z940,Z5488,Z940,Z940⟩,⟨Z1973,(R Z7562 u116 116),Z1973,Z1973⟩,Z2897⟩,⟨⟨(R u71 Z327 71),Z4714,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),Z5826,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2180,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u76 Z522 76),(R Z5105 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1396 28),Z6214,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u126 Z2382 126),Z3493⟩,⟨⟨(R u7 Z723 7),Z5320,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1751 100),Z6934,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2605,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4307,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,Z5555,Z980,Z980⟩,⟨(R u71 Z2021 71),Z7812,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z365 71),Z4964,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1195,Z5864,Z1195,Z1195⟩,Z2230,(R u127 (R u119 Z3257 119) 127)⟩,⟨⟨(R u76 Z587 76),(R Z5158 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1485,Z6350,Z1485,Z1485⟩,(R u127 Z2433 127),Z3595⟩,⟨⟨(R u32 Z774 32),Z5375,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1797 100),(R Z6990 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R Z2663 u116 116),Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4563,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,Z5741,Z1056,Z1056⟩,(R u100 Z2068 100),(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u65 Z428 65),Z5048,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),Z6018,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u100 Z2273 100),Z3352⟩,⟨⟨Z637,(R Z5183 u84 84),Z637,Z637⟩,⟨(R Z1600 u96 96),Z6518,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R (R Z2477 u46 46) u64 64),Z3675⟩,⟨⟨(R u65 Z840 65),Z5397,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u100 Z1869 100) u116 116),Z7090,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,(R u119 Z2748 119),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4182 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,Z5466,Z907,Z907⟩,⟨(R (R Z1945 u46 46) u54 54),Z7428,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u127 (R u119 Z2856 119) 127)⟩,⟨⟨(R Z298 u69 69),Z4666,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1108,Z5796,Z1108,Z1108⟩,(R u121 Z2125 121),(R u121 Z3059 121)⟩,⟨⟨(R u76 Z480 76),(R Z5085 u84 84),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1349 28),Z6122,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2326,Z3443⟩,⟨⟨Z689,Z5275,Z689,Z689⟩,⟨Z1717,Z6833,Z1717,Z1717⟩,(R u121 Z2550 121),Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4279,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),Z5495,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,(R Z7586 u116 116),Z1977,Z1977⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u71 Z331 71),(R Z4912 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),Z5838,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2187,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z529 76),(R Z5113 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u28 Z1403 28),Z6262,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R u126 Z2390 126),Z3521⟩,⟨⟨(R u71 Z739 71),Z5324,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1755,Z6953,Z1755,Z1755⟩,Z2611,Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4361,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z985 28),Z5568,(R u28 Z985 28),(R u28 Z985 28)⟩,Z2044,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z369 71),Z4977,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1224,Z5958,Z1224,Z1224⟩,Z2238,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5166 u84 84),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6374,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u127 Z2439 127),Z3615⟩,⟨⟨(R u76 Z791 76),Z5379,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u100 Z1846 100),(R Z7025 u116 116),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2671,Z3859⟩⟩,⟨⟨⟨Z247,Z4575,Z247,Z247⟩,⟨(R Z1070 u69 69),Z5750,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2072,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z440,(R Z5057 u84 84),Z440,Z440⟩,⟨(R u121 Z1276 121),Z6038,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u76 Z2278 76),Z3359⟩,⟨⟨(R Z647 u69 69),(R Z5190 u84 84),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z6622 u116 116),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2502,Z3696⟩,⟨⟨(R u65 Z849 65),Z5404,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,Z7177,Z1899,Z1899⟩,(R u119 Z2761 119),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4223,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z911 u84 84),Z5474,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1951,(R Z7484 u116 116),Z1951,Z1951⟩,(R u127 (R u119 Z2860 119) 127)⟩,⟨⟨(R u7 Z309 7),Z4685,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1115,Z5804,Z1115,Z1115⟩,Z2138,(R u28 Z3080 28)⟩,⟨⟨Z484,(R Z5093 u84 84),Z484,Z484⟩,⟨Z1384,Z6142,Z1384,Z1384⟩,Z2339,Z3454⟩,⟨⟨(R Z703 u94 94),Z5301,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1739 100),Z6889,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2570,Z3778⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4287,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z971,Z5501,Z971,Z971⟩,⟨(R u7 Z1995 7),Z7639,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u7 Z338 7),(R Z4919 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),Z5845,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2212,(R u127 (R u119 Z3242 119) 127)⟩,⟨⟨(R u76 Z573 76),(R Z5146 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6302,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2396,Z3533⟩,⟨⟨(R u71 Z746 71),Z5336,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1763,Z6971,Z1763,Z1763⟩,(R Z2635 u55 55),Z3828⟩⟩,⟨⟨⟨Z141,Z4411,Z141,Z141⟩,⟨(R u28 Z990 28),Z5579,(R u28 Z990 28),(R u28 Z990 28)⟩,(R Z2055 u36 36),(R u121 Z2961 121)⟩,⟨⟨(R u1 Z389 1),Z5019,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1234 u84 84) u96 96),Z5974,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,Z2242,Z3318⟩,⟨⟨Z599,(R Z5172 u84 84),Z599,Z599⟩,⟨(R u32 Z1554 32),Z6390,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u127 Z2446 127),Z3620⟩,⟨⟨(R u76 Z802 76),Z5385,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u100 Z1855 100),Z7068,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2679,Z3863⟩⟩,⟨⟨⟨Z284,Z4598,Z284,Z284⟩,⟨(R Z1075 u69 69),Z5766,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2076,(R u57 Z3022 57)⟩,⟨⟨Z460,(R Z5068 u84 84),Z460,Z460⟩,⟨Z1288,Z6054,Z1288,Z1288⟩,(R u100 (R u76 Z2283 76) 100),Z3382⟩,⟨⟨Z652,Z5204,Z652,Z652⟩,⟨(R u1 Z1672 1),Z6678,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2506,Z3713⟩,⟨⟨(R u65 Z856 65),Z5409,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1908,Z7300,Z1908,Z1908⟩,(R u126 Z2803 126),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4126 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z879,Z5424,Z879,Z879⟩,⟨(R Z1922 u69 69),Z7326,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u126 Z2813 126)⟩,⟨⟨Z291,Z4631,Z291,Z291⟩,⟨Z1088,Z5774,Z1088,Z1088⟩,(R u57 Z2095 57),(R u121 Z3046 121)⟩,⟨⟨(R u76 Z470 76),(R Z5078 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6082,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2295,Z3417⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5216,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z6719,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2522 57),Z3737⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4243,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z916 u84 84),Z5481,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1963,Z7516,Z1963,Z1963⟩,(R u127 (R u119 Z2869 119) 127)⟩,⟨⟨(R u71 Z320 71),Z4702,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1127 u94 94),Z5821,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2161 u46 46),(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R Z514 u12 12),(R Z5098 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1392 u92 92),Z6174,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R Z2347 u125 125),Z3472⟩,⟨⟨(R u7 Z716 7),Z5317,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1746,Z6925,Z1746,Z1746⟩,(R Z2586 u54 54),Z3786⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4299,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,Z5545,Z976,Z976⟩,⟨(R u71 Z2016 71),(R Z7683 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z362 71),Z4950,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z5855,Z1182,Z1182⟩,Z2222,(R u127 Z3247 127)⟩,⟨⟨(R u76 Z581 76),(R Z5153 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6334,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2428,Z3591⟩,⟨⟨Z758,Z5369,Z758,Z758⟩,⟨(R u100 Z1793 100),Z6979,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u119 Z2657 119),Z3835⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4543,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1051,Z5736,Z1051,Z1051⟩,(R u100 Z2062 100),(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z421 65),Z5043,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),Z6002,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2269,Z3337⟩,⟨⟨Z631,(R Z5179 u84 84),Z631,Z631⟩,⟨(R u127 Z1595 127),Z6478,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2463,Z3671⟩,⟨⟨(R u1 Z819 1),Z5393,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u100 Z1866 100),(R Z7080 u116 116),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R (R (R Z2741 u54 54) u55 55) u61 61),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4162 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z895,Z5460,Z895,Z895⟩,⟨Z1928,(R Z7351 u116 116),Z1928,Z1928⟩,Z2821⟩,⟨⟨(R Z295 u69 69),Z4651,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5784,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u121 Z2119 121),(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u76 Z477 76),(R Z5082 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1341,Z6110,Z1341,Z1341⟩,(R (R Z2319 u46 46) u61 61),Z3428⟩,⟨⟨Z679,Z5233,Z679,Z679⟩,⟨(R u65 Z1704 65),Z6807,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2542 121),Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4274,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z954,Z5489,Z954,Z954⟩,⟨Z1974,Z7567,Z1974,Z1974⟩,(R (R (R Z2899 u54 54) u55 55) u64 64)⟩,⟨⟨(R u71 Z328 71),Z4722,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),Z5830,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2183,(R u126 Z3200 126)⟩,⟨⟨(R u76 Z523 76),(R Z5109 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u28 Z1398 28),Z6234,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u126 Z2384 126),Z3498⟩,⟨⟨(R u7 Z725 7),Z5321,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1752 100),Z6939,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R Z2607 u116 116),Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4330,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z981 28),Z5557,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z7835 u116 116),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z366 71),Z4972,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 Z1197 32),Z5866,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2233,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u76 Z590 76),(R Z5159 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1487,Z6354,Z1487,Z1487⟩,Z2434,Z3596⟩,⟨⟨(R Z780 u12 12),Z5376,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1799 100),Z7003,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2667,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4566,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1058,Z5744,Z1058,Z1058⟩,(R u100 Z2069 100),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z430 65),Z5049,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R Z6022 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u76 Z2275 76),Z3353⟩,⟨⟨Z641,(R Z5184 u84 84),Z641,Z641⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6606,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R (R Z2478 u46 46) u64 64),Z3677⟩,⟨⟨(R u65 Z843 65),Z5399,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u100 Z1870 100) u116 116),Z7092,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,(R u119 Z2749 119),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4191,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z908,Z5467,Z908,Z908⟩,⟨(R (R Z1948 u46 46) u54 54),Z7463,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u119 Z2857 119)⟩,⟨⟨(R u7 Z302 7),Z4675,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1109,Z5799,Z1109,Z1109⟩,(R u121 Z2126 121),(R u121 Z3060 121)⟩,⟨⟨(R u76 Z481 76),(R Z5086 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1353,Z6126,Z1353,Z1353⟩,Z2330,Z3445⟩,⟨⟨(R Z699 u94 94),Z5283,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1729,(R Z6837 u116 116),Z1729,Z1729⟩,(R u121 Z2551 121),Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4282,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),Z5496,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),Z7599,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u119 Z2908 119)⟩,⟨⟨(R u71 Z332 71),(R Z4915 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),Z5839,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2188,(R u126 Z3205 126)⟩,⟨⟨Z535,(R Z5142 u84 84),Z535,Z535⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6274,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R u126 Z2391 126),Z3527⟩,⟨⟨(R u71 Z740 71),Z5325,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1756,(R Z6957 u116 116),Z1756,Z1756⟩,(R Z2612 u116 116),Z3809⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4362,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z986,Z5570,Z986,Z986⟩,(R Z2051 u36 36),(R u121 Z2955 121)⟩,⟨⟨(R u71 Z370 71),Z5010,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5962,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,Z2239,(R u126 Z3301 126)⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5167 u84 84),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6378,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u127 Z2441 127),Z3616⟩,⟨⟨(R u76 Z795 76),Z5380,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u100 Z1848 100),(R Z7032 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2673,Z3860⟩⟩,⟨⟨⟨Z267,Z4579,Z267,Z267⟩,⟨(R Z1072 u69 69),Z5755,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u100 Z2073 100),Z3018⟩,⟨⟨Z447,(R Z5058 u84 84),Z447,Z447⟩,⟨(R u121 Z1277 121),Z6042,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u100 Z2279 100),Z3372⟩,⟨⟨(R Z649 u69 69),Z5193,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6634,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2503,Z3707⟩,⟨⟨(R u65 Z851 65),Z5405,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,(R Z7225 u116 116),Z1902,Z1902⟩,Z2764,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4227,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z912 u84 84),Z5475,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1953,Z7490,Z1953,Z1953⟩,(R u127 (R u119 Z2862 119) 127)⟩,⟨⟨(R u7 Z310 7),Z4686,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1118,Z5805,Z1118,Z1118⟩,Z2145,(R u28 Z3091 28)⟩,⟨⟨Z485,(R Z5094 u84 84),Z485,Z485⟩,⟨(R Z1388 u92 92),Z6146,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R Z2342 u125 125),Z3455⟩,⟨⟨(R Z704 u94 94),Z5305,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1740 100),Z6894,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2576,Z3780⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4290,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z972 28),Z5504,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2007 71),(R Z7641 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u7 Z339 7),Z4935,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5848,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,Z2213,(R u127 Z3243 127)⟩,⟨⟨(R u76 Z574 76),(R Z5148 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1447,Z6305,Z1447,Z1447⟩,Z2401,Z3534⟩,⟨⟨(R u71 Z748 71),Z5338,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z6975,Z1765,Z1765⟩,Z2637,Z3829⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4414,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1023,Z5582,Z1023,Z1023⟩,(R u100 Z2057 100),(R u121 Z2962 121)⟩,⟨⟨(R u1 Z392 1),Z5027,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z5978,Z1235,Z1235⟩,Z2243,Z3319⟩,⟨⟨Z609,(R Z5173 u84 84),Z609,Z609⟩,⟨Z1564,(R Z6394 u116 116),Z1564,Z1564⟩,Z2449,Z3642⟩,⟨⟨(R Z808 u96 96),Z5386,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1857 100),Z7069,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2681,Z3866⟩⟩,⟨⟨⟨Z287,Z4603,Z287,Z287⟩,⟨Z1076,Z5768,Z1076,Z1076⟩,Z2080,(R u57 Z3032 57)⟩,⟨⟨(R Z461 u12 12),(R Z5071 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1291 28),Z6057,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u100 Z2285 100),Z3384⟩,⟨⟨Z653,Z5206,Z653,Z653⟩,⟨(R u65 Z1689 65),(R Z6682 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2507,Z3715⟩,⟨⟨Z859,Z5410,Z859,Z859⟩,⟨Z1914,Z7303,Z1914,Z1914⟩,(R u126 Z2806 126),Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4130 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,Z5429,Z882,Z882⟩,⟨(R Z1923 u69 69),Z7332,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u126 Z2815 126)⟩,⟨⟨Z292,Z4635,Z292,Z292⟩,⟨(R (R Z1098 u30 30) u54 54),Z5776,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u121 Z2112 121),(R u121 Z3047 121)⟩,⟨⟨Z472,(R Z5079 u84 84),Z472,Z472⟩,⟨(R (R Z1337 u92 92) u94 94),Z6086,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2310,Z3422⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5217,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z6725,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2535 121),Z3738⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4254,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,Z5482,Z926,Z926⟩,⟨Z1971,(R Z7520 u116 116),Z1971,Z1971⟩,(R u119 Z2874 119)⟩,⟨⟨(R u71 Z321 71),Z4703,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1128 u94 94),Z5823,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2162 u46 46),(R Z3120 u92 92)⟩,⟨⟨(R Z515 u12 12),(R Z5099 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1393,Z6178,Z1393,Z1393⟩,(R u126 Z2377 126),Z3488⟩,⟨⟨(R u7 Z719 7),Z5318,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1749 100),Z6926,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2593,Z3787⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4303,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z978 28),Z5547,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2018 71),(R Z7728 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z363 71),Z4959,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1189,Z5858,Z1189,Z1189⟩,Z2224,(R u127 (R u119 Z3255 119) 127)⟩,⟨⟨(R u76 Z583 76),(R Z5154 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6338,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u127 Z2430 127),Z3593⟩,⟨⟨Z762,Z5371,Z762,Z762⟩,⟨(R u100 Z1794 100),(R Z6980 u116 116),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u119 Z2658 119),Z3837⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4554,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1053,Z5738,Z1053,Z1053⟩,Z2064,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z422 65),Z5044,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z6010,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u100 Z2270 100),Z3341⟩,⟨⟨Z632,(R Z5180 u84 84),Z632,Z632⟩,⟨(R u127 Z1597 127),Z6497,(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2472,Z3672⟩,⟨⟨(R u1 Z821 1),Z5394,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R u100 Z1867 100) u116 116),Z7087,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R (R (R Z2743 u54 54) u55 55) u61 61),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4167 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,Z5462,Z897,Z897⟩,⟨Z1931,Z7405,Z1931,Z1931⟩,(R u119 Z2852 119)⟩,⟨⟨(R Z296 u69 69),Z4655,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1103,Z5786,Z1103,Z1103⟩,(R u121 Z2121 121),(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u76 Z478 76),(R Z5083 u84 84),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1342 28),Z6114,(R u28 Z1342 28),(R u28 Z1342 28)⟩,(R (R Z2320 u46 46) u61 61),Z3430⟩,⟨⟨Z680,Z5266,Z680,Z680⟩,⟨Z1706,(R Z6816 u116 116),Z1706,Z1706⟩,(R u121 Z2547 121),Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4275,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,Z5492,Z958,Z958⟩,⟨Z1975,(R Z7576 u116 116),Z1975,Z1975⟩,(R (R (R Z2900 u54 54) u55 55) u64 64)⟩,⟨⟨(R u71 Z329 71),(R Z4905 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),Z5833,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2185,(R u126 Z3201 126)⟩,⟨⟨(R u76 Z525 76),(R Z5110 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6238,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R u126 Z2386 126),Z3505⟩,⟨⟨(R u71 Z733 71),Z5322,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1753 100),Z6940,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2608 u116 116),Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4342,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,Z5564,Z982,Z982⟩,(R u119 (R u71 Z2023 71) 119),(R u121 Z2951 121)⟩,⟨⟨(R u71 Z367 71),Z4973,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u32 Z1200 32),Z5869,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2236,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5162 u84 84),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1490,Z6366,Z1490,Z1490⟩,(R u127 Z2435 127),Z3613⟩,⟨⟨(R u76 Z785 76),Z5377,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1817,Z7016,Z1817,Z1817⟩,Z2668,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4571,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1060,Z5745,Z1060,Z1060⟩,Z2070,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z431 65),Z5052,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),Z6030,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u100 Z2276 100),Z3355⟩,⟨⟨Z644,(R Z5185 u84 84),Z644,Z644⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6610,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R (R Z2480 u46 46) u64 64),Z3679⟩,⟨⟨(R u65 Z845 65),Z5401,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z7112,Z1871,Z1871⟩,(R u119 Z2757 119),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4211,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,Z5469,Z909,Z909⟩,⟨(R (R Z1949 u46 46) u54 54),Z7464,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u119 Z2858 119)⟩,⟨⟨(R u7 Z304 7),Z4679,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1112,Z5800,Z1112,Z1112⟩,(R u121 Z2128 121),Z3071⟩,⟨⟨(R u76 Z482 76),(R Z5091 u84 84),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1358,Z6134,Z1358,Z1358⟩,Z2334,Z3449⟩,⟨⟨(R Z701 u94 94),Z5290,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1730,(R Z6879 u116 116),Z1730,Z1730⟩,Z2556,Z3775⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4283,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),Z5497,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1984 7),(R Z7603 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u119 Z2914 119)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4916 u84 84),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5840,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,Z2194,(R u126 Z3207 126)⟩,⟨⟨Z538,(R Z5143 u84 84),Z538,Z538⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6278,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,(R u126 Z2393 126),Z3530⟩,⟨⟨(R u71 Z742 71),Z5333,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1757,Z6960,Z1757,Z1757⟩,Z2613,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4363,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z987 28),Z5572,(R u28 Z987 28),(R u28 Z987 28)⟩,(R Z2052 u36 36),(R u121 Z2956 121)⟩,⟨⟨Z386,Z5015,Z386,Z386⟩,⟨(R (R Z1230 u84 84) u96 96),Z5966,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,Z2240,(R u126 Z3302 126)⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5169 u84 84),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6382,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u127 Z2443 127),Z3617⟩,⟨⟨(R u76 Z797 76),Z5383,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u100 Z1851 100),Z7055,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2675,Z3861⟩⟩,⟨⟨⟨Z268,Z4582,Z268,Z268⟩,⟨(R Z1073 u69 69),Z5758,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u100 Z2074 100),(R u57 Z3020 57)⟩,⟨⟨Z450,(R Z5063 u84 84),Z450,Z450⟩,⟨(R u121 Z1279 121),Z6046,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u76 Z2281 76),Z3373⟩,⟨⟨(R Z650 u69 69),Z5198,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1659,Z6654,Z1659,Z1659⟩,Z2504,Z3708⟩,⟨⟨(R u65 Z853 65),Z5406,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,(R Z7246 u116 116),Z1903,Z1903⟩,(R Z2770 u125 125),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4231,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z913 u84 84),Z5476,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1956,(R Z7499 u116 116),Z1956,Z1956⟩,(R u127 (R u119 Z2865 119) 127)⟩,⟨⟨(R u7 Z315 7),Z4687,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1121,Z5809,Z1121,Z1121⟩,Z2151,(R Z3092 u64 64)⟩,⟨⟨Z486,(R Z5095 u84 84),Z486,Z486⟩,⟨(R Z1389 u92 92),Z6150,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R Z2344 u125 125),Z3456⟩,⟨⟨Z705,Z5308,Z705,Z705⟩,⟨(R u100 Z1741 100),Z6905,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R Z2581 u54 54),Z3782⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4291,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z973,Z5506,Z973,Z973⟩,⟨(R u71 Z2010 71),Z7673,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u7 Z341 7),Z4937,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),Z5850,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2216,(R u127 Z3244 127)⟩,⟨⟨(R u76 Z576 76),(R Z5150 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1461,Z6318,Z1461,Z1461⟩,Z2402,Z3566⟩,⟨⟨(R u71 Z749 71),Z5363,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1787 u36 36),Z6976,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u119 Z2651 119),Z3830⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4531,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1030,Z5584,Z1030,Z1030⟩,Z2058,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z398 1),Z5034,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z5982,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2245,Z3321⟩,⟨⟨Z620,(R Z5175 u84 84),Z620,Z620⟩,⟨Z1591,Z6430,Z1591,Z1591⟩,Z2454,Z3644⟩,⟨⟨Z811,Z5388,Z811,Z811⟩,⟨(R u100 Z1859 100),Z7075,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2684,Z3868⟩⟩,⟨⟨⟨Z288,Z4607,Z288,Z288⟩,⟨Z1077,Z5770,Z1077,Z1077⟩,Z2083,(R u57 Z3033 57)⟩,⟨⟨(R Z464 u12 12),(R Z5073 u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u28 Z1302 28),Z6066,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u100 (R u76 Z2286 76) 100),Z3388⟩,⟨⟨Z654,Z5212,Z654,Z654⟩,⟨(R u65 Z1692 65),Z6690,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2509 57),Z3716⟩,⟨⟨Z864,Z5412,Z864,Z864⟩,⟨(R Z1919 u69 69),Z7308,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u126 Z2807 126),Z4107⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26147 ok26147)
