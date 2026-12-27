import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s26784 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16644137080) (lf 90117) (lf 90117)) (node (lf 6912663591) (lf 747674506507681800) (lf 6912663591) (lf 6912663591)) (node (lf 1477220814650114056) (lf 891803990382395414) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 1859795)) (node (node (lf 81000833945388945089052676) (lf 126455380754476) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 1071946878649925640) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1531272257522401300) (lf 7305649331493499338784) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3244301)) (node (node (lf 117110136283283) (lf 16107044936) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 972854491231731724) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810651) (lf 7453250308979743342630) (lf 1810651) (lf 1810651)) (lf 3473723)) (node (node (lf 2214846487) (lf 134702522892296) (lf 2214846487) (lf 2214846487)) (node (lf 96114251522628260181950494) (lf 7453178241490100633620) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 127008828350631) (lf 7453376419664914595896) (lf 127008828350631) (lf 127008828350631)) (lf 3391859))) (node (node (node (lf 1335431) (lf 963886877550231636) (lf 1335431) (lf 1335431)) (node (lf 3825524745) (lf 855765297221763080) (lf 3825524745) (lf 3825524745)) (node (lf 182524098150412) (lf 999900278654697494) (lf 182524098150412) (lf 182524098150412)) (lf 7986798679)) (node (node (lf 385041) (lf 125356405981236) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 882802288551657480) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 7231952427191074488352) (lf 52232641372183) (lf 52232641372183)) (lf 3277079)) (node (node (lf 14563942549) (lf 119861129461846) (lf 14563942549) (lf 14563942549)) (node (lf 135802505322663) (lf 7969714092754625363980) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967070879) (lf 7453340380972290916390) (lf 14967070879) (lf 14967070879)) (lf 3408201)) (node (node (lf 1318945) (lf 1103500666297057306) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 8191093040436098662420) (lf 15235326147) (lf 15235326147)) (node (lf 130857723248842) (lf 7969885260326791331908) (lf 130857723248842) (lf 130857723248842)) (lf 112159246352395))) (node (node (node (lf 4630618117) (lf 94568469331996) (lf 4630618117) (lf 4630618117)) (node (lf 11611234467) (lf 111055640641544) (lf 11611234467) (lf 11611234467)) (node (lf 6375989319) (lf 7969714100451206758426) (lf 6375989319) (lf 6375989319)) (lf 1121531563521802424)) (node (node (lf 1140957193) (lf 119858981978166) (lf 1140957193) (lf 1140957193)) (node (lf 131953275027600) (lf 999903577189629960) (lf 131953275027600) (lf 131953275027600)) (node (lf 66526426882133) (lf 8781397866791225835556) (lf 66526426882133) (lf 66526426882133)) (lf 3277089)) (node (node (lf 8043492070650799079562) (lf 136354877866086) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136351858475188) (lf 7453250294686092181516) (lf 136351858475188) (lf 136351858475188)) (node (lf 15369789603) (lf 7969786166841337839658) (lf 15369789603) (lf 15369789603)) (lf 3424599)) (node (node (lf 11208532131) (lf 1103503965637296166) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 7453340371076686266388) (lf 125908377182403) (lf 125908377182403)) (lf 69826572574823) (lf 12080021515))) (node (node (node (lf 1368199) (lf 85770363273244) (lf 1368199) (lf 1368199)) (node (lf 103915460059301) (lf 828750296124751880) (lf 103915460059301) (lf 103915460059301)) (node (lf 14430150867) (lf 7305739400187512029210) (lf 14430150867) (lf 14430150867)) (lf 3162371)) (node (node (lf 5570224147) (lf 112162668904506) (lf 5570224147) (lf 5570224147)) (node (lf 1482805) (lf 6272559594774731063308) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 7969822192339821985828) (lf 1794139) (lf 1794139)) (lf 3506477)) (node (node (lf 103914386186389) (lf 1117004866230616140) (lf 103914386186389) (lf 103914386186389)) (node (lf 855787295844221082) (lf 7305793435686459179020) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9003074083391570215076) (lf 7969876242132420296752) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3514795)) (node (node (lf 55528894341157) (lf 1103490773510832196) (lf 55528894341157) (lf 55528894341157)) (node (lf 47834057990211) (lf 891800691847462934) (lf 47834057990211) (lf 47834057990211)) (lf 16175177905) (lf 13690830859)))) (node (node (node (node (lf 155659) (lf 112159246352456) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 882782497342062600) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 792726996127137814) (lf 1663051) (lf 1663051)) (lf 2040053)) (node (node (lf 95118293082253) (lf 8412679162496524402732) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 882796790993436680) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 6789149504627947126816) (lf 119311307415701) (lf 119311307415701)) (lf 3162383)) (node (node (lf 12147925125) (lf 117661435084876) (lf 12147925125) (lf 12147925125)) (node (lf 34638441930791) (lf 7010456379322219577356) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810645) (lf 7305703377987562766374) (lf 1810645) (lf 1810645)) (lf 3211583)) (node (node (lf 4228112411) (lf 134704670638088) (lf 4228112411) (lf 4228112411)) (node (lf 105015844192430) (lf 6125039689778361270292) (lf 105015844192430) (lf 105015844192430)) (node (lf 16175128805) (lf 7969903268128231079992) (lf 16175128805) (lf 16175128805)) (lf 3375481))) (node (node (node (lf 1597579) (lf 116557293273172) (lf 1597579) (lf 1597579)) (node (lf 3825606665) (lf 972858889278226440) (lf 3825606665) (lf 3825606665)) (node (lf 13758980237) (lf 999903577189629974) (lf 13758980237) (lf 13758980237)) (lf 16712130775)) (node (node (lf 81605370723245044590002182) (lf 12080627764) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 1071953475719790600) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881991) (lf 7453340377673756033056) (lf 122610110881991) (lf 122610110881991)) (lf 3195163)) (node (node (lf 14496825492) (lf 136353804124246) (lf 14496825492) (lf 14496825492)) (node (lf 1107986675685277862) (lf 7231862344203410636812) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1827033) (lf 7453367402570055188518) (lf 1827033) (lf 1827033)) (lf 3195211)) (node (node (lf 158331889221648) (lf 1103490771094913056) (lf 158331889221648) (lf 158331889221648)) (node (lf 14161633475) (lf 7305658332095684329492) (lf 14161633475) (lf 14161633475)) (node (lf 130857051963562) (lf 8191327257303536304202) (lf 130857051963562) (lf 130857051963562)) (lf 954848891969896476))) (node (node (node (lf 10000375941) (lf 102265050841116) (lf 10000375941) (lf 10000375941)) (node (lf 12550758563) (lf 738675003700232200) (lf 12550758563) (lf 12550758563)) (node (lf 1679505) (lf 7305649328194964455450) (lf 1679505) (lf 1679505)) (lf 1941725)) (node (node (lf 3288473609) (lf 136351656640566) (lf 3288473609) (lf 3288473609)) (node (lf 3959857203) (lf 999906875724562440) (lf 3959857203) (lf 3959857203)) (node (lf 1549304248486510676) (lf 7969759141945038684196) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3309863)) (node (node (lf 1286173) (lf 16644030584) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629418) (lf 7305703363693911605260) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1859779) (lf 7969903260431649685546) (lf 1859779) (lf 1859779)) (lf 3227993)) (node (node (lf 11476983971) (lf 1103512761998884906) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 7453376399873705295892) (lf 125908377182341) (lf 125908377182341)) (lf 13503584177088541343790) (lf 12214919222))) (node (node (node (lf 9740205138888510980100) (lf 98967589650476) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915728511141) (lf 909815090625380360) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698602707) (lf 7453340374375221149722) (lf 14698602707) (lf 14698602707)) (lf 3260675)) (node (node (lf 12013756563) (lf 125356808634426) (lf 12013756563) (lf 12013756563)) (node (lf 1387137825643986964) (lf 7231790286609372577804) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558295504352788506) (lf 7969849213937586257956) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391797)) (node (node (lf 103914654638221) (lf 1035944470984310868) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107381) (lf 8781623033578455236620) (lf 12685107381) (lf 12685107381)) (node (lf 13208400242012121219110) (lf 8191246178216592326704) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457381)) (node (node (lf 99517413499013) (lf 1103512763743715396) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768226848774) (lf 765702099425329174) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 974899) (lf 14362402902)))) (node (node (node (node (lf 548883) (lf 954875280248963148) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 999876089398525960) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698520779) (lf 891809487940616214) (lf 14698520779) (lf 14698520779)) (lf 2023543)) (node (node (lf 112711552966797) (lf 9150404814656219037748) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468971) (lf 1071947978161569800) (lf 7449468971) (lf 7449468971)) (node (lf 9002984002601856041108) (lf 7969741125347505913888) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293455)) (node (node (lf 117110136348821) (lf 13691240524) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855654) (lf 7969687071156861091852) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832803997) (lf 7010591501604692099110) (lf 14832803997) (lf 14832803997)) (lf 3350935)) (node (node (lf 6375858207) (lf 1103490769752735756) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 7305631310497920057364) (lf 1597507) (lf 1597507)) (node (lf 136355549855972) (lf 7305793463174249873470) (lf 136355549855972) (lf 136355549855972)) (lf 3506553))) (node (node (node (lf 7158066364012550996100) (lf 117656200593419) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 87963077885960) (lf 1400875) (lf 1400875)) (node (lf 13758931085) (lf 972888576092618774) (lf 13758931085) (lf 13758931085)) (lf 16577650871)) (node (node (lf 1433745) (lf 1026919679543509044) (lf 1433745) (lf 1433745)) (node (lf 7583703085) (lf 909828284765110280) (lf 7583703085) (lf 7583703085)) (node (lf 9076798002144061571270) (lf 7969885240535582031904) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3375389)) (node (node (lf 1269787) (lf 131956025983066) (lf 1269787) (lf 1269787)) (node (lf 3825655861) (lf 6789149493632830849036) (lf 3825655861) (lf 3825655861)) (node (lf 1810593) (lf 7969885243834116915238) (lf 1810593) (lf 1810593)) (lf 3539277)) (node (node (lf 1319057) (lf 1103490771363348516) (lf 1319057) (lf 1319057)) (node (lf 46734143692867) (lf 7453250299084138692628) (lf 46734143692867) (lf 46734143692867)) (lf 1941677) (lf 11543830572))) (node (node (node (lf 13221666949) (lf 117658213859356) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 882790193923571720) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 7231871359099246788634) (lf 1728595) (lf 1728595)) (lf 8523735135)) (node (node (lf 1187981) (lf 8486457137089800208438) (lf 1187981) (lf 1187981)) (node (lf 12148170915) (lf 972888576092618760) (lf 12148170915) (lf 12148170915)) (node (lf 14564384981) (lf 7305703376888051138596) (lf 14564384981) (lf 14564384981)) (lf 3162411)) (node (node (lf 18143888187405) (lf 1117018059967332424) (lf 18143888187405) (lf 18143888187405)) (node (lf 105016045559963) (lf 7231952416195958210572) (lf 105016045559963) (lf 105016045559963)) (node (lf 195719848542244) (lf 7305739412282139934768) (lf 195719848542244) (lf 195719848542244)) (lf 3440987)) (node (node (lf 15235113123) (lf 1103492971191943216) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276495052932) (lf 8191327227616722354196) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16175194287) (lf 102259413696523))) (node (node (node (lf 614411) (lf 8412535047308448284716) (lf 614411) (lf 614411)) (node (lf 130304007577741) (lf 765702099425329160) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 7453376403172240179226) (lf 14698569875) (lf 14698569875)) (lf 3547567)) (node (node (lf 46732801187861) (lf 12483280954) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996995749) (lf 8191020978444014092300) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610245066955) (lf 7453376408669798318116) (lf 122610245066955) (lf 122610245066955)) (lf 3522869)) (node (node (lf 6936696433977169445004) (lf 1117019159881777254) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685058205) (lf 891794094777614356) (lf 12685058205) (lf 12685058205)) (node (lf 15504007367) (lf 7231979461982978293816) (lf 15504007367) (lf 15504007367)) (lf 3408231)) (node (node (lf 810742502000967812) (lf 1103500669518282826) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 126457193447558) (lf 891802890870751254) (lf 126457193447558) (lf 126457193447558)) (lf 1666396739890462770) (lf 15301959780)))) (node (node (node (node (lf 1204357) (lf 1026932871938015243) (lf 1204357) (lf 1204357)) (node (lf 3825524773) (lf 738671705165299720) (lf 3825524773) (lf 3825524773)) (node (lf 42336231399437) (lf 882806686598234134) (lf 42336231399437) (lf 42336231399437)) (lf 8121147447)) (node (node (lf 7527046286980976582794) (lf 112162266251316) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702699) (lf 909820588183601160) (lf 11879702699) (lf 11879702699)) (node (lf 48934106587159) (lf 7231916398394055458848) (lf 48934106587159) (lf 48934106587159)) (lf 3227925)) (node (node (lf 10256777031044682629126) (lf 126458065109076) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717107957927) (lf 7010483400919983849484) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451415) (lf 7969822193439333613606) (lf 69825364451415) (lf 69825364451415)) (lf 3211591)) (node (node (lf 12819095707) (lf 134702522892310) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 6493992585651732906004) (lf 5033746499) (lf 5033746499)) (node (lf 16644964580) (lf 8191246185913173721150) (lf 16644964580) (lf 16644964580)) (lf 3416479))) (node (node (node (lf 2483101701) (lf 1117019160485757030) (lf 2483101701) (lf 2483101701)) (node (lf 10994520702001000833034) (lf 101158828032008) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8707854107422429315212) (lf 7010483408616565243930) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1693419988264353848)) (node (node (lf 1433735) (lf 12214403126) (lf 1433735) (lf 1433735)) (node (lf 97318457409680) (lf 882809985133166600) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108007568621101254) (lf 7231871364596804927524) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3522845)) (node (node (lf 85232590957989897410068490) (lf 131956697071716) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416639157) (lf 7453232280287582666764) (lf 12416639157) (lf 12416639157)) (node (lf 6913040483) (lf 8191327237512327004198) (lf 6913040483) (lf 6913040483)) (lf 3473749)) (node (node (lf 2886000675) (lf 1103489671985922086) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 7969786154746709934100) (lf 55531042086981) (lf 55531042086981)) (lf 15906676941) (lf 963864887317676076))) (node (node (node (lf 73735) (lf 131951865233436) (lf 73735) (lf 73735)) (node (lf 1351106279510409228) (lf 738678302235164680) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6107619411) (lf 7453250302382673575962) (lf 6107619411) (lf 6107619411)) (lf 14093884494345342271550)) (node (node (lf 1204243) (lf 963870384271835190) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 5682263784414951669772) (lf 12282388627) (lf 12282388627)) (node (lf 16711885013) (lf 8781442902787499622436) (lf 16711885013) (lf 16711885013)) (lf 3309867)) (node (node (lf 88521223397525) (lf 8486466156383682871372) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276715) (lf 7305766414088694906892) (lf 105015911276715) (lf 105015911276715)) (node (lf 15369789605) (lf 7453340386469849055280) (lf 15369789605) (lf 15369789605)) (lf 3244383)) (node (node (lf 3557138469) (lf 1103489673193881656) (lf 3557138469) (lf 3557138469)) (node (lf 47833655337027) (lf 999883785980035094) (lf 47833655337027) (lf 47833655337027)) (lf 16175194349) (lf 963872580610506763))) (node (node (node (lf 1663115) (lf 116559775957036) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488486564) (lf 882795691481792520) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933972254741) (lf 6125057710773940551712) (lf 48933972254741) (lf 48933972254741)) (lf 3260681)) (node (node (lf 12147925139) (lf 14362001480) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 765688905285681164) (lf 101716973625493) (lf 101716973625493)) (node (lf 999920078253867210) (lf 7969903257133114802212) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522871)) (node (node (lf 8117414155484147122316) (lf 134700509380616) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 69823216705591) (lf 6125012668180596998164) (lf 69823216705591) (lf 69823216705591)) (node (lf 16040911015) (lf 7305793459875714990136) (lf 16040911015) (lf 16040911015)) (lf 3309935)) (node (node (lf 8412526040113556504708) (lf 76967290437640) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 792724797103849494) (lf 40136939708425) (lf 40136939708425)) (lf 2007219) (lf 16107044875))))) (node (node (node (node (node (lf 155653) (lf 1106046) (lf 155653) (lf 155653)) (node (lf 30239724199971) (lf 765688905285599240) (lf 30239724199971) (lf 30239724199971)) (node (lf 12101460469257547055112) (lf 909818389160312854) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1859763)) (node (node (lf 81000834017446539126980612) (lf 131952938975276) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 792724797103849480) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 7453223284083444187168) (lf 119311307530437) (lf 119311307530437)) (lf 3260685)) (node (node (lf 10537312389) (lf 16643981384) (lf 10537312389) (lf 10537312389)) (node (lf 9002857884217955877012) (lf 6051225687487578062860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853205) (lf 6789194543922755797030) (lf 14832853205) (lf 14832853205)) (lf 3506491)) (node (node (lf 4228128799) (lf 134703328296968) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309487) (lf 7969687075554907602964) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407143297191) (lf 7969885253729721565240) (lf 131407143297191) (lf 131407143297191)) (lf 3506547))) (node (node (node (lf 1597575) (lf 981901276059746388) (lf 1597575) (lf 1597575)) (node (lf 3825606693) (lf 882786895388639240) (lf 3825606693) (lf 3825606693)) (node (lf 13758980293) (lf 891817184522125334) (lf 13758980293) (lf 13758980293)) (lf 7986798647)) (node (node (lf 647185) (lf 126455917625396) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 891809487940616200) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151174) (lf 7305739403486046912544) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293463)) (node (node (lf 14564139157) (lf 125358687682646) (lf 14564139157) (lf 14564139157)) (node (lf 855785096552530086) (lf 6493992581253686394892) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14967038111) (lf 7969849215037097885734) (lf 14967038111) (lf 14967038111)) (lf 3457353)) (node (node (lf 1297054836638056464) (lf 1103473178908606496) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 13624729795) (lf 6494001592850987663380) (lf 13624729795) (lf 13624729795)) (node (lf 130857723248810) (lf 8191246189211708604484) (lf 130857723248810) (lf 130857723248810)) (lf 116557292929035))) (node (node (node (lf 2483200005) (lf 98966515908636) (lf 2483200005) (lf 2483200005)) (node (lf 12550774955) (lf 118753161560072) (lf 12550774955) (lf 12550774955)) (node (lf 7449731143) (lf 6125057707475405668378) (lf 7449731143) (lf 7449731143)) (lf 2007277)) (node (node (lf 2214731789) (lf 125356540198966) (lf 2214731789) (lf 2214731789)) (node (lf 131953275011216) (lf 891820483057057800) (lf 131953275011216) (lf 131953275011216)) (node (lf 66526426882121) (lf 7010528450110397169700) (lf 66526426882121) (lf 66526426882121)) (lf 3211559)) (node (node (lf 8043618172539944263818) (lf 15436071014) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1531963) (lf 7969759128750899150860) (lf 1531963) (lf 1531963)) (node (lf 1892579) (lf 7453313361573549899818) (lf 1892579) (lf 1892579)) (lf 3490135)) (node (node (lf 11476967587) (lf 1103512761730449446) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 7305793440084505690132) (lf 125908377247941) (lf 125908377247941)) (lf 69826438291535) (lf 12080734260))) (node (node (node (lf 1630343) (lf 9150548916650155622428) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 855771894291628040) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 7453313352777456877594) (lf 14698586323) (lf 14698586323)) (lf 3187075)) (node (node (lf 10403094675) (lf 116560715481146) (lf 10403094675) (lf 10403094675)) (node (lf 1387139475112869924) (lf 6493920523659648335884) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 52232909840411) (lf 7231979450987862016036) (lf 52232909840411) (lf 52232909840411)) (lf 3522861)) (node (node (lf 121506572230805) (lf 9150548947436481200212) (lf 121506572230805) (lf 121506572230805)) (node (lf 855787295844155546) (lf 7969885229540465754124) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1892455) (lf 8191237171017337569328) (lf 1892455) (lf 1892455)) (lf 3375461)) (node (node (lf 99517413499043) (lf 1103492972534120516) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630151012419) (lf 909815090625380374) (lf 56630151012419) (lf 56630151012419)) (lf 16175177905) (lf 14227767303)))) (node (node (node (node (lf 286731) (lf 112155286896651) (lf 286731) (lf 286731)) (node (lf 127005875364007) (lf 891789696731021320) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 909820588183601174) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007269)) (node (node (lf 95118293049477) (lf 1026915281496997932) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 891803990382395400) (lf 7449485359) (lf 7449485359)) (node (lf 121510330671253) (lf 7231871362397781671968) (lf 121510330671253) (lf 121510330671253)) (lf 3211535)) (node (node (lf 14295408773) (lf 126457528238156) (lf 14295408773) (lf 14295408773)) (node (lf 34638441930775) (lf 7231817308207136849932) (lf 34638441930775) (lf 34638441930775)) (node (lf 1810637) (lf 7453277330577507614758) (lf 1810637) (lf 1810637)) (lf 3244351)) (node (node (lf 6375596059) (lf 134705073340424) (lf 6375596059) (lf 6375596059)) (node (lf 105015844192414) (lf 6789122476433113088020) (lf 105015844192414) (lf 105015844192414)) (node (lf 16711999717) (lf 8191264197013148352568) (lf 16711999717) (lf 16711999717)) (lf 3408249))) (node (node (node (lf 1335443) (lf 116556688949259) (lf 1335443) (lf 1335443)) (node (lf 1333096279248781348) (lf 999880487445102600) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 112713566560397) (lf 972885277557686294) (lf 112713566560397) (lf 112713566560397)) (lf 16712130743)) (node (node (lf 1187979) (lf 8412679166894570913844) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 855785088431357960) (lf 16040583343) (lf 16040583343)) (node (lf 135804250415303) (lf 7969849211738563002400) (lf 135804250415303) (lf 135804250415303)) (lf 3244315)) (node (node (lf 14497022100) (lf 14362329174) (lf 14497022100) (lf 14497022100)) (node (lf 1107989974287311014) (lf 7305649320498383061004) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14967054497) (lf 7969876236634862157862) (lf 14967054497) (lf 14967054497)) (lf 3260747)) (node (node (lf 10805829789) (lf 1103500666699710496) (lf 10805829789) (lf 10805829789)) (node (lf 15235375299) (lf 7453232284685629177876) (lf 15235375299) (lf 15235375299)) (node (lf 1974509) (lf 8781623067663315697738) (lf 1974509) (lf 1974509)) (lf 963856091224653852))) (node (node (node (lf 11074117765) (lf 10469572636) (lf 11074117765) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 747682203089190920) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16174915729) (lf 7453223280784909303834) (lf 16174915729) (lf 16174915729)) (lf 1941693)) (node (node (lf 3288604689) (lf 12214845494) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 1071964470836232200) (lf 3959873587) (lf 3959873587)) (node (lf 1549304248486510664) (lf 6789194542823244169252) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3408169)) (node (node (lf 18143888236565) (lf 1117009263874179144) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814629402) (lf 7453277316283856453644) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1859747) (lf 8191327239711350259754) (lf 1859747) (lf 1859747)) (lf 3277145)) (node (node (lf 12013854883) (lf 1103483075587145776) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276964839618) (lf 7969885233938512265236) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 110621361578709332299202606) (lf 12214255627))) (node (node (node (lf 106507) (lf 7896017206044386557996) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 972865486348091400) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 7969849208440028119066) (lf 14430134467) (lf 14430134467)) (lf 3285391)) (node (node (lf 14161240211) (lf 126456320278586) (lf 14161240211) (lf 14161240211)) (node (lf 1387139475112755220) (lf 7305577262904345001996) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 12765570287405265141786) (lf 7305793448880598712356) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3424565)) (node (node (lf 121506840682637) (lf 1026938371241181270) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685107373) (lf 747678904554274836) (lf 12685107373) (lf 12685107373)) (node (lf 13208400238163494748198) (lf 7969903263730184568880) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3506533)) (node (node (lf 125906229502117) (lf 1103500669249847366) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 792723697592205334) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 811091) (lf 14362001419)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954875276826345483) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652230) (lf 81365337014280) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698504387) (lf 909823886718533654) (lf 14698504387) (lf 14698504387)) (lf 8523817079)) (node (node (lf 6346382602072256233604) (lf 819754096684089396) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 792726996127137800) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 7305676353091263610912) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326223)) (node (node (lf 117110136283269) (lf 117661971955796) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104703966975552176150) (lf 6051252709085342334988) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832738461) (lf 7231952430489609371686) (lf 14832738461) (lf 14832738461)) (lf 3547567)) (node (node (lf 10805829787) (lf 1103483073708097556) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 7969714097152671875092) (lf 4765294659) (lf 4765294659)) (node (lf 16108011748) (lf 7969876249829001691198) (lf 16108011748) (lf 16108011748)) (lf 3539321))) (node (node (node (lf 1089541) (lf 119855223881739) (lf 1089541) (lf 1089541)) (node (lf 32438613270563) (lf 90162369576968) (lf 32438613270563) (lf 32438613270563)) (node (lf 14832738445) (lf 999917870841004054) (lf 14832738445) (lf 14832738445)) (lf 1117028512710705334)) (node (node (lf 1302667) (lf 1035926878798266420) (lf 1302667) (lf 1302667)) (node (lf 11216124826914795126800) (lf 972878680487821320) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 999917878962176198) (lf 7969903254934091546656) (lf 999917878962176198) (lf 999917878962176198)) (lf 3440925)) (node (node (lf 50031738724379) (lf 136354072559706) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279136309) (lf 7010510422517748121612) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777825) (lf 7969903258232626429990) (lf 1777825) (lf 1777825)) (lf 3375445)) (node (node (lf 1335331) (lf 1103492970386636836) (lf 1335331) (lf 1335331)) (node (lf 46734412161093) (lf 7231916391796985692180) (lf 46734412161093) (lf 46734412161093)) (lf 16175177957) (lf 11543085067))) (node (node (node (lf 13221798021) (lf 119857237147676) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 891797393312530440) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 7305658335394219212826) (lf 5839167571) (lf 5839167571)) (lf 8523735103)) (node (node (lf 11879587985) (lf 9150539923744552026166) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 999917870841004040) (lf 12148170899) (lf 12148170899)) (node (lf 16711885015) (lf 7453277329477995986980) (lf 16711885015) (lf 16711885015)) (lf 3195179)) (node (node (lf 1279039888305635348) (lf 126452293746760) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 103916399648939) (lf 7305739392490930634764) (lf 103916399648939) (lf 103916399648939)) (node (lf 1603336999258325028) (lf 7453313364872084783152) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473755)) (node (node (lf 8338730055520019054755) (lf 1103500667773452336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276964839556) (lf 855768595756695574) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16040911023) (lf 954865384644313146))) (node (node (node (lf 1155211) (lf 9150404810258172526636) (lf 1155211) (lf 1155211)) (node (lf 103915460010125) (lf 792723697592205320) (lf 103915460010125) (lf 103915460010125)) (node (lf 8043744303020015894674) (lf 7969885237237047148570) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3178761)) (node (node (lf 10182836931262867980292) (lf 9150548933142830039098) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 99517816152213) (lf 8781316788803793485836) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245066907) (lf 7969885242734605287460) (lf 122610245066907) (lf 122610245066907)) (lf 3359031)) (node (node (lf 8117288054694580748428) (lf 134699569741832) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12684992669) (lf 909808493555531796) (lf 12684992669) (lf 12684992669)) (node (lf 15504007335) (lf 7305766438277950718008) (lf 15504007335) (lf 15504007335)) (lf 3457383)) (node (node (lf 1026919682631049378) (lf 1103512764146368586) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 126458200121478) (lf 909817289648668694) (lf 126458200121478) (lf 126458200121478)) (lf 2023669) (lf 15436144742)))) (node (node (node (node (lf 1335429) (lf 1080976068271767563) (lf 1335429) (lf 1335429)) (node (lf 2617548809) (lf 747678904554258440) (lf 2617548809) (lf 2617548809)) (node (lf 182524098199620) (lf 891813885987192854) (lf 182524098199620) (lf 182524098199620)) (lf 8523800679)) (node (node (lf 7527046286980775231620) (lf 116560312827956) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702695) (lf 972870983906312200) (lf 11879702695) (lf 11879702695)) (node (lf 52232775721031) (lf 7305703374689027883040) (lf 52232775721031) (lf 52232775721031)) (lf 3162391)) (node (node (lf 10256777044239291965446) (lf 131955623329876) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015777091751) (lf 7231844329804901122060) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364451407) (lf 8191183122324250886182) (lf 69825364451407) (lf 69825364451407)) (lf 3227975)) (node (node (lf 14966579355) (lf 134703328296982) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 7231862348601457147924) (lf 13356277955) (lf 13356277955)) (node (lf 16040960203) (lf 7969903271426765963326) (lf 16040960203) (lf 16040960203)) (lf 3359103))) (node (node (node (lf 4630585349) (lf 126452897923174) (lf 4630585349) (lf 4630585349)) (node (lf 10994520702000933650442) (lf 104457765568520) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5302214727) (lf 7231844337501482516506) (lf 5302214727) (lf 5302214727)) (lf 16712130777)) (node (node (lf 1433759) (lf 112162400469046) (lf 1433759) (lf 1433759)) (node (lf 131953275027628) (lf 891817184522125320) (lf 131953275027628) (lf 131953275027628)) (node (lf 1108007568553951430) (lf 7305658340891777351716) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3178785)) (node (node (lf 120409073885339) (lf 136354743648356) (lf 120409073885339) (lf 120409073885339)) (node (lf 136901614297269) (lf 7969741114352389636108) (lf 136901614297269) (lf 136901614297269)) (node (lf 15504023779) (lf 7010555475006696325162) (lf 15504023779) (lf 15504023779)) (lf 3490133)) (node (node (lf 3422871587) (lf 1103490771497566246) (lf 3422871587) (lf 3422871587)) (node (lf 97926681079912863791333380) (lf 7305739396888977145876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906676909) (lf 1026915282100977708))) (node (node (node (lf 188423) (lf 136349911810076) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 747685501624123400) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151171) (lf 7969759136447480545306) (lf 5839151171) (lf 5839151171)) (lf 1040505)) (node (node (lf 1543675923) (lf 1035927978309894198) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 5903624713299868942348) (lf 12550824099) (lf 12550824099)) (node (lf 1777877) (lf 7010591500505180471332) (lf 1777877) (lf 1777877)) (lf 3375405)) (node (node (lf 88521223397517) (lf 9150548943038434689100) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911211163) (lf 7453340366678639755276) (lf 105015911211163) (lf 105015911211163)) (node (lf 15906676933) (lf 7969849220534656024624) (lf 15906676933) (lf 15906676933)) (lf 3277151)) (node (node (lf 6778363941) (lf 1103490772705525816) (lf 6778363941) (lf 6778363941)) (node (lf 47834058006599) (lf 747685501624123414) (lf 47834058006599) (lf 47834058006599)) (lf 1974511) (lf 1026922976333217803))) (node (node (node (lf 1155085) (lf 117659287601196) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 891802890870751240) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1531272257522516036) (lf 6493992592248802672672) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3326217)) (node (node (lf 14295408787) (lf 14630469704) (lf 14295408787) (lf 14295408787)) (node (lf 103915996881045) (lf 792710503452557324) (lf 103915996881045) (lf 103915996881045)) (node (lf 999920078253867162) (lf 8191327236412815376420) (lf 999920078253867162) (lf 999920078253867162)) (lf 3359035)) (node (node (lf 8117414157133615890572) (lf 134700912082952) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 69823216672799) (lf 7010456383720266088468) (lf 69823216672799) (lf 69823216672799)) (node (lf 16577781959) (lf 7969876246530466807864) (lf 16577781959) (lf 16577781959)) (lf 3342703)) (node (node (lf 1026919682631049348) (lf 693631310173929480) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933166964745) (lf 828753594659684374) (lf 48933166964745) (lf 48933166964745)) (lf 2023651) (lf 16107266160))))) (node (node (node (node (node (lf 286725) (lf 1032203) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 792710503452475400) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1477229061188665352) (lf 972868784883023894) (lf 1477229061188665352) (lf 1477229061188665352)) (lf 1728691)) (node (node (lf 81000834017453136196747268) (lf 136350985551916) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3288719403) (lf 828753594659684360) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 7969732118148251156512) (lf 117112149942421) (lf 117112149942421)) (lf 3293453)) (node (node (lf 12147990677) (lf 1032264) (lf 12147990677) (lf 12147990677)) (node (lf 9002857885867424645268) (lf 6125012663782550487052) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832853197) (lf 7010555472807673069606) (lf 14832853197) (lf 14832853197)) (lf 3522875)) (node (node (lf 6375612447) (lf 134703462531080) (lf 6375612447) (lf 6375612447)) (node (lf 105015911309471) (lf 8191048004439824875540) (lf 105015911309471) (lf 105015911309471)) (node (lf 135805189808295) (lf 8191246182614638837816) (lf 135805189808295) (lf 135805189808295)) (lf 3539315))) (node (node (node (lf 1204363) (lf 1026937272333533268) (lf 1204363) (lf 1204363)) (node (lf 3288637449) (lf 891794094777597960) (lf 3288637449) (lf 3288637449)) (node (lf 14832738507) (lf 909831583300042774) (lf 14832738507) (lf 14832738507)) (lf 7986667575)) (node (node (lf 647199) (lf 131953475846196) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 909823886718533640) (lf 16040452267) (lf 16040452267)) (node (lf 103367511405016791359471638) (lf 8191183119025716002848) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326231)) (node (node (lf 14564139169) (lf 126458199326806) (lf 14564139169) (lf 14564139169)) (node (lf 9076653869361651925158) (lf 6789140486433576091660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610177982622) (lf 8191210143922015158310) (lf 122610177982622) (lf 122610177982622)) (lf 3490121)) (node (node (lf 1297054836638056464) (lf 1103478676466827296) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14161600707) (lf 6789149498030877360148) (lf 14161600707) (lf 14161600707)) (node (lf 130857723052202) (lf 8191327254005001420868) (lf 130857723052202) (lf 130857723052202)) (lf 10469212171))) (node (node (node (lf 4630683653) (lf 100066027552796) (lf 4630683653) (lf 4630683653)) (node (lf 11745452195) (lf 122052099096584) (lf 11745452195) (lf 11745452195)) (node (lf 7449862223) (lf 6493992588950267789338) (lf 7449862223) (lf 7449862223)) (lf 2007261)) (node (node (lf 3288473613) (lf 126456051843126) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 909834881834975240) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 7305676355290286866468) (lf 66526426865737) (lf 66526426865737)) (lf 3227943)) (node (node (lf 8043618171440365453450) (lf 136355548954736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34638576050203) (lf 7010555458514021908492) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 7453340383171314171946) (lf 15504007363) (lf 15504007363)) (lf 3178841)) (node (node (lf 12013838499) (lf 1103478677137915946) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 7969876226739257507860) (lf 117111747289221) (lf 117111747289221)) (lf 69826438291503) (lf 1080962874132037643))) (node (node (node (lf 4899020805) (lf 1035913684658733084) (lf 4899020805) (lf 4899020805)) (node (lf 130303739125925) (lf 882793492458504200) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916739) (lf 7969822186842263846938) (lf 14295916739) (lf 14295916739)) (lf 3195139)) (node (node (lf 12013707411) (lf 117660227125306) (lf 12013707411) (lf 12013707411)) (node (lf 1387139475112869908) (lf 6789068428839538032652) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1558297154224275530) (lf 7305766427282834440228) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309873)) (node (node (lf 103914386186381) (lf 963886876946251860) (lf 103914386186381) (lf 103914386186381)) (node (lf 846779546229620890) (lf 7969903243938975268876) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 61029808136231) (lf 7453376415266868084784) (lf 61029808136231) (lf 61029808136231)) (lf 3391845)) (node (node (lf 125905692565667) (lf 1103500669115629636) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 972865486348091414) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1974449) (lf 14227767307)))) (node (node (node (node (lf 548875) (lf 125353386082376) (lf 548875) (lf 548875)) (node (lf 819750800901554310) (lf 909804095508938760) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175202411205714526218) (lf 972870983906312214) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2007253)) (node (node (lf 112710479093893) (lf 100067638165556) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154468903) (lf 909818389160312840) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406084) (lf 7305658338692754096160) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244303)) (node (node (lf 14295670933) (lf 131955086458956) (lf 14295670933) (lf 14295670933)) (node (lf 31339772698647) (lf 7305604284502109274124) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810589) (lf 7969786164642314584102) (lf 1810589) (lf 1810589)) (lf 3277119)) (node (node (lf 4228112407) (lf 134706147213320) (lf 4228112407) (lf 4228112407)) (node (lf 105015844126878) (lf 7010483405318030360596) (lf 105015844126878) (lf 105015844126878)) (node (lf 16712081639) (lf 8191327247407931654200) (lf 16712081639) (lf 16712081639)) (lf 3449251))) (node (node (node (lf 1597587) (lf 981902375571374166) (lf 1597587) (lf 1597587)) (node (lf 1333096278577676296) (lf 1071938082556772360) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 14832738501) (lf 999906875724562454) (lf 14832738501) (lf 14832738501)) (lf 16577781975)) (node (node (lf 1187975) (lf 8855401024664405458996) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 882806686598234120) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 7305793446681575456800) (lf 122609976631495) (lf 122609976631495)) (lf 3277083)) (node (node (lf 14497022112) (lf 125358956118106) (lf 14497022112) (lf 14497022112)) (node (lf 1107989974220161190) (lf 7969732107153134878732) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826977) (lf 8191237165519779430438) (lf 1826977) (lf 1826977)) (lf 3457357)) (node (node (lf 1319071) (lf 1103483074781839396) (lf 1319071) (lf 1319071)) (node (lf 1613893) (lf 7969741118750436147220) (lf 1613893) (lf 1613893)) (lf 1941733) (lf 1116978478555529244))) (node (node (node (lf 13221601413) (lf 112160655638556) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 792718200033984520) (lf 1417261) (lf 1417261)) (node (lf 1974417) (lf 7969732114849716273178) (lf 1974417) (lf 1974417)) (lf 1810621)) (node (node (lf 10805715085) (lf 100064014434358) (lf 10805715085) (lf 10805715085)) (node (lf 12282405043) (lf 972886377069330440) (lf 12282405043) (lf 12282405043)) (node (lf 14564384981) (lf 7010555471708161441828) (lf 14564384981) (lf 14564384981)) (lf 3457321)) (node (node (lf 18143888236557) (lf 116556688949320) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414162721943142426) (lf 7969786150348663422988) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1876069) (lf 7010591507102250238000) (lf 1876069) (lf 1876069)) (lf 3342681)) (node (node (lf 15235080355) (lf 1103489672657010736) (lf 15235080355) (lf 15235080355)) (node (lf 954875284410613892) (lf 8191246162823429537812) (lf 954875284410613892) (lf 954875284410613892)) (lf 13503584176538181550126) (lf 12214951990))) (node (node (node (lf 221195) (lf 810742499382820908) (lf 221195) (lf 221195)) (node (lf 130304007577765) (lf 999887084514967560) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 8191210137324945391642) (lf 14430134419) (lf 14430134419)) (lf 3293443)) (node (node (lf 945853788618653843) (lf 131953878499386) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 101716973740197) (lf 7453151215494289850380) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610379350171) (lf 7969876235535350530084) (lf 122610379350171) (lf 122610379350171)) (lf 3473717)) (node (node (lf 103914386137229) (lf 1035945570495938646) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685107357) (lf 792714901499068436) (lf 12685107357) (lf 12685107357)) (node (lf 13208400242012120989734) (lf 8191327243009885143088) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3539301)) (node (node (lf 125905692565637) (lf 1103503967784779846) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023044291) (lf 828752495148040214) (lf 127008023044291) (lf 127008023044291)) (lf 811059) (lf 14630469643)))) (node (node (node (node (lf 1106053) (lf 981896874993221643) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 693635708220506120) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981896882577490058) (lf 972874282441244694) (lf 981896882577490058) (lf 981896882577490058)) (lf 8121147495)) (node (node (lf 7526974222789667537028) (lf 102266661453876) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 828755793682972680) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834291348) (lf 7453250305681208459296) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3178773)) (node (node (lf 7822230220957683957892) (lf 119860995244116) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730988573316399126) (lf 6125039685380314759180) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826911) (lf 7305739406784581795878) (lf 1826911) (lf 1826911)) (lf 3195205)) (node (node (lf 12819112095) (lf 1103489670777962516) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 8191075026037589147668) (lf 5033730115) (lf 5033730115)) (node (lf 16644882660) (lf 8191237178713918963774) (lf 16644882660) (lf 16644882660)) (lf 3187075))) (node (node (node (lf 872488965) (lf 1080989262411497483) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 91262015422472) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15906480269) (lf 6051252716781923729434) (lf 15906480269) (lf 15906480269)) (lf 2039929)) (node (node (lf 1433739) (lf 102266795671606) (lf 1433739) (lf 1433739)) (node (lf 132503030849709) (lf 999900278654697480) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568621101266) (lf 6494001601647080685604) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3473693)) (node (node (lf 85231410240267290920763402) (lf 14630764634) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120639543) (lf 7231871351402665394188) (lf 8120639543) (lf 8120639543)) (node (lf 122060556402848) (lf 8191264187117543702566) (lf 122060556402848) (lf 122060556402848)) (lf 3391829)) (node (node (lf 2617548835) (lf 1103478676869480486) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 7305703368091958116372) (lf 55530505183301) (lf 55530505183301)) (lf 16175177933) (lf 918828887084204043))) (node (node (node (lf 882795696851353733) (lf 125354795368476) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 26941055082509) (lf 909811792090447880) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 7453232287984164061210) (lf 6107603027) (lf 6107603027)) (lf 8523604031)) (node (node (lf 1319057) (lf 954863185017077814) (lf 1319057) (lf 1319057)) (node (lf 12550856883) (lf 1071975465952673800) (lf 12550856883) (lf 12550856883)) (node (lf 1777879) (lf 7969786163542802956324) (lf 1777879) (lf 1777879)) (lf 3244331)) (node (node (lf 1279039888305635340) (lf 136347898544200) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 103916399648923) (lf 7453313345080875483148) (lf 103916399648923) (lf 103916399648923)) (node (lf 1603336999258325028) (lf 7969822198936891752496) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490139)) (node (node (lf 1351717) (lf 1103503966308384816) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 909811792090447894) (lf 1630279) (lf 1630279)) (lf 131957436235950) (lf 954865381221548043))) (node (node (node (lf 1269899) (lf 102266124582956) (lf 1269899) (lf 1269899)) (node (lf 130303739076749) (lf 828752495148040200) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 7969903251635556663322) (lf 1744981) (lf 1744981)) (lf 3211529)) (node (node (lf 10182981046450943836164) (lf 13690830920) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916265447589) (lf 738667307118805004) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610245001371) (lf 8191246171619522560036) (lf 122610245001371) (lf 122610245001371)) (lf 3408183)) (node (node (lf 8117414157133615939732) (lf 134700106678280) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 851282596235411612) (lf 999880487445118996) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 16577847527) (lf 7453340390867895566392) (lf 16577847527) (lf 16577847527)) (lf 3539303)) (node (node (lf 1026915284114751620) (lf 1103512765085892696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035945575395639430) (lf 972867685371379734) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2007267) (lf 15435874315)))) (node (node (node (node (lf 1597573) (lf 1117004866834595916) (lf 1597573) (lf 1597573)) (node (lf 3825606695) (lf 792714901499052040) (lf 3825606695) (lf 3825606695)) (node (lf 182524098199564) (lf 909828284765110294) (lf 182524098199564) (lf 182524098199564)) (lf 8523800663)) (node (node (lf 139275) (lf 117659824472116) (lf 139275) (lf 139275)) (node (lf 12819243183) (lf 828759092217905160) (lf 12819243183) (lf 12819243183)) (node (lf 52232775720983) (lf 7453277327278972731424) (lf 52232775720983) (lf 52232775720983)) (lf 3211543)) (node (node (lf 84023517546408279781031942) (lf 136353669906516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505339063) (lf 7305631306099873546252) (lf 135802505339063) (lf 135802505339063)) (node (lf 12913148743045081579550) (lf 8781478932684030279718) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3260743)) (node (node (lf 14966841503) (lf 134704670638102) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 7305649324896429572116) (lf 13624713411) (lf 13624713411)) (node (lf 16040681643) (lf 8191327250706466537534) (lf 16040681643) (lf 16040681643)) (lf 3383707))) (node (node (node (lf 1409392645) (lf 1117024658043895920) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 107756703105032) (lf 11745468587) (lf 11745468587)) (node (lf 6375989323) (lf 7305631313796454940698) (lf 6375989323) (lf 6375989323)) (lf 16712130745)) (node (node (lf 783713206245867654) (lf 116560447045686) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 1080961229026328720) (lf 909831583300042760) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1777753) (lf 7453232293481722200100) (lf 1777753) (lf 1777753)) (lf 3211553)) (node (node (lf 120409073901723) (lf 15301853284) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622839) (lf 8191102043237306908684) (lf 16711622839) (lf 16711622839)) (node (lf 1876195) (lf 7305703380186586021930) (lf 1876195) (lf 1876195)) (lf 3539285)) (node (node (lf 6644097059) (lf 1103492970520854566) (lf 6644097059) (lf 6644097059)) (node (lf 117111747289283) (lf 7969822183543728963604) (lf 117111747289283) (lf 117111747289283)) (lf 15906480301) (lf 1080958476085461003))) (node (node (node (lf 319495) (lf 10470015004) (lf 319495) (lf 319495)) (node (lf 103915728511147) (lf 765699900402040840) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107586627) (lf 7453277323980437848090) (lf 6107586627) (lf 6107586627)) (lf 1040497)) (node (node (lf 1812111379) (lf 1116992771602710582) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 6051198665889813790732) (lf 12550824083) (lf 12550824083)) (node (lf 16711885013) (lf 7231952429390097743908) (lf 16711885013) (lf 16711885013)) (lf 3440941)) (node (node (lf 103914654638235) (lf 9150566957436944203852) (lf 103914654638235) (lf 103914654638235)) (node (lf 102816351084699) (lf 7969849200743446724620) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906676901) (lf 7305793455477668479024) (lf 15906676901) (lf 15906676901)) (lf 3318163)) (node (node (lf 3557072901) (lf 1103503966845255736) (lf 3557072901) (lf 3557072901)) (node (lf 56630151028807) (lf 792721498568917014) (lf 56630151028807) (lf 56630151028807)) (lf 16175194289) (lf 1105992))) (node (node (node (lf 42334217805837) (lf 119858310889516) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 909817289648668680) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1531272257522515988) (lf 6789140497428692369440) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3178765)) (node (node (lf 99516339626131) (lf 15301640264) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 882782497342144524) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999920078253801626) (lf 8781623046772594769956) (lf 999920078253801626) (lf 999920078253801626)) (lf 3391803)) (node (node (lf 1302559) (lf 134701314785288) (lf 1302559) (lf 1302559)) (node (lf 11732412989545260630046) (lf 7231817312605183361044) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16577781927) (lf 8191237175415384080440) (lf 16577781927) (lf 16577781927)) (lf 3482023)) (node (node (lf 1368103) (lf 720652908340805640) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 855775192826560534) (lf 48933166948361) (lf 48933166948361)) (lf 2023635) (lf 16644104312))))) (node (node (node (node (node (lf 548869) (lf 1138814) (lf 548869) (lf 548869)) (node (lf 127005338427555) (lf 828739301008310280) (lf 127005338427555) (lf 127005338427555)) (node (lf 1477229061188648968) (lf 999890383049900054) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 1108019663920054450)) (node (node (lf 95117487743109) (lf 11543756844) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719399) (lf 855775192826560520) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237829) (lf 6494001599448057430048) (lf 121510599237829) (lf 121510599237829)) (lf 3326221)) (node (node (lf 14295474325) (lf 116561923440716) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 6272586616372495335436) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 7231916401692590342182) (lf 14832853149) (lf 14832853149)) (lf 3162431)) (node (node (lf 2080595991) (lf 134703730999304) (lf 2080595991) (lf 2080595991)) (node (lf 860289795624386718) (lf 6051252713483388846100) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9076870067985174806694) (lf 8781541992974418231352) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3252619))) (node (node (node (lf 1335435) (lf 1117009264881107028) (lf 1335435) (lf 1335435)) (node (lf 3825508361) (lf 909808493555515400) (lf 3825508361) (lf 3825508361)) (node (lf 15906480331) (lf 972881979022753814) (lf 15906480331) (lf 15906480331)) (lf 16712130791)) (node (node (lf 647215) (lf 136351522422836) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 972874282441244680) (lf 12819226791) (lf 12819226791)) (node (lf 119311441748167) (lf 7305766425083811184672) (lf 119311441748167) (lf 119311441748167)) (lf 3162395)) (node (node (lf 12349341844) (lf 131955757547606) (lf 12349341844) (lf 12349341844)) (node (lf 1107989974287311026) (lf 7010501415318493364236) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1827037) (lf 7305793449980110340134) (lf 1827037) (lf 1827037)) (lf 3162443)) (node (node (lf 158331889238032) (lf 1103489671583268896) (lf 158331889238032) (lf 158331889238032)) (node (lf 15235342531) (lf 7231871355800711905300) (lf 15235342531) (lf 15235342531)) (node (lf 129757540335786) (lf 8191327255104513048646) (lf 129757540335786) (lf 129757540335786)) (lf 918820094950866972))) (node (node (node (lf 4630814725) (lf 9150404801462079504412) (lf 4630814725) (lf 4630814725)) (node (lf 12550791339) (lf 720660604922314760) (lf 12550791339) (lf 12550791339)) (node (lf 1974477) (lf 7231862351899992031258) (lf 1974477) (lf 1974477)) (lf 2007229)) (node (node (lf 2214731785) (lf 131953610063926) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 972885277557686280) (lf 3691421747) (lf 3691421747)) (node (lf 1549287205854937160) (lf 7453250307880231714852) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3260711)) (node (node (lf 8043618172539877081226) (lf 16107159664) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 32439015923739) (lf 7231916387398939181068) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007331) (lf 7453367404769078444074) (lf 15504007331) (lf 15504007331)) (lf 3211609)) (node (node (lf 15235063971) (lf 1103492970789290026) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311429) (lf 8191237155624174780436) (lf 125907840311429) (lf 125907840311429)) (lf 13503521126143398363182) (lf 98964502642699))) (node (node (node (lf 4899086345) (lf 6715425585324827770924) (lf 4899086345) (lf 4899086345)) (node (lf 103915460059277) (lf 891800691847462920) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916691) (lf 8191183115727181119514) (lf 14295916691) (lf 14295916691)) (lf 3227907)) (node (node (lf 14161191059) (lf 119859250413626) (lf 14161191059) (lf 14161191059)) (node (lf 11363446580124630417428) (lf 7010429357724455305228) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1558297154224275482) (lf 7453340379872779288612) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3375413)) (node (node (lf 88521223348365) (lf 9150611997831264501844) (lf 88521223348365) (lf 88521223348365)) (node (lf 855786745484361882) (lf 8191327223218675843084) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 13208400242012121219142) (lf 7969885249331675054128) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424613)) (node (node (lf 125906229436579) (lf 1103503967650562116) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 747687700647411734) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 974947) (lf 14362001415)))) (node (node (node (node (lf 286739) (lf 136348502523976) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 972854491231649800) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980291) (lf 882802288551657494) (lf 13758980291) (lf 13758980291)) (lf 2007221)) (node (node (lf 112711552835717) (lf 8412535051706494795828) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 972868784883023880) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406036) (lf 7453232291282698944544) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260687)) (node (node (lf 99516339626117) (lf 136353133035596) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307581975) (lf 7453178237092054122508) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804045) (lf 8781442903887011250214) (lf 14832804045) (lf 14832804045)) (lf 3309887)) (node (node (lf 6375596055) (lf 1103463281961631756) (lf 6375596055) (lf 6375596055)) (node (lf 105015575691422) (lf 7231844334202947633172) (lf 105015575691422) (lf 105015575691422)) (node (lf 16712081637) (lf 8781623057767711047736) (lf 16712081637) (lf 16712081637)) (lf 3473785))) (node (node (node (lf 1597603) (lf 1117010364392734806) (lf 1597603) (lf 1597603)) (node (lf 1333096279248764936) (lf 84664140349448) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 15906480325) (lf 999907975236206614) (lf 15906480325) (lf 15906480325)) (lf 16577781943)) (node (node (lf 1302673) (lf 9150548929844295155764) (lf 1302673) (lf 1302673)) (node (lf 3288719405) (lf 891813885987192840) (lf 3288719405) (lf 3288719405)) (node (lf 135804653068487) (lf 7969876233336327274528) (lf 135804653068487) (lf 135804653068487)) (lf 3293467)) (node (node (lf 118759605141652) (lf 126458467762266) (lf 118759605141652) (lf 118759605141652)) (node (lf 1515577) (lf 8191093036038052151308) (lf 1515577) (lf 1515577)) (node (lf 1810649) (lf 7453376409769309945894) (lf 1810649) (lf 1810649)) (lf 3490125)) (node (node (lf 1319069) (lf 1103489671851704356) (lf 1319069) (lf 1319069)) (node (lf 42336097181763) (lf 8191102047635353419796) (lf 42336097181763) (lf 42336097181763)) (lf 1941709) (lf 85770362912779))) (node (node (node (lf 11074183301) (lf 116558702215196) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 828746997589819400) (lf 26941055131685) (lf 26941055131685)) (node (lf 16107798672) (lf 6789149501329412243482) (lf 16107798672) (lf 16107798672)) (lf 134156258083004)) (node (node (lf 11879456909) (lf 7896125297933001785398) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 999907975236206600) (lf 12550840499) (lf 12550840499)) (node (lf 136903762043093) (lf 7231916400593078714404) (lf 136903762043093) (lf 136903762043093)) (lf 3522857)) (node (node (lf 15944730714125) (lf 117656200593480) (lf 15944730714125) (lf 15944730714125)) (node (lf 105016045559979) (lf 7010591487311040937996) (lf 105016045559979) (lf 105016045559979)) (node (lf 195719848542276) (lf 7231952435987167510576) (lf 195719848542276) (lf 195719848542276)) (lf 3359067)) (node (node (lf 12013887651) (lf 1103490772168654896) (lf 12013887651) (lf 12013887651)) (node (lf 1026932878448541828) (lf 8191264177221939052564) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16175194343) (lf 12482723851))) (node (node (node (lf 352267) (lf 100067101294636) (lf 352267) (lf 352267)) (node (lf 103915728511117) (lf 747687700647411720) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569923) (lf 7453367395972985421850) (lf 14698569923) (lf 14698569923)) (lf 3318163)) (node (node (lf 1220629) (lf 136351925076026) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 7969660049559096819724) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510733373595) (lf 8781532974780047196196) (lf 121510733373595) (lf 121510733373595)) (lf 3506485)) (node (node (lf 121506572181645) (lf 1117010363788755030) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058221) (lf 882786895388655636) (lf 12685058221) (lf 12685058221)) (node (lf 16040911075) (lf 8781623053369664536624) (lf 16040911075) (lf 16040911075)) (lf 3359079)) (node (node (lf 125906229436549) (lf 1103512763877933126) (lf 125906229436549) (lf 125906229436549)) (node (lf 117661100425350) (lf 882795691481792534) (lf 117661100425350) (lf 117661100425350)) (lf 679987) (lf 15301640203)))) (node (node (node (node (lf 1138821) (lf 1026932874287022156) (lf 1138821) (lf 1138821)) (node (lf 3288653861) (lf 720657306387382280) (lf 3288653861) (lf 3288653861)) (node (lf 1679437) (lf 999895880608120854) (lf 1679437) (lf 1679437)) (lf 8121147479)) (node (node (lf 7527046280383705464964) (lf 12080185396) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 891806189405683720) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 7969759139746015428640) (lf 1761367) (lf 1761367)) (lf 3195157)) (node (node (lf 10256632915856606773254) (lf 125358553464916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091763) (lf 6493974566855176880140) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909938767) (lf 7453313359374526644262) (lf 52232909938767) (lf 52232909938767)) (lf 3162439)) (node (node (lf 14966595743) (lf 1103490770289606676) (lf 14966595743) (lf 14966595743)) (node (lf 6644342851) (lf 6125057704176870785044) (lf 6644342851) (lf 6644342851)) (node (lf 16644964582) (lf 7969885257028256448574) (lf 16644964582) (lf 16644964582)) (lf 3219847))) (node (node (node (lf 1409359877) (lf 125352782102539) (lf 1409359877) (lf 1409359877)) (node (lf 10994466657705893576714) (lf 96760244649992) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130305886822541) (lf 6125039693076896153626) (lf 130305886822541) (lf 130305886822541)) (lf 8120901689)) (node (node (lf 1302663) (lf 837769594705231926) (lf 1302663) (lf 1302663)) (node (lf 132503030833297) (lf 1071957873766367240) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108004270019068102) (lf 6789149506826970382372) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3490077)) (node (node (lf 85232590831888008332066826) (lf 126459138850916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639541) (lf 7305658327697637818380) (lf 8120639541) (lf 8120639541)) (node (lf 1859683) (lf 8781559997477323096102) (lf 1859683) (lf 1859683)) (lf 3424597)) (node (node (lf 2885984291) (lf 1103483074916057126) (lf 2885984291) (lf 2885984291)) (node (lf 55531042054213) (lf 7453277320681902964756) (lf 55531042054213) (lf 55531042054213)) (lf 16175177901) (lf 954857688062918700))) (node (node (node (lf 1105927) (lf 126454307012636) (lf 1105927) (lf 1105927)) (node (lf 1351104630041640972) (lf 972862187813158920) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5704933443) (lf 7969741122048971030554) (lf 5704933443) (lf 5704933443)) (lf 69826438225983)) (node (node (lf 1450129) (lf 8486466144289054965814) (lf 1450129) (lf 1450129)) (node (lf 12282388643) (lf 666609712141336588) (lf 12282388643) (lf 12282388643)) (node (lf 16711885015) (lf 8191147092427720228900) (lf 16711885015) (lf 16711885015)) (lf 3260715)) (node (node (lf 1279038238836817932) (lf 9150539935839179931724) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 103916399583387) (lf 8191183108030599725068) (lf 103916399583387) (lf 103916399583387)) (node (lf 195719848296484) (lf 8781478938181588418608) (lf 195719848296484) (lf 195719848296484)) (lf 3539291)) (node (node (lf 3557072931) (lf 1103512762401538096) (lf 3557072931) (lf 3557072931)) (node (lf 43435608825923) (lf 972862187813158934) (lf 43435608825923) (lf 43435608825923)) (lf 1974385) (lf 963872583899070522))) (node (node (node (lf 1400971) (lf 11543314476) (lf 1400971) (lf 1400971)) (node (lf 6936768500368374268044) (lf 855774093314916360) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933972369429) (lf 8191327230915257237530) (lf 48933972369429) (lf 48933972369429)) (lf 3227913)) (node (node (lf 10182981059645083369476) (lf 14227767368) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103916265447573) (lf 747674506507763724) (lf 103916265447573) (lf 103916265447573)) (node (lf 120410684874907) (lf 8781541981979301953572) (lf 120410684874907) (lf 120410684874907)) (lf 3473719)) (node (node (lf 8117414157133615939724) (lf 16441851912) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564735) (lf 6051225691885624573972) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 7969849224932702535736) (lf 16040911047) (lf 16040911047)) (lf 3285391)) (node (node (lf 1026919682161262724) (lf 666609712007053320) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933166964805) (lf 999889283538255894) (lf 48933166964805) (lf 48933166964805)) (lf 2007251) (lf 15436177510)))) (node (node (node (node (lf 1204359) (lf 1117004865827602443) (lf 1204359) (lf 1204359)) (node (lf 3288653833) (lf 828743699054886920) (lf 3288653833) (lf 3288653833)) (node (lf 1495237412451287052) (lf 972878680487821334) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 8523800631)) (node (node (lf 253969) (lf 119858847760436) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 855780690384781320) (lf 16040468655) (lf 16040468655)) (node (lf 48934106488855) (lf 7969786161343779700768) (lf 48934106488855) (lf 48934106488855)) (lf 3227927)) (node (node (lf 12416458901) (lf 14228111444) (lf 12416458901) (lf 12416458901)) (node (lf 135802102669479) (lf 7453205258689818394636) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967070935) (lf 7305766428382346068006) (lf 14967070935) (lf 14967070935)) (lf 3342663)) (node (node (lf 999903581619609754) (lf 1103490770692259866) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 14161584323) (lf 7453223277486374420500) (lf 14161584323) (lf 14161584323)) (node (lf 15235375275) (lf 8781650082664010203198) (lf 15235375275) (lf 15235375275)) (lf 85770966892555))) (node (node (node (lf 2483134469) (lf 131950456062064) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 108856348950536) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 7453205266386399789082) (lf 7449731147) (lf 7449731147)) (lf 16711884985)) (node (node (lf 1187857) (lf 117659958689846) (lf 1187857) (lf 1187857)) (node (lf 1080961229026328720) (lf 972881979022753800) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106603593) (lf 7969741127546529169444) (lf 48934106603593) (lf 48934106603593)) (lf 3244321)) (node (node (lf 6862900449933387776138) (lf 131956831289446) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622837) (lf 7305676342096147333132) (lf 16711622837) (lf 16711622837)) (node (lf 15369789635) (lf 7453277332776530870314) (lf 15369789635) (lf 15369789635)) (lf 3359063)) (node (node (lf 6644129827) (lf 1103500667102363686) (lf 6644129827) (lf 6644129827)) (node (lf 125907840311491) (lf 7305766418486741418004) (lf 125907840311491) (lf 125907840311491)) (lf 1957999) (lf 94566456066059))) (node (node (node (lf 581639) (lf 1116978477548503068) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 792721498568917000) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586579) (lf 7969786158045244817434) (lf 6107586579) (lf 6107586579)) (lf 991345)) (node (node (lf 1812127763) (lf 12482838586) (lf 1812127763) (lf 1812127763)) (node (lf 6863008549520194945170) (lf 6124985642184786214924) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2040025) (lf 7305739405685070168100) (lf 2040025) (lf 2040025)) (lf 3457325)) (node (node (lf 86322065875085) (lf 9150611993433217990732) (lf 86322065875085) (lf 86322065875085)) (node (lf 855787295844221098) (lf 8781505939988143390732) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15369543845) (lf 7453367408067613327408) (lf 15369543845) (lf 15369543845)) (lf 3342687)) (node (node (lf 6778429477) (lf 1103512762938409016) (lf 6778429477) (lf 6778429477)) (node (lf 56630687899719) (lf 882793492458504214) (lf 56630687899719) (lf 56630687899719)) (lf 1974509) (lf 589835))) (node (node (node (lf 80999653353768227677749252) (lf 125355869110316) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 972867685371379720) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1531270608053633044) (lf 7231862355198526914592) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195149)) (node (node (lf 117108525670547) (lf 15435874376) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 909804095509020684) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 990912328639266970) (lf 6789167522324991524902) (lf 990912328639266970) (lf 990912328639266970)) (lf 3440955)) (node (node (lf 2214846491) (lf 134701985955848) (lf 2214846491) (lf 2214846491)) (node (lf 11732696719070564040734) (lf 7305604288900155785236) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15503777959) (lf 8781532985775163473976) (lf 15503777959) (lf 15503777959)) (lf 3359091)) (node (node (lf 3691372583) (lf 738667307118723080) (lf 3691372583) (lf 3691372583)) (node (lf 1477229061188665412) (lf 882796790993436694) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 2023603) (lf 16643981323))))))
set_option maxRecDepth 524288 in
private def p26784 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1741878e6e815302a46ac468b8abe0f3a1f1c11f178102a605483e31a1634045468c55180601bc1a280c90312037c3628eb50d5604e409a868b191e052c5d58e8d009201bc144823b047206cc0db824d1c9e32f2345c14909c201640378289019a1ab436a87870d3e1a2c69a8119092e3b22345c0c900b20a2434546ad80de01cc11d8239036e09347238cbc8d171b5436987870f2e1a7c3458ec502311aae06f818901920d1403782890d561aa435687870f2e1ddc34c86bd0dae08ec11c81b3000a06dc1268cbd00961b6464781a30296393c5d546d9809601cc0668e1b01262eac0a480f305c207c2362c18900b20a24737869f0f0e1c2c74743e39d7a3b04149806d03121c247638d3e815335640548eb51d7a342c6808a8d18aa2ce4144806f068a032401a825104721b643ae868500fe05340a78c8f023e2eaa054cec31ab201b40c480a91a1634045468c0316720a241a2805904a208e474886d481530624036805d05263b2c5528d3f18262d2c1a281b901be030401a823b0daa1b4c3c387970cce1a7c362868b0026047410280a907220f8c24b85631aca0fd603183f49d970a4c0c4806d1d8e1c261a281b904761b4c3cb87091d1d3b260cb85249d8f087c54c4ec58a2e02a26accd211ab2087c55e4ec398aa3b0652a821f18b93afe11d8e6b9cd61ab275ec30f1826087c5204ebb81aa113a387c75d0e1d3ae610e822115493ade6a9821f15613ad675a8c030616345a75ac30f06123072353c7950d4d3ace03580c504aa00fc03f411781b6045a758c07503363a72757c1c103e93ab614d82c09d5723b44a38379118d1a3e34780a89c87390c0414ea980de392a753c30f0cd53a9638b86729cc701847314ea3882e113a718c0d70d191ca638c871b8f2e1ca2346c077053202f215bc2b701791a260548e310231001e05486890d1a1e543c386730e3601a400383e49d43035c74fc061053602f274ec0d70179372e2f28dca9d3708ec00781349d3302fc05e4e97806a020a336c059007206dc336823a8d271a4c0544e9580b20462749c0af01760ae23ccc68901511e063cc87810be13a463c3869f1cdd3a3e1a2837c9d1b1b4c3cb86bd034d3a2e3bb86c103491c363bb870c9d1302bc05d8e609d0f093415c4e8584d63a0e2f282c29d0338cc3554e7f8eba1b6273ec1c304f91c7e388871e9cf7177416048618cb62182721ce43015139e602582631cef070c0f84e758d1602a234bc03700b2031c0a580690d2e03ca739c1c11c5d39c602c80c100fe01a433b86809cdf037c08b4235868a08d270bc0611c2d39b603782348dd31e6437446fd8f321bf2715c059018e06047154e6b8eee1b5a734c0af1cc1399e0ce85349ccb1b643ae86849cc715fc1f94e618bca0b0272fc57f1b7d397603980cf04d6391a336c6d900261d743364e5b8536083272cc6ed0d9b1df43664e178536385a348c69101511cd63cc87349caf0b241724e5585920d2a729c2c905c5394616583790695386e0668e1a8d2f1a5c3cb86749c9f0be40f84e4985923922368c7950da139363c386c48cef1e1c33b4e4b80b602a4718811c9c930b8c6fe834a8df71e7437d46e98dd20b8a33fc7970cfd1b262f886c90ec5391e02580929c8b1e5c3694e438d121e5433e4e418d1a02a271fc7870e3538f61cc84a107d538ee02d866a8dcb1b940544e3980b6045a71bc079017938d671880a88cd719ac0544e338f0e1a7a718c69f0f0e1a32335c66b0d1d1b9634882b30cdf19bc3724e1b80e6059c70d469b8f2a1a6a717c2a700c20c6c10646a18eee1ab2335c66b0d42045a716c187022d38ae08b86638cc61a6a714c7970d511c5e3ca87169c4f0a741c6472b8d5a1ddc395414380ea050a712c1950719388e05486890cc7198c710c6bb03491b1e35087770d8d387e3cb86969c3b179415e46c98f3a1dfa0fdc66f0d9107ce0f9801b03f5386e02480929c3301841538e178382083270ac0af01620e32709c65b110d1be600e838b805e07c20a3c075028d0e261c580bb071119c633886f89bfb37f437d4e118c1a133c3204e0f839607343034e0d8266054a705c0ef025138263cc86e89c0b183c7024e078c420f7c2514e05859a0bfa701c1c700611bce3ce86f29c031824167833f05fd37fe306846109a21444083848e9bfb1e743734dfb88aa11f26fcc2c704020c426fbc44d01791cde3c687368e9f1d3c3ce86b09beb1d543b087029be71ccc6f8c79d0e9d37be06982b89bdb128c399873f8f3a1cfa6f5c6b30dd71e343754de98546092a6f3c4bf1bcb114c23d4de3803200b41e64de1838a070c1b24ddf838609841254ddd87461052383c36b06c90fc63ca870687df018c1f8862d07dd376e3bb86a09bb3018c1f8857b8ae215ec3034dd786d20b3c17e41c7838a071c30344b38c5a12cc6eac06307e1374e03183ee9ba317ec30084b49b9f22141b588ee9b9b16642c986270c81372e06982c09b9303e40f180309b8f0a7c2ea441580f2105225cc4b90bfa12ca6e2c5310c9d370e293864e9b8312d4259862d1b7d36f603c839d1b7936fe031839b07e136f621184149b7707bc0f380309b73144c3274db78392092a3b2c7990ec936d6285864e8f371e743cd4db381d605026cfc46508ce00c2692cd9f1b3215946924db183920a8410a4daf88b213926d6c3df07fd) (q (ReplayFast.packedGroup 6 0xd1e1a38d0b18ba34fc552805d03720a346e48c9d0436334c7378d65182539be025803b006e357c5db84310abe0be41e7802f03ed359606f80c702fe01b473780690ce61a6c393866102320e441f0c49707c2374c6b24e6f80da05fc06f8cd3018e39bc6b58123176e052c710869b0e4e198408c8391092e374c1eb8d649cdf0ff41fd8d5f1aca012c7654de185da07da6e4c9d1019a086c6e48cd28f2b046436382048db30ddc066879486ef177c3274347868e3b1c680434781520a1436c805d0372034410b821f14fa261c52a804b04ee0d1c0b78de106ee08da6f0c04b02de03441268093012e05b4737437794aa290402589871c8e024c3b3816d1bc239aa0b7c0d102de10cc04a434794aa289c1978a41050a052c0bf80dd0a2e0d1c1a180cb14fa012c068806f1cd608dc1268097034610c435f8ac50d3238cc02281191c5a199c31283769cd71b541c48e33060e38b26acc30706811dfe01783ce8efb1824327474382321a6c34a46d982e631521cbc4a102390dde1cb83768da70aac2ea469782323a0409b45c98eba172213bc173043e1a5c534821f043a06e413b811f1d6d09de14286d3046e39fc3428277018a2832369c25114191a5e10f8a69019a087c10b89871b9229f228bc1351cd608ea22bc50f0c9d0dde07980f51ca6115c33486e684f71b4c04a4277941a3564513803d00fd08ce13d864b04ed05a602580cd04e605a4049417381521df46478a8d0452345c065828506ee05cc59c8ed504a2053401a807f180619f4761869682e72a341148d17044a32f406589bd050a012c0b9824d04662eac17c81f30aba3b3c0b6816f0c9d08ce02c817f00de052c06e80370db2068c11986bf0d76198433b8699072201a407a83b108ea34a40dfc55f07a105ce68b8cbd06ee05cc0df8bab1806145c34bc1231a65145e0bf8ec31c4106fe65e81731a2e01640bf806f01ba3b34699863f18061a5c76c869b0d4e1b443938e2d0ef22f0409b82370c4a0f6c28b8459068e06fc25187430efd3b660bf8e208d2f00dc03486970ce60b8434d8e7106813b36025817f1c421b4411b81b31db20ff41fd8ecd1a513b6601b80dd00d21a5c33a82e11c3e07dc07a855f08f234a20b9c14902e53b0e34d8ec31c5905ce02589bd01a205ca76bc0df02fe1a0433e8e330d4e38e409a830706860e1a76ac0cb167209440a6817f175600f4769c07f1d161a0a768c55f03e53b3e06880929d9b34bc765c55f08623b161cd83ce9d87037c34d86d10ef208e411b862509320d1c0df83110ce217c2760c0d10862025a75fc39b07a13af673f82369d3716c413e4e97807e06dc721c07f1cca08da3bece43167209440628a8d006a08a468b811f024a300c5d58d33030e037c0a7807f0efa1a0434c8e331d2b03d425f81189ce30c1c7384e9182d205ac3274e719c5a300a727c3a1073e181a21bc04b04ea10dc04b4e4784ea391a721c0cd137a2a341128cbd1b9337240b4816b0c9e012c13a8e3d8b5e025a6e4c04b019a05ce049817301291e7637986e68657053c1954799823e35623cbc21f14a91e56369844e865703743624323864617fc195478d823e345a36cc17f0db11e1e0358e428cdb01bc33644b3896612d23c2c1091b911b1614786c4846b01bc11a4783887a38f234bc0dd0d2d1df60358e70822f060408b477b80c63a723bcc1811d291dde0358e968ecf013c727406980b201a209ac06d0269020e0358082810b01ac042423780de08da09bc06d026d04e6036813887cf017c1f3407f80d601fa206c07108190f9602f83e487d7017c1f543e980be0fa2102c05d0409047602d811c8233016c08c411b80b6046a205c071081502060358080847701bc11d423980de08e23a0c78d0e811d863c687668ccf1e1c33347498f0e1d2234cc7870d311c9e3ca87988cc31e5433047138f2a1c9a382c7130e091bc638986f08dc71c4c37146cf8e261b3a35cc7130d711d563b087548e871d843a1473b8ec21cea397c7610e5d1c963b087248d6f1d8435b47738efa1dca396c77d0e591c8e3be87228ed31df43b446698f3a19a23b7c79d0edd1c46388877a8ebf1c443af474d8e221d323aec75d0ef11d6e3bb875a8e971ddc3a546c18eee1b02332c7970cc91c563cb87148be31e142f8477f8f0617c2334c77f0be1004e33480128ccf199c00946658cca004a330c66100253a3e1a28189051e0df2716c0df00b638b25e0c17f1781396e0308e5a9c2318a47084e0186d238026f4c0771bd1377e03b8dde813701cc04d409780e6025a180c60f06010c0e3078302841b0184106421580c20852108c0610421083e030820e84270184109424b80ee092a6dbc0771b6d123e306848e812b01cc04a409380e6024a04cc073013115863058560892b183424a44918c1a1242246c60d0919124e306849285ff183c17f43058c1e0c1217ec60f05f9190630486409b6701d46d9414180ea050209fc075027d051603a814487e7018c1f94dd78c1e375a746c3a31ba536c60308db09cdf10d43274e4784e6193a6acca27029e28325e0c06d01ba052c09a470b8a9200c2384c2570dda1b7e3be86de8db3052c35646d3886a37120b9c5bd04e636d20b8c1730c9a05c2362c06f03120d1475f81348d5b068c354c06f0d821af43bb87970dae1aa474d469f8daa1e1c34f86ab8312) (ReplayFast.packedGroup 6 0xbf202ec0a90366017405f80a11532031c0608c951682271c10d8169198d028602e81b3015205bc06080a107022c3a050c05d02de030406380a1036602a411c8b1f0656047c1108b5486570cac13b8b5a865706e41a2823b0daa38cc355832a847301740b780c7036602a411c821b0d8a386c13589b30db108e605482390d511b1636b8c828d5305bc0d9805d014202a410d86a901ba1b1436b8ce68d8b06e41a2823b0daa38cc35586c5029239745f946a98dae2e7a272c2711c790176054827700b90f8e22a84e480bb1aa402e81b307c608846a1470d82920b8407943e380ba31646a281b30d5202a410d8cc70dae2d043bc89bd07c600d434e867f0e1a02024dec14d023e32523bcccc70dae2d0462c8bb101ba053c3bc83e28f33106c39786ee8ef300d434e8ddb0cfe387c33c807f010203cc07a8069049a0b841d981f30abe351a36bc0cf1d091aa602e8a988cdb0b3417e43e38d56302a02ec0a904ee01721ebc0d71cc109de06b877884730a740678e6080bb08e4634805d031a2f5202ec16f047202a40d9838118d20f5c06b8b0f006a0a340dc83e30442318c10d8c4b04ee0be414681b917aa0c3c02e8237049a07cc2af8c6f02460ff463a405d851a06e4037805d0daa39147198e4d1cea046c102849707b6158c1f98c7084ef30fc587828d03722e040a8827687af31a41108c63161e00d414681b901a6047c1eb83e380d219cc36886d7046d0f5e587803517022f5414681b900de017418780db1c721a743518ddb0cca07ec347839107ae26f41024381819e086c7428c4a847302a406b866d02de06cc110821b051a06e40548239070235d45ad803507c632a40a681a50d7a19fc04084170d510f8e1f1814f04ef09dc36bc24d1d050e0605481b302de086c11c828d03720d1411d86d50dae38cc36086ab07022bfc5f18517829a06921c0c1b3051a06e41a2823b0daa38cc35580a902de086c11c832b0442047c60e432b95fe0cac5b9423984723a146734239851a06e41a2823b0daa38cc3558e8517e505ae2d785a682d305a472e826b009605ac1618d0b012d05be0d980a90702295406b8a41053a0a340dc816f16722ac20b7c0df030e0a7414681b902de283428b8a69029a08e228bc799157905be06f8187053a0a340dc816f0473145c1a18e6b175505be6018a69130e08e40a5827104de289c024816f0c9d300e55e8149032a01cc4c3829d017a005413d826f01252eae7438236957b065414e828d0372061c06f851706860e1c1838abd1c592ce66098abd8d3a0ae4722824d046d0e061c08a54937b158c6ea8c708f1b0a7c15c466d8312061c612438183660a340dc8abd068a08ec36a8e330d56290211cc149012629a4024814b144d06ce0548d0103660a7411c80d71c4108e605480d701523154546866d167206cc11c8c8f02fe0e0414e80c1006a01640368e7b1a6e0ae4126807f0cfa1c9c2228d35033a3b5c601470d882e1ab606b86a98bca113a11cc0a91a0219b459c81b301a60a747108c5504722a32353c5390aa908e61c080c1032a034c14e80350572093403f86810cfa38cc3688239068639c41c34381853a05346e58c8e83672a343368b390182340462a8d21051e0d140c486ad0d5206cc0d28c8e836702a40698c551a0219b459c8a8d006a3484356828f0182359465e86a70cfa0204339806900fe09340d98bab07020ae20d9c6a70d2a037419580f301ea06cc17083b303e2014c69446ad98aa3404546866d167203044de80a9029a053c6478bab01a61e3465e8381057209b613682691b890e066908189068a0a3c02c829f1a6e1c3408f8eb50702195c356470d9a420624147806d0e1a34bc347478d844e1e32697c29f1a6e1114356c52d1a6919b605480cf0ef231546808e43191e3484147866d151a031c1a2817f0d5919b605480cf0cda1de614e8e608cdb02a4067814918aa390c647814b17560124049824d151a031c0bf8e5d197a00e468081b700b201b4690828f068a08d436a8e450cee38cc73a80690cda037c601466d9a0219b41c883d71a5e374c24b87791805390e05489bd0db3033c36c46a7868a0a3c35386d11c86003c11d4e43868a062409a46d98bca0b0c298826f0db138861488e7b1a6d05ce14e8172969706745a54dab8baa357e2a185a69aa70e4c1f24d0b8b6a193a0b9c19d1d3902a60b98d0b01523ae46a94d3f834a020464ec67f0d79317672783d098270c347164bb789c23b225a5c2ab0179274629e85a68cc31a6434043e18b56169a0b9c1730152087c10e8ab0868f36ac2228da881530d1c0548d0b18ba34fc5a5828d0372274464e817f029a030c6b28cd3154a00d413b824d07c22edc17c81f30abe048c6af8d6b07fa390c03443e1851a06e40a68035018605fc036805d01ba388434d86610e4e0f846094e4381863a2c33c43e187220f843bc4d6584a63a5a4e8cd3f18ba2d2c55289d1023e2eda4e8c28d0372053c13b824d01ba00d406089d10436334c0928c131ad6061c3cb85170d020d0c04080d5082e113c2ef81af1b8a0bd41ba47978cee1a647198e9500d109de01a80c11c8502a61a380a902e609dc3cb821f1ac939be16483489acb2a645208287037235926e4c50f091d359606f817f141a09440a682370a2e0d0c735427782e61e5c0b982771d8d05ce62a81731a01))) (q (q (ReplayFast.packedGroup 6 0x2f3c5788fa1887607fe0a681fe9f3f14a4516c52d025106f60308a1b017202b414a8287145a39ec50e41bb837a06ec3344a2b94563e7c2968a169f3f28ac0d08f9d8a5204a27cdc71d1c7e376c720800902313e6637686cd04593e5e30085fb096d3e5639287909f2716642cb853b0ac13e462af8b549eb318b47ac4f8f8a1e31a27c6c023002a183430583d113292ece10f8bb29773087c5dc4f8b83022b5a0dfc023002a06fa7c4c16d01253e1e03180611a2a17947a04c3d816e007c00a81611e560da408a41ff80d600d404086810cfa38cc39381ff1c7119860a88660961b2c3461e814f16392c360a8814b16193e1618782931c693e0e01180150b6a16cc1e74f818732102a7bfc1871dc93df605b801f028236e40a34f7b88aa11ec3998df109ce052c0d14f79817202dc1c74f7783be394a7bacf73142e27dc0a68a149ee73dcc4fe814f148d3dce0a8814b13f53dc60f085568cc3020433080f49edf0a541438ab70bba2a727a8c36d1ea13db629c854e9c0f114c7034f6b804600542ad83d09ed316ec3274f67893e2f9a4d9c39313653d96031806115163d8e65d82251a113d863148f589ebf085c10d8aa69a0334047104f5d80c62b542b28acc9eb70b1c0ef85391c42188c3644f5980c6118425b4f5787ae35b27aac62b0c813d4e522830f158107e600a80210b7216f40fc4e5d86e639727a8c507027605d27a7c3690c9d3d3612d82b89e97141c3274f499df2395a7a3c21f0436332a7a2c5bb03d6339c17e4f4380c62abc10d8cde9e83018c5578f3f843e354279ec015004207dc1b781f489df008c21284ef08290df60c1837c9e7718c40544e6587260fdc1f246af8afe3ba2215c42b0d430e7420a44f385160314720413589e6051a002ce0f0419000e1a28251000a04d4001800f1cc9001635786a11cfe1a0c11a800500fd3ce604980971b730db46dc4e65850a399279bc18701be047279ac3ab0c0d3cce05680ab073a01440184f3189ea3772797c28d04093cb60c6811c9e5705846a147938de21e4c31c474f80c2083c01380bc82ab1d3c0aa4f2988c23c9e31886069e4b11941e74de9867237a2791c46909f2348425d4f21876a153a78fc4630a5a14cc27d838119513c760ca8e969e370edc6474f198e5e1daa78bc53d047a168a78ac2d302020c0a789c4db1951361e026809a9abf01e403b8d5e9aff35fc55b83f91b0d3c465428d1307f23452680cd010ed93c3e03980770b7607ac13f4f0d89ba1902785c1db0aad3c26013820c9e0f137c3204ef79dee1bba782c5511e071da43764f01858e0b9277fc5091dfb133463445cb8b961d743484efb970e053456e4b4584a6093c5a24ccd964e09446664ef380f201d42818ef29df31bc439e4ef388c613fa2b7c56f0c0d2e363b4854e9633076c7104b0996123bcc5c6814f163130e637e86f496132c2461c4ef78e7611f277ac65b100d2dee314864096132dec0a88b089de7052c0a68ae69de3053c5904eef8c52135c3204eed8542072410744a38bce17ac25141cf839e07443034eeb80de0a143484ee98382083a773cd0b06e60252772c0df0d113b8e038843d0e4d3b8606280cb13f93b7e08483049dbb066476dc35b027d3b660698ed7832a02f276ac5e505753b360e1824a9d97197c4a34ec9902e3b1e4a4865d1289205e32f865b128d203674b80bd00ea0d92404c80d10120edc40b480d87720ecc40647798ef20f92761c5a90b5e105275cc06309713ade271840a9ccb094403f8e651cd93ad60c380df02693a5e03b82a301793a566ee8e8b8b5e168a743c0db01be2b62742c29d071d1a2602d86889d03036c0a78187026a3a0408c4e8380a600c2738c1b704a639b2735c5450c5e181a730c4a907e538d60c08e35023537a6166837105fd0cee1ad8de8858718ac19d864085770b0c05882ba9cbb144c048817a9c870cfc17f4e3d9a320c2c6024e218a72154270dc76f0ec5372e26f850d0a6935d619f810505fd3596284864e9a8f14242464d4588d213ea6a1c0e3027d34de151838e9a6b118c2464d2f89b232a2690c3a31ba90f4e2db859287970f2c00e83d29a17034404b4d018de20b8a673c6030ac1331e3a9872d083d32a62818463091d32561678364991f1cd43b2854f0bd611ea641c3b9083d13ae28c84ea98e307ac1814c6f88c21242634c461091d318e166830098b30f0c2b04c558c620c9a625c2430e0d30fe29e85a0984b141420884f8983b150429f80309827118c27c42b7856a0ada605c36b0c9d300e083848e97e703c40ab4be38e621b8c12b4bd98df61ac25eac2430b452f4e121835e869b0b241a64bb180e201ac20e4bab88aa13a25cfc071087e1c9a5c0c50509fd2dce1cd8dd296b7013404a4b5585f2013c0fb4b4196aa061c5a04b5596aa2f4c0c78c6c96ab06340c4819117b12d060c5818918512ce60cb8b1f81aa02f257fc15100fd0df6144837c957b183c30581f6944f150c2d049d185121a44387837c938f031420c80410f0d26f6286817a936700ec1fc83e70ef33a94034470b8db2359c1fe8d5c8db30fe41fd8d608daf16f421c46c589e636ca355c18d061e38e2354c4690a02147c27c438181c6064c0ac813e865707cc0fa82d105fd08e62d689d0836704fc0a180eb09f105be2a5870a82d309bc32740a9874e0e9430340a186e2) (ReplayFast.packedGroup 6 0x18c51280c716e201845d480b9015a015c1a1836b06a20afc5df8bb5061e27420ffc0c703fd121e5e6881d0242018c0118015090e2b5441283cd082e108c2188a091776306c6c08b53031e10f40318aaf0182018468a8c1b00ae14cc651864f187a07fc6304a098046005441283cd08462b542438bcd103a048428a8a09143e28e455884a10c9e30f426a8a4f09fa138c4164a09904a20740908061037e28242508bfb04362fb2504c023002a0f3441fc44709aa137c413c711105d209640e8489104a14cc5c548258342049a388c65b0cbe20fa243c81d004600542438710903b008c00a8825103a209c5048a29885a14241e64a0980c620a64148aaf07fa35e2414c3fb07ee2ab2413c81d104a018c5de8ab31b062d5c1fc8d7a903b209409085151d72140428487e9103a208c28c8828903b048428a8eb9104a142c284850d004600541e68827003e282408a833f0fd20be4030845308fa1cec3c88a29103a0ecc5638d2b043633b2514c6170c71209e00f80151452045419f8827104213144174a2980c628a451283fd178528a61fd83f7144528260318a2917960fe45e241ff81be07fa412c1211b1607e45048d5907f620945158bb8904b145403088251759362e0908d590a2a018c0308d8b104a2ea26c5c12103f2356428a80631b1620945da4d8b843e28226bec21f1a61356650481f900c2356468c821f1aa93566031806107f63d0468a4a098242145475c806314122abc559849b0fd128260908a09145714544124a098242145475c8063144a284c36cc4a10fd1048609081f981720f5a090c12103f228241fd83f900c228ac695821f0db128ae515812103f228241fd8061004235646aa8d0d1f22086c66a4d59945604840fc8a0907f601840108d591a323e441128cbe9ab3087c0fc4bcf83c22ebe1758aa99e06155a504c1f90242018c50480611a6202e4554821f175d2aa60908063141228ac0fc80611a62360c0108f91043633ca504ca2b024207e4504852d155204b256ac0ad085e3e0c2274aa983f20ff4515812100422aa45e78ad51f222ad25e7c5e500c60184010870b1a123e445484aa983f20ff409080b900c62aa456a8baf87ae1c2a56ac06300c22b2e10f8d26955328ac0fc80211f222ad45544827898612fc4134ab5855a087c7b24aa980c601844088d091523086c6684a0980c6369c6c283fd175e368a388c50b079907e65158121156a14b40968a2b02422ad40fc87109077294c41cc36b027d1c4638880ad089e149c031883910762f3c6528a0b07ee282241dc0ad089e01840108bcd194a28042f28f91140a085c4ff48398e2202b4227852d0a4e018c030805700460054035883912fa2a2c51a8a5b07ee17942ed8377093e030c5448a8315220bdc1e7828b0886163c6ac8e3490731c44056844f00c6008456588391f2217946108a7a907302b4227801500460f3c0108f910bca176c2c4858f155220e432d883a95531594554821715012b2e296852700c62f3c2f285db06ee35f417b8ad5158615945654ad580c60fdc56a8aa29afb2f3c296852700c617942ed837705ee35f455083f7154535f603d806b00c6015c1438ee115aa2b0c51e8a651596127c0c084430d123e6c00883ea95ab01ec770806300420fdc0208a3f14ce060456a8ed3049a09543b38a7a95ab02dc031801f002a05240a6811514a61b146a34711815a113c2eb852d0a4e018c0308057159a26245218a8f14d606046528a0f00d6030c2f285db154e3d7456a828708861a4c38885c6994b02b400a8ee71a1616462db864e83f328ac0908ab50b2207e2633c0ad002a3e225e7c063131226141fb898283f307e45e78a7f00c22a3c05c83d7042e2a9a5e7c1f9088e02e40318bcf14f6319c1eb8aa298cf018403182171515308610b8aa2979f0fdc53c8061151202e405682c1042e2a820fcc0b7003e005401082f903f21d9c55e8dc306e604546a3846108c614923d8c0b9004209341258c2113fe093c5014591804228ac7c88bcd085e10c4211844702422ad429680b900c6007c00a83d71b860bdc5e7836d06d604541e18ca50f6216443f48c6704aa29ec519849f14fd3296031806100ae2a8c5418aa714be28dc5528a050302127c038843b01863e1454f8351069e2934549828d1dc92f3e5158bcd085e048455a84231b860bdc2238bce98cf018c5078a0b093e27e2610c25104aa29c25e7c0b71e562f3c24283c3170214942c8cf591ec216425e7c0b90046007c00a802107a204541b9824b04712f3601180150c1a182c1e84ab580c62b4c55a8acf07ee2b245d7c82516af008c00a842d09160f32412c11f0a69048651581210a52048c55a4811817202b41604809901220441da88248947128c2b3412194562d5c0904ba1815a177c213844e96af0fe4031852917410486515852916ae048c0908ca496af018c5ab8ba1824636125abc52f09b62d5a5cacd9504ee358a5abcb57024635f25c2c44f0b7216625abc0c700c2015c011801507a20f3430585b9082e108c218864f024630f46338d1b1842362c5ab80df030e3e82515c06314563e7c5e64b75843e2ed2515ca2b07f20fec7cf8f8d00c2015c5e88baf16ea2f1c299852f172a3e942178423179e2e147be84f9090606fc10d8ba09f4b008c00a8fa389b60f325e7c0df0302031c20b84230862)) (q (ReplayFast.packedGroup 6 0x1e7c09484bd09b6135426f87a90f561eb422986170c721e3c3c487230e7e0ffc25283b30762036c0ad866503762cda15fc0430242031c01b86bd0cfe018c05682bf0d2a2bfc040824d082e113c7c387110e861f4e55a87b795223d923a1c01500420bd40f84711817202b415c469580c602e40308b37043e0f5c5a442bf817202dc056806300c2007c0a48151161a2cdc09f821f06d60afa343c04308f3031c0d342bf85722d220dec0b70292007c0318121008603d458681410a0205445a981bd15aa2d841fe8ab116c506f603189910c9d03d60a5814900c602dc056801f002a0254285843101ea06f40a082bf13c21eea15fc0ad002a0254214850b00c60ff415f85f713d614a427c42bf815a005404a850b0f7506f6031899f0f7503d60568149002a024c0a580b700c6018400f827306d604fc624821b18a5010e0318121017202b400a8985155e28fc06d81bd00862b3407a8a670302046471986bf0a5e11e406180cb14162a8c3dd826f1dce111c15f44798a5e018c51f8181130a069434381510f76282a0adc15102b510de056801504c6024a11dc06f037219920adc0c3010103d60318043024a2b32042c6310659010e0318023002a010c23a847915860f3407a80f30a160212079c4bd1c1502167b58063130a193c0318a3f01b6018454580b7003e1edc08c869d1c8a0214529813f0e220d0c1ab8abb152e0a4c0dc823a810b018c51f80db02321a7470f867f004600541e68417010a10c4505408581b600f4740814f010a03cc1a1824d05c20dd207ac04308ea008c00a806308f22b0c1e684171ed628fc06d80ef0172052428980f5141600f421b815b14a605e40c3837302321a7433f8081018a209221bc063141603bc533817b01861a1a0adc063130a057432740f58046005421883cc8087018c25e80ef016e007c41086951416010c529814102b604a2021c06301de208434a8a0b097a261405680150086025404985bd01ea10cc21b882d0266302c3eb44378b7a3e3c411813318161f4a07ac7ab1f1e1ea2021c063147e036c0c381190d3a387c34a8a0b097a03bc0a480f5008a010c5618a7b025202b421b8063130a3a4234ac063147e036c34a8a53030e1d0c40e4695807a018c51f80db00c22a2c05c80b7003e05040a3814901ea1a5434c869b0d021aac08c8abb013e06041ad807f14ce2a5c1268251104b37bc5514821897a018c65488210a3e12e240ec03d029e03d2388c0b7003e1c423dbc063147e02dc00f818d030e2aec529871182ba0d4409f469380460054514468780c628fc0c080db00c22a2c05c80b700ae1a1c0d286bf0d7a38cc71481170d560c1c55d838706860d445e08a528d0f018c0a88a0b016e02b4031801f002a05240a5883b0125121e0a88d3e837b048424380ef037a04a40318aaf0c7e1c443fe41bd8242018c51f848714ce018454584470bca2a8c0de8307061e3de455d448780c628fc2968533159e127456641bd80c628fc0568057002a060406581171c661afc0d2814902a2025450541b38c02124a090c487103a04840d985330246285a0d9c121090e20742998a608243282424381b3103a04840318185037a260450f8aaf155a11041c9852f0f6e1a1c50387bb18ce05b41b78b748d0f1a1c0568057003e01ac06180410d263dbc149828d089e2aac54a8417010205240a68edd149d1ede0318aaf1472128422080b90e3e0fac2b185650f6e2ada0dec487103a018c0de812314491eee32780ad086a329422741bd903a14bc0de84df107d1ee6056844f0b6620220dec121103a06cc2438a09037a193c09189748f6f176c2ea47b192ee14bc31f8b6c837b06f40918a12837b128422081850f621edc17a80570c7e048c4fb81bd00d6030c34783411bb60c1c08d47b785ea0054010827303e11ec625085150c9611040c280ad002a18fc3d88ee7088e3e4a3d8c0b90f620f5c0918a1c8f63032c14387b10f6e048c51147b78c9602dc00f87b706e60dac1b78b75027e27dc50a806b1dc91ede3dc8825099a15843db83b70f751ec63d8836906da2dd450c825513ed2826243881d00c22a140918a1a890f20740318061090e282468a812317512db641f864e9413121c40e8063141214bc5b68bbb13b6193c5b88b7505f63d0a5bac01f002a136c08a4b71802a00841b9837103e23d0a5b6c0b900c6048c1eb8b74956318fc41f4a09815a177c2d7844e907f02b42ef8b84905f09540414487890e0fe409081b3103a20bc250883e907b14743af86a4905f30640918b6e890f20740d983f9090e048c1fc81b3015a0184689844f043e17946a74487815a01845d3844f0bca2eca0d9c81d004600547d18487103a048c0d94811830a063c51841b3824206cc40e84871412128431f8ab1088e1c4441e882f10223bfc0df8a1895632074558848696d7087c5714ab18c7e07e422385990abe2ac40308b57843e08945cb4ab180c22e8c515c21b1731282605c8a0907ae2db2504ca1300c2087c5b54169817202b40b482b89023175c0308a1b042e204450e482580c618042fd84ba8367121c40e8121024614bc0318bcd15aa193c2998023002a2e440d98fa283ff02dc00f814706da05020d9c063144a2dc4063818f00c22ea428a80b700ae105c2118431088e2f245758071087a00d40ff8b7f104a06cc0a48d3e904b) (ReplayFast.packedGroup 6 0x4942778293036a036c29484db063a0e4c02280a31012008c30587b9037d028e0c0841708520d3c0518441090e28421a7c06100ae0d3c541820314090d3e0c080db00c2032c2438a010d0a2842011c0ad002a3b9c011431d830201845448aa115920a1c06584a108821a22011c023082a191c404868b0a7a129427b831d062e181a149c0db015a018400a897b14b6297c14382930a5229b40c7844109421a2477084291dcd0a4e5d081bf8a5e193a0dac0db00ae0a4c1c981b5014e02940518441037e069c19dc52914d90a4e06d806100ae2a24532834f1541045e02183af01ee13bc0fc81bb024a048406d806100ae045c343843b073206d45448a6515422ae4143818101963a9a0dac0db00c2015c022829314b6297c5318287031a1aac187866b0d3a3b8470f8665047606d452e843714b10a4e02280db00c2015c0c0833b153e2a0c355830f05261a743358e1f0cca08ec06181b51526281453984379cf21c3421b433b8302036c030805701961b64543828906751b66065818101b6015c143866b0d3212842948f528d0f018402b8a69151a2a941a7c18101960a1c19dc1bf034d045e02183af01ee13bc0fc81bb024a048406d80b900c2015c010811714d22a345628aa503020e4c02280cb050e05a4714867f0cca08ec0da8a9914fa0d3c19d824b14aa0d0c0a58eb4869f09341318aff141907fe1a78dde822f06ec02183af01ee07e40928121017202dc0568057002a10ec1cc868703fe06f477384170db20e1c183871b0d3a045c7168a468e371c6c20646d98c8e192c056801506d63ce20ffc4ef024a036c030852909b607fc5448aa115920a1c2508a650d330604065868883ff192c3268439016e007c00a802110121a2c0ff8351094a13e409f83390c020dcc34ac1f10ac11a2e0778f7302e21ea41d987a68d0f010c0dd83af01ee13bc0fc812502421a1c29784db09be2db4321860b130610e440446878876036c0308529057e262c4bd897d12fe1a160c784a101960a1c34444ef89de0f6c0388685086610a421a89870c9d1a161ed87a109b60afc3d183b3130513be1ed806d00e201ac4b989fb141a13bc5d0864e87b701b4035806f017202dc00f802107b627ec501835704960dcc09f43db80da01c40568015037a3b9c2148a5482d31a740b48e74837f1afc35d8e330e4e05a61ed811881ef0ebc0dd8125008602b400a83f9037e03dc13889a70d0a3264272852f02d11a160308271043e322a07bc1bf00860fe409083af0376049406d80610d0a322c58a80f718f207e41128c868d0b02e41eb81bf075e06ec0908685024a087c06d8b17043603dc63d4685837e010c1fc83af0376049410f8c98837f0ebc297804307f204841d78685043e0604063803701b602e401180150a52136c3458687079a105c2238487017202b410d82c1037e2c8a343c18101b61a1c71986bf034a05441eb8b468d17060406380b9015a005413886871c661afc0d2821b029202540498447058227347238cce8d0f025c3558b9484e32f3413846858302031c02183f9024200dc1d780db00c214a426d84d509be1a143438097138209c46964687818e02b403080151c661afc0d28149012a024c2238435086226e47238f928d0b0ebc29481810242036c02180610d0a2cd469681510cc6025a342c3af0a520604090804300c2008c00a83cd082e111c2438b3d0942209a07bc0c1006e008c00a80210abe03dc1e781f50d32105c12686810eed17862398606875f048407783af02510ec60a8814b16210ebe2968eb900860ebc36c804307f602e40308d39043e3d5a1d7c121075e010c24f8e0b0a5a3ae43f443af824203bc09481210086036c05b80ad003e00542968eb915a6063c22084a1012e1a940d7875f0f561474270814114ae053c2718a0f15a210a404a4203807a01ac06d818102b6030c340867d1c66199c39382031c7109c656a80ad002a10c477386930c9d06ee1d885330376048204bc18f09420462021c0430a66025a021c121008606ee077812a808709c404b804303f22b545e681bb0abe3cf46e240f7802a00840df855f03ee11d417080f6857b095403f4271812e010c0fc806300c204943858d7d00c601841fe8aca81eb18042d140978086048403180f50d0e326c1d7809704e20af40568015012a018c4d4850d02d10af604b827100c626a42198168812f018c4d480b9015a005404980970a2605a42f082bc875f018c01b8b1d01820ebc342868100fe0934388468580c62f8406d8061191a38cc3558277194d0ebe0318b1d17c2036c0308c8d006e02e405b80ad003e0524586813f0686086c64082b9049a096c649806100c632340dc828d018201ac02b8023002a39b436a8e7f0cce1a1410d87771902105c1d7868b19591a1e02180f500c6018410f8c8c894b02e405b8351070d0ec609080ef024d06f605b80ad003e00540b28839012503d607a818100c60614617812101de3e720ddcab500c61eda07ac043024203bc05680150d0e1afc0dd80f50c963b9c2238431025206f404984df04e63e4a0dec0b9015a018c00a80211cba0dc415e81f10fa503d607a80c7006e018c03081bd180226ec06d8797057e34c20dec0ef043606f409482bf8a5e1eea0dec063002a008455e89b08377010c09080370d7a19fc077806300c2015c15f89bd037a)))) (q (q (ReplayFast.packedGroup 6 0x1b8c3b64ba7840215a25d0c02f08e52e660f08a0c972f02a41fa4b95902a155a5c5c46b1b752e16235860696eb37c42734a2f858e07645174b7186ca34dc1b04b6d8766379a5a3c72d0e712d1600d802f07992cde1df8560966b0cd444648d38662234a58ec337162f0cc44644aff95960d7a57ec6130c32185446d4af786c20d8c03b8aca95ab01d403b836295970b6c16e8030957b01d40398178956b0d040934ab18c160b6c2a08606954b07641714a9988c2133c246416980620b6c0b44a978092024a54ac5b718152a467818e2094db18bc2a3860694d3180c1af4a6781de055a532c50308c612346548a63873a297602883ce94ab244403e888694a718b43034a478a06118c522c053009e124a1d5c5b30755290630482d50c56181a51ec2d506cd28e6326850d02820d92404c3b9101128c61068586945f0cc41714a2980a60f42512c3b9191d03360668092944718a43034a1f8892024a50bcaeb09422bc250ac4530cd1284e16386230cd1284610083df1a11283616382e2941718bc1944a099dee3c02500c631096927f620f8f190aa927ee025809a93f318d43d349bb87523cd21d5c02f003a0eaa4cfc07d083d25f60f0807d04ad1a5637882e887570eac1ce869492e70f342b04971809602523cec3110f3a3c0241fc0f110771f5c42d48398ed61db4378873b106a0ba241bc27904fa012c41748358bde11fa417c0d1012920b630b892a904f077c710482587723792411c6270b0d20863168586903f24d432d8932903b00740fb481b8a161df240cc47f102b1cec3b544b189aa12c2409c0d70581204601882dd101711b4303480988aa2eac6f9847a8faf196c42e47d38c123b223e2c34d1bfa394a3dfc91f0cba246a3dec4470f591eee39b847e8f730edc6f347b79ba6161a3dac3c70f6307b42b047ad914a197445447ab832602f23d4c05b1c691e9e48f87a38cb624723d0c65b12791e7e07181148f2f229c3c1c65b1151000e14480028ef3030c7694777968a3332279c06b09e51d0e06381a4806f16c401b403f807e20ba398c2211e8d1cae2848f1e8e3718347944711835e372a386c29d1db11b6e06b8e1c807b00f457f44eb88b213aa11ac28f04690ec602f87828397072c1d840a38336028a0adc03d02b51b662d88f168d8b0dc46ba46ab81a23b9a272c0d109c91a4e060877688170b3c205468b8b5a30fa09ac19b026907fe15181fe8d0f0dbc7874591820a37a2243c19b0d8910de1508db6883b16ac2c885ad106a10dc243806b00e201bc2d8841d0f791a16036806f06991a063408a7d043e334a340c21704362a92335c58b0fe912a62548b728b2316b42d884370cd61cc4371865d0b2119ae21b8bb1090d198632e88048b2301ac03787bf106e13be0f08256883b078420e8256894b0704106441d8dc21cbc20e44878b5a121c2d78818890f121c2d785ab1035121e24385af1015121e24385b10b5e1ed2243c06d00e201ac03781e104ae1b7436d86eb0ec237c42a885570bd617b41db84e905d2197c07785af102a204c697881e886f16ac3e2865d0f8d102e1b4835e87b70a6c10943d983b608b471087650d95001e015801903ed00060038001001a1de21d8c31904210ebe0e08210869f3b0c2d1433b8c0a0ca218ec2cf06d20d8215fc0d101310af60dc8f2e8527013c08a427187623bc4620423b8a12123a101c6210c2e18744b841f98c6218bc1fa413581d604d20dec1c303e906ee280846309f506d60cd8d4282d3181c72781378a8e00c2090c5771ba9045e2af805303ea098413281be81ef3d8c10f8a9081bb0dbc7a240ad8b5e152420785a080af0ae42db82c0808714341b98590806f090c13c40238536083a00ac0610086008c00a803707f630140fc821f182900de0308977148628d41fb8a3d15aa07e451b86930c9e03dc10b8a32802b008c0dd8043024200541fc805701ba00dc29785290a6602b432782bf15aa2f7c6168afd018e06142ef8ea3090d03765e6899a80af14a4299806100ae03740c28c0703f2087c60b40dd80c2037202bc53300c2015c06ecbdb03f2087c5ee405787f2018402b80dd17fe07e410f8c0e81bb01841388af703f2087c57d4057818e00dc0308151090e3b4c20b824d0e221d0c02b821f044a2f9a02bc3f91f4a303a00ac5290a66008c0dd8043024225dc5188a451022045c0df801507b6015c4fc4015888202b400a82711dce06f451e8417085228bc1c98a4101ba052c271840b0e5604da02bc02312ee010c0dd8117037e14cc2948a45102211045188121007a030c0a88061146a015c0fc8a37050e39d433f82bd00fe28cc1268742822f192c3d840f78abe3cf2053c5f70be612ea022c45508f5008e1d781210376010c07b8023008a045c1d681251f4a105c0fc803d097a036c03080a714b62a340c080c302b610ec1cc86610d0219f43418e330e261b0404b8f7b0815029e03d8057014e297c5348ee1050e10ec1cc8169031e0cea0b4c057014e00f403d806b01b6007c3358169061e19fc11d8a63010229740a48edd1ee5029e01e806b01b6060406180a702b5045e09280db00c209c450689fd140201c421d81f9140a0a1c34c84a10a522842022c023008a0eba053c6810cfe38cc0b48119014e0f6410140a389ea0502022c4231f49008e07b83af0376048402181f9022e) (q (ReplayFast.packedGroup 6 0xf920e8c24b03a216827c4c1850e850e5e0c783969f0f03442148095003a10527c2c53d0b453e0e39a87209eff0c3c6bb4f7d8a862f5227dc5ff0bfa13ec3268360980714446014f7b81c2036c23e4669859219a27bcca850aca2aba70dce1b0ad52f4e1b58bd29ee7090c2054f6f97aa090c5344bd58b622f522c1c5831b453dae0fb81f51ecb0dbc1668f3d86720bfa647c5ab1e7902460488c8e999b0dc46664bb18a222ec23dac5bd0f6931662dc8c58806f0dac01b403f818a00fa01ec0c30079196628086589e3f0da478f4d358a0634d27b1c62b067a3c1a13dc0d104f527460c189d09ec3016c7cd4f5d83023b9a7acc06d1efd3d5e39c87691e153d4e3b285569e8f03c472b4f45821a3ca279cc36f0c9d3cae02883cc9bd737ac72b4f2989b608ea793c5a3086e161a787ca57189a086c62b4ef780e601e421c4ef39baa12da6f4cda71bd13bc64658333115136b66d6889e9be728043028c549b5b0ccc4604c4998922472001c0c5000535d622a847e9a8b3894093414788c6119c0a34c8d9a22086c55540159aea005261fc5411de12e163188b848407080c6464015802a14346f985b30c1639b4081c107035e136c29a8171026a123a00ac589002903fe31782090651005607f8015065e040c25e8c3e9893240c25f8928987f06bc0964c2d866e225a081c447002a34fc2868df30205291e32d8d3e8207182c2d98e6d1e56196c48e810309aa240c4a08f451252379c39c87231b59203e19b889883e307c43cdc1c11a6d195619b889e838b0b347354015802a03fe1b88c48802b111c30585b30a1a071425e879b187e195400a80fe8f37111c0e284bd0a1a37cc3cd8103835e182c2d98e6d0a7a040a3cdc60b0b6639b47954655838a196c32a8dff187903fe2d9853d1e523bcc6548d3500a205841e081bb0a4203fa32ac65b195a0712081c79b1d2219542ed81031e8d1e6e30585b31cda3c3c32a8ef681ff03fc6fb82450f2717442d1473f985a130426288f88cb3147c6a246558a6a13d40b84653809e07c20e2c5890389128e0d789bc8717041c78941c5838a16cc3058c3f06e20db44a48943101e18543c941c5888e0e2c79485b30c1630fc1b8836d0cb6194c231860b148e07c40e386110a7a16cc73b85a30b7e07140ea87971206250447786591ca619541bc86ed0dce23243b9873f0945194e00a8ef30a7a182c2b083c1079222143cb8903128223bc79c861b1ca61bb437387730e7e1964329865506f223246d384a39e4e24a41ef84a28cb3394c37386fb0f3639247378131046206ec2d185150b7e19627a3ce770b453ca62d9860b187e0dc41b6853d1e52158435087998bb61a2a1c5c53d0b660e2c2b084470b66182c61f836d1d2207543cc865b1e8b247448183b3121d1e66204837106da196c3cb88ef0f32243a1c5c44707153d0e0ee8e5287170eb42d9860b187e0dc41b6838b1dee10243cb865b11de22144878f390f331e647294f41878211942494f3d8b9e168a405c62d10153ce60ec88a69de316cc7784f0f8a7a3bdc5a6c5b30ac201445a64ef980f23c3a664c19d06c12d362d98ef912e52cb65968d41169a094c66a4b2d965a093c12a8b42965b2cb41288cc8901f22a444381d9101d3c9e2348f269e6b0a6414f85a29e5f0a641254f2b9e523b9477b438b80a60e2c1e64f299dca3a4278fc2cf05fd3c5e2d9853d0bba168a699cd3315a2087c6b54f0f873a00c277cc39d0ac13bde34585b30a7a372c778c01b005e25ca773c0db02313b961d584149dc30ea420a4ed98096342a769c1071cff136c24a4b8b8c1639fc3058de917153b0e1b88c3e9d6b02bc2924df39be616cc75a8ec18a7a158275acd750096111c6854ea79a6e3154153820e9d47237c1d988e09d2314f42d9868b0b4e070c6e54e7f859a3c9a73cc4130d1539b61b68c3e9c6b18bc6d38606901f22a472988f08f8b07643e247318e62203a70fc3371139387619b889a9bfb07641154df39aea35626f4c6311015372e2d385d1049503f607e80309b6f0b4416980309b4f0b5c6d34d59809a3b02398cd590e61369e16c80309b470aa41074d9591de0de44644d8b9a32338410d8ab29b03136c2474d7d9e2a0c0c16880309aeb0dcc624c5b3189135661128217150934fe4548337129106ae318846d05b2181a07fc5111b3e00c407f848e82f305ec0bc81ab028d34de3188328999b04141824cad9292329e48284c5123d1cc668187311539000602f8000994b238c1bc88bc993714343be4c9981ca039c3034c938b62193a647c5130dad12ee29184ba991b18544b64c8b911a0de444a4b17966a2c5a633cd551566087c68c4c618b620dcc61f4b17962e229a629c5b106e631263058c3f8a1a193a59ac337166930f648284c3125530be45e8333113530b647b84c31225109e213864e9833221c32e8882981f2aa41714c07816202bc1c74c0587360fd2406c44d1019203e53a8cb7043e332a00ac015101d2ffe3c5863897db0ee44874be1865e3c1a5efc33d1ddd2f762238ec897b724d45e6c65d12612f2e1db8f0a979300543ee4bc5889202f25e0c62d0c0e04de2a28136977b014c1e78bbb805e07d250aca150ec52ee62358e6a8cfb1c4c33e4bb59df211fa5d9cb750dcd1d6e347875b0a3921b60ef886c9763041c5d6c4dd091d2ea60f08f7104ae) (ReplayFast.packedGroup 6 0x16042c286069c63009400f8e3115e60a2c571828300223a72718ce31050600ac7e14e31803e2b7c0088e309e6f0a5425085651e6d3d86221843f15d62bb403c877a9cf72b9c734c18d15ad067614c819c93670a4411b43e98afe2b7a0fdc1fb05790c7e220831f15d5004600889f6863f111421e8af315da0ae61d181208023004456f80bb043e26ca0cec25b0db5065e06489f682fb110c5794011817627dc0088ee91cf5004656b857915e615fc575844313ee0ae40088af1033a065c0be42b993ee02bc05d820d0392070456e8225044e2b8c57282c10572015c2c6827f06de0d020bec31f15b5004657584a115e6158c0be830702361a9438f83e907d6019c00680111c760a2c1488ae31cd22b821f4c4a107d10c7e4fb80bb063e0c1c2528e7b95ba08944d9c3d715c50c7e4fb80c715ce02ec4c789b315ba08941138ae315ca39ec57982971ec22bac2bf820f1dda0c7c5708497204e01bc57884450f5139ee05780bb1cf53d860be829708863d842508af103362b64743806d1c753d867b087a900de3bae0068ae107d6158c77649b393ee031c05d81c1094a1abc7748aeb0ac615e4579844313662ba4029855f1ed53a86183820c9c9b0a247508ae28f2b0a6c1eb45cd853e39ea102c56305422b84037829b15c60aa4579805b05063bac393875d0d76173432b8af10a5a069c56d400f831a016c187800b1c82392c726800f0409002e004800b0f294116141829b053a2b7c57381b9061e3cde10286c71e6d410e39386bb0d221c3c183837d1d1e2b5c1a18ad91c761d0c06c9038a0830fec81fc52915dd40f606b8ae2a0770d0c81cc149027d40de0c182890e4d40d6037828f1c8138c6143828d15c638c457050338152374a741ce4f1d0540c605885d49cd30a84734502f843e27da816c22515b909ae1358d588adf15d42b7502b91860de447450298956129c303486f90de21d41bc8886a04f12b42578e0ea04b36544a4470786d61c1a57dd02504a6093c57d502595ea09445f55023923a216c07888a6a0430254119501f9bb6004a80ec60b0c1e07040fb501b81b638ea61ac06f1869406634e8e450469405e0248114a02b014408a50138d123d84808c01107c91c1e383819906bd403e0d68534a01b066c2768142a01705343bc4fed80363fb2804c32f1791294e2308a52957b04441b885111579401e19c8c629df701e403b83e096f316e477d427184e22de277dc50f07863bda6afc017004e07da61ac28f1c752e1e2d88d5e884301f42104b779b561692586c07300ee2c3413e4b159df62dda589cb13186a053c5c34b0d80e6005c03b80270b7607dc1194a05829e2c52447cb0d111d280e501900713fe093c502500784a2094c5394c9589120f42549c07700ea0dac1b14a7180ee01d41b48c949407280c538825515253e667cc82e6a00b00bc01682dea00716dc3be41b38a1e0f0c0d98c5884bf0dac12f829d06ca066405e500180ee01e411c47b18b760f243d84fff84860dac01b8ffd84fe033c04a4ffb8a82079462c4ff986ba181a7eccdd71e3e013c7ec4ff78cb624aa41fc337125103ce07986090c1a1e9a079cff701e606bc304883e9fef183c30487969347087c4d14ff588423c6678c85569fe717b417146e98dd21bd27f8c0c700d10ace32e82b29fdf014c0fb8fed805e0f427f5c44707953a967528f8c9fd303442274fe78a721b242a74fe5852a0a1c4eb4fe381a210c45ad4c2f831a3b9a469cc2f11a6226a7f0c6451fbf06b429185348f2717d432187929fbb16c47edc5430b453f66121824903e92e9e3118ba69cb339646fe4aa5858e188c1008331154a15a43b786e68147038c051477f80361dfa7ebc04901350b4616882fc9fab143c1e1848c9bd337a40184cc9833633227e9c4691dc13f4610082cb062128fe02c805b00be28fa7e7c05901920a143474fcd8c92192c0bb4021805e009c010801b06da2bfa7e5c4610c6212da6f6c6490c9a09f264eceff0a121334647c051091931b66f284531bd90d261bc82cb069130ee2a18c8e9727173c5134b8982fe06140c18c6c960b05440a58b0496ff183c30348eb928623ac1bc88c49637035429a4b0b9616053c0a58b1a96172c2c0a88c3a911f223c575487190e22b7a5bccaef170605345c9488f972205345bf487196f205345c4486790ce223c0ec887090cf077c0ed88668353030c0a8815b193a06a2784cf09017900e601c80689f9300a41e7407f806a01fa08cc0df02313f1e2e982450b453f160e7824a9f8715e41074fc189c205027dfc3a1079d3ef626d85349f77383c7874fb981ae113a7dbc49f098d3ed601a80689f6702bc2274fb180323ec21a5c2cb06952c1e037806d160d3ec601683ce9f5f00bc01682df1c9d347e68f8d15061e35ca68fc30d0616347a7c2c3730b62326a0e4c1c905420832333c5ad1f09116e719866708b63b9a5c0c41117013eb615482129f5703c47804fa99b6e00c407c82fe9d4f0da4181479b86720b343cd8ea69f4f0c44189818d02313e9630285ff0969071630781c49d4f0ce47534df59bea139a7d1c8a90662232a58fc19300ea2c7a7d0c193027d011e2da85bd0575004e1ca804700253e7e25784ad039d3e767078210863f072c1fa8b97005e0c7c1084f9b831e12747734e65888239927c7c077054202f27c6c43b0732))) (q (q (ReplayFast.packedGroup 6 0x2b6c112822915ba2b9409280ec832f008c1548af305422b8403782a715ce0a0c05a8061008e15f4103820515da09b45748393032d09b661d8320840b2bcc570806f0732065e2b18443032e27dc02c8001131e08941148add15ca027c57483f907ce38fc7348e40813f014c2af8de11d05008e0308047032e27dc02c80111c6e2bb4038809f15d610ec1cc82250452008c56e8ae515e63ba4739828b0ac62b9c56b818d1c8238fc1f383b120822bc204fc061002202f4014857f1ba9011e5718011013e09b456f80630d1a2b840dc85e5001e008c57986ad040a0aec023824d05321b0c72289b285330aec4fb821b057a2b74110830704d22b943be859903d60d02136c29b0afe1d3a04fc5e5013e3ab456f409f8bca2bac4fb831f15da0c8457483f915d6179418f8aed06422ba41c9802315e6110c10289f700b20f9c71f827704da0b045738adb0532031c04f43218846113a136c5e513ee263c10d82bb04da2b7218fcaeb00462bcc22185e5040a27dc1cc831f018e2b6c19083e70e32391416082bb0532093457081b913650c864fb83fb0a662bba18fc07100462bcc14a8aeb088617944fb805904ee0b0415d8299049a39ec570869103723af214fc2990581085614c8f4c840b1e5456f85630b9a2bcc2b28aeb1a4217943568dbf0576003c36b41fb9c1e083a08ec28b1c8100ce102813e801700cc571829b051e01bc7c580c7060e01840088ad700161ea461a8e8700ea3ac43bd8a168017035c14d80111ec23a7c0058af280670a3c0378f8b018e0c1c0308059000200441128add2086070408e803300d207ec5748053042900ce0308001006600ec57482159df2397c576843b15d50476339811d07e208161a1837c83f70fe41fe831f15d62bbc578857f1cc1047600080110ce619e41f886c11d1e1d0c81c8ad881db110c145819701da2b84037813915de0fec7398ae715ae127c0c6901281db3bb409c40e99a42375434583a70b26177c2d0409f95c2060c81a4023804627dc00f8ae30bb6027a011c01f15c600440118138813f027c10f8ade813f02c42bc85d4813b0e6c0904023855215e43a7401f853e0f5a007c50b089d00360c28ee2801700a403c8aed0876048457540018022009400f802d07d22bac0118ad90002110c220843b15e62bc457684f5082a2f14154829f01d22b7a000c00b15e20004006809d15be0fa45758ad71c62027c1028af30aca003c0768ae6813f003404e8adf00162bc41f48aeb15ae036404f819715c63cb414f8299023a2bcc57086a30aca07ea102c00d013a2b7c56b8e3101b20aac1528ae715c206341878ea8801b002c57883e915d6003456b40ed853a03a68178ae2813b03a456b809d05362b8c0cb82a715ce063410240e9813a0a84570806f1c620a6c571819715ae016c1538ae7031a1c9c35d80e915b603ae0c681a681d32b5c0058af107d22bac074849f0a562bba074c09d05362b8c0cb8ad7054e2b9c0c682a115c201bc71880d90056409a04ec00b15e2000674c83e915d62b5c00f802516722b6c0c089f70002003624f903e8003002c578802315b20fa45758ad71c620364344800100e20fe45768ae909ea36f2005c02b00162b7c04e82a71d42002c56f809d054e2b5c0c783e915d612840118ad901d603a471880d90056263c1cb86a50e3e3a64725806f00e200345708aed07d6158c10a859f0642181a04ecae707d22bac06c8ad7013a0e5c352871f1c66002c56f818f0942016c71880ed1c9640d477540ed832e2b8c14d8e98813b002c56f904715c6065c1838ad7031e00ac10882050419002e8178ae307d22bac1a78af30aca1b1c56b818f0942008c56c8e31002203b4037809d00162b84007830715ce0d6c1c340eda05e2b8c1f48aeb069e2bcc2b280ed0d8f0fa45758ad701b20a6414e8ae115ce0c3c363839681db3a64076434fa05e2b8c56b818f07d22bac2508e3101b20a7c74c868900de01c4570859d15d903b656b8e31031e0fa457584a101b21a22011c02301da2bcc00f802500220a7c74e402395c6008c09cd02f15bd03b60118adf15ae03b41a78ae3032e04e44fb830f16d62b9a1a7c0ed07d22bac0118adf0aca2b5c14c829d15c22b9c0dc9045061e3cdc24f903f15e103b674c8ad700462b7c09c830f15ce03b4008838e82730fa47148aea81db0fa4575844315ae061c0368e3101b20c1c74c8e3a804700ac09c80ed032e008c57140ed826204e4076802b1f860d3a076c3e915d6007c012802b0022110c2208af315e20aa410a80bd05b203b4238846d1d6904e609883e915d6007c012802b002204e41538e99041a0c1c16c80ed08e211b41a78441017a3ad457841398272065c824c79515c504e657385730af204e41f48aeb15e638a6221834f95ae01b40c380d91c6238ea09cc3e915d62bcc2218ad7030e01b402d8e3101b200b4183904715c6065c0e48e7515c238a41a2813909c20d3a1f4cad707d2412456f830f15ce27dc1838011071e2dae14e8b6aa09315fc8244f2d95ae007c01280111e5941260168dd49e5b05cc06b8ae71d3e0c3c56f43e993ee3cb4571802d1baa087c1f44f2d95ae0364016904905360a7414c8adf15ce2b846e98dd5092e158c79686c78d8e0af2824c02500221dea823c29b00563a82813ce4b1f870c1c1084e99803e00940088e988b0b) (ReplayFast.packedGroup 6 0x69e26a8a2d0026125c0bf80c7158e2c0408c8e330d7e069a563c52d00261354094805903721aa424b837306de3e1c133827304de405c7f180d9158e01b46a08cd51ad6358460a81b7203e0462563c0c702fe069c11286bf17ea2a6e7198118862f0c5c42e401389aa28b43548497148604646ed8013141e099c1398a9b036e29fa009ca4301be016c0368373141e3e1c1398fe315a229fc0098ac6945b06e426a86a9092e0dcc1b7824d145a05340bf85170ef21afc01a8e33168704645214a2d8a5a135424b8a2d17ca29ac08c869d1bb619fc33c86931c72105c18c8caf08320fe46598ddd19610c666f1901483730dcc1b7836b049a135474e8c950a5a06e477f431786f221120dccfe308c2191c0968ea1188e118424b8063095e36fc1cd8a53025a03ec18b83191cc2383c0e781b88633009c03b82df063206e664b8b0116ba2d0c0dc8b3a992f3a7c64b8a4317ca00d48054c97823238cc35f85171956325c0dc8c909d4304b40da80fb08c23a842578dbf0736018c5298ea7004e0b7c18c8f911e1d3a9e07d86471cc2172c7dd4ea188c2311e7438e310681294e2308a530ae2311a74fc189030e309a74ec4611a8d1aa626a851f0d5211a474cc4b5097218b46904e8f8186020a0fdc60303f512ce28f84b29d0f18a425b44b388d212ca18bc317071139ee6df8f969ce740ac49e4e6995ba13fa732c6190c262362730c0fb021600c228bc17f0a2d294e3068a529c9b01bc7e740038312000a725c43b1f012eb62848bac8d2f044c34b428d8b7a0a3208ec36f02391e3606b878c9c77151c7e34e3981823ed2718c4d11f9538b614e8e249c57126c7324e2980c23e3a101c6350405304e2818c1293ef05644fb4b938b562e4a583c06b160d32762308c9c9c0b142473f41178386045a701c2d90651372e2d58dca92e716cc4b947b78c4e1eda081c50d020528e62808a388407184c10144bb8c6212ea536c2d714d936b66d689328b97013c70145178186145a08cc187023101fe128807e82c7066474b40238336038c0b18022867717f419d41918322195c2e54de1854e084a5c6c53909822e326e0c10d1df936e62678b388c4b18941ef8539040215aa6dac6231fa131b61db8c6c971b2e346f24d7d8a122ce2097c107025d300e26d8c02992b136c64a4d658b7a302a673c539174d32562308dc11a8d321e26a84b898e318346b24b8d971a1ce2634c5390acd317658d844e82a703c40a94c519de22522623c62d096d303e19c8fa902123812604c91f01e221725f4c5a70b420a942ea4afb8a1e123257cc05119292b6656c8afb15f12e2e12481d285d30b241744a9195220baa0fdc32706520a9c0fd4b6b85fa17fc3204b3988c231a42468051079e0e6c25b4af3859a2e2a578c5af1b7112062d68ec083e31be42408da703e12bbe365822c95db0b2c3c04aeb87aa12da574ce050cda04247574ae783c21d947048ff30aa12b960b783e095c706040d245f18a7218842f84ae18592303a56fc5791f592b7609f8145033613e256dc37119352b6603d8afb17d209546044ad780a2317252fc3791209296e21e8eb68d3f05dc0248174837306e434f8234942f038c0a0482f809220ba4fbc0e3032605024e8c04901290a66324864d053226ce6738302931f11c42378dba904b183c6db86068857169c215827e8f2b00bc12582a501591dee0ef852b05d51d3e3a7877b14be086c643477b844a085c52d474f98f6296410f8c788e8700ac00c81f48daf16c4121836b04fd16d62da8db48d8f173c7be45d18ba202f2361c36f1b6e0c0a357c3b90a9d1a5e302860103de0f24181864b0ac11736166833902120c022cfc2cd06723152295cf030aa510a626a83f10412082c276842908d60fb425b44ed859a0ce462a84d50cda375c1c6848b8c9a3f7a214c33908521206027812a885300c407c8f6a87e30b3419c8d3687d3375c70a43e786de31c21cbc57f1a410df603c8061055202f21a7c5fd0c0a0c9a192c60b1ed10c7e2db85bd089d0af62d5868b1f7e1682150c0f11e92120214cc3c10792122c6be428d8a0a09b63078f38840f16ec2b0420581be1a5a0cbc4c1104905f62d882430b4d04e6208816a823b07a4089830281db180c2fd832481332944628821b188d011e1558ed68023032c08e400b88520262004c3410c7e04a2000c00113ee002456f8287052a0a3410d8ae315e62b8456e85dd04b60aea004c001001602ac00880091c9a2b9a004c0ed13ed00060238ae313ee087c56f804715c600044fb902d0382002c058820f0d5e15e40be8aea800327dc000800915be03b6076831b15ca08a482440ed801627dc70c8add044a40f2019c2cf1d4d002600580ed13ed0006005903d000227dc112821f00122b740e08ade8013002c05889f7043e083456f400195ce002c81e813900da2b64004830715ae063400589f70002004406a8adb1c7238ac35181490e1e00ca09cc30715ae063400580bf13ee01643938e410d7638cc56b818d001602fc4fb80590002004406a80d715b62b8c71689d115b240ec3a140ed843e40f2023c0d70017011c0058138804713b40a0400b808e27dc4c7800b15d615fc7318dd5074e008c1d78b85039608a45724023a05a27da005c9f7032e011c00583af2059002e4fb819700460aa457982a115c20a9c57380470016)) (q (ReplayFast.packedGroup 6 0x62623084d1091a36fc718415388c23bf42688e311cc20e6c246414f802e3f22009c02d003a0452001c1a7036e0624323836b06de1aa400184bd0026053c0d386370005053e0a78e9d193a20043fe81531639069e1b58013031206dc133864706de0dcc3548003097a053c77f80ef1d3a3274325824d05ca1b9c37d81a7050e216c499880103b90a1e17286e70df6196c42e893502660d341188dbd0b4d099e16282c705921c6c45a41dd92921ff40998e551b2a054e38d81531b4d06de0ee81b7002509766ea8f9683bb004c00184bd0c06294a0dbc003097a39ec74e418986de191c1b586a9000612f4009814f0f2d054e1cd8e30829f3a7477f84610c523a1c1cd8dd50b1615c45298d7d19322f7c16f81cf1b7a05aa08dc93d0cba24e2009c003097a191c08d8013029e18a425c8fa5015237542c687be829f1e9c009c003023612f43268eb91636191c325801302a618a425c8fa51ba202a40a781210b41054e009836b06de0dcc35480030236062425e864d0a6a068475c8b1b049a077412e8a0102a6373c40088a7204602f470681b70d660cbc3758f4682a7131446f8897026603c419b8deb02a509760ee8267098a237c44b88b904ba2412139c5d3144d099e1338948831312f4326853510a6227c0c48933098a23ea0c4c0f111ce12f43148eef17be0cbc08f8389118224d47a384b506f21bbc2288a210e7623ec1fe847e8237000c08d8bdf031232b211ac4c51209062608d8bdf0d52207c08d8bdf031211543d3418982362f7c3d3818902362f7c28a837306de20ec32d8ec90266408c22384e71206243c3a883b30f75077642d84c51095062608d8bdf051d046e354836b0a2a000c25e849706e60dbc1268287023606240ee8849112a239c471823501e21154377873b08fe197447684471d45077618b81dd111a230445e80f1026611545d98e5683bb18d41bc8333122a1f9444d87e3099204cc3a382731c92117c22e81dd03ae1992199c61f06f20c6c44f80f11cae1b9c3798fd10cba24bc2c68930863704cc22a8272862f210c427865d10b2111c2c7884b109a21541d982b383be2b820c4c373051e20ec3d18189103d0a3e126865b1b9d050e54d86be82370cbc5bd8dad11a6046c0a1818988aa04cc27387570e0a39440c442879196217447888a9126a247c60484550266139c3a886eb1e020cbc5bd8c5084e737d41a542679b9e216c4538933123a232412ec13302a62f647284235916a3eac44a41b99bba3b8425b41b7869e0a9c19d41a79b9e196c478418b9196062632d88c882872114421833310b5046e45a88950666373a02ec3171091000e1b586a906e6004c0a184d506de191c0dc800300ba046c5bd8c65162e13540c5812c8237017412e836b0d520dcc00981430006135462d8269049a069c183811b1c5a062208dc4d517ae31340db84971882389c0c08c6b02360a3c34e8e45046d069e1b586a906e6004c0a1800309aa017413480d71e1e018414d8f088313000c26a836b0d520dcc009814300ba097462d8c6b051e09bc5838b1101ae125c296811f1d7231dc5c18bd7097237445a08a57185e016c0a780c11c66062463a418b8a5a3ae46e88df303561c3400b81150255017600181b906d61aa41b980130286135462f805d03160cbc1b9836f14ae0894096812b189a14b4149846d1401062e1b586a906e6004c0a184d5000601745eb830718be125c1268c65034e295c064818b031a046c351870f0cde0acc1bf418b831631920d3c289050e31ac18d8c56831731ac18d821f18ad017626a836b0d520dcc00981430006017462f4189887a390202eca57044a087c6268c5704c212941548fdd075d004e26a848a8007062400184d50c9a004c8078eb91636125c12684b91ba2053c02e825d04de09a41eb82830316146c6cd418b82622d040c58759036e069c08c8c331602290c060837c834f1a743528e450ebe08d40d38d9c8313000c26a864d0026403c75c85351636125c1b584b91ba2053c716805d9ada35ac0c48c14800713543268013201e3ae429a8b1b02620dac00184b91ba2099c0a78f1d071a0a9c02e42679d723c743258dd10812169a0c5cd4b181a06260c585828007135400986a9092e0dcc12680031f0e099c13983470312146c3ac851d1a96160c606475999f62fd42c1c4e3087a20f408c451d892e06dc11a86d51c6608945a1451b9a9233e461881b7203204621a3cd9d1b36062c271843d0a3a1d647198119184d000e26a864d0026403c75c8b1b092e000c6ce818b184e12e46e88119029e1a946cd875f034f138c21e851c800713543268013201e2c6c354849706de069c062800316f637cc1a3851b05123d6421e8b171b19146e60f8c3309c636b21a3c003018a0a2426a8b7b0c9a004c8078eb916361aa424b836f097237440a78d89186231446d68f590a3636a20a7c64b068d000e062828903120ab426a864d0026403c75c853516361aa424b864b023e12e46e88003029e0df469983479c6e0e8c11e85a30ba637520a7cad3043e34e2001c0c5051206241568e29046607042c18e95068e0df45e88d4b029e000a1bec06d09c610f43ad8f5900b2290a1a3cc31068e3d620d3c289092e2d9c5808a0f01923d6421e8445043e2d945b4837d1675004e516852d09aa004c0d38b2104e609bc6428225193d) (ReplayFast.packedGroup 6 0x327a6cac1e30d85363e26d812a9b1b0efc5904d89909e205a6bec36d0205213e31a8014811706bc286837302f6022c72e8c0309b63c944274d6b835e041c26d81289a97077c50645e985c617a431c4d4996420bf269cc2b110f534ce1e08b209a3f080445140638a02018a659c21f1a9932c60ef81db10d132be32d8910995b183c7614c4798b22de462381b294a70fd41d2848c84bb14ec12e412f89b604ba03fc0c100fd20f61b58a5288b701b441e40e181c2116a214c62d085132ae3148db884bf01cc12f4ca9819640da57fc5b11ffd2b5656a8afe92cb196c62041718bfa05c24a7c5b718e125362c48ec88987181c72784851e550e3605a838c8983130c4a784c11299130e26184c512c930de0868efe960b0cd44634a05856e096c383487190e22c145028c3681fb03f41814c9f866a232a0c8c4450321325e32d88ca991f2d1c20f4c1d983a09e263bc10d006531d60988156981b3034654437f8b7a0dfa632c5231929124e0688fe3012a124c0918afa98b70dac2db870704f209f42fc804312e1315e1b9832498a3012c027817a984b11b4612469d8d3a13e2626c2cd021a3cf2515c5bb1455311e29f854117ad310652a87d6986b2c0c619cb6f1e5130c6305853d035530be7768da30b4530a61078da30db10e161c28322984b18c47794c1d92e209f212ec53f04b93056284860d020e06bc26d8103109e0db454a8d5902f5304e280864e981f00bc00e81f4981b118c2818e6901c613fa600c60d08c6181a5ffc635148d2fb614b828b1ab50e0e1c1838501792f5e0898bd697d3143c2a3848f091a0ef45b745478a1e11945818b6f078a12522a2c5470c0215145b7848e97b332745ec4be5991e123a5efcc9d099a2f661e78e9c825f06bc0974ba19742395a5ebc10100611e161b782cd1eca0ce43c282fc97a30dac7b74b6788d62d9a5e4cbc512052f1e2668e9c919b196c19a88cc978b196c4824bc3821a3c4a563c50b158d2f062e980bc94bf22e452f88de976709f40e3804b03ed2e8e1638d0097030db45c0415582aa13a25d0c13317652e16086900697070b041194b81820e14440d784db02f635644274b7594ca304a3acc0cf05810776802903282e3180430281dc820714440818c03020e136c0d7884f0a6a0134218813502e1018603087588f5701843d5469d80c21a72394c0610e5112460308490909b0184426415380c2054a2e5c0610b952dbe0308e6083e301840f8416380c2058a5b4c061181d2b960308ae48853018421446c380c21b0a4c7c061131d04de030813696cf01845e0429980c20a62412c0611049174603085d096cb018471b4b5d80c23a0a04fc061013d011e030804684bf018412f4b4b80c238d25a1c06118392046030881095ff018457f4b1f80c22c7a5a0c0611f512ce60308ef895e701845794b2180c236da58ac06117892036030880c959701845654af780c22bda0b4c06102d12c4e0308f1c8d1b01843464b1180c23a5a386c0610e190ade03082b6961f01846fb417380c205ca3c2c0610f092c1e0308dba817b018405e403180c200c2581c0611b3d2c065e18bc709422dba469c60f11a52b4e286836d06ed2b465ba8762958f16f41364ac382de2f52558c60f06e20dda512ca2517fd2a6e1148a8894e3150c7934a699ec622e2404c4091011295e0158ba088970da41bb435b80c22e0461284110b560d6c2d2844b1695294e1218a6902f9290e04d8d87009612024a8c95106b62e024a8c5af082204e42d285430da5252e4a58bed12a105be030816e853f0ee447b410f877a2bea07ec061021e03f2069c0d3053d28b65448565158528ae0f58280944f360c68c85651b1d28762d885a2941f2e8c5158a1c906b14041bb480384362fe23fec4e1082905d628f8f2282e305d435581708fe720d4172470f8e1e30a23f4c4a118291f760828f1e8f93087453940b98b32164c05bc6270c81018e2db826c80c3018432d880280c3402405c80b700c601843fe8bc90fba3bbc3f48a0f0c4e18ac1c787f30f920f7c68f8c2306123002507d0091e0e1ff2500c225151d239e3878c2691a70da42da435d8c0e0d747e2486d876a01f47fa48538b42169c1528fc4880714e4201484f8a221252426c60b156220420a5c14b16291eae03a87aa82972c4c0a8814b1605212e280850908e521267e98e8c9087000c140483d80d601c458747bb89e23b821c6c0b314e20e32332c0db0cc91e8e1b5835e8ebf24a44a485191265185e30b8e648eb3367c249474786f223b2394cb851bd11c8e24f849d1ad11c3e38784a1093a365a387cd99093e3672375c8bf066a24a2364c62f064d12467308490864f0b3419c83268d6724ac32e89268d3b11c423780308cdf230c19a893a838b0ea40e24665831a30d20d3c58d034d18de29e827317d117c614990150ac1160e0ef86950be1100e3b487230ee6154c201821b0ad515c619e862b1e1914761ef888e8a3716c42a582410b45122e1b582431d35117e24e811888bb02c422744578a72077c2a9437f8c1a115a1bec1db10d90d2e4aa84bf12dd0d1e03782851c810cee72587291f190cce1218666836b04d40da900d091d0c5e24d849d18450a3e25f8de71f060ffa143c2670a721b22133c5391e4107768198586836f0dcc42d41a78b1e18a423084cf15323a1c59c83bd1ba9))))) (q (q (q (ReplayFast.packedGroup 6 0xda431a860b0a7a12042d6896101f204240918b8b167239ec3458e4f073e0e6c2b786330972008c32741d18c6a40040808c4709020eb432d865f192e3b243d38bc5193e206430c8589098a18e44a1878b0f1e1e2410087350ee61bcc188831308f637947bd85eb03a1074e262804483a323ac52f8201174e15ac7d3829707ba172435141018202074432d87a11076325c4b28ec91222221c2d581db186e247c1dc8f0b0ec61dac3b6876f0e5e1b8c4cf8257081208c42d28b930b7e339c4a141d18cb604041c48c9712ca3b24521858912c2250c48282011666074426a8e0d1675074608682991b8104060e8810103a60d2a10dc5ab04350d2e27b8e2712960d2a17bcf2f1e2d04060e8902507120bdc08086031d9216cc2c485611b0e30147138e2d12822c845ac434b871240945938d8719c50bde4a481d183a2074c32d8617193e1e843d384c105ed074e08086051e89074608087950902367c1d6865b0c2e130431c878b0e6a2f143d38de71255044e6468cda8203044c00c809b02020e2481281d109850406080811301f20c04197834b03a3044c0808de30901040608981011e2a119c3268d808227044c0e98fd703a20e24812894d098713dc7138b2683a3144c0e98113021204dc0e8865b193e0d2a0e8c60f090216b44b08b450986332459c857504e60742289c10d03a513c664f873083a7044c180838903a62534278902509ee0f2c4a58ce289ef3a0c44244f1865e0d2e5e486170cb6130431c878b123e3c6c3d042f7944a24420e9c11317860c0c3258f290bfa3b2410d8ddd1725044e1a5863303a6044c27b8ec90a26367c1c48fd709e20bdc4b28b4e85ef183c17b883489ef18cc1a5860f0a7a130c2404113822605bc600434b86961652278ce731bf613c432d83b9122113c673988eb1c6e2e346fd434b83a62f0c1c483010c66183c52189610a7a181c2cb8c3f1b962e5c27b84f10a3a176c2f285e1204a28044878885107625043d3807d1a4a0d2c3288b5e8bc31cfc500451d8712049428e8ca283a7074c319860f0bc23b24084816f14ad178608681d38b2a2854319860f0b2e1784319860f1e52180434b81d315be37a250aca150b29295e303847314ae26ec6e54a158c66183c2f08a151e52136c34b80311d2e091474a4e97835a04a274ac129036202f22f0c5ad0a7a1782107c1cd168602d410741d383a6181a5c1c07700e602ac05a8b8283a7074c5814e879b6612d2610c0f718422a2a219c43312893a0e0ed893a9cf703e408480309c370ecc1ef8b609a1b188c1008e1b163110ce1588884847308c42048238856b16dc05882b5054610cc60e42ed984e0bb450042d184220ebc1684a158a123d023cad0011a661202289c93b123a22144648941125223bc16586230a72285458c424b8176092a169cb031e5105e63a18d0c811b0dc418185af0a260dc430786050bfe180c169879510a60234208817896430f7c49445e18bc215821e3c5b90c062c841e385609297255c4a54e6b8482257a734caff00921b5a5ebc3c117ad178672785e0987b196c61e40ed871a03b2732c5d10b45398601483d11ded37ae1dc8fe6981b2f1c3d34a6594ca30320ccc3650332285a664c53d03a637aa40cc8f10596232a357c3b910321aba011ccc900462dc272bc35f071e06661af819906c9392e3078369037d39266908dd51c7b00bc71e4e458cba24125ecce491c8a2f62724cd9115720fec6c94d33879234ca722c3fd07ee2aea650ce73076e37ea470c8bb06f2238228ec05d14be38dc28e88ea972329845c88ca0944711ac5114e3d8a92372a71bc92b117e0de44724e35836204b2716c65b1205259e0ca812c92bf3ff413c495792ae257c4b34e298f4224ea713c83b110a01f44874e0da04a13146fdcca5123d257e1d983b712bd255e1da83b712ad37de32e88c699472c2441d4b9187f2328a3cac2cf16421e545c84dcb8b56372c2d04df59672372c15e4bd9957e0fe46cb4b918c062c84207c40f02d52e3e05484b696fb16bc6e744cd899a2f1c1cd8bd89617103c11c414b82963dd2447c54316cd00064478f7507f22c2c0008b8f029a2df25b3c80b16ce00c25c7cb8f07f22e4250dca19042e286a538c02d07a121c624686490ac1086e2e78a708297052c10d887092c3072456f866692bb256c4b0851912b937ce57d8b7916052a2654583f7151137ae2408b39047137a661d86670b2934360de8d0c9b9f17542d14d0d8b46169403c816e940328047af8a7f043e3352500cd0d140232fa633c05107a12eee2af8bba984f319c547ca8f043a08845534a8f951e08a46864c1f9b9e2a3a184cde906123dfc60f4309861a0c246134de99c7a348a6e8cd511a9e0fe454e4433886609f25ddcbbb07a11c2e385821f1b9f34ac1fc8d30996b08a41138221196936e66dc8d7a9b771dbc3994db995660fe46c14db7876e2e543dc428f87660a3a045c107011536367358137169531660ea825683672de40d98c5901f6042c5a146c386de1b0c34381eb01ba0bf40848d8c9b5b01dc03980ab016a0b0413e4b378bd611fa030c1b307863fec0f6806084ff01dc039827e8d8707ac2de83030d86180c59b46c383d61a1c18186c30c061ed24d9cdfb008a03bc1d689b29b5313442308afa9b4f1314512429f876a0a7a2a3cb791ff6151c7ea4d9f8cb6) (q (ReplayFast.packedGroup 6 0x24a442d8885065e144c7648437088e097c3a1891d07662db45a384208e87136c09645138e723d8c76481b1035a02f42d9860b1b8a0dd42d9853d0a251cfe29e85b3187e25cc2b0802d1be91ce600b8f631275112e2848152886f30b448143c98a7a373a19bc337114107c61e484d103e110a639f85f10255033602580cc8753014c018425384a634f210dc1c1185d005e10d80171ec6200210dc7390a9a10a439c87c904361e144a880fc84371f2439c8f63075215343a18c0f0c5e0b3430785430c0e212c764844b04350ea639c832f0f920b34307866d1bae318c2e6864b01f203fc6c6813700620ea450584370b4d1f267b1884e8f77082c6a247399ec61e5c39c8f631a7e005c07e8c15123a06bc7b1832f1c5a077c6db883f09aa04b239ccf63002e34fc71681df0f763d8c00b8d3f03be38b439c80fd0b6e216c2a6860d0a12136c60588ef088e097c40c8a65076a20fc49985570a3204cc22c8ad08e7303f400b8f63110a077c39c885a8f771e9c81183b71072155a39ccf631a7e38b4223886d04bd100e3dc84030e7112462488cb50f9229ba248c2230432089c54142d58eca38820fac2d517a504be7468b73087103f67b18ec8802f04bc00b8027120e15340fa84910b2203f45c281010c9619343dd412f8a9a04bc5ff84298b3e0fc415384ed08523ba2097c63517ba04ba416c6131059086e5c98e8d0435065e5e08e8a825f18d40978bff0b2204040ea865b0f4e244449583b9172a065a097c9070a9a136c284812f170a04345de8494825f241c2a6832f025e07cc08049658b563992483c907170e205c4838bff0f0a25460e28b92920f18d4427c54d0b2920761db83b5120d1eee00b8e608daf111c31a854d0b311a8e11a85ca815b02b474582490061103e35189ea846b00bc40e40cf846a205a047c36b048600dc36b840f00e6023c56580cf15a91b1e1218e56846b111c11a435b882205f441e860106b508d62a682348ba7090c7be85d31cad074e1db81d2846b32bc31a8ec90b561b1c080823518e20bd417d8d8e846b325c30c865b193e18d43d3823514491b1e6578b350cb604040ea878303e618d464b8ec9109e0b1c3638d0112850b6e16d87ba820303b408087a08faf000c1ba4101995e196c3eb810112ca2e144a849658cb61f5c19781010c6a254433684ed0f4e24ac1b783b9032e3d5c44349518c6a34fa276c59f09da0a9c1f84853877211fa40cc4cd1c611f5e65787d70202196c19c80fd0b9a0dbc04d8965110e076c59247d790a618d432d89510c1a1e0c76487d70a122a544438c4110322f3c7b88ba901de1dac118872f1e52267c30089b388120f824a8c65b0c6a1e0c3d38c090772077c5d748718a862d2a429c65b1152077c427c65b11e2206457041019b3e32bc64b810103be1e2437687690aae20661da8bc4820318d432d885d192e18644548ec9120a16ac1da810106de31c46d3891e8203201c076863514aa0404443803318ee076c7eb83cb1651203e29c8d0c901b182451147bb8a962e2a3cac3c31be51e3e00d8d948f130cc46a5473f805a309231bc5ad0c6d15261b78a2a881f1524207410f88ca043a070c05b01c11ba60578c5a852f18342c24191852e06421adc35b12a1097e407890e819f033c12f46a387f2279234ec2c90dd236d234bc35910191a1e61d85948cbf3c0c7b845e194ea0fe466f45c98772155a2d2c1cd0b4515d60ef8ba2840740144dd40ed81da080a2b7cb390d3913de5c08102840718d4764884f0405130e19b88a289230cdc3e143c989a213da177c46109a212420c4c5090311080e31a8ec904060bbc24083c10792400461a82410ade15d44178f1285df080c14c84c30b5a0bba2bac53d0b5a1a842d344c3840612041e083c9200230d412484c28adf199c2ee823282eb18c40ba453f981222a2188c3371149080e31a8ec9053218d429f82030e7e291c188453f8b6613c426a8561063236fc094852d190d0c4631c878b0e6a196c188451d8f761682289c2471cc9141e07b8c2114f507ee30081fa89ef11847188dd504ba0f0443844f189aa09720bac50102e9130e2ed8666898308044b4442b81e22ed47d543dd99c22acc1128d54878f0eb421043bf86d6090c215434b9c6e297c1ef88ea86272bfc02686d6860b0e7434542ef86ea31c214ccd890047008c34382990c06081c699830505de0efc1e343058cb6329a177c299059a008c3438603040e34cc40b860b0b1218142ff8f9d060a0bbc5a6868b0bba196c278430580460dbc182832f102e018c32d88170b1218d414c82cd15fa18e43c5873500461a1c30182071a6616ec1b7891f1366207a181c23f12bd0a66011836f06060c4c32d8ca705310c4e24080510b761a1c1b78c471cd62f5a14cc817090214f4011836f05fa0c0c2c485bb0c16018c63885b508562d34776868b0246177450040fd867219b2046ce0d14bd008e305802306e204148008033060603f430285ff090216b404688530c9e141c3504257802a3b2207ec3710c0614fc2a080fc8047008c076c589102d008e01180ed0672375a076c6350046401c2e680f901da095c2cb844705322d146fa43118c6a2f143d3891116da24aa076c5410a7e0ce480385cd01f239ec10780ec85332e1401142578ac216cc2cb41d18bb636f43454023a00207440198dd7059e) (ReplayFast.packedGroup 6 0xa2c1d48d1902b6344c02c84f30cee12bc7888491015626dc0278bfb0af6125c25384ab0d32071c06c80310746263c054457b936e374c1f98e8d074a15ec4c7cd1705e6271c12686f8895f38e454243a982b6344c06b8d0305162a1402c80d1166200d403580d5191202fc1fe8ff10ce60ea468d8445030a1c9a1d4c0bf01a22cc406a8c8902b6344c542803507fa3fc433c86c10752313c0a6817f03450ea633980d71a060a2c542805901a22cc403580d5191202fc25780af016202ac221843f1a2a345c58a8f3082b7035c681828b150a01640688b31006a01ac06a8c89017e0ea468a844302b634641fd8ff10ce612be1f7872682b70ea468a844301ae340c1458a8500b20344598806b01aa322405f84af1cea19fc248803d80a600d42af815b181e0934041803d082e2e9424486d2895f03546448185095314a468d43ef83022fea0adc3cf15f2105c0ad8ba48753035c681828b01a22cc403580d5191202ac4db839b16e60fbc24b84af0952129c68d8bfb088a1a6424880d9038e0ea2257cb7307360fbc06b8d0305160344598806b01aa32244db898f17f612bc21f8d170a3e36f2257c497073602ac34c849101b212bc1d4498f950a0354644849701ae340c145805901a22cc403580bf015e346c22281851c461d6c0a4814d09c23a1c62749638c7e359a011cb07004523ce25f8e06915f005c18842a192c623cc15088ae86b7314c1ad42399e8e1b9c6f886fb175608e41a649559e6a3072103c595002a15244e88b5b040d25462aa88e78e762cda466c4231b7a0c843bf83cb1f623ccc6974871818e388a369c55f079519f61678e5688530b3c21445d3802e233227ac34f14010c5e18b88e6890313d420a4395872a106452d867d01010efe722890086b714f43da860b06d60d6c1218bd516162b5456586d318961c1c2e98db310e10c4e3138592827316ec29e8c53048612041df8139062525360f5829892370ac41008e59145d09ce1bc8db482d705ac2c585091cfe137423181ad0b1a36f41398be91d7509ce3bf842f04e62c52436cdf71195213e49c82b110fd05ae03c80770c0216340b58eba9053163c5e4419f833e0ddc13085db1bd1067e03c8ded047a067a2eecee50b1e005419980790b66182c2ed86670db209841bb85311b8611340cfc19f0179096e42788290b1e0d04427855f10da163c00a85891a422c5c226897104fa096c48d8a5f00ba3c446e8831104ae087c2998a61029a293a12dc5dd04b6199a48dcd11120f32cc555486d8b1e0054199884f8d421202199c829082a00b40a08145015e25c413ec36b0b660ccc12185dd04f920a637c84149007005c58b480195960d9a3ddc98f10491e7e24d8d668f37017c038843b1c811cc665888a103b221fa248c4910e611e1617187968e7f1e1400a873e8f0b163c39fc1f3037a013c1b8804b09451a9e0f086a683bb07746e94107820e35f425147238a7215aa257c4af095a071a13ac04b0d563b6413a8dc28e2f053c7d8877f013d1c3e2bb83f2868f03141a3466d8f3e375c7498d428cab1a6c38b84a10882404404b4427893635b2212c425084d126e3918c17093630421a7c34f0caa19b410b8c21093e28d2336ca7b093e28ca32ac0f7044a087c7b3459f8176167a2f0c91b056221e21a7c34f093e2fac4018a36862f0c5c387459f815e0b02278cd39124d13b60e48e57054e102a261c2bb01ae0c7a21bc5b5137620d420a44299cae0a7420543f183920f6c11943e7803229c2103c3e703d6180c103434f98423342188c8291b71065605e8195069d095e5a98a0707f22d420f8c05900be2aba0d5c445088636120c4c5e119b903f668a84411a35005e00b8f631dea200200bc0fd002e0624166860f065e2ee40f885890a7606ac5798c630b16095c0288311006107c600b8189059a183c07e8bb9065e167c1f8878504122ba473d83690f7503f600b81890f3613b200bc1f101fa162400b81f101fa16347144311859a03fa12bc66d0c963e4a0f8c1890b220cbc0c481f104ae13c426189fb08520c442af865b07e610da188c189065e07c47b184c3085213c432a825707e627ec18887a68cab07c42af84f0885310a4086818889e310a4197818903e2095c2618f631bae2e14084873f0b2d130e7b184470b2d10a60c482cd065e07c47b180fd088e0c040f381ef0a26095c21483f313f6157c32d8437923e250c495885d120a295470d891088530fcc28987a713f6157c188c88508520c444aa44299c5a0c46494890f107625041ef807d07662d8212bc36f03d619b20f8c0171ec638a20c4cf630312005c12b83368313005c7b1833703121624188418983e2005c7b183370b760cbc21b84d509e20624214443786223d8c21b884b0caa20fc26183df088e0a3c12f43119ec60c4432e8d3e8cab005c7b183370c1607c4197850909b6165c54a812d0b2e130c1f981ad086e212c1ef872b1a7e212c32a8519056e14946b48229159d0cde19b893a9097387c494483f9c3a247232ac6551265130e261894086230c444a245f18b7614f42f84819891a0f045b747c9968a15062dd854103ca15823a1c6010f622c0a39cc6311c0507c65ff81f08a27142426d8c3516060f0424641f183e21ce47b1825683e31ce47b1894d0e72182c19785130c6213540f881fb01fa16cc21445139ec6))) (q (q (ReplayFast.packedGroup 6 0x2924621821f188901fe26088d4808309c402e400d801a01046444069886a0c7c685400d8342003409340418a6600f201fc373192500f6006812a807710b428483ca807313846de40358196068a006c00d17f5008e2ff8f06801b003407380e5005a00f401d8d14801b008c68980351a3200341fe8a84801b01a4006852d1a3500360208c4f006a346424e845f0d4a376c3a68679098e11d45428039001a38e45988a97007e2742020c05b006a34640208d1b093a063c03480390702008c01a89f71a6a2a141a184e1001a26dc3d5828300fe04541b4827b1b8a2cc40358e39018219cc771875b1a2e11142cd8d1c80ff0a0c024804f166232dc0358e39018219cc3ad86d1088a39c404e8d1c80d300d40964041806a14b4096403d807a2fea01fcac7202d00f601a8d190046344c1fb849f11f200d401e800d007200fc5988a970b7a0f544db84b90006370a01fc0351a32008c68983f707aa00e45fd849f11f212e428f85230a5a285c644803f189d00f65fd803d1a2e10ec006803913a22cc40118d13083201041c980351a320fdc24f8d5306761c6438e84e10e2a376c3a583bb0232132c62780cf01c6285c1c28144807b003401c89d116620f5401a8d1917f6127c01e80fd0a5a322401f80a3189d00fe0a18516807b003401c89d1166200d468c80231a260fdc24f8d530e3e19ec2574023806a346401c80231a2a3f8c59881170046345401a8d19150a0fec542839d084600e47f18b310046345471c86790e9600f423a8f2a807b00d468c8fb717f5008e01e803500722dcc7778023090a00fc2238fd50b3100fe6df8051001a3b142c4844e807b0e6c07380e5007726dc6ec4035807226dc01d803d006a344c02884890736008c75f8f2b01ca142c2dc812f1baa14ec4054035950a00f459885330a52322468d8185007e345c23c80c1006a01a462780750832061402c800d0d7a1aec33f8ee31d1e0a0c15780bd1d12340a034c14d072900fe01d84d51d1900f60068039150a26dc54b89d10b7a00f465b81bf04de0894681403d801a00e44e8850b152e26dc723403b9a2a00e4299852f0a52322468d803b1a2601447f184891662135426f8bfb094200fc79583cb1bc60c645a280290ab615bc3698e4b0202051401e8862807714cc64485291a362a140638d1507f200ec03483a30ce500e601c8d1300fe2cc40b38c8902be313c0bf816d0a1a052400689b7150a00ec06381a50d7e19dc03483fd06ee34642278435037d00e603f8b3102ce32240af8c4f02fe05b40248149001a10c40548a851a2a26dc06381a50d7e1b0433b8081196e00e411283fb1a06346427281be8103356421889b704d6098c13a8d0319fe03f4726407f812e313c0b081af19122a140528d1300a226dc03f8d19091206fc217855b079501fe03a80c10292003404080a91a2a0fec71c86750cf219fc36081a51f12060c68d8d1102c605cc67f807f1a0502a65b98eef1d8a00542274081806a03044db8417085e02046e186831a361b047c44097835e322454280350182029468980510292003428b86bf0d7a19dc719867f1c72020420b80971a320fec68a844f1b7e16247624097891214a47958d1b07362fec68a80df012d029605280c1150902960528d1917f601040a4800d0a6632240c08ae30ef21af433f8081082e113c35680a91a0502965fd80a5092e127c68a80410292056404086830d822b8c0d78c8882b3106415240a5808205240ac871d0d0602940408d15082e106468b8ddd09c20ae4627818704090ae66ee800d136e058441a844e82b305246ed86c102322b8c6278159191102961c983f7008238ac1f28f8d1a3602942218d170a5a34746448779049a1e3468182510b3a33fa149c2f3052500fe2188b310846345c21d839905720fac2b185970b2a179401f42b9950a030401a841700a21c6433f8693010209340a4814d1776313c336849080470ae40288ebf07360f3480a80230d8637542c5858908660aec68142b980a2400475f42a59d1a345a0adc5e5092102fe1fd80be822f345c5428bfb07f6127c05fcea51c7102a6126825104aa33fc39f8cb6813b0a9467f40839abe1a8a01fc55f092100f60a68c4e801b02fc4db80d701a203546818b3119122a14035803500b202a468e800d044a01a465b83ef0572309c2ed803f1a2a3c4401e855f022e19fc2cc8cff119a0a1468b843b1ce900fe0548d1d01ae2a140688b31001a176c01a80bf00d20ae4613870f0aee135c2cb400d8152347454280d51912034459880d71a0602fc33986750cee1c4c33f800d07de0ae468c815b174a0ea468d803f013a344c2bb81211a420e4468b8419087a103201fca8500b200d40358f1101fa12240288ca9068e344467f8083196e00fc7598417029205346f18edd189d020e369855f082e06f4126808287532a1415c85291a310ae61fe83fb1a26027468a400d9c6a0ae468b800d09510ae60548d1d05720ea2006c0d519120fbc05f80d71a0603445988a8502b62e9433c86c10ce60164057800d05120a146888cff034605240a68c4f01c63b6a0adc6790d82056a1d4cd150ce614a468d83a38caa2fea054c3a91a3212a406b8d0305162a1402c80d1166201ac06a8c89017e11140c287270d7602a45d2815b82a2068a054c0d5191206140688b3100d62a1422280d71a06) (ReplayFast.packedGroup 6 0x1bba0d5c017066222f20d2c1df1ea5068e71b8bd911f105c62fb8170806b060c01a419f8662246a0cec5e30985065e1d783f0828b17ec0a2417f8a76083a0bccefb12c905de00b86ea82eb005c7d1400b81a2002a072c0e50525006630a801882e71444769406196f201820b6c017193d059e013878e82c7005c58e40ff8c0a03fa024c049143d052e2358b8e828b17d40fd405380a62eea09fc4df025904f609f8043152a0dac09e82b517a504fe12185f90f2604f61b586c68273121c7fc40618a1e018207ec63f153903b61da81df15521e22061c33f1e1902f60ef82d4812b3ebc52e408d8a1232aa025c50b1ac9011e2848fbc807b0b3462a40198c3618844b7401584263bb451e4001888e02f430580ed106a00f42c485b30a7a011c00c80530b1e005410d804f009607bc04683f3200211342ed866703fe20a404a852900020dd41a0835706a613ec196400186ea200c1ab8b911e2207c46bf825700022e2414a81ab00d6030c71140958a0214d4290809481db011c00e84150f3102f62d98047003207bc046858f2002182c00a844d0bb614cc29685311b8a199c8078095817a091c1ba4019808e14f42d98561009a01442c785e50b1203b44a0801b185e023400c803d07e6182c2ed81d10cce20d407e8015012a052c1ab824b027d03f629e85b3008e163c2f2858901da006c617803d07e614cc27a8928811b02342f2804703da14f42d98561009a08cc11e80ed0b1e0a040db864d0a92200c1d687b10b12250409c801b185200f41f99001089a02f40d68535097a0a8441483df0a0d02362f2804703da14f42d98561009a08cc11e9001161e14840e840478b1e2f24023852f008e14a4046409581fa141a046c5db0c160ddc023858f0bca162401e853d07e616cc333868b089a3bb43558533011a005404a81d1082a3b842b0802d04c21be417a8e4b05e20bec5bf8145000218cc00b81f1001a2e446bf82571ba2241c5c48035035601ac65486ba812b14f430583770cce1a2c226808d0b123bb42c7803d200239e404a82611cee0bd43dd83230c650256023853d1cf2136c4b9408d8b66058c0ff85610d420e740dd83cc808f400404a8531027a023458d8b13008e199a046c095027a2c6c2ed868b011a06b45b2408d8bca16242ed86671dda1a2c3058377012a163c01e853d07e616cc12386d902ce074420a8ee11dca15842468bd905ea22bc04641678db2199c12383f31cf21cac1e68166827b14b404ac589012a176c333868b089a182c1bb85350b1e00f41f990010b6604f42098521017a1b6412281670a260f320b3c53d2002158473b82f50f760c4400b8632827b176c34586670c160ddc29e85b303a210542928561017609846ef814d075502562c785e50b1200f429e83f30c16193428685010a12176c333868b089a3bb43508f87082a3b84293802d02da2f6404a8167048e04f4046c633011a0bb44dd416d854614f42d985610b1e162401e90010c1605b476681eb0be204a20b6c38306b218cc21b41678b661a842b08f871dda11342c7860b012a081c766831d06ba18cc09ec339064502562d986a10ac2163c30586f90666067a020c133047100f630585b3008239b401e8799089a04f420a801d0756025413e413d8a7a40042d9860b106a196409e83571cc9010601e853d0b661624020856102ce05d42ed86670d1634842268fd309762c442ee41678a7a16cc02085610b12086c2c78015007a182c3eb8389106a096c3cc404183a2163c00a803d0c161f5c41a403d8b1e16cc656816702da07ac4fd853d20022bcc2c4821b1d2239241c4855f03ce0bdc26a8bc70c1600f417c82f5106a0ddc20a802d028a14c40b9808d008105ce5ec8b0910c2240a01ec389184e02345ec803d0ba6240a01ec907007905b626a853d0b6615842ed81d11cf212ca0b3c1670b66053428084d5097237743cc41678b66149c0a640338092012c019416186fa222c0ec88b082bf17e41aa864e82b318b43148594829b183c7a7407b80f63fd20a1c105199a0dc40d7850d18a20caa097c0171191045e32e88ac80d305dc34f80d100d103f643183df10bd030606080b7022d037e197812a814b03f406080b7065e2a3c08b80df025e0c24465810501f204340848df711961f3405288c9019e05bc2d5866f1e6a25346f740a5865e2dec2c6858f1c6e297c30e8ca10149037e0d080de825f32441108a6a822f348c1108abe81fb0304197840b1bae067405b8a8e81cf16ac561817881c70da410a8428818302dc060829d151d037e197812c81830cbc4b3838e816f0cbc05b8b170182385c72d829b0036009c0178d4906de1b6a060c1c9065e02dc58b80a9081603041d780df044e088c55340c183920cbc05b8b170152102c0608aa70446037c25280e3055237a206fcb17065e33a406f9025053219ba071c1c9065e02dc58b80a9081612941548abf204a2c147ee82b110dd037e6668ce9019e4092060c1c9065e02dc58b80a9081608a41138d411ab6335456f8573204a12946b78c9f066a02d405880bb0cae22d44b081970b523f746b68345181e120462f40b7865e02dc06f8229044e030466a40b7816e0f6a06fc32f154e088c53f80c1816e0eba054c3891c32375a052c8eb1bf639cc71b83df097e100a051cab7043e355a04ecf79156d025e0ed886a8103)) (q (ReplayFast.packedGroup 6 0x14e1978eef002e3c1c26f80c30c4e029446b88d1037612fc05b805311d60302052c32f1dde005c0e283df117d014e1978f070bfe1b1406184df002e0da47008dd7019a0294603812d07ee2c4c07181ff0332014c14686d2838b0cbc7778017037622fa066c32f1e0e17fc17f810909be2dac307840b06c204b44fb8c130aba03320ddc0c309be005c0dd80b7097e22f20ddc32f1e0e189c77783f309be0cbc0dd8229044e08846848cbb04ae17942af81ee8377030c26f8017159a2a2c25f821d04322a8c53d81bb01ae038a0ddc3891bf62aea0d5c017065e06ac0b689491dde137c06188d911aa12fc052812a8357005c0b2889281871374061810d0bfa17fc247864d1c8505960b180e78c120cc400b832f1196137c7838eef0bfa184431388bf02ca0fcc0dd80170662231445c83df065e230c6e680e7047206aa073c01706622314461853903be14043e68f131a8e2f9407780fb075a115c3b1876d0ede1bc42b58c6905d208842df88b501ce29ea0b2c0170662232c0b281bb8b1e37da0b2c01706620cbc77788bf1e0e189c46288b907be232c05a851908b218442fd85ff0bfa137c46181650356351c6c7813f075a03bc4fb81ad08ae160c3b182c91be21dbc45a8daf18d22dc420485bf0c9616820b2c4bf18d9055e30782cf1bae06640e18b66816b005c4608935179a23ec05a8331113e0cd4499832f0b1a055c49785ff0c520bf42c7892106de24b41ef880f10f902d619a8933065e02d47834157866a2f8449940b58662227c49a83351266005c19785ff0c52189c1d7892f016a24b40f5858f11f608044908931057617040ab8a110e1e343a05ac335126623ec313892f0a7218a42ff81d5065e02d41988921113e0f7c312880f0ee221f43b2836f0aa60bfc1db810d122902d600b88c0815702ac05a82c082af0ac443e411d823a2c0a0aac201017a077c57740fd81fa2a9a0a5c36f067e06ea082c25104aa3312081c1810cc63d72066c2650379026e30083e080e30cdc1db883e80df3bb42d28210806700cc04d406d84860d6c0fd406b8c5e183c64c81c50061008e011865b1009008e03687c1020a1f2c01187b300d601bc51781d90e1101b608287cb00461ecc3ff806d00d601bc19f880500e21ad435886df0df639443e78c591bad01c6038806d00d6299c08287cb0ffe0cfc78386270fea08042ff88050046040c0358e0106020e240b283af1666033409f41059ec61ffa038c1030f49008e15c87ff020601b4038806b020a20cc3d7814b10562eac3ab86b917e6055c3e380ef06de0cfc0118e4282971ffc08281030f5e0ae4419806d00e201ac284814b1062116427481550eae068435c815701de0a8a082c105000219843fc410585721fb415282af00da01c403587ef020a0b5a157c7ff0c1201b4038806b09d61d4c39682af192614243f78c830fc90abe036807109d61d5c382836f06d60abc3e042a58b621ffc03680710fc2206c1b58003054a1fac381875509d50b5e3ff87e50fd60b56284814a857316c43ff8609020601b403587a50a02302c13687cf0f821a1438186b717e61f945338d2e855f1a143e742a58f9e1f843428ac70f810a8e28484db1c0a3ca47f18dbd0a6a121c22d410382061ffa0b2c3790f9d04165d583b9198d040e7c2810315b616bc0818371020a143430483771fd10416081810506e2128a082c10502071f0426f82a300d601bc1b68103054a1ecc15787d50fa21f6425f81650b161f6c1db8ba8855f1c4428a806b00de1a1437f87010e821b7c27787eb0fde1f7c3f288f30cd50a96777832f0f6601b403787c50f9d05961b687d10fb201b403587f507e60f7c5b1816518e50a8e20e8c9a854315e46d14297859e13b213fc0170c7217a42f38f0480ef01dc03c80b516ed09e67648003129d09761cd8a5c82a72ecc13c414b80060dfc1928caa810b0fb42ca40579cfa0a02026c02f0b62152c12082a0804b009412e8057000631340268e3107da18c4230860d038e357c0038b5d05dd0136718860d1e763752012c04d004a13446ff80570c62000c230860d18de1234085864904fe257c0a581cf16dd01360128e3109a2097402b800308c21dfc7d8814f0736054c5b780311baa192414b804d010a0a043868128804b134423085bd1b5237241e2800304fe015c3188461091212dc1cd8dd508c218340128d8c84bb015c38d84d104b9015e16b82cd0006112c05580b5161a015c63842a1882a169a14cc46d05b2161439c4025805600940168b6f18620f9a149c9930c9d09f62508c2a84f72b24696821f1ac509d632f8b9884e311a46d9426f8aba0f4c0f9426b83be0ee417386ed0dde1da44a842638a8615dc6ee85a0842b150c424859d0b0d025e10a8097115508560ef821484b7188c3b78a130ad6114457541e78662079a0f6c1ed1f61095e60f8a8907fa0fec693424b87f6337a123c96d11b625a44a98453097e0cc4504424590ca03c44b44239897e0edc201421b8d0e166210ac1d91111083e5078b571435081e0408a4d042e292a102c205043a088451b4205946a08a45fc41eb86de07ac17e41ff83fe2a841108d0683ff087454d41fb8a7a28741e4903112a907c62bf83ae83df0c4c78341ed805600945f483e683cf0b1c3ce41d18a721e240ef8f0483770b4400641b781e2077c175877b11ce) (ReplayFast.packedGroup 6 0x14cc1e5897b130606141c985db131a004471f83eb0ac616520c8c18508f106260ab897f07fa27320bfcb1f0251013e027901c82ef196c0b6415b876e01da0abc5e50fa505160288ebe80ef051447f8bc900ee163c1df407791fa01dc016804502ae142c48288b902b609cc37a8ac70eca2c6443b4157920a23f403b8045005a158c47a88b9040205dc71087630eda1bcc3b786cf04e6339c11588df02b61944156836902ae14241e5829f0a4e09ea0bbc045005a2f240ed814b10ed01de47e8bc9112e0744534406d80ee0dac629806c82b7056c0a688de82b739142d5890082af00b414b4145979239142c6890082870914123413d8f7e000448b8157123a04f40ef8143113504f60ab891d028a22f4012878b0eca000448b813d1c4224620a2c157123a01140a285b70002245c09e8919060e033c65685751135055e47b8001122e04f40a280451ec6246445e82010296226c0ef8623049a14e42eb87e302aa02f448f80670d961bd43b8822b025e2e9c145837b0b8602820a2c001122e21e40a2889b13f2247409e891916321db43788a2f1ec622f20a2c00113f2247443c8917027a246448f804503b62c643b1876d0de61dbc36788f7005a22f410082730c4a203c1ec822b11c6244c1ea83fb055a0da416788d309da134c1e5870a828716ac0168cad019d04f62c687a6825f01146fc410d9a3e223201ac183051200d436080dc804b005c012882d187a18e2012c8170cb604346538001127a005c01285091dfe2f1c44380ef075a2f3c6e088a8821b196c40b8001127a18d4016879703be09fa011c02320350426011887081ff008c71140f980460642008c0230021038601180e081cf008c34c40e380461ea206fc0230d110376011868e816f008c72040ab80461a42050c0230dc901ae4a382b1110d00b601684df058500b60168903178a00b619c80ab002e00b41888533024e02ac00b802d062214bc035860f05f60ddc7b1806b05f602ac00b802d0622183c0df855d0b3101ae05582cd05fa192c050806b1f2615842c48144814318ac783406b815600b400b82cd05fa0dbc05085cd1d9e318c5c281890c9a192c2ca85990bca1b245058dd1071a08242b9806b087208940808957155902ae05580b58c5e18ac01ec03d0b2902ae19c82cd0c1e0c9c194838d01560da46eb8e4f03822da2055c32706720b3419482a7071a183c7128127021a014456b80f91c9e05fc018860701fe3c1c01ec0010b2d00b601e83a7074a00740168029005e0b3430787291b1a0fca01ec33903f20b343078dd31baa0a6401e838d015638541f48f1f0b96013c300881103820ca2055c0ab1baa374c01e838d0c1e0b342c0820b0b0a40a40ca812c8157374c1668d3681530ee40ef804504d617b42f78555102a214a029c7431032123a022c053066a02dc00b832f00c602d402282d1014b189c783404580c6005c022821103920834154864b1fb5011605a836f002e018c0e4832f0152102c052805300360704022830b10de2b6405a836f06e23b3a022c063038202d41b7801b06e20cbc00b80a9014a02ac0228ecf0eed011605a836f008a3062055c0a5002e018c0e48d3b0446330a052c0b500c6011400b832f1c2e396c00d8027005e02946a4406381ba0cbc05a80ab002e0e241b480df055619f47ec858b00c5037e06e80b501560e3419780170712375c78f804f01f204dc3ee8369059e183c03186271046181c819846902ad037619780b50156005c1c48dd7180e0da4307804501ba1574007864e81bb01142c940ab80a60cd405580b7808a3b1a055c045065e07bc02281650f5a162c022832f016e0aec0558dc701be0c1406e40b780a60814186830b016d037e06f836f1a92078c5a040df86de07a476f40c18e8e251a05bca870452341205ac165008a1eb2031cec9008b0304022810d065e363a022c00100a60cd405b893b12060304307891d01c6018c6248835016e05dc0008053066a24ec1db80b50ebe01140668733128237c45c9840907c5018e06080b70002014c19a893b12062474071860f002e037c03180b501ce0b3c09e40e7923a11542db893b1206252430f902511de0b2c2da8043121e216c143831b1282056410d851504c62e4c0e482150961037e06080b70002014c19a893b12062474071888517961d8c3b586fb0d6e014c05b8335110a03044a48001065e050c42d80df11de0b3c78f8dd711a603bc08481bd121e0d9403e8c7481bf037c02940e380a60cd44a4837106de0da442d888511de076c5e58db70ec624a437d80df9ca204c40998659016902de19780c117c218ec00b80df01c602dc2fd80c30b1a039c32582fb02b6072456f85a281cf03043078001002e0cbc16885b5103a0f2c2f281fe81c702dc2c688ff0a722f8431488f90182030c47b84530c76037c07786af088e23d205bc00111fa014c000858d126e08045f08629124603040618917002e0f7c25f84df016e0fcc69840cd8c4a36ec3dc40c180a605940008335002e0cbc45088a7112e22a4304858d1dde187c451889d040214e41ef8625101e1dc43ba88690eca1cd433885b704ce22643dc889b09ba143c60583f307122254165837915da0c5424c8d9680a7014c00b88b880a7005c02980c101ce2232060c0530356005c0b1865b1121014e0d580530cb604ba052c36f0575)))) (q (q (ReplayFast.packedGroup 6 0x37546df8401074e33742ca85930bca203466781cb0377087c65c41b9849629d20a5c14b14f106ae0f082ea829b05ac5d6414b99d60fec67640c994a2138c56240bd844a32f2019c045037200cc45f81bd005a02f444e40338356249c0e280330b1a2492019c0c9113a24ac01981ab124e06e4491814b10f6070437a88d30299052e100856301922274183814b038903260d589270372248c3f387890dda1b9c3b486cd0ee61bcc49581bb124a2c6430f81df0402339c097822d04560a2c2e1837b019202820a6c27311c900ce48481c50356249c0dc892303ba2274016858d125622fc492820103c621ec0e086f50ee209cc67385ab15b623943288851029a0b3c1b484ed006601f42938b3c83c706ac49381c503ba227401688bf0b1a2494100814a83bb06ac49381b9037602f20e7cb73199d071e26c8ffb0f2906e60dc81c59fee24a20e0c765163206f449241bf805a02920dec6b3037724ac2c6865b125102f649181df008a24940dd89291a020b1c45f8025017a1e2a0ddc9251246077c02281bb00b606f402280ef1a5e04f40788851035e3d8c7a888bf1c6e1a7447241bb924a248c0dd813d09b206fc077823b08a23d6c2b888be837f248c0ef8045037b2a4449241bb924a11547ad8f63117d06e62c786b2835719744954011802231820ccc0110405054e00881528273004409c40958022025201fc011007d06460088424831f004438b418980220772041c011010506160088c9282ef0044609417380223d2a0b6c011111d05a60088ad28087004402141578022172a0a4c0111ac905060089032824f00442da409f8022027a08ec0111f5d04260088f9e820f004473640ff80222a52079c01102d1039e0088a6c81c7004470740058022001206cc011039d03360088376819700440e340c78022193a056c0110c0d029e282805a814b196c04580011d95022e3d080cf01160e2c0bb80770f4204f426280a50dae289465740a58c261864465408b80ee1e8402d808b027a13140e9873b0f22196c0b688cb0c3218e2045c7a1019e041c0b9808b1ab10216302811c80e30044578405f876a01da02dc05b00be227c4998f6311822f6c000858d125a0744497404b8022012a02fc81f018604f403b805f067e01c47778921019a02944974071805a230202fc92d00022f6a02dc65b1269013e2a5802b0036146c056837480230044027805a8023017c03b805b07fa12f400887d30c1618342968447079606240388dd31cc600bc094812d13722d5410b89ae80e3017c03b805b07fa182c30687d3088e0f2c4cd80110a5a269c0c485db13d20a2c06484bd0be6125c28f81b913c610fc10f80e3044a26e418381f1135d016e4bb805f00ee1f4c30586090c1a02144c1805b088e30f44ab405b82ae25fc3e9805f097a176c4c6828b00b600442f984970a5a3f8428f844712f606e40658181130e10fc0738f5901fe03640388978810b1f4c305860d1fd5017e042805f131102160088157010a14a44e940858fa6111c0648011009e01643e985f30a5a14a40cc89ab0bb6125c4fa899d051606047f0851f037227c421f8f5901ce04244d080d900e305240a0404f809e01dc305860d079601c402fc5290021013e22387d280231f4c305860d00be01dc008804f1fd601c620783fd07f62782027c04f002201dc02f87d30c16183422383cb00e20ff40428e63043e26e2042c5f30bee12d2038c199002201c43058609010901c62f985f7096a374a027c01100ee1f4c0ab860b0c1a274c7f581888023183430580111fd61f4a008c04f024a01c402f87d30022029c03b8157134a0fe44d4860b0c1216542bf89a2814f176c03b83f9088e031c0c2844d00b2029c4f7828b088a048c1128109132e26c40a4815112e22642053c60b0c1201dc3068957014e111421e89f3072e087c4e140a7843e029c1458285138603cc4e440a7830a0164305860f021205240538100818f0614063805902ae273c2ed89d7088a049c06e86c10321049e0ab89d71fca0a444da89c501e715fc77640118022055c4e6860b0c1e08944d780a7846a13546e94011824a269c0c28157139a01644f085db088227a40088e33133612840918ee7132901c602f87d302ae27543058609043e16544e0857f0355013e03b80a700e203cc02f87d3024e125c0ab89991396063c2ed89df0516111402c81571396032406e8ddb0c8a191c32182251dce087c4d68293009e0032053c0f3014e017c0ab860b0c1a01144e589d9073628a411289ac824f01144ee40718c1e182c304860d00e103ce02f87d3024e03cc0d5c9ed0c16183403b83f9088e0f2c4f3419587f601da0a2c3fd00ed049e093899900be1f4c305860d028a065403b83f9088e0f2c4cd41278fa605142508195024d066610f8e63137d0656304860d0c1e111c03b825f051e20fa0a2c7d300be182c3068447079601dc304860f109627641fc812793b603ce1f98e8d1725017e32285f30c12183c2fb898b12ee017c4c484b5093a03cc4ba8535023e212c4c0405f931613544bb8127130a128402f41278c1a1f4c30484470c160f2c4c1894b0a6625ec03b84bd07aa049c0ca832f0c2e051431c4195804a05167ca8404824f260403b860b0c12183430781a1024e04f419b83b7028a260a02fc9850882017c0ab897f0fa6182c304860d088e) (q (ReplayFast.packedGroup 6 0x16a09dc13b00b5072e237805a838311c402d41bf8a06016a0dec50100b506ee234805a831f157c0c7406d8b5a01b2034c64b00d106e60228dfc834b163c3bf412f8c4604ba0c6c0450565060e0228db4830301141ec4177808a08b200fc39f003d05ce0228f4280d319240344083800e020a024c049057d05960b2877a82cf01147cc4163808a362a089c04507b9018e03181128257136c5f441058256041459f824f16910416082825282b3048c7b9415587be01da0a8c6010a39052e06580ce82573314595825119a10136764803d809a1aa401e404d80ee0eb41db8c0c807b00f402687a70aae1db4371844704f2036c2d58c71193a2f1c2a680dd1b7a2f7c7d8814f1c7a2b941b4810704621e5c4be883a809b016c2d5803d009a1e5c09580f11076058c08385570eda1bc472980ea825720e46ba81278aaa1cf42f68694809b153401685950b9e2e4c2a18c3b039220842238ddc807b153476485ab03b6036c0018177024e01340ef8797005a056401e821b0b9e098c2a1823d146104960ef87968247179409185b7020e0dac07f82b500961a5c41b41238bca012c12186e88027004c0954025804a2502081c02518910406012902481f3009481140ed804a1322075c02511dd037e012894481bb009448740db804a2212069c0251291031601288dc816f118c02d40ab839208446f0802081172204158893e807f13d44b540359d7604a2012c0250002205a012c7a10116031401a80b7004a0404288803f0115009605580250f161d940ea805f0aad033e52281f6806b022c01a80c58022033a01ac8170c6a1e9c012878b0eca00d40ea85c9015702dc6574035804a1e2c39a8077006a02ac02d4035811602dc0808373006902de31a8bdc8157074c4fc40a59abe2e0a050c4f900b5022e0508e1301161644052808b002e2b9c3c1408b8a9a022a052c54d0f16009404540a1814202940f08e12814b06fc3c140a1837e033c012878b1c121d9400b86350aa217b43c2408d91c2244203dc3b300ed019e28680ff1d91019625f807680b300bc0b340358b6e05ca00fc48518cd00165b9807703be011401a80590a6601140ef807716e600d402c83ad034a1c8403d81b90a9a077c03b8035008a2dcc02c811f067a18f400f83d716e60014011c4f50065007e01a833d008a077c03b8b7300b2047c2a68023075a0694390807b03da1b2c141803b00ca023421784230862031c050806707f6141c5ce8bf1197633c400f85e504ee034c67b8ce5198a10fc1878664814301141178401143228cc53e89ff093e036c21d80c501be3d640c68a4914ee05741a88fa0811b15340ef807700460eb40d286cb006a1c840228b7300b201ec19e80651d761ab42c6850709ea25641fd8155119d01961418b73147e01dc02281fd15be0724153822d0456019403383fb19ee2fc4672818d011a1dfc05b8210811b108c2188cf1165610fc082878680f70eb403b83ff00f62fd2002c213000a08341cf801b02d60f4203dc52d19f61284019403596e601dc0ef854d0b3200d452c8c8107f6321426d8fea806b15342cc85e5075a06943c580350d96077c011807b0a6614b4223808d19f501ee5b98077097a01ec1fd852d088e33d4046c3cb16ea257203dc4bd008a08b40fe84f5088e256a02cca5918fa320431f83fb190900d601280a4804701dc0ef83b50aae1dac3928023080e01143b686cf045e08b40fe82ad082e01ec046834f0065008e0ef8077082e0ed4022854d006a008c31f8cdd09b20f2a011c54d03be01dc1da855701ba1db4022803500b21b3c11581fd00ce16642f285db19b2332c14a844302460494107874f17d60604076802280b3087c01a81df00ee0ed402280dd00ce01642a680a119ba32e431f85950b32158c2bc85d7024a33bc63f8bef0516110c0c080ab0eba171a050c035082e15341e580a109b21652050c54d082e0f2c01a84d9006a153420b83cb0906087c0ef8077076a155c3b686f1008a037403385990bb60bac17180ed058a0284660828b088600340928c7917ce060401140a18ae615f4056403580ee03741fd806700b2077c20b83b50aae1dac392807b011a1cbc022854d02961ab45008cd519c21dfc1508e2f19fa2fb4674844301d6158c08185990bae03e467d852d190a060c01a84210141040e2b1807707f601642c688cd19f22fd40c68b9f0f361aec71f83b119f614b423c8c8481d7153407540dd80ee077c20b83b50aae1dac392807b011a1db437880450a9a33ac66f83ff0efe1ab4668850701ba03ae2ca833d042103762b184bd0efe011466f807700ce016415685070af238bc67b8ce5016e16642eb80f919ea14b470582ea816f0a2c1e584750c6a16344668cf117e210fc0c680b701ba1d2436084c9093a33d429680eb1901023603b83d507e62dcc0a8840080f7077c03b83b50aae1dac392854d037601dc0ef83b5082e1534081808d000616642ef85e500f60a020ddc41700ee0f540de840102a213341e541518d5a15fc0dd8cce8207125c0ef8077076a0b842a681f3008a070466e8a790296019c0918125173631fc5f78ff502a2040a0e0c54d03be0b840f98077082e0ed404683cb03be01dc1da85570ed61cbc7188dff014a03b4423842110e50236022808d1c220f2c66e408d80ee18fc0a5808d079506f603b804507aa) (ReplayFast.packedGroup 6 0x1ac15d84dd03fe12345f280fb078200c408c801109ba00f402280f701bd046601e8b7281ef03dc5538aa3146e127c49540f7802203dc0ca855f0c7a038c50040f78022157c31e80e301ed037e0088a9d0b16355409181951aa101d600880f9029a053c0df80b7091a07b40ff803d02b2361c52e877f04ba298c1d08049148201d400c852d023204b203ac0df00e9056607c81f302c2053c0df80b7091a00f45b9844700d60aec099815194e60654668414f89ba00420a6c011016e2ec2099c1f302c201ac15d8cd4824f00442c5858f0d1618dc2ea412589be0042091c509007a3014529402391521ef4011404d8a2a14640264117881236bc0f1402380461eb2043c5930022142480085ad0cce1df40a88c330a3609241ba40238022021c01e811707e63d8c28484d90b1e048c6a3852d016e085c00b85e50176034c109802303e603fc64541238022021c7b1858f0efe084401e811707e6142426c852d027e048c10b8e9716aa179401141238022021c08b852d027e163c7d884d903fe02dc52e8a630742012408cc011016e177c31e815f0159045e0088f63007a142426c853507e6045c2468be51e52047c091858f0bca1dfc0fb81188247164c22e8fb90abe084c2484117802200f41f985fd0c82047c24a818f024611747dc8117042613d2091c0110bca069408cc2110045021e008858b0022163404341119e1a0042043c01101d6189c01e84dd0a123c1c7d9845d020607b40a7877f119a3f8c5b98545041a01d462e81f102fa021a081c01109ba142401e8e051a8e047c02c80b68203047c0a640f980220cfc06140eb9ec60042072c2c9058e22da06fc45d041903760c881990ff9036e03e8388818b162c00840c380220314016807d008a3bbc71b80c309be3c1c6fd862700ca0d2c1f98d8281a7034c06d8abb028a365a06dc1f903f62afa069cd93157206546c840c580223bbc783862709be00b403e8389008a02fe5558d77032a05146b98c051ae1029e1588eaa813701145558cdb044a353203ec01109be01f204bc0110b1a2dec1f94085953a05146a7407d80220da4167833f05fa01f42ae801106d20cfc042877c80fb004419f807d010b14c4096407d80220da419f80cd03dd01d60f982bb0a0e280427a84f1012e334c59180bf14e5019e00880b703d23f544668afa80b33ecc10b402580ea0862008cec900023b2400880250a1216dc13680450f2e2f7406e8e2900be009403380f901d5009608080db107601f47148bdd01ba034c32e80df00be076c02c80e5004a203c016818a80fb38a45ee80dd01b620ec03e87971d92017c042823112fa1b7437087610e5e1a9c062841e810b2f7406e80db0f2e20ec03e88031c523b24008805f03c230ec0128539035627f4077840901363ca202cc059010a0b840228e2917ba040a042c0a7042a03aa02cc7970232036c0538011157a044402c808518050466053824d020313dc00840a7808a040476480a706de253c0084101814e019c5ee8e290f2e037408080ea82070374080c05f1c5203e60928ae081cb01f45c98c3b081208c45f1899e814f3b245ee8e29002200f406d81c51076076c06e80a708122e4c0aa8024814f017c78c899e811f2acc6bd81fb1b05021e05b8048809b078c00c4049837e021a00cc0b70405005e733821680233b2400c8011027a034c3cb804901d601340e284530c3a0004714808f0e661cf437d86690de214e40128c3b046239bc00b8100811f01340e280651bc9005e0008e29009203ac0088797002e3dda024c13d00ce0464019845301b600443cb8019000238a410a81e101f220e4093847e80331e9c000815b1c51004602487a7088e03740008e29009a0dbc03380eb019a023c008801910762e4c09981031011012622380a7000238a409e80dd01b620ec02681c508a601f41dc80e5004a3db43b5872f009103965c98409191e086a053c50d1561023e0de80cc8083023c02080a6811f14f43da8f4700821b9c0f186fb0b4e08c4120834d0262072c0f481c10061021e56e81e880cf3b24091806706d6056412181f506c6023c04381931569021e5e88a930ba20adc043848a811f3b240918bd300ce0dac072808f1cd103964a780e4810f090c3d182dd06d60d8c41e80af010e3f040ee8aca837706ec0e98e9901410466764804d809a082a024c3b9084100f602481190079087652e848c834f064c7e0411980023b24024ceff05aa0122082cb2d140606540824049818608740f980fb08c22ec431484cf08ea125c7778bc70a1231940248c95023e069c0e984b705763f0472f8a010e9e03b43a287490d361afc39880810232145c57a421d8b16118431484cf0a122a641e08ef2807b3b2401e8e28843704f4081807b08f50316012840917250066286802501d606f410e821b0772115429c864d1eda1abc3b1883b009a07140778df1026600642738deb0a320b1416582ff0672031210ec50b01b9086e28487a6843301e40f4421783e214d210ac1691d91072e0e581dd03d1082e0008e28841306ec050420589b63a5a0afc1bf02be07a2101c1bf014104960928e2883ff02dc0df848e835706ac78186a683fb03dc0ca8a0080ef0ffc03b41fb87f201da0fcc3f700ed07c6270852483d71384239405b89fa016a0f4c4ff00b5078e208805a83bb104c02d41d38a3e))) (q (q (ReplayFast.packedGroup 6 0x142424686050281004e0a78509091e119c0ff81a7025100466b58011001a03e40118c190202231c51786ed0e5a216448683c702050046006804501f2008c60c8101118e28bc3738df1128e1fec01e803303b2053c15d812b009a043c224801b012600440f9893904ea07441d685af1ba6062c49f8e3b0209004608b8126801b0494009800d1daa0114010815f07e606640618019009600ec0aa808b0002111c0f980110efe084427a404b808a02146aa403b82be00ca00cc15f00660114010815f07e636146c1849d1835004e296813e801b066402280210026057c06183f30022003400085e5022217f4223803b07961dfc0678490801b00840af83f30022004c00685930abe04442fe80190b3e3ee4742804b1faa02fc6528e3700ca058a00cc02102be0fcc00885930abe1244009c0210026066400c807302be08446f083af07e6006c07b804500ae354466f8225155d015e0af834b0135006614d83db02721d62009c1990042065a008c057011d00360af80c302ea00340098199022205342f283db0b3e0aec6e385931d0a0fcc6298d77144e22cc47580190285003600980c302ea00840af819902220f6c2fd800d0bca0f5c7dc819d0576164c14e81ab0f6a012c134801100fe018c0328e36802700840098942810b065454e4013812e028c04380c302ea164c61384910abe021402b845d00d6348409180910025025e06181750146025c2ed809c8147030c0ba80a30002025c08880b5088e08441d7877f00ae044a051c08705523bb43338592810f021c0618175001a08040cc88ca813b0034051809d0aca3cfa043c199042501a632e894280af015c55781451af1015e0fc81951559004e0af80c300260fd2015cc8b1151009e19781a5038201a407e401f889a006c013802b003e2d0c02b802f010e142401e8acb01aa02bc10b80b7015a056409f401f803e164a053c02b004e006c0b782490b45021e226801f0b26035c02b802f003e375406a80af016200ac013801b1686021c2a080d1014e1584324864b1636145405c8fcd137a04c409d80ef042e03ac0ab884d042611440e384e70ea21cdc50085070bc207e46ba40b9810e006c013802b1686029c2b080570c9601f40588115017200bc00d817f15ed029e02b855d020e02e4017801b004e015c56581c3005602bc51c8b1b01aa200424380a7019502e60758c06814f0564096408788922d1202bc057016a038a034c1fb0379015e02b80f9003e000405885d5005e01a42848b1b089235ac0434069800202bc0588387005e007c6ea80d708921f245a280d31bf621bc046807b014e069202bc01f089a164a00fc4490172007c325802f004e006c02b8acb04920d7a02bc0c5005e006c1e7814d003e0444324813901aa2c6c06c813500d2015c07c80dc81c7040408840dd8056006c004810302290366062802f00360f3c06e80d101ae009c0158137029a038c06c80cb104a08cc398818a81bb007c3258649004e00ac00d8137029a00bc6e98121163612b408481d301ce209406e85a8817305340888101180d007e00f80578202008606281390171007e07c80d5031e00bc00f8dd3025a12b401e802b003600240be8114803f063c062814d01aa008400f80f900120442010c18f029a0354057802b0036035c068802100ae1934001837306de04440048115042e02da010c0d101ae063c06280b1180e034c0108e7310de076c08280f30317141c500819503f229e2082c1c9094a0412010cc070c0a0314013802b003604dc058802f00fa07cc0e5818b0392395c40080210c9a121c58d41cb8af20b6a0e3c1a5140207060fc8145154506965508d5d032a35820c7c0c5004e00ac00d813702720534058802f01c602b406c80cb159607046e9818f1b56204c60381a5038b13d40d141c1805e006c013802b026e053460380ad1596032c06c80e3018a00f47f681c101a6035c06888430a0e2804437819514050706017814d01b204847ed40838abe020a0dfcdfb02b639ca008c1c7002103f607e8010837b258c008413f827e00420d5c81b00210696466801082d705ac00841999eaa00420c7c7b70021062e411801082fb1c44008415f96f600420acc63d0021055e3148010829b189c00841398b1a0042099c63f00210446320801082030cf400840f381f207ca06fc55f1fdd01d6008858b109d014e28480b7043a07fa018c01109ba14241b585bb0a8e36b4029801b03ca01d200cc0310032012602480110a1213642c9803d01f22edc02c82170366012c05d82050ca615640e18b7c80930044018859309b2142402481110bfa3f5462e40498022142426c803d008e048c2c9863d023e12541e1818f08ba3ee410984f5125500c60a780110b1600f407c803102c207cc03582bb026629cc0ca8145039e3342018c01906d600442848627007a04441bf810100b1006600881bf016e00940a6803101be053c0ff848d17ca03e407d804902ae189c2a2814b01e60ef41ce801903d204e441786ad0465055e008814d0062037c0df804906d6400c2c940f7805e03da024c1bf016e053401880df029e07fc24680fb0092108c531411981b2055c11940f7959608fc3d140df802213740df80b7004a014c00881bf016e3f545f2858f03ca162c28d82411b8e40c4810407586d60c0a018c011037e02dc01280750b1e) (ReplayFast.packedGroup 6 0x2dc02e805b003204e4478865d11d9006600f800f007a053c28480f9001214d400c8025091a02dc10b80bb07ae042c0598b031ad61804077802b0a2a0e2471b8213038a075413781c30036031c37383751be215046d789b30b25003e005801f001e000c0a78123007a0d2c28484951ad600442c98fe3032e01842af8fb90a0d003e01e801f000623ac0008e730a7203e4015834b1c6e1884223808d00be153c3b1876d0ede1bc42b3800701ca077c007401f8712007c010800308ea14240a781230a5a002c0ff8495047600e401680271b3636742718c6a805b064c0a3402781da1d1434d8027032a36646118f9b177d009e5608a3b1f362882010c0f90712053c0048019004a034a00fc389029e007c0108129004b053c284803b01f2009c2428051023a14d40418d6b036a0092013c001088e0252012cd6b0a12019407d803d01f2053c01280110366019c0528217186a167c08c4021829e0e2400c80d2803f053c001852d02460c5a006c139000e24dc00f80f9001a001c2df88a30fee04943c481df0dda1da42ab851b02b6017c09e8be91215007e003800d01f2228c44087890dda1da4785805f088e242a006cdf7000e04e4462400781d600b42e0801f0ac603ac00380210b2600ec2df85ab01f201bc0068509019a00dc0f9814b04c203d2006c0eb000e008407c85630b2604942df80451fde009c10f85e5001901162df856301d6001c01085930b5601bc01bc1250bca07f2013c3af03e6357c022838901a606fc69381951a5500862b185bf01d1001e2df856301d203ac01685c1000e007e00088c6800f03ac01688c3000e0754075802d03be007c07c8866803f158c2df851b004e08441c480f900560162003c01f01f2170401680eb118e00040038d5f03e6158c1d7803b024a16fc28d8045009601341c480d3145a00840df401f81d604942b1801f0b26258401b401f8ac600dc6d882110426073400f80bb02f1016655d8565150d00de537856514f500d607588c6805b03e401685c1114a16fc019c00111421f0c183861b0ac6043401988690a3601141088389191622540c181250dee348c3b98723032a2a1a019c001060e158c1268181101e076c0f9815503f606540198125007a32fc6768fed042100b601a8f5b024a00d41638451006e04f4284848f091a03bc1d68f6d0eda1bc401640378076049401a853908a600cc02c856504b61d8c01b8f6c80b314e40ad854f0ed61db4392873b0de2016423b8076809314ac0314037807a056c09e40358b8216fc01b8035127216ac12682c705c20c1c2b1812503e61cc400782010dda1b9c36686f302ee06e409782ad1ce6029c074821103f900d601b824d060e17042b185bf0002199c34585ad046236c42048a2f0dda1b9c3668df10de61bec1a488ed014e049415d80111a4208040ec8177025e04f432b83e303fa078c0248034806f17042e285bf0ac600dc00088830cce01b411880c111da39bc61c812e806f0b841838201058e186c2b189390fe221fc28d8211008a23a4739818303ce1bd470486fd00c605cc01b83491caa075c1188237030e287436a853701c21e02022c5ab17aa0dac12180270c02180c2fd8a0502a500de43f830700c6075401383891ce62ff2013c03717a22f541218e850c061c1a006c02700190106022804080eb011413a4073808a06da004c009001901ae022842a80cb124c0064063808a283202dc0451741016602287f280af01147d54055808a2e62027c04515c1013604f800c80972d5400640498ece003201dc159001900b602282e480370114175400f808a0b8a005c11f0019000e0068003023e00ea001c0d50272113c00680d502720534025800f00160c7c0a48ac70202031c00181888017003476a80c50266002c00d8049005a01f406d81bf1ab6051454f404983e61cc466a814514e5006e0058ed5018a03e40f9873102720354025800f0a5a031466b8ccf064210bc1f38b7319a6031c10484e3188a064c0ae8fc0801704e402580c50bc203cc0068139026601d40ad852d0aee01ac76a80d5001e15fc062814d01f2047c0d6817d009a012424b84b51f4a09c400d80790642002c0c88055009e05b200dc0f9041e015c218842f018e0dd41a1805900b6138c00d8b2f1d022fda02dc081044a081a02cc681017a2a3202bc09904f60324271821f1a5101265b984f100ca0122026c1bb1d1a05c4050404b801a14b409984b9001a04e429680c5026603e402580df009a3b5401980570bc201943988cf319f612845fa40578f3e109c24d87e8809b0034025842d085e031c0628fed026607b409c80d506420eb408080f90a5a05341b98149023a3e8416f805b071207ac0568537009a0c5c019404d80ba00ac6fd8e7301e20592025c00d023e040407c852d018a04cc0d7850b009605241c480d3034606fc02e802b1bf603c4580404b801a04e429681331daa009c03a85e109e2056c0328da104fa3692024c5191b4900ee0b58f288043142424a401b81f21cc2008c00d0576053c008801900360084013401b801a00440a78509020203e4768801b0366156c1e080c51ad6009408f80c703fe0dd432e8048804b053c284803d00b2113c05b8025003e30ca00dc0f90e6203e476880110036008632e806a803700640a782bb02a2335200cc03d16e600340a7803d02b2)) (q (ReplayFast.packedGroup 5 0x164c00180090016077c2ab876d0de21b8c0c6800d082e04f415d81f3003603c4007887500e22102007c2b104b206a463d400d800a0024006813d02b6002c0ef85570eda1bc432e8789002100360028009027a001c005815b001a24fc486800303be01cc054804f0b92216407788ed0eda143401a836d0de201540bd844f0112220a006c009000a04f40ad8007001604e4075800d118a010c03a8880801b001409e815b000e002c03988568013001c49b81390235001e00680070012158c0218592801300340038c570a1a001e003800d001e002c00480010ac601b400280010402188c09e865d10b2030407881e6801300140038001001a16ec00782010c4604f42b1800b10ba201c29f80570dda1bbc39687730e7601b400988f10b7e01043458911081201ec20d4007800a0024005800f027a215407880570dda1dcc377873b000a04f449e80070402188c009400f8012003c00080eb10d900560758844802715a42b685eb08fa07e423f400d801a002c009801501d6005c422819f10b1005e002800b002a04f40758013002e0764078801b0dda1dcc30d80070cba231c1638201154a059c2b685eb03f601aa00acc1900270024000887f000a00340758009000204f400580130c36001c4618855040228bc55280f10dda1bbc2f587730e7601ac23e81f90ad900360758015183200340058015002f232c0cf8946802b00340048013800224f2006c00d002600040758df680270024006800f81d6230a006c0070012158c0058307040200341bc800f10fe07cc4748731033e02ac49c8cc10bb2041a007c00b001200341838001001e067c75585ad020d003e0008c18801b197409786f51c1228bc43f80011105002600480eb0016003c078800d108a004c00581df001a00541dc804f02d222d200ac015001a22ea00ac4470027003401a800d0cba232a008c0eb1195003e00588270016077c3b686f100350036005815b0a72077c024400b91521eb409c88a301d622342ed8032801304f4002c011088e00446b581250272048c004850901fe006407580f9007a003c0d0800b036206b47948e05002618143bf8211002a176c01181f3001a001200ac0eb1d0a1a341b34005800a00fa007c009024a142400880ff01f200640f98139024603ac01e80470d5a176c00e8053002e085c05d81290336005452e800f02c2062a00ec0110bb604942848019005e00a400e846505a6351c53182bc801f07cc006c00d0e62003a008c509002200241b5818480330024000801118ae00c2004c0eb0011003e5408cf7032a33f2004c01f0a12053c00785350a2a03e4015800901de00942468d6b08a2) (ReplayFast.packedGroup 2 0x3e400380030002031449f8003018a001c0344003801600240068003001e00140ef813d0272056c039885900e2013c476400f800600340038447127d000e0028009027a056c0058009001a175c0ef85570eda1bc42c98003001e00140ef813d0f12006c07780f11cba0052007c0050bae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26784 : (runProg 6 (evenMask 217) (s26784,get4 s26784 0) p26784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h20 h32 h64 h68 h75 h76 h84 h96 h100 h103 h104 h112 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26784 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4464 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z926 20),(R Z6718 u68 68),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1841 u40 40) u52 52),(R Z7220 u75 75),(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,(R u121 Z2961 121)⟩,⟨⟨Z269,(R (R Z5242 u32 32) u96 96),Z269,Z269⟩,⟨Z1128,(R Z6805 u68 68),Z1128,Z1128⟩,⟨(R (R Z2162 u46 46) u58 58),Z7404,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3375⟩,⟨⟨Z476,(R (R (R Z5595 u32 32) u96 96) u100 100),Z476,Z476⟩,⟨Z1338,(R Z6913 u75 75),Z1338,Z1338⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7572,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3594⟩,⟨⟨(R u7 Z710 7),(R Z5990 u68 68),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1579,Z7062,Z1579,Z1579⟩,⟨Z2655,Z7748,Z2655,Z2655⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4554,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z978 20),(R Z6739 u68 68),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z7254 u75 75),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z305 7),(R (R Z5346 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),(R Z6831 u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,Z7445,Z2207,Z2207⟩,Z3427⟩,⟨⟨(R u76 Z585 76),(R (R Z5617 u32 32) u96 96),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1385,Z6942,Z1385,Z1385⟩,⟨(R u112 Z2431 112),Z7599,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3653⟩,⟨⟨Z758,Z6278,Z758,Z758⟩,⟨(R u65 Z1695 65),Z7092,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7799,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3931⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4924 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1056 117),(R (R Z6758 u68 68) u75 75),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1995 7),Z7303,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u7 Z335 7),(R (R Z5435 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z6853 u68 68),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2245,Z7500,Z2245,Z2245⟩,Z3472⟩,⟨⟨Z647,(R (R Z5645 u32 32) u96 96),Z647,Z647⟩,⟨(R (R Z1442 u84 84) u96 96),Z6976,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u121 Z2542 121),Z7639,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3719⟩,⟨⟨(R u65 Z840 65),Z6438,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,Z7139,Z1746,Z1746⟩,Z2830,(R (R Z4263 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5001 u100 100) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1107,(R Z6783 u68 68),Z1107,Z1107⟩,⟨(R u121 Z2112 121),Z7355,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3317⟩,⟨⟨(R u1 Z402 1),(R (R Z5510 u32 32) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1288,Z6889,Z1288,Z1288⟩,⟨Z2295,Z7527,Z2295,Z2295⟩,Z3533⟩,⟨⟨Z684,(R Z5752 u127 127),Z684,Z684⟩,⟨(R Z1496 u125 125),Z7009,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2611,Z7708,Z2611,Z2611⟩,Z3763⟩,⟨⟨Z882,Z6602,Z882,Z882⟩,⟨Z1776,(R Z7195 u75 75),Z1776,Z1776⟩,(R u116 Z2917 116),(R (R Z4427 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4470 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,(R Z6723 u68 68),Z958,Z958⟩,⟨Z1871,(R Z7227 u75 75),Z1871,Z1871⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z287,Z5279,Z287,Z287⟩,⟨(R u7 Z1137 7),(R Z6810 u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,Z7413,Z2177,Z2177⟩,Z3382⟩,⟨⟨(R u76 Z480 76),(R (R Z5599 u32 32) u96 96),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1346,Z6923,Z1346,Z1346⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7581,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3608⟩,⟨⟨(R u7 Z719 7),(R Z6014 u68 68),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1601 u96 96) u127 127),Z7069,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u116 Z2693 116),Z7755,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4586 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z987 20),(R Z6744 u68 68),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u104 Z1954 104),(R Z7262 u75 75),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R Z6838 u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2220,Z7455,Z2220,Z2220⟩,Z3443⟩,⟨⟨(R u76 (R (R Z594 u68 68) u75 75) 76),(R (R Z5623 u32 32) u96 96),(R u76 (R (R Z594 u68 68) u75 75) 76),(R u76 (R (R Z594 u68 68) u75 75) 76)⟩,⟨(R Z1391 u75 75),Z6951,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z7606,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,Z3663⟩,⟨⟨(R (R (R Z784 u12 12) u32 32) u48 48),Z6322,(R (R (R Z784 u12 12) u32 32) u48 48),(R (R (R Z784 u12 12) u32 32) u48 48)⟩,⟨(R u65 Z1703 65),Z7100,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7837,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4966 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1067 117),(R Z6765 u68 68),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u112 (R u104 Z2071 104) 112),Z7313,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z340 7),(R (R Z5441 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),(R Z6860 u68 68),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2265 u12 12) u48 48),Z7508,(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,Z3505⟩,⟨⟨Z652,(R (R (R Z5652 u32 32) u96 96) u127 127),Z652,Z652⟩,⟨(R (R Z1469 u30 30) u61 61),Z6985,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7674,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3727⟩,⟨⟨(R u65 Z849 65),Z6490,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,Z7152,Z1758,Z1758⟩,(R Z2849 u53 53),(R (R Z4318 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5195 u32 32) u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1113,(R Z6787 u68 68),Z1113,Z1113⟩,⟨(R u121 Z2121 121),Z7364,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3323⟩,⟨⟨(R u65 Z430 65),(R (R Z5515 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6893,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7535,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3564⟩,⟨⟨Z692,(R Z5782 u127 127),Z692,Z692⟩,⟨(R u126 Z1533 126),Z7033,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2635 u52 52),Z7715,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3780⟩,⟨⟨Z907,Z6626,Z907,Z907⟩,⟨Z1790,(R Z7203 u75 75),Z1790,Z1790⟩,(R u57 Z2941 57),(R (R Z4434 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4514,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R Z6728 u68 68),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1905 117),(R Z7241 u75 75),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3018⟩,⟨⟨Z293,Z5325,Z293,Z293⟩,⟨(R u7 Z1145 7),(R Z6817 u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2186,Z7419,Z2186,Z2186⟩,Z3388⟩,⟨⟨Z485,(R (R (R Z5607 u32 32) u96 96) u127 127),Z485,Z485⟩,⟨Z1363,Z6928,Z1363,Z1363⟩,⟨(R u126 Z2393 126),Z7588,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3613⟩,⟨⟨(R u7 Z725 7),Z6074,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,Z7075,Z1659,Z1659⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7769,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4619 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R (R Z6749 u68 68) u75 75),Z1023,Z1023⟩,⟨(R u104 Z1963 104),(R Z7279 u75 75),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z321 71),(R Z5407 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u20 Z1195 20),(R Z6842 u68 68),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2236,Z7470,Z2236,Z2236⟩,Z3451⟩,⟨⟨Z599,(R (R Z5629 u32 32) u96 96),Z599,Z599⟩,⟨(R u20 Z1396 20),Z6961,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u112 (R u104 Z2495 104) 112),Z7614,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3679⟩,⟨⟨(R u112 (R u76 Z802 76) 112),Z6374,(R u112 (R u76 Z802 76) 112),(R u112 (R u76 Z802 76) 112)⟩,⟨Z1714,Z7112,Z1714,Z1714⟩,(R u126 (R u117 Z2807 117) 126),(R (R Z4202 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4982 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,(R Z6771 u68 68),Z1079,Z1079⟩,⟨Z2083,Z7324,Z2083,Z2083⟩,(R u64 Z3219 64)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5468,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1270 121),(R Z6870 u68 68),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u76 Z2272 76),Z7515,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3517⟩,⟨⟨Z663,(R Z5696 u100 100),Z663,Z663⟩,⟨Z1476,Z6993,Z1476,Z1476⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7690,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3737⟩,⟨⟨(R u65 Z856 65),Z6510,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1762 u100 100),Z7167,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u117 Z2855 117),(R Z4375 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5216,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,(R Z6794 u68 68),Z1118,Z1118⟩,⟨(R u121 Z2128 121),Z7377,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3339⟩,⟨⟨Z459,(R (R (R Z5520 u32 32) u96 96) u127 127),Z459,Z459⟩,⟨Z1319,Z6898,Z1319,Z1319⟩,⟨Z2332,Z7546,Z2332,Z2332⟩,Z3570⟩,⟨⟨Z699,(R Z5868 u127 127),Z699,Z699⟩,⟨(R u126 Z1545 126),(R Z7046 u75 75),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 Z2642 116),Z7733,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3786⟩,⟨⟨(R Z911 u84 84),Z6658,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z7208 u75 75),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4448 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z972 20),(R Z6734 u68 68),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1931,(R Z7249 u75 75),Z1931,Z1931⟩,(R u57 Z3022 57)⟩,⟨⟨Z297,(R (R Z5341 u32 32) u96 96),Z297,Z297⟩,⟨(R u71 Z1158 71),(R Z6823 u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2193,Z7436,Z2193,Z2193⟩,Z3415⟩,⟨⟨(R Z515 u12 12),(R (R Z5612 u32 32) u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1369,Z6937,Z1369,Z1369⟩,⟨Z2413,Z7593,Z2413,Z2413⟩,Z3644⟩,⟨⟨(R u71 Z745 71),(R Z6194 u75 75),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),Z7084,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z7779,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4702,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1047 u53 53),(R (R Z6754 u68 68) u75 75),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1975,Z7298,Z1975,Z1975⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5431 u32 32) u96 96) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z6848 u68 68),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2240 u75 75),Z7493,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3458⟩,⟨⟨Z625,(R (R Z5640 u32 32) u96 96),Z625,Z625⟩,⟨(R u76 Z1423 76),Z6965,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u57 Z2509 57),Z7627,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3712⟩,⟨⟨(R u1 Z823 1),Z6418,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,Z7124,Z1729,Z1729⟩,(R u126 Z2815 126),Z4218⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4988 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6779 u68 68),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),Z7337,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3237 u61 61)⟩,⟨⟨Z387,(R Z5480 u127 127),Z387,Z387⟩,⟨(R u121 Z1277 121),Z6885,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 Z2280 112),Z7521,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3524⟩,⟨⟨Z679,Z5720,Z679,Z679⟩,⟨Z1484,Z7002,Z1484,Z1484⟩,⟨(R u116 Z2590 116),Z7699,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3753⟩,⟨⟨(R u20 Z875 20),Z6538,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1767,(R Z7185 u75 75),Z1767,Z1767⟩,(R u104 Z2907 104),Z4387⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5237 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1124,(R Z6798 u68 68),Z1124,Z1124⟩,⟨Z2151,Z7398,Z2151,Z2151⟩,Z3355⟩,⟨⟨(R u76 Z469 76),(R (R (R Z5589 u32 32) u96 96) u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1328,(R Z6905 u75 75),Z1328,Z1328⟩,⟨(R Z2342 u125 125),Z7553,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3579⟩,⟨⟨Z703,(R Z5966 u68 68),Z703,Z703⟩,⟨Z1566,Z7055,Z1566,Z1566⟩,⟨(R u116 Z2646 116),Z7741,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3824⟩,⟨⟨Z915,(R (R Z6714 u68 68) u75 75),Z915,Z915⟩,⟨Z1822,(R Z7216 u75 75),Z1822,Z1822⟩,(R u121 Z2953 121),(R (R Z4459 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4466 u32 32) u96 96) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z928,(R Z6719 u68 68),Z928,Z928⟩,⟨(R Z1842 u52 52),(R Z7221 u75 75),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u121 Z2962 121)⟩,⟨⟨Z270,(R (R Z5244 u32 32) u96 96),Z270,Z270⟩,⟨Z1129,(R Z6807 u68 68),Z1129,Z1129⟩,⟨Z2164,Z7405,Z2164,Z2164⟩,Z3376⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5596 u32 32) u96 96) u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1339,Z6918,Z1339,Z1339⟩,⟨(R u126 Z2380 126),Z7578,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3595⟩,⟨⟨(R u7 Z713 7),(R Z5998 u68 68),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1590,Z7064,Z1590,Z1590⟩,⟨Z2658,Z7750,Z2658,Z2658⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4558,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z981 20),(R Z6740 u68 68),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u104 Z1951 104),(R Z7258 u75 75),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z306 7),(R (R Z5347 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R Z6832 u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2210,Z7446,Z2210,Z2210⟩,Z3428⟩,⟨⟨(R u76 Z588 76),(R (R Z5619 u32 32) u96 96),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1388 u75 75),Z6948,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u112 Z2434 112),Z7601,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3656⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z6298,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u65 Z1698 65),Z7096,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7800,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3935⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4939 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u117 Z1058 117),(R (R Z6760 u68 68) u75 75),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1996 7),Z7307,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z336 7),(R (R Z5437 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z6856 u68 68),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2250,Z7503,Z2250,Z2250⟩,Z3500⟩,⟨⟨Z649,(R (R (R Z5646 u32 32) u96 96) u127 127),Z649,Z649⟩,⟨Z1447,Z6978,Z1447,Z1447⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7646,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3722⟩,⟨⟨(R u65 Z843 65),Z6446,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,Z7145,Z1755,Z1755⟩,Z2842,(R (R Z4264 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5027,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R Z6784 u68 68),Z1108,Z1108⟩,⟨(R u121 Z2115 121),Z7356,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3318⟩,⟨⟨(R u65 Z418 65),(R (R Z5511 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6890,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2310,Z7531,Z2310,Z2310⟩,Z3534⟩,⟨⟨Z685,Z5759,Z685,Z685⟩,⟨(R Z1497 u125 125),Z7018,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2613,Z7709,Z2613,Z2613⟩,Z3775⟩,⟨⟨Z895,Z6606,Z895,Z895⟩,⟨Z1777,(R Z7196 u75 75),Z1777,Z1777⟩,(R u104 Z2920 104),(R (R Z4429 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4471 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z961,(R Z6724 u68 68),Z961,Z961⟩,⟨Z1893,(R Z7232 u75 75),Z1893,Z1893⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z290,(R Z5302 u127 127),Z290,Z290⟩,⟨(R u7 Z1139 7),(R Z6811 u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2180,Z7415,Z2180,Z2180⟩,Z3384⟩,⟨⟨(R u76 Z481 76),(R (R Z5603 u32 32) u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1347,Z6924,Z1347,Z1347⟩,⟨(R u126 (R u112 Z2388 112) 126),Z7582,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3609⟩,⟨⟨(R u7 Z720 7),(R Z6018 u68 68),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1602 u96 96) u127 127),Z7072,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u116 Z2694 116),Z7756,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4587 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u20 Z992 20) u52 52),(R Z6745 u68 68),(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨Z1957,(R Z7268 u75 75),Z1957,Z1957⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z318 71),Z5384,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R Z6839 u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2223,Z7457,Z2223,Z2223⟩,Z3445⟩,⟨⟨(R u76 (R (R Z596 u68 68) u75 75) 76),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u76 (R (R Z596 u68 68) u75 75) 76),(R u76 (R (R Z596 u68 68) u75 75) 76)⟩,⟨(R Z1392 u75 75),Z6952,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u112 Z2487 112),Z7608,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3666⟩,⟨⟨(R u76 Z785 76),Z6334,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1704 65),Z7101,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7839,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z4086⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1070,(R Z6766 u68 68),Z1070,Z1070⟩,⟨(R u104 Z2072 104),Z7314,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R Z6862 u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2267 u12 12) u48 48),Z7512,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,Z3509⟩,⟨⟨Z653,(R Z5670 u100 100),Z653,Z653⟩,⟨(R (R Z1470 u30 30) u61 61),Z6986,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7682,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3729⟩,⟨⟨(R u65 Z851 65),Z6494,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1759 u100 100),Z7154,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2850,(R (R Z4319 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5199,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R Z6789 u68 68),Z1114,Z1114⟩,⟨(R u121 Z2123 121),Z7366,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3324⟩,⟨⟨(R u65 Z431 65),(R (R Z5516 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6894,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2321 u61 61),Z7539,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3566⟩,⟨⟨Z693,(R Z5806 u127 127),Z693,Z693⟩,⟨(R u126 Z1535 126),(R Z7040 u75 75),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2637 u52 52),Z7719,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3782⟩,⟨⟨Z908,Z6638,Z908,Z908⟩,⟨Z1791,(R Z7204 u75 75),Z1791,Z1791⟩,(R u57 Z2945 57),(R (R Z4435 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4515,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z968 u84 84),(R (R Z6731 u68 68) u75 75),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 Z1914 117),(R Z7242 u75 75),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z3019 57)⟩,⟨⟨Z294,(R Z5326 u127 127),Z294,Z294⟩,⟨(R u7 Z1146 7),(R Z6818 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,Z7427,Z2187,Z2187⟩,Z3390⟩,⟨⟨Z486,(R (R Z5608 u32 32) u96 96),Z486,Z486⟩,⟨Z1365,Z6932,Z1365,Z1365⟩,⟨(R u126 Z2394 126),Z7589,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3620⟩,⟨⟨(R u71 Z733 71),Z6130,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),Z7078,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z7772,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z3864⟩⟩,⟨⟨⟨Z35,(R Z4647 u127 127),Z35,Z35⟩,⟨Z1028,(R (R Z6750 u68 68) u75 75),Z1028,Z1028⟩,⟨(R u104 Z1965 104),(R Z7287 u75 75),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u71 Z324 71),(R Z5411 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1206 u32 32),(R Z6844 u68 68),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2237 u75 75),Z7475,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3454⟩,⟨⟨Z609,(R (R Z5630 u32 32) u96 96),Z609,Z609⟩,⟨Z1398,Z6962,Z1398,Z1398⟩,⟨(R u112 (R u104 Z2498 104) 112),Z7619,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3707⟩,⟨⟨Z811,Z6378,Z811,Z811⟩,⟨Z1723,Z7120,Z1723,Z1723⟩,(R u126 Z2809 126),(R (R Z4203 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4983 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,(R Z6772 u68 68),Z1082,Z1082⟩,⟨(R u57 Z2086 57),Z7325,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 Z3220 64)⟩,⟨⟨(R u71 Z368 71),Z5471,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1271 121),(R Z6878 u68 68),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2274 112),Z7516,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3519⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5701 u100 100) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1478,Z6994,Z1478,Z1478⟩,⟨(R (R Z2584 u52 52) u58 58),Z7691,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3738⟩,⟨⟨Z859,Z6518,Z859,Z859⟩,⟨(R Z1764 u100 100),(R Z7179 u75 75),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u117 Z2864 117),Z4382⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5220,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1119,(R Z6795 u68 68),Z1119,Z1119⟩,⟨Z2131,Z7379,Z2131,Z2131⟩,Z3351⟩,⟨⟨(R Z461 u12 12),Z5557,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1322,Z6900,Z1322,Z1322⟩,⟨Z2334,Z7548,Z2334,Z2334⟩,Z3572⟩,⟨⟨Z700,(R Z5954 u68 68),Z700,Z700⟩,⟨(R u126 Z1546 126),(R Z7047 u75 75),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 Z2643 116),Z7734,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3789⟩,⟨⟨(R Z912 u84 84),Z6670,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z7209 u75 75),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,(R u121 Z2949 121),(R (R Z4450 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4543,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z973 20),(R Z6735 u68 68),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z7250 u75 75),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u57 Z3029 57)⟩,⟨⟨Z298,(R (R Z5342 u32 32) u96 96),Z298,Z298⟩,⟨(R u71 Z1161 71),(R Z6825 u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2194,Z7437,Z2194,Z2194⟩,Z3422⟩,⟨⟨(R Z518 u12 12),(R (R Z5614 u32 32) u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1372,Z6938,Z1372,Z1372⟩,⟨Z2415,Z7594,Z2415,Z2415⟩,Z3645⟩,⟨⟨(R u71 Z746 71),(R Z6202 u75 75),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z7087,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2748 117),Z7783,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4706 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1049 u53 53),(R (R Z6755 u68 68) u75 75),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1990 7),Z7299,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u116 Z3105 116)⟩,⟨⟨(R u71 Z330 71),(R (R Z5432 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z6849 u68 68),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R Z2241 u75 75),Z7494,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3469⟩,⟨⟨Z635,(R (R Z5641 u32 32) u96 96),Z635,Z635⟩,⟨Z1424,Z6967,Z1424,Z1424⟩,⟨(R u121 Z2535 121),Z7634,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3713⟩,⟨⟨(R u1 Z825 1),Z6422,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1735,Z7130,Z1735,Z1735⟩,(R u126 Z2816 126),Z4230⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4989 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R Z6780 u68 68),Z1103,Z1103⟩,⟨(R u57 Z2097 57),Z7339,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u1 Z389 1),(R Z5502 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z6886,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 (R u76 Z2281 76) 112),Z7522,(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,Z3527⟩,⟨⟨Z680,Z5723,Z680,Z680⟩,⟨Z1487,Z7003,Z1487,Z1487⟩,⟨(R u116 Z2598 116),Z7701,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3754⟩,⟨⟨(R u20 Z877 20),Z6542,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1770,(R Z7189 u75 75),Z1770,Z1770⟩,(R u116 (R u104 Z2910 104) 116),Z4399⟩⟩,⟨⟨⟨Z247,(R (R Z5238 u32 32) u96 96),Z247,Z247⟩,⟨Z1125,(R Z6799 u68 68),Z1125,Z1125⟩,⟨(R (R Z2157 u46 46) u58 58),Z7400,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3359⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5590 u32 32) u96 96) u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1331,(R Z6906 u75 75),Z1331,Z1331⟩,⟨(R Z2344 u125 125),Z7561,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3589⟩,⟨⟨Z704,(R Z5970 u68 68),Z704,Z704⟩,⟨Z1572,Z7059,Z1572,Z1572⟩,⟨(R u116 Z2647 116),Z7744,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3825⟩,⟨⟨(R Z916 u84 84),(R Z6715 u68 68),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1827,(R Z7217 u75 75),Z1827,Z1827⟩,(R u121 Z2955 121),(R (R Z4460 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,(R Z6720 u68 68),Z943,Z943⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z7223 u75 75),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,(R u121 Z2963 121)⟩,⟨⟨Z272,(R (R Z5245 u32 32) u96 96),Z272,Z272⟩,⟨(R u7 Z1132 7),(R Z6808 u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,Z7407,Z2171,Z2171⟩,Z3378⟩,⟨⟨(R u76 Z478 76),(R (R (R (R Z5597 u32 32) u96 96) u100 100) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1340,Z6919,Z1340,Z1340⟩,⟨(R u126 Z2382 126),Z7579,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3596⟩,⟨⟨(R u7 Z714 7),(R Z6002 u68 68),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1591,Z7065,Z1591,Z1591⟩,⟨Z2659,Z7751,Z2659,Z2659⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4566,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z982 20),(R Z6741 u68 68),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u104 Z1952 104),(R Z7259 u75 75),(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z315 7),(R (R Z5349 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R Z6833 u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2213,Z7450,Z2213,Z2213⟩,Z3430⟩,⟨⟨(R u76 Z591 76),(R (R Z5620 u32 32) u96 96),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1389,Z6949,Z1389,Z1389⟩,⟨(R (R Z2453 u103 103) u127 127),Z7602,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z3658⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z6306,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u65 Z1700 65),Z7097,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7812,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,(R (R Z4071 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4953 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1062 117),(R (R Z6761 u68 68) u75 75),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1997 7),Z7309,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z337 7),(R (R Z5438 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R Z6857 u68 68),Z1235,Z1235⟩,⟨Z2256,Z7505,Z2256,Z2256⟩,Z3501⟩,⟨⟨Z650,(R (R Z5650 u32 32) u96 96),Z650,Z650⟩,⟨Z1461,Z6983,Z1461,Z1461⟩,⟨(R u121 Z2547 121),Z7654,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3725⟩,⟨⟨(R u65 Z845 65),Z6450,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,Z7148,Z1756,Z1756⟩,Z2843,Z4303⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z5050 u127 127),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1109,(R Z6785 u68 68),Z1109,Z1109⟩,⟨(R u121 Z2117 121),Z7358,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3319⟩,⟨⟨(R u65 Z421 65),(R (R Z5512 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6891,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7532,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3550⟩,⟨⟨Z686,(R Z5760 u127 127),Z686,Z686⟩,⟨(R Z1498 u125 125),Z7023,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2632,Z7712,Z2632,Z2632⟩,Z3776⟩,⟨⟨Z897,Z6614,Z897,Z897⟩,⟨Z1787,(R Z7198 u75 75),Z1787,Z1787⟩,(R u116 (R u104 Z2923 104) 116),(R (R Z4431 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4490 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z964 u84 84),(R Z6725 u68 68),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1894 u53 53),(R Z7234 u75 75),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z291,(R (R Z5314 u32 32) u96 96),Z291,Z291⟩,⟨(R u7 Z1141 7),(R Z6812 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2183,Z7416,Z2183,Z2183⟩,Z3385⟩,⟨⟨(R u76 Z482 76),(R (R Z5605 u32 32) u96 96),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1349,Z6925,Z1349,Z1349⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7584,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3610⟩,⟨⟨(R u7 Z722 7),(R Z6026 u68 68),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1603 u96 96) u127 127),Z7073,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u116 Z2697 116),Z7763,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4590,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u20 Z994 20) u52 52),(R Z6747 u68 68),(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨(R u104 Z1961 104),(R Z7269 u75 75),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z319 71),Z5387,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R Z6840 u68 68),Z1182,Z1182⟩,⟨Z2226,Z7461,Z2226,Z2226⟩,Z3446⟩,⟨⟨(R u76 (R (R Z597 u68 68) u75 75) 76),(R (R Z5626 u32 32) u96 96),(R u76 (R (R Z597 u68 68) u75 75) 76),(R u76 (R (R Z597 u68 68) u75 75) 76)⟩,⟨(R Z1393 u75 75),Z6955,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u112 (R u104 Z2489 104) 112),Z7609,(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,Z3675⟩,⟨⟨(R u112 (R u76 Z791 76) 112),Z6362,(R u112 (R u76 Z791 76) 112),(R u112 (R u76 Z791 76) 112)⟩,⟨Z1712,Z7103,Z1712,Z1712⟩,(R u126 (R u117 Z2803 117) 126),Z4114⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4980 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R Z6768 u68 68),Z1076,Z1076⟩,⟨(R u112 (R u104 Z2076 104) 112),Z7316,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z362 71),(R (R Z5453 u100 100) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1265 121),(R Z6865 u68 68),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u112 Z2269 112),Z7513,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3512⟩,⟨⟨Z654,(R (R Z5671 u100 100) u127 127),Z654,Z654⟩,⟨(R (R Z1472 u30 30) u61 61),Z6988,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2560,Z7688,Z2560,Z2560⟩,Z3732⟩,⟨⟨(R u65 Z853 65),Z6502,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1760 u100 100),Z7155,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2851 u53 53),(R (R Z4320 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5207 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1115,(R Z6790 u68 68),Z1115,Z1115⟩,⟨(R u121 Z2125 121),Z7367,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3325⟩,⟨⟨(R Z436 u75 75),(R (R Z5518 u32 32) u96 96),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1316,Z6895,Z1316,Z1316⟩,⟨Z2325,Z7542,Z2325,Z2325⟩,Z3568⟩,⟨⟨Z695,(R Z5810 u127 127),Z695,Z695⟩,⟨(R u126 Z1536 126),(R Z7042 u75 75),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2638 u52 52),Z7727,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3783⟩,⟨⟨Z909,Z6642,Z909,Z909⟩,⟨Z1805,(R Z7205 u75 75),Z1805,Z1805⟩,(R u57 Z2946 57),(R (R Z4439 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4523,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,(R Z6732 u68 68),Z969,Z969⟩,⟨(R Z1919 u103 103),(R Z7244 u75 75),(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u57 Z3020 57)⟩,⟨⟨Z295,(R (R Z5327 u32 32) u96 96),Z295,Z295⟩,⟨(R u7 Z1148 7),(R Z6819 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2188,Z7428,Z2188,Z2188⟩,Z3412⟩,⟨⟨Z491,(R (R Z5609 u32 32) u96 96),Z491,Z491⟩,⟨Z1367,Z6933,Z1367,Z1367⟩,⟨Z2401,Z7590,Z2401,Z2401⟩,Z3633⟩,⟨⟨(R u71 Z739 71),Z6138,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),Z7079,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7773,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4683,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,(R (R Z6751 u68 68) u75 75),Z1044,Z1044⟩,⟨(R u104 Z1966 104),Z7293,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3071⟩,⟨⟨(R u71 Z325 71),(R (R Z5418 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1212,(R Z6845 u68 68),Z1212,Z1212⟩,⟨(R Z2238 u75 75),Z7490,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3455⟩,⟨⟨Z620,(R (R (R Z5631 u32 32) u96 96) u127 127),Z620,Z620⟩,⟨(R u20 Z1403 20),Z6963,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R u112 Z2503 112) u128 128),Z7620,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,Z3708⟩,⟨⟨(R u1 Z814 1),Z6406,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,Z7121,Z1724,Z1724⟩,(R u126 Z2812 126),Z4211⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4985 u32 32) u96 96),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1088,(R Z6773 u68 68),Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z7326,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u64 Z3221 64)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5472 u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 Z1274 121),(R Z6880 u68 68),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u112 (R u76 Z2275 76) 112),Z7518,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,Z3521⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5707 u100 100) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1479,Z6995,Z1479,Z1479⟩,⟨(R (R Z2585 u54 54) u58 58),Z7693,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3739⟩,⟨⟨Z864,Z6522,Z864,Z864⟩,⟨Z1765,(R Z7182 u75 75),Z1765,Z1765⟩,(R (R Z2876 u103 103) u127 127),Z4383⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5222 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,(R Z6796 u68 68),Z1121,Z1121⟩,⟨Z2136,Z7384,Z2136,Z2136⟩,Z3352⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5587 u32 32) u96 96) u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1325,(R Z6903 u75 75),Z1325,Z1325⟩,⟨Z2336,Z7549,Z2336,Z2336⟩,Z3574⟩,⟨⟨Z701,(R Z5958 u68 68),Z701,Z701⟩,⟨(R Z1547 u96 96),(R Z7050 u75 75),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u116 Z2644 116),Z7735,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3792⟩,⟨⟨(R Z913 u84 84),Z6698,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1817 u103 103),(R Z7211 u75 75),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u121 Z2951 121),(R (R Z4451 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4546,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z975 20),(R Z6737 u68 68),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z7251 u75 75),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z302 7),(R (R Z5343 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1163 71),(R Z6829 u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2196,Z7438,Z2196,Z2196⟩,Z3424⟩,⟨⟨Z519,(R (R Z5615 u32 32) u96 96),Z519,Z519⟩,⟨Z1374,Z6939,Z1374,Z1374⟩,⟨(R Z2423 u48 48),Z7596,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3647⟩,⟨⟨(R u71 Z751 71),(R Z6218 u75 75),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),Z7088,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2761 117),Z7791,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4722,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1053 117),(R (R Z6756 u68 68) u75 75),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1992 7),Z7300,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u116 Z3106 116)⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z5433 u32 32) u96 96),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R Z1231 u84 84),(R Z6850 u68 68),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2242,Z7495,Z2242,Z2242⟩,Z3470⟩,⟨⟨Z641,(R (R (R Z5642 u32 32) u96 96) u127 127),Z641,Z641⟩,⟨(R u76 Z1430 76),Z6968,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7636,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3715⟩,⟨⟨(R u1 Z827 1),Z6426,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1743,Z7133,Z1743,Z1743⟩,(R u126 Z2818 126),Z4243⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1104,(R Z6781 u68 68),Z1104,Z1104⟩,⟨(R u57 Z2100 57),Z7347,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u1 Z392 1),(R Z5508 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z6887,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2284 76),Z7523,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3530⟩,⟨⟨Z681,Z5730,Z681,Z681⟩,⟨Z1490,Z7005,Z1490,Z1490⟩,⟨(R u116 Z2599 116),Z7705,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3756⟩,⟨⟨(R u20 Z878 20),Z6558,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1771,(R Z7191 u75 75),Z1771,Z1771⟩,(R u116 Z2911 116),(R (R (R Z4422 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨Z267,(R (R Z5239 u32 32) u96 96),Z267,Z267⟩,⟨Z1126,(R Z6800 u68 68),Z1126,Z1126⟩,⟨(R (R Z2159 u46 46) u58 58),Z7401,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3372⟩,⟨⟨Z472,(R (R (R Z5592 u32 32) u96 96) u100 100),Z472,Z472⟩,⟨Z1336,(R Z6909 u75 75),Z1336,Z1336⟩,⟨(R Z2345 u125 125),Z7563,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3591⟩,⟨⟨Z705,(R Z5978 u68 68),Z705,Z705⟩,⟨(R Z1574 u32 32),Z7060,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u116 Z2648 116),Z7745,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3830⟩,⟨⟨Z917,(R Z6716 u68 68),Z917,Z917⟩,⟨Z1833,(R Z7218 u75 75),Z1833,Z1833⟩,(R u121 Z2956 121),(R (R Z4462 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4468 u32 32) u96 96) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z956,(R Z6721 u68 68),Z956,Z956⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z7224 u75 75),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z285,(R (R (R Z5246 u32 32) u96 96) u127 127),Z285,Z285⟩,⟨(R u7 Z1135 7),(R Z6809 u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2173,Z7412,Z2173,Z2173⟩,Z3380⟩,⟨⟨(R u76 Z479 76),(R (R Z5598 u32 32) u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1341,Z6920,Z1341,Z1341⟩,⟨(R u126 Z2384 126),Z7580,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3606⟩,⟨⟨(R u7 Z716 7),(R Z6006 u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1600 u96 96),Z7068,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2665,Z7753,Z2665,Z2665⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4582,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z984 20),(R Z6742 u68 68),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u104 Z1953 104),(R Z7261 u75 75),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z316 7),(R (R Z5350 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R Z6835 u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2217,Z7454,Z2217,Z2217⟩,Z3441⟩,⟨⟨(R u76 (R (R Z593 u68 68) u75 75) 76),(R (R Z5622 u32 32) u96 96),(R u76 (R (R Z593 u68 68) u75 75) 76),(R u76 (R (R Z593 u68 68) u75 75) 76)⟩,⟨(R Z1390 u75 75),Z6950,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u112 (R u104 Z2482 104) 112),Z7605,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,Z3661⟩,⟨⟨(R (R (R Z783 u12 12) u32 32) u48 48),Z6318,(R (R (R Z783 u12 12) u32 32) u48 48),(R (R (R Z783 u12 12) u32 32) u48 48)⟩,⟨(R u65 Z1701 65),Z7099,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7827,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z4078⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4964,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u117 Z1064 117),(R Z6764 u68 68),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u112 (R u104 Z2070 104) 112),Z7312,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z339 7),(R (R Z5440 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),(R Z6859 u68 68),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2264 u12 12) u48 48),Z7506,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3503⟩,⟨⟨Z651,(R (R (R Z5651 u32 32) u96 96) u127 127),Z651,Z651⟩,⟨Z1464,Z6984,Z1464,Z1464⟩,⟨(R u121 Z2548 121),Z7661,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3726⟩,⟨⟨(R u65 Z847 65),Z6470,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1757,Z7149,Z1757,Z1757⟩,(R Z2848 u53 53),(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5193,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1110,(R Z6786 u68 68),Z1110,Z1110⟩,⟨(R u121 Z2119 121),Z7359,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3321⟩,⟨⟨(R u65 Z422 65),(R (R Z5513 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1312 u58 58),Z6892,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7533,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3563⟩,⟨⟨Z689,Z5777,Z689,Z689⟩,⟨(R Z1499 u125 125),Z7031,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2634 u52 52),Z7714,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3778⟩,⟨⟨Z899,Z6618,Z899,Z899⟩,⟨Z1788,(R Z7202 u75 75),Z1788,Z1788⟩,(R u57 Z2939 57),(R (R Z4433 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4506 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R Z6727 u68 68),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1903 117),(R Z7240 u75 75),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z292,Z5321,Z292,Z292⟩,⟨(R u7 Z1143 7),(R Z6814 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2185,Z7417,Z2185,Z2185⟩,Z3386⟩,⟨⟨Z483,(R (R Z5606 u32 32) u96 96),Z483,Z483⟩,⟨Z1358,Z6926,Z1358,Z1358⟩,⟨(R u126 Z2391 126),Z7587,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3611⟩,⟨⟨(R u7 Z723 7),Z6030,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1604 u96 96) u127 127),Z7074,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u116 Z2703 116),Z7765,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4614,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u20 Z996 20) u52 52),(R (R Z6748 u68 68) u75 75),(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨(R u104 Z1962 104),(R Z7275 u75 75),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z320 71),Z5388,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z1183 20),(R Z6841 u68 68),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2232,Z7464,Z2232,Z2232⟩,Z3447⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z5627 u32 32) u96 96),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1394,Z6956,Z1394,Z1394⟩,⟨(R u112 (R u104 Z2491 104) 112),Z7612,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3677⟩,⟨⟨(R u112 (R u76 Z797 76) 112),Z6370,(R u112 (R u76 Z797 76) 112),(R u112 (R u76 Z797 76) 112)⟩,⟨Z1713,Z7104,Z1713,Z1713⟩,(R u126 (R u117 Z2806 117) 126),(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4981 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,(R Z6769 u68 68),Z1077,Z1077⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z7322,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z363 71),Z5455,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1268 121),(R Z6866 u68 68),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2271,Z7514,Z2271,Z2271⟩,Z3515⟩,⟨⟨Z657,(R (R Z5679 u100 100) u127 127),Z657,Z657⟩,⟨Z1475,Z6992,Z1475,Z1475⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7689,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3733⟩,⟨⟨(R u65 Z854 65),Z6506,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1761 u100 100),Z7160,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u117 Z2852 117),(R (R Z4371 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5209 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1116,(R Z6793 u68 68),Z1116,Z1116⟩,⟨(R u121 Z2126 121),Z7371,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3326⟩,⟨⟨Z440,(R (R Z5519 u32 32) u96 96),Z440,Z440⟩,⟨Z1317,Z6897,Z1317,Z1317⟩,⟨Z2330,Z7545,Z2330,Z2330⟩,Z3569⟩,⟨⟨Z696,(R Z5816 u127 127),Z696,Z696⟩,⟨(R u126 Z1544 126),(R Z7045 u75 75),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 Z2640 116),Z7729,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3784⟩,⟨⟨Z910,Z6650,Z910,Z910⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z7207 u75 75),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u57 Z2947 57),(R (R Z4447 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4530,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z971 20),(R Z6733 u68 68),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1924,(R Z7245 u75 75),Z1924,Z1924⟩,(R u57 Z3021 57)⟩,⟨⟨Z296,(R (R (R Z5340 u32 32) u96 96) u100 100),Z296,Z296⟩,⟨(R u7 Z1149 7),(R Z6822 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2189,Z7430,Z2189,Z2189⟩,Z3413⟩,⟨⟨(R Z514 u12 12),(R (R Z5611 u32 32) u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1368,Z6935,Z1368,Z1368⟩,⟨Z2412,Z7591,Z2412,Z2412⟩,Z3642⟩,⟨⟨(R u71 Z740 71),Z6142,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1669 1),Z7082,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z7778,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4691 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1046 u53 53),(R (R Z6753 u68 68) u75 75),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1969,Z7294,Z1969,Z1969⟩,(R u64 Z3090 64)⟩,⟨⟨(R u71 Z327 71),(R Z5430 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1224,(R Z6847 u68 68),Z1224,Z1224⟩,⟨(R Z2239 u75 75),Z7491,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3456⟩,⟨⟨Z621,(R (R Z5638 u32 32) u96 96),Z621,Z621⟩,⟨(R u20 Z1409 20),Z6964,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2507,Z7622,Z2507,Z2507⟩,Z3710⟩,⟨⟨(R u1 Z817 1),Z6410,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1726,Z7122,Z1726,Z1726⟩,(R u126 Z2813 126),Z4214⟩⟩,⟨⟨⟨Z88,(R (R Z4986 u32 32) u96 96),Z88,Z88⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6775 u68 68),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2091 57),Z7328,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3231⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5476,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1276 121),(R Z6884 u75 75),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2278 76),Z7519,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3522⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5715,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1481,Z6998,Z1481,Z1481⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7696,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3741⟩,⟨⟨(R u20 Z866 20),Z6530,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1766,(R Z7184 u75 75),Z1766,Z1766⟩,Z2878,Z4386⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5235 u32 32) u96 96) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1123,(R Z6797 u68 68),Z1123,Z1123⟩,⟨Z2140,Z7392,Z2140,Z2140⟩,Z3353⟩,⟨⟨(R Z464 u12 12),(R (R (R Z5588 u32 32) u96 96) u100 100),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1326,(R Z6904 u75 75),Z1326,Z1326⟩,⟨Z2339,Z7551,Z2339,Z2339⟩,Z3577⟩,⟨⟨Z702,(R (R Z5962 u68 68) u75 75),Z702,Z702⟩,⟨Z1553,Z7054,Z1553,Z1553⟩,⟨(R u116 Z2645 116),Z7737,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3823⟩,⟨⟨(R Z914 u84 84),(R Z6713 u68 68),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1820,(R Z7212 u75 75),Z1820,Z1820⟩,(R u121 Z2952 121),(R (R Z4452 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4547,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z976 20),(R Z6738 u68 68),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7253 u75 75),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z304 7),(R (R Z5344 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z6830 u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2198,Z7440,Z2198,Z2198⟩,Z3425⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5616 u32 32) u96 96) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1376,Z6940,Z1376,Z1376⟩,⟨(R u112 Z2428 112),Z7598,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3651⟩,⟨⟨(R Z754 u75 75),Z6266,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u65 Z1694 65),Z7089,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2764 117),Z7795,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3899⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4726 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,(R (R Z6757 u68 68) u75 75),Z1054,Z1054⟩,⟨(R u7 Z1993 7),Z7301,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u116 Z3117 116)⟩,⟨⟨Z334,(R (R Z5434 u32 32) u96 96),Z334,Z334⟩,⟨(R Z1232 u96 96),(R Z6852 u68 68),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2244,Z7497,Z2244,Z2244⟩,Z3471⟩,⟨⟨Z646,(R (R Z5644 u32 32) u96 96),Z646,Z646⟩,⟨(R u76 Z1436 76),Z6975,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u121 Z2541 121),Z7637,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3716⟩,⟨⟨(R u1 Z830 1),Z6434,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1744,Z7138,Z1744,Z1744⟩,Z2825,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5000 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R Z6782 u68 68),Z1105,Z1105⟩,⟨(R u57 Z2102 57),Z7349,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5509 u32 32) u96 96) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1282,Z6888,Z1282,Z1282⟩,⟨(R u112 (R u76 Z2287 76) 112),Z7524,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,Z3531⟩,⟨⟨Z683,Z5741,Z683,Z683⟩,⟨(R Z1495 u125 125),Z7008,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u116 Z2602 116),Z7706,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3757⟩,⟨⟨(R u20 Z879 20),Z6566,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1773,(R Z7194 u75 75),Z1773,Z1773⟩,(R u116 (R u104 Z2916 104) 116),(R (R (R Z4423 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨Z268,(R (R Z5241 u32 32) u96 96),Z268,Z268⟩,⟨Z1127,(R Z6802 u68 68),Z1127,Z1127⟩,⟨(R (R Z2161 u46 46) u58 58),Z7403,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3373⟩,⟨⟨Z473,(R (R (R Z5593 u32 32) u96 96) u100 100),Z473,Z473⟩,⟨Z1337,(R Z6911 u75 75),Z1337,Z1337⟩,⟨(R Z2346 u125 125),Z7568,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3593⟩,⟨⟨(R u7 Z707 7),(R Z5986 u68 68),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1578 u32 32),Z7061,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u116 Z2649 116),Z7747,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3833⟩,⟨⟨(R u20 Z922 20),(R Z6717 u68 68),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z7219 u75 75),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,(R u121 Z2957 121),(R (R Z4463 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26784 ok26784)
