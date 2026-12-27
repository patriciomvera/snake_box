import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s36654 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 8781442895090918227990) (lf 90117)) (node (lf 12013887651) (lf 8265105201110486532124) (lf 12013887651) (lf 12013887651)) (node (lf 13758980291) (lf 9371810780636921724982) (lf 13758980291) (lf 13758980291)) (node (lf 135805189808295) (lf 1103473178103300116) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 352267) (lf 1026906483658555403) (lf 999907975236206624) (lf 352267)) (node (lf 1062946280693907596) (lf 1008918473160097832) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134467) (lf 981902372551442490) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 7305541231908302716936) (lf 974947) (lf 974947))) (node (node (lf 5570224147) (lf 123154631229498) (lf 130854232637508) (lf 5570224147)) (node (lf 11437512780695877238806) (lf 8412634126500250615852) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622509781) (lf 9371954901322555981888) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204243271902) (lf 6493920523659648335884) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 87421711769747) (lf 7895981168451274506268) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362477601) (lf 954875276826345524) (lf 4362477601) (lf 4362477601)) (node (lf 140202699579599) (lf 9371954912317672259668) (lf 140202699579599) (lf 140202699579599)) (node (lf 3522857) (lf 5682272796012252938260) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335429) (lf 3359079) (lf 1071939182068793366) (lf 1335429)) (node (lf 125355869642884) (lf 94561892663336) (lf 125355869642884) (lf 125355869642884)) (node (lf 129756131049612) (lf 8265105215404137693238) (lf 129756131049612) (lf 129756131049612)) (node (lf 16040681643) (lf 134700509724698) (lf 16040681643) (lf 16040681643))) (node (node (lf 112710479093893) (lf 94567060275244) (lf 828755801064947750) (lf 112710479093893)) (node (lf 12819243183) (lf 864785690750517292) (lf 12819243183) (lf 12819243183)) (node (lf 1098997070630109332) (lf 1117015860944044090) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1728691) (lf 693629113969360904) (lf 1728691) (lf 1728691))) (node (node (lf 10182981046450943836164) (lf 117656804573256) (lf 1071965570347876420) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 9150593961442522431532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558295504352788506) (lf 1035944469373550664) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3547567) (lf 8781325796003048243212) (lf 3547567) (lf 3547567))) (node (node (lf 2214830093) (lf 1116978477548339228) (lf 2214830093) (lf 2214830093)) (node (lf 15235375299) (lf 1144030862041055284) (lf 15235375299) (lf 15235375299)) (node (lf 123709958095064) (lf 8855446081551400173658) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359031) (lf 81368424120340) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3424627) (lf 101165405077530) (lf 4630585349)) (node (lf 1035927981061849222) (lf 117653515960360) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972619) (lf 1008911876090232890) (lf 14966972619) (lf 14966972619)) (node (lf 15906480301) (lf 1103500666968145956) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302673) (lf 117653515960331) (lf 8191327237512327004198) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 8264961094718503436332) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610110881991) (lf 1080969471201968192) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114800375) (lf 7305676339897124077576) (lf 17114800375) (lf 17114800375))) (node (node (lf 84023517546408279781031942) (lf 963886877550231636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 483381) (lf 4832313396) (lf 483381) (lf 483381)) (node (lf 15101305037) (lf 1117018059967332424) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 891789696731185164) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 1008892084880883740) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 1080987063388209204) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859779) (lf 1103458883646619656) (lf 1859779) (lf 1859779)) (node (lf 3211591) (lf 8781442893991406600212) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122439) (lf 3441023) (lf 972874282441244704) (lf 1122439)) (node (lf 783720904639398026) (lf 123151745237032) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12396716463577138528272) (lf 954875276826345530) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 140203907735727) (lf 134704671424600) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3288473613) (lf 1026920779659116598) (lf 7969849220534656024624) (lf 3288473613)) (node (lf 1466419) (lf 7527136367765052981292) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 9371900858127027437632) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130777) (lf 909801896486141960) (lf 16712130777) (lf 16712130777))) (node (node (lf 12416360585) (lf 1117015861950873696) (lf 12416360585) (lf 12416360585)) (node (lf 106115691372719) (lf 1008911876090232884) (lf 106115691372719) (lf 106115691372719)) (node (lf 105785658228184424664121374) (lf 9371954907919625748556) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277083) (lf 7969786150348663422988) (lf 3277083) (lf 3277083))) (node (node (lf 87046201075363972919820304) (lf 954848888547246108) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 40136939708425) (lf 954863182198292534) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400242012121219110) (lf 1103463281961631756) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3293521) (lf 101165136347158) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 972878684648833046) (lf 155655)) (node (lf 55528894275619) (lf 9150566931048665137180) (lf 55528894275619) (lf 55528894275619)) (node (lf 14698504387) (lf 1035927976699035702) (lf 14698504387) (lf 14698504387)) (node (lf 16712081639) (lf 1103512760522489876) (lf 16712081639) (lf 16712081639))) (node (node (lf 1400971) (lf 3892641803) (lf 7969741127546529169444) (lf 1400971)) (node (lf 3288719403) (lf 1026937269984591912) (lf 3288719403) (lf 3288719403)) (node (lf 8043744303020015894674) (lf 1080981565829988410) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 811059) (lf 7010429355525432049672) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 131950724382778) (lf 972888582535184458) (lf 14161191059)) (node (lf 105015777091751) (lf 8265096202707324796972) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272279) (lf 9372062987713613070400) (lf 15101272279) (lf 15101272279)) (node (lf 1148553160883421374) (lf 7305577262904345001996) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8043492070650799079562) (lf 819740897712701468) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953567416) (lf 1026932871938015284) (lf 12953567416) (lf 12953567416)) (node (lf 9371954918371161194654) (lf 8265123247394833252438) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3309867) (lf 6125012668180596998164) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597575) (lf 3539303) (lf 8781623039076013375510) (lf 1597575)) (node (lf 56628003282983) (lf 981879282806915112) (lf 56628003282983) (lf 56628003282983)) (node (lf 1695823) (lf 8412724203990356328502) (lf 1695823) (lf 1695823)) (node (lf 130857723052202) (lf 16443179040) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 7527046280383705464964) (lf 100064618266676) (lf 101166210383910) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 963864884029063212) (lf 16040452267) (lf 16040452267)) (node (lf 52232775721031) (lf 1144039658134208570) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007253) (lf 891787497707929608) (lf 2007253) (lf 2007253))) (node (node (lf 14295474325) (lf 125353386082376) (lf 8191327255104513048646) (lf 14295474325)) (node (lf 9076653869361651826838) (lf 100059450884148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 1008923970718318664) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 828747003226963980) (lf 3227913) (lf 3227913))) (node (node (lf 121506572181645) (lf 7822239228152575868956) (lf 121506572181645) (lf 121506572181645)) (node (lf 46734412161093) (lf 1035945568885194804) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 9150666044325327929434) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 828752501322055700) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 891797393312874522) (lf 4630683653)) (node (lf 22542605918217) (lf 126450682724392) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040845519) (lf 1116998268757737530) (lf 16040845519) (lf 16040845519)) (node (lf 69826438291535) (lf 1103492970520854566) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433739) (lf 125351036878859) (lf 7305703380186586021930) (lf 1433739)) (node (lf 106114751783085) (lf 94562832302124) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804250415255) (lf 7896125303430559924288) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783975) (lf 7969786148149640167432) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282224791) (lf 1008922874092453972) (lf 12282224791) (lf 12282224791)) (node (lf 532525) (lf 119852807700532) (lf 532525) (lf 532525)) (node (lf 14832738461) (lf 1144050653250650184) (lf 14832738461) (lf 14832738461)) (node (lf 3178773) (lf 828752500785184780) (lf 3178773) (lf 3178773))) (node (node (lf 6375858207) (lf 1116978477548388380) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 1080989262411497524) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 195719848542276) (lf 134699301470216) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342663) (lf 999900282278887444) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 112159246352395) (lf 108863999754272) (lf 1122313)) (node (lf 24741897609229) (lf 139646432919592) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1026932871938015290) (lf 1728595) (lf 1728595)) (node (lf 17114718415) (lf 134703462531140) (lf 17114718415) (lf 17114718415))) (node (node (lf 139273) (lf 4832313355) (lf 8781541988576371720240) (lf 139273)) (node (lf 3959873587) (lf 8486367059599694495788) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603593) (lf 8855401031261475225664) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007277) (lf 7453376393276635529224) (lf 2007277) (lf 2007277))) (node (node (lf 101165137297544) (lf 1080989263955099748) (lf 101165137297544) (lf 101165137297544)) (node (lf 140200686117023) (lf 1116998268757737524) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025195727) (lf 9372026965513663807564) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 891813890684928012) (lf 3244321) (lf 3244321))) (node (node (lf 2617548835) (lf 1144000075715379228) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 1026920777309962294) (lf 5973286981) (lf 5973286981)) (node (lf 15504007367) (lf 1103472078054785036) (lf 15504007367) (lf 15504007367)) (node (lf 3424597) (lf 999881586956828694) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548875) (lf 3490145) (lf 7305766419586253045782) (lf 548875)) (node (lf 55528894341157) (lf 9150593952646429409308) (lf 55528894341157) (lf 55528894341157)) (node (lf 5167996941) (lf 8265060179407863906358) (lf 5167996941) (lf 5167996941)) (node (lf 16108011748) (lf 134702523662358) (lf 16108011748) (lf 16108011748))) (node (node (lf 80999653353768227677749252) (lf 117656804573224) (lf 101166076166180) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 1026940568519524392) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 1026940568519524410) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007267) (lf 8781316786604770230280) (lf 2007267) (lf 2007267))) (node (node (lf 12013756563) (lf 105562176553024) (lf 972881979022803006) (lf 12013756563)) (node (lf 135802102669479) (lf 8265105209906579554348) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885013) (lf 1008918473160097864) (lf 16711885013) (lf 16711885013)) (node (lf 3227907) (lf 8781316788803793485836) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 918820090991247388) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 1144026463994478644) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 8412724221582542372950) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 693635711039127572) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3309935) (lf 101165404782618) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 1116987273641295912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 909391) (lf 9371972910223507357750) (lf 909391) (lf 909391)) (node (lf 1941733) (lf 134704670638112) (lf 1941733) (lf 1941733))) (node (node (lf 253963) (lf 9328607284) (lf 999900283486847014) (lf 253963)) (node (lf 1450033) (lf 1035922479140732972) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 1144050653250650170) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147479) (lf 738665110243147784) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 136348502523976) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 963870381587218484) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253801626) (lf 1008926169741606984) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178765) (lf 7969687071156861091852) (lf 3178765) (lf 3178765))) (node (node (lf 990878240020267148) (lf 9150404801462079504412) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042086981) (lf 1008926169741606964) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024035) (lf 9150612004428334268512) (lf 6913024035) (lf 6913024035)) (node (lf 3309887) (lf 7969741118750436147220) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 101166210138144) (lf 10000375941)) (node (lf 1333088032240467976) (lf 100059450884136) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7584096335) (lf 117653516124218) (lf 7584096335) (lf 7584096335)) (node (lf 110621361578709332299202606) (lf 134702523826218) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1695879) (lf 136347495333899) (lf 855785096081817648) (lf 1695879)) (node (lf 132504104607917) (lf 981879282807029804) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804653068487) (lf 8486421113790339317824) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781943) (lf 909828288926007304) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782210711) (lf 1008923973335646294) (lf 118209782210711) (lf 118209782210711)) (node (lf 368669) (lf 131948912001076) (lf 368669) (lf 368669)) (node (lf 69825498701915) (lf 8855401037858544992332) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 7969741114352389636108) (lf 3211543) (lf 3211543))) (node (node (lf 12819095703) (lf 8043645193033766928412) (lf 12819095703) (lf 12819095703)) (node (lf 127008023109831) (lf 1117019159478976564) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369789605) (lf 134702523547656) (lf 15369789605) (lf 15369789605)) (node (lf 3195211) (lf 972858889278619668) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79791760605864921497911300) (lf 85765396856843) (lf 891817184522125344) (lf 79791760605864921497911300)) (node (lf 97318390292645) (lf 1144019866924613672) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933395) (lf 1144026463994478650) (lf 5704933395) (lf 5704933395)) (node (lf 9372026984762097385646) (lf 134706147213380) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 9731940489) (lf 112159514787898) (lf 909831590682116158) (lf 9731940489)) (node (lf 3557072917) (lf 954857684640268332) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882121) (lf 8412697187890150195264) (lf 66526426882121) (lf 66526426882121)) (node (lf 2089087) (lf 8191327221019652587528) (lf 2089087) (lf 2089087))) (node (node (lf 118759605059720) (lf 819740897712603164) (lf 118759605059720) (lf 118759605059720)) (node (lf 1144019871287656622) (lf 117653516124212) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 123710025162911) (lf 9150548947436481200212) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309861) (lf 855760899578249228) (lf 3309861) (lf 3309861))) (node (node (lf 6644097059) (lf 8855355975473992138780) (lf 6644097059) (lf 6644097059)) (node (lf 12101460469257547055112) (lf 864791188845625398) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040911015) (lf 1103492968776024076) (lf 16040911015) (lf 16040911015)) (node (lf 3408215) (lf 828753600967917590) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 891795194289618966) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 9371981903129110954012) (lf 94569074278532) (lf 94569074278532)) (node (lf 121509793849485) (lf 8486457137089800208438) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040960171) (lf 1103512760656707606) (lf 16040960171) (lf 16040960171))) (node (node (lf 95118293082253) (lf 94561490010123) (lf 891802890871013412) (lf 95118293082253)) (node (lf 7449468967) (lf 1144039658134208552) (lf 7449468967) (lf 7449468967)) (node (lf 1531270608053633044) (lf 1144034160575987770) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023635) (lf 675614715459846152) (lf 2023635) (lf 2023635))) (node (node (lf 46732801122323) (lf 112159246352456) (lf 8191327250706466537534) (lf 46732801122323)) (node (lf 100617327796375) (lf 8855419034664868462636) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 1144026463994478664) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 675616914483101708) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 1008892084880834588) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 1026937269984591924) (lf 13624729795) (lf 13624729795)) (node (lf 6510288929) (lf 8486529212276024311894) (lf 6510288929) (lf 6510288929)) (node (lf 3375413) (lf 747678904554356756) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3457393) (lf 972862187813208090) (lf 1089541)) (node (lf 127005875298467) (lf 105557411659816) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 918839882200645690) (lf 6375989319) (lf 6375989319)) (node (lf 16175177933) (lf 134702523777060) (lf 16175177933) (lf 16175177933))) (node (node (lf 647215) (lf 9328721972) (lf 8191210143922015158310) (lf 647215)) (node (lf 35737416605737) (lf 819749694074175532) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511405016791359471638) (lf 981890277923422272) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800631) (lf 747672309497905160) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256632915856606773254) (lf 1035940073541779532) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959775259) (lf 1080963973643681844) (lf 3959775259) (lf 3959775259)) (node (lf 14832853205) (lf 1035951066443415624) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 792710503452639244) (lf 3293453) (lf 3293453))) (node (node (lf 2214846487) (lf 918820090991296540) (lf 2214846487) (lf 2214846487)) (node (lf 97926681115941660810297348) (lf 1117012562409111604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789603) (lf 9150666047623862812768) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 7010555462912068419604) (lf 3195205) (lf 3195205)))) (node (node (node (lf 73735) (lf 3416479) (lf 101166881308704) (lf 73735)) (node (lf 10994466657705893576714) (lf 105557411708968) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7584096329) (lf 126450682888250) (lf 7584096329) (lf 7584096329)) (node (lf 16175194319) (lf 1103500667773452336) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842271574581133446) (lf 100064886734902) (lf 999900284157935664) (lf 7600842271574581133446)) (node (lf 1080969475564880044) (lf 1080958476085575724) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9076798002144061571270) (lf 7896161332227578953792) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 206716307161176) (lf 855758700554993672) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14563860629) (lf 1008926172358901850) (lf 14563860629) (lf 14563860629)) (node (lf 69823350956087) (lf 918839882200645684) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232909938719) (lf 9371927886321861476428) (lf 52232909938719) (lf 52232909938719)) (node (lf 3326231) (lf 828759097855049740) (lf 3326231) (lf 3326231))) (node (node (lf 53330676293661) (lf 8855301932278463594524) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035945575865442438) (lf 1144050653250650164) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 61029808365639) (lf 1103492968507588616) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178833) (lf 693636808134836246) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79174032212100) (lf 918820095219302428) (lf 118753161936928) (lf 79174032212100)) (node (lf 97318390243469) (lf 125351037042728) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 1035944469373550650) (lf 14698586323) (lf 14698586323)) (node (lf 16175194349) (lf 5682227753418909384712) (lf 16175194349) (lf 16175194349))) (node (node (lf 1204243) (lf 119852807700491) (lf 108863999754308) (lf 1204243)) (node (lf 34638307581975) (lf 1116987273641525292) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 8412724209487914467392) (lf 66526963769417) (lf 66526963769417)) (node (lf 1720444884563509310) (lf 666609712812425228) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 50031738740763) (lf 774704901707366428) (lf 50031738740763) (lf 50031738740763)) (node (lf 1144019320927797406) (lf 126450682888244) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699612375) (lf 9150566961834990714964) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260711) (lf 1071933684510654476) (lf 3260711) (lf 3260711))) (node (node (lf 15235063971) (lf 8855392004271011168284) (lf 15235063971) (lf 15235063971)) (node (lf 12175256455500754599946) (lf 8265006136212335362102) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407143526599) (lf 1103464382010146836) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211609) (lf 7010555464011580047382) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 855785094336987158) (lf 155653)) (node (lf 15235113123) (lf 9150548916650155622428) (lf 15235113123) (lf 15235113123)) (node (lf 14698520779) (lf 954863182198407222) (lf 14698520779) (lf 14698520779)) (node (lf 9076870067985174806694) (lf 134702523645972) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 614411) (lf 1116978478555529244) (lf 1071965570347876384) (lf 614411)) (node (lf 1062944631225090188) (lf 1026932871938015272) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 1008923970718318650) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 5534689829625983565832) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 125351036928011) (lf 972886383511928902) (lf 10134659219)) (node (lf 105015777091763) (lf 8855355984270085161004) (lf 105015777091763) (lf 105015777091763)) (node (lf 136903762043093) (lf 8855464081656258527296) (lf 136903762043093) (lf 136903762043093)) (node (lf 140204243271870) (lf 828743704692031500) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 120407194837147) (lf 8043555121041219354652) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389105) (lf 963882476215304244) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202699579551) (lf 9150611997831264501844) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162411) (lf 6493929535256949604372) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597573) (lf 3408231) (lf 7969885235038023893014) (lf 1597573)) (node (lf 1368103) (lf 864785690750451752) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464460) (lf 9371909859828724056118) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15235375275) (lf 1103500666297057306) (lf 15235375275) (lf 15235375275))) (node (node (lf 112711552966797) (lf 954857688062918700) (lf 828759099599880230) (lf 112711552966797)) (node (lf 16040468655) (lf 94562832252972) (lf 16040468655) (lf 16040468655)) (node (lf 1098999269653364884) (lf 1144037459110920250) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1108019663920054450) (lf 7305604282303086018568) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10537312403) (lf 123151745351687) (lf 972888576092618820) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 8855464070661142249516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350219) (lf 1117009263874179144) (lf 122610379350219) (lf 122610379350219)) (node (lf 3383707) (lf 6051225687487578062860) (lf 3383707) (lf 3383707))) (node (node (lf 1946329101) (lf 1144000075715215388) (lf 1946329101) (lf 1946329101)) (node (lf 1017928978064261315) (lf 981902372551442484) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 15101313244) (lf 9150593986731289870426) (lf 15101313244) (lf 15101313244)) (node (lf 3408183) (lf 891794094777696276) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409392645) (lf 3506547) (lf 891813891624452122) (lf 1409392645)) (node (lf 1035927981531652230) (lf 119852807651368) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714443) (lf 1026926274868150330) (lf 16040714443) (lf 16040714443)) (node (lf 1957999) (lf 1103512761596231716) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 119852807651339) (lf 8781650069469870669862) (lf 1433745)) (node (lf 91882494582086001678942224) (lf 8412535047308448284716) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881943) (lf 1116998268757803072) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130791) (lf 828759097586614280) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671546515) (lf 963886874261880843) (lf 10671546515) (lf 10671546515)) (node (lf 483373) (lf 112155286782004) (lf 483373) (lf 483373)) (node (lf 15101304989) (lf 1080990361923141704) (lf 15101304989) (lf 15101304989)) (node (lf 3260687) (lf 972854491231813644) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 1026906483658801180) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 1117015860944044084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859747) (lf 1103463281693196296) (lf 1859747) (lf 1859747)) (node (lf 3227975) (lf 101165002424340) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 3473791) (lf 1071953475719790624) (lf 1237127)) (node (lf 1417261) (lf 125351036928040) (lf 1417261) (lf 1417261)) (node (lf 12396716473472877428752) (lf 963882476215304250) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 17114718439) (lf 134705074077790) (lf 17114718439) (lf 17114718439))) (node (node (lf 139277) (lf 1080963975187660854) (lf 891809487940780080) (lf 139277)) (node (lf 3691421747) (lf 7822284272944942678060) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 8043744292016778559552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130745) (lf 972852292208853000) (lf 16712130745) (lf 16712130745))) (node (node (lf 14563844233) (lf 1117015860944044043) (lf 14563844233) (lf 14563844233)) (node (lf 106115691372703) (lf 1026926274868150324) (lf 106115691372703) (lf 106115691372703)) (node (lf 105785658228184424395685918) (lf 8486529206778466173004) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326235) (lf 8781442889593360089100) (lf 3326235) (lf 3326235))) (node (node (lf 10625756967207516225552) (lf 1008892084880998428) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5973286983) (lf 963870381587251254) (lf 5973286983) (lf 5973286983)) (node (lf 13208400238163494748198) (lf 1103464381473275916) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342673) (lf 82467935748118) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548871) (lf 3342687) (lf 999900282413105174) (lf 548871)) (node (lf 29140078370853) (lf 9371927859933582409756) (lf 29140078370853) (lf 29140078370853)) (node (lf 8043708269824413548682) (lf 1116992771199664182) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712081637) (lf 134700240994326) (lf 16712081637) (lf 16712081637))) (node (node (lf 1663115) (lf 105562176487464) (lf 828755800930730020) (lf 1663115)) (node (lf 3288719399) (lf 1117009263874179112) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 1117010363385823290) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 666607516205088776) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 136347495383051) (lf 999917876880851032) (lf 10403111059)) (node (lf 105015777091735) (lf 8412670155297269645356) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885015) (lf 954875276826345544) (lf 16711885015) (lf 16711885015)) (node (lf 3162371) (lf 7453151215494289850380) (lf 3162371) (lf 3162371))) (node (node (lf 981871590655615114) (lf 85765799706652) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12953567408) (lf 1035940071326974004) (lf 12953567408) (lf 12953567408)) (node (lf 9371954918371161129118) (lf 8412697199984778100822) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326251) (lf 6272586620770541846548) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1204363) (lf 3162479) (lf 738675003700281370) (lf 1204363)) (node (lf 56628540153895) (lf 1008900880973791272) (lf 56628540153895) (lf 56628540153895)) (node (lf 647243) (lf 8855446061760190873654) (lf 647243) (lf 647243)) (node (lf 129757540335786) (lf 134702925594656) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 139275) (lf 100059182432267) (lf 891813892429758502) (lf 139275)) (node (lf 12819226791) (lf 981879282806980652) (lf 12819226791) (lf 12819226791)) (node (lf 52232775720983) (lf 1117019159478976570) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 972852292208558088) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 126452897726536) (lf 8781623065464292442182) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 864791188308672564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 1080981565829988424) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 7010456379322219577356) (lf 3260681) (lf 3260681))) (node (node (lf 86321998758028) (lf 7896026204447548293148) (lf 86321998758028) (lf 86321998758028)) (node (lf 55530505183301) (lf 1080981565829988404) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040483) (lf 9372026973210245202010) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 7305649324896429572116) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 101166075904032) (lf 9463472261)) (node (lf 26940786663433) (lf 131948911951912) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302231113) (lf 1144019866924613690) (lf 5302231113) (lf 5302231113)) (node (lf 69826438291503) (lf 1103500667102363686) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695883) (lf 126452897726516) (lf 7969786166841337839658) (lf 1695883)) (node (lf 132503030849709) (lf 918828887084318764) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976631495) (lf 8043699256020504772672) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114783959) (lf 855785093397463048) (lf 17114783959) (lf 17114783959))) (node (node (lf 14429708439) (lf 1026937272333533268) (lf 14429708439) (lf 14429708439)) (node (lf 532509) (lf 123151745237044) (lf 532509) (lf 532509)) (node (lf 8265136760400524181660) (lf 8486457149184428113996) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195157) (lf 7305649320498383061004) (lf 3195157) (lf 3195157))) (node (node (lf 10671579287) (lf 1144000075715264540) (lf 10671579287) (lf 10671579287)) (node (lf 118211393151171) (lf 1117018059967332404) (lf 118211393151171) (lf 118211393151171)) (node (lf 195719848542244) (lf 1103472077786349576) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457353) (lf 855765297624760340) (lf 3457353) (lf 3457353)))) (node (node (node (lf 40134926016521) (lf 123154362793995) (lf 118759604551712) (lf 40134926016521)) (node (lf 3020251149) (lf 981890277923356712) (lf 3020251149) (lf 3020251149)) (node (lf 5839167571) (lf 1035940071326974010) (lf 5839167571) (lf 5839167571)) (node (lf 17114718383) (lf 134703730999364) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288604689) (lf 9328721978) (lf 8781623053369664536624) (lf 3288604689)) (node (lf 12282388643) (lf 8855301941074556616748) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 9150548936441364922432) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007261) (lf 7969885227341442498568) (lf 2007261) (lf 2007261))) (node (node (lf 118757323341960) (lf 1080990363466727526) (lf 118757323341960) (lf 118757323341960)) (node (lf 140200551833775) (lf 1144019866924613684) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862875) (lf 9372062994310682837068) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277089) (lf 909828289194442764) (lf 3277089) (lf 3277089))) (node (node (lf 2885984291) (lf 7822338307344378200092) (lf 2885984291) (lf 2885984291)) (node (lf 4899512329) (lf 1035927976698921014) (lf 4899512329) (lf 4899512329)) (node (lf 15504007335) (lf 1103473177566429196) (lf 15504007335) (lf 15504007335)) (node (lf 3473749) (lf 828752501456273430) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 7969849206241004863510) (lf 286739)) (node (lf 88255274378863047984037892) (lf 9371954881531346681884) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 42336231399437) (lf 8855355989767643299894) (lf 42336231399437) (lf 42336231399437)) (node (lf 16644882660) (lf 134700241289238) (lf 16644882660) (lf 16644882660))) (node (node (lf 81000833945388945089052676) (lf 123154362794024) (lf 909828290805055524) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 1026943867054456872) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522516036) (lf 1035947767908483130) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007251) (lf 5682272789415183171592) (lf 2007251) (lf 2007251))) (node (node (lf 14161240211) (lf 105557948629003) (lf 1071961172301348926) (lf 14161240211)) (node (lf 135802102669463) (lf 8412679162496524402732) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711950553) (lf 1035940071326974024) (lf 16711950553) (lf 16711950553)) (node (lf 3285391) (lf 5682272791614206427148) (lf 3285391) (lf 3285391))) (node (node (lf 18143888236565) (lf 954848888547082268) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 963886874261880884) (lf 5033730115) (lf 5033730115)) (node (lf 6510338137) (lf 8855446079352376918102) (lf 6510338137) (lf 6510338137)) (node (lf 3244337) (lf 7305604288900155785236) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3342703) (lf 855768595756744730) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 1144008871808172072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214727) (lf 9371981917422762115126) (lf 5302214727) (lf 5302214727)) (node (lf 1941709) (lf 134705073340448) (lf 1941709) (lf 1941709))) (node (node (lf 385035) (lf 105557411659787) (lf 1071957877524906022) (lf 385035)) (node (lf 35737416622121) (lf 1080958476085526572) (lf 35737416622121) (lf 35737416622121)) (node (lf 65427317907479) (lf 918839882200711232) (lf 65427317907479) (lf 65427317907479)) (node (lf 8121147447) (lf 7305649318299359805448) (lf 8121147447) (lf 8121147447))) (node (node (lf 47830836371475) (lf 139647037456456) (lf 47830836371475) (lf 47830836371475)) (node (lf 16711688377) (lf 1008906378532012084) (lf 16711688377) (lf 16711688377)) (node (lf 990912328639266970) (lf 1035947767908483144) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195149) (lf 738667307118886924) (lf 3195149) (lf 3195149))) (node (node (lf 120956816359564) (lf 9371765730346996776988) (lf 120956816359564) (lf 120956816359564)) (node (lf 55531042021381) (lf 1026940568519524404) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504023779) (lf 9371972933313251541088) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 6494019607249497178132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 972868784883023904) (lf 11074117765)) (node (lf 1333091880732508168) (lf 864791188308672552) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 6510190665) (lf 119852807815226) (lf 6510190665) (lf 6510190665)) (node (lf 13503584176538181550126) (lf 134701583466538) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433759) (lf 136348770959412) (lf 101166881472560) (lf 1433759)) (node (lf 132503030833297) (lf 1008900880973905964) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976533143) (lf 8855355995265201438784) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577650871) (lf 972878683709308936) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026205551422750854) (lf 1026938371845161046) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564735) (lf 136347495383092) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 8265123241897275113548) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227927) (lf 6494019602851450667020) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 8265006121918684200988) (lf 14966579351) (lf 14966579351)) (node (lf 963883583311200390) (lf 1144040757645852724) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906676901) (lf 1103486371437723656) (lf 15906676901) (lf 15906676901)) (node (lf 3244363) (lf 1071938082557165588) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740205152082650513412) (lf 85771235524636) (lf 972881979022753824) (lf 9740205152082650513412)) (node (lf 97318390292621) (lf 112155286896680) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 963886874261880890) (lf 6107619411) (lf 6107619411)) (node (lf 1974385) (lf 1103512763877933126) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 116553870163979) (lf 972881985465417790) (lf 11879456909)) (node (lf 1387137825643986964) (lf 981879282807144492) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287332425) (lf 8855419045659984740416) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826438225983) (lf 8781623031379431981064) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118759605043336) (lf 85765799608348) (lf 118759605043336) (lf 118759605043336)) (node (lf 1144019871287656606) (lf 119852807815220) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 140202833862863) (lf 9371909876321398472788) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162407) (lf 7969849200743446724620) (lf 3162407) (lf 3162407))) (node (node (lf 11208532131) (lf 9371864809538799108124) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 7527136373262611120182) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 1103500665357533196) (lf 16577781959) (lf 16577781959)) (node (lf 3424599) (lf 6494019608349008805910) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 909809593067536406) (lf 1106053)) (node (lf 125355869642914) (lf 9372062967922403770396) (lf 125355869642914) (lf 125355869642914)) (node (lf 130305886871693) (lf 8855392018564662329398) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906463915) (lf 134700509429786) (lf 15906463915) (lf 15906463915))) (node (node (lf 112710479126669) (lf 94567328546860) (lf 972867685371641892) (lf 112710479126669)) (node (lf 7449600047) (lf 1144050653250650152) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522401300) (lf 1026943867054456890) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023603) (lf 7305586267904576503816) (lf 2023603) (lf 2023603))) (node (node (lf 46732801187861) (lf 112159514787912) (lf 8781623061066245931070) (lf 46732801187861)) (node (lf 105015642742935) (lf 8412724198492798189612) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275530) (lf 963886874261880904) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3449251) (lf 7305586270103599759372) (lf 3449251) (lf 3449251))) (node (node (lf 1946378261) (lf 1026906483658752028) (lf 1946378261) (lf 1946378261)) (node (lf 14161600707) (lf 1035944469373550644) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315872) (lf 9371981935014948159574) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391797) (lf 765693303332274196) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3482023) (lf 999883785980084250) (lf 872488965)) (node (lf 127005875364007) (lf 4832264232) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731143) (lf 954868679756480570) (lf 7449731143) (lf 7449731143)) (node (lf 16175177901) (lf 1103486373316771876) (lf 16175177901) (lf 16175177901))) (node (node (lf 81605370723245044590002182) (lf 112155286732811) (lf 891803990382641190) (lf 81605370723245044590002182)) (node (lf 62125695672361) (lf 7084369473998944649260) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110882003) (lf 1008911876090298432) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986798679) (lf 7305658325498614562824) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777031044682629126) (lf 1080976069815566412) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576050203) (lf 1116992771199516724) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 1080987063388209224) (lf 14832853197) (lf 14832853197)) (node (lf 3326221) (lf 101164465258508) (lf 3326221) (lf 3326221))) (node (node (lf 4228128799) (lf 954848888547131420) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 1144034160575987764) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 9372026976508780085344) (lf 1892579) (lf 1892579)) (node (lf 3227973) (lf 792714902841458708) (lf 3227973) (lf 3227973)))) (node (node (node (lf 188423) (lf 3359103) (lf 855780690384781344) (lf 188423)) (node (lf 10994520702000933650442) (lf 4832313384) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6510157841) (lf 131948912115770) (lf 6510157841) (lf 6510157841)) (node (lf 16175194287) (lf 134702926594110) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 100064618414134) (lf 1071957878195994672) (lf 1187857)) (node (lf 1080961229026328720) (lf 1116987273641410604) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8191327264458147414166) (lf 8265096213702441074752) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 25233924214) (lf 7305766411889671651336) (lf 25233924214) (lf 25233924214))) (node (node (lf 12416376969) (lf 1026943869403299936) (lf 12416376969) (lf 12416376969)) (node (lf 69823216705591) (lf 954868679756480564) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364418591) (lf 8412724216084984234060) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162395) (lf 7010555458514021908492) (lf 3162395) (lf 3162395))) (node (node (lf 10625612834976808796176) (lf 9150449837458353291292) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8486466157489704943750) (lf 864791188308705334) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 65428391780423) (lf 1103500665089097736) (lf 65428391780423) (lf 65428391780423)) (node (lf 3211601) (lf 7010456384819777716246) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1138699) (lf 954848891969896476) (lf 122052099473440) (lf 1138699)) (node (lf 130304007577741) (lf 126450682888232) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916739) (lf 1080980466318344250) (lf 14295916739) (lf 14295916739)) (node (lf 16175194289) (lf 630578716770140168) (lf 16175194289) (lf 16175194289))) (node (node (lf 1543675923) (lf 119856096297018) (lf 111063023042628) (lf 1543675923)) (node (lf 65424633159703) (lf 1144008871808401452) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691792317210438565960) (lf 8486511185782886891584) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204310388959) (lf 6051198665889813790732) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 85231410240267290920763402) (lf 7084324429206577840156) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 131948912115764) (lf 1581121) (lf 1581121)) (node (lf 122610245099679) (lf 8412724220483030745172) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309863) (lf 7969885229540465754124) (lf 3309863) (lf 3309863))) (node (node (lf 11476983971) (lf 9150539909450900865052) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 8412580088802280210486) (lf 120410416455883) (lf 120410416455883)) (node (lf 127008828350631) (lf 1103466581033435156) (lf 127008828350631) (lf 127008828350631)) (node (lf 3227993) (lf 792716002353086486) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 286725) (lf 3162463) (lf 101165136642070) (lf 286725)) (node (lf 8338730055520019054755) (lf 9371909845535072895004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893198019) (lf 981884780365283382) (lf 13893198019) (lf 13893198019)) (node (lf 16175128805) (lf 134700107071508) (lf 16175128805) (lf 16175128805))) (node (node (lf 1155211) (lf 9060122664) (lf 1071975465952673824) (lf 1155211)) (node (lf 1062946280693858444) (lf 963886874261880872) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569923) (lf 1026938369496236090) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 5682263782215928414216) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 126450682773515) (lf 999907981276201030) (lf 10403094675)) (node (lf 101717107957927) (lf 9150503889449974857772) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384981) (lf 9371972915721065496640) (lf 14564384981) (lf 14564384981)) (node (lf 140204243140798) (lf 7010429357724455305228) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 120407060603027) (lf 8412490002516081475612) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115624272048) (lf 981896874993221684) (lf 106115624272048) (lf 106115624272048)) (node (lf 9371954918371161194702) (lf 9371981933915436531796) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3195179) (lf 7969669061156398088212) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204359) (lf 3424615) (lf 8781541974282720559126) (lf 1204359)) (node (lf 56627600613411) (lf 918828887084204072) (lf 56627600613411) (lf 56627600613411)) (node (lf 1062970472097464460) (lf 8265123229802647207990) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130857723248842) (lf 134701180551200) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 6346382602072256233604) (lf 1026915279751708683) (lf 7969786164642314584102) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 918828887084269612) (lf 11745452199) (lf 11745452199)) (node (lf 1098999269854716052) (lf 1080989262411497530) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 2040053) (lf 101164196823048) (lf 2040053) (lf 2040053))) (node (node (lf 14295408787) (lf 123154362794056) (lf 999917870841004100) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 9150611975841031946284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 1144030862041055304) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 6125012663782550487052) (lf 3178761) (lf 3178761))) (node (node (lf 86322065875085) (lf 819740897981153308) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734143692867) (lf 1008923970718318644) (lf 46734143692867) (lf 46734143692867)) (node (lf 15101313240) (lf 8486529214475047567450) (lf 15101313240) (lf 15101313240)) (node (lf 3424567) (lf 972858889278324756) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 972878684917268506) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 123151745187880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972615) (lf 1035933474257109050) (lf 14966972615) (lf 14966972615)) (node (lf 69826572574823) (lf 134702523793446) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695889) (lf 119856096297012) (lf 828759099868315690) (lf 1695889)) (node (lf 91882494649641645491191824) (lf 9371765739143089799212) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 135804250415303) (lf 1144019866924679232) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 792708305771692040) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159251) (lf 1008922873824018516) (lf 12282159251) (lf 12282159251)) (node (lf 483357) (lf 116553870164020) (lf 483357) (lf 483357)) (node (lf 14832804045) (lf 1144040757645852744) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 999876089398689804) (lf 3293455) (lf 3293455))) (node (node (lf 4228112407) (lf 1035913683047759900) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821732469624815622) (lf 1144037459110920244) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 1103464381204840456) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 891813891221798932) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 3506559) (lf 104465953177632) (lf 1368199)) (node (lf 26941055131685) (lf 131948912001064) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716473472877395984) (lf 981896874993221690) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 16040911055) (lf 1103500668712976446) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731785) (lf 105557411708939) (lf 972874282441408560) (lf 2214731785)) (node (lf 3959857203) (lf 8265006130714777223212) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 8265105220901695832128) (lf 1777753) (lf 1777753)) (node (lf 16711884985) (lf 999873890375729160) (lf 16711884985) (lf 16711884985))) (node (node (lf 14564139157) (lf 1144037459715145824) (lf 14564139157) (lf 14564139157)) (node (lf 140200686117047) (lf 1035933474257109044) (lf 140200686117047) (lf 140200686117047)) (node (lf 105785658223678075989245982) (lf 8855473095452583051340) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178785) (lf 855785093665898508) (lf 3178785) (lf 3178785))) (node (node (lf 10625756967207516209168) (lf 1035913683047874588) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 4899528713) (lf 981884780365168694) (lf 4899528713) (lf 4899528713)) (node (lf 13208400242012120989734) (lf 1103466580496564236) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3375445) (lf 891795194289324054) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 1071957876451164182) (lf 155659)) (node (lf 55528357437477) (lf 8412724189696705167388) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679437) (lf 1144014369366540342) (lf 1679437) (lf 1679437)) (node (lf 136355549855972) (lf 1103472078725873686) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1155085) (lf 9060286504) (lf 828759099465662500) (lf 1155085)) (node (lf 4228259887) (lf 1008923970718318632) (lf 4228259887) (lf 4228259887)) (node (lf 48933972369429) (lf 1144031961552699450) (lf 48933972369429) (lf 48933972369429)) (node (lf 1666396739890462770) (lf 7305577260705321746440) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013723795) (lf 136348770959418) (lf 1071975470918910040) (lf 12013723795)) (node (lf 135802505339063) (lf 8486457131592242069548) (lf 135802505339063) (lf 135802505339063)) (node (lf 136904298930389) (lf 963882476215304264) (lf 136904298930389) (lf 136904298930389)) (node (lf 3187075) (lf 7969660049559096819724) (lf 3187075) (lf 3187075))) (node (node (lf 981870491076804746) (lf 864776894657495068) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953518256) (lf 1080976068271767604) (lf 12953518256) (lf 12953518256)) (node (lf 9371954918370892693662) (lf 8855419057754612645974) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3391789) (lf 828747003763834900) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335435) (lf 3244399) (lf 747682203089240090) (lf 1335435)) (node (lf 56628540137507) (lf 1026915279751708712) (lf 56628540137507) (lf 56628540137507)) (node (lf 647239) (lf 9150593966940080570422) (lf 647239) (lf 647239)) (node (lf 130857051963562) (lf 16442228768) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 253969) (lf 100064886702132) (lf 909828290939273254) (lf 253969)) (node (lf 16040452263) (lf 1008900880973856812) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 1144040757645852730) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523817079) (lf 6125057697579801018376) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108525670533) (lf 131948912115719) (lf 8781650087062056714310) (lf 117108525670533)) (node (lf 12953526455) (lf 100060390408244) (lf 12953526455) (lf 12953526455)) (node (lf 999920078253867210) (lf 1117010363385823304) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293449) (lf 693631312992616460) (lf 3293449) (lf 3293449))) (node (node (lf 120956816408724) (lf 8264961085922410414108) (lf 120956816408724) (lf 120956816408724)) (node (lf 55531042054213) (lf 1117010363385823284) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778806339) (lf 8486529217773582450784) (lf 6778806339) (lf 6778806339)) (node (lf 3244351) (lf 828753600833699860) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 891802890870751264) (lf 10000343173)) (node (lf 26940786647049) (lf 136347495333928) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510207049) (lf 112155286896698) (lf 6510207049) (lf 6510207049)) (node (lf 13503521126143398363182) (lf 1103503965637296166) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1302663) (lf 126450682724363) (lf 8781541985277836836906) (lf 1302663)) (node (lf 132504104607919) (lf 954857684640153644) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976631447) (lf 8265060184905422045248) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783927) (lf 101164197117960) (lf 17114783927) (lf 17114783927))) (node (node (lf 14429905047) (lf 1035944471588290644) (lf 14429905047) (lf 14429905047)) (node (lf 434221) (lf 125351036928052) (lf 434221) (lf 434221)) (node (lf 1826911) (lf 8855392030659290234956) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 7969732107153134878732) (lf 3227925) (lf 3227925))) (node (node (lf 12819095707) (lf 864776895194464284) (lf 12819095707) (lf 12819095707)) (node (lf 127007486173379) (lf 1144039658134208564) (lf 127007486173379) (lf 127007486173379)) (node (lf 1603336999258325028) (lf 1103473177297993736) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490121) (lf 7969849205141493235732) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9740061023700435124228) (lf 131950455947275) (lf 122058139484192) (lf 9740061023700435124228)) (node (lf 26941055082509) (lf 1008911876090232872) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 1080976068271767610) (lf 6107603027) (lf 6107603027)) (node (lf 140203773452495) (lf 134704670638148) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 270353) (lf 112155286781959) (lf 104465953226814) (lf 270353)) (node (lf 12282388627) (lf 9371810775139363586092) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348809) (lf 9371909865326282195008) (lf 53332287348809) (lf 53332287348809)) (node (lf 1941725) (lf 8191246156226359771144) (lf 1941725) (lf 1941725))) (node (node (lf 118759605059732) (lf 774704900767809564) (lf 118759605059732) (lf 118759605059732)) (node (lf 140200551833759) (lf 112155286896692) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025195679) (lf 8265105231896812109908) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293473) (lf 972878683977744396) (lf 3293473) (lf 3293473))) (node (node (lf 2886000675) (lf 8265060165114212745244) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 1080963973643714614) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 134702523580428) (lf 16577847527) (lf 16577847527)) (node (lf 3490133) (lf 7305649325995941199894) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548883) (lf 3375461) (lf 8191210135125922136086) (lf 548883)) (node (lf 125905692565667) (lf 8855464061865049227292) (lf 125905692565667) (lf 125905692565667)) (node (lf 5167947789) (lf 9371864823832450269238) (lf 5167947789) (lf 5167947789)) (node (lf 16644964582) (lf 1103490770423824406) (lf 16644964582) (lf 16644964582))) (node (node (lf 81000834017446539126980612) (lf 126453166161960) (lf 999900283352629284) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 1117015860944044072) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522515988) (lf 1080983764853276730) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007219) (lf 675614713043927048) (lf 2007219) (lf 2007219))) (node (node (lf 7748434236364146507923) (lf 1008911878707740736) (lf 7969885257028256448574) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 9371909854331165917228) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117015867454570708) (lf 1080976068271767624) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3318163) (lf 675616912067182604) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236557) (lf 963856087936040988) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 981901273039798324) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018337) (lf 9150593984532266614870) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260721) (lf 7969687075554907602964) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597603) (lf 3375473) (lf 84666959003674) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 100059182432296) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989323) (lf 9372062982216054931510) (lf 6375989323) (lf 6375989323)) (node (lf 1941677) (lf 134706147213344) (lf 1941677) (lf 1941677))) (node (node (lf 385055) (lf 9060286516) (lf 855775193229410342) (lf 385055)) (node (lf 62125695688745) (lf 1116987273641361452) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038939215151174) (lf 954868679756546112) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800679) (lf 7969732104954111623176) (lf 8523800679) (lf 8523800679))) (node (node (lf 47832446984211) (lf 1008918475777507404) (lf 47832446984211) (lf 47832446984211)) (node (lf 136352328261814) (lf 1026920777309929524) (lf 136352328261814) (lf 136352328261814)) (node (lf 999919527894007962) (lf 1117012562409111624) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244301) (lf 747674506507845644) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 864776894657544220) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 1035947767908483124) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876195) (lf 8855473106447699329120) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 8781415872393642328084) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 792726996127137824) (lf 11074183301)) (node (lf 1333091880732491784) (lf 1026920777309929512) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7583932489) (lf 123151745351738) (lf 7583932489) (lf 7583932489)) (node (lf 16175194343) (lf 1103512761998884906) (lf 16175194343) (lf 16175194343))) (node (node (lf 1695903) (lf 139646432870411) (lf 891813893100847152) (lf 1695903)) (node (lf 132504104607889) (lf 1026915279751823404) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804653068439) (lf 9150503900445091135552) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372063017957162926262) (lf 999900281473581064) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10134659209) (lf 1035945571099918422) (lf 10134659209) (lf 10134659209)) (node (lf 35738356244535) (lf 139646432919604) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701855) (lf 8855419052257054507084) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277079) (lf 828755799320117260) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 8412580074508629049372) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177349128326) (lf 1117024657037197364) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1099008066820260004) (lf 134699301765128) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342667) (lf 7969885233938512265236) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740205152083120300038) (lf 85765799510027) (lf 999903577189629984) (lf 9740205152083120300038)) (node (lf 95119232770189) (lf 116553870278696) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151123) (lf 981901273039798330) (lf 5839151123) (lf 5839151123)) (node (lf 7584210993) (lf 1103503968992739416) (lf 7584210993) (lf 7584210993))) (node (node (lf 11879456905) (lf 116557561364538) (lf 999903583229689918) (lf 11879456905)) (node (lf 1499191) (lf 1008900880974020652) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 9150566950839874437184) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884563640414) (lf 5534689831825006821388) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1269787) (lf 1026906483658653724) (lf 1269787) (lf 1269787)) (node (lf 1144019871287591070) (lf 123151745351732) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202833862815) (lf 8265123246295321624660) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211559) (lf 891789696731480076) (lf 3211559) (lf 3211559))) (node (node (lf 11476967587) (lf 7896161312436369653788) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 7822284278442500816950) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781927) (lf 1103503963892465676) (lf 16577781927) (lf 16577781927)) (node (lf 3490135) (lf 8781415873493153955862) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 972859988790247446) (lf 1138821)) (node (lf 1026915284114751620) (lf 94561490010152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129757137707210) (lf 9150539923744552026166) (lf 129757137707210) (lf 129757137707210)) (node (lf 16040878283) (lf 1103472078994309146) (lf 16040878283) (lf 16040878283))) (node (node (lf 112711552868493) (lf 94561892663307) (lf 7969885242734605287460) (lf 112711552868493)) (node (lf 11879702699) (lf 819749693805723692) (lf 11879702699) (lf 11879702699)) (node (lf 1098999269854716114) (lf 1035951066443415610) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1859795) (lf 693629111553441800) (lf 1859795) (lf 1859795))) (node (node (lf 46732801122309) (lf 116557292929096) (lf 972886377069330500) (lf 46732801122309)) (node (lf 135802505322663) (lf 8486511174787770613804) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224275482) (lf 981901273039798344) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3482023) (lf 7453160222693544607756) (lf 3482023) (lf 3482023))) (node (node (lf 18143888187405) (lf 1035913683047710748) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 1080980466318344244) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212121) (lf 9372026971011221946454) (lf 123710025212121) (lf 123710025212121)) (node (lf 3473717) (lf 101165002129428) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409359877) (lf 3359091) (lf 828753601236353050) (lf 1409359877)) (node (lf 819750800901554310) (lf 112155286732840) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449862223) (lf 963875879145439290) (lf 7449862223) (lf 7449862223)) (node (lf 15906676941) (lf 134701180813348) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187979) (lf 116553870114827) (lf 972868784883269670) (lf 1187979)) (node (lf 62126769446957) (lf 7527091331768779194412) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441748167) (lf 1026926274868215872) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798647) (lf 7969741112153366380552) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777044238822162438) (lf 1080976068271767563) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11584834533905444192282) (lf 1144014369366392884) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14832853149) (lf 1117015860944044104) (lf 14832853149) (lf 14832853149)) (node (lf 3162383) (lf 855760899175350284) (lf 3162383) (lf 3162383))) (node (node (lf 6375612447) (lf 963856087936090140) (lf 6375612447) (lf 6375612447)) (node (lf 47834058006599) (lf 1026943867054456884) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504007363) (lf 9372063005305799114848) (lf 15504007363) (lf 15504007363)) (node (lf 3342661) (lf 7305703368091958116372) (lf 3342661) (lf 3342661)))) (node (node (node (lf 319495) (lf 3383707) (lf 96761587040288) (lf 319495)) (node (lf 11745468587) (lf 112155286781992) (lf 11745468587) (lf 11745468587)) (node (lf 7583899665) (lf 136347495497786) (lf 7583899665) (lf 7583899665)) (node (lf 140203907735783) (lf 16443179076) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1140957193) (lf 963870384875814966) (lf 855780690787549232) (lf 1140957193)) (node (lf 1080969475564880016) (lf 1144008871808286764) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9076798002144061571222) (lf 8412670166292385923136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 206716307161176) (lf 7969849198544423469064) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14563860617) (lf 1035951068658057312) (lf 14563860617) (lf 14563860617)) (node (lf 96111964126363120197550110) (lf 963875879145439284) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 105785658228184424664186958) (lf 8486511192379956658252) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3195163) (lf 792710504794947596) (lf 3195163) (lf 3195163))) (node (node (lf 10625756950164884652048) (lf 9371810766343270563868) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4899528773) (lf 100060390441014) (lf 4899528773) (lf 4899528773)) (node (lf 61029808136231) (lf 1103503963624030216) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 8191048005539336503318) (lf 3244369) (lf 3244369)))) (node (node (node (lf 106507) (lf 963856091224653852) (lf 130849266237472) (lf 106507)) (node (lf 792728653582860428) (lf 136347495497768) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 1117009263874179130) (lf 14295916691) (lf 14295916691)) (node (lf 16175177905) (lf 828739306377019400) (lf 16175177905) (lf 16175177905))) (node (node (lf 1812111379) (lf 123151745236999) (lf 118759604551748) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 7896125292435443646508) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691900407449987498056) (lf 8855446067257749012544) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140204310388927) (lf 6124985642184786214924) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 85232590831888008332066826) (lf 7527046286976412385308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592289) (lf 136347495497780) (lf 4362592289) (lf 4362592289)) (node (lf 140202699612367) (lf 8486511196778003169364) (lf 140202699612367) (lf 140202699612367)) (node (lf 3408169) (lf 8781541968785162420236) (lf 3408169) (lf 3408169))) (node (node (lf 12013854883) (lf 9371900838335818137628) (lf 12013854883) (lf 12013854883)) (node (lf 13893214411) (lf 8486367065097252634678) (lf 13893214411) (lf 13893214411)) (node (lf 135805726941383) (lf 134700106776596) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277145) (lf 7305703369191469744150) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 548869) (lf 3277151) (lf 891813891356016662) (lf 548869)) (node (lf 1351717) (lf 8265123215508996046876) (lf 1351717) (lf 1351717)) (node (lf 14698537163) (lf 1008906378532159542) (lf 14698537163) (lf 14698537163)) (node (lf 16711999717) (lf 1103500665894404116) (lf 16711999717) (lf 16711999717))) (node (node (lf 1269899) (lf 3489988619) (lf 828753601907441700) (lf 1269899)) (node (lf 1433647) (lf 1008922871206674472) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 1035945568885194810) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 666607513789169672) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 131948912001035) (lf 1071965575314260038) (lf 12013707411)) (node (lf 101717107957911) (lf 7896161321232462676012) (lf 101717107957911) (lf 101717107957911)) (node (lf 136904298930391) (lf 9371981922920320254016) (lf 136904298930391) (lf 136904298930391)) (node (lf 140203706269886) (lf 666609715228344332) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 711654513434574986) (lf 9371720694350722990108) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115624272048) (lf 1008918473160097844) (lf 106115624272048) (lf 106115624272048)) (node (lf 8265145767599913156766) (lf 9372062998708729348180) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244331) (lf 6051225691885624573972) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335431) (lf 3457383) (lf 8781559988681230073878) (lf 1335431)) (node (lf 30239724216359) (lf 954857684640038952) (lf 30239724216359) (lf 30239724216359)) (node (lf 129757137707148) (lf 8412697182392592056374) (lf 129757137707148) (lf 129757137707148)) (node (lf 130857723248810) (lf 134701314785312) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 7526974222789667537028) (lf 1080958477629521964) (lf 855785095410728998) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 954857684640104492) (lf 12819226795) (lf 12819226795)) (node (lf 1761367) (lf 1117018059967332410) (lf 1761367) (lf 1761367)) (node (lf 2007269) (lf 74771354353672) (lf 2007269) (lf 2007269))) (node (node (lf 10537312389) (lf 123151745351691) (lf 8191264204709729747014) (lf 10537312389)) (node (lf 9076626847213796245654) (lf 9371972904725949218860) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 981902372551442504) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 6272586616372495335436) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230797) (lf 7084369465202851627036) (lf 121506572230797) (lf 121506572230797)) (node (lf 55530236715075) (lf 1026938369496236084) (lf 55530236715075) (lf 55530236715075)) (node (lf 15101296856) (lf 8855473103149164445786) (lf 15101296856) (lf 15101296856)) (node (lf 3473719) (lf 1071938082556870676) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 8191210137324945391642) (lf 4630618117)) (node (lf 26940786663461) (lf 125351036878888) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714439) (lf 1080969471201902650) (lf 16040714439) (lf 16040714439)) (node (lf 62129856897071) (lf 134701315031078) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1302667) (lf 123154631229492) (lf 7010555475006696325162) (lf 1302667)) (node (lf 91882494649641645491159056) (lf 864785690750566444) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311441649815) (lf 7822338327135587500096) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130743) (lf 7305703361494888349704) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 1008922871206674443) (lf 14429642899) (lf 14429642899)) (node (lf 532533) (lf 117653516009524) (lf 532533) (lf 532533)) (node (lf 14832803997) (lf 1117024657037197384) (lf 14832803997) (lf 14832803997)) (node (lf 3326223) (lf 1071933684510359564) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 1080949679992553500) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 1035953265466703924) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 55531981545509) (lf 1103466580228128776) (lf 55531981545509) (lf 55531981545509)) (node (lf 3293511) (lf 972878684514615316) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1630343) (lf 9060024331) (lf 12348588064) (lf 1630343)) (node (lf 26941055131661) (lf 136347495383080) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716473472743178256) (lf 1008918473160097850) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 16040911023) (lf 1103512763341062206) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473609) (lf 9060286522) (lf 7969885249331675054128) (lf 3288473609)) (node (lf 3557187619) (lf 8412580083304722071596) (lf 3557187619) (lf 3557187619)) (node (lf 53332287348821) (lf 8412679173491640680512) (lf 53332287348821) (lf 53332287348821)) (node (lf 1121531563521802424) (lf 1071931485487398920) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14564139145) (lf 1035953267681312868) (lf 14564139145) (lf 14564139145)) (node (lf 140200686117039) (lf 1080969471201902644) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025195735) (lf 9150666036628746534988) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211553) (lf 101164465553420) (lf 3211553) (lf 3211553))) (node (node (lf 1335331) (lf 1116978477548503068) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 1008906378532044854) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911075) (lf 134699569905676) (lf 16040911075) (lf 16040911075)) (node (lf 3391829) (lf 972859988789952534) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286731) (lf 3440993) (lf 855766397136388118) (lf 286731)) (node (lf 55528894308389) (lf 8855446047466539712540) (lf 55528894308389) (lf 55528894308389)) (node (lf 5167996997) (lf 7822338321638029361206) (lf 5167996997) (lf 5167996997)) (node (lf 136355549855972) (lf 1103473178237517846) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 42334217805837) (lf 116557292929064) (lf 7969786163542802956324) (lf 42334217805837)) (node (lf 7449485359) (lf 1008926169741606952) (lf 7449485359) (lf 7449485359)) (node (lf 46734814781461) (lf 1008926169741606970) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023669) (lf 8191020976244990836744) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 139646432919563) (lf 891817184522174526) (lf 14161207443)) (node (lf 101717107859607) (lf 9150539918246993887276) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 981896874993221704) (lf 15101272277) (lf 15101272277)) (node (lf 3195139) (lf 8191020978444014092300) (lf 3195139) (lf 3195139))) (node (node (lf 981871590588432522) (lf 85766739230748) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1597507) (lf 1117004865827602484) (lf 1597507) (lf 1597507)) (node (lf 9371950412022486253726) (lf 9150566962934502342742) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3440941) (lf 7010456383720266088468) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597579) (lf 3285391) (lf 765696601867157530) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 1080958476085461032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 778319) (lf 9371954895824997842998) (lf 778319) (lf 778319)) (node (lf 1974509) (lf 134703730999328) (lf 1974509) (lf 1974509))) (node (node (lf 385041) (lf 3892740107) (lf 972878685722574886) (lf 385041)) (node (lf 16040583343) (lf 1026915279751774252) (lf 16040583343) (lf 16040583343)) (node (lf 52232641470487) (lf 1117024657037197370) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121147495) (lf 828752500516749320) (lf 8121147495) (lf 8121147495))) (node (node (lf 954848892909928580) (lf 131950455947336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136902151184567) (lf 954863182198259764) (lf 136902151184567) (lf 136902151184567)) (node (lf 999920078253867162) (lf 1144031961552699464) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326217) (lf 7305604284502109274124) (lf 3326217) (lf 3326217))) (node (node (lf 120956816408716) (lf 8412535038512355262492) (lf 120956816408716) (lf 120956816408716)) (node (lf 46734143692805) (lf 1144031961552699444) (lf 46734143692805) (lf 46734143692805)) (node (lf 6778806307) (lf 8855464099248444571744) (lf 6778806307) (lf 6778806307)) (node (lf 3277119) (lf 7305658332095684329492) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074084997) (lf 3473785) (lf 972867685371379744) (lf 11074084997)) (node (lf 1333091880732508196) (lf 139646432870440) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7583948873) (lf 116553870278714) (lf 7583948873) (lf 7583948873)) (node (lf 13503584177088541343790) (lf 1103512761730449446) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1433735) (lf 131948911951883) (lf 8781623050071129653290) (lf 1433735)) (node (lf 106114751766673) (lf 963864884029112364) (lf 106114751766673) (lf 106114751766673)) (node (lf 118211661586583) (lf 8412634137495366893632) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 891813890416492552) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782145171) (lf 1080980467862077524) (lf 118209782145171) (lf 118209782145171)) (node (lf 434205) (lf 126450682773556) (lf 434205) (lf 434205)) (node (lf 53332690034775) (lf 8043744298613848326220) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 828753600296828940) (lf 3162391) (lf 3162391))) (node (node (lf 14966579355) (lf 7527136358968959959068) (lf 14966579355) (lf 14966579355)) (node (lf 127008023044291) (lf 1080990361923141684) (lf 127008023044291) (lf 127008023044291)) (node (lf 195719848296484) (lf 1103475376321282056) (lf 195719848296484) (lf 195719848296484)) (node (lf 3162443) (lf 891794094777991188) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205138888510980100) (lf 136348502523915) (lf 104458168549408) (lf 9740205138888510980100)) (node (lf 11068262641749675245580) (lf 1026926274868150312) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5704933443) (lf 1117004865827602490) (lf 5704933443) (lf 5704933443)) (node (lf 140203773452463) (lf 134705073340484) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 401425) (lf 112155286781963) (lf 891817192172601406) (lf 401425)) (node (lf 100067571941522) (lf 918828887084433452) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526963769431) (lf 8265123235300205346880) (lf 66526963769431) (lf 66526963769431)) (node (lf 16376496348) (lf 8781541966586139164680) (lf 16376496348) (lf 16376496348))) (node (node (lf 972878684649324680) (lf 85765396955164) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 864796144030826654) (lf 116553870278708) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140202833862871) (lf 8412679184486756958292) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326241) (lf 999900281742016524) (lf 3326241) (lf 3326241))) (node (node (lf 3422871587) (lf 8412634117704157593628) (lf 3422871587) (lf 3422871587)) (node (lf 5973286921) (lf 1116992771199549494) (lf 5973286921) (lf 5973286921)) (node (lf 16040911047) (lf 1103490769752735756) (lf 16040911047) (lf 16040911047)) (node (lf 3359063) (lf 7969732112650693017622) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548899) (lf 3391845) (lf 8781505945485701529622) (lf 548899)) (node (lf 125905692565637) (lf 9371972895929856196636) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495237412451287052) (lf 8265096208204882935862) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16644964580) (lf 1103500666028621846) (lf 16644964580) (lf 16644964580))) (node (node (lf 81000834017453136398098442) (lf 131950455947304) (lf 1071957877390688292) (lf 81000834017453136398098442)) (node (lf 4228243495) (lf 1117018059967332392) (lf 4228243495) (lf 4228243495)) (node (lf 12544182333624451366932) (lf 1117012562409111610) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023651) (lf 828744803935240200) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 112155286896647) (lf 8191246185913173721150) (lf 1220629)) (node (lf 105015642841239) (lf 8265123224305089069100) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 1117004865827602504) (lf 1794139) (lf 1794139)) (node (lf 3326211) (lf 6493929530858903093260) (lf 3326211) (lf 3326211))) (node (node (lf 2214830107) (lf 981870486713958428) (lf 2214830107) (lf 2214830107)) (node (lf 5570617411) (lf 1008922871206674484) (lf 5570617411) (lf 5570617411)) (node (lf 6510338081) (lf 9371954913417183887446) (lf 6510338081) (lf 6510338081)) (node (lf 3309873) (lf 738671705165398036) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 891797393312579610) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 3892740136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 105557948629050) (lf 7449731147) (lf 7449731147)) (node (lf 16175177957) (lf 1103473179177041956) (lf 16175177957) (lf 16175177957))) (node (node (lf 647199) (lf 4832264203) (lf 7969849215037097885734) (lf 647199)) (node (lf 62126769446959) (lf 1144008871808237612) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215151126) (lf 963875879145504832) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800663) (lf 828753600028393480) (lf 8523800663) (lf 8523800663))) (node (node (lf 47832447049751) (lf 1008918476045942860) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341787) (lf 1035927976698888244) (lf 4228341787) (lf 4228341787)) (node (lf 15101305051) (lf 1144034160575987784) (lf 15101305051) (lf 15101305051)) (node (lf 3260685) (lf 765688905285763084) (lf 3260685) (lf 3260685))) (node (node (lf 2214846491) (lf 85766739279900) (lf 2214846491) (lf 2214846491)) (node (lf 97926681079912863791333380) (lf 1080983764853276724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789635) (lf 9371981940512506298464) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 828759098391920660) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 3219847) (lf 1071950177184858144) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 1144014369366392872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7584096333) (lf 125351037042746) (lf 7584096333) (lf 7584096333)) (node (lf 17114734831) (lf 134701986119728) (lf 17114734831) (lf 17114734831))) (node (node (lf 1695919) (lf 100059450884107) (lf 972878686393663536) (lf 1695919)) (node (lf 864788446912544912) (lf 1035922479140782124) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135804116066455) (lf 9371864829330008408128) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 1071957875511640072) (lf 2039929) (lf 2039929))) (node (node (lf 12416376981) (lf 1080981567373705302) (lf 12416376981) (lf 12416376981)) (node (lf 69823350956091) (lf 105557948629044) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451415) (lf 9150566957436944203852) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293463) (lf 8781415867995595816972) (lf 3293463) (lf 3293463))) (node (node (lf 999903581552459926) (lf 8486367050803601473564) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1035945575395639430) (lf 1144046255204073524) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 1103490769484300296) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 8781541973183208931348) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9731907717) (lf 85771235573788) (lf 108856349327392) (lf 9731907717)) (node (lf 130303739125925) (lf 123151745351720) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430150867) (lf 1008922871206674490) (lf 14430150867) (lf 14430150867)) (node (lf 202317723713584) (lf 5460866824533992112136) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 96766755176584) (lf 117653516009483) (lf 1071961177267748926) (lf 96766755176584)) (node (lf 30239992635415) (lf 1035922479140896812) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865737) (lf 9371927879724791709760) (lf 66526426865737) (lf 66526426865737)) (node (lf 1720444884563640382) (lf 5682263784414951669772) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 50031738724379) (lf 774704901304713244) (lf 50031738724379) (lf 50031738724379)) (node (lf 9371810785588483047582) (lf 125351037042740) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 122610245099727) (lf 8855419056655101018196) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227943) (lf 972854491232108556) (lf 3227943) (lf 3227943))) (node (node (lf 12013838499) (lf 8265096193911231774748) (lf 12013838499) (lf 12013838499)) (node (lf 12175202411205714526218) (lf 7896071254737473241142) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15503777959) (lf 1103512759985618956) (lf 15503777959) (lf 15503777959)) (node (lf 3178841) (lf 828759098526138390) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 999881586957123606) (lf 1204357)) (node (lf 125355399856260) (lf 819749693805658152) (lf 125355399856260) (lf 125355399856260)) (node (lf 120960038027404) (lf 9371900852629469298742) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040878251) (lf 134702523695130) (lf 16040878251) (lf 16040878251))) (node (node (lf 95118293049477) (lf 94567328596012) (lf 8191327236412815376420) (lf 95118293049477)) (node (lf 11879702695) (lf 94561892728876) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406036) (lf 1080987063388209210) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1859763) (lf 828747002958528520) (lf 1859763) (lf 1859763))) (node (node (lf 10182836931262867980292) (lf 117653516124167) (lf 999907975236206660) (lf 10182836931262867980292)) (node (lf 135802505322647) (lf 8855446056262632734764) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224209946) (lf 1008922871206674504) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3514795) (lf 7969669056758351577100) (lf 3514795) (lf 3514795))) (node (node (lf 2214830101) (lf 1080949679992504348) (lf 2214830101) (lf 2214830101)) (node (lf 14161633475) (lf 1117009263874179124) (lf 14161633475) (lf 14161633475)) (node (lf 123709958095064) (lf 8412724223781565628506) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522869) (lf 855765297221861396) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483101701) (lf 3391859) (lf 855785094605422618) (lf 2483101701)) (node (lf 1035923583015338118) (lf 116553870114856) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 981890277923356730) (lf 13893198023) (lf 13893198023)) (node (lf 15906676909) (lf 1103492970386636836) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187975) (lf 116557561364532) (lf 7969885243834116915238) (lf 1187975)) (node (lf 62126769446953) (lf 7822239236948668891180) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311441748119) (lf 1035933474257174592) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 765686708007419912) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044239291965446) (lf 1080976070084001868) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 532539) (lf 105557411708980) (lf 532539) (lf 532539)) (node (lf 15101305045) (lf 1144037459110920264) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 76970377609228) (lf 3211535) (lf 3211535))) (node (node (lf 2080595991) (lf 981870486714007580) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 1035951066443415604) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007331) (lf 9372063008604333998182) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 7969786154746709934100) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 3408255) (lf 891809487940616224) (lf 581639)) (node (lf 11611234467) (lf 117653516009512) (lf 11611234467) (lf 11611234467)) (node (lf 12396644405983100600336) (lf 139646433034298) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 140203907735759) (lf 134703463465030) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2214731789) (lf 1008906381149601846) (lf 7305766433879904206896) (lf 2214731789)) (node (lf 1080969475564863632) (lf 864785691287486508) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9076770979996205891734) (lf 9150539929242110165056) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 25233924184) (lf 891787497708224520) (lf 25233924184) (lf 25233924184))) (node (node (lf 14564139159) (lf 1080987064931844192) (lf 14564139159) (lf 14564139159)) (node (lf 96114251527134608588390430) (lf 981890277923356724) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 105784551419033653416149022) (lf 9150593979034708475980) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244315) (lf 7305703363693911605260) (lf 3244315) (lf 3244315))) (node (node (lf 10625756967207516225564) (lf 918820090991411228) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 48933166964805) (lf 918834384642457654) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012121219142) (lf 1103512759717183496) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3260753) (lf 792716001010778134) (lf 3260753) (lf 3260753)))) (node (node (node (lf 221195) (lf 1008892087498440732) (lf 972886377069330464) (lf 221195)) (node (lf 1062946280693907620) (lf 954875276826345512) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698602707) (lf 1144030862041055290) (lf 14698602707) (lf 14698602707)) (node (lf 132507124990128) (lf 630578719186059272) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1812127763) (lf 123151745237003) (lf 122058139484228) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 8265060173910305767468) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691900407449987481672) (lf 9150593972437638709312) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 140203773386943) (lf 6272559594774731063308) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85232590957989897410068490) (lf 7822194192156302082076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356162593) (lf 139646433034292) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699612319) (lf 9150593983432754987092) (lf 140202699612319) (lf 140202699612319)) (node (lf 3457321) (lf 8191327223218675843084) (lf 3457321) (lf 3457321))) (node (node (lf 15235080355) (lf 8043744272225569259548) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 9150449851752004452406) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407143297191) (lf 1103472078591655956) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359067) (lf 7969786155846221561878) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p36654 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36290fc05925611f0e05d921f02751d0605d873d0e82215442287250f864ac6037800707814abe0798065053e0362956c3eb08bd4a8e0e0807f25454aae2c88464a5530dfc4e652a78fb2117a952c2f90ef54a8e07f82f924754a8606282dca53f0bd41bc529d8076025294cc42b00b20e5494c529b80b24a661f283c2a52b4a5405d529790aa1f6423052958e821ca403847478e8e02ea949c059027549de2cb9276a5231ca43ee528f8e7a02ea110c221046120fe42c883f0d1929461ab8a50a51b0164124803f00d94a2e3948792a3d747ac03a528982ca169a943c0e504960a2c3bd5285867e3262911c37f058d47f62cb84648ef7016491188090ef608bc009800523f9488e02c872d0eae488a90ed21d04691ebe41787aea5070a84923475f8ea61d7a903c0190176481c387478990121e223ddc8450f754a060fa82808f931ecc3e4527f8cf60b7293ec341136d486690c80baa4f7014c13a927983ea086239fc73f0175482619d80bb241205ea8a9c0bb22a6117a93bc0bb08ca454e8a9873c8e9700f402c80e5032601bc3a5811ea4eb03cc16b5273a47a076a909c1f3242532961a08ca4a4e30154921526f80b20374048806f24db1ca439a526b81fe04e212bc33b04ad49a65bf92678682317a932cc9906822eea931c4730a9e14728f2c06523c949861508374a4bf11b4249525d868e2d023d5c8590f55496e02c80e50372076c09c92598ea61da292bc7e30f661cea92ac78910121ce2929c0f304f20b5a918c08501e609e491847158e2a1f8a928c29f04791dfe41d877ea49f0ccc1c4471f8e3e1fb28f2c29f23c946168c2859aa49b217c400c8591001492e2cd91850db9212e426884a8e8b1d1405d47e790b21f9a924c6b70aa61be2923c1cd06f1216e42e885b23891d2e3a588570e4d4916224858a8ee703c43b9524383e60862920c34112f11e1605d92070f091e0e42a8782a47f0d0455b4777908a1dda91ec7690e532114394523580ba092c91a523b80b602ec90f8140a47303bc05d523781aa0de291ac03d00d91cce42b87328f231e4416152338b9647ce34691f3102948c602980a4a45f215c3c2521da43a1dda912c05d2449486639e88550e611dce042804b01491c663e4871581761c643a3470d8ee61dec38687150e4a1f1c90c522d8e8202ea90cd21900e148ae05d83c30e8248a642287c2a44f1dec40487c6a44b07b4118522380da000c09c521ba43602ea910d21f01751c4e38980ba8ea721143a9521f8ea6487642287408e271c4c3a1521b8e8a0b143cbc7150f2d486600383c28e9f21543a7521780b600fc072921580da47ae05d91eb0e49484e1558065061208f23b0c82f0ec11d561078d908e271c4c3aa8138a3f347e43b95211837e04e2907c8550ee54836196838c8ebb215c3ae47bf90aa1efa905c0bb24131d74903c8570e7d481638692038eca07720c5c0870315480606082d6a3ff1d544178778a3fb04e403691fb8e9e47e642a8724a3ef1d9c8fac8570e9547ce42e883ca3e31c543bd42218ef602ec38a87448437086c0108220831f021c0c751ef83da08ba0c7c10b031d47b6160879181761e448f5c8550e7947a606680cf06f1479e06080c306f147960f9823ca3c7019415581f3047d20e643186770e3b1c7441c51e18d5a1c8c37b51df804600d410c51dd81ea0b6a8edc087031d44f6356913c86e71ab436d437186e6034c1b851d981aa0dd28ebc65d0e051ea6369832d029a0bac19247218e421ea28eac6a90a061b9a8e9c1fd03fe1a8a8c7c549231d474624a91cf8fda1b7438fc71f10a147368d887238e46216a8e5c14d064d472604d8426a38f1abc36c51c58d5a1be28e1c8490f3721643cd47238e46211c36e51c18d760efc25a51bf83aa0dd48dec0d70b1946ee36386a5065e1b9a8dccad506822aba8dbc6ad0db946d68b68036a367166c235880f0fd212528d8c6b90df11e8642e87a0a35f04a40d651ad8d5211dc28285470252127a8d5c347155d46a62368494a34f14ec37751a584560bf2420c8410d191fa642687e8a3471b0438151a182221a8a8cfc6e50b4d1ffe42e87fea33b1ffc42e88468e371c6c3d282fea337150c0d751998d1a200c4268840a32f12d48cac7e50fdf21743f751938716464616a82cd01b119e633c86eea31f026c0d7518d8d2245228c5c2a704c1462631991878a76100c20e51859096213440751838d720d6417e518189d245fe2358492a2fb134c265811489c30e64270517b888a074c2698586a2f3019c1ea86cf07a545de3e29175905e1d528b9c3d522e317a42f986a2a2df032c0688036a2db07dc0fc86a2a2d7019c21f83d2a2d31b043628584a2cf112406c51658d2e1a7426e480590aa20128b1c541084d458632086eea2bf1a9436086e6a2bb185c30886c30dcd456e03080f500f145660308078a2af117c8aac7bf22a721543ec51518d82453e364860c8b130a8c33844e1811610fc20544db89c21a6426d45858b1203542c2514d8c82452e34991498a921bba8a3c1fb04c1451636d85cb1092205e42c8816a287150437751418d421a640e581cd064944fe35686030c8644f636d86f7108e44ee42e885aa2731acc36e5137a26e0cfc1a589c6a26f27641a28c46a26b11ec23e8036a26707ec1528244a263153c897c4730a35357e22a84591abd) (ReplayFast.packedGroup 6 0x4e46401884b0db94e3e2368520a48f0a9c923538d80ba1f1c91491f1245a003c118538b803e08629c4c549231e036404281aea62f14ec299504783b64c5c0484fdd80aa087a7edcfdb037e4e227edcfdd1fb6071c8234fdd838a07040e48fdca713070c0e09014a70f1ccc3e052bb87864aec0384f5b851e0a6c7ad53858086016c06f938110824e0e3a78730a7030674048537f8d4e087a9bec5bb0c490d76146837f0e8a1ec41ae409581c2104c0238094a6f703842098047242d4de62a181b2a6ef01041f083c326eb4aec03753738a6e15040c4801f014d4dc602580a6a6df15dc23f852ca6db072c0858186a6d719042125369818a16ec97b53678d961c0a9b2c091262e07729b1c1c505f204e29b0c47f0a6e159c296535f82a6130c0b95255852207b492a535d81c6011c20a8094a62718c498952e58b864b92893c42f085a449a2fec5f90bfa1a8a9adc6a90ddd4d662a386eea6af15bc2cf5355873a0e6c351520981020a4c904478581020a4c19d8784a6a747e4118526b85f249ac8ff822ea6a3197c380534f88da146a9a6c54f03b94d2e0f4928d23f208ba9a4c44507b54d1e2178812a68b018c0e880d8a6871b2c2b78704a68300ec1f5841500de4cfe9368092a67b18cc315533b8cd21c0299cc38306dd480e3a79202a66f0744150838306160dba99ac62f2667195c314529785464a5a998c1d506dd4cbe31c86ee82f70cec0e0817aa65b1d743b381daa65718ec141532983aa459a993c671264b16ec31553238b32117a990c39107814c7e32c80d8a63b18d4141531b8bae0f5298cc1dd01264c5e3998766a61311249845315863e0c5c3515167855e459a989c5b50c554c463a68734a61f18bc315530da522117a985c44507a54c2637f92f6a60f175c982c6730c214c0e20a8092a60304ec8ff8236a5ff1a9437752fd8b2a12ac0ee925902754bee2588140a5f3204c90152f7855e19c297ac49102414bce37f83788ebf04ec3af817ca5b34b641b752f18dfe0dc2977c4a70bae0f6a976c72900e14b661578700a5930e441e152b78d961c02956c63504fd4a8e31986eea53b06a4377529b8e5201d292ac09124aa0962949c59903b94a3e0e18812a50f01b4937d1fb2421489e365856f0e01488e2a381ae865311b41d4849286430c8434d8328a43b489c1e1521780fa4b22110c05d044147f602e921ca2e7019c8b9470d80be1c3242ec1b9242d095e040825690b303a49564857885e47f242ac28d2445213604192b6908b0a5c951474b81fa1d2a421c07d24dd21060dc92d8907b06e4949483b83724a1a419c42d253520c603e929c905f015410c407180b201c2036c05900d901ce02c807280df0164037407580b201d20bdc07f02f508be02e822e812b01f404a4259810209620bec07f02f905fe03f817e878b017c1e243c380be0f0a048c07d01210fde04183f68783017c1e043c980be0f221e3c05f078d08ce02e8232846f017411b423180ba08c211ac05d0469050602d81408277016c09d413d80b604f209fc05b027d04e602d813887eb020c1fa409380fa024a04bc07d012d096e040825a87f3020c1fc482b909a2102412c84d10491fce42687f28f4b21343d24819909a20623ebc8590fad1e3642c878c8e23211438847fb908a1fea3a6c8450e99204e42a928e8e17215438547cf90aa20aa3dac8550f9d1e7e3da879e8f031ed43c04811902620423fac8130fe91fb640987ec8f9b204c3e648279076209a3e5c83b0f95206e41d881a8e2f217438b482190ba20823d9c7b31065202e3d9880a8fc71ecc3f147bd8f661ef2404c80910611dc64048770900f20bc40347fd905e1ff23b5c82f0ed51c3e42b870e8f73215c3dc468d90861a3238bc83d0d19006638b80188e231c4400c470f8e1e0062385c70b003149ce072805924e54bae19d81c105260d728f7c05d23dd484607f805b24214b9e0db92e6a4a3019492851d58d8a47528c5c0892315102e045840a81530214054423d80ca08f2122c065048909060328240847f019411f424380ca090a130c08904c1451e0449146893f1aa424f43d580ce0f520a9c06302a5029e04280a6814b021405245d58d4e1752252c6a90949128635484a0893b1aa424e44a38d52128a373c6a50dcd06260438188830f021c0c3418d810e06321ebc06707ad0f6603383d887a7019c1e9516b873245aa974c04f22b544ce0329132a46b1da40ed4381836e0e0491a5273a4e601b2973c07f01fa064c0bd52e58b8200da91ac0e7032649cc91a52e381ce48d2970c63d0ddd4b7e14680eb06fe0b0296ec641083949ae0e0805d05f249aa1edc06707b54b6e2c5858d247311fc29947b190121ec23eac7b30fa94816398875b90aa1d6a39ec0eb010648e42cc92050e794b6607d8138a5af067c0ee52978cf60b6a05dc0bb252e1cf2960c06525814b560f9821ea5a707cc10e47858f0a096a03cc061009e01e2968c4450c054b3e2c881e28e871d0c05d5239885648e2966c5090b4d4b2e013802100f14b2690c8094a58f26941ac89b4a4ff0a8c93f52c58cea1182961c37f03b51c662198718a58317c411f52bf810248ea95ec0d901e606ca95dc7bf0e491c6602c80830e324a6295cd25903c54ade1ca83f8a43b487405d51ef852247ba95ac7c10fa3215c3e852b381120a7406c52b185a6)) (q (ReplayFast.packedGroup 6 0x2adc9ed89a28bb32cc436386c10bb24fcc1a7834d106a20ac4e593db15b94fce36086c71662176459b8b5510562d2a59bc3330a2605b41c4838d03a225e61508378906b176459886c70d820d3c41a93db27ea270241ac34d069e4fdc9f68978905717641998b310d8e1b04415834f069a20d44bc8ad787120e341508379018207340e881ad035605a42a4804b015120d6415834f0bb20ccc3618b3115ae1b1c36286c127b626f42a9838d134a0b4416489c712e6090c322822b216242cc22485889057176419986c316622b5c36286ab168e154c4158b3713160d4454f93fb070e0b449f98b51106a1914a0253fb93160d4454f83532492218c38e838d27e70ac41688b512507191433b4b3787120d4c924885f0fce200459b482b9662176419986c70d821a3c37793f3153e0d444c58389071a4a0c0d645d98d8e1b14360868f27f617641a4834b068e2a7c4c58b4716520d644158b4b2492217c3f3880127e61bbc59bc5470a9214f45a28b4322d22d22415c5d9068e0d2c9f6898a8bb31b0459893fb167e176459b8c408bb30d34563834f136a1b1c5ed82e30d8a30f43618ad70d561a3c2a985d90dea217c3f3880127fa1bbc31d8641188e115c61c45d98d8a30f42a986ab0d2e1a3c3218645188e18ec31286ef07e6151c29e8c3b187e11ac273913110061fcc2ec882aa7fb151c2a4853d187630e461f916988d6139c249840f22612cdea008b3e96631b1436086ab022e2cdc598916927f64ff49ff834f068e26d461e8c470252191461d940728063102a03d3e30aa61f94a02d13b0de9500e598916927fe0d1ca00c34f27da26d29ffd3fd0d822cc48b493fb166e045c36386c50d561a3c5a38b2916a22cfc1ac864506920d2c37b8a9f1316217c09487e7168a4f8c2358b4b0932150c37786410c7e2d0c1d88b4ca7fb1b04598916927f6045c36386c50d1e4ff45a38b29167e0d641a4834b153e262c31d81290dde2d142a1923316954ff63608b3122d24fec59b81170d8e1b14355868f069e0d341a389b5158e2f6c61e81290c760b8c61d86ef08d614f42a18c3f1882153c9f184e70fca44ec3f787170dea17662ec84b4a7f7312c1a38b54a7f32d541a68adca7ef2d2c9f7c34d15a545a68b4833307121b1c360838d05420de40e880c1024e1b848ac8170a2d30ccc59881170d8a1b0434793ef069e0d344de89cb12f24fd44e0855327d626ec28889b709da11644e3863b0dde14e48b4910aa7eb0ccc36386c127e94fbe1998b31022e1b1c36286c116aa2d1c4c58351153e4fbc5a293eb16964fd61c4838d05420de40ea86e10b494fbe598868f0a22430c5a593ef0dde4fce31d864116a24fc622b8b42a7df1b145a386c116aa2d2c2a985390a8a45a45a193ef169a2d0427683ab22494fbe5a18b4b0c16115c5a84b31966e1b1c36286c10d560d141a08343166204a42888977134626544c4835b05d2430c4cc924910be4fbc29c8545132e2644239883f0b56266c3058457133d4fbe34792f78c6a1bba861c53f0b4d2cc69f7833306820d1408b86c70d8a1b0459889a3132a26244c9835b246626642898389071a0a841bc81d50b492cc659b93ef06660d0c1a081170d8e1b1436086ab07120e341a982a105620de406a81d527b24bdc16893f521862cbc59e92331661430e36086c506820d0c1a990c325ef2ab45548aa724662ada861c2b105420d4c36386c50d821b0c35582d125ee090c8618baf27e62eaa861c6ab27ea4fc486153f5978a2f049f9c64510721bda9f8c6970d1e48cc9f18bd70fca18d431287ff0dde0fcc2a4853d2262115c6ac50c397422e5c5ce8a3f0aa6430a9f7c341068a0cfc08b86c70d8a1b04595898d16d62d741ad812916b648cc5b093ed8a264f728d9c4e723654fae91993e986a60e229f3c81b27cb16ac2e553e388d6139c24a50c38456191486153e190422052919c46b27c131e62d588170b952f4e2d59232966f1b1c36286c10d8631e41a08345067e045c5b28bd31752267459b833302520d6c1c4838d17360a84235837903aa4f645df93e189ce492424a93df8fd221829ecc51327af150c2d04c798d862d3c1a78347138a311419993d70d861b1464386c1195a045c3558129071231e41a9846b092a1f9489d93d90df14f5e36184e527ae2d3c64e834f138a4f762a185a695af1b1c3608b4f069e0d341a389c515ae31149edc33307120e3415082cf06f207340e881ab02d2027c8ac53d98d8a321c3608cad0a9a155c2a98c93193a14dc2d153d7a7b232ac27a84ef18f2321c8d693d6a7b313943628c8709ce31e49ec812927ad4f6634c849f0a8e4f5e5a7834f13894f5629f86eea7a714fc24e53d188fe14ba9e7c105030d4f3623c849ca79718bc37753c986661b9a9e3c39907a94f1631d8610a78715442cd53c18a7211e424f53bf909246da9dec7e7102e17243438492882f0ec420b53bb88d61f9c24953b98d4e1bba9d8c53b0d5a16d4201852d276218929dbc14d276b1b4c27153b388ee12829d8c643275f153437a53ad8da6053419253ab8b6a18929d4c53b080614b29d3c6d3029a141426e451f8aa2147a9d2c8510db94e8e1538374a743212436e539f825a128a958c2cb25614e7633080d8a73704a424f53998c621bba9cbc2d1071524160b281ac919b23341a08904a72b0b4433f5393a4c6) (q (ReplayFast.packedGroup 6 0x8ac4ae54bf8f720ed246ec8df12ba08ac449489192aa23741158890a97b11fc26f488b81a2033437394450d821632442c88b068e2212a5dc27105ad52e629e86eea96f092c124908c91b7236c115892aa96b24441a388b4a967019403183650641487e39587c507ca487aa50c28b04411c363868230a40b038c0e181990a324c0c90294a0a96314f40d954af87220f7c1e054ad83d252ae14c8230a5db4bb43ee54a98f761f4aa53c44707a952962fb9430a94715e41bc54a181fa06640be549f8d9a1c0aa4ec52723b5526e2bc91daa933474c11e54978a3205faa4ac05b038e1d12a49c3a10d45524629484e0a91f0a4411b548d821e133c0a943fb8a760fec9b7475f837e03fc0c9875ea91703c48ac548980aa1752a43c34716a152162a085a2a90706bc9bc810523b552062809356a8ff0d94a3ec32d071151ee031806102d551e6032823f005a0362a3bc849102e1722a3ac65d28e71b24380547188ee51be36986a2a8db1a24179546b829a1b4c8e154698a86168aa33c6cd06ca1c128e1c47f0a5a45a4271479d87561722342c6851036172c34086890db6470c17946858f3a213c17986850db551961d693bca8c31bb4a2fc1af035a0144054545388061092a28c5b504ba189aa27c6d309b151362a8851aa6a719040518280a64b143c9e052238116022499251d78f360bca7cfc11705e53e3e28886e6913f4d4c038489b9136517c44f4f8d8fca1fbc25b4f558d92475a136c26d1ea93cae10685ce9e4f022c043853d0a613c4e208840f1e31236694b838c91370d0c44d48d38c5e3e7a346c68d118b1fb424948ad8c6e1bba43bcf9d1f1a0654781487391ea0ccc469946110ee21cc44dc341113521ce45688730c6a22fe042801d011200b410f828290e72364064802d047a0e0c04280870d4e18fc37788bf03563c4c43948bf822e513c3599443244614f445f944d28a522fe36e88490fce0d0445f91a911893c4e7938f2b06763c4a46cc08501120a0413e863f266522c6042808905a2514243bc33311a62364a30889f11623e3c43b48b19fb2081ca23811711620b8c179879f10a65172a31c6ed050151861a1945ea44702140439222a8bf0d34458545d8d661b6a7cdcf97032a3bea79bc35b22793c4e04280871e263caa793c0891e4e3cdc0ca81991f353cde793808501123bfc0c98f36a8b7181c10f490d8116021c29c945a91a7234c486545b88f214ca7ecc0850112021ca2482829f03007401682189e27516c17c8f811fb2067478945e78bce1a8aa2dc085010e40b47c4819d1e495166042801d011200b43779457a6fe0a0aa28c63b050140be19994449f17206c2e44f27810a02240438f27205e06747c5543d85064cce00e802d043d4196a2886daa06711fc2bc85349f3f022c04493329e7b419481f4f2b810a021c795943d1f3e066479e471b8e362182795cf2b20655156a2882fea8a70d0446354518e42214a47dd2e9071923d647d88f5289f0d14439c34110e5512e2a8851ca473022c0439238a4db00ec037926d106123eea2588fb0056031c0a991ad11ea02140439443035606bc08b853d289e22b61a088aca89f022c04482e90d660d0445f88c7118a11b427a84950fca1c5c2d4862aa89b13d41a088bea897021404394498dda06baa21c085010e466a47dc8f50056031ca218153010a021c0d58157288a234e1a088d291eb00ac06381531f1e21dca21944902ae23d4a22890c91eb3e3c43b802b018e512408b8153235a23d446c8085010e1acc0d7853d0a8623ec480846d09ea4742a24cf8f10ee511e04280870355511636286e6a887021404381590355510632b867ea87f1b1428586e69f1f0d3c4584f2b9f1e0674795543d832606547824f4383323d0a832cf65032a4192a1dc2a503f608faa1cd1fb027129fe14f943094eb2a2453f83ab14e950de3408687096950d610082030d4550ce04082890e8950c60f9823ea85f17741e3542d81fe1f0aa15c297039248b2a14c0e101d639eaa13d4270b26166483d5427a24a165c83c542581e609cc0545423839a061aa10c6b50ded507e1f590fca83b111c1ec541b853a09c4a0cc1f504c1216e42d8846a82f11b428e5415890213441ce86a2a82710442078f06a82319dc38e884ea6eb4dd41e0524da49a1472a07c62d0c66102aa06c4470e0117e6260839d0e0217e41ea540b87ca0f1aa04c51907e91e2e3d9878aa80f1d8439b8092a80b0aac1b752f580924bd2a01c089054e0362a00c6330c4d4ffe155823ca7fb04448ed857906e14fee07d80ff1ded4fde08891da8f87016c3e153f58da21a8a9f9c28903d6099412c53db81ae03149e3d2cb047d4a0e0e5810b02a5488626091cd888a0f628b4c43f278d2cde0dc9221027d2cc60e682a706dd0b7e07980a885b30b7c06182d895af0d6c8e6482b8a92028c0d945d98d821b1c59885d9068a0d041a1882b15ae2cdc4cc93db15592b5e1a18341068a0cfc347898d15422d8441ac54325ed20ae36086c71662176419f834506820d0c41586c50d861a3c41a8b5d131a2cac550835b2492217c3f3880115ae1bbc31d864116ce115c5ac4ad78a8e152429e8b5b16b245a45af483586860d041a28333106a2b5c4bb483586660cfc1a28341068620ac9ed899d132a26241ad924910c61c741c682b105a24a0c4cf482b96d6) (ReplayFast.packedGroup 6 0x1c54231531183d208ba95dc6450bbd48ce350869b09c5489635886dc8e3f1c7c24951a781ce092c14588130f861c94001806ca32b1c94036509f87ca25a61f58e6891b725a41f288da927307b411048db91b624e44b4509d85224892817c249269525a646d806700c225a446fc8df1dd525a603083e312d13cbe42d83729ddf18ec3774ee18eee08c2743c247294139ee331870292cf033c05f82dc91b7236c73d896700c20f740b28ecc9d0b18bc318861692cf39ec4b388da9cf7236c0338165112139e61f2907692d7198c301496987ba3b8a495c92b1dd5259e033806102ca3b3a0f7c1f103de1c5a4abc6d90e2e211a4a9c21d0b0e250428a49518f8a48a48ba922d001a04ea4a7c69d0d2e137a4a6c7cd10a1252e44286ee928b185c30a85b30ba9221606780bf0cfa185c31f82da8ebf0a5c952445b80ce01843af845b111921a608b816888b71d7c43483eb00ce116c88f486d833a221222dc86908b608743af886d1272145406880cd0b0e250623c8539094524ee49d903703323d0249dc19d03263cba49cc3eb07de019c88e492f8dbe1c7c8c0492b87d64472494c74f0271116e434875f08a6116c43684a707d6019c03280630036009c46d9019217603ec83b883d0ea245d4399872b251a4b8c84c90e30432098c13c88311ee9249635686f49243100c312486d90d20fac1f7875f10d9245617c8297166d21b60338165223921a63af806700c221a42cc8ea890d31164229875f00c2019c776886900ca3aec0318e9b089a116c06880cd00ae3bac0b28e8d1d5203ec0dc886d094e163437889150e261d1c17c87b31db61bfc3278eee922b019403380611d760a6414b8eef0dfe3b6a436c06100ce018c74d81b901f6019475d80cf019a1f0c14c829705163bbc76d8ec70dfe0e0c1ba486980c2019c6eb808300fe21a44368ee91d4618e42948914908b190405184268ebf0f741f283e3089a114c22d821d01a203340308ee31d9a3b943af88450a0a161a422c4790a720594251475f80c20f7403183e51d320f8c771851502ca129c75388db037203ec09d87510fa2211428b875f1d4214a4770891d872a0fd2422c06100c63a640dc80651d72034406680250b1621148ed8ea0908b01fc422942d1db20a6437f8ee6923306fca164915819a00948a48188914f14e437748a391463a1c73b81951d09228e4518e7b03323a72451c19d032639e2442c0932622048210ec8850dca0874450c06700c2223403083e5112f0f74766488f8dca019c030850b12a2225c304888e912f224c48a80cf017e019c030895f05ba0afc76183e521a9223e4ae83bf111b2244767488b802e001495d421da96a0ccc44285110439125e020806f076e1ee4393421da13a045c4428497124a24742858921111a222c10e488d80ca018ca59832112660d4c919488b8c1624bc4928457123218f4442850b0d4a03440668065111642c48d38586892f08743058607213a045c442850b111a125c4a28459129d125e44284e512d6116424b488d87d640ba10ed09d022e22149f5919509ca1a9406880cd00ce0184285821d0c12225c497894f12d2255c22983ad08d624ec24a87eb10363cac45386410dde14ec2c38ee507ca447a10ec8850a16427408b93eb232a139410e892912ce254c84f894a843b4274442850b022e4fac272821d123a24bc490892b298e11ac24a888d11421fac10693e6843b4274442850b022e4fac8ca801b00ce01840138939129a25044a783bf298e223c10e88a3041a42641f58eb29273114c44284e5075a126c3f587e510361fbc49c91c18b5617224aac46b238124e64aa94c11271531e168838ca983221427283ad01a2033403085c9286e0f948c485871dc9465644284e5124a25144ad895f0a160eb4304849792a2257423591c1232a125a9f5c885213a045c272806127d624944a2895b0a160eb44a8846b092e1fac3f2881b0fde1724a1b83e51d994fae08b86e100ce019422c891d1252142c49093e30fd6206c98288972982172c2d4860327d6198c49954c1841e22d24b5c95f12d6255c84fc46b238246549f1509d80c601840b4502f80ce01841ee8ece91b7019c46d88e787ca0fac7e748db80ce0184465ce8d07ba3a2a454c34111cd225e304889691230f941f590f89117232c46d8892910b2244817888b06660cc4454888491b7182c44bc88d08b2225a454c06700ca006c01388db11520f9485f88cb0492087c84e48a9819e02fc03280610036009c75e88cb043e3ad41238ec905ba182445448db819e02fc03280610036009c84f821f11b63af475a82471d920b74304867b298e24aa84fc0cf017e0194465860b125e244416e82bf2149236e032801b004e087c46d9089116a083c49448db819e02fc124824b211e236c16e502f9122019c03280610036009c77890c122520f9444682492216427c19888cb043d2246033806500c653048dd902f0666222c85886e7220a402c36184ad112153060338061296a0f8c471c3ef11bf0fa476f48cb8c0e182c46588df08b2238c115896aa6ef0b8ca6048e187224dda46dc60911b5232e30388da915322a410788e10456259a454c8a90456232aa64c24704923b22a63c06700c23bcc2ee8eeaa98b4a2c16154bd81a2033403380630b1a52f42c554c386a60caaa60c5ab27ca1af48f948df91be)))) (q (q (ReplayFast.packedGroup 6 0x232445d878f041a20642e783ab116d47ee03e80810c6a18c444c88c9041a09ba8b3c365293d458646686071191412610693e4a08f0a7c121477d841a09449f288170ef940e6018801f043d1d063a0800100224dd27a1c30504813cc60f982409dd7102c9894ee9a81e189a773c6a1064d3b3e8fd806e9d83013c92143c587220f12445c26525bd1c36445870c9d7f11240ea86ff0b153aee0f6948e9d53015409744b989d611ac25c488391063d0c81c4ea38d761ac435b8dbe9d4303d416e4e878da6134c1934a7387620eb45394e858226527273cc06101e2459a653c3ef0b3211924bed1ff027d25d6078937092d725f44c283b112fd25a623c852e92cb073c9e7496181c610c490b495f8b7e00da4aec341194d1c8e356872292b70e4c20783f492b317bca534953888214a42c5494d8c66170420086249297252c4a68977041e26124a6c20b041a266a4a5c96d12ea08444b749358a863bba46fc6450dee21843d2882505fa1a242f048dd853e08fa46dc6af0b5651dc36d48a18bba52aa02bc5490365006602b801907ca4faa449c54509452216349868f09c521fe31e86a722851c8e39186f4874f010c1d3487b83d23a1a3b6c5170b0d113e2948188877b138c28a40cf8432175202bc87f0ce6006443d889300c2033ca16828b296603ac0dc88db01f600941ee844f00ae0dec1bf8ed911ba07740c8819328463a8202bc28b01d606e40308057004e078c3b4876d077a1d4c3cb808126c60b1475f8ed904c6462a43fc01910f6224c03080cf285a0a2c43f88a1296603ac37281b911b603ec02b88852942237c1ee844f03c60ef40408ebf1d0a49ec4a248df80c221ec0678019285a52cc1bf837b11260a2c07581b911b6033401283dd089e3b6446e81dd0322064c0c38ea091bb06e407d806100ae1da41de8753010201fc4208ebf1d42223e17a8b30910b006443d889300c2033ca16828b296603ac0dc88db01f6015c03e819d077a113c0ee43bd8ed21d943a98813077a04ea067c87b10fe228400c88db00c252cc0dc86e5110a033c4478967128a098c1bd82792942010c435c19d03e3037c82340cf8032018443d88db114221fc33d88dd0876224c2ee86730dca52cc0dc80fb0036237c6ea80ed089e252c067808100fa21ac75f8e7f0a825092067c299019e033403080570e261d1c17a82f90f663b64328838303e1237e1ee801891bb0f74773489380ca01849a5488f819e02fc16d471f88da1c7a441c19d03263cc243fc8db022e51ea43ec6990d420caa43dc3e5003121be0e38711896204ea17dc3ad09d2447200cc01905f6019c259c3eb1cf10bee00c806700c612cc17d871103720fac80c47118032236c072806700ca0fac22781dd0ed21ca438892e321751c4603390e285f72284227801907de0fac25988db01ca019c02b886f03720bec1c181dd0ed21d4c42082f5066a4474289888e889f164422742fb91b6006425983eb05f621ec43780fb0e220dec0dc80e500ce033c05f805712ce0b5c31d867b12d2443c89086ef052e0be421885430e26113c435487b80ce019485d486f80ce018c80c471180ce496c17c910e85f712cc46d811700c601840b584e500320fac17d850f0a12144c43d887d110611ac358871f0db112ce46d819100320fac259819d00ce1c447ba486d8a76108a388c019017e006c05380a50c82033401281890a76019c4b486ee8967064c033904888b71ac425a87f527490bee227887e8033019c03088db00323aa417d859100c2019c0318e9b037203ec09d87530ed2375c06680bf003603b40ee8191033a064c7408ea3014e02949b9916085f7018403380631d36236c00c8ea9037203ec09d87530ed203b422781dd0322067417d8e80889f165c22d42fb81da018403380631d3606e407d813b0eae1e5c8ba80651d7602fc02b801b014a12cc76082fb04e611642278ec710d60a2c3a144b381da018403380631d3606e407d813b0ea61da40328ebb019a009404082910f8611340ee818703263a8a17dc0bf00360294131806500ce018475d82fb04e63acc7638247051603ac16142f7833a0bda17dc0bf003609d405242f781be024a0f8c6f106ed0346369832a8033018403388df09ca0184033801911b6034406680bf0052009400d851303e2167429b85410a863bb40c4840b014e3a8c76f8ee91d02012490241f191b6018403380191d52375c05f801b0b461bbc2a68edf03e206440ce8e81014e190405241f191b60124030806701da018c74d81b90032164407d80651d76015c0ee87690e9a1d4c090884108d60e9417b82fb096a1fc43fa883f10a207c436f886f0e2112be2a0932e874f067498c42298086037c43641ef8d3a128a00cc06100ce3b3c0318e9b296a3bac372806100ce236c0318e9b296a3bac75489530b2e10bc25784b301da06e425380fb00ca3aec08b851512c2253402486d9108e07bc00c895f08aa24d42a284a30d321a7423c89590aae2594033806512d6185200cc86b00ae19cc00c895b0c0a257446e889305ea08a4389401987560e9c23187e30031254e033806100c63a6ca5a8eeb094e236c08b80d1019a254c776494d8db225341f854b5895613b4278821d12c152ce03380611d4f3a9c1ee8ea8a9430f7473f542d87ba3b129f5c06300c20f7474c53e79d764d2e1ee8eb88e2b) (ReplayFast.packedGroup 6 0x305c27b8c069a5b4dc40b44911922222d268dcd951a5a346cb014d95ac0e58146ca56079ada35fc2788d1eac0b13ac27b8d2892230d1c4884d959a7a13a46ca56039ae213b469145b78d5a1acc3578c32819f00d401185b7019d580622b845916d957fe2778b70abfb110422195a2abf70d2454e55b1ab622a92afccaa906922d72afbd5f71776153c5d755f78aa615445d155f581e60b6aaf9c0c50b0d41d62c9859920e957c68398597223157be06b80c505b557b61d18036abd7112438155e981ae161aaf3c12123ee0772456c6a711592c661a68b18a40b154c67151fb8aae47ea41bd205106d57962ab8924abc750441b955e1888e0f4aaefd16d043114860ba8520abbb18f48a455db80a20292aecc63925fd575e108820f1455575636895d38b7e1a8aae8c211041e28c2ae7c5570aa23652971c54725c557361a68ae8945308445144d918aae3642ae5c20d149d572636786a2ab8f082c54955c5841a2912ae1c53908f2570602a84a2ab2f18dcacb55a1869a2c3aaccc63b27292316462881c9b1f11ac6c7497b92f65662511c211041e288aaccd5992b4125ee1a3834f12f526161a78984a39315248e44ab196ca0d2455855bf847a180aadec4f3075a124a4c1c34d1305255e1718956ab770d3458b55b987624ef2adbc3471a012a261058a8893272a9c1a88992ab6b083c51955b380424942ad8c34916b156be4108846a28b16ac3579144ab5b0b8c35e8716ab5713d45df55198fea1fb435b846b0aa65462ad4c47f289d266e1a3899aab4f0d3457355a58da6053426e55a38d821c024bdc34d12f556864bb83491319567e35786daab3b190c33f559b81ea0b5aa49c39f2925565e01a80232b2d56661a5959892ff0d344bf4ae3868e0d345714985869a2612accc3511541565e1d080ceab2b014c053559389ea26b2425c84b10c1276e4ed89a0ab23053427153bfa77a4efaac7cb9f069e27eaac6c34719a9562e4c8834b16b156261968386ab0f0ec48bf5585a22a0f74888558388da11ac6c5558189d62802abfc2af0cfd55f645e834111e555eeabb9579869e0d0443a557790e20d1445755758d961a8aab9c6c30c0555c63678602aadf523c1a7927caadb0d144c755338aae146aa98d5332a6146768ce8520a92f55b4a4b539f8a8a4e7aab6c347068230da499c019126524c600c893092230064488556b868231d2ab4c341188d559e15381cd06e9540e1a09502aacb0cfc5a44b4f867e2d3aab1cb4b2ac30cfc5b0555f868231f2aaec3472ab70d04620555986823122aabc341189555561a39553868230faaa8cb49067e2d7aaa7c03123b555361a38cf2aa970b8c1795549890200da66ec34719b9551e1a38d08aa8b0d1c67a55438d720d6437b486590ca1bd2aa0d2b10cfd54fe1a28996aa7b1fb440e553b8d92180aa9cd52729d353a4430484b909646daa9bc64523c154d60e5810b03111a2e3458494aa670d3c4edc34713b554c64d0834b16d154be1a789f8aa5b212436d552b90921b7aa94c34f1429549e35a86450de9285e1a78a16aa4b0d3c1a389d0aa470d1c4ee5521a0b2165c86c551f87ba210aa8ec3330719346e27784f91a35546e236944caa0f11b4a2686ad2a0d546624983dd09695386a7084e91749545e24186a2aa2b0d4c7975513875a54469de8848aa1f03bc05d550d8aa23cbaa0fd41f1da5542e19a8168aa13008c10f5507a33a1b6aa82c4430cfd540e1a38c48aa03083c34254ff859e0a12a7ed4f929f70d041a38c3aa9f32d14a7bc33f16b553d619f8b5490b7216c36e54f38aa6166aa78c6b1175d53be1d69180a9db0f4c30154eb842e1752a74c84b06e5539e3229420966f016c59b48b5803222d2a72c4f309ea279aa71c98f06962d5aa4dd4cb2935538627984e716e1537e1a08c8aa9bb2d441a2899ea9b71b0438254d9820a04ba696c4f309ea139c69654d5a9aa535e1a78341138153565a594d3868a2662a68d4cd06820d3c4dd54cf8b26166471954cd93260d145a254cb868e0d3c1a089b4a983154c39154b5969a0d144cd549ba956526aa59c4f509ce2eb2a55c34b067e262aa50c3351cc1527627984f516f9526e4c68345167d525e5ab833f1681523e4c783451681520e2a194828bf313142fc4ad78d722b5a9b2c0df26c94d7e0e9935ea76318cc9d852fd837a4bf2904c1c124111e160e08784994f03a465343a781be0e9aa2bc6e928ad4aee35a92baa43f03a490f548b839e526aa15c05d285551ee07281dca7fb07549fe526b852e49aa38cc0e90e3112e635884b89cf3021473c54778386525aa29c53b28a551c63549470a85f10eca17530381c64c0aa28c50926ad4dce2a19372a703010c9c0534181c64d0212bc29304ad215e076885690ab03ac42a542d88662132421c03b10853d0e0fe8f4292b710ac4ad4953839e254aa14c1cf089d0bde02182f6908b1524422540f8c6a51429f5c1cf29394f3e1998f8ea757039ca14484180b62102418c0dd10614e9631893aa9d0b073c74253718096522a9a5c333287d451e15291468e1b1774386532f85520362971c12909454b7e1a9838aa4b70d1c1a088e4a4871e3c31a8341069a2272452c6350c622292902c84b0db5233e0f9823c8f1f18bc467878f0c6a226415d8886a3f71adc37a48198dda169a3c7c8870c6a18c431991fb1132)) (q (ReplayFast.packedGroup 6 0x138c8cdc1b11897150c3cc8c4b2d1145be08981aa9ab3356433286149ab3054412e86710bda05441c082751ab205442da82750702411635386a3020e04440d54ed385da4fd46acc113021206aa1c0c15104ea506c310825f04ba02242da8ed30cca0e0204bc3f72c8e025a1c0c2170c86181c2f885ed0bde0e04488803690a715249b5438187461214240885308f61a8401482070322098c4228381208a145468d916f06a60dd40609159233644fc6ac95cf224a44a47bf951f1de1466eb44967ea2df0cac191814902ae442e8ed81aaa08b150cb3d85a5036606bc0b2914090a74fac8cd858487030dc41c0833510a6145468d9103215e43f488490f32216435c7b6805f08660a5c0e4937a90a7150c2d281b3035e139408b8175208a0d043cf88530dbe5304aa2924d19153b4e0a88275042e188412f825d0b6a19c48b784471da5437629e852c9da703541d18845090a520c3ffc799068e556c1a087fe98970d1c6254d5785ca0b8c5f34c4baab648143ff8c4b06b643d2625cbf108a62fca3ffcc3708a630e23ccd6652c025a021c0c335070253045a994e916d20d5c8684381acd259dca0841518c6a054413f867b2ce10546aa385b50c6a18ac22186430d4e085462586070c0a199c2f885ed0bde1bbc29e85470a92102c019839f0d460bbc6ab81510a9a162c2c281d309be1394adb9503068e1c8cb4341518d4e18d437785490b6a18ac29e840b006608541cf86a305de151c10b815106ea0c5c0e6830301824ed416e91590a2a346c14081a90701054635386350dde15242da862b0a7a102c0198215073e1a8c177802901160fcc17085490a8e14f4103815104f20b7406091db0356045c17995910f321e7c68d87ff10a61b7ca608d591ae2573c28d41518a8e18d4140809926e2069c0d480d903ae0c1c0a88ed29aaf190ca4e8d570a9a584a6abd49d1aae59fc86e835323c2598a6abc2b12b22598ca08968098970854aa385b50c6a18ac221808b07e6190c35391d70ce2182c33d91690dde2114140853d0a8e069c0d4809926e2102c0148033073e0364625837103aa4d149da851502d5312e6ab854d0b0a074ca8586d309be1394b0995b718964a141a38cd498970d1c6258d08ab6f56dc942967d86823282b09d6832cfa4a14b09568397861c8c5e24d5783ae05240eb85b50d4e0bbc351814b0da934d62a88d3508a6355a66accc308a633528ebd5470cb60a8c157863526a61a9cb41955d23ae115c1a384591965475e8eb834118d9475e1a391d6ad1b0d04633568b83da1e12b44d685068e5a1e662845319ad5a161a08ca2ad071bbc2a390ddacfe2d84b409601169629145cb8b8716ea0d5c15f83a921b95a06b338bc096c32d845ab845316b159fe5e2960117ad59f65bf84531721312e1a08c4aaa0f0d041a38c4b988230fc61d9507189559ee06c8099290553c6243852ea823504436d837329e159e62b8815109c559deb3b82bf1482290cb3a8a4eacef2dac9428b5f0aae2d726cdc6af1b3559d62ab9284ace70d5c89e5671850609fc04c82a305b959be1a08cae94cf0d04533566d86822962b35cb2b06b62cfab34cb5117ae3cdc59c504586820bcc171834717b53b4e28a8d1b0703435c769906b215e41141c08fc6accf2e342298b7aaccb2dd45c384551781598e5c78bd508ae2f0aaa3c6a7106928ae51586f6a9d32da45ea82bf14995306aa38bd8a50b53a44924da9868e33626d1d28519ed35666d18d5708ae36a26a7cd531ab253046a756618a861bbab2fc099059e0a0274cce9907ca40621bbc0c301820ddaa61c6b7298559761508376a7b315bc9ec565b99c20d1c5d04463a4ae118a944d289071959663e887daa49b1adc2ab8473249a1bd2b2bc0c50b1d595628993c8aca70eac79556518ae61c1a6b8c46d08e635c2b27d1910719257e36786a30b7b16f44af54c38fde44ec2398557096e1be409894c290b71ab442d495788d6255a425c84b24912c1e27784f5160d5516aa28bb8a72713bc9c94a33949e0d34519564d8c72109ab25d25708bd59263ff9416ac8f1ed439849578d66255ab22c3b1075a3442b21cb1b069a2ef2ae5c743100e157aae2c2112b8956eeadd8bb08143028402b4a29841e28a2996d2e7036e03b499655b5ab6a0d34ae555b5ab6a2adab20c4e72b0d58fe2a495d896332c645db563d8aa2154c6c6449f8252144424f52058aa24812b1dc643234558e615491a2ac6f08ac2f0563582ae06b2b19c4410b0d58c601a8488ab4f5874a0b51aba356569c5b1562f875a2db28d5c349235558b6570834d16b158ae9aa83daac5354f42e756278752448c2088f76ac4b03142c653938d624e4ab11c4812ae9588624086a2ac3f47d43e0561d90061fa492f51d788a63302515d1d710bd0af615e8ae5057e28aa15ec2bd057629b2b0dc3a9230158660ba81aca75b0cb49d6561785c60bfab0ac6b3239e497ab09cb8f08a62df2068c14d01a14e4627a86ad272158460a68d1aac0b33141d48cd6a7eb1a9c2d993f4a7234e44a25c46d28952b8e5719604ab4356845cf560f8a9218f4b06c0a1084d36066c084f91a49582e1a68b0891bf1ae446f5609985a13cc605560785c61acc17e5603ac06336ab02caa706922d6aa4ed49d16fa2f0c2798b9ea93b5814a4e84f916dd58165ba84f7172d580e27c8cb49b2b) (q (ReplayFast.packedGroup 6 0x4e9204bcc99019e449c31b82d1050208541c582a706a6531c10b88b104c6152429e820703221a9c196924706f206ac066818103aa074408b816102ca00dc1778605272a190c31080971b0252746bc913d26aa33fc35582e31455025e321809714a658146a48d351efe4d047784a538b6e44f436c8a53109158260e88378ac07506c31b85b52a0f19ec3135503839a476a893c5490a7a3264a81812724f2449aa81c53d0a92326406781ab2716476c0e6838b2836449a9c5c031271548fe91f8c5509ee31da91fc4f52a05448e1a69122992f0d0c91f4bb997720d0464b529d950e08ac6be524d849249ca8f4c13b001a204a8d2c0fb0275449e2da86370c4e18ac32c8dbfab2e102a6b5c2d1050935266a48d6a99ef10d48934cb181ca076a067c6a70c6e4d640678c998c6e30d62da85d497b30cb41bc4a9b868224461a18aac819f18dc35396610c6e1a9c94e860524f6033c9b891e9115a14f42a4950705a20e2cb0183530c6e531c196837903aa07440b5939509ca1454321931322d2138c355891114a61e8c42486d919622f6454d8dbf186a0b948d24a538fce32641a08a5317422dfc1d48b90993331fc64c8c5f065231c2488d1e12c0a244467b834124995816b3e8bc2ac070abcacc550780a618dc10c85b92a0d47a606786370d4e1a748a586ef0a7a541ca63937123d1573e1cf840aaa0f49ec0298219006a541c31551e980a6021419695cf01520b4410a838b2c0605ac28a8481090647a401b560380c60744087954902a5573e06180c101e60de41c551d7a3ae0d1ca7a51af8a8e22b26cac547235d300e6ca84f9180556de0609656ab4f0aac11f5591834a05caaadc44507a9033e06786370d4e52e2aacc4b11231555e6588355186935e627284db1a35033e0678d790c6e1a9c2da85d500a6363c8a49507815203142054d8f8b6a18dc9d2862b03ea466a067cd790c6e033a6bcc5b50c6e541a6b8cd711b1e35e2a8fc1830a5d542eace913caa0f175413a815098172e0c2298b709807300c60384f5181551563569455236d4ed63688b210d452ffe9da8bfea96f0d5c5ee4a5983721f0a52bca5714d20d545384a539742497c5dd4a5194b229445294cd599aa3abca5b908696b72d6c1a08c3aaa0713e462754c1972e0d0463b5411864e4e4608786a2a40b030c0608374a38f152445651a78da6545a8cdc62b0cb609826d1caf509ea2bc2590c2eb1b452c3e57c8b2109e62c3a264c1d302e112fe26484bf0d45448e1a08ad2a1b30cd40a2816a9b7b11fc86e4cd599aa50420a8c1510c4d368e176803694b30d641ad8a589b0f0ab411f4d4f80ba469a67bcc6f06822e3a624d0b11daa4364805883b20d92ffe624835b17fd33d631b867e99ab09341238eb6987f060c0d6418183022f9609181aa87031b4c24182ed0d45075e1c0860b0c6a1a9c9ac81d68e3f1c7c19f8347146d1c7eb368a38897731741a08b7c83af0e0432c865502a2188412f825d032216d4353863504c619ec11f86ef0a86075ca8184bb0e3d2d862a692848e3f025c38f8cf50c862f9466a809716c2541c7b68341082630e25f2cbe5067e30fa5f2c723236e4784423835306ae44ec6a794e917c933d619a8d870976190c67a872323c2153467b8d4f06ae55626a7c72329824814b138d4f0aa2319a04bcf7721ca448c07084110856025c1c78395294e44726c3c71f1b0336f48e38d808e3f547c38f4cf7829a569426d848107a91c7e7bb912319ee10446d144bb99be0d1ca4e41d78d4e18d41c086ef0a86054412e825f0cf6196431080890c8616d428a950b050a085c25d871f09ca075c67ac911068e33d48cd4c3faaae31f2488cbc317721544b0941d78a2a13948f08353122230fc0eb4be5aa860d5c5f3855117c930fe0ba8d87187e4e44aad955798de0ea462e4c3f987e0d1c19f8b4516860ea45a04d879b0e4e44aab955b867e55661a08b60aaaf328464b85512b4d4e46aaf8b9e9b0f361c61fcb610682310461f93911875361e8db88490fce0d1c19f8b4524be2d2238fd51f0e3d35266a483a91b0d075eaab80d90296075aaabc0f72a8b058c0d551cb8da6472aa8fd65b2c0a368c1a3965b07522dfa6d1c34717211c7e272871f19620d045ec471f8dbe368c38f965a8977162c26084bb019a073c1d181ab024600daa85c63502a216d4a81c2750ba953a60a6832086471a8419153b7a76e1452a60cc530aae31425f1c35706b22f8a67fd6091839337ea608cc319be13cc67f54c1ac0613dc27a8cba9b7b35246c384f31b79471e27b84f51a7d33de6848d0719c233dc38f91c6a1e743cc86b837f20d50e062da863507021752a08d0a3296e3b0a3a0c05f0e814fd6353863529712da65b48347067e2d4a5b4d55916d14fae61d835b17e94ed61ac835717dd49362298c5c99eb33d42a88cfea40b31cc2ab8c74a3af555c5b5519ba50a335666a8cfea2df1e9443050458a864bfa769c10702121a8a6acc63525fd312e08986a287030e0462581511ab209d42da86e3024645bc8224c4b9ab20e040a8827504be09742da86a72336312c17686c70d463b4c087823f064d466e22386070ce1312e6ac860702a209741b88d59070209d431085b50d4e18d4338844910a6466c86e91d70d8a312c377519b86e2121c08984830212466a8ebc3710d464374083810d0222) (ReplayFast.packedGroup 6 0x5d5c2cc974e9adf1a9c3548a851ade083c5c95757aeb25d5c71c815b1c1a03ecb4a875123ea4dc46f48043033a0482babc6a72ead5d663538e252eaf086c027821f03ea5d56374915b26e20a02ba9c4e52e6d5d461068aa6ae9f1a9c3548d7b150e083c5cb574d866e1472ba5d68f07155d2635696bd2a595d1e1789144a3e747cc2e44d1f9a3e046c4f147b78f7e1edaba2c42d07815d0e0e291a4ae830d1c672573f81d24dd2b9ec58126a15cee06c81cf2e015ce60a5816aa57b1bac95e57378dd6169ab55c0492d555cd6368832aae6718d4b98c5bb0c4d58de35e9636ae5f198c313572d81320a129acc6a926b15caeb6d8602ae5313048b5572785565262b92ced3006d4ef69de93a0ae471a8c3019721a3a60aac18a823cae3f198c8b3571d87d64392b8dc545093959c6b388036ae33198cad157178d96160c38253bf87524efab8ac44908824df2b89c47f2b9d5a7e115969eae2315242a1853d1aa53fa60df81b703863fa274ac1bf036e3a520f0c59703c15c3e02c80e705121d0ab86c1f31fb95c2e1b28384ae1311dcb83c6d3029a137a453c6a9114d24962a88924adff143c25255e781f606e4af355578a6e150c0c454a987260fdca5483b6a74f012caab519788ee4e9a862d17f08d6465a818c5bb21893ca6b7f90311e515c162a384a2ae0719549be57018dd606b2b7fc19d1e513c960ce81931e49341e14b823486471a641914bfd9a0e31141ad8bfcadfb07cc18d93fe8e1b10ec3864f99ad0e1c1279fc5450949386e79f8e1b033a379279fc1990326379a796cf2d0332064c79f4f2d9e5a067481a4f939f263c227c4cf891df93e567868f95032a3e927c8cf91032a3e827c9cfa3032a3e4a7c4cf89032a3e6290ecf071dfa3c2421d81e907220f7c90e4f299e76064c7945031833240c2518ca97149a084451856fb841608345e54ac3adf62cd41058ac2adf7083c1068a9cadf3013caef56f7807e01ba3cac76b0f295bd61968872ade703fc09d527da4fa263ab78d16d1fb94d6e29f935aaddf50d413056ed83f64b02b75c55f01f2145c0c456e9a86a462ab73c6d70c2d5b962f586a2adc712b427d56e1807601ba45ac8b503c52b661a08ad8adbf0c6c1878384a57306e495c8138adbb42ac17c90ee8f7b1ef439d529381da4a4aaf8d03902a541d683a95f0adb707ec152823cadb303d414f82dca71b10fc1cc83da802f4e341e18011002e088241cc64529ce0afc41c532387c64c8ab53c6312d4d5b5e21e8652adab18ec13f56d388064c5ab68c2ad04855b3e0a68170a98b039ca628070ad9b153c2cd56cb88561182425c4ef10955b2629e92fead8f110420556c58c664bfaa82d5050cb21892b61c4090a595b0624184dead7f15e46de53bb89d64eeab5ec8170fce173c17884988e371ae438d91b0a58b03bc96256bb89a2132ca1a56b9834a062294ac0592529471e01e80fd032603940be91c700dd5ade7a183db2c5600d41888240ad6b071c25591a4a95f10e4a5756b3885a12b4a5756b188660e541e0420384c2080c31256af8b2a06f4a3d56ad821650a297dc1c725f55aae1c883df09220ed2b54c2f727062102b53c5b50c4d5a9632b862692d314e44b445e584561792b51c32d064d11d607d8475096d5a861f98624a737151c9cd417782ee498ab4fc2e905f9492e07281db116b48f403748a989ea492a00cc8b5003222a28c1c47f0af2138a41bc8370ced45beaa1916f23054f869f085e2ad3b12c490f53bba36e4eec424569b8c7e07bc2ea56998e5201bab4bc5ff1b0d33de2a68cf6a18b18bc86248538146214a24fc547093d581631e85d49cf3075473c54ab868e52aaa29c63328a54e0606f9380a90314dcb0253038a7a4c0a9e6c5392799254629f9480922b017448a471380b61c4a1aec1bb06b9108602d8950883f1084376841ea43b177490e88a0ad2b06e48d2537587d6010403747798ef21cac03680050461487e90f83e522ea20f400a800326e95a4e03f8918ad23013c8da568f859e0b2406c56838a6e5a0a337c6c90cde1c0ab44c5750b454e7632f939cad0f0da41b380d8ad0715ac2d156818aa246c2a7fc09929fd59fe31391470c0559f6042808b084959de26f955b09b959c659091a6acdb0c343515669828a0c9aaabc0f1015133fe29e8cfea6df0d5c5a051c78eba1c9a0f8c043037607c2684c1d506e933fe86e853326de073c06c4c03980633fa0a8d5571a11025e8e38096819f0d045b940978c6e4ee464c80970a7a033c31b85b502a1598e19f83591651596e24083a283af0d1c597415182a2075cb2bd41b0cfd5886b23949c819b476c06680369d471b4cb104d9b9d46366ab0ecb9724be2ec2a8dd61d2a35591e1a0923eac4f196c7bf867eac270cfc54f56058ace4f42992c1292649580e1a08c70aa2f11ec25150c58caa189a845c6cf2a2d09b6862826d2115553eaa78260abf70d641ab8ab8a9e32c8496d546f868230f2a27c0bd01920b5a9cac347067e0d2454f4b3d86aa2cf2981c18529e14b6e23f946ea4034b6c2984a5381ae294a893d3b7289d3dfe14e82a30c4d033e45685490a7a35240678c989b7f0d1cafd4d7981a648026a4d603193134d631b85d494a7031416b40978c6e1a9cb3086370d4e4d6404b4a2b808e4c0a04bc6370d4e025c37740cf9b1e36fc31b86592a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c34984e51a3e5ce40a38ceb2561347e54a82d109ca1bac2d38d1e9bff03a41f78465252201ba68fc0691a3d376671c8e031b6315dc08e4d1f89ca1a9c81c86a51bb215dc86c8e38952b007c16991591a3d15de35286a90aee2a5427384ef173d2a562bb86a52e925d3a2bbc6a70d4a15dcba784eb1b62083c54a45778d4e1a9435484e709de15da6ecc6a7023a0bfc6ff8dfd0b321d5268fc2d12e7605146e282f50d4e40e46e580f90d4a372468f86130cf606e409c8dd50bae377c3ab83dd23e2375c2fb8dcd053207a411b4d1f9b920b44b9d82f505a603e43398d1f020604146e28dc7037e04e43ac87e31bb15cee35283351ba137660918dd901da119c2cc8ddb02ca37426ecc01f081a029c6ea84151b81347e6e480ed05a20b4c00f802500560b2c31d86731a3e19ec6ef84312ea21f6c230840d1baa103c20a8dd91b821104b9d80a6aea3370c34882630e664e046e082730c4d347e6e18dc901da1bac2d18ddd10ae165c3ee87df0ea61dac0de801f03ba347c8ac8dd09a3f1a9c81c86a5066a0bd40a288411c1a3714ba781670236347c70b974989d62f0a92bd25708c138be208819d1c5d5d06a1d8a7f0505515e01a802328ad5cae9c1813eacfb03a4b7b93751c79582e3e184212c0b00541e055d7a08e5b6c81855d386ae0d645f340c78b16031c06c54b78222061a676c359296d338660f8c7f06aa3382646cc8d18460d546764a6f9472288c53755c788e612d2ac9ccbf068e2de29efd3df24bd53fe1988320917f18ec45f54cf819202f4042808905ba0a02995c08b01124c3a900c46b09d612527cac63d2401220e4418f94a4031514b3e502b810a02249954f9b8a9a519a063c0cb018e022c04392009f2f0a4c3894f938c8245227c3d3270c513cce7cd8f8683333ccc81581991f2d3cd60cc8f34927724ec7c9548b832a07729dcc47f0a694abe01a803305dd4a762d9972a83df15140f79604a0cb1b24ae94e57825220aa729c63f27713856044808b262536a631f94ea9aff0a0c07980a69afb16e410a96049af715e495b4d6f882a5aa26b6c6eb2599347e08e8e172d2a38c2685c3fd0c4933ae26e844509bd30b635386a50c2d2cbe458889a93632eac22c8b7092e3046c4b849ab81f6071c09d49499c2a384c07488e091eb00b4044801d010a515c44d42ff8d4a1aa417f8b928e3707a412482328aef360c1078a8a85ff52cc5d24223948a2ef41068aac823b139437585a70d4a0474354949c823b088c24884e5022e342c0b581730dd61a9408d811d12920cd447a82ff06f626ac0d9970125065cdc2bb871b0132027c4d884d30d4e38f47378e2d1baa09e410f81bd1cae07cc939824b1c8d26c603184e50d4e1a3c34984d91c7a38b46ea8e6924f609e410f80e51ca60e2c72b81f307ce0a249948e47136239c238dc6a7043638f22bbc4e502d65c0494181cb02161bac0d988f50d4a05cc19a80630d4e1a4434786930e360e2c5978c2d09b215dc8c892bd255e0a8cab8860e8aef15dc8ed4c2d89a630b2597c6eb0d1e1a4cb4791db0aee14b421f84d88e37081c94181cb05c61a9419a806309ca1a3c374869307061c6c26c8c2d04fe2cbca069246985b1a9ca678b1a965f1ba4a7f940304fd2c6eaeb95c716351c6e1a99283021604c435286a90a9a522c38d8d8093f3159ca8149ab84461394b9b8d1e9293045c2728d0b02e60cb40b5814d04461a944a484f5068e33aa4a4c11709ca342c0b9832d02d605344a447558eaa2a324a4c6eb09ca169cba042ff8446046c27281171a1605ac0b986eb05fe4a0cb1a89aa85ff1a9417f84f506822fba17fc11709ca046c0b5814705fe1bac2d389489363092c3864949891a124435386a5185230b4ba48c2e85ff1bac352945105fe5c04a4594cf06822f9a17fd5931361088e27281171a1605ac0b9822305fe2524354834117c12526354814d1b510bfe3548b93029a2cba111c4e5022e342c0b9816b2ea635bc4a4806302621a3c35286a90d260bd419a88f504462e4c5cf814b09b21acc2a686db108e44ec3d082ff13f22e848e2835b168927e61c586a90d4e2e6451f868f0b021c0cb47975113f10bfe35486a5173e1acc1a982ff05d22d12111c2230d4a1aa4aaf49f98d4e1124b47821b0b323892111c2e309ca045c685816b1ade04c435986db109e211c38e87a106020bfc1a982f502e605ac375868f0d521a4c1a7834d04461364941963513e9088e352817305ea0cd41c5822302d623d403181d313f235b43549397144e08ac5864d6d8d4e1a9430749f985621a4434786a90c06190c22482a30cf619dc95e89f89293018c09886910d1e1a943548693129235fc6b68b970296053426c8335182e0b8c359906506020bfc111929d06a655c41c584492c1535beba984e5022e342c0b58063026205cc35386a50d520eec6b797570296053419a88f5299e35fc6bd8b97182e1acc1718d7d07a2419417f83530716582eb47960a9afb35f494e85ab0bc60c043908828aeaf1aa4a678d6c9adf139408b8d0b02d605cc37586a70d52074c2698d6f2eae4a0c0a99635207227d471281931c395d5e3548b931b530cb46d454e581ca01ba685cd0b09ca045c37593710366169c68fc6a50d52527408d94e5142213dc68f4d0b8dd61aa4374975726e2379c716842707d210546855757aea6) (ReplayFast.packedGroup 6 0x45437586a70d1e1a9434982d10c760cd418783091bd637146ed816b1ba65c346e584e32e82169c2fb85770b32137c3aa82fe89c71aa41318273194e373c0d281eb09c6371a6f5c16112c20b443528335061e37cc6fc81b91c0e019434786931bd6129c26e84df027e11143a9832b0ed2073c9498dfb032a4dc46f04df382c21a941688961066a0c3c1318df726e237ca6fbc11d094e37ae37586a50d52169c68d4db1888e36c26e6c6a725a936c6b4b85ff006a0f6a4b0c14304c625846e68e4502c2056c7008e0f270a4dc46f54961828625846d88df11beb057c6e84df185a2050cb9d814d0d4a1aa46ed97371a3536c64b0815502b6380c4b082d102ba5cdc0ad82cb1cc2098c6d88e3924a609c46f68e5101be067402192549bd306e4256813e9a1b10b42cc83e308c9258668681430dd61a9435482631be225846e28dc100fa037c9c28dc302ca376c2d3867b1bbe0a642188b37094e346a4b0cd0d1be205840b389609bc7008c1ea496184c637cc37581b30d4a1aa42d3859912c2378c6fc819d023a27dc2758a1092c31bac2d3805d04c606e46f48de10cf6456c7048e0500720a6420a89609bd30b4c1318db1270a01e46f44df39be6385c9c28e069be3050c347869505a60b4413183272e7637b470893851c06379e02691589a1b09e413981431bce34346fa8dca9bcf050c347869505a20c9c6f2d3712e7534366f382730cf634340a18df50dd637146e78df1010203b42188165166e37946ed4df580965d526f8cdc51b9e370c0dc808101da10c46f7c0fb0e25379e33d814326e2377a686c29105323952271c4e3242133ae0408f96906315cc9a844e38ea248bc12b414389c6050c01f82d1106203a403787250e9e33ac6f686a5066a343417a8de11bde057c6f388411bc537be6868de10dd637cc08e8de58b4e15da686c6a5066a0bd4375816502ae37cc6f185a71bca379a675c0e91062050c01f806f0e4e1ccc131935d1cba0b444188263108603a40a1803f00de1c9c399935d24da1c943a7863b040e0a0c02c81150dd61a9419a82f519d634340b281570b4e38b47368e131bcb15dc6a0c1b9027d3436418826301d2050c01f806f0e4e1ccc9ae8e0499d7064403e819d1c5e386ca1494231c6638ac21781c90c42204c14d8e3494fb483c392928c90631a9435386130cf6050c168826301d20fac1f783e519d620c435286a70c264a3453e86a51c8a392c19a816502be0bd47008e0f270a389a418c3e507de0fac13187250e4e20143998831081a114c22584111cd639b4734843f09c245ac03397290656145c2538e6f036a157a675c5d71bee37bc2fb8deb04924a348fc94ac994f01440974a95881e252438dc7db0fa20fda0a1c2cb05a2050c07280dd1c4a494c6f341438c76050c33d8e3d0d2209c431341438286138e139863b0d22541a0a1c26305a20b2c2718041022a1bac354863b0ce6109c0a18de907d609c4a2b806f0e5e1f8c42b8df50e3611244a48df10816145c2948de5035e06dc8e38ea91bc1252620796ca8e371a44313414384c60fac020814289c70104712925307d6379c0a1c14326b90cae35382d30c764ac495980852879050eb4c8734822b1a9c35282d120722a5408a8103020a050c19a816505ea0cac7208e0d1c3a48448ba872b07de59f2195ca9505a21a940a1833505ea0454082810301d20cac2718e211c2648448ba872b07de5bda271c2d10d4a050c19a82f5022a05940818a9501f21bac19583ed2dee1c94397874f0fc6169c2bb813d1c1619cc33d8e190862329a195c2d10d4a050c19a82f5022a05940828103152a388ca508e1724de5bda0a1ca9501d204540818e11152a050c012802b256238a4214806901f21a94354867302e239749ba83eb0e4a1cbc3a787e3107a119425385910a29050e06a81150206041470f86a7207238e454a80310596050c0ea8e631cba2a5408a8103020a387c71480e51c2206fc07c803326ea1c94395874f065621bc09d81951cbe129c6f683db04e640c2195c1bf22ea1d843b5813b269a05f20a1ce110d1e1a541928e5b047a391412481e924d50456165803109c61a543498143022a073434782d10d4a2a540348169066a0cac11f81cf1cca1bac35485a30bee4eda271ce65152a1a9c81c80310596138c0a2815f021608f471497011c3e38e47018e4503260924178896e89c71a9c81c8a951cca009401592b101d219cc38d84290d1e1a9435486931c7a0fac9ba872f0fc61184232840f0b2238fc28a8441087e138a38dc6950d26045416880f9152a0b2c012802b256203a467580310c7610a435386a50cf6184c4a4871b0e4a5bdc946937507ca391c53ec5f71cd11c6e35286a70c26175c21486eb0d1e1d3c3da87cf0e36393c53e843f088a0f442fb841d1c924d447268e47081e256c1f58d0d0aae346253ec5d70d221a3c33995bf05ea04e405a81c7038a194442d909f0d4e1a946a08a7d041e2df2727c5d71ce2393c47085f71ce51c6e907874f04924d8c38d94ad213a0bd47338b311ca925262eb8e191c2625249ba85f70e4a383c9078249295939966758a9500d21a9c81c80f905a2390401f8d1f05ea05140b78e171cca04e48ba872b294203a403754a1952a43661f58e6c9ccb0bd405a80ad038a40bc73283091c95347e35294a099d72a5403480250056)) (q (ReplayFast.packedGroup 6 0x8e40fd81fd055607542df803524ee41941bc52778a4a3ba2937cefb1dea12b478684b11e1e079c016802701b2110478581330e3337dc73b4133872a017c01f92990e321f04099870e8ebf17c40fd8eff03e63bec2538035005a009c9358f0909623c3c994875f01ed49b60fd8eff03e63bec2538035005a009c14a8f1124aa4ca478784b11e1217fc935c44707b5495614a8f1105123c042f8875ea4a707440a95211adb63bfa8fcc42b1ca147a60068138a343175c1528eff01020a7c78082ad1e22016c14380ef086219d43a387b30c99454e0e2805b05f240bc916923b0eee004c11b502f801a003c9804f9785563b8e3f08efc9ce719d4a8741eb83d60a4412482309cdf10ac216842f08623c2c7848f0f1e220e6426995e08ebf03d473b8ef901b6030c3af8efd1ce639bc11f4e7381b603d473b8ef90ebe3bf40618ee31e1239cc11f4ee39df203d473b81b90102016406d80c501820f9490f84b12dee129c78787250e5e1ca440987e305260a547828f1126121bfc33992ab0b1939ce01a80c507a939be6f0842b085a10bc7858f091e1e2ffc9c6475f810206e41488249205e21743af82f5085e10c47818f051e1e3c44736c38325e1382e25384b11c1539ae0de8ef89ccf134c7874e65885e49da268c06709a1395699c8f0289a33a140ea8de11caa3c2c8b5852909a2476c31191a09cab11140ea940301b6016c041842b0e8e1f5478394131ca30e4c1fb4e4d809e3bec1238f011a0a3c0c07a8ef902ce0174783802312b23c4414c8ef503723c340768e4d07d216642188f0b22d610fc8b484a70d9e5a4c77b8e4f08be1034a48971309b9393e3ee87d90ea647a2726c42b010603b48ac8f072826008c4ac8f111c923bf402e82991e06059c0ad8f0d1dea16641f481b922a539262fb93db07a9391e00e80bd22b138fe03080f501b138d677c8e2b05ea016403480db1e1a05cc187832d06163bf478282970376204c817808100023bec77f8dff04e219cc16c4e339df2036c06280c11e0e504c9ba83eb0e4a1cbc3da87e312b6117c28b85910b2e161c7874e2f83760a34409429381020a4c9164e2d82be3c0a715c14d085a10ac784916b1e15389e2f7962a9c4708bc8fc80749c3f0924781830f1df91c6ea098df901da0e54215871b26453876143828905160a3c77f8efd2dda3c4270cc28b085a017c077844908863c3c78580831df206f491692291c32386e1f18df89c335ac425884a91dea05747864e119e020934077828f0cea50ec16182651dfd383e1c18f029c17054c77a4e0984ca091c161482d8fc23bf40f980ef105a48a4404843b00be37742eb943b28623bfc15594331e0a071477a82411c0f0c3c7814ddd9bba20ca702d5b322b11e2e14a82590f161932701c3091e0524e604089389c030bd46feceff1bf72cc477b47e18532177421d80ef0cea1c3473b8f0302ce3c3477c8d0d0fc220243264df99e1a37de0b38f028e1b03bc14c824b07ca1c323c8c28b00ba08843c881e703da098c8c58efe9beb20243f0489f8002003c44f4df3a54a3bd26f8c52923b537b66ee83c29bd73bdc6f2c1b71df1377e2668f029bbb0e447834dd9a8763bfa6e9cf031b9f056c0af8e7707ce3c32266cef9036a06dc0de81bb1dee3c3c7829283099a13546f08dcf2e4e3bf26e7d28309a63c240ad8e771b9e3c4415792f29b9f10ec2ee8dc79a3e370e4708f069a3f039477c4d0582b63c0a2f3c5ed0bcd33ae04c81b2995b18e4a304c33a73a19fa618c3dd07ca3b8a5fec32b06860d2459f48779e5221da5fdcbfd195a0d546194beb986234141aa8ca897d32fa45fd835b18852fa61ac835717d12bb65fe835906ae2faa563c4c5097a1a8a562cac515762b1c1ad8aec958b57ec562835515b92ffe26584d123a505465ff815098072fe41ad8c4092c316ac2f1457789ae1a8a271c53d2a3d0cae1a3834d06822b1a17fc5490839095e20a840f1e15050e07492ed129104560a181151b92095c08a82ff02ce37f46fb8e3085ff04547144257822a0584714411582860b4c168811505ea5cec6f382d10d4a045417a83351c06098c12b8ded27021cdc3b5819d02865cec37586a705fe38440ae8d1f0b4e04746ec9293094e06d4af842ffa7021cdc3b587350ea6067402186a50d5206e4b4a93652526129c2c885151a3d095e168811505ea050c6f2411582860b44131896100ca138c2bb973b1b8a03b40dc811502d2370c184938501f621046e98dc10ea209cc13c922f1b9e372c0f58ceb04ae10a42178dc70656073c6ee411585a2050c2bb84e31b8a5cec17f896100ca0454347869505a60b2c31d8165064a300c2fb9741047e377c01a842907a9300e347869509c60b440a185772e760bfc0b283251b8a2584032811505a6375c2168ddf12c20b440a185772e7618ecba082ff00ca300a6efc1b901da1aa40428273194e06946e781911b8e020407f92110e261d4c14a87691bbe077499485971bb915de4b085770c7637acb6d9371050537ae4b082ff02ce138c032868f0d2a0b4c165863b064a4564010823f0bee300e60181d52e2a0caa601c6eb0d4a1aa434985a3276d15de0278dcc89c70bfc0a1815d1be90bfe37585a705fe138c73086a50d52584460144e385fe138c0b6804d0aed1d566f3816c8aef0b4c8ac44e39be205c217fc9610286) (q (ReplayFast.packedGroup 6 0x4e4253800d002a25f47888db11e1210b441982930bae3762687cded1c3d341e0e2805b1bda00040038003007e04e477d87590ea629fc3e485d710663c242ff8f1112fb10c414d922c92cf3c140dd8ef89233111c00982a31c7e00748ad473d8956017404181bd085e16646f6801305161cf43a389190f86064440596eb1ded233e25385170abd1ebe90e8df88f5b0a4c77f47859d0a5c8a307c29504b10d7e2eb835f1dfa0a7c82382dd05b65d0431f860f065e3c0a1afc5d7085a37b402f80130bba3c4422482a30b124c243788f0506be4acc06c8eff010e07b43c28ef686bf0a5c0318ef5038a0be44b3837b06be1eb43d7875323d21d0a210c421078105ee0bd87118046456c7808e1d1df203ac1cc8f0b01063c1c019841f04ae10ac6fb8f0d0b320fa422f89170fb61f643e888131c5e256c0db8f050a2e540c77b417baab605ec265c5f71df9119e0098287051e1c420bdc44507a6134c77a84cb094e556c2eb8ef900c2004c6f0817b1bda17a42f791731e220a64b49915308ce3bdc7828e4d010e04448ac93b523b6030ca5147119c7e3c02233d55b0bae11141e984a709a63bd40dc84671e0a37b449c96931dfe134477b417b886205ea233c2f912fa341a0bdc9591e21004e0bd8e7700263c0c0b38f0d07d23c1a0bdc01307d63c1a059c4310856233a009c01308563c2c2178f0f0e223c2405997291e1902ce0bd8efd002610bc78781d51e0a074c77a82f91df2073c9fd87111e1210ac785839908623c446f6859926c64ae43ac92990fc619cc233840d09c219542bd926a802737b477c80131e0a07440e681d51dea3bdc9fd8f0f01663c340cb92fc81673b3c38c40139bda343c0598ef902f63bf402e81b5052e1d0c3b580131dea074c78785971cca19cc0f192998182034c1bd837f05ba3c02009c17b1dfa01746f680b3036a0a5c916877705f208dc0098712816737b43888f0902f63bf406a808300fe02cc7858ef70732072c0e68ef51e0a454c946c4a707a53b3e6f6817b1dfa4a3403f8001001a3bdc0e581cd1dea3c147679362a51b3be46f6817b1dfa4a347888f0725320a5c1488f051dfe07543108f0f26ea095c2cb930ca5333c1c6f6817b1dfa01740da922d0e524dd2946cded02f63bf402e81b5053249be91687291c3f4dd47834ded81da3be2687c5d71df21c44784817b1dfa03541ea83d922d20e6c2538f0b083e020ca09814b1dea245478281cd03aa3bdc29a8f0f0a32343a445c06f000e0f0a388c17b1dfa1c4477a81d11e0a0a5c0da81cb1dee01fc77c80ed00ba222c73b83e5085a48b49148ded0bba3c443888ef51df203b40e58ef700fe06d40bd8efd00ba0744782829703a63c3c4458e7707ca399433980d501a6175c33894db0c29222e3888ef502ba222a6f4c3dd2641222e3888ef51df2074c78785971e1a16941f184a9029634a2388c42d02f63bf40da8ef901da1c442588f0f03aa073c7828ef727f60a5c17c92988e233be421680ed243e39dc6fc8ef9036a03b42cc87110ea61da4949834b03c51c460bd8efd1bd21c444454dc79a0a39da52fc1671e19233e7888f0b07322562445c2f91e091ec60758ef88e2306d40e881cd03aa3bd49fd87111e1d05ee0bd87b11cee381c94647b183fa05ec77c80e500b2074c78781d11e0a233c0da806d0e521ec4b6d8eff085e0a4a3d8ce0702f507f60208f0682f705ec0fe475f9c063c12188c5f7047d07f677a81fd1df105ee6fb817a83fb39dc46780e503fa3c4497681f303f63bec77f803f00da1c94396874f0f2e0c44782888b25490c460da81cd0ebe4fec09d41fd9cee10c40fe803f24de3bea0fec8cf03fa03940da831100da0034a1c431180b2233c0da80e503fa4a1c90a8ef705360734782417ba51a37840b68305062205ec9aa8e4882f705b47868ef5251a0bd477c88cf1e1212b46f487510eae1d743d8817b1e1e136c6e3417b9e124a3418482f51df2233c0e793fb02f607eca1d92ed0bae387c788417b839e3bdc7828eff06764bac0bd8a5f03b215c4530528d81a608f406092ca9b8f16542d28a8c919f371c77a8d05119d371e9468dc7119d4c063ac87c9078d4bc60e78704a51b034c11e8021018245644674dc79b8e175c2f885f71e223c2470fcf0705ea3be421d839101da0f7494683c31e0a1f140e681d522ea4fec97d8f0e9b8f030406993c6919f034c73b8dc72862090c77d8e1f1dea3c0c18488ce9b8f39dc2eb85f10bee3c44784843b1b8d233e4678ef8a5db034c96052aba2ee04fa952d2a51e012ffe29f84a290bb12c41e341fd85ea5b6c77f82950102034c11e81f31df6008412180c122b239dc42e843b03f9233e73b80e51e0a06d4069805917fe0bd446796db04863bec77f85f70be23c24788843b05261ca41f296f697ff39dc0728f0501aa034c6f0926f1df609347808f03254a3c4414d928d1e1217dc11f943b2d6e3bfc2538bff01023c3c21e8b36a54b03042f8929728764c72946c1b5053610ec94684b11e1e073c77b93fb253301fc389528d88422cdc040927780223bfc1e485d7287549be73b80e501a65294a188f090bae17c4788843b1b8549b613882daa32b0bd411e5065902600148ca41fd8bee3c22099c1fb1dfe02040f98efb1dea49b415584b11e1e07540f385d71bc201a43af926f03fa04cc78541fd818a) (ReplayFast.packedGroup 6 0x1cfa19cc1c3002e053c780829f1dfa01740858ef7038201fc057917d0e7e341468f8e768387042c77b8017029e3c041508f05053a3bfc19d829f1dfa07b4057922f04b5053e0a78efd006204340878de11e060c3c12085f52dc9053e00b80c3003e053c12591591ced053e3d881c1002e035c0858ef700fe00cc0a78f0f087a070c73b87e11e124c6c3d880c310f601e477d41c3838201740858ef700fe02bc3a291f103863c2483288a08387005c06b8033028e0f4a0a7c43100ba1ec40e0801702163bdc03f810f021a02bc01987450f2e47c40a78f051df219d442a414f81ae0a9c77f81ed1142053c78441c1821637aa0a7cde109a645c41ed40179df2053c788843102163bdc0db8017029e3c4401580250026135406c80db0c023bf402e807f015e1d1440481c10ca5005e00b8f0909aa00cc98d41c182163bdc0db84d5002e3c2401986f12636180477e810b1dee01fc057802b004a004c26a80d901b60ce40e085651e09005e0a78f11067200ac012801309aa036406d86011dfa042c77b80af0bba10ec00b414f867200ac012801309aa036406d81c11e0a180477e805d02163bdc03f810f021a02bc0198de10386213478585fd0dfa4a94351861f06f23bfc17a814f03da47bc3ba8777245e1f44916825b02f2135a37ec01303821d7c78245fd9bc2004c086810f03823c144268f0b0bae17f437e8f08909b18743af86a28dfb0ce401580250026135406c80db0c023bf40858ef7015e10cc00bcde51ba6005a2b2d29f23f9070e01580250026135406c80db03823c143008efd00ba042c77b807f021e043405780331bc21bc437e86ff0d463c3c0e1861d1e1610d428c87430e8e201c3ea8565094e135e2dd83f924d60e54784433989aa043c08680331bc20ce48b98f088673070478286011dfa0ce426b8f108673180477e84d503823c14087810d1bc2179c19c8eff109a19c433d86211e023c2c1258e770e363be2426c10d021e47a219cc0330216043408784d50056009400980d91bc2180477e85e7254a036c0e08f0500ba3bdc03f80af01f21d7c351884d0dfe3c3c0e187430ec20ce430e8f0a909b004c1bc830b86163c0a3afc6fd063e0de226bc7e11e064cdc78044d59bda135219cc33928ed13560e08f0509aa3c0c18584cc89ab10a406281c11e0a180477e805d02163bdc03f80af0e8a1d1c40487d509aa3c4426b843f1e1217743f08f010c9a19cc70782dc89af042c77b807f015e10a43008efd00ba1d1c3ea84d51e163c44214807f015e01743a387d5245a48a43a2880909ae146478784451e1217741ca864d078611541fb44d788520fe41c98f0689ab10a4223844908863c2478784d71e1507063008efd00ba042c77b807f015e07043af8ded09aa10a4223844908861d1c7848f0f1e161f5426bc519109913563af810f021a37842f3875f1bda042c77b86011dfa043c0868033254a13549658f0a89ab00cc3af84d7243a3c246f6810b1dee01fc05781c10c023bf402e810d021e4a943a387d5072a01740098de107f2145c26a86a30c3e4b0226ac6fb09aa163a26bc75f1bda042c77b807f015e07043008efd00ba00cc086810f254a1d1c3ea888b0ec203e46f08f0f25d63c2c28c947706763bfc30f86a307f20e5478484d724d54bae77b92cb80ba1884960d68b1dfd4a966f092a51e1e10e421a8f091e1615de935861d0aed4a9690e9299885a3c2290ec4d324d5222e3af8ded02163bdc0e086011dfa017403f810f021a02bc6f08743085e3c3c216842b1e123c2c26985fd27191d7e6f68f110ebe051c0858ef700fe02bc0e086011dfa01748be8745101200cc4458f0f243a17741eb8f08a43b1bcc05796d6911745f401993491e123c0c3008efd0bba01740858ef700fe02bc0e0922d0e5248a40ad8dcf111639da8bec10d021610f421d84371e1e3c24785917d27191d7e78886011dfa0174085875f0d2e1b3c36484310bae3c4477b81c100fe02bc01887450e8620243b0876b0ca61bcc787929908825c5490e862ca533070407c80130b1e163428b859102fe3be41ab81e28ebf043c0868de10b761a8a300ce070ebd17ee2fd86010d45487631a82608ebf00c411e40af815e0a1c018823d015e4874788829b0ebd386e1f28e1b1ced4876057828700624b028d3cde10bcd02be77e828b1e02004c0158287243a38fc73b82971e0a009477c80d905223bfc14c8f11017202bc01980311bc2462c30f82cf06de4e8c17691a70dfe47a43318f0f021e49ac77a969d1e11487677e82911dfe0a2c78082971e0a0a6478880af050e03e40098de108923c3c90e837906ea0bd41768ef906f60e0c30f859728220c7c95c8ef4a43b0a643348f10a3d31bf430f86a294fb0724266830b1e09132e0ff81fb006a0f5421f862c83d706f473241e783ce00842eb81eb05ea08e477e915b053208dc73b920f0e4a343a0f5c5d7006200840098de11bda132c77a8153291a1b3ca1a916d23a63bfc77d8efd22b639dc53e81ea8997175c2658ecf1bda079c0168013053247a404080831dfe3c2c14e81f5087e3bec71f8e77049229f411851e98532016c2188ded03ce004c9168777046e0be47818f0505424ce2767c1b91df137660e2872900b637b41498eff0e4a003440982971dfa17c4a1d4db1838a016c6f68d0f0e4a1ca43df874f027e)))) (q (q (ReplayFast.packedGroup 6 0x3bf40078f09002e3bd40578ded02163c442ee91531e0a0a847cb8f00821700940898efd002e3bd405780f9055e0aa47828eff038a0be495f40259bda005c77a8ecf02263bf40078f09029e3c1401282a1055e3c043f08f10804b129c08581c1004a3c42085c0171dea044c77e81411e060bd40a78f05001e3c242568f0d00b602bc009922d0e5205fc085813b049604f2085c1131dfa042c77b80171dea016c05780311272088477f81e923162cc477d941b04c60dec8f68f0082ff08ac1df80750e31050600b8ef5094e02bc07c8140829f005c77a84a702263bf405780f905f205060a08f1103821c4a0a0c141002e3bd405780f90e2600960078f0902263bf42ee864301563c3c0858ef7004a00ac00980810106233477f8f0b088214a406c95b70c4654ea0a0c1131dfa02ac787810b1dee003c784801301ae050404080831dfe3c2c15485291e22163c31185dd2a7623320a0c01702823bd2089c14f002e3bd408982ab1e0a07148d0414f81563c3c08982a51dfe0204057829f1e021ec400b8ef500b60aac78281c50e8e1f540bf88130eca035c07c803100263be41bf814f038a129c967858682ff042c77b800f1e12145c294942d1e15044e0858ef7022600cc00f8025005600c46f0823d047e17ac9da40ab806202ac77e817f05564654122431da8e6491a122c0ab1dfa05fc15580171dea071c0078f090962042c77b8113022202bc07c80311bc24bec3ac87c91bda48ec040808300223bfc78583c90bae0914311831d0d4505fe782800f1e1203e400b8ef502fe4bec3ac87c90ea602ac77e81c70962016c0578ded24760a4c93b417f81563bf417a80171dea071c0188241234208f2055c5631e02003c78485771e22177426a80171dea071c25880af002605fc055902f22a60bd42fe44d5801e3c2400b8ef501f20a741508eff1e0a0be426a92fa82ff37b40bf4577802e3bd40e3800f1e1212c405780f91bda15da2b1c0171dea071c0078f09096202bc07c87b10ac63c442bbc1c10f85158e00787e11e11070604080831dfe1884785417f802e3bd405781c7001e3c2425880f90f85042e085817e827b059c73b410b827a3c440858efd002e3bd40df807f001e3c2405780f91bda10b478195590e263c3c17a82f91cda3c120bfcf010f62005c77a81bf015e01fc02d85770e8e202c0858efd02fe0be478282f5038204f4788801325e63c3c1bc800f1e12005c77a84b1037e1bc42b185971df115de00b8ef502163bf40bf82f91e0a0bd478081c1027a3c440078f09002610e49798f0e82ff3c043d8857702fd07063d8813d1e22042c77e80171dea003c78482af1e0a0be4216817e827b042c77e800f1e1217ec09e810b1dfa005c77a82a11e0a0be46f681c0827b37b409e45fd9caa3c1209ec00f1e12042c77e813d0bf71f84780413d802e3bd40858efd03823c0c17c8f05027a004c99c41c1801e0704784413d801e3c2421d80171dea06fc03f80af01f20bd46f68712821700c409e810b0f622374780410b827a15dc018810b02fd15de0079298827b00c409e82ab09af380c11e433b8dfe56da09ecded1e0a17ac2f8813d001e3c2478881c1887605fe00b8ef500fe06fc0a0c0f9015e1c4a09ec00f1e123c4421d80171dea06fc03f805b015e03e4019803105ea070478087b1047a5b6c39f80d71dfe1d7419d817f0a2e3ba2007c0171dea3b3c00b8ef5027a17ec77e8f0305f23c142bb8e7709ae05042eb82f5015e004c2fe800f02774ce4780400f802e3bd42bb8e770282175c05780f900661ec4125800f088e1de48ba928d0275003e05787b109ae05042eb85771cee092c49c8eff002e3bd409e82f91e0a0bd42ff8791001e01fc1bd8dfa8bff19d4788400f8f621e44163800f1dc21e4a2fec2a1054e3c0477f87b1049624e22fdc5f7028115de00b8033003e05ec8ac80c507a645e42418df709b915962178f0e89af050421885ef1e21070e339867526123c420a0c03307aa005c77a80af01f210a4222843f1e1e3c2c0e380831bda1f0c01984a707ad04f609e84451e1e005c77a8429038e37b407c80af087e3c2c0418712827b00cc1ea85d707a602bc6f684d71e1e1304786817b1cee070c09e83ef1e021d5c8ba814123e21cac77e806f000a08da0e1c03307a604f48ba872b0385135e6f6803307aa175c1e98483094e005c77a80af01f237840e3842f247601fc8178ef71dfa04442fd41c38f62387a0a0c03102820a7c0e1433980e20014117413d802e3bd407c84a70279050600b8ef500b602bc07c803306720a7c150829d1dfa3c1477f81c5010205046f6922c89ab47fc75d4339802e3bd405780f90066009401580131bc2036406d8ef903721c4c03f8ef70222044c8b941c388623c442ff823e83830a7c018919482831d4c3bb814125de3aea0a7d23b02170bd41204017815e03e40198de1021604340878ef700fe005c0e0814f1e220a8c15782a9055a3c047828eff1dfa1ec419d805d03860ce4784921d1e1e15dc7859477086a482a19cc017029e3c441518f01055a3bf419c810b1dee0abc78282a91dfe0cec0f687b1015e3c0c0ad8e771b9e01d4392878304b50ce61258dc68387053c788810f021a469a0a7c1c1002e042c77b807f021e04340578de1029e3c0414f81c3067213548b88f0889ab3bf402e843b1bda) (q (ReplayFast.packedGroup 6 0x3640318ef51d9e219c0bf40af80e23bf40bd8e770286092c145842d07ca1c3478883bb038607b40578f05055e07047678ef5268a021c0458ef71e160e5409d87870fa6096c0bc83f8838301c477e8081085a05ec73b83e502860a2c12587b102ff01648f540af80e23bf40f68081085a05ec73b83e502860a2c12587b100b247ac0bd8e7707ca050c0388efd0516092c3d88e23038a132a038c1430f6205ec73b817f050e0ab41528f111dfe10c433a81c11e120f940388efb105a02bc2eb864c815f05ec73b81430f6205fc14382ad1e220a9477f81c11e120f940388efb056210c40408f03015e1b943098cf50c2907060bf82ad1e22050c3d8817b1cee17dc783916906be3c2a038c03f049a01c4392878327e505fe0a1817b1cee05fc784842d0382175c2f88f11051e19d40f48213049a3bec416864c842705ec73b81fd067107a60bd8e770e4a1efc6ee41c182fe3c240a182b102f639dc00994311df600fc12683390e5a1e5c708823f038251e20bfc5f702fe17dc009844728f1050e0bd8e771e0210840a18efd0bee053a0a1cf010842019c0098221028610c42158f111e160a8c04580d882870e7411081431dfe0a44040817b1cee3c0c6f68f010842019c1098059002648b43bb8ebb05ea07a478882a324fe21cc06c41e99e02084c0a18eff052237b40bd8e7700b20e74040922d0eee3aec3a287890e8e1ecc0f681e90542194c12d835b1e090e760a18eff03da3c0c7808213016e259c150838324fe0b7416b8f110ce6098c3c5422182863bfc0f6829102f639dc7818ded1e021084109805901ae10a422284471e1e3c440f48a7d038e3bd20f4c0810e8e1d143d987890c9a183c339826305b5050e0bd8e7702863c0c1248efb1bda3c04210806700b2004c9598467073a111421f84470ce60e0c7838f0f1e163c4477c8f0507d6020c14c81bb1cc9050e6f68f010842019c10980131e06134495981430852111421f84471df63c3c7858f1103d2020ca56829923e2135c11044d19e0637b4780842100ce084c0bd8e7700b2004c77f8081052242743bb91f109aa134406c8429088a1d1478784d794fa525477a44d18116134444a44d59dfe02046f6817b1cee016415182a11e223c144b3897c89a317a42f7862c82873c04210806702f639dc00992b308ce10fc3398f071e1601041f5814289970bd46ef8ef488cf0a7493644219e1205ec73b842d1bda084c6e1439d853a52ea19cc3e500e5095e1f58257072601cc39287b507ed084e6f6821324fe3c4419c8efd0bba3c242eb91691e1605ec73b8f0706bf10dc02083eb04ae0e4ca548a950b8a4c12109c3391dfa175c10986730cf60b3478882990bba3c246f68013086205ec73b8059073a45a42228f0b1e1e020c7078f050de607243a387b30c9d084e19c8efd0bae084c94b82db1e220a742ee8f090c2245a4989421386723bf416482630bae05ec73b86150c2217142108f090bba0f941af8f1104263bec1388e0f29b616242219312842709240f4803f00e6084c3b8872c8843175c308801322d20e741e484471e210f2632193a4873b019c06c802f07a90ce62eb817b029e39da18ed1d3047d0c467338ef4861f45649ed8de286130a3c916417b861e3c440bd8f090e2225620bdc17b1e0238746828ef51df237b46fc8011885a06e41f184ad06120044b05430f82f63c0470e8ded1df2341477a81b900b610c433a830f1e1237dc7868d0d095a393a184c3e306110c3e218864302f63c0470e8ded1df2341477a81b91e060c3c77e83110102020c03f8eff1e163bdc8b59169094e175c81791531e0a134417a831c8623119c6f684311a0a3bd402d817b1e02387477c81b90e8e202c3218f03061e3bf433a85970e2a10341888f0b22d6233c270431182f63c046828ef51df21cf452f430f9bc217dc72493db1e86132c1ce83d91d4609020bdce47061e3c440bd8f02861f3be40098919061e3c2438d8f0a82f73c1c07a8ef91c8e45640b383c900463c342cc83e906723c240bd8e490b4a0c4219ccf0d07d2129c2188ded1df2341477a81b907761c6c1c884210672136a1e4cf071a0a3bd40b38f0d079212b42558f0908cf05ec78743c99e1a0fa477c8599086237b46828ef5037234a42d2817b1e121c6c1c8842106733c2c2208466862329dc7268efc861f110c1518e3e861306e42568420848b10b41ee92c883873c2477e82451df6070c788870d0f5e39da122c28b00be37b421480c5001e004c3f08f11088611247858f0f01060e5470d8e6b0e8a204c91691f10e4a48a41e08e0b05ea0ce403c8e7683870a2c2218f0b08923c3c70d80831bda10a470c8e77007e39ac94a41c19e22110c78584491e1e020c02f8ded085207cc0fd8efb1dfe0a2473587450f124fca0bfc4cb0621053e09e904682834d7c787413d9e060bd418783091dea36c4782413b84961ec494d41139e0e01041f7824b0386050c085d1691e1503e677a81c51be502be78683e724263cc4782830f1dea12b40e2960a815717bc4ac860d073a18c42ea4025853e135a00bc6350509003e0078f09085a3be40558f11038237b401280171dea02bc07c8a58815702ac787810b1bda00940078f09002e3bd405780f90056004c0898f011df206e490f8e771c7e110478580830f85044e0078f0902263b8a085c0250226) (ReplayFast.packedGroup 6 0x506099837310921f9c09b813518ee326c62a961b0382319a09bc6cf0392320a09ac6ab2a5a04ec09981910d561eac3f3817929820504174835b03ce13ac23591b728aa216c8f0883f108e04dc09a85570b5e1e8417e8299068248049dd83b3023e1d243c1875b04b205f419e41e782820726367817b86822e920a0c6cf02f2530464187e702822b4c3f3814f100204cc2358c8f18ce155c28d83f310a505063678c83029e05046334179869a04f209dc6d1027605e20a7c4eb2b0d04ee368817b185204cc1b9884910021f9c3678c210386305c2759587182218d436886cf1842305c235813b029e214a0e1c63526b105ee0bd863f26b205ec31f86d1180e1b3c099837310921f9c610868f182e586c8a48c108383152431f817f8d1e1bba0bdc6d102f32b041a68b32829f30941f99532828318cc09dc6cf0d921a64b6993a9030604ea09ec343169504eeb8a858c82671b245e286c92d0903e60ea858c8167100c99e40b1820a5ae2039c0eb061101c621780e3082214640be87630ec21f5439b83f5000e024a033c1cd03550096076934680270ff4007c63326f9001600782f501663bf40398ef5000a019c03891e51df64954908400f82f6019c07b80b31dfa00140398ef500ce04cc782800f1dfe495477d81f30049003e0998f0501663bf405880731dea05ec73b806701b6003c00981fb01f23bdc9438039007e3bec13882188267019c0598efd016201cc77a817b1cee001405c80b501b60a6c6838f1100da1c946ec892881f3508c8c591db0a7a33aa059cf0300e63bd40bd8e7700ce036c0598efb007e001414b8f0505163c041c180b1001e004c07c82f5250e3bdca11810ba962476a07cc3350dca05aa059c005052e3c141458f0107060a4477f829901663c42058c00502f639dc0588efd05160a6414b829104923c047888f051dfe3bec7818383016719ec13882d88163001405c817b1cee02c4782813d029d02c600280b901610016002842d01663c22002c13b000a3bf4058ce0300e63bd403380db018605ec73b823d048617dc77c8f090266487a002c0f900e63bd403380db02f639dc0858f0101620dec002872b0e5a1dac3cb8ef9058206e41a88cb0800b03e403380db02f639dc036814100020012058c0f9027602c4002814180e63b3c77a400582163c0407c80731dea019c06d80c502f639dc02c8813245a48546a787250eee0014253807504620efc2eb83d91e1102c60398ef500ce036c0bd8e77010201fc0588eff1dee223c3bd410b81f204ec0398ef500ce036c0bd8e771df206e43bd8f0305ea0e0c085808100fe37f2085c0731dea019c77c81b901b605ec73b805903fa485207cc13b00e63bd403380db02f639dc02c824b1e023c0c1c18ef90372042c40980f8821701cc77a8ef90372020403f8e01021504ee0398ef500ce036c0bd8e7700b23c140e281411dfa0be409d414182823c140a7c17b1cee019c0398ef5038a036c02c96db1dfe0a4c3948d0e8287030c11e414185ea01cc77a8f05038a019c06d817b1cee016409dd26f0217019c0398ef501b605ec73b800d027245d4783872b26e901ce039814d00e201cc0bd8e7702763bf40a786cf021504ee0338ef900e604ec78484d31e1e06f421784c71e1a16640bd8e7707de169407c80db00b229dc6038927044e204a09dc0f90f7e019c77c8073094e036c0bd8e77001e0f94216942f2d623c4478586211dfe0a443a081bd099a0502085c0f90f7e019c0388073094e030c0bd8e771bc2053c2eb9499099e3c24737940a81f31c9403380db02f6387c73b4073801e004c0a9807306163c12039c0671df201cc784800f0026054c71580db02f639dc02c81bb01f23bf408585dd1e223c1c71993751e161ca431087ac82270cc48af410b80ce036c0bd8dc31ced03e600780131c0e054a039ce2d001e004c0a98067018a05ec6f080731e2205cc18983071c4d02be27784f519b101ce039807180e23c02039c17b1cee3c341f7800f0026054c03380db018a02fc05e8de11df205cc2cc8313060e38d4b1593550e4a079c01b803900dd01c60bd8067056203da033c0af1e12042c03384451cd63c3a033c0af1e1205ec73b814300e23bf4125810b01f23bd40e28f05002606fc77b808700ce071c78793291e2219d4a018eff02260a2c3d880730e4a1cb49078797213a0b0c70485d704c63bec8ef83da81f3044c07c80af1e12050c0388efd051605ec73b824b001e004c0a982f500e61c94907822f046a00142eb938d1e16095c783407382f639dc0a180711dfa092c039411382f639dc0a180711dfa092c00980af1e12019c0bc8f0528063bfc08985d7213a483c392807380e63c1a089c1791e0a042c0578f0902f639dc0a180711dfa04ec77a81c71e1e13040898f0c827703e40578f0900e23bf40a187b102f639dc26384d31e1a3c3c1f7859322d204ec78587dd2826117a0bcc10b015e3c240e281c90621042e07c80af1e12050c0388efd051605ec73b824b0f623c1c02083eb252a227c04185d7021501ce02083eb00e503e62178f0f028601c477e828b0f6205ec73b824b02f203e478280af1e12019c218842b1e223c2c045932882f302bc784800f002638ac0a984d30ac902be1dd814300e23bf4145817b1cee092c3d880130e1a070c1f2842d1e2202bc77f80890552))) (q (ReplayFast.packedGroup 6 0x180a102c25f0b8608126a7c50302f134de6768c5e9a4f13d48d44d1f8cc64df2687cb21006e170ca384d0d8886102a684c375054255fa4f4c9fd09ee27a2683c23f28760a7c13e4d058066008c0974cffaab6253a67ac66726f927765aa89cb023631fa4d9d2c7134f26cc4d389dc99b33aac0ad8fe6934f0d6c4d34cc588ee4f4a59ecb3d16a932c616e827c987f30fc5a649b386ae0d544d946798d3e19e2656cc6109ea319a637c34f139d30fe19f8b62845303ec1144c35839a52da5f5c4c326da4f425f4cbe917d5271ea6e8341069e271a618c5812819308e08692528adb15b42994c1786b646c2603c341190926f64de8bfd968e0d144ca49bd869e0d044de4bd9868231ba56dc50522d60f4c06b95e10d3e1a6c35086a915b52cc635986ad18452b6e31286352dde18b2560c45908aa354a54dc125025600da445c1b711151d062dd8740952b13a4a8c4a83836e471a1edc04107b5217621c885c802303b40084a7d81da343253cc1b9196129de040970e94eb10c49624a738c5e541248ec4331239299620791f890ab1a4442a43fd885a37a218dc31b07f9297e07a8e0494b3098c5fe49f981ba5b824d8c2d12da925f6282970892cf12a4a5749398c5e5a9246cc6d711b124ce31d8d6a92631b2cb9e492b8c5e5c0a0c7c1cb031d24a60309690924f0bb4a0849218c5e466a48cc6c329d90d76075835c91c718bcb1348d98d5a366a467c6d32cf122a629e8c3e91430bacaea489f9a4e34dc2a98d30888f18943158447265d225610d821f03ea518a0f6c52903d9223e02a91b49117037ca45487b837e5bca21ac435081e165c4ad965910b1219e34c8ee690cb21941f18c3090cb238c49548558d2e1a7c185484d8556090a25bc5ab09d612da41fc3b109ea4ef241bc51b07e60bfa416d5110dbd203631d93588f4b1e9417e46bf8d7e0efc2d5822b0bc51fd61c587e1856220da3eac35b2a6d1ef635e969e8f67461491247b18666531a3d7c57d26a11de631d82d1043a35aa25bc77922fd11d623586b109ea1b744548849108e1f9c3f7920122fe12dc23a80490372047c076874d24691eb629d95d88f571f241224239847208122f2c6bf077e17923c9c6c12ca91e46287939a8a3b11b48d4851d022e58623c5c4f706511e2636193c88f0f16acb1b47838a12136a3bdc3b12b0e1de6a9e85c8896b1adc23584b50fea21923b8c5410b4d1d8e27b93be8ec315acad1475f8d9e137a3abc1bd0376216a3a4c74701b215fc7cc47478afa4cea2bdccff080e03642bd84e28e8b082c1068bc88e83198c9be862d0c6a451a39ec10d05dd1cb63158625055219c238dc5670b491c669c58ea88e2316ccae4470da55e4d5237ecaa306822b22336c32f0cd919e6192832705560c72336c3650711194e2d582308b372004406819f0b35193e3188c348c9b0d0456d4623904a58da300c341159917fe1dd84de8bcf011c1da87bd0125149e198943e843b086c10f863b25010196972930e8037112415786ff0c0207540d78623003601940438bd92c9d019603286a50dd2006c2ff86010c4606cc15786ff035e11242f3821d12a64c9c29392468bcf1bfc0ea82af089256dc294932706f2149e196838d2836251210ec10513f1019615781d50dfe01941bc40cd8682299205fc34114c5019630086790dfe18040d781b3020a540c2948e85003617fc043930926d217bc2f382eb024e57b2031d66f17a900a662d834116f5006e15781d50dfe188c1a98449043a006c2c683790da652f4272864312664784498401b8c02188c0d9801b261219ec944401b855e075437f862300ca018c2f6801b0d2a5a8c1bc401b8c46180405f86ef0c6a006c46c402788d61ac48e8401b8c0206bc0d980290036009c0828087019a1bfc0ea82af0a4e179c1818378843b02fc300854d25fe087431a9297233e0e32311c2af0dfe342230fc42d243d183e0dc81dc8c0314f42a18ebe8bff1bfc0ea9329010e06bca21853d248917f60dc92728bf75a1cb8b939c8b1317c4b6845778d9215cc33687008adb061c0c681cf0a591346789901a899b13342688a8284cf0234133826c8acb4d541e9456396ee135e5b684d587622dba268ca75099a0ea453c44cd94e629d2265c65722cd108696c870487fb0744a0243f986aa0d6c66243db87da5abc91e94e4873b4a4c8fb92f486bf10d4a04433d8212552219cc63b114d0c4e082818886230144053430ba6aa0f5a184cbe317ed0c1e4d88ba4858715b427142c18c662482152c04701be0654a03817c852318ec656425b902e1e6ca3685ca84b31514aec42578cae1c0a11ec65b263d08c61d885c8845f1a0c24a42278c820a12110c3652685084e2a78d9c83fb3684b1e8daa83db073cb1941e98d321a8419241e79b0e189a0e4c2d1070d07067788ef30de63b720bdc4c1088a03e20bcc4772e35050631f85d4827705ec6414137993e04d622a8c66826704cc34c92e2826704d40a096430d3204cc09d8137039205e40e0814106e62a6c423913b10921f9c62a8c772c364ec463341798d9e1b2428b858502f1072636786c31a3505e61b988470fde17d436786c30d5614540bc41c1828256ea0bcc4730aae216c25b82f921810506099837310921f9c09b8135027605041ad8f2f0aae05e41a08bbc82f31a3c31f86ef0a7a5c446ba961b1a61) (q (ReplayFast.packedGroup 6 0x10b403e81f120ba3eec0dc8dee816b013c8ac80c32862175c9749371016a04ec09f8fdf1e2e3ffc0b18f83033a3fec5159387048904fe0279159018650c40f980b50276175c9b8821f0b8a04fc790902103e3105402383dd072209143db83b6827f02d421d804f22b2030ca1881f3027e087c302816702764ba433a81f1070a09dc1ee900484ef33041a38b7a83e301840279159018650c405e81f30286087c2e986050c0e025405a813b00be17ac36880db018a4dc46e683152e4638747168469226a14542c891632b9e13446b38d151a9a355449e87151aa21ac41ee925f0ab23e3209fc13b009e4564061943103e6050c03490290cea04fc0b09008827f07cc10f816d0c0a484c1968cd9203a0f74660413b809e456406194310bd607cc0a186d1018a030405e92e91b9a0184b7e815b02ba0c64b6f814d21e6087c70e86051c12435c88685a50cea330467e83dd284d02d66fc80b52046059c80340b5a5d24dc4b7e815502b605748798fd51ef6445483f819d03e1025602781f302860bd49749371012a3b0413180b502760a54b7e815d222a0a34873413b82760a3c7be912b21064e140b18fd68277439c82f8f5f02c6382a05ad2e9012a39940279159018650c403080bd03e6050c2f58ec104ee1b4406280c11b9a139409f8131129e4b543038625016a02e459084091c12169409d829b051e437a09dc13b225904fe0279159018650c40f9945b027d0a56812828f1ff904fe27292e9012a39940279159018650c403080bd03e6050c2f58ec104ee1b4406280c11b9a189405a80b90632409414d90108173139470e86a31c5a399a05ac1f3009e050c8ac80c328621b446e696fd24260c541cf816c812b3b0405a804f22b2030ca1881f30286175c17a8095017204fc14a908502c63e9c07d907d071e04e214ad371009e45640f9814304c6030ca1885d7052a05840b1910c852b0bd414a938510823de41c7c7ab0eb10a560028fd31ac6091205cc095009e4564061943103e6050c05a85d705ea02e425683e31c0102e61478095009e4564061943103e6050c14a827704c617ac36882f525d24dc46e680b9062a1f241c78e2a8f93013c8ac80bd03e60184061943102860a542f586d11b9a5c8c89a83151c5a387413b80c526e2087c303851522c6573c31240b9851e0a6c7ad905b21c24e140b18fb8812b098c05a92e9012a0a6c14780b90f925bf40ae90e08f93013c8ac80c32862018405e81f3028617ac36892e926e237347ff8ff91fbe3c5c0b183152e46087c7c18e2d226a181c021819d0a2a16449b240b9812a0a3c14d804f22b2030ca1881f302860a5413b82630bd61b449748dcd09ca02e47fc9213062a05b41c7c39f0c4902e6147829b016a4ba49b896fd02aa3d6c82d8fb90b32010c0ce9364812b4ba404a900102b6436a04ac26301720a3473680952dfa056c87b40958f92013c8ac80c3286202f40f981430bd61b442eb80db26e23734790901707c6484c18a816d1bba0e7c1c7902709a2386404a90209cdb05740b3900c8f9340a4b7e911a852b098c02781f302860bd497493711cde0a543e48e6d02b6057488642959ce60a5414790551ea6432c9c281631f6539ce7398289219e3d5c82b8163270a3ed2739d0eb1ec6418c0b193851f8139b697487c91cd939be0279159018650c40f981430bae4ba409f87c91cd639b67fa8289200139ae272804f22b2030ca1885eb03e6050c36880c5018202f46e680612dfa0c640a6821f1c3a1a8c3038e679c1244d42d28d1a8f934ba414d8295051e3fccb7e90c6827f02e405a82f5095a04fc3ac87c907c60f1a732ce6521d20a548644e6585120a3c866485d838e12c4955885c873f022c351839f1bb9149629284412b9d395689084151ef9393e83e84151e8d393604391411c3a0c4a724c43100b601fc0df80ff1ba61c4c076905e9413286c5048557140537d66fe8df50ca1391e0dc937a9c6b10ec1e3465188620a3c33a8650929f1b4c26f894f0d4238b209dc4ab0b2604ea598c6b1166138ce89a84a29c4f0e447134e2d9d4659c2715cf6120c24e147df4e059c0a12c425591149c0b445c256911899b3381466c4e2780be10ec9154e239536128270fc033285138763518485890e121401b4e1ba21a19d486b44d19e26134420a8f1c9c331cd439d92290fc60f0c22f90230b323f92708c13103723fa40e3903a9c1f06e409c4e0ba70a3ef2704c7030b1d381e1bf921a9c0b0dfc8094dfb9bf604e2701c4eb09ea2a32700c43b260204fa6fec4310cea11926fdc4ad260137e61318ec09bef013c10f4df38b6a33d43964ded9d5217523e5c5ab0fd6173640d87cb104e17341f882490bc537ae19886c71f1d08be3f3822e98df562c1a38c6e93430d141a089a09bd33a5474e81b91d25379631a85c304be189a187ce490bee00d418780c3047d378e1fe8d63a70e4d726a5c07f251d26ce6898d4b075a358a4d3c9b3134e272a6d9cbc50aae2e926c8cd911b6537862a8854f1a5d33fe67f91649bbf13dc27a8af48287050c8ac4ddd80c20134b924dd9869e0d349204981869e26026e9c4311ce5373e590966c9b6336c40d54dc7835606cc29e95029b8745dc43d4db1a962063a6d5c081051248b26cec91d256a5ac26cdc4a9095640426bac5ab0f3935ae201800e8cdf0dac3374d538aca) (ReplayFast.packedGroup 6 0x6fc707431b803251d47aa81d50cba1b2431785bb125640c4b8a84e1280659fc169867e837f0e840df86570996184c36485bb28ea24ac7aa96c709c20d9c01a95be837f186472486191c320e8432b8b1b076211b465b85d70d9216eca3a892b1eaa40c42a696c707e6138430681d5054e146c019953b2e46476c1b78803063639c47098e691c420bd43f4843b01fe06fc6fd925e996f2c6c1d883a10cae32f46618cbf0d5e12dc65b883f244e32ea65ec33f0c312c6e65e86198742315c6278c5318ba0ec4a4b8c4f0cae132c30c961517b9246600c838906d25a3c1c6462d81de481a1d0c3a10d261a6434e86a10c2e183430897190cc6347c3a08e270c5a2c6c31a918b26aa5aec22289189ccf00c4b184e65ab7254aa30ccc4f247e13ac9138c508c1b1a64ae7852526750e861d086ed0c1a18442dd8d1f09c23952306c3a10dd61bb430686c90b76198c68f870309c25c8a1d0c61909c2185cafe840b0742184472ac6a50d821a8c33195732e42468a727cc5718ba2f7462a86b3107d39361a08b6e8c331864316861095bf0d0c19f8ade8c5b16ec331862c9c3b38746264e49867e32e2715ce19189d380665e8c568c33380471586a5234618643774aef86862bba715ce010c1a389e3648e7a9c3b0cfc6594e19867e32d265ec33f1979383e6268e0b86822db2702c34116ed38061538e010dd218d48a896ee9c034bfc37786910c4a198c3064df9823637b40024df5a912128a6eec019090a5b0c01b4dd380324b922cfc56b0b3d373629d92a29b671704b634d638a76100c31993a90a62452c24381869aab14dc2b584e50b3d35462bc84dc9a77198ca394d158c7a458a66cc4b11bc52c6e2dd86350c5a451cab94b119d72177476f45fd807e17f2583c391076929f62a693d69427103c28d4a07a096165c84a4a019d4a165c76a48df8456237a28ec5510a39253e31a8626927b08ac85c41e58a86077e3539398815b079405681de925b195cacc49178a6e4f2a420c0ff1081217628b840a9083145c0be48098c7e4d623e4c56723851f1e70290148f57028c11347858c7e41123acc7eb0b563e2a328c5bb0bf7198ca9d45cd85821a749d44563849a3af22acce0520251346312862b05525bba230c461189a115c62d446188a6116463643c7a11a1b94847439f8b5617321c7c36d2e2d0c162fd968726cd0a565838b1109d62c2213bc4f5154d099628485a484472c6c111413f827e3cca0f8ca071402155c509419992ea1dcc2a092dc8287158c5cc83a9171104fe0cc819d03263c8a09cd5f71b662ec205dc0e301de3d6205cc017228d02d621f971322d502561328f4880c31c041bc4011861e013c8ac8011018617c4a18401183e6013c0a19159018650c436885d701b6031406080bd25d24dc46e680610bd6025405a84e51cd6253c05c805f07c610b400880bb02723fec7f18f190cea166403e8a7d1bea07ac3ec86f1203e38bc2c7900f062a387209cc3e3048a04fc9148f171e2a1f742cc8dfc81773c8409f9020802310b41f182f5002212b442e83c724521f7405d845f0272393a05dc4e51b9a07cc2c880bb1e8a04fca1341399bfa117c82e84151e7102ee27285870b1a4f3470e8d1b060a457a05cc04f22b207cc0a180b51cd64dc4974809505ea036c05c8f1b1e823df47af8f7500b606e42cc843107d237f43ee87d90ea6204c0068e0e817302d473592e9012a02ec80c83e9082a3f9481280b900fa166409c86751ba624b448b813b8c7219fa09ccffd21c6055420a83a71f7902e605d804f03e64ba48ac80c32862087c30386050ba602e40dd81390cea3ff4b7e90de817302d40279159018650c403080bd03e6050c2f586d1018a03046e68fe52dfa0c6405c4139817602d49b88599037604e480c96fd221d04e61f484151a2a458c69d40bb80fa02d4272804f03e6050c9749159018650c436880610bd6025417a80db1b9a016c09881392106417c83b84310cea0fa420a804708c202ec72487db038a40dc39990710126484c18a9723032239340b64139809e4dc40f9814322b2025417a80db027604e47eb8161220d04e69b8804f22b2036c0f9814305ea0254974813b016a16640dc805b00fa10c440987310fb204e47e78fbd07d237f209cc1611d82098c9ae90f8816b04e405a816102c6440a05ac13926e202d47bd81671ed102d609c80b5012a013c8ac80c3286207cc0a185eb0da20bd406d8dcd00fa07c47d1908301f610c438981bf038a071c81b90710f0a42020f8c139016a016c027937103e6050c8ac809505ea036c0dc813b1fae3f3c2188415008e37e490b413b837201f407d96a90e2610c472a4139816a02540279159018650c40f981430bae0bd406d92e926e204ec0f8827707ba091442e87c50f8e45d4404813902c2058c7b641398bae0bd410f80050c0e181407d884102723d1c0e286750ca2216c6a3427783e24dc47bb81671ecd07c60f9804f0286456406d80c32862175c04a80b5085a17ac36882f51b9a01f409f81f102c6059c13b8fa101f61c4c0df81c5038e40d4837878520f509de21681b90e2603ec7e141f1885a0bd483c81b90e2603ec7e8816121f904fe12281f10f82171439992d304c64d7209dc04f0276058c87590611ec243940dc807d07ba389a09dc2f5043e171409d80051e723d741c788408277)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2872521ca29148535e606080c50b1535ae06096249a6f1aa423c86a2950f1aa43d68cc0950b2a142778a869a530dac06c4a71949e0d1c5384d13aaae168a676c1151af133161a08c9a9953519c224916698bf154c23a4c0d8ace56a25eec34119512dde17696688ad315a4a344b2d86960d3c5b14ad786c60362240c48112bd29f622b8d1290b71e84b03459b833612ea280c5011989066e2cd927d068a166c0cd465d871a0e244bc81d528d1166e2cd865d0a8e1aa49e5465d94fa58842cd94970a362cb432e835b23c2190c1a183412b322a8a32ec59b292e29f428d8b2d236e211c89d80cf18ae313c62a8bdd06a6216c42596810a9a3144629853d27a2060c92389790b9231349a9865c94fb1684a4b859b0a362cb45bb835b1c0a2b5c2728a7c95af1acc56b854d290a39341a08e0f16d92dde0678b7706a62f769cb865c96ef303442d854d28d12cb60679268936f102431247d5913e15442ab8d288e2f028c2a481ae8b3755bc2cd8547196e1aa497b459b8976033c65b87170b360d045bf8b6f16ee2dec59686ad06b62f7470787d523c226dc5b68b790c8635ac5b94bdd89ca29f4a4e49b788da1ab4707885b23a22db42a8811701464de45ba4717996e033c62b8c4f17ba2d0462f86b9069e0b8c1b989b71092211c38b8c5319da1394275923f18a2159c9eb4ced9c1e313461bc0a328a51c5e400846d0e2e5af42e383b104b631340d8c11703613036272923f18be29f653e8f2e836315240d84bf18cca199c06c43f9981a2fc460683f9186d303669b835519da30321d0c3a126f939b69aa91728227195c317811304ad39ae360865704ae568c0ea86198c76195c469861895ef0d3457b4e698d9a519c19687af0afe1eccb85468389de1a0a72ac6cb0af21c1228dcb2d06822f72089c1130a35033e067956e9c9f1bb41424e498b020362719c0f715dd38b67168411081e3d9a716d0fb082a3daa715c89b15dd38862ba8704819f033c0948e210a8e06b4b82847908fa540c74287049c47540c1c54e218d325c124f2c36713c9296e53d8326947728ec52d4e1d81e60b726a9d2af0ac91e4634e86a11aa516862a387910252143c2d08e85035938662ba8e0b0715384e1a789e29c170b54705430592620c12705c7b315be59426e7c34f13bd006600c8e32890b00642424d55803238b26a1c0191c45343e00c8d0e911f00644474a9b80322a6a695c0191b9d111e00c84468af700642bd474980321d22032c01900c90cf600c833c8b7b00642de495f8032257a11ec01904790c1600c8304986700646194cc380325d2a660c0192769031e00c80c698bb006495e4c5b80323e62590c0192d1d2bbe00c968695bf00649ce4ac9803253c253dc0191641279600c967a939b00648c949398032593a48cc0192805231600c92b090a700649c447b38032464206cc01901b100de00c80368f5b006489a47938b82588a341c54f0f6516a62d489cd069e2d5a2d4c3470696263a0dfcb79069e2792067c0cf0b3606fa1d0d16b0c05033ea4b83a1019e167e00c853d0cae18bc46993cb0d1e1ebc12b9687096f0b5433f43a18742185c067853b0ad624e40df43a1837e3934341859f0c2e06fc06783a10af215f4702833322be139425b891b12322bba25bc54d076256e43f887931a56561c3f5881b046247042d494371a860eec3319573096e39523c9d5b90fe20ec42a686c10d4a115c4298d290fd6206c11891c10b5250dc69c86630776468cab99723096f14943a043a18c2e167c9a584b70b3e185c34186c1037e4f242728e0b07421eb469543a18762561c3f5881b0742470422b97191a711a0e2cf87930c2d167e0df86830b3d0e868e083a090a7561c3d6c4571a511a0e30b81bf019e1a0c19f8cb308ae32ea341c5370d4a4bdc56f459f867e330225bce05037f033c0df84b70f5a12dc0df949714b6033c6278c57189a2d04107859f18aa0ec452d85cf102a207441087ed2c8231442bc94670d062f723b0c68704611a0ead194750c861e1c62c459f8cae1d8225bc1bf189e315c0678c5b096e313429d8b410ad60d34564456b8c824bfa25bce13076215ac29b8a7b0b3e3144272917f0fd6206c8e0971918b106fe0df84b716820d3456488530d030d3c4db44b7819e315c0df8c5d189e31343408c4f076231742b5853728ea316425b945118a11a0662a923f0b930ec441f86810d0623142e441bf837e330c62d8c4f019e31346aa94670ad6384e22b8c549aab317462b8e4f17ba1acc6aa8e0fab724e82700c20f26ed1486168852090a73e4c08a85218c7251020d8c0a310a606c41f985209bf724ac3094db38b7659fa661d25d186d32f62a496c4996f24e432e4b1b8c665cba51dc341147529ee283935692730d0c1a08aa28cbb2b241a68b408b370d04ab6419b936e0d3c5a041978a9e066c8d491b30fca065cb24419b8336166ca0b43a1ae32350a067c0cf037e0d141a08343019e2a8c422898e837f2d041a6834f159221144db40cf837e0e8406786c10d4a195c31782572b46146cacc8112819f033c70e4619803220c4aa04113854e080c30696e8819f38ac0df83a11c020ec436086570636095cad181d50a360a9c1b786190cba044c067465d876247042e78a7b041e2de230ccc5318b24704089c81d0fda497c27281128a374cd46d98938837f) (ReplayFast.packedGroup 6 0x1c26130918b01a6035c3358e090e113e9ea8191db039e1c1a7d1c6270c5217042054fa18316073497844e38afe138a202c4051f3319a43124f97a6621c027a2c23d0c4d357e2428d5e936f3d140448dd3136e00da7c7c5230e013a9e4868ea69f1b16ac2f04f8b88921cb2639cc7309d613d464141138cae044c3804c038c66450a1aac3552ba6300a753cdd31a6d12ce2598ea69f130b0c06c4dbb8a924a8a5f9c545254524868b48f89006a24825efc5bb19ea5064315435786ae0d6c1ac8c3886af2f7c1ab8bf29a0356141f483e3221d0f2e1e5872c815302a40d940719fb6400c81f80ff00e102a605480c123b530be3508dba86ab328c6808355185d35fe06180c50ce124862e08920991b084c1fc4309861232325f1ce492c591e9635c86f70f4a2182184c30906b62f8c61e4d5f88120e8a670cd7f04fd05460a884f717c333849f5835706b22f82446c69f0d4245ac44683d69a7b357c69e4f8987aa529c8b480d704053cee79d8ea4924318bc49086248adb00cc29c84090ad93e0e2f886269efb100499e4f7988821c027bac04d22b5246e04580851c5a246a7a0d22309013b260428f409d7b03041bc4eb99d723af2762cec907de0fa47624ec9ae3a3b22584c0ed16113dae2d385a50ae2555a09fc13f11453d6e7b583eb1eb53dae76c83e5221d12062dd908b090200da7b1d169294e4e927b0c3eb07ca438a7aecdc7071534f66a38d1708ae34f277dc6551b6504fe09f82491df53d6e1ee8eda9eaf45aca0e93a49ea75b6c2c496a69d373d4c75b4e999d320fac74d4a7fa3c629fa7aac2a105b53a6e1ee8e9a9d730fbc1f48eb89ea70f948554eeda2d617bc9d24ee59dca0f747764f47855209827a2c6270c52022c6e94eb5a4a24ffc1c545638ac6532475a824b211d158e852856321110b1e14582c69d7b3af41f590bc858f039c12582c7251601b2758cf4527cd37862f98564913f3acc1ee8eb08fab1f5444f8de11a7d3d161f583e521753b1e01e803b00093a0673f83dd1d01380e76283dd1d8d224607281e2911b380c29a4213912222320fec21303f936ee34f83a29acf4734a0e95a2912f114c6b341fd9b2636ec2ab81fc842758f410981fc9123224444b4f4381ae48da7a0c08b083d3cee1f590669e730eb4b1494ee9c0748841d14979871a0e244bc82a11c053cd6ad786da9e6716f46604cdb819e2dfa5facccd0762336a0ebc1d717e9006600c969a9e5f0cfc5944f258a2a42ba791c16502ae354623f86cb1aa11d863b096bc9e4313ac70741ef83de35f400cc21700313c7627b8e0e8e37142438d41b1836246a278dc089010a0a0a78cd3711d6d27461a789d09e2f554c5af4f15a0562314b9680d89e273c4c27b84f117253c4e5b884eb16dd2cb65968b9309de2e5a65ac453196920de2a788369e23411cb68867e9e1f08ac5b24a23944629bc1068aa09e1b116457f4e49867e0d2456545838b063922717c09901b137f607695e69bbf0f5c1cd849c8bf3308c2fc44b78c7212da2e4c4f50b91368e0778dfc83c303b40f0461f81ca187a618c1cd031509962b8826498471b2c6184317862e308a449c47b112515ee23f857a84cf0ac41334b0f81d638ba012c1bd00492c2614b915283c306f40f049f793ee2c3a0cdc6d7033527de6d18ddf09f22c224fac9f709ea13bc4fa47918d321e42785c63b26b535ce1e7965a9a4b35cc69784eb1a493c2691c847f12bd35ce27884f71ae53c1e5ce834118f53c161a1834d16a139c69b3858115dd18063008aa706862d12300c34d0c012ac673895cd1561339e5d3834719cd337666e8b989e0739ccab48b669ce70cfca434cf999f20d1c5de4a9f9ce6310c1a08b6293170a84afa42df84f20b7a4bbca9f131625da780ca4509ea28fa4c5c343131525fe1a7897e965b13d42758ba493ab2f0427a8b9c93372cb44cd89d49dff41b479d906720d233647f04071a1e243d481f80711ec92d3e5a78b649dfb0d041a38c449cf70d041a38c42990b32442a78c8497f718ec73d89b095db2bb45fd4efb9f123c9479a902c9c331bfc70c4db7869a0d0c5a64d859b0a13d46db4ef9ab562e6a4b6cef912da0d344b74ef9869e0d4450e4c9786a22b7255ccc9727f12a7655c834306822a7255ccab9069a2ca277bccd706aa31c20e8c1d503a2136a557cee3169a0d0c5574dbf81860304062837913992aee6df8bdb06862aea195c32b14b2584c5504a9f86a20d1454f4ef59cf609fa56ccad91de52fb659c834117d93bce559834316a105e628281789dd315bca424ee7a4be2eda73bce7713c53b8e1a0834d15a928b6516834d148d3b860b283889dbf034caf44ecf8ae60362760d6a7262619a42054ebb813a108a755c10f06493a76029805503651e0e0a687828cc30dac330949e95b30d3456c468b8dba21243f3879b0d160bca74ac0d31c07030416d40cd819a292a542ce0315090e0635385b50701162e0ea858a83cf50ec0f34e9394da0d1c5224b5d96ba0cfc5a3423f847e361ca074c7398e613bc63b4ce5a8de2d72057c0af19ca13ac66d49f7ab0227da73dd595050129fe53f83869cef0d3c5ba4e218d9a0db47104e73867e0d1c5a64e71868e2ac2737c5370ddd393600f80a8863b07a418e4203840618a2287c50f218528867268341069a28826decdbd26da4ee2726ca370686)) (q (ReplayFast.packedGroup 6 0x24946a1944c93073fd41a789831fe9382e2e296e6937726fc59489ba934b26947fe4d27933e2edc5ce8bc109ea349ca2581932785336e32a9598992f11e45b0c2c12752190c5b049898b8a26224ffc55313fd2ca61d68c9693132ca44c490449653262450e485b86a6216a4c4c989069e41c44c49057040e0d145948cdb0756173c40d884f0db61b7c3598e0a9653415c1038b290db6212440b85cf07624192594c6b31651419683294cc9313415c1038989134a1acc836498993121acc82b820720db41b436d5071a0ae081c1b9906d9092205c2e783ab0335419641f821aa0571a74815506384562f1a82fc657244d41763588f2089330ec424c46198d9a388430c505b8b76330282bc11d2935322e31790312db6322a82ac62f01a60a9c7a25049941a0d3c5de5037978a2e842e48b90a0130eac6904bfd97fa1ac4a478f130db22124a3294cc98e731cc1c6492f875a24ba4cad52709524aea3e4d36122d21f221a8caa906a226527e0d123027937ce2d58fc08adb11e42b645bf8c6237ca11cc5bf04712c6e2dd8b1a880b17042024bf38d522fca7bec5c11ef9330e05e8cc29dc314dc2d341eb81da07aa5fdc2d117f5377681b8ddc9be7035c6f942a5836e0a924b9c973035d3616a41827b2cc128968048b8492e706cc08295028b3f1a6486e45758aea51a218dd3dd1dc24de208ec6d70c9e185c327811d12e61b5c2cf831b0c2525ce4b98a24998b190c652d14f0e05270e4e194b498ff0d949cb4bbb8f663fea534c34512dd25ce08e86572b3225da3d9c34f12e513563d9867e823b36146528bbb023a135466281c30d0b580c1a08ca30b9231fa08ecca51b0a2eec26a883f198a20d41a08c7114d231fc1078e6509d604743424cc59b0a2eec4e5c34f0682272a652cd851776193c5ee4c69998a32941a08c68994b115c6524f89a88615a47c44e5986823192126cddb1cb209347204761902e1d82822c341202f0d3c4dc49c386820d3c4e14ef98d66307a5ddcd8509aa193c5e68b911df2405c5e285c9174236548d68175175e4e4c5dd833908ae2f5a80bcef91b0a193c5c88bcd0b422e841d8900d10593be66c28ebd93460d145aa4db781863af41c54d85944a1354586c2d10c760e2c1a9950a95475674492483f8d5220fa512c64f2dcd28764c88345168525b6168920c907f18d49ea44d589aa2ae23b1c34d06822b7226ac4d50c9e25dc2a386a927965b9a26ac37310922a8c32784d5069a28941a683731092205c1a0820f0b9e2b341d88aca89ab0dcc42488170d5a1d8c26a896d147a20fc51f496d86e621241a188171e562d141d8901689ab1d8c1b9884909aa25b23b1c3731092205c5528aa70ec62872551c64f2372193c6db4a2d88a6066a513c20f1565135610684d4907f20fc1d882230b9d25b61b9884912da28b4512834d147e28f480695b8944b205c5128a1d144e1d861d8876089ab205c1a685cf09aa58bc5c044d5aca613523c1c3b10b9d1d8e1d887630b9e083c55142778f06088c13b84f51e020d3451347838b9e4f9477c8d8506e621241a6825b09222c3213bc223041a083c13b43878dae1e0a155c24305560e1a81fc2af071540ee9579492a06f021c0458530925f13dc497491b8426246a81ac6631b651e0ea4e834d13ed15be2b792270bde1e0a816c53d205940be1a0833f16b1350e32196a0981b2a6c4a04beb88ee14146a147c98da614dc3e48beb181940b62bc946a8a4b1494312502b8c1a189269fc0d723b119e634e86789a5f0cb40e444f189e213bc27c8d2e89e313c469f50298a8e04b40d94e4d9c9a520a813c54328bd3dd67698dec98e7053463985091eea05c211cc2eb0471409622c8cb6a04315e4a3347c98a6e1f22639c509204113c62788d96852b31cc1a18294a04305340b6501f8dae18527f2d1ad1fc917ee2da8fe30bf53ed680f80cd06823ed280fca4b147a115c5224c77991e497c63b501b86822b42773cee71739405e5528343168540565558343169140465cb8b8716ea0ea4b0e500d89ca4f7209ec13d1559402622b8bb0a00754bc5ce49c5868227126eccdd92c022e1a800c457147926961a7834113493ff64c4834516513fee4b78ff9868a28da7facaab06a2265a7f9c34f141d25ce1a089729fd3195cb534e0b89f22cca6ecc4552c022dd24c9d6891c1525de6ec897692ff25fc4c94fe59fca13e4aff4aed86120fe41df8aec9fcb2e942788b749fc717bc27093a4877b057c1de415182a20fe27f0d43b19a9325e27b925e930f261c64b89ca930f0d0c1a289869df718bc77d4fdf875243127a0c6351e8132c60448085017a03246584d2986da34a27c7c6571f1e4cd27edc0c12be53f5e8b494a70c51391e28293b29917195c36483a18b760e82137c2bb04dd31f686b910320d643f488490af1eda4024145805f0866391a273cca118fa139c6454fd38cd619a406c42df80a60b7a78ac63b1e293f3e31794409f831af411593e120910b2e31d82cb0cfd3eee36486350cc63eec68f4fbf8d9218d43318d1f1a761c0c22083690b0d3eee7c786ee9f733bb430b4fb594c23d8622b8a5c942328444fd84e7140538ce719838a9c073d847014d9988fe55d235bc6b70d6a36627cbc6571f2e095a7d9cd5f006d27b622c845513d93e4631586250cd65062796cf2d1f220012704d6c70e01) (q (ReplayFast.packedGroup 6 0x3c345814d3d88924b42685cfc307ba3f1267fd3a324c20a0267ac6652d4d00662dc854702520062670c4591a9933162c3870098473cb41ee893a941f569c6c391a293ff15444ff49ed93c627b45074bf19dca0f941f5911e83f708540fd45b98c7e16e410a85d4969f1a746d487ac90db45b44364acd8d4a3e4a55bceab0d452ab61df8fde95574c540b442ffa71a0bfa268c47f09a12a9ea0c8f4489a31a9c2da84d0950b11e435495c32bbd0ab68f19431055a468a0f9c43f088d079e0f981e694b716ec8a38f829487013c0ae8a5a946718d420483fb02e928be1078f389453027407b47cb877e1f2ca774a27857e0ae45594a239446289c5174a23841a084452549cd948628a41068aaa863b1b1c352831d0641239e47388ca939314348dd49b386c60e221d1c5bb079e10041d149a5875a2e024d0c9a116a60d3c4e449958c9a2ad41a18b528c9b0d34326468d88d61aec346498984223ce2495c5c119fd134620184d0920b2f0ca598b9e915342641f2889e913717144d983b12011225e69e8db9112e351a436d43519c1214e0c992628f5305348b383650f5253a40f496972e0d1eae495916b1df51d562e28a228e5b18bc7a2465d84be05d22fec089010a0a022dbd371084d08e60a687552d9d048e09181b2840b027c81441fb84720bac0fd82048b030eb41d58cc6884b15147be840104ea10922b1c82310be2652298c6a11aa905fe0bf8e0b0e9217142b180a30c661eac298821c8ac704547c945318a92583228ec04509ab037c98c442385f24ae21fdcf8b0c490e1e200803685b73bf45a7424d849a0a5627a955d2ac22692126d4fb29ee26920bfc03f065505d629e93031bb901962a48057035e048ca81403f80ca00fc3a480b38d5236ea01fc74900ca00fc05985490c8246348a680a3105606bc08283872a060b0437f93a8816700fc3a480650a92108c37782db071a171410d817f11360da41b384d502ea02cc1268e2b0136015c0918f2323b509362c083fb1846063c44240b38e92019426a803f02fe0d9c1b4889b0b8a086c16d854908461bbc0ba918d03220a5494180b300ae026c4dd8e2a81670e340b280b282eb0e342a48191035a463c42989052c6a045c059824d0b06308c44240b3871a05841bd817501650b6e2e2821b007e05fc26a874900ca152436b838308461bbc7148e3904460b6c16a861685b71524377838306ce38ac16d89310b32145473044238c6601920bfc03f0e9201941c5842301361524319918d02fe3dfc12b82da88471d2403286d7007e0e242e284d507160ac42a48057035e045c09183870c723a548ed8f23049a1b7c427871d15b2331433b438782fe1c140e791db0a52108a153cb97111d09365429501165900fe3a48065007e1b5c5fe80a30a9206bc1689397248e4d4a0bac38d02ca0932059ce171bb639042fe8e30807f01943198749231a00fa050c127014100fe44d8065007e13543a4838702ea02cc2988f43054e14721c3c4d5070d09de8ed812300ad02ce13b889b00ca171410d803f0c6613543a4854902ea100c16080b319ea190c33296db0a620b6c5f8851d039e22a42a6928514660e1448281610ac514c62018633013621b213bc4d50b8a16dc36d8849102e09dc26a8065231205d228ec63308060b042988bf10e5905d63a485490dbe21243f38801139a1b7c42488010fce1d242a48175068614720bacb4b02ea2d52298c5490806060c298451d955a2adc553851d155505d65a2851d169100fe3a4806509aa18cc8c68175054e0e2caeb932b1b7e171410d854927960dec0c883890cba06d40e781ad120a05841c3803e82eb1d2403285c509aa086c2a493cb02ea398c714819b1c7105d60ba874900ca18cc8c6932b1b7e41541bc81cd0a923d0c9a284d527961a3c8a585c5120a137414a898882eb01943a4863309aa15249e5914b07120e1c9d487490a9217144c481750dbe21243f38801139b0d341a08ad115a62b7428e8acc9313086c7188e411cea066e2cb822282eb1b7c42493a90c661d242a4890502ea20043f387490a9217140cd8989083a0fcc55c851f1fe91976319918d265608f468589cc807f39047258e311bb600fc92644d589aa382a153c1d506f20a9c157940089ab1d24a2180650a9218e4a428e4d0cba5a242b98e1909a9393605193970036566232ec74900ca1dc431c914b231a52142a488e3288636fc32e8f89120a073caa78f4497fb171430b4b97806a5422032c5c500ca5b9a342d0271c9a476a032c5c500ca24b458640658e921714032811d161a40e416883390716540c6ca40658b8a1d245cb82d1023a0e2c1a980652b32190c89e8685206d019681c88bf05a2150c49a8e9d0d261a449bf877914e600d46f2825f0132196c0328f8908152e5e2e28b0d843604724ddc6331fa6342a4d2cb4b09ea2d124c4cbb116522e5a3a4c749293517362a685cc8e9341b44bb8bfd0e921acc4d24749961a26242e286db10921f9c3a4834f068226ec0674b0d961a272a6e6c6410a76100c6e686930d2214b498b82c1039e3aec11e4bfd9d7a2ff42e294d5299a13d441683ad019d1d26320853b08063734a2994590d1e1a4404e862b04ba1d2275ecb0d1d792ff64c48b0d1d7a3ba45fe506d97e62622832c7b5254d3ff6321800e961b382c58689769feb2dcca328b949a87) (ReplayFast.packedGroup 6 0x428c0788eb7215610b402f846301b60104470806f0bae1c9439787290f6a1f8c03986730cea42cc98490a703760a4c532826b214101ce3df83fd094e414407990a3085a017c23180db12921194856859103da40f403f81b700e636ac838400b800e031472284c11bc24732003c00b000d024626284bd1cd9002e858859720a1001e858800b2156001c7a7905100fa017c217846301b602440128f3c8123247c217846301223adc07a90a3051242846bf87dd0fb648a43e88621215a0e5420896b106be0fd4258903d0a2e063c7f84d7f88c6036c22f841104d718848564091923e10bc23180db007641b439a87dd08be10448568621214209ac0d08090923f42cc48f90a301ea3adc828805f08c635fc70c885720da1f7270cc42f08c6036c3238e19215141b6231872913f135fe75b905100fa118c012872513f1247e03e805f08c60a3c33a81eb20a1001e00590ab2162001c85680f110673adc85488079bb61f6c1e0c7d114c9001e82881bd01e6428c02f842f08c6036c003872f0e521f8c6d58da320e1001e82881bd01e6428c02f842f08c6036c48f8da3216618848508dab000e48a41e04007a0a203c475b8463000e53921e0c46301e6428c6d190b3085e036c22f840d0c3a11943399051037a03c475b80c5018239141e08833094e12c42eb8ff10c4235fc85086f114ee201c2b085172b9e102c35180330d9a054a48fd05101e23adc23180db20f60002005d0b1001641b4856891f1e9e41ee079907a923f42c4005906d215a247c75b80f520f7428c147828920e342cc31090a0923f10bc23180db20e21cbc3f1891ea0e3118c4fc506d885e41b43ed87d114ca42a2836c46301b6117c20790a8801742c4217800b1e9e03c40798eb7214641b43ec90ad1bb642a2836ceb720a2118c06d80008fb3118c06d845f081a41b2000c0590fba1f643948025000201ba836c4e108c6036c72284651b4619cc85985ef0c3a4e346cc8d7e801742c4217846301b601f40058ff100b6071c4098f3d8fb2247e22f83f7882a42a2005d05100fa42c4217891f094e3cf43da8025001645ac856841107ed3cf623180db0fb2117c2088923a2d642b248fd0b1037a01f4217846301b6247c40995cb0fb2145c22f840d08223cf248fc463123e248c26385a488c7118c857905587d242a2813cfad020a42b279ec4e12159118e81384630bde42a479e916901e242b47168f4f20a23fd439890378f6a2992231d0b308c642a2814c19d24065a52030c0c1018602f453d806088c740a4858843101b60fac75b80f501e2428c7a790510cea10547fa859708c540a6218902701b65ca485490ad07d6020c2078eb701ea03c40ae905121463d3c7f88ff5051e016c0dc9218a04f42ac1ee90a88e7f1cfc0dc900982ba3fc27fac2f7089f058c7d641058322065481e8105089d3f96a14903c9fbf17140674f8ba586429a7c4c529031d3cf675b83eb215126de36095a326621c0a243c635004600cc01a894d2e6618944db8c512db61384ab84185830a121cb69465d8c6a0a14956809f0cb92556274895480e33cf40384f838a92394a655c53f2dfd2f465e88caa9efb4f7cb404bd186822f427b2c0e525f11f1e43280ce8ab31f1c2ac4f458cf60a123e2c4a90f8939e6ac68b8e8f8b0f7c4b387c50ffa13f2592c5292d8d02a6054818c803739e400d4a978a2e1612518ca9714612ad674e8218952f2a5cb7d95d115692a5e54b96fb16493bf636b8efc9e475a9c9d284e125393c3635395dc87930fcc1e44efd9fca527277dc1d512313ba6103811c9dcb0d6c3de4c518c6a5cccb6d83a096e32dc41a08c509da3181c0674ecb9cea1a0630580971d961a041a08ecb9cea182c04b948e991b1b6c1b98c8c954f2a9c73a860b012e4e5ca4d4de39eb6380c1bf84b2991b1abc6a24aa7ab2e102c06285b5011618dc06a8f4501ae506432743f9811618dc32785d107f2477c20580d7018a035455343f98c163b94131864f1cea18148b4867303920fe403c8de3191a3b2a6f1c67b04e25a9a1fcc1c90c16098c73a80970c0a45a431b86730d4e0314169840b255e524c36a84a707f243b48778ecb1bc625d47b243f985a60fe410989751da20a02765d0ed214e43bc76590d100820a2c1f0824b29893b969cb83349da3188433f4ebd8e46499a75dd36f16ad284610b8215006d27d64fa8a108e7b07dc39e4eab81ca01d273acfe91932506c7e74e678c6e1754974867e98b32de41a08c588a3708ac28d4e4d8516091c9884a6f8eaa29bc5b1820b15cd36be26f84db08fe35e2585cd03142a07646d74a8996162a245cc4e4b8436047419547ab9c96203436891ad0f55392e094862f0caa40c4b6d97050d3211dc1d04e419da23b5428c8e9e8c7b195430941ef842a18f42a28425153607ba2dfd3130b7e506220ed16b0839354e6a983d297df2fbc1a08b3a9c3310548ab82449c2f030c060836e9a87212442388012276350a052c41f25ba06b40524ddd8bde50726edc42b081e2162437c4d3250510e63a787bf096210e4b02886e9b37399c8b64a5781a6295a3e3cd9b0f8d295e06082dc94a3294452b4dbf8cc60e826ddc0d7254136e62579493122e102a6aad49308151eb661189a689431eb42504d4d909a5b448d148a391460f9449d443b887a10ec8824d479a8e114c22a8b1e9a8f)))) (q (q (ReplayFast.packedGroup 6 0x42bc03981eb293a0d1c1a680e719be531c4fb40e780e607ac0f090a9215e3adc1f680411a36129c722834d069e27dc42185b90c7e3d3c4a2808500a209e419e90a301ce01bc39287bf0c2a175c367818f078a223c1e790aa83d742a4001915f03d651146f385850a2e3adcb9f87250f6a256c8568441099216320f5d0b1288a457c36b90af20a242a42ca87c5215645ac85681eb1d6e0fb43ea8517086907ae85481551fe212ac1f48b70831f041c0398e450b66422c76986c31a363c92039c073215e41540c781291ced063e039818f215d07860018de6832b055475b418f8b324142082c41f25ba1dca039c105081a14140394105a15203fc245850502c63adc020973f0e4e1ee458383b521560e4c49140ff87d6058c75b4073a152122c07f90ab02c645ac75b90ad07d60104b9f840f072601ca07fd0a90916000c1ee83910252058c1888eb71e9e0104b9f841500e752fc393401ba6660a9a005c0e324ae024a003c4150bcd000e00d8f4f01e23adc02c80f32146000c8589051037a165c005842f000e118c06d80c101fe4284039827519aa3aac392872b0e5e1dac3f193f703c6215c81e82b71a9503fe02c81bd0b2e10bc040828914ee36ac0f5876b0e52078c15f8eaa80e7001c06180728037000c8589051037a165c217846301b60fdc22f87df0ed6077400d8fad20a2002c0608191032a0a4a00dc003216241442cb842f08c6036c0ce801a80e70804130400b8a2e002c039903d01fe3d3c0ca905081ff000c003851700e625a481e800b032241440c98fad020e329a039c00b0322001c06094b6801741440058f4f000642c4217846301b6165c00dd0a9082a592c515400b800642c4217800708c6036c07880f31d6e428c82880590b2e002c00d90a706fe07840c78764803706f418b84a70abe202c3b781dc8017000c85890510b2e03c475b80db1fe2183c3b487292e7e42a2001c00708c6036c0019051062642a41fa8eb72e7e010439287270e561d6c399876b001640f400d8a2b249607747a7859101e63f6c851851706fe05f485380ff0549006e854846307ea3adcb9f872f0fc61cac3b580070006414418980db020a3d3c07990a300363f6c2c88da303c642cc1bf833b214d006e0828f4f20a2002c81e81931f5a001c08390a907ea01cc75b973f0e4a1ed400d851712b642b41cc8ca715b64f32005d0a907ea3adcb9f87250f6a006c00380c102220624a14800a820b42a41fa8eb72e7e1c943da801b20a2001c0608195020a40f485681110312104628b895a87eb006c8288007018203c47a783f5032a067481e8fad02220624026812f02c64f321fad0a901e23d3c20a80f52146006c003800320a20c4c2318a2b0e621cec3ad87e314ea42cc1fa8317186a0cec7f8884120790fd607a801b08c60fd200dd0a920a2118c0c88411089e03d407890a31e9e512420a8a2b23921cec3f18a752166006c853838506fe32ca227c411207a0644854800700064144189846301b63adcb9f804126821c94395924b1e9e1d6c3b580f303ba428c2c8837f1fb6429c28b831702fa03fc7f84411832242a4003800320a20c4c34d86a101b6030c72284111d6e0164b9f93410e523d3c07980730132026c85196ef29224284856842b1b5510460c890a9000e000c828831308c6036c07a80f121463d3c20a8a2b0e6e1cec3b587e314ea42cc00d8f8a87eb428c82890a7070a4aa2189c1bb0372429c152c3171fe104160ce810484d72a0c81e400b8a2e0a92001c007094e42a40058eb72e7e1c94395872f0f7e1d3c3b587e307fa42ac26084d3215e3fc4001887b214e40f40e2811104d64142152c95b215909ae2cc947b1bb60644a1490ac801742a4253846301b603c40058f4f20a242ac26084d3215e3fc42cc81b920523eb4026826b0e6a1cdc3a987fb0ed621ec27d860f207a122c0c894d884d728ac0c8819512ca40f2005d0a901e23d3c0238415094e0ff43e087d10e660a92001d0510372129c003846301b6350441e887b05ea000c81e93fd06f6002a01dc4c104d642aa005c5991169001e854800b215e0c4c75b803b1e9e41442cc80f32146001c23180732e7e1cac397876b0fc6368c6ed90b3215a0e643ec80b711220dec1bf90a70dfe0ddc74385ef269100ee01d905086bf3914377403ba1520c4c75b800b215e00ec23194e50e5e1f8c39387330b32001c06084151456376c17b9026820b04147d64313801642bc003846301b603040788f4f20a21664854841506be06440ce81951f5a40f40828313215a145c215906512b50d7e0788f4f2152105400590af20a2166423180db14561cdc39d876b0fc6117c05b9292854b03c47a7905105ee3eb406d80c101260d7c0c881950a2e0a4e189903c8017001c00590ab05263d3c1fa90a9082a414407a90a308c60a94859841114e90a9602f842d082a113c853846301b60a9475f833b0b22129c22f915507f9113e82880f5214601f458787311fe90a9602384150722118c28b82a5207a14a4856895b1b3a1f4c25387bb08ca3f7c1db42a5882a414415280fd089d1196828842d08c6036c6b5859108be10463ed87331fe90fd614990511e9e3adc0d090a886bf036c06082f70126247481341a183424d02149c00b000e01cc854426b894e130c30f8ff0831f0d4c1bf8b0f070a244a039d05101e6) (q (ReplayFast.packedGroup 6 0x129c85480090f7e1d3c1fe90ab098203948584009a152003404680e31e9e005402580252162002481e90af00563eb400180a71e7e42a41f485930922039c27d84ff094e1b5c02080b713e9039e0158fad01fa1fe48fa92f5016f064c828408d81c63d3c00a804b004a42c4857802b1f5a000c85584a9011a029c20690a907fa1edcb55408d804a42c485790ab00563eb4004903d01fa064405b90a8802b009485883f30029009601280e31e9e01d620d841906bd00960158fad21521104004903d01c63d3c85780250046012c2058eb70a2e0fb45419050804b42a40718f4f0006029c006c19120a200ac7d690af001240f407e81b70739002600490b10a52073c00681910315003685790a900563eb42488049001a3fc482885991bf900360048f8921610026857802b1f5a164c0739051037a03b40ee87690ea65ad47f881cb215203b42c981bd03ba1dbc3f187690ff61d343b2808b07e600ac7d6800307d24bd442b8009001a023403a802481cf038c7a7819107e600544ba84190ee619041af40159d6e03a400a40e380563eb40d1800680df00ac7d68059833a001a00ad0af215a022c0158fad1d6e00f402c800307de164c217806f1bfe1c94395872f0f7e1d3c3e787fd0fc65ad422f8ff1081a0234854849112ce13ec85584a709c24e3428b93c10bae17bc00a90b301b20a1cb6b855b0082251c409408d900a1efc2178593215a10fc22190ab216612a471a85db0c8a5d1427e86470db615741cb8d4b233900560158fad039609ac828400780563eb4021800321524d045158eb70e6a1d3400383e9215e005403c811f05e2421a003d0a914561cc43da87350e9a4d0475b841500563eb4021808d01fe42bc003848b091e005408f80e32156039c020916b16e242b420f895b1a22277c2a781ab020242c2071ca2b0e6a1eec9148731082a01f402f839107fa09141db870b0d7608241738bd2802b00ac7d680fb2011001e51587350e9a038c0218007002a048207fca2b0e6a1d34071849125ea0054003400b885a002a073c4c1216203943a88733145642a2005c41507ba002a072c02b1f5a129c26389ab1fe1037607592c2816f259cb0f92f4816312a42589009215d01ce0158fad03a6073c7f89051207a064c3074041808242a42c8905100e63adc403892280e745ac80490a9215a103c076859100563eb40dc83a71e9e06640c8860f07821d9a020c02b1f5a42a400190af00823fc407d90510b4a06e41ce819d03263d3c81e81cf26e6169a020d3dd0b4a414485490af07d200ac7d6849102e627840e9802b1f5a000c0ce81931e9e40f402580a726e65ab4082402b807602dc0f090a900563fc408180e72186055475b80dd00e500ae0588041215600ec0f085a5088a041c019801f005600c4722955b09020f4a058c131016e00ec0588eb7009a143c09740b183c205c2039cca71e9d010685481e1215e02dc01d859107be02c4245853f093a04240208ff1095a5b8c3fb87bf0e9e10e4b58887b21623f948564041807602c40f093cd091642a485783df016e1644001953520a240f40aa8eb70082039403787270e561ee43b58b071116103403940b1816e049c7a780b1031e3fc2058c1e1215e42a41ef84ad16e2078485784ad0262049c7a783bb215200ec26d85670ae202c407f903c824f078485790a907be02dc01d8591085a039c071819508be3adc3ee815524525acc7f840dd83c242bc1f789f90e5e1f8c395876b01ba02dc01d859108be10bc21590b1215a50a4093903c83c342a40f081631d6e0654217842b21625ca485641e182c63adc855842d2152065605b803b0b22039cb9f929110b102de01d8591032202dc7a781a520a240f40db90a901da07743b487292e7e3adc0ca8163215d0656806803a816f42a405b80df20a102de05b90af02c606449a08eb6816f07ac7f880b7032a40f401d859107da27e4395876b024f222c82840b783d63fc408181910396414405b90ab07be049c20990ad02aa3adc1ed8df12161049e02381e1032902de828808703d63fc40818047032200ec2c88e45016e103404987370ed607740de81bb2162429c269844510de0c5c18f81272c564d547428f32816f414402381910076164420a80930e621cdc3da876b03ba02dc0de90b12922394485641eb8076011c0c88591082a024c39b876b0c1e41420f0c9f901ba4cfa0d0cb2d1209063e0818ca680eb0a1c06c4001837a03b43ee87df00021ca43b589f900ea5bdc4488f4f0566421c91890a282e301a40b84101888a07b40e790ad0822161a07fcdc307f9039e001840d082a01ce1888f4e8077414407380730076000c0b18eb721525cfc39280ff2bb60c4481b90ad083215aa07fd0a903423d3a039c0e702c63adc01d90a9032201cc9a08f4e80e703fc0c88003034a06a481e807300fe06dc014816301da000c75b805900825cfc92587250e560dec3b581dd08a2204c14382b705ba428a039c29125fd00ee07390a900e614540b190511d6e0404339818f00820394037872f0fc600ec42b90b0820342a4073807302c63adc020905101ca05647f88515094e139408b818f00de1c94393874f0f72350441e80150202185c2e284970772103424a87ed10a244e444b418f81ce03fc85440e7a15242bc0f08eb707da039c03981eb1a36000c11c859a81cf) (ReplayFast.packedGroup 6 0x14dc77093130b461394059854d0e46308c5028a1913e62ab44fe406f820e35248ac8fcf0d4e040c0378105922e56da037c637020e35248ac850f0b6a3f3c3058097020a37b43028bd11cce190c06086a7002a040c2d285a31a2613940b3853710ee27ec5018a1b00de282425a408f820e35242878fcf0c16025c35380150b6a048468b8af913ce023c6918637020a37e45be41219a92041c7e785b51cce190c539864f023e14dc77085a309ca15343918ebd16fd041e0838eca8213352430586370cfe3f3c3218109272e0d4c25d913d24d104260808d490c6e19fc3218fcf02062dc4305860509763234423913b24d2579465c967318a5041e2da86370baa352408388ad0206167429b86050b6a29cc1ec8e0309662fc407781bd0212047e8ef92791dd504266a48605020616d453983d91c0618dc0f38eb1051619cc2c88263023e0dec084411f84c618dc6a486050b6a079c0818a7307b23ac4701860b0d4e16441098165066a057c17a8e991076232c07d938525723a046f18275061a0c0c6dc93128213078c3ca82c4820f352430281030b6a29cc1ec8864820b4e2c69a41038b6a18dc2ea81032cae5a9a081d05f0c16025c30281030f920e040c686370a0216d46f685d50d4e19ec0828f63124213841cd8ea30c5649ec08386430a02417c28495a50a9a042425d89db11060fa47964109a50a04244f48f2d07d2499ca7141099106548c4d1410787160c0ca6341058b6a19ec32d865920be182c04b860502061f241c086d31c2a1a9c0829713119e1a8c06c8aa7240a0c0c1c641058b6a18dc2ea8e151b1e596c50841038b6a18dc2ea860503ce140482f860b1c2a1a9c081833506e2245c1fc862b274a363ca0d927b0c86098c7168e79020a596c50881470a1231f40a88d01227a3462082c6590c0a1a9c7b192af012250542d241038e3616d447182650b6a18dc2ea860503ce417c70a837907f24e946c78659198608f2080c6a7122d03fe353871081fb2b0c51a8a1f04222952073d5b515322c9c1058bcc81cb28c471c40e38446076453740b783aa0de2059ce1f1649029e59c822b1495023605386310d4e02dc053808d1e1a271a046c08d13aa02cc5ce8b8d0dbe21243f38ee7075200a205bd661138d02ce059853d138d02ce0ef80a79792029c5d5808d173a13ac91288490fce53bc5bd40a79792029c5e08f03007e02c61968c72814f029c0598bc9011a2e742e48b8d02fe2f3cacf88511022212440087e716a20d0c55980b128fe2f5a059c0b3179102c60468b9d09ea164405891891a4d02ce5b3808d173a17245c68bcf2b3e212440087e709ea0d240598ab2814f029c0468b9d09ea2f2436f884910021f9c2e48b8d065602ce89b80b180b2028ca298bb6814f02345ce84f5179200fc2e486df171a02345ce86332e3e16ec5eb80a523122eda052c46d1a8502362878bc12cce02cc4e3407588f2061464b939f1ba501ce115800080df280c1df89e680b311b40d8404b8d5e3cd42f0404186660002015c6351f31009656f9598801b29041068aa8801315042a19056800f0e347aa8388800739c495b4001a0a242a40378f4f0006165c00090ad100e3c62001c003215e00048568599106601bc0044003a162000c003806f1d3600269b88f4e800f42c400090ad000642ac2198395000e42a401280090fb61c9c00683c300be020cb9f80ed081e252475b873f0ce6175c0158fad0092000485682870c8e42cc2248671019e1714a544025a15200048568003215610cc0158fad0b2203b4207880708be3adc3ed87df0e661dac17b8f4f033206440ae860f1fe100360038001215a000c855839508661f0491487dd00121644076840f08bd00260158fad0092000485687b90fa2103c4ad83b70a2e17140678584800f000c8558001215a00ac7d684a709865ac40258ff0800700ac260844507a60e6c0018bff0081000e260844507a6008c910800d0012130422283d30736008c001802b0a2a2504b828587014e073c7a78877000d0036854802b0006181c8ac8eb702d20fac0e980cf0b19002691084c1088a0f4c001802b0002391420f88930082145436180090a7645ec6964009888a0f4c011802f014a073c06c858d0cde354a000c02b1f5a414400080591e9d000603a9051215200ac7d6800301da002406a8429087e110422190ab2162003485983dd037a165c0ee8191032625d4053903d1d6e007cb9f88e10002062439288570a2e2014322856080134144854800900563eb40588025094e130426190ab1fe210b41ee9321009745dcb4a4025804a02c40048e4500e63adc9d3804b0b3a4bda025c0731d6e4e9c13189750322012c216805f01624144076802b1f5a07b481e81ad00fe03f40db853d0b0e0754853920921421884a1290b321460a6c33a8e0680e710b4854839100be0234058854d20a203b40158fad00920fccb9f88e10e4a1efc3ad83fd0d7601cc2c881ed207a01fc07e81b703261d2c0be92e70e1644bc23982e50b624662039d0a92e7e1cac3b5842d00be02c482880ed011600ac7d6800300e6036414380b7207a14a4592858f00663f4c7d340b780fe06dc0c98f6481634144076802b1f5a42c40de859725ae00363b2800d004a42a43b487292e7e3adc91490b101620ff2046d0a907ba00968b590aa802b25d449a93a6801b))) (q (ReplayFast.packedGroup 6 0x4245e18bbf0d5e04ccab1803f177a53540848bc300822f047e088ad0a8e4fd477e91cf202104ce7e09563008225b45e04121827a04245e1816f2ac50426ab18041178229140908bc516ea04cc5df86b526962e943058109177904ce020860917810486ab1934b00822f04ab18609177e29145ba866d1666182c5de86bd174a04260c4818504b22e1a020d5631f8218d40208bbf0b7604cc35286c3024219b43318d1f1f765c6424381092d8d04865e2817d16661ae40208bbf02661b0c35285bb0242218c7e08635020e0d6c37b8643129e18942438c512db655c41e894d5197a52e4205417daac63f040208bbf02661a9409087eb0c6a46ec27294d5197a064a0b8c5d70c210106983812110c6558c0b88bc300820cbc3368bc50c8a4fa4a10404182e22f0c522956316663d4c02041718242213cacf4121aac61dfc0c78bc302422ccc01f8bbd02662efc083864f040e2914115959f049e211c15887a125be1ef209ec13d177904ce5e1812116665174423913b2ac600fc5de86a71f8204cc5e286c90cc63eec791813d9e1a5352099c1072ac600fc5de8fc116663cdc60b86430a9a3794a6a8f0d0266193c791821702e904865e186732ac63f040838121177e5c7c5e2817d177a05c41a2813d13310486ab185d70241063e084818f170d064e9ac94b9202104863578120831f11545ba418d8c0a2ef20c5c33f020d0626a6083ad174a53843e541858b561e7440a882102021afca608deb16650106115804082df05bc01f417d820e534c7c1966482431b6c423913b17822efc0be8bc529ce1914090417da2ce190c1b281070d5e244463f87f5178105be5df810729a6451436b8171108a1714111413d827a0dcc423913b109220043f386d7118e16ec0b78bb102fa08140c28ba52bca190c4a68de5150d061635484770746416a0bec6d72982527402c4171978651fc5e28373109220047e08171020e0d144cc91ad02de05f45d84171978605c45df8ee9228905c65e18ba50d621b6c423913b170e3c84a60971f1f82041c5e28171176204e4239974d0df105f63f38bc329822ca45ba416f97860dcc42481712982535461b816f170d05c631a88a682df5274adc41518b6a18c40118da91d82193ca0c8f9101ae102a09bd2af0f2504d636f8cb72a261802090c3530fc25622083c1070242327c09a8b4a824329840c48ca1026e48fc62a817d193a1abc36c88470fde213c413877f10921f9c0b894c111fa23fc0a88c830a2a48041df8955230212e41d283af01f6071c0c2812104a209541458225085e18b2090cbe70262045c034816f065a04820c2c3bf04561794128824f0bc60a3c21e806b0b62481a0a8c18902fa32740a88189194204dc91f817d193a1abc36c88490fce041c4808b4b069e270404b838f1262198406c8185205a31da0c2c1070c6e04dca608c5507524724633417d8c0a041a0b8c2070c9e041a09bd4d50a8e041c62a8fc1115a3e0c09b415183162d2a083cc9b1696041c0828ca1030a53540a8811710564fba0a8c347188251fc6518373109205c412d4105820e04840a886a5020a0ccc8ae4151993605f43638150821332f4a6a410794c22d2c0c681091942315464d8c6708aa041c64f418d821232845a586c7068e05446204109993606140c68b4b28fe04220c6cc9b18aa319c1d58b4b19460dcc424881702e2173a09ac34d15a631541a789c11f0604d20c5c109031a062c64f418d99422f9c1158fc12b3e0b44423885b0715062e65085d70ce6407a0c4c1210bb205420c2cb4b007e04220becb4b14c205fc6508107820e182464e4171841e29820a8c1052791049e2a28e5282432d2c084c3471881041e5f386bd0456355c1079145194204243d1882305fa3e341a9963b020d04261078c78820f0d4c1aa8fc106660722082d34b19061a94272851118aa53043708107021232743f586bb077e298408281211936182c64f86310b6a3b4c6f68cbd026904861d6839e82131394a60846b092a045c082410796963154a60810914c104165308333269604140838c830a223154a608b4b021232740908be7109a01ca090d34b1906041462a8a6106661444a608b4b021232741df86bb09ca041c1b281210a9a35ac91090c51f8a0ea41d6811b0426319c64d89c12c1e4562090c10706ca328c1b083630d8e4d2c641810518aa2984199851129822d2c0848c9d077e1a94090920d024e44142ab8c8f297252c413d867d2be9049e1ec83d710aa0314011839b22b22aaa090cc8318aa32741df89c102363f147e4830b0aae52dc4468c8e820f4d2c641810518aa298428894c116960424a3e81068213181c5178c9a820f29845f38333193a08ac0009047070904161998a6123761e245f38c9d04560004081d0470555012632295e280873b1c02180051d163a3c7418cd91d19010e02180491cfd0406a7780b3aa7a35d2047c3b10b5647043bd88170ac501c67bf8e1c80df182c04b40158d4e300c08085b5002a32640118d4914e6102c6c780150b6a18dca7540159a92181408185b514e60f643538107002a45647338fcf018201bc08481050c16025c31b85a50b46059c0b1815d0a6e518c1c68cff03161884a1d83210f5a01c2037c1071a92143c7e7860b012e16d473386a7002a18140818a7307b2023c03788d90c9e190c08f92790e32) (q (ReplayFast.packedGroup 6 0xee41e1807f00fa0ce41e0407d875e55f41ce803f099618bc3eb957b29721a4c348807d01020d044878b6111dd02061ce88d516c222ea03ec08300fa105a03fc84901021aa4424880100fe020c31793590586132c9ad83a511f2243c28f810685870e7401f83a28103200403f808301020f141a082c2878b2004479834101010f0e1ce86d7120e0d040d843b9877221221d2c849068204843c7880100fe020c46a851f074a230a1dcc3b907830f041a083c2878322741a688ae877355ec31f880100fe020c9ac93f501020d0447982c3a71e23e2040c07f01060b0a03dc84910020e7c1ce807f010601ec01f808104c622941d7957b07724d649fa834105850e8e440834f119102061e0834d073a00fc42488c9110e1e340408343840e193a161c8bd271e230a03dc07b069a0d0c457407b873e0f04abd8849074618d403d93590682200403f808311e64e3c47c853d0586041c22b83c511dd0b0e1a0808300fe20049c788f9073a20d4b4186930d22243c5b0876111dd01ee424880100f601fc04181c3117a4e3c46183db106a1a4c2b482c3164248321edc08300fe200445e938f118614f4090845711760f16051840326d50f0644e834111310e8e1d783c1115e0e8c1e1c34311310e8e1d1947f11a90e8e424880100fe020c1d1812108ae147c45d918911850e8e45786a7106a0e8a1e0c849075e0d043c68889078222741058080878318c41a083b9069e21d21dcc6a71f06598447783b588ae041a137c341121d020603e808104dd0e761ce83b4876f008c2e08d7314650ed692d88b307630cfc45743af92060d04464439f91ca0d04459439d873a0e7c1d3c51305210e761ce83a7073e0ebc461834111f10ebe148851126960ebc1a083b0875f0ebc40187f30fd2230445b88bd08e6153cade895522c10ec61d788030fe61fa447988f711d211b42a795bd12aa240c30388cc875f01fc041938f2262250a1d3c963021304cc08443a5a9720e8e1a28870873b0e741cfc8d10682242a1cec6a5073a1e3ca5c9576873b490c35294b92af1097e4588088826b1d241c986a90a8e4bdc12f81350e920e4c0bf839d15ea0eac46d8b1d0f56351a1cec25f0b8a28b212fc03f02fe2f8c3a481c30725081623e847908f6097c102803687270e4c0bf803f0dae337c1ce839f196a331a1cfc17f007e1724659858110590e7601f86d719be05fc5fa882d29810e5e3a4803f03860caa1c9c33f068e05fc090839316850e5629e865d1d3a05d21c9c39306820e542e4803f18750e561a38393807e1724a7c439196b20cfc5a1438f86820d1c61c413594b204d408e82630b8a086a09ac34d026a098c7e083430a8a1aa49e58f0508b22d0209ac2631f82180427a8134870f0cb43d4436186c22b5a064c5412d890226044808b0192032c7c3436584be087a189c01b235a0c4a1b1c3cf0c290d7e38683d486930ce41688e22867b1aa431a86ef17e6229c12f805106921aa400d81370d5218d4377805117e6229c12f833d006d014600e805086a336d41158c2a8693008c5f5433d80662faa142d28105090c4ea9887491335097e01a825e80a300b470a805084bf18d42e1825e861b022418f41f98c6a087c0fc825f84be0c7a11fd5c1043d0786168861682f322a41f5889e815701bca4d40518dda087c78d401b80a20c3417682eb0036022c01b839912f9006e028830d05d60bb431a869f0c56022401b86251c8e1b4c23b86a90a02596c1e7814d235a465c0f08ebf0156006c11f8321065a526a00dc6d3003502ae31a830d0d3e18ac044805105d60bb401b85270da6391c8d681e1232e596c1e785010c4a02ac1fd8d7902f23d12055c657015504b6045838680a3391c31a8051025a1514213412d9c8e04b4189850306770a44a4d43139c8e01540968312863f189c686862a8627415c4d043119cb22e12186d471029a14140e5430394462c8a173d0d521de0dfc83442e58af236f48c142019e1a526a001c2010d96316c001866b0b05096e25381f10aa6096a16ed6db208e09fa165cadf23450a461998290846308c43438498856f083c1058b00814f029c5e742b386b6237a158c5d3278a086a157c5bb0bde138431242ab88b229f213cc341190d003613c800d174d09e61078278854f0b8c35e87a1104256b418085e308d204c42ff42a592b2566214dc285009e225201dc03b212a092476a4293869e2712148c5d90dcd0a2600f910a815f0d1c057427b86a20d344c0427984162c4a135d4d509de26f2130c341068e30f212dc54f1415096656f80d90e060a8433f42518bde4c2cad142458b2e402a11ec22b182108e615f82b9163d0896123909084131b9466a4179994e05e41884201818a032c334800283d7214cb6641e788e6155ca93885f102e200450991c083c304ac092856d14f63a9a0efc549035a015c9b895911a5a142c94141dd8d261e420ecc6b32c2d03760dd80dc83a711dc1d141cb8b7624aa0e4c8b11b99071e3208424831b1a5c0c641b7a6561cb20d8c08d17a9068e0e693f6802719940094199855e0b2a0cac0351abd064e7dc8614804f13ac013418f82c223ea0c6c6910cf1002e023800a831316ac1d891f2830b381462b417d85a224cc4d893711fc105be9a58b70827b0484099c341020d04860848bc32ac601045e08121026600fc0c641218242) (ReplayFast.packedGroup 6 0x18fc4d8828100de02dcaca91e7272d02de31f82d10d4e0a0437784192625020e9fa86a7272e0664041892d116202dc4d894c717f6085c10a85d1018212149898379081234aa05bd4c7065a566431f824d016e1a742ea424dab3222c410b8215090a02de4969397248e066405b86210a69012e13c8ba88093191437885ab05ea093402595390092451489e884f1c9a209c3bb92bb085a03bc20b437d9e1e2caa194c1bb051a0374183c76b07f909864868c0c838f18dc9ac8976804f14544324019838e3c340e38019004e1a9c0588851068209846268c6118c60d341a38acb187218fca3f8c71152a0ca2130c027016221241a081c700321f9c183860504c10c1e05888490fce0d04183834d0d4e0e1cb0d837d196d0e1e3538acf06fb18fc22b8329acc2041a183c455189d098663d8c892c3600a20e3c019004e02c442487e704c20d0480b94d12ade0ea40e3427b886210aa130c019004e02c442487e710a20d04a6594d12ade26f443f9201020e2a54a3f89dc838f5344ab791811379006600c8977004e0d0470a81c70a8a14fc083860508c1071e3278215040e009c05888490f362d3c0e340198a8e09844568f83004e0d0413d8018838f16cc35386d1038e1a8a13dc8eb11e2115448442618a8e009c05888490f3616cc327820706821b443188bdf22d640d46d986430c42098408b9517150a0c7c79f81c714b613941e18341069a02c44238acf29862b72130c34105e60b841a68ab91a6e2b3cb3a8ad0838f1a841708f9f094505ce196832a804f009c194414183ca25da013c0270a1e0484b0085b3004e193c7ca81411b5235f40e38a868283409409040278dae16cc13d860506fa009c0a0838c804f098436b85150c0a0df40b98117011a04841838459004e2dba1bec32d04f709ec302826106563e0c046812108b216a213dc605011a0984090827b07722e0c5c08b43068a0cfc23a8f9b16b109ee1308121165a02c442487e7087a09ec194c605011909ee4288811108e44ec42487e704f64924a79845706fa2e0462f819f27c509ee22b8b8284c309841948ab90652193c13d86a70ba639ba13dc0b1108e44ec4248801070e0f240f2827a870f07944c1432990fe098405888472276212440087e7070e10f41948b8307922e12194c0b110921f9c130887f070e10f4423913b100210fc5c98ba31e260ca45b8443f87922e54b0d8b728793155caf283c9225d10f65d78ba11722586c5bf43878a6e394a130c5772d061a9c3688e271806198c35393a50bf60c546aa40b184c21b6c35880b1049a1abc5d4971f16b9098612680b10db61ac41c3971f04c10e1e05886db0d5e1ac413c424d8dbe0dcc0588d2501620dcc36d86b1175e0d3458a86df107e13c2058c0b1049a254400d8373235a261a126c0b100363f0436f84f90162006c65b40b18dbe0e1c058824c870f10f42b78386887b02c436d86af05b510e627c94c0886b085c3274387886a02c605886df09ca0dcc36b83871b0110d61b991d688671a9c7ba407b80f637ba215c07b25f1109e03d8914884b01ec38a441b80f61c4a20bc07b2855104e03d8b36882301ec3e1435d80f60d72207c07b0e1d0ff603d874287f301ec91643c580f6486a1d8c461020d0d7e6268761189d0b76821904107c23a7a165c613002a1852048c09107a5089eb00966684073cc416e41d5a6663f620a0c61701ea4ba40a08006817b135c1d589a4813b1444148407d80fa0274195407d8de201f405e8369234619ec1c540bd8de201f404e80bd03aa035c32f95fd2a3a19f410140bd86661bc403e80c5017a24e20eace2b165e0b2a04ec6f100fa1b04113809d0cae095c0ea95a284b307340e794da844f171445f409d8de201f41af863b0b8a027406295fd18664cd4139841e813b027431d86c10186096204ec8c501b228a404e8227009e08721afc6f100fa39ac378807d0f620ebcaaa956308a62e1214dd37105350746498971706be074203ec07d068e559403ec3b107fa103c78b807d075e49943608459078a59541fc8989162d103e58c83fd87620ebc1fe8bb71aee33cc066820f26963ce46c643fd87fa29ac93286c1075e1164b2a8a8e87fb0ebc1d89265078a55ac1078f3907f227446718acd27b2332c2298cee87f3499436083af08b259549a58d88878b499436083af16be1164b2a81208763499436083b1279e0f142d09524878b0ec41a383af24ca1b049e78cef08b20f121d8c3c524ca1b049e78b5f07f204842d083b087f311641d743c58a222edc148954c819f0f2c1fa80cf16e6181469986af078a0b4451d959f108e1e8463f8c0505c608ac96f82fc87ef0f0480a43f5976e0f6e1a08c9487975554aa84073984e36940398a90878b0f045b943c3869a2b421e0c34d20350ee622b812087630d2c4cb43af96e60d0462943a58b6a45a47b183cb28390e8e8b493a4873f40ec20542698c42107a133c26d04ce09a4846439d850a37da028c36925ee18d4167805115de3f4c4a786290d2e3de2161c34109cd09be3608994810714ec97040818d82268203fcdad152608ac614407daad62e5203dc07b068e0ec403dc39d00f601fc35988ab0682235a03dc39d00f60dcc03e808111a901f61ce807b00fa0e7a040c39d00f60dcc137407dae3e01f203fc07b0db60e7203ed59f119901ee1cf884900f6))))) (q (q (q (ReplayFast.packedGroup 6 0x25400186cd0d961a3c41a8749180d02be04a8081001e000c366868f015e20d43a48e7a815f0254040800f00c61b3436486cb0d5602bc00791ab0422383c4168afd157a171c4ab40af8d1646acba38ab0812b000c34786312cc2020400794ca8103000c34780950c62598404040638d82018cad08063001e2b8a031c063001e53f2031c00300c6551c360958e80c7000cb4186c10d9a1b24365806317a235c45cf8c1d1b063804545406380c6000c366800f0e92150c34792f715c5018e0078cdc8057000c3478c028007018c001802b16b60d1c03186c100561b34a608393173239d40d8845916dd00ae0318003015e00ac05b812108ae0e4205bc02b00c6000c0578347068230e422b8278815f1b340318393015e000c0468e75187d02be03186cd07260d1c0018e7b000639d4ab4402b8d9a018c1c9800300561b2c35580af016e033c36e8849100233e42368633024d033e01580630d9a0e4c05780b708da000c36586c10d5639d40d886dd10921f9c24a811b023e0d041a3826b19d102de00180b70d82033c73a954d0361033e00180b7019e1b2436595831b3e36946c58cf1077e116c19f8c84824f339c41b899a823f018c0018278816f1a5c34c82c10df64ea2031c02b0d82018c5cf80af036209bc05b80ab179502de31d86c10d9a1b245e880b70d962eb42d5877b171e3c440008521066902be36086c90ce61852031c133015e018c360845717b102be3608995012a3e0c0404063815e1b0403140af812a1b04055864c812b0254360895c812b02bc04a86c10d922f44700811f08d6557a08fc6c10d96537a057c6c10d9a2fba04ac6c114cd00ae36586c100561b2c36081a1000602ba015c2c3034100961368267012a3d62007c025023e394c0018009042a21fc142800f00563ad42fd4051860e078a015c0250006088400c400f80061b5c1654003804a047c015937100de51fc167833d00a2073c72986a7050a16d470a8127000604dc974818f018228441c6838b059205442418167027a3e842a596c109ba1b7c4418f630a9a1bfc424800f10020fcc4e38459075e4d3c4f042cf804a047ca3f806f06f909ae341932d27250146012811f00a21b5c68d880904d5014608f86d7067a5882017d37125d2518a015c025023e01bc353802f00560b3c093846700a1075663083411701049e327802480570094327811f004a18fc2fe802f06d2073c7298285072a16d4015854b14520752015c0250b6a51fc08f863f0bfa073c3538285024e00ac1cf931304ea38ca1e2d4d5138e0f0e22c956e872b009408f8f0d005e18fc2fe81cf050a16d40158aef013238ca164cbe527ee312a015c669080a3824015402f87160e5408f82cf0592073c381870528fe160c0178085011621cc4ac841f12350e5608f802500de0a147df901e86fb18fc36b83c2823f009408f8f0d12ed054639e9390823f073c01286a7050a193c08f86310b6a3e44306903b09c245b43518ec12d8e1cf49198708823f0094654864f050a054408f431b9b6205a2151d279063d073e01286c91cea407a012c37d28fe00fc012836905462abc38b8f93039e1a3c38242a3804a0da4b8b82a3050a2c349cb8fbf0c210096a3f803f004a2aba13bd18f013609da0eac0031fa626ec6624025804a0df436b81d507164e5c590914f2bd61c12012c2a328fe00fc1be81d5063603141ca80a3004a0ee66348121011a115c5c4439586fa0a144b98549072a06ac08e8b9700aa07e21cac37d050a25cc2a4950306cf40e408e431b86fa2c84577809901ee0df41c6828500ca058403b811d112a06ca151c37d050a510c151857528d215cc59089e507150a8e1be9443050a2c3418d82a306ce520ca34809b1d9d0a8e36b837d161a0c6c151854328860e2c4c98ca48637150ca2183690716264c74a42a38546510ca3485730dfe036404d831a86fb51fc17242a3854640fa154c703096e2bba142d47f055200fc14289c285cb00fc4e14285850a15fc2be82a928fe00fc1728aaf03aa2c82172c285055251fc01f853d0afa0e2c1c6887315de2abc675809902c203da142c2e5077203046b182a905ca0df41dc8b0d01823c9c31a8b2101320a141ca43b986fa3c9c5778c5b0e0e1a642718fd286fb101c2cf874685cb519c01f89c305530aa4b4186d706fa14541be86a7204235ec72a836905ca0ee432742e58d965afc81982e5296e17e46cc43b98d961a9c81d861d0c4218c43318d991fae1cf48c1437d8d4e0df48108d7b1aa215e46de864f0c3a1cf46cc437d9cea0df436b83b907873d4c30a86c91b7d0ee670a86d71cd2006430a4387869e2d0a1bec5d30c9d0aa612d85391ca625da12dc47925c507c612d81f113fe281209cc34f02710a060b38a428157193c0558fe904e23f3a055c06f015509e6aae812083330df451c40b7967608ac526406f85a2483403740839d223a243798e8e80df5664a63863f125a02dc310806f010622c400a86a70b7206640b3816126e224cc20f82170dde12842a54199a98e0664168892d016e181431082a9287601bc00a813d01060dec33986a704c609e4a0e8959272e0de438681b5098a3ae4762805d01de0a2c22683c484f30b441bd867304c63ac44328e0300ba057c077828b272e3a646188ebf1c222fc467b83c4849b4dc44994199925a1a0205bc92d05a2) (ReplayFast.packedGroup 6 0x185a022c6a70d4a184c022868f0dd20e8435386a50c2e045414f85f7012a03d40478a5f05ae2c341968092812b02540148dd707ba375204ac045012a45ac35386a51bf6185a04ad09f005102061f28028808b02040a680950102011403a868f0d2a0c9c1c19734812b02040a68081008a025405a80c9065a3742064c6eb0d4e1a940f0861726e228c4b268b0c816b0204022832d1c724ba46e84095808a020435386a500d2025419681691c720784938409580ea17dc442854d010201142f891670d4e1a5435281e11462039ca8a93ac81271a9c352821b01c902060408c2c811f1bac37485b68103011403a85d7094e1a9c34886a5022a0b3416a821b11ea0c1433d808f0706024cab883d101b2052c04a8081146102567128e0d1c76390c71b84311611024e022838300521a9c10d80750d4a297c2fb81791eb628c407e80e706b600fc56a8a6304162d32047c075005219ec02286a7022a086c348868f0d4a1aa471c8a31007e2a2427b8e61011e180c72f8a5f07ca3742047c0450d4e045410d86a51c7228c408e84c11cc638a4a42859702790116022808f022a30b2047c08f0d4a0cd435386a9043638e45188a6f01fa0054b2e80e706b2396a022c045011f33b452b40458d2a0114150829f01a1011617a84a70d4e30b408a8a5324ea086c16b944f1c7e036c0a68d6d0052023c6e08dcb1b923714022822301c606e4229972b0125023e6168115289e294c71f808f005249d4375809507de38c40b281b312f5025601486a7043602541f58e3c812b00a46b6944f14a61a9c35286a91462038c057894b18ba059486c408f805237441f58e5c810300fc3538aae80eb1a9c35286128083010487740598c0a193c2e8808b0d4e00a4270916b073202d42f985f701fe45b402c8cc1006e1cf47698111290205b4260817529aa11644e34059803e53a4177404180520f74876402b82c64dc443b4029805200ac1d39496805300ac084802900561824ab7804100ea00aa020c029019200aa014c059005201045bc8af700822de41a38cbf241a0b443084059812a010462c402980b200ac352808f0c1200a4093834f010252e497f89e30a76115c4ef4081824e00ac04794970666181c0c28081147602741a7834d041e4d2c36186a50faa161484a933320722e5c6cd84891252087c76a805310863dba093c02b011e0326a4b860926962dc404e829109ca04845b7879901922dcc0938549032e263a093c05925fe00aa064c02b00b21a94a5c948e812b181c015408f8082564c04a81850082302404080c9008206fc0208d391a8a00ac3528059297234cc690829109ca023c92783532c7e226c7be40c9813a00aa04ac02b0c16023e02081bf005600a40208d39197a0aaa040c04118b23b440154041808202549344041824e00ac02080812ade32f41134081aade00ac020812700eb32f41a084608083049c014804100ea020451d4075808232dc01586a5068e32ec41a85a88083049c03a808f005204cc020408f805632dc0c287852add01d60158291196e016497f812700521a942d5815126b620d406485070a6e01d45b88dcf03ce023c68e4151996e00ac01480590d4a01040b38d1102a234c4a5c8e1282cf00a4020802b0d4a3e4c7094151805200ac0f3816e824f32dc02c802b0d4a182c093949705a240e45cb956f29723e4c0fc8053026f01547ae4127947632dc2eb94970056182c02c829125fe0b444d8829b2876082204ad497005619b40158a3b0bae3534199851b000102065ab8ebb107101d601582910a0e14345b8802b052213945b6877b16dd016631a8cb6805712ec015862f0c625b9a015d4972ade00ac2a18cb704c612ec7298185007e025430b402ba92e32dc03a956f005600a402c81851f061e641a0810708ae313202cccb700ea049c01580292ade12ec01f804901620164b238efc80b3212440087e700ea32dcab7808106820d7c6278059186e314a040c4bb00ea32dc09386ad2ade04845b78b791c1e16ec5b680a5186e2dca015c263024e1bc4ab784bb00de061401f80b101022124015834102422dbc2e48b6c80eb32dcab791ad16e212ec093815111720484425813706a60cdc9c9949716e64e5c03a822682a30d040838137aade46b45b884bb024e212c1a99497272e395c1d84127a92e12ec0079268823f0ec4067c3410f3102de8b584470b76215204ac32d298e1bf2040c4bb016218bc8c6914b12da2bec5788af516c20294579402b86be2d0200ac02b002a02540558080802b02540408f83001e00543ff4095810200540078094815f13dc21c4095a9fa0a5404a4099827a2a7ca7e85c900c50256a7e8a9f1cca2114031c38f072100560158081002a1b5c2a18e530c2d00560158063010219847108003106200542a18f15126a22fc08a80d91d3a026410e40638dae018a040c00f0655018e82f8c8b059500ae007949a80071a3c0018095001e00ac41a949a8057025400780030d1e00ac318966112f500ae04a800f010200ac03186cb235656c482e95f8812b00ac040806300065a0c36686c90d961b043558bd11ae202545c78bcb16762d4c1748188812b1b0400181e513410206001868f18060204007806300065a0c36686c90d961aac04a80af09ee13ac1d7804b08da02dc8d5834717ee33241718188816f020403180af09d6)) (q (ReplayFast.packedGroup 6 0x1092048c029283e00a40488212815b306c55f89a908ae3e0c607409181fa081c00e8091020221243cd88470f420394056834f0206552ca7e8117071205a41a9813103b1040e022801d2cc226a2056c3bb0dae0074064801501220404427882710921e6c07e820700ca145426384bd015a03ce34482e105c603fc60d8c1f25763062056c86905e5024603280ad04020194064801d002a0394014809104260abc27083a52749024602286d700ca032407e80ad012216d401480f3003e040c10982ef158d02460228029006a07d40fb861519ea024410940f380ca02b4064834f01c6041428484c102ea0d1c4ec89d308ae273a056c0fd040e1b7c42480a900ca03f42e8801d015a1b5c28a8045022e05a439e84be815b0dec1a7801d002a03f410380290b22142459883410d16045c0b492831e76019407e8207003a0054598868b005202b43b3875d25ce041416e40e581fa174c03240a9845e1a2a00ec0fd003a013c97480a922b2039447d949a81cb1b5c19a800f1b6d007600e80fd015201947ca81ef12ed015602286ee803b02a4032801d01ca25da00ec06501921b5c014801d0c62040c2828865279a0abc30a401d819201940548029001e015400e8e530a7203cc09cc6d70192064a094cdd90361007600e91df01f9015600e80c90dae00a4282836310c90076064801d01fa019436b802900aa11dc7238505024a04a40228f81043218540fb895e82534f3443284e114220214b7a941f1c5a13e449b40558dae003c05480fd02520152079c58517e207c407981fc825301140148479279a2504130916d02ca07dc36a91710425015603281290051007605480fd00ca00a4010801d0046570c02a8beb1956040c00781298b0a04a40828bf0825304e40f8410380ca1b5c0148335020a084a054c0651012040c2a380fd02523a740d6938b04b602a2082ceed1ead040e03280c9005216847c18fc108b22b62080c01506e63be436d40fd8c9e0192079c34f08b20482068c3c329a9033e29d80068193019405580650dae032400a80ce8193019406481c6819f025c4bb40c981560192051d371042501f60de842a80cb028c032807d0052032402281350e9220d455d86b302fe392478e8ae2819301f43a480c9026a4c94014807d00ca53f41d684f7026a0324b4180cf02fe383c66b80d1125e3322068d6830a120dc41ab9110819f1ab43598c00819300a403e8065000e028c00a94fd09ee2ca43f68851236e44e460040a3872e01f2050c6570e0101f654f806580fa019401f8ee280fb019401480c900fa028401f834f141a114c4f740a180fa003c01f8065142e00a40518065019201f4050803f019e001c19c8029069e116450a40cf89f246dc423913b007e116449286432b3254a2051c0c900fa00fc82440a1807e4124057800f007e285c8db8847227619041a789af230e001cb40845906a64e5c50a407d80ca00fc03e8029019202841b386d7019e02bc05140cf9b2a0d2430b40a3808a00a406491b7108e44ec42487e7014200fcb73863b00e652e46ad94c10f16001a050c6d7014602843bc86168193059c172407d801e2f72032c00f007e2f34014837310921f9cb73806505c901ce02282d10c762a8ca5c800680cb011431793cb26b252e42a48b99000e1e2c5c440538c6216240644007879601f403280530052001c04e84532981001e003807300fa01940148453151d001e03e8065000e00a42298c2480e7019401483a900a6001c199838d019e034416886090436040c03989cd2121034603e80650052114c22a8da0819f019402980070052182c3038103000208ac22a8da680fb014c9f680d080cb034406783111e1a054402980d1000e01f4199924f03be01944bc81a50e2d038e1098028819f014c0688333298e58fc1e08b84800f03440038f0d019e39640298007019e17140148455068203f2067c0d100a6001c786860b00522edc22a8b84800f001c2eb80d100a60f2c01486112c7e033c5d98b85075635d440e87ed01e62e548c080e281e700a4067800700a603441e585d70c2258fc5c289c908a604f2067c05301a2001c2eb86112c7e0d046488c65019e31d440683c0819f014c1e58007005204049a58c80800f014c003860902dd001e1fa8053000e181c0b7400782a2011406880530796001c4228673065e26cc1c68d85019e0412003c0530ce60f2c19780d1136603cc13b800681e70f2c029832f01a226cc0c2838d290603cc3424185958200a20bcc12109e6124a082c0290b8a014c22c810482cf011441a405382ce014c78b4167867e0d1c5a44053808a06140bc80d10312014c2a493cb07b5014e5dc8167007e1714068811d06ca014c02a804f065a0c6a0c4c18502f22ee40b3803f12da2eda0c2c04502f22ee40b385c501a22c342a493cb163105e63398bfd02cd05be5da83411925059e0a883f702ce03447c181e502de0d041da8c6482df03447c18a2482cf01bc1fa415199220d045d9412788aa00a208ac045095d04461d68028821338541c085b508ee15146fa8d0e81fb32443058c9481cf379409640e58c7e4d6a071d34b1745034606883412a7d03464df834f16910326b6d9730816b5a549c182f6812b0fa4014407587d600a2022cc2d008a1ba433f865500e9024e1f78028811f1e5c1a382c4808b011435386a50cf6) (q (ReplayFast.packedGroup 6 0x3a6407d842280fb07942c8853707163f8c20596c7186210a42598eb11c06228c5f8805d27560a2c03e40e58b7617bc2f6838b06a644fc4c340bf8c6203f48ef931319ea21fc0e3840a814b029400e802909ee53f2052c6d7066a00a405280e5283d029607e803f0c0a00a436b83350dbe213c3bf80610362081c2848105042601a49b882551a2a115415f8b5881330d041d8408d8ba21b5c30a8f8123be03cc00c40898012270a039c009155d018e0048a9e807f002403980bf00e61ecc0318089002a1b5c04b80cd007e01cc1a08f608113018c039803f068229748d7808c80e701cc5f9808900e63fec8d780cd200200fa044c009148d01ce0048a47007e022451e8073011b115c0664073802a293c01f85911e0246dc423913b1ff225bc38f8073144102267fc896f00c73e0c510403f807e04845108a3702ce29a201fc34114421ecc0b3810680130224a4d800f00c602c442480891002002401f8479000e11dc34e846904d618d441f94d51a86272c0bb4089801200fc046826b08f211ec34e8635061a081201fc00904d600fc41f813480e318d413f8071050500fe01f800925c6526a01fc08d023a00fc0588849102e081c2e78049875600a201fc04904d6022401f8009001e023431a825f040a0264077811d040e45140bf409980120224135808d0092003c31a825f040a151c2e2823f023902260469045011a2872004c00900c71d2413581670269002604685c50162212440b87e701320754044800900c608c40a7878305e204e45a34063801201260468062801309ac04481d50162212404680090092059c1c389b88093075404c808d011202c4424881704d618d400a800918da31c40248c6b043a081c2e783b30b9616b42d786870b7623b43f385c5020e32b40528495000e2d0c82281190a7a103c19687751d3a084496a8000843b023408e400984d618d440b85c90f06041c103800900a902260ea80b11092205c046826b011217243c1820720ae059c09e408984d618d410e837b0132005404481d5016202342e286d704420d041a289910362059c024813d1716317c2dd8b83014a001c08e8b970a7a3a740794221802a02341a08b90843b02640ea808d0b8a087482e833f0272339210ec08d205d075610e808d03a90876a68809904d63c1c0b384572981026611094fd013202c44248817043a081c110808d04d61e0c0c98c6e843b088405888490fce00a410e8007165253f210ec26b011a087482b4099811a08842e28098844325b4135417f98d60d045c5408d8dae171430b826b04421904046827504e209a433f408d84d605fc0468221016221241038845102e40c49f282928443088413588452935088613585c50dae382c4998221083237ea0e4d333196102360e4808d29350726422826a811b09ac10c812103920234130c459005107260bf826b043204840e48bf3000e09b413083531a5d09b600780b110921f9c5d08b29005105de4d18b5502ee2eba130c0b1108e44ec89e91c52a1a190c130426b8656171458681a112ed08de0d280068467152402a42118162212440b93e5109e1c743bf82f5046608dc15a82110ced099e296800684cb0bd41ab8ef6827304e436b832b0626026209cc32b04ca14040a685090da64b3400a86ed0012150ca679039172e3aa40b58011027225d467f887c834315240d042618b9a001a12dc50b126218ec45f8055118a0a6c3e3424f875200a2117c4e90051088631c8054843b18ec0d242198c82150402a4211851e0a64127408f8bd617d4047420ba1fe43ec28c90408413127c4bd420190ca00a206cc0d9123258e20fec51327da0cea022c045059107e6022903a83a301140e841f1808a35520f7c04510d9079e022870c83c701146a941e1808a2ada0efc0451ddd076602292f6839f01147a041c7808a39ba0dfc0451f75044e02281128367011418541ad808a45c20d2c0452971068602292a2832f01147844193808a24d20c7c0452ddd06260229314830b01142b2416f808a4f2a0b2c0452de1055602296e882a30114b7c4139808a24a208bc045124d040e0228ea28203011496d40f3808a2b22077c0451141032602291d2815b0114a1a40a9808a4d52048c04522d9023e02286a280cb011434e853080c3011404880c901fa004400092e90dae00a4030815d02aa435c83590fd1f8e01e414580ef07ba4dc430a80c122063db42f985ef291a105470d96f905ee098c047873880c3007404881010dbe21243cd80c901fa081c032806102da045c1a680a92a960d3c05694c080c303f4048807901b61b5c064861526e2007408086df109e209c424801100024ba4027820700ca00a40b18515094e03cc030813907ba10b4833900521a603ec0dc81028273435483490071ed20a2c07d81b9082211348144061808a1b3c2e88341158e17bc1e784c100c20e1410083b081e71e6c00a8d0b01520bcc1dd84bd01e504061a0810082070a2c208410181ca058c0ae80fd00224ba400e801500520404685807926e20e341bb80410206434c1ee90d48207000402e810307ba10b4833900505f20d72081d0f920d2401c7b496dd1add04060728509027103962c880fd0022000402e92e9003a005406480650dae00a486b8079051643f49b8861501b634547b6906b082a0f7488185ef221a386c2188d690eae) (ReplayFast.packedGroup 6 0x113401440ef87c600a2075c45d0051039e1f0802881cb0f9c014406b80d600a2070c3ed005103661ef8028817f0efc01440b389da00a2058c4f3005102be28b91da800f14bc00340ab8a66001a052c535000d028e20180068143060c003409f8812001a04bc3ff000d023629e8006811314dc003407d81be40a2037c0031a11018e17681e080a306fc7df404584c20482021c02906122bb45f082fb17d1000e022800306f60cac022837b00a22034a7e4003808600a4305804506f6014401380630c765b24003846d00062a7c16d83ad0eb256f2001c00303160112031d395008b010c031866d0089018e0288063101a2114014806f0b0218ec0d2800729fa11b40138003008a01f45b28b59016605e203ec07d2302149c672407d8fd6206c1a08073988a194c61c406f8c162a7a031c0450cda0caa028c0510089018634e852480a3132ca4d404da0d21b9483f4045808a010c36080270a160744026860b0842014412d832a80ab137c028c1e72ab50116026805100861b040018044809b010c148851100861b04148804d0dca00a402a95fd26a21114051841e80ab010c3608b2f009a0a4437282a90cf60e32026c04d2a3a010a026c0430052009c597805100060b4416a83051ace0ccc33e929723460da402a854b04264dc48ac804d0511014602186c10c5e195c050806100a21892030c0430d8202842bf825711a61ebc34e806101b2055470b82d32a39018602186c10c5e3e3c02a40459f2e3b7c0504043801200fe0308058804f009c3048058804f336c3048008800704540fe8003007e009c1a68042804f07f403081930089000eb4181fd081a143c00188310c5e195c013902b04ae3e8c0308154804f10340378063004d01be206968300de000c089406f8c5e4d6a013d6830c323e5c418802680cb114c01440639e16000a030c2d10c7601bc31e867e802701bc31d8013049900260048b6880b300244ca405380122682022c0092a61010e0048b04807f00245c7402f801232ba00ec0110501003e23c80068013002400e800e804f18d412e865b1f45003e01380090c6a018cb7382d10342069408e836706ca027c09b4009801e009c36b8009012e01ca00ac54902dd0026004901e801f003c195802703860052013c08912ee007600486d70156185200cc0eb0651004e9b892e90739002600980271c960024009801d0031009e00c8219002601ca00cc01300122abc00c8013108a022200cc01300122abc00980090032004c00483b8803b059c4e140198caa566454f40138b763854318801d00320e0400980270c9e00bc081810114220c7c7f19279009e1424100402f803a00640098e150d4200bc53d83cf0a125c1a017c4350281009e43f80138c0a18c400e80190da2004c3278027042e00bcae1847f002a16fc01f85ef2d4e05540b98058807f11fc36b8051224d00be009864f004e085c01180210c62007436885bb1fc60c7c7a38db2804f004c3278631003a18142dd8027005e023415140278c9e385400c80290162212440083810b761b5c00d8215142204f403283cf2cb6065489383f3000e15349a7845319c1004e00e8019070216ec0098435004e17bc0fd83811c2a00dc096965a804f039c9d24013803a00640138015002618c4368803f09a2296c8e594e9029a1a842c58155246617bcb53403f82e60072017d1df0c9d009e31881d30211007630286d70052007401780af004e0cd4030812108b206c2013c02f0c0a0f1401f80fd005e007400a86d7008609c40138f430715009e01f86d701fa007401786051f06010c138927b0052005405780531fc6011436785ed0252009c9d28061081605840198f5c808b00fc7c18fe301fa1b5c00e802f0c0a010c138927b042e08542dd807d039e0bbc0c0804480fb00a400e80af0dae04a4013806100f2058406080451eb9014e10b82151c2a16ec29e8175024606bc5088fb312a60edc77640439f0618c470a96a7262633d4b2f86670bde17b40fc840b0af601e428a8200807f18c401f823312ed00fe07e837b005e007436b803f00865a9c98985ef0bda25dc9c580290a7a3a7455a81f70122065c295802726e206ba028c52300a9010e07e9279009e07d4417927b06f600fc017938b00a616eca5880431dda11fc17780fe808700a400e80af002a1b5c013821304021b3c23f9571077a190c2a68723130d00fe31880fd040e007436b802f005202bc8ef803f0dbe213c3bf85bb1fc60c7c0fa927b24f220bc02780270426080447384a702be12cc74c819f037246943a9876914f2076c12a80e11d0100be31880fd0b7600bc7bf8043283202fa021c6310b7621fc0ec82710a6e5a9c989831f0bda07e2017c63101fa16ec0298029003a00fc05281e506f6164400a8e1500fa21fc1c681d90a6e0e2c7f180e50cca199c2f6843300864c4c77a802f03e2036c0d1820109663ac4701815f0b3a0174145824b17e237a421780508087098c014927b23ce0de403c8efb268a06d402140e584c600a470a93a52d4e503c93d8f4323ce0de420580791df64d140da8d050087239c2598eb11c06010c435824b1d0101f607e8053003a02940f2938b23be1c6405f927b24f2013c43f80fd03ea07941bd8029003a164400a80e5274a01f4a0c918b01a6035c2d1840b0ace4c2c47384b31d62380c7ad81532756)))) (q (q (ReplayFast.packedGroup 6 0x8a60068a6e844f00345f04221a9fe002210ec00d2db108668af8008842f00345294215801a4812109d5a3001108462ec8008841351140044207801a46fa102d1a3001107f6289800883f71b8c00441f98dc200220fbc6c7001107d6361800883e7003467d41f1801a275a0f7c00d187107ae0068ce483cb003466641e3801a2d620f0c00d19a1076e0068cd283b3003466741d7801a26320eac00d13b1074e006837483a300341b841cf801a340a0e4c00d06dd071e0068b64838700345b341bf801a28e20dec00d16c506c60068b6a835f003459541a9801a0b620d2c00d14d9068e372800883431b9c004419f801a2a820cdc00d15cd065e0068ae8832b0034572418b801a2baa0c1c00d15c106060068bf882ff003467e417d801a26d20bcc00d17b505de0068b3e82eb00346214173801a311a0afd0631669053e1568008829b0cc40044143801a1c7a0a0c511001104f6090812b83fa002207cc00d2cc659aa003c0070156110407c41038bee038a051d43f001102762858008813300242da86310c0e182c1fd85a4809300345384047805e006c6ef403f801a526a01dc00d03ad004ea7e800d80120ccc006803f0f660024009860b008d004e009803b001a184404c80a3130a00fa009c03b001a00fc04e837b041e184402486730206086c81c801305a23aa47e18ecd14fe434c01e82c70001040e01f820f2122012600482910092044404c810302c64dc40ae904b1f523d241148fea820701d475740a3807605f204cc03b0c22086c5cb8013054a038a028c0ff1f8900ee01d805080d758a48bf40518012182400689c6808f00344e3803b84c200240fe803f29ae003608181a1001a3ed4004934b071a068401d82df25d20e2415081910522011c0ac8db0808f0024071916b052252946ee8001008e48849858607172d011e02e8e2d008e01ac03a906721f6401488090ff086e06e414c85970855011e7528ecd1cfa3a5c50080470372135201dc00d034200ec0b38099007d00ee1c4838d054200348ee8009071a0034af7805101461b0c9a5803b28fe078c071403b801202740d08051071a0034af783891316064401f934b074e03e4071813922d6133471682b70076281c40390928147003430840518012181c004838d001a57bc9a5812c80773b547578ea5140239f40de851c801b0024b1f803b071a19f400494c726960e9c3058003046e086c04e8a97027213340068a07212a5304b228d908077531c004838d0cfa493c1d3860b04360a4437084a7013a1824001805113664bfc11b8a97014604ac5bb80af014e038c09c81b3099a0c5c01d413984364244833819b21fd04ae18a93db0366038a01dc4a7152e2ddc05780a702d2038c01d81a922d6153c2ab8e2d1ac1029e9b89544814700241c682d5249e182414883d906c2038c0b1944680a300241c6924f0542129c304800305220de47a183d901c64dc40b18066807f00241d38121007e0144305822680a300241d38121007e029c1138009013a00fc1d3812100a201945c040518012182400180a3074e048409c829109ca014400483a7024200fc09c8c0b00120e9c0908333007e0a44272917f0fd6206c7958065298e2a92053c0090146027401f81390522139451e8a41147e291c8bf87eb1036029c30486531491029e00483a70242098406640a3807e027405e8142807f00240538009007e2114b1f8ef2807f028c01f80d92969028e00480a3014f098409e40a392ee00fc0518bc90f620022051c0090146029c4bb813905221394305887f1756267c5e78bd70ad6048435d8553019e04ac3f887f30fce200440781eb27c5028e0048333024619b40514123801207f402240a7801200fc04e8b990c1621fc0228b9c814700240018d4d014e0002028cba7178e2f3435b8122807f002401f8d5912ed00fe00483a702420ccc051811100a2000c09c80cf152e00fc87f40a38146014209ec3a70241028e004809d0666531c4bf405180120e9c090826100120e9c090809d02720a442728bab173a11ac08884930fd61f9440d913b027a03347958ab31ab201440678bd723f6028c7fe413d8b8a1842091c553024504e69a58008813b027400441378006184209ac065024e2c7a096c3d901c5042688080ff220d041e1308127150103861eb80e281b3181c004404b809630846c98d9711be2a3202cc05901b23b6c070911481b303640738edc80b3444476c80e5221d00be2a3802e80a700248af829120ea0c2457680b3220500fe2a78551175d00be19d800980120164084802f007e0d04029402f807e00bc1308106825702fcae3412981a646f2092c0b11ef9028e1f9951b014501c6058925e80ab082c03a8e4080a7048413081b0803746b4029801b0a064eca00dc129025611dc24f80550d8a140c00d80710c76353c8ea88bf03de055c5f581e709bd01c623b8503026a01c4096875e80e311dc362850305220154094813503920f3c54d8125025616f40b280ad00e104d630880558c0e0152096c157288904a6281829108ee082202ac5030d8a475423b801b1c8e055c02a84dc803737ac00d8058824702fc862411d810a38ba08cc0c50ed9045604681d88227035406280cb03e504260b38052820b1d04328410382020e9c0294101a7da059c02c402987e200a207fc3dd005103f6225802881e7) (q (ReplayFast.packedGroup 6 0x1c01183d91bba06cc91080cb0632193c30880250cfa0102012c05b028204ec33f8cd50c76133409c4023800a038a010cf2904c9001e002812d001a035c1518278800b003402d815d031a4dc400881f7000a088419293db28760bac1ec8d8711ba341c012801f280206540328182800b001402d937102c6015c01f4005823e012c10a805b054600449b8800d02ba4564010864f2b4e000402e886707b2081c0b1814105ea19cc03780d3036a019c0e6802b000a008c1318eff01da001c33d810908760a64215807b0489001e02d81410cfe393cb6a80070c4238b410589eb022227ba011c00d03ee0134011813880970044327862f0c21008e0aa802512d5004602d800d0046012c0ae915900220854190404b80960a9415880e307b2035c06a804f023e016c910916b083a0bfc067936d00a9013e00681d304f1008e01183d7009e038a025c00d00b62e5c0fb9333003a0382006c05b013a01ac006807f0096038a03fc05b001a0564941806b00fe4d7c0a980d501c645ac1e9839b00aa029203fc06b001a043408781ad01c501ae006815d00b5014e130806503b5012e1eb83d9006603540a9404187b2031406a80b6807302340ef401f85ce03fc025400d8072007c013803f0122096c06c8121001a211402981272d1900360d4821b04460034846823902fd00360d4821b044600348464039828600e400f803f0122009c130806b01b2010442281a900fa42341a38a2680d7009c1a387988083211410d403980b600e40a080128073007c01c814300b602740f5802709ca036413081cf0222083c0354039803e009c13081c2803f007c02d81f901c6079c04e83d6806b01d4869401f80b6024401f809d02c6007c9b88057000600d401c80c523ce0f6413a80408073016c0a08091007e02740b1801f26e20a9402b80352982064403c9159004200e4120800100fe591480290671ece42440dc95c526c900d60018065006a456401183d703a2026201ac065018a479c1ec8098803f4dc400f80c30486000402b80350142041c130823d1ab902860668d650456304a01ac065024e0d44066401fa6e206ac8ac802307ae007c06a825900ce028402b885d1c5a026200fd159003e4dc4051400b806a009400540a3821606aa04cc0ad0081002e57f8261160500167e2800500163f0a04ac971146902460fe805a80fb1d14181405f811a02aa02dc2110341002603c804f0012087a01ac065024e04d401a817f019a0ae48694053868e05fa025d0ed21a60dfc8334035849e0194a60401981f22cf40d84009806a00c4062802d01ea03c40048003054a009c1ea809123ce00640b080f7014500660d086990032010e017849c8033002401380c50122082400191e7006a0f5415280428013024407b802d01e203d406d80c3006a012c095821904da0a4c4ac858902b6014c0048019012a03bc2cc80b50242530480c805b1f7a3ebc1bf82f90301016e0dd807d02365d0c7af925901b9006600c8f851e3e408c02f8ffe8033016c04c90a51f623d4400c90be813306ec14b82f901323dec7ea96a901fa01ea04cc0ff01310026060800920c23e947f39053085a0a340e280fb05f2106a060c09501de41da05ac22f01665302029c04b006a030c149895901820724044404380860222025c0c10186072407b802d01e203d406d80c5006a00c4029816102b6012c06c80a3061e0f4c4ac84a701e6040404a90131f9a3dcc8398415016904068888fcb216a3dc4807906f2226017414c819d0372166413d40f3894e089c155810104ea02c483c901d217a03cc213410182023dac796823e8147022411382ab013202c4117827504de04047b5811d047d02667e8911d21ca41e47bb805f80be0066216819d00310226051911501fe4442025c02d00a6056c0fd80f7018a00d41ea861100961dc42d3808910ba0262051c09501de443a025c0c3018a03040e48daf0b1a012c83a8227055202c489485970011014e01080f7018a030401a8031014606841e9815303ea05b409781010b1a014a136c1610431014e10c80c3042a09e4029804a84cb27b4032826113e105ae01784a4823b220c077893a81ef00b4017849d094a1a640b081a0812307dc04840ad84ca09b460a402d818a00d401683d5040100b601680ad0c820972056c02d004e206408f4091829a0682016c027018a00d4018809104020f4c267801b015a06a407b802d2392329c0b5402d812200d4062820107a625640168031004216f4b898624815b00d410089591bc902060408008812300fc0fa80ad0122097406280c101860474141404b83a209d42ac804a855b006c017849d008e11ec12842ab844e044411b41d98026044412781d882f30d040bc400d801a0af2026c00d2b3500260268008808700340214073801a01ca132c00d04c90aa60068aec833300340cc42a58c16002212cc25900110a8e0068d3e853f0034ab3425184a2002214dc00d05b50a560068b0a852700344db80088523003470e428b801a36ea144c00d14a10a160068a5685033534004427f941e002213cc31d001109de006875484eb00341aa426f801a0c22136c00d06ad09ae6b3800884d3003454f425f801a3c0a12ec00d0655096e0068e9284af0f1c004424d801a498211fc00d134d01be006806e846f00345f44233801a2b12118c00d1d41) (ReplayFast.packedGroup 6 0x153413085a50241006e5eb82bf0361004652382bf0379003e02981e5024e05fa003c00f028200bc25282ad04da001a007c00b028200bc00e859103a2006c24e84a5001e004454b907504de02cc2a78ef100ea449200ec50f0242143c0994017804e000414d40159e5e06ba004c34702f10006000800900d2001a004c5d70c860e8c3089169001a18bc01186250c5219fc34f81cb004a09cc00b8db1007d000632185d7002a002c00483a3001a011c0b8803b22d20034378862f00461894314867f1e221a7c2e081cb053a0094aad8147002e00040a5960904e209cc0e085a5010636c40c380b1012a04fc4d640098de2002c004800d03a20a2404440098012002c00683430de207440448237041e03e2004c01d0c8a005400580090de22fb4152821b0bae3cc400686431bca3f740e88059162205ac1554009801a00241528bec803b002c00a86490c9600342eb80290c223d4c00e801100024dc401585dd01de4222014c029002200049b8802b017e03bc8278fef1e9a037c209402b9f5641347f68f4b01f6037c0dc841a8053175c00e91330482090c0ff802d01a606da012c62f042202a433f821707a9008e1ec88550225007675685dd1d65005600a801d0c8a070c321801f854a06f417a86b50bae1bc40df8199003e067c6f2824103a203e40bb87bd001a1e9c85b882701de258200fc2a504c61df46f9820d0436039c072800d2135005600e8645067e0d6417a85d70de252ac12e863502ce0484739816f002a02341018a37152e15440e8893c802b006c0b38121054a00540b7808d04d202f40928b44803b0d1c00e801f1c02050a00fc00d08d2007c0218012803f0844006801d0b56190c23581eb003e177415388150046470200fc46b03d611a4108800d0b560b8c35a85d7004a0a9c2f1881510521c8417e830106b604c400f894d2ced009623784710b8a0174115822d0222470440e881f0f9a1fb43cf80250052126c074803d00da103c3934025891a02c4aa582290f66059c0d24023803604440094021822216ac117868c803f175c039401d8c8a0d1c13482a5068205ca000c15b0001005e0ab800080230584000400d83460002005c14d0001001600281e2800f00040d18200800b115c0e14001800204ac0018005010a022c7648e2d126e098449f4005801a0004008836b00b60274002826b0bee09441e68033073617a40c48d2901b22e5c003805b02820004095800326e20a4466a81691f6a026c65340078002016c04e800522d604ac001841f023d0016071800d0002004402d800302ba4dc4012800501b2008c003800b0ca202e458d400b801a000402d81410256000c005861b0ca234ec331831500c2023a003c1050001001602d800d000200441b6809d025604dc00282130c9e01e408c8001000a084c9b8805b0256058c003815d013a000c00681f7029e00741938c2f012e07b40538020800b000402d815d001a06340028003004a4dc409b812b02c6001c008836d03ee005c433832705d6007c03b80370c9e30bc0a884010c42027ca3180af19d6008200fc0790c9d005e0a7864e8023016c04e8001001a07dc1028ddd0022038c0ae822103d2032413f401180b6027400082051bba00342f8832102ba038a003c0511f85000602d81fd00010016018800d03ee045cad380628003001c5dd800500b6004406c802709ca005c75280010bee020200bc02b002e001402d801101b205040038027006a17bc76b801f1d8619d4766900302220a5200fc00d00b600142f7809d22d6001c01381f705160a142c6818503ba52dc00f40358022038a015c011000a009c06c80170003016c04e8001049200ac03a80e307a62e5c848402b8002092c1458034802f00140088102800f005c015805b02b20014006801101b202740fb80e322d617dc0bd886702ca001c0e6801f803e0292003c00d000201740028011004e175c17a81d3049a0a1c6248cd5046a10bc02480cd0eee001c07583f88057016c00b8159000a003400881030441005e006805b002202740fb8169002e0c5c07182a30309005e00b800d00b6004404e800501c645ac2fb832300be007e02d809d0022038c8b58a9700a9005e006801102d205140a4800500b602740fb8017034e038c8b585f70bd20c8c0578267025235ac69e80c6802f0c6c008c005004e00340fb805b002e03640a0815d02c64dc401280a700ae021c011802b0bee08ec005829f003e07a40ec818f04c60042005c27d001500ae00b805b02ba058c9b8800d03ee2ddc6e38220802f001406c802700b6050406890030056005c50a811b1791005e002802700b605040689003002e04440208ff30241010602d815d013a0014013800d004a03342f880010442081c10a952100f20892015c005004e016c0a080d12006058c06c8f9d052a04447e14017800a036402d8163002e021c042808b10ee38b420f8878802f016c002815d004e0034011802501a2005a012c21d04620a841104023801a07dc02d8b970039005e9b880bb000a009c066805b02c6057400b800d05ea42347db90591eb23fdc3a29384802f001401380cd26e2016c0b1815d0046005c03e4023801a0bd47d48feb212e412c07d81b908620a3c20d400580b602740024011801a0bd48028fc31ece4e1483340078aaa156c5464005801a016c002801103ee))) (q (ReplayFast.packedGroup 4 0x4ebc26c401780060124700846d0ec600e44e54015800a0b8c0104005800a050a008c81723810016002801101b20a6a008c011001a00542d38543138500560088015008a2f2200ac00500220a940138bc6800b04f400282a504c2097a002c0050bae00443088003179a00040058b3502be0d64aa187a510c21a24311401184ba004412f80052956059c0908005067e21149f8401180060044a7a80048023002c003825d002e001401380152a86217c43087e7104a1e1c5cd8111002204840b394aa8023001c5cd800500e20d2c08a899c800b001c0df8005033e004c00c81bd054a03640e181a9001a0aec008812b00160a0409081990162429200cc007003206fc0098111000a067c13b85cf103e1e042e2821b004e070c0d482bb04ae024c12a40198b8a071c011813703610016008812b0242000c002884503ae0d140bb40118362004415281bf01b2071c0e1817705660062008c011036206fc0de801b004e071c000800d001606bc0cc8787003e20a433d85890f0242940498252802306c400e8025038e002c0138011038500960de8023837e000400581af0f0e20a43908ee502ed0076152801b8246070a00cc00b035d00460a1801b057e06bc06c8011003205dc1748675000e004c08886b9003a1e9412385ce803b003440a913b0dea) (q (ReplayFast.packedGroup 3 0x4002834103dd0006093800500060004006834f27ba0752000c001000a009c0038193069a065a003c001000a0d3c0f840038002003c0018065004e0782001c001004e07ca000c0030002001c002834102e900060018001007e0a947c19547001d000e1a38004800300041a680048003000456c812b000a0d1c1308194800300040038005054a000c5ee4001944200040058a9c800300141a68005000e000417a86f10465000600082e3045645bc46f834d03360a940c54007800e004c002801100160022008c005002a04442eb85c50c22005c00880010d7a0b8c2d5882310be177caa183bb03d647cc108800d08d2) (ReplayFast.packedGroup 0 0x5068e000412e8845000a0d3c1a0817c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36654 : (runProg 6 (evenMask 217) (s36654,get4 s36654 0) p36654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h64 h76 h80 h84 h90 h93 h98 h100 h104 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36654 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,Z7247,(R u1 Z4 1)⟩,⟨(R u65 Z854 65),Z5022,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1903 117),Z5442,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2659,Z6118,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4099,(R Z7471 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5141 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2123 121),(R Z5551 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2939 57),Z6724,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4396 u93 93),(R (R Z7747 u28 28) u98 98),(R u1 Z402 1)⟩,⟨(R Z1365 u28 28),Z5262,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2269,Z5637,Z2269,Z2269⟩,⟨(R (R Z3258 u125 125) u128 128),Z6890,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z626,Z4928,Z626,Z626⟩,⟨(R u30 Z1620 30),(R Z5363 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2444,Z5773,Z2444,Z2444⟩,⟨Z3515,Z7037,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3784,(R Z7271 u98 98),(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5059 u84 84) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1973 u98 98) u104 104),Z5474,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u117 Z2761 117),(R Z6262 u98 98),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z291,(R Z4206 u100 100),(R Z7568 u28 28),Z291⟩,⟨(R u71 Z1163 71),(R Z5195 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2186 u98 98),(R Z5570 u93 93),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u121 Z2963 121),(R Z6771 u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4478 u100 100),(R Z7802 u98 98),(R Z462 u12 12)⟩,⟨Z1388,Z5296,Z1388,Z1388⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5667 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3339,Z6916,Z3339,Z3339⟩⟩,⟨⟨(R u30 Z666 30),(R Z4950 u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1704 65),(R Z5381 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2503 u80 80) u128 128),Z5820,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3572,(R (R Z7074 u80 80) u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,(R (R Z7354 u28 28) u98 98),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),(R (R Z5079 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2018 71),(R Z5514 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2818 126),Z6386,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4279 u90 90),Z7627,(R u71 Z320 71)⟩,⟨Z1203,Z5215,Z1203,Z1203⟩,⟨Z2220,(R Z5595 u100 100),Z2220,Z2220⟩,⟨(R u121 Z3045 121),Z6822,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z519,Z4554,Z519,Z519⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2388 126),(R Z5696 u100 100),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3385,(R Z6939 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z719 7),(R Z4972 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,(R Z5400 u90 90),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5954,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3644,Z7127,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3883,(R Z7440 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1070 u93 93),(R (R Z5108 u84 84) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u40 Z2053 40),(R Z5532 u93 93),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2860,(R Z6554 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z337 7),Z4346,Z7701,(R u7 Z337 7)⟩,⟨Z1235,Z5236,Z1235,Z1235⟩,⟨Z2240,Z5616,Z2240,Z2240⟩,⟨(R u116 Z3105 116),(R Z6857 u98 98),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 Z586 76),Z4666,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1584,(R Z5345 u90 90),Z1584,Z1584⟩,⟨Z2425,Z5737,Z2425,Z2425⟩,⟨Z3446,Z6988,Z3446,Z3446⟩⟩,⟨⟨Z782,(R Z4992 u100 100),Z782,Z782⟩,⟨Z1822,(R Z5421 u93 93),Z1822,Z1822⟩,⟨(R Z2635 u52 52),Z6030,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3694,(R (R Z7192 u28 28) u80 80),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R Z7253 u28 28),(R u1 Z9 1)⟩,⟨Z873,Z5034,Z873,Z873⟩,⟨(R u117 Z1914 117),(R Z5449 u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u116 Z2697 116),Z6166,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4135 u84 84) u93 93),Z7497,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5151 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2131,(R Z5556 u93 93),Z2131,Z2131⟩,⟨(R u57 Z2946 57),Z6739,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4412 u93 93),(R Z7755 u28 28),(R u65 Z422 65)⟩,⟨Z1372,Z5270,Z1372,Z1372⟩,⟨(R u76 Z2275 76),Z5652,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3263 u125 125),Z6894,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z647,(R Z4937 u90 90),Z647,Z647⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5367 u90 90),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2450,Z5789,Z2450,Z2450⟩,⟨Z3524,Z7055,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3792,Z7289,(R u65 Z27 65)⟩,⟨Z924,(R Z5065 u84 84),Z924,Z924⟩,⟨Z1977,Z5488,Z1977,Z1977⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z6310 u28 28) u80 80),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z296,(R Z4254 u90 90),(R (R Z7589 u28 28) u98 98),Z296⟩,⟨(R u71 Z1171 71),(R Z5199 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2194,(R Z5576 u93 93),Z2194,Z2194⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6786 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4490 u100 100),Z7827,(R u76 Z479 76)⟩,⟨Z1392,(R (R Z5313 u90 90) u93 93),Z1392,Z1392⟩,⟨Z2336,(R Z5673 u100 100),Z2336,Z2336⟩,⟨Z3353,(R Z6922 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z696,Z4956,Z696,Z696⟩,⟨Z1723,(R Z5385 u90 90),Z1723,Z1723⟩,⟨Z2507,Z5835,Z2507,Z2507⟩,⟨Z3579,(R Z7085 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R Z7370 u98 98),(R u1 Z44 1)⟩,⟨Z973,(R (R Z5083 u84 84) u90 90),Z973,Z973⟩,⟨(R u71 Z2023 71),(R Z5519 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2842,Z6426,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z325 71),(R Z4291 u90 90),Z7636,(R u71 Z325 71)⟩,⟨Z1210,(R (R Z5223 u93 93) u100 100),Z1210,Z1210⟩,⟨Z2225,Z5599,Z2225,Z2225⟩,⟨(R u121 Z3055 121),Z6835,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4564,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5332 u90 90) u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2394 126),(R Z5707 u100 100),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3412,(R Z6949 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z725 7),(R Z4977 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,(R Z5405 u90 90),Z1791,Z1791⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5970 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3651,(R Z7134 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,Z3931,(R (R Z7446 u28 28) u80 80),Z141⟩,⟨Z1082,(R (R Z5114 u84 84) u93 93),Z1082,Z1082⟩,⟨Z2083,(R Z5536 u93 93),Z2083,Z2083⟩,⟨(R u117 Z2865 117),(R Z6602 u98 98),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4375 u93 93) u100 100),Z7717,(R u40 (R u7 Z341 7) 40)⟩,⟨(R u57 Z1248 57),Z5242,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2244,Z5622,Z2244,Z2244⟩,⟨(R u126 Z3204 126),Z6863,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4682,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1589,(R Z5350 u90 90),Z1589,Z1589⟩,⟨Z2429,Z5751,Z2429,Z2429⟩,⟨Z3471,(R Z6994 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z814 1),(R Z5001 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 Z1829 40),(R Z5425 u93 93),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u116 Z2642 116),Z6046,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3710,(R Z7199 u80 80),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,Z7258,(R u1 Z14 1)⟩,⟨Z882,Z5040,Z882,Z882⟩,⟨(R u40 Z1928 40),Z5457,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R Z6194 u28 28),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩⟩,⟨⟨Z268,(R Z4154 u84 84),(R (R Z7523 u28 28) u98 98),Z268⟩,⟨(R u7 Z1141 7),(R Z5166 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,(R Z5560 u93 93),Z2151,Z2151⟩,⟨(R u121 Z2951 121),Z6747,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4422 u100 100),(R Z7772 u98 98),(R u65 Z430 65)⟩,⟨Z1376,Z5278,Z1376,Z1376⟩,⟨(R u76 Z2284 76),(R Z5656 u100 100),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3321,Z6900,Z3321,Z3321⟩⟩,⟨⟨Z652,(R Z4941 u90 90),Z652,Z652⟩,⟨(R u1 Z1663 1),(R Z5372 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z5796,Z2454,Z2454⟩,⟨Z3545,(R Z7060 u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,(R (R Z7297 u28 28) u80 80),(R u65 Z31 65)⟩,⟨Z940,(R Z5071 u84 84),Z940,Z940⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5498,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6334 u80 80),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4260 u90 90) u93 93),(R Z7594 u28 28),(R u7 Z308 7)⟩,⟨Z1182,(R Z5203 u90 90),Z1182,Z1182⟩,⟨Z2207,(R Z5586 u93 93),Z2207,Z2207⟩,⟨(R u57 Z3021 57),(R Z6798 u98 98),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z493,(R Z4506 u100 100),Z493,Z493⟩,⟨(R u76 Z1430 76),(R Z5318 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2345 u125 125),(R Z5680 u100 100),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3372,Z6928,Z3372,Z3372⟩⟩,⟨⟨(R Z703 u94 94),Z4964,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1729,(R Z5390 u90 90),Z1729,Z1729⟩,⟨(R u57 Z2522 57),Z5841,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3611,Z7103,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R (R Z7413 u28 28) u80 80),(R u65 Z66 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5088 u84 84) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u40 Z2038 40),(R (R Z5523 u93 93) u100 100),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2850,(R Z6454 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z329 71),(R Z4307 u90 90),(R Z7688 u28 28),(R u71 Z329 71)⟩,⟨Z1223,(R Z5227 u93 93),Z1223,Z1223⟩,⟨Z2232,Z5603,Z2232,Z2232⟩,⟨(R u121 Z3059 121),(R Z6842 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z538,Z4594,Z538,Z538⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5337 u90 90) u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2404,Z5722,Z2404,Z2404⟩,⟨Z3424,Z6967,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z748 71),Z4983,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1808,(R Z5410 u90 90),Z1808,Z1808⟩,⟨(R u116 Z2590 116),(R Z5990 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3663,(R Z7148 u98 98),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z164,(R Z4059 u90 90),(R Z7454 u80 80),Z164⟩,⟨Z1103,(R Z5126 u84 84),Z1103,Z1103⟩,⟨(R u57 Z2093 57),(R Z5541 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2876,(R Z6626 u98 98),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z361 71),(R Z4380 u93 93),(R Z7735 u28 28),(R u71 Z361 71)⟩,⟨(R u30 Z1305 30),(R Z5248 u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2250,Z5626,Z2250,Z2250⟩,⟨Z3211,Z6878,Z3211,Z3211⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4906 u84 84),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1601 u93 93),(R (R Z5354 u90 90) u100 100),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2434,Z5759,Z2434,Z2434⟩,⟨Z3495,(R Z7001 u98 98),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z827 1),Z5009,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1842 u52 52),(R Z5431 u100 100),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2646 116),Z6078,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3718,(R Z7217 u28 28),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R Z7265 u98 98),(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5050,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1959,Z5468,Z1959,Z1959⟩,⟨(R u117 Z2749 117),Z6230,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z287,(R Z4191 u90 90),(R Z7539 u98 98),Z287⟩,⟨(R u7 Z1148 7),(R Z5182 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5565 u93 93),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),(R Z6756 u98 98),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z450,(R Z4470 u100 100),Z7791,Z450⟩,⟨Z1381,Z5289,Z1381,Z1381⟩,⟨Z2310,(R Z5662 u100 100),Z2310,Z2310⟩,⟨Z3328,(R Z6909 u98 98),Z3328,Z3328⟩⟩,⟨⟨Z657,(R Z4945 u90 90),Z657,Z657⟩,⟨(R u65 Z1698 65),(R Z5376 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u40 Z2472 40),Z5802,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3563,(R Z7069 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3829,(R Z7303 u80 80),Z35⟩,⟨Z958,(R (R Z5075 u84 84) u90 90),Z958,Z958⟩,⟨(R u7 Z1995 7),(R Z5510 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2812 126),(R Z6362 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4268 u90 90) u100 100),Z7602,(R u7 Z316 7)⟩,⟨Z1193,(R Z5208 u93 93),Z1193,Z1193⟩,⟨Z2213,(R Z5590 u100 100),Z2213,Z2213⟩,⟨(R u57 Z3031 57),(R Z6810 u98 98),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4534,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u30 Z1455 30),(R Z5324 u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 Z2380 126),(R Z5688 u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3378,(R Z6935 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z710 7),(R Z4968 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1736,(R Z5395 u90 90),Z1736,Z1736⟩,⟨(R u121 Z2542 121),Z5850,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,Z7119,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R (R Z7434 u28 28) u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1046 u53 53),(R (R Z5102 u84 84) u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u40 Z2047 40),(R (R Z5527 u93 93) u100 100),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u117 Z2854 117),Z6518,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4316 u93 93),(R Z7694 u28 28),(R u71 Z333 71)⟩,⟨(R Z1230 u84 84),(R Z5232 u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2236,Z5608,Z2236,Z2236⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6848 u98 98),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),Z4622,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1560,(R Z5341 u90 90),Z1560,Z1560⟩,⟨Z2414,Z5731,Z2414,Z2414⟩,⟨Z3430,(R Z6982 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z774,Z4988,Z774,Z774⟩,⟨(R Z1816 u100 100),(R Z5417 u90 90),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2625,Z6006,Z2625,Z2625⟩,⟨Z3689,(R Z7173 u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4080,(R (R Z7464 u80 80) u98 98),(R (R Z190 u84 84) u100 100)⟩,⟨Z1114,(R (R Z5132 u84 84) u100 100),Z1114,Z1114⟩,⟨(R u121 Z2115 121),(R Z5546 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u116 Z2905 116),Z6715,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z387,(R Z4391 u93 93),(R (R Z7741 u28 28) u98 98),Z387⟩,⟨Z1358,(R Z5256 u100 100),Z1358,Z1358⟩,⟨Z2259,Z5632,Z2259,Z2259⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6886 u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z615,(R Z4923 u93 93),Z615,Z615⟩,⟨(R Z1605 u93 93),(R (R Z5358 u90 90) u100 100),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2439,Z5766,Z2439,Z2439⟩,⟨Z3503,(R Z7015 u98 98),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z847 65),Z5018,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1897 u53 53),Z5436,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2651,Z6102,Z2651,Z2651⟩,⟨Z3726,Z7239,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R Z7248 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z5027,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1905 117),(R Z5444 u100 100),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2665,(R Z6130 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4114,(R Z7473 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5142 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2125 121),(R Z5552 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2940 57),Z6731,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4399 u93 93),(R Z7750 u28 28),(R u65 Z415 65)⟩,⟨Z1368,Z5265,Z1368,Z1368⟩,⟨Z2271,Z5640,Z2271,Z2271⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6891 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z629,Z4929,Z629,Z629⟩,⟨Z1637,(R Z5364 u90 90),Z1637,Z1637⟩,⟨Z2446,Z5777,Z2446,Z2446⟩,⟨Z3517,Z7042,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3786,Z7274,(R u65 Z23 65)⟩,⟨Z917,(R Z5060 u84 84),Z917,Z917⟩,⟨(R Z1974 u104 104),Z5480,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2764 117),Z6278,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z293,Z4214,(R Z7578 u28 28),Z293⟩,⟨(R u71 Z1165 71),(R (R Z5196 u90 90) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2187 u98 98),(R Z5571 u93 93),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6772,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4485 u100 100),(R Z7804 u98 98),(R u76 Z467 76)⟩,⟨Z1389,Z5300,Z1389,Z1389⟩,⟨Z2323,(R Z5670 u100 100),Z2323,Z2323⟩,⟨Z3341,Z6918,Z3341,Z3341⟩⟩,⟨⟨(R u30 Z669 30),(R Z4951 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1706 u98 98),(R Z5382 u90 90),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z5821,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3574,(R Z7075 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3840,(R Z7355 u28 28),(R u1 Z40 1)⟩,⟨(R Z968 u84 84),(R (R Z5080 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5515 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2825,Z6398,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),(R Z4283 u90 90),Z7631,(R u71 Z321 71)⟩,⟨Z1205,Z5216,Z1205,Z1205⟩,⟨Z2222,(R Z5596 u100 100),Z2222,Z2222⟩,⟨(R u121 Z3046 121),(R Z6829 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z520 76),Z4555,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5329 u90 90) u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2390 126),(R Z5699 u100 100),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3386,(R Z6942 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),(R Z4973 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R Z5401 u90 90),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5958,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3645,(R (R Z7129 u28 28) u98 98),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3884,(R Z7443 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R (R Z5109 u84 84) u93 93),Z1076,Z1076⟩,⟨(R u40 Z2054 40),(R Z5533 u93 93),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u117 Z2862 117),(R Z6558 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4358,(R Z7705 u98 98),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u57 Z1239 57),Z5237,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,Z5617,Z2241,Z2241⟩,⟨(R u116 Z3106 116),(R Z6859 u98 98),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u76 Z587 76),Z4667,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1585,(R Z5346 u90 90),Z1585,Z1585⟩,⟨Z2426,Z5738,Z2426,Z2426⟩,⟨Z3449,Z6991,Z3449,Z3449⟩⟩,⟨⟨(R Z783 u12 12),(R Z4995 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u40 Z1823 40),(R Z5422 u93 93),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2637 u52 52),Z6034,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3696,(R (R Z7194 u80 80) u98 98),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3757,(R Z7254 u28 28),(R u1 Z11 1)⟩,⟨Z875,Z5035,Z875,Z875⟩,⟨Z1919,(R Z5452 u100 100),Z1919,Z1919⟩,⟨(R u116 Z2703 116),(R Z6174 u80 80),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4138 u84 84),(R Z7502 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5155 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,(R Z5557 u93 93),Z2136,Z2136⟩,⟨(R u57 Z2947 57),(R Z6740 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4415 u93 93),(R Z7763 u28 28),(R u65 Z424 65)⟩,⟨Z1373,Z5271,Z1373,Z1373⟩,⟨(R u76 Z2278 76),(R Z5653 u100 100),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3317,Z6895,Z3317,Z3317⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4938 u90 90) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5368 u90 90),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2451,Z5790,Z2451,Z2451⟩,⟨Z3525,Z7056,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3818,(R Z7293 u80 80),(R u65 Z28 65)⟩,⟨Z926,(R Z5066 u84 84),Z926,Z926⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5491,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6314 u80 80),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4255 u90 90),(R Z7590 u28 28),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),(R Z5200 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2196,(R Z5579 u93 93),Z2196,Z2196⟩,⟨Z3018,(R Z6789 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z481 76),(R Z4494 u100 100),Z7829,(R u76 Z481 76)⟩,⟨Z1393,(R Z5314 u90 90),Z1393,Z1393⟩,⟨Z2339,(R Z5677 u100 100),Z2339,Z2339⟩,⟨Z3355,Z6923,Z3355,Z3355⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4957,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1724,(R Z5387 u90 90),Z1724,Z1724⟩,⟨(R u57 Z2509 57),Z5836,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,Z7088,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R (R Z7401 u28 28) u80 80),(R u65 Z62 65)⟩,⟨Z976,(R (R Z5085 u84 84) u90 90),Z976,Z976⟩,⟨(R u40 Z2031 40),(R Z5520 u93 93),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2843,Z6434,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z326 71),(R Z4294 u90 90),Z7639,(R u71 Z326 71)⟩,⟨Z1212,(R Z5224 u93 93),Z1212,Z1212⟩,⟨Z2226,Z5600,Z2226,Z2226⟩,⟨(R u121 Z3056 121),(R Z6839 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u76 Z526 76),Z4566,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5333 u90 90) u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2396,Z5712,Z2396,Z2396⟩,⟨Z3413,Z6952,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z742 71),(R Z4978 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1802,(R Z5406 u90 90),Z1802,Z1802⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5974,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3656,(R Z7137 u98 98),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z160,Z3947,(R (R Z7449 u28 28) u80 80),Z160⟩,⟨(R u30 Z1084 30),(R Z5119 u84 84),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u57 Z2086 57),(R Z5537 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2866 117),(R Z6606 u98 98),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4376 u93 93) u100 100),Z7729,(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),Z5244,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,Z5623,Z2245,Z2245⟩,⟨(R u126 Z3205 126),Z6865,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4698,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1597,(R Z5351 u90 90),Z1597,Z1597⟩,⟨Z2430,Z5752,Z2430,Z2430⟩,⟨Z3472,(R Z6995 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z817 1),Z5002,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 Z1831 40),(R Z5426 u93 93),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u116 Z2643 116),Z6050,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3712,(R Z7205 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,Z7261,(R u1 Z15 1)⟩,⟨Z887,Z5041,Z887,Z887⟩,⟨Z1931,Z5461,Z1931,Z1931⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z6202 u98 98),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨Z269,(R Z4162 u84 84),(R Z7525 u28 28),Z269⟩,⟨(R u7 Z1143 7),(R Z5172 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5561 u93 93),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2952 121),Z6748,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4423 u100 100),(R Z7775 u98 98),(R u65 Z431 65)⟩,⟨Z1377,Z5279,Z1377,Z1377⟩,⟨(R u76 Z2287 76),(R Z5658 u100 100),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3324,Z6901,Z3324,Z3324⟩⟩,⟨⟨Z653,(R Z4942 u90 90),Z653,Z653⟩,⟨(R u1 Z1666 1),(R Z5373 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u40 Z2459 40),Z5799,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3547,Z7061,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R Z7298 u80 80),(R u65 Z32 65)⟩,⟨Z941,(R Z5072 u84 84),Z941,Z941⟩,⟨(R u7 Z1990 7),Z5502,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6338 u80 80),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4263 u90 90),(R Z7596 u28 28),(R u7 Z309 7)⟩,⟨Z1187,(R Z5205 u90 90),Z1187,Z1187⟩,⟨Z2208,(R Z5587 u100 100),Z2208,Z2208⟩,⟨(R u57 Z3022 57),Z6799,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z506,(R Z4510 u100 100),Z506,Z506⟩,⟨(R u76 Z1439 76),(R Z5320 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2346 u125 125),(R Z5682 u100 100),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3373,(R Z6932 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4965,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1732,(R Z5391 u90 90),Z1732,Z1732⟩,⟨(R u121 Z2535 121),Z5842,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,Z7107,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R Z7419 u80 80),(R u65 Z67 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5089 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u40 Z2041 40),(R (R Z5524 u93 93) u100 100),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R Z2851 u53 53),(R Z6462 u98 98),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4308 u90 90),(R (R Z7689 u28 28) u98 98),(R u71 Z330 71)⟩,⟨Z1224,(R Z5228 u93 93),Z1224,Z1224⟩,⟨Z2233,Z5605,Z2233,Z2233⟩,⟨(R u121 Z3060 121),(R Z6844 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z545,Z4598,Z545,Z545⟩,⟨Z1553,(R (R Z5338 u90 90) u93 93),Z1553,Z1553⟩,⟨Z2407,Z5725,Z2407,Z2407⟩,⟨Z3425,Z6971,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),Z4984,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1813 u100 100),(R Z5411 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2599 116),Z5994,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3665,(R Z7151 u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4060 u90 90),(R Z7457 u80 80),(R Z165 u12 12)⟩,⟨Z1105,(R (R Z5127 u84 84) u100 100),Z1105,Z1105⟩,⟨(R u57 Z2095 57),(R Z5542 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2878,Z6650,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z363 71),(R Z4383 u93 93),(R Z7737 u28 28),(R u71 Z363 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5250 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2253,Z5629,Z2253,Z2253⟩,⟨Z3231,Z6880,Z3231,Z3231⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z4907 u84 84) u93 93),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1602 u93 93),(R (R Z5355 u90 90) u100 100),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2435,Z5760,Z2435,Z2435⟩,⟨Z3498,Z7005,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z840 65),Z5011,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z5432,Z1871,Z1871⟩,⟨(R u116 Z2647 116),Z6086,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3719,Z7227,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R Z7266 u98 98),(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5056,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1960,Z5470,Z1960,Z1960⟩,⟨(R u117 Z2755 117),(R Z6234 u80 80),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z288,(R Z4192 u90 90),(R Z7542 u98 98),Z288⟩,⟨(R u7 Z1149 7),(R Z5192 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5566 u93 93),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),Z6757,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z459,(R Z4472 u100 100),Z7793,Z459⟩,⟨Z1384,Z5292,Z1384,Z1384⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5663 u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3333,Z6910,Z3333,Z3333⟩⟩,⟨⟨(R u30 Z658 30),(R Z4946 u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u65 Z1700 65),(R Z5377 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5810,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3564,(R Z7070 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R Z7304 u80 80),(R u1 Z36 1)⟩,⟨Z961,(R (R (R Z5076 u84 84) u90 90) u100 100),Z961,Z961⟩,⟨(R u7 Z1996 7),(R Z5511 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2813 126),Z6366,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4271 u90 90),(R Z7605 u98 98),(R u7 Z317 7)⟩,⟨Z1195,Z5209,Z1195,Z1195⟩,⟨Z2216,(R Z5591 u100 100),Z2216,Z2216⟩,⟨(R u57 Z3032 57),Z6811,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4542,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1461,(R Z5325 u90 90),Z1461,Z1461⟩,⟨(R u126 Z2382 126),(R Z5690 u100 100),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3380,(R (R Z6936 u28 28) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z713 7),(R Z4969 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,(R Z5396 u90 90),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5851,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3635,(R Z7120 u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,(R Z7435 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u53 53),(R (R (R Z5103 u84 84) u93 93) u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u40 Z2048 40),(R (R Z5529 u93 93) u100 100),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u117 Z2855 117),(R Z6534 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z334,(R Z4322 u100 100),(R Z7696 u28 28),Z334⟩,⟨(R Z1231 u84 84),(R Z5233 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2237,Z5610,Z2237,Z2237⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6849,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),Z4650,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1566,(R Z5342 u90 90),Z1566,Z1566⟩,⟨Z2420,Z5732,Z2420,Z2420⟩,⟨Z3441,Z6983,Z3441,Z3441⟩⟩,⟨⟨(R Z779 u12 12),Z4989,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1817,(R Z5418 u93 93),Z1817,Z1817⟩,⟨Z2630,Z6014,Z2630,Z2630⟩,⟨Z3690,Z7179,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z194,Z4082,(R (R Z7465 u80 80) u98 98),Z194⟩,⟨Z1118,(R (R Z5133 u84 84) u100 100),Z1118,Z1118⟩,⟨(R u121 Z2117 121),(R Z5548 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z2911 116),(R Z6716 u80 80),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4392 u93 93),(R (R Z7742 u28 28) u98 98),(R u1 Z389 1)⟩,⟨Z1361,(R Z5257 u100 100),Z1361,Z1361⟩,⟨(R Z2264 u12 12),Z5633,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3254,Z6887,Z3254,Z3254⟩⟩,⟨⟨Z620,Z4924,Z620,Z620⟩,⟨Z1606,(R (R Z5360 u90 90) u100 100),Z1606,Z1606⟩,⟨Z2440,Z5768,Z2440,Z2440⟩,⟨Z3505,Z7018,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z849 65),Z5019,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,Z5437,Z1899,Z1899⟩,⟨Z2655,Z6106,Z2655,Z2655⟩,⟨Z3727,(R Z7240 u98 98),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3750,(R (R Z7249 u28 28) u98 98),(R u1 Z6 1)⟩,⟨Z859,Z5028,Z859,Z859⟩,⟨(R u117 Z1909 117),(R Z5446 u100 100),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u116 Z2693 116),(R Z6138 u98 98),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4126 u84 84) u90 90),(R Z7485 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5148 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2126 121),(R Z5553 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2941 57),Z6732,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4403 u93 93),(R Z7751 u28 28),(R u65 Z418 65)⟩,⟨Z1369,Z5266,Z1369,Z1369⟩,⟨(R u76 Z2272 76),Z5642,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6892,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z632,Z4931,Z632,Z632⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5365 u90 90),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2448,Z5782,Z2448,Z2448⟩,⟨Z3519,Z7049,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3787,Z7277,(R u65 Z25 65)⟩,⟨Z921,(R Z5062 u84 84),Z921,Z921⟩,⟨(R Z1975 u98 98),Z5481,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6294 u80 80),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z294,Z4231,Z7584,Z294⟩,⟨(R u71 Z1167 71),(R Z5197 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2188 u98 98),(R Z5574 u93 93),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6783 u28 28) u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4486 u100 100),(R Z7812 u98 98),(R u76 Z470 76)⟩,⟨Z1390,Z5301,Z1390,Z1390⟩,⟨Z2332,(R Z5671 u100 100),Z2332,Z2332⟩,⟨Z3351,Z6919,Z3351,Z3351⟩⟩,⟨⟨Z683,(R Z4952 u93 93),Z683,Z683⟩,⟨Z1714,(R Z5383 u90 90),Z1714,Z1714⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z5823,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3575,(R Z7078 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R Z7358 u28 28),(R u1 Z41 1)⟩,⟨Z969,(R (R Z5081 u84 84) u90 90),Z969,Z969⟩,⟨(R u71 Z2021 71),(R Z5516 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2830,(R Z6410 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z322 71),(R Z4284 u90 90),(R Z7633 u28 28),(R u71 Z322 71)⟩,⟨Z1206,Z5221,Z1206,Z1206⟩,⟨Z2223,(R Z5597 u100 100),Z2223,Z2223⟩,⟨(R u121 Z3047 121),(R Z6831 u98 98),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4562,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5330 u90 90) u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2391 126),(R Z5701 u100 100),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3388,(R Z6943 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z722 7),(R Z4974 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1789,(R Z5402 u90 90),Z1789,Z1789⟩,⟨Z2560,Z5962,Z2560,Z2560⟩,⟨Z3647,(R Z7130 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3885,(R (R Z7444 u28 28) u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R (R Z5112 u84 84) u93 93),Z1077,Z1077⟩,⟨(R u40 Z2055 40),(R Z5534 u93 93),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u117 Z2863 117),Z6586,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4371 u93 93),(R Z7708 u98 98),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),Z5240,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,Z5618,Z2242,Z2242⟩,⟨(R u116 Z3117 116),(R Z6860 u98 98),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u76 Z588 76),Z4670,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1586,(R Z5347 u90 90),Z1586,Z1586⟩,⟨Z2427,Z5744,Z2427,Z2427⟩,⟨Z3469,(R Z6992 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z784 u12 12),(R Z4997 u100 100),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u40 Z1825 40),(R Z5423 u93 93),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2638 u52 52),Z6038,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3707,(R Z7195 u80 80),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R Z7256 u28 28),(R u1 Z12 1)⟩,⟨Z877,Z5036,Z877,Z877⟩,⟨Z1924,(R Z5453 u100 100),Z1924,Z1924⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6178,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨Z247,(R (R Z4142 u84 84) u100 100),(R Z7512 u28 28),Z247⟩,⟨(R u7 Z1137 7),(R Z5158 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2140,(R Z5558 u93 93),Z2140,Z2140⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6741,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4416 u93 93),(R Z7765 u28 28),(R u65 Z427 65)⟩,⟨Z1374,Z5272,Z1374,Z1374⟩,⟨Z2280,(R Z5654 u100 100),Z2280,Z2280⟩,⟨Z3318,Z6897,Z3318,Z3318⟩⟩,⟨⟨(R Z650 u93 93),(R Z4939 u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5370 u90 90),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2452,Z5793,Z2452,Z2452⟩,⟨Z3528,(R Z7058 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3821,(R Z7294 u80 80),(R u65 Z29 65)⟩,⟨Z932,(R Z5067 u84 84),Z932,Z932⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5492,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z6318 u80 80) u98 98),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4256 u90 90),(R Z7591 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z5201 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,(R Z5580 u93 93),Z2198,Z2198⟩,⟨(R u57 Z3019 57),Z6793,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z484,(R Z4501 u100 100),Z7831,Z484⟩,⟨(R u76 Z1426 76),(R (R Z5315 u90 90) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2342 u125 125),(R Z5678 u100 100),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3357,(R Z6924 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4959,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1726,(R Z5388 u90 90),Z1726,Z1726⟩,⟨(R u57 Z2515 57),Z5838,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3609,(R Z7097 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R Z7404 u80 80),(R u65 Z63 65)⟩,⟨Z982,(R (R Z5086 u84 84) u90 90),Z982,Z982⟩,⟨(R u40 Z2035 40),(R (R Z5521 u93 93) u100 100),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R Z2848 u53 53),Z6438,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4295 u90 90),Z7672,(R u71 Z327 71)⟩,⟨Z1217,(R Z5225 u93 93),Z1217,Z1217⟩,⟨Z2228,Z5601,Z2228,Z2228⟩,⟨(R u121 Z3057 121),(R (R Z6840 u28 28) u98 98),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4570,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5334 u90 90) u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2401,Z5714,Z2401,Z2401⟩,⟨Z3415,Z6955,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z745 71),(R Z4979 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1803,(R Z5407 u90 90),Z1803,Z1803⟩,⟨(R (R Z2584 u52 52) u58 58),Z5978,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3658,Z7141,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3963,(R (R Z7450 u28 28) u80 80),(R Z162 u12 12)⟩,⟨Z1088,(R Z5120 u84 84),Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R Z5539 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2868,(R Z6614 u98 98),Z2868,Z2868⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4377 u93 93),(R (R Z7733 u28 28) u98 98),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u121 Z1277 121),Z5246,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2247,Z5624,Z2247,Z2247⟩,⟨(R u126 Z3207 126),Z6866,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4904 u84 84),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1598,(R (R Z5352 u90 90) u100 100),Z1598,Z1598⟩,⟨Z2431,Z5754,Z2431,Z2431⟩,⟨Z3473,(R Z6997 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u1 Z823 1),Z5005,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,(R Z5428 u93 93),Z1833,Z1833⟩,⟨(R u116 Z2644 116),(R Z6062 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3713,Z7208,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,Z7262,(R u1 Z16 1)⟩,⟨Z897,Z5044,Z897,Z897⟩,⟨(R u40 Z1937 40),Z5463,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6206,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩⟩,⟨⟨Z270,(R Z4172 u84 84),(R Z7528 u28 28),Z270⟩,⟨(R u7 Z1145 7),(R Z5176 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5563 u93 93),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2953 121),(R Z6749 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z436,Z4442,Z7778,Z436⟩,⟨Z1378,Z5284,Z1378,Z1378⟩,⟨(R Z2289 u100 100),(R Z5660 u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3326,(R Z6902 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z654,(R Z4943 u90 90),Z654,Z654⟩,⟨(R u1 Z1672 1),(R Z5374 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2461,Z5800,Z2461,Z2461⟩,⟨Z3548,Z7064,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3826,(R (R Z7299 u80 80) u98 98),(R u65 Z33 65)⟩,⟨Z942,(R (R Z5073 u84 84) u90 90),Z942,Z942⟩,⟨(R u7 Z1992 7),Z5508,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6346 u80 80),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4266 u90 90) u100 100),(R Z7597 u98 98),(R u7 Z314 7)⟩,⟨Z1189,(R Z5206 u90 90),Z1189,Z1189⟩,⟨Z2210,(R Z5588 u100 100),Z2210,Z2210⟩,⟨(R u57 Z3029 57),Z6802,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z509,Z4526,Z509,Z509⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5321 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2347 u125 125),(R Z5685 u100 100),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3375,(R Z6933 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z705,(R Z4966 u93 93),Z705,Z705⟩,⟨Z1734,(R Z5392 u90 90),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5844,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3620,Z7117,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R Z7423 u80 80),(R u65 Z69 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5096 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u40 Z2042 40),(R (R Z5525 u93 93) u100 100),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u117 Z2852 117),Z6490,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4311 u90 90),(R Z7690 u28 28),(R u71 Z331 71)⟩,⟨Z1228,(R Z5229 u93 93),Z1228,Z1228⟩,⟨Z2234,Z5606,Z2234,Z2234⟩,⟨Z3069,(R Z6845 u28 28),Z3069,Z3069⟩⟩,⟨⟨(R u76 Z574 76),Z4602,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1554,(R (R Z5339 u90 90) u93 93),Z1554,Z1554⟩,⟨Z2411,Z5729,Z2411,Z2411⟩,⟨Z3427,(R Z6972 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),Z4985,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1814 u100 100),(R Z5415 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2611 u98 98),(R Z5998 u98 98),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3670,Z7154,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4067 u93 93),(R Z7458 u80 80),(R Z166 u12 12)⟩,⟨Z1108,(R (R Z5128 u84 84) u100 100),Z1108,Z1108⟩,⟨(R u57 Z2099 57),(R Z5543 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u40 Z2888 40),Z6690,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4384 u93 93),(R Z7738 u28 28),(R u71 Z366 71)⟩,⟨Z1341,(R Z5251 u100 100),Z1341,Z1341⟩,⟨Z2254,Z5630,Z2254,Z2254⟩,⟨(R (R Z3232 u61 61) u64 64),Z6884,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4915 u84 84),Z599,Z599⟩,⟨(R Z1603 u93 93),(R (R Z5356 u90 90) u100 100),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2437,Z5761,Z2437,Z2437⟩,⟨Z3500,(R Z7009 u98 98),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z843 65),Z5012,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z5433,Z1893,Z1893⟩,⟨(R u116 Z2648 116),Z6090,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3722,Z7237,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,(R Z7268 u98 98),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R (R Z5057 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1971 u98 98) u104 104),Z5471,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u117 Z2757 117),Z6238,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z289,(R Z4199 u93 93),Z7548,Z289⟩,⟨(R u71 Z1158 71),(R Z5193 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2183 u98 98),(R Z5567 u93 93),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u121 Z2961 121),(R Z6764 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z460,(R Z4474 u100 100),(R Z7799 u98 98),Z460⟩,⟨Z1385,Z5293,Z1385,Z1385⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5664 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3335,Z6911,Z3335,Z3335⟩⟩,⟨⟨Z663,(R Z4947 u90 90),Z663,Z663⟩,⟨(R u65 Z1701 65),(R Z5379 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2481,Z5815,Z2481,Z2481⟩,⟨Z3568,(R (R Z7072 u28 28) u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,(R Z7322 u28 28),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),(R (R Z5077 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1997 7),(R Z5512 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2815 126),(R Z6370 u98 98),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4275 u90 90),(R Z7608 u98 98),(R u71 Z318 71)⟩,⟨Z1197,Z5211,Z1197,Z1197⟩,⟨Z2217,(R Z5592 u100 100),Z2217,Z2217⟩,⟨(R u57 Z3033 57),Z6814,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4543,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1473 u61 61),(R Z5326 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2384 126),(R Z5691 u100 100),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3382,(R Z6937 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z714 7),(R Z4970 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1770,(R Z5397 u90 90),Z1770,Z1770⟩,⟨(R u121 Z2547 121),Z5852,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3641,Z7121,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R (R Z7436 u80 80) u98 98),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z5104 u84 84) u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u40 Z2049 40),(R (R Z5530 u93 93) u100 100),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2856,(R (R Z6538 u28 28) u98 98),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z335 7),Z4334,(R Z7697 u98 98),(R u7 Z335 7)⟩,⟨(R Z1233 u84 84),(R Z5234 u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2238,Z5611,Z2238,Z2238⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6852,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),Z4654,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1574,(R Z5343 u90 90),Z1574,Z1574⟩,⟨Z2422,Z5733,Z2422,Z2422⟩,⟨Z3443,(R Z6984 u98 98),Z3443,Z3443⟩⟩,⟨⟨(R Z780 u12 12),Z4990,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u40 Z1819 40),(R (R Z5419 u93 93) u100 100),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2632,Z6018,Z2632,Z2632⟩,⟨Z3691,Z7185,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4086,(R (R Z7467 u80 80) u98 98),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1123 u94 94),(R (R Z5136 u84 84) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2119 121),(R Z5549 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z2917 116),(R Z6721 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4393 u93 93),(R (R Z7744 u28 28) u98 98),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),Z5259,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2267 u12 12),Z5635,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3255,Z6888,Z3255,Z3255⟩⟩,⟨⟨Z621,Z4926,Z621,Z621⟩,⟨(R u30 Z1609 30),(R (R Z5361 u90 90) u100 100),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2441,Z5769,Z2441,Z2441⟩,⟨Z3509,Z7021,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z851 65),Z5020,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1900 117),Z5438,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2656,(R Z6110 u80 80),Z2656,Z2656⟩,⟨Z3729,Z7241,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3754,(R Z7250 u28 28),(R u1 Z7 1)⟩,⟨Z864,Z5029,Z864,Z864⟩,⟨(R u117 Z1911 117),(R Z5447 u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u116 Z2694 116),Z6154,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4127 u84 84) u90 90),(R Z7491 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R Z5150 u84 84),Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R Z5554 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2945 57),(R Z6733 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4411 u93 93),(R Z7753 u28 28),(R u65 Z421 65)⟩,⟨Z1370,Z5268,Z1370,Z1370⟩,⟨Z2274,Z5646,Z2274,Z2274⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6893 u98 98),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z646 u93 93),Z4936,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5366 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2449,Z5788,Z2449,Z2449⟩,⟨Z3521,Z7054,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3789,Z7282,(R u65 Z26 65)⟩,⟨Z922,(R Z5063 u84 84),Z922,Z922⟩,⟨(R (R Z1976 u98 98) u104 104),Z5482,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6298 u80 80),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z295,Z4242,(R Z7588 u28 28),Z295⟩,⟨(R u71 Z1169 71),(R Z5198 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2189,(R Z5575 u93 93),Z2189,Z2189⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6785 u80 80) u98 98),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4487 u100 100),Z7820,(R u76 Z477 76)⟩,⟨Z1391,Z5302,Z1391,Z1391⟩,⟨Z2334,(R Z5672 u100 100),Z2334,Z2334⟩,⟨Z3352,Z6920,Z3352,Z3352⟩⟩,⟨⟨Z687,Z4953,Z687,Z687⟩,⟨Z1715,(R Z5384 u90 90),Z1715,Z1715⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z5829,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3577,(R Z7081 u80 80),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,Z7367,(R u1 Z42 1)⟩,⟨Z971,(R (R Z5082 u84 84) u90 90),Z971,Z971⟩,⟨(R u71 Z2022 71),(R Z5518 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2832,(R Z6418 u98 98),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z324 71),(R Z4288 u90 90),Z7634,(R u71 Z324 71)⟩,⟨Z1207,(R Z5222 u93 93),Z1207,Z1207⟩,⟨Z2224,Z5598,Z2224,Z2224⟩,⟨(R u121 Z3048 121),Z6832,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z523 76),Z4563,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5331 u90 90) u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2393 126),(R Z5705 u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3390,(R Z6945 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),(R Z4976 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,(R Z5403 u90 90),Z1790,Z1790⟩,⟨Z2570,Z5966,Z2570,Z2570⟩,⟨Z3649,(R Z7133 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3903 u84 84),(R (R (R Z7445 u28 28) u80 80) u98 98),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R (R Z5113 u84 84) u93 93),Z1079,Z1079⟩,⟨(R u40 Z2056 40),(R Z5535 u93 93),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u117 Z2864 117),Z6598,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4374 u93 93) u100 100),Z7714,(R u7 Z340 7)⟩,⟨(R u57 Z1244 57),Z5241,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2243,Z5619,Z2243,Z2243⟩,⟨(R Z3120 u128 128),(R Z6862 u98 98),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z592 76),Z4674,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1588,(R Z5349 u90 90),Z1588,Z1588⟩,⟨Z2428,Z5750,Z2428,Z2428⟩,⟨Z3470,(R (R Z6993 u28 28) u98 98),Z3470,Z3470⟩⟩,⟨⟨Z811,(R Z5000 u100 100),Z811,Z811⟩,⟨Z1827,(R Z5424 u93 93),Z1827,Z1827⟩,⟨(R u116 Z2640 116),(R Z6042 u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3708,(R Z7198 u80 80),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R Z7257 u98 98),(R u1 Z13 1)⟩,⟨Z879,Z5039,Z879,Z879⟩,⟨(R u40 Z1925 40),Z5454,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6182,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨Z267,(R Z4150 u84 84),Z7518,Z267⟩,⟨(R u7 Z1139 7),(R Z5165 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2145,(R Z5559 u93 93),Z2145,Z2145⟩,⟨(R u121 Z2949 121),Z6745,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4419 u93 93),(R Z7769 u98 98),(R u65 Z428 65)⟩,⟨Z1375,Z5275,Z1375,Z1375⟩,⟨(R u76 Z2281 76),(R Z5655 u100 100),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3319,Z6898,Z3319,Z3319⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4940 u90 90) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1659,(R Z5371 u90 90),Z1659,Z1659⟩,⟨Z2453,Z5794,Z2453,Z2453⟩,⟨Z3530,Z7059,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R Z7295 u80 80),(R u65 Z30 65)⟩,⟨Z938,(R Z5070 u84 84),Z938,Z938⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5493,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z6326 u80 80),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4259 u90 90) u93 93),(R Z7593 u28 28),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R Z5202 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2202,(R Z5584 u93 93),Z2202,Z2202⟩,⟨(R u57 Z3020 57),(R Z6796 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4502 u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1427,(R Z5317 u90 90),Z1427,Z1427⟩,⟨(R Z2344 u125 125),(R Z5679 u100 100),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3359,Z6925,Z3359,Z3359⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4960,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1727,(R Z5389 u90 90),Z1727,Z1727⟩,⟨(R u57 Z2516 57),Z5840,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3610,Z7100,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,(R Z7407 u80 80),(R u65 Z64 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5087 u84 84) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u40 Z2036 40),(R (R Z5522 u93 93) u100 100),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R Z2849 u53 53),Z6446,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4303 u90 90),Z7684,(R u71 Z328 71)⟩,⟨Z1222,(R Z5226 u93 93),Z1222,Z1222⟩,⟨Z2230,Z5602,Z2230,Z2230⟩,⟨(R u121 Z3058 121),(R Z6841 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z535,Z4578,Z535,Z535⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5335 u90 90) u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2402,Z5717,Z2402,Z2402⟩,⟨Z3422,(R Z6961 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z746 71),Z4980,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1805,(R Z5409 u90 90),Z1805,Z1805⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5982,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3661,(R Z7145 u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3967,(R (R Z7453 u80 80) u98 98),(R Z163 u12 12)⟩,⟨(R Z1099 u54 54),(R Z5121 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u57 Z2091 57),(R Z5540 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2869,(R Z6618 u98 98),Z2869,Z2869⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4379 u93 93),(R Z7734 u28 28),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5247 u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2248,Z5625,Z2248,Z2248⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6868,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4905 u84 84) u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1600 u93 93),(R (R Z5353 u90 90) u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2433,Z5755,Z2433,Z2433⟩,⟨Z3475,(R Z6998 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z825 1),Z5006,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u40 Z1836 40),(R Z5429 u93 93),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u116 Z2645 116),Z6074,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3716,Z7211,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,Z7264,(R u1 Z17 1)⟩,⟨Z909,Z5046,Z909,Z909⟩,⟨(R (R Z1949 u46 46) u54 54),Z5466,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6218,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩⟩,⟨⟨Z271,(R Z4178 u84 84),(R Z7530 u28 28),Z271⟩,⟨(R u7 Z1146 7),(R Z5181 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2160 u58 58),(R Z5564 u93 93),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2955 121),(R Z6754 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,(R Z4469 u100 100),Z7779,Z440⟩,⟨Z1379,Z5285,Z1379,Z1379⟩,⟨Z2295,(R Z5661 u100 100),Z2295,Z2295⟩,⟨Z3327,Z6906,Z3327,Z3327⟩⟩,⟨⟨(R u30 Z655 30),(R Z4944 u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u1 Z1674 1),(R Z5375 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u40 Z2463 40),Z5801,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3550,(R Z7068 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R Z7300 u80 80),(R u65 Z34 65)⟩,⟨Z943,(R (R (R Z5074 u84 84) u90 90) u93 93),Z943,Z943⟩,⟨(R u7 Z1993 7),(R (R Z5509 u93 93) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2809 126),Z6350,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4267 u90 90) u100 100),Z7601,(R u7 Z315 7)⟩,⟨Z1191,(R Z5207 u90 90),Z1191,Z1191⟩,⟨Z2212,(R Z5589 u100 100),Z2212,Z2212⟩,⟨(R u57 Z3030 57),(R Z6808 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z512,Z4528,Z512,Z512⟩,⟨(R u30 Z1450 30),(R Z5322 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2377 126),(R Z5686 u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3376,(R Z6934 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4967 u93 93) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1735,(R Z5394 u90 90),Z1735,Z1735⟩,⟨(R u121 Z2541 121),Z5846,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,(R Z7118 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3868,(R Z7433 u80 80),Z88⟩,⟨Z1044,(R Z5101 u84 84),Z1044,Z1044⟩,⟨(R u40 Z2044 40),(R (R Z5526 u93 93) u100 100),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u117 Z2853 117),(R Z6502 u98 98),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4315 u93 93),(R Z7693 u28 28),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R Z5230 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2235,Z5607,Z2235,Z2235⟩,⟨Z3071,(R Z6847 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z575 76),Z4610,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1557,(R (R Z5340 u90 90) u100 100),Z1557,Z1557⟩,⟨Z2413,Z5730,Z2413,Z2413⟩,⟨Z3428,Z6981,Z3428,Z3428⟩⟩,⟨⟨(R Z754 u80 80),Z4986,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1815 u100 100),(R Z5416 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2613,Z6002,Z2613,Z2613⟩,⟨Z3672,Z7157,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4068 u93 93),(R (R Z7461 u80 80) u98 98),(R u76 Z178 76)⟩,⟨Z1109,(R (R Z5131 u84 84) u100 100),Z1109,Z1109⟩,⟨(R u121 Z2112 121),(R Z5544 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6713,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4387 u93 93),(R Z7740 u28 28),(R (R Z386 u80 80) u104 104)⟩,⟨Z1355,(R Z5253 u100 100),Z1355,Z1355⟩,⟨Z2256,Z5631,Z2256,Z2256⟩,⟨(R (R Z3233 u61 61) u64 64),Z6885,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z609,(R Z4921 u90 90),Z609,Z609⟩,⟨Z1604,(R (R Z5357 u90 90) u100 100),Z1604,Z1604⟩,⟨Z2438,Z5765,Z2438,Z2438⟩,⟨Z3501,(R Z7012 u98 98),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z845 65),Z5014,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1894 u53 53),Z5434,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u116 Z2649 116),Z6098,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3725,(R Z7238 u28 28),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R Z7269 u98 98),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5058 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5472,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u117 Z2758 117),(R Z6254 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z290,(R Z4200 u93 93),Z7561,Z290⟩,⟨(R u71 Z1161 71),(R (R Z5194 u90 90) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2185,(R Z5569 u93 93),Z2185,Z2185⟩,⟨(R u121 Z2962 121),(R Z6769 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4477 u100 100),(R Z7800 u98 98),(R Z461 u12 12)⟩,⟨Z1386,Z5295,Z1386,Z1386⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5665 u100 100),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3337,Z6913,Z3337,Z3337⟩⟩,⟨⟨(R u30 Z664 30),(R Z4949 u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1703 65),(R Z5380 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2501 u104 104) u128 128),Z5817,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3570,(R Z7073 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R Z7353 u28 28),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),(R (R Z5078 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2016 71),(R Z5513 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2816 126),Z6378,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4276 u90 90),Z7614,(R u71 Z319 71)⟩,⟨Z1200,Z5212,Z1200,Z1200⟩,⟨Z2219,(R Z5593 u100 100),Z2219,Z2219⟩,⟨(R u57 Z3034 57),(R Z6821 u98 98),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4544,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5327 u90 90) u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2386 126),(R Z5692 u100 100),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3384,(R (R Z6938 u80 80) u98 98),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z716 7),(R Z4971 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,(R Z5398 u90 90),Z1773,Z1773⟩,⟨(R u121 Z2548 121),Z5868,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,Z7124,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,(R Z7437 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z5106 u84 84) u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u40 Z2052 40),(R (R Z5531 u93 93) u100 100),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2859,(R Z6542 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z336 7),Z4342,Z7698,(R u7 Z336 7)⟩,⟨(R Z1234 u84 84),(R Z5235 u100 100),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2239,Z5615,Z2239,Z2239⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6856 u98 98),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z582 76),Z4662,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1578,(R Z5344 u90 90),Z1578,Z1578⟩,⟨Z2423,Z5736,Z2423,Z2423⟩,⟨Z3445,Z6985,Z3445,Z3445⟩⟩,⟨⟨(R Z781 u12 12),(R Z4991 u100 100),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1820,(R Z5420 u93 93),Z1820,Z1820⟩,⟨(R Z2634 u52 52),Z6026,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3692,(R Z7191 u80 80),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4094,(R Z7470 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5138 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2121 121),(R Z5550 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6723 u98 98),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4395 u93 93),(R (R Z7745 u28 28) u98 98),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),Z5261,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2268 u12 12),Z5636,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3257,Z6889,Z3257,Z3257⟩⟩,⟨⟨Z625,Z4927,Z625,Z625⟩,⟨Z1614,(R (R Z5362 u90 90) u100 100),Z1614,Z1614⟩,⟨Z2443,Z5772,Z2443,Z2443⟩,⟨Z3512,Z7031,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z853 65),Z5021,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,Z5441,Z1902,Z1902⟩,⟨Z2658,Z6114,Z2658,Z2658⟩,⟨Z3733,Z7244,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36654 ok36654)
