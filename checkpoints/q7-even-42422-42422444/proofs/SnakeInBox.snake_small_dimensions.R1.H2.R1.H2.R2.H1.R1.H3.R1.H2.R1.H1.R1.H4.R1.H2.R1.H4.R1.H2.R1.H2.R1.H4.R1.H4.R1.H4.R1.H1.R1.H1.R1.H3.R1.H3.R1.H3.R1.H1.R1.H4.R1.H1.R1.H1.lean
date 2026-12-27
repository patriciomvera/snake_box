import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s36267 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981890277923356679) (lf 891813890684928012) (lf 57349)) (node (lf 12416508069) (lf 819754093328646196) (lf 12416508069) (lf 12416508069)) (node (lf 14027399365) (lf 119860189937736) (lf 14027399365) (lf 14027399365)) (node (lf 2056439) (lf 1130500273828397082) (lf 2056439) (lf 2056439))) (node (node (lf 81000833945388945089052676) (lf 900803495471939608) (lf 7305766419586253045782) (lf 81000833945388945089052676)) (node (lf 62126769446957) (lf 8855446060660679245876) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641470487) (lf 123159932829786) (lf 52232641470487) (lf 52232641470487)) (node (lf 17249067249) (lf 1130517866820010022) (lf 17249067249) (lf 17249067249))) (node (node (lf 10256777027746147745798) (lf 85767007715356) (lf 855785096081817648) (lf 10256777027746147745798)) (node (lf 106115288719541) (lf 8855419040162426601526) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321431) (lf 9372026976508780085344) (lf 15101321431) (lf 15101321431)) (node (lf 3195173) (lf 1130534361642156102) (lf 3195173) (lf 3195173))) (node (node (lf 1826967) (lf 7084369473998944649260) (lf 1826967) (lf 1826967)) (node (lf 1153027620096901296) (lf 125351439925306) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1621361844068073572) (lf 1130496974353940492) (lf 1621361844068073572) (lf 1621361844068073572)) (node (lf 3178845) (lf 855785093397463048) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1335443) (lf 16107044871) (lf 7231817312605183361044) (lf 1335443)) (node (lf 58827026571307) (lf 1035926877187293236) (lf 58827026571307) (lf 58827026571307)) (node (lf 1663170) (lf 8486529204579442917448) (lf 1663170) (lf 1663170)) (node (lf 8121147495) (lf 138000118136864) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140957193) (lf 8412679151501408124952) (lf 792723697592205344) (lf 1140957193)) (node (lf 3691405347) (lf 12214288438) (lf 3691405347) (lf 3691405347)) (node (lf 16711868617) (lf 136354743648356) (lf 16711868617) (lf 16711868617)) (node (lf 3285391) (lf 1130534359763107882) (lf 3285391) (lf 3285391))) (node (node (lf 1261025489527685140) (lf 109961632350236) (lf 936857586492899398) (lf 1261025489527685140)) (node (lf 16711622809) (lf 9150666024534118629430) (lf 16711622809) (lf 16711622809)) (node (lf 140752589668560) (lf 9372063008604333998182) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244337) (lf 7305541231908302716936) (lf 3244337) (lf 3244337))) (node (node (lf 3422871587) (lf 8412580083304722071596) (lf 3422871587) (lf 3422871587)) (node (lf 55530505183301) (lf 8043681241621995257920) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826572574827) (lf 134700106776596) (lf 69826572574827) (lf 69826572574827)) (node (lf 3375473) (lf 8191264170624869285896) (lf 3375473) (lf 3375473)))) (node (node (node (lf 10000343173) (lf 8486276976612030644248) (lf 891813891221798932) (lf 10000343173)) (node (lf 24741897609229) (lf 109963242962996) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 14630469708) (lf 6375989323) (lf 6375989323)) (node (lf 16577781975) (lf 134706147213344) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570224147) (lf 8855473066865280729112) (lf 999907975236206624) (lf 5570224147)) (node (lf 103916265447589) (lf 8486367065097252634678) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107586635) (lf 9371927891819419615318) (lf 6107586635) (lf 6107586635)) (node (lf 3195149) (lf 1130534360165761072) (lf 3195149) (lf 3195149))) (node (node (lf 32437539397651) (lf 123155772080156) (lf 32437539397651) (lf 32437539397651)) (node (lf 1564735) (lf 13422362682) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 1130493675550572552) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522875) (lf 6493929528659879837704) (lf 3522875) (lf 3522875))) (node (node (lf 55528894341157) (lf 125355869110316) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687948871) (lf 8412679173491640680512) (lf 56630687948871) (lf 56630687948871)) (node (lf 139654084813030) (lf 1130514567077117972) (lf 139654084813030) (lf 139654084813030)) (node (lf 3219847) (lf 675616912067182604) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133852274697) (lf 8412535036313332006936) (lf 6272631657866327261206) (lf 40133852274697)) (node (lf 8707709976289488486540) (lf 12080463924) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131956429430984) (lf 1035953265466703948) (lf 131956429430984) (lf 131956429430984)) (node (lf 2105533) (lf 1130525563267301412) (lf 2105533) (lf 2105533))) (node (node (lf 99516339626131) (lf 98966515908636) (lf 936849888703545382) (lf 99516339626131)) (node (lf 11437512784544503578646) (lf 117659958689846) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1567305452923486236) (lf 9150612001129799385178) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3227927) (lf 1130514569895690302) (lf 3227927) (lf 3227927))) (node (node (lf 1946378261) (lf 9150593952646429409308) (lf 1946378261) (lf 1946378261)) (node (lf 17114341567) (lf 15435874362) (lf 17114341567) (lf 17114341567)) (node (lf 1108016365720846534) (lf 1130517864806744072) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3211591) (lf 891787497707929608) (lf 3211591) (lf 3211591))) (node (node (lf 125906229502117) (lf 8855464070661142249516) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 8855473088855513284672) (lf 44535120453701) (lf 44535120453701)) (node (lf 141303419117745) (lf 138001058545686) (lf 141303419117745) (lf 141303419117745)) (node (lf 1116978477548142599) (lf 855760899175350284) (lf 1116978477548142599) (lf 1116978477548142599))))) (node (node (node (node (lf 548869) (lf 1144019866924613643) (lf 7231979437793722482700) (lf 548869)) (node (lf 12416508041) (lf 8412535051706494795828) (lf 12416508041) (lf 12416508041)) (node (lf 936859236700815496) (lf 13422641224) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2056419) (lf 1103489671180615706) (lf 2056419) (lf 2056419))) (node (node (lf 10470137988) (lf 1026904284635693080) (lf 8191264178321450680342) (lf 10470137988)) (node (lf 91882494649641645491191824) (lf 9150611980239078457396) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12618104422856248573974) (lf 131956025983066) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018081) (lf 1130534359494672422) (lf 17249018081) (lf 17249018081))) (node (node (lf 100615582834835) (lf 85769020981276) (lf 882809992917844030) (lf 100615582834835)) (node (lf 106115288719513) (lf 9371954895824997842998) (lf 106115288719513) (lf 106115288719513)) (node (lf 17114587355) (lf 9371981942711529554020) (lf 17114587355) (lf 17114587355)) (node (lf 3211559) (lf 1130534361910591562) (lf 3211559) (lf 3211559))) (node (node (lf 53328528777241) (lf 8412535047308448284716) (lf 53328528777241) (lf 53328528777241)) (node (lf 5033746499) (lf 126450951569466) (lf 5033746499) (lf 5033746499)) (node (lf 61030076801067) (lf 138001058463756) (lf 61030076801067) (lf 61030076801067)) (node (lf 3514795) (lf 936849886690279432) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 6641530511643681980440) (lf 765693303332274196) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 1144013269854797876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 9371972920119112007752) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800663) (lf 16845832224) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214731785) (lf 8412697165899917639704) (lf 891803990382395424) (lf 2214731785)) (node (lf 12148170899) (lf 1026920777309962294) (lf 12148170899) (lf 12148170899)) (node (lf 15101141145) (lf 136354877866086) (lf 15101141145) (lf 15101141145)) (node (lf 3449251) (lf 1130507971886301232) (lf 3449251) (lf 3449251))) (node (node (lf 84122774184073) (lf 8412616103305648078876) (lf 1071978769453793374) (lf 84122774184073)) (node (lf 32439015923739) (lf 105558217064506) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181492323) (lf 9372063014101892137072) (lf 7181492323) (lf 7181492323)) (node (lf 3391797) (lf 666607513789169672) (lf 3391797) (lf 3391797))) (node (node (lf 12013838499) (lf 900814488574951468) (lf 12013838499) (lf 12013838499)) (node (lf 125907571876035) (lf 12885524544) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129856897103) (lf 1103473178103300116) (lf 62129856897103) (lf 62129856897103)) (node (lf 3359091) (lf 6051198665889813790732) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074117765) (lf 810731499703140376) (lf 7453340371076686266388) (lf 11074117765)) (node (lf 97318390292645) (lf 9371846808334429126708) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 868428) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 1130496975964553252) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 1116976278525526040) (lf 828759099465662500) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 900819986133090358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610245001371) (lf 8855464093750886432854) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 134703463465030) (lf 3326221) (lf 3326221))) (node (node (lf 10404224881745549475850) (lf 131951865233436) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 35738356211759) (lf 1117002666804314170) (lf 35738356211759) (lf 35738356211759)) (node (lf 9003074083391570215076) (lf 1103478674856214536) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3350935) (lf 7305586267904576503816) (lf 3350935) (lf 3350935))) (node (node (lf 10773348923200854310916) (lf 136350985551916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821735768226848774) (lf 8486484164185122619456) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17047609574) (lf 1130488178931875862) (lf 17047609574) (lf 17047609574)) (node (lf 3408255) (lf 828744804203675660) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9740205143287027277830) (lf 83567984459800) (lf 828753600967917590) (lf 9740205143287027277830)) (node (lf 3288719399) (lf 8043744285419708792884) (lf 3288719399) (lf 3288719399)) (node (lf 131956429430984) (lf 1117019159478976588) (lf 131956429430984) (lf 131956429430984)) (node (lf 1153058959936815292) (lf 1103478676869480486) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 99516339626117) (lf 9371756723147742019612) (lf 7453376409769309945894) (lf 99516339626117)) (node (lf 105015777091751) (lf 126456051843126) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701911) (lf 9371981937213971415130) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490073) (lf 1103490773510832196) (lf 3490073) (lf 3490073))) (node (node (lf 103914386186389) (lf 9150620974244193681436) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356162593) (lf 981902372551442490) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720617126) (lf 1130534357481406472) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342663) (lf 6493992579054663139336) (lf 3342663) (lf 3342663))) (node (node (lf 1368103) (lf 8855473077860397006892) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 1116998268758081600) (lf 44535120453641) (lf 44535120453641)) (node (lf 9445818464107209818288) (lf 1130512368188047382) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 1026919677798285319) (lf 999876089398689804) (lf 1026919677798285319) (lf 1026919677798285319))))) (node (node (node (node (lf 548875) (lf 622603) (lf 6124994653782087483412) (lf 548875)) (node (lf 12416589961) (lf 9150404814656219037748) (lf 12416589961) (lf 12416589961)) (node (lf 58829040083011) (lf 8855401035659521736776) (lf 58829040083011) (lf 58829040083011)) (node (lf 1859763) (lf 1130517866014703642) (lf 1859763) (lf 1859763))) (node (node (lf 139271) (lf 119856968712216) (lf 855768595756744730) (lf 139271)) (node (lf 16174686381) (lf 1116991671688314932) (lf 16174686381) (lf 16174686381)) (node (lf 16577716439) (lf 126458870415456) (lf 16577716439) (lf 16577716439)) (node (lf 17248821441) (lf 1130507971483648042) (lf 17248821441) (lf 17248821441))) (node (node (lf 12282159251) (lf 105563585773596) (lf 999903583229689918) (lf 12282159251)) (node (lf 12953526453) (lf 9150611981338590085174) (lf 12953526453) (lf 12953526453)) (node (lf 6510338129) (lf 9150666049822886068324) (lf 6510338129) (lf 6510338129)) (node (lf 3162411) (lf 1130534363252768862) (lf 3162411) (lf 3162411))) (node (node (lf 10625612834976674545680) (lf 9371765739143089799212) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 14161584323) (lf 131948912394298) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545428901930) (lf 1130512367516958732) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3309929) (lf 7305766411889671651336) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630585349) (lf 85772107743256) (lf 882786895388737556) (lf 4630585349)) (node (lf 11544125602) (lf 8043645206227906461748) (lf 11544125602) (lf 11544125602)) (node (lf 5167996941) (lf 9371981927318366765128) (lf 5167996941) (lf 5167996941)) (node (lf 7986667575) (lf 138001863180320) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436088337) (lf 8486511163792654336024) (lf 855780690384781344) (lf 5436088337)) (node (lf 1482805) (lf 1144014369366425654) (lf 1482805) (lf 1482805)) (node (lf 136354475983000) (lf 17046683754) (lf 136354475983000) (lf 136354475983000)) (node (lf 3383707) (lf 1130512369932877872) (lf 3383707) (lf 3383707))) (node (node (lf 10268893321) (lf 10469605404) (lf 8781532989073698357310) (lf 10268893321)) (node (lf 1414162721943142426) (lf 1008911876090232890) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15369789603) (lf 1130484879457419272) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 6493920521460625080328) (lf 3359031) (lf 3359031))) (node (node (lf 15235080355) (lf 8486403088396713525292) (lf 15235080355) (lf 15235080355)) (node (lf 1026930679425286276) (lf 119859653066816) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61030076833871) (lf 1130500273425743892) (lf 61030076833871) (lf 61030076833871)) (node (lf 3375481) (lf 828743704692031500) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221798021) (lf 8486313005409049673752) (lf 8781559987581718446100) (lf 13221798021)) (node (lf 97318390243469) (lf 98963160662068) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 1035945568885194828) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153058410315284664) (lf 138001058660388) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7748434236364146507923) (lf 94568469331996) (lf 7674701308757696561188) (lf 7748434236364146507923)) (node (lf 1499191) (lf 8486403093894271664182) (lf 1499191) (lf 1499191)) (node (lf 1126020317460381850) (lf 9371981935014948159574) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260687) (lf 138002669437008) (lf 3260687) (lf 3260687))) (node (node (lf 14698127515) (lf 8412679153700431380508) (lf 14698127515) (lf 14698127515)) (node (lf 69823216705591) (lf 123151745384506) (lf 69823216705591) (lf 69823216705591)) (node (lf 7449927719) (lf 1103486371437723656) (lf 7449927719) (lf 7449927719)) (node (lf 3473729) (lf 828747002958528520) (lf 3473729) (lf 3473729))) (node (node (lf 15369281699) (lf 8486466138791496826924) (lf 15369281699) (lf 15369281699)) (node (lf 127008023060679) (lf 8486511185782886891584) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856716849) (lf 1130493676490096662) (lf 62129856716849) (lf 62129856716849)) (node (lf 3539327) (lf 7010456379322219577356) (lf 3539327) (lf 3539327)))) (node (node (node (lf 109961364447364) (lf 1143997876692008984) (lf 855785094336987158) (lf 109961364447364)) (node (lf 4228243499) (lf 9150548929844295155764) (lf 4228243499) (lf 4228243499)) (node (lf 5839151123) (lf 1144050653250650188) (lf 5839151123) (lf 5839151123)) (node (lf 1720444884563640382) (lf 1103486373450989606) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 810731505810817156) (lf 100066027552796) (lf 882806693443436586) (lf 810731505810817156)) (node (lf 105015642841239) (lf 139650191573046) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364418639) (lf 9372026973210245202010) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277083) (lf 1103503967650562116) (lf 3277083) (lf 3277083))) (node (node (lf 103364630364308) (lf 9372062967922403770396) (lf 103364630364308) (lf 103364630364308)) (node (lf 106115691421873) (lf 1008926169741606970) (lf 106115691421873) (lf 106115691421873)) (node (lf 6913040457) (lf 1130485979237498892) (lf 6913040457) (lf 6913040457)) (node (lf 3178833) (lf 7305658325498614562824) (lf 3178833) (lf 3178833))) (node (node (lf 10847144912192639614982) (lf 1116987273641803820) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4899512329) (lf 9372062987713613070400) (lf 4899512329) (lf 4899512329)) (node (lf 974899) (lf 1103503964563554326) (lf 974899) (lf 974899)) (node (lf 1144014369366392843) (lf 7453232280287582666764) (lf 1144014369366392843) (lf 1144014369366392843))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301640199) (lf 7305586274501646270484) (lf 77978150488493595035746308)) (node (lf 101166882275464) (lf 98961147248692) (lf 101166882275464) (lf 101166882275464)) (node (lf 99739700883462732043010058) (lf 8412724213885960978504) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007269) (lf 137999715434528) (lf 2007269) (lf 2007269))) (node (node (lf 385031) (lf 131951596797976) (lf 855785094605422618) (lf 385031)) (node (lf 1466419) (lf 9372062981116543303732) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 139653010145376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3219847) (lf 1130514568553513002) (lf 3219847) (lf 3219847))) (node (node (lf 18143619768341) (lf 8486367050803601473564) (lf 936856486981271620) (lf 18143619768341)) (node (lf 16711622837) (lf 9150620988537844842550) (lf 16711622837) (lf 16711622837)) (node (lf 15101321425) (lf 1117019159479009382) (lf 15101321425) (lf 15101321425)) (node (lf 3309867) (lf 6051162634893771505672) (lf 3309867) (lf 3309867))) (node (node (lf 1335331) (lf 94565114003500) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 1144050653250650170) (lf 15235342531) (lf 15235342531)) (node (lf 15906676909) (lf 1130534357749841932) (lf 15906676909) (lf 15906676909)) (node (lf 3441003) (lf 7674728314962298044424) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483200005) (lf 774702703892070424) (lf 828753600833699860) (lf 2483200005)) (node (lf 1400994) (lf 8855301945472603127860) (lf 1400994) (lf 1400994)) (node (lf 5436465223) (lf 9150666034429723279432) (lf 5436465223) (lf 5436465223)) (node (lf 16712130743) (lf 138002265882656) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 8855464059666025971736) (lf 130854232637472) (lf 1812111379)) (node (lf 169328347742228) (lf 7896071254737473241142) (lf 169328347742228) (lf 169328347742228)) (node (lf 1794139) (lf 8412697199984778100822) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 1130517867491098672) (lf 3260681) (lf 3260681))) (node (node (lf 12416393365) (lf 1116978477548535836) (lf 7674737355146901635140) (lf 12416393365)) (node (lf 12685058221) (lf 1080969471201902650) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 1130488177992351752) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 7674512142180183867400) (lf 3359035) (lf 3359035))) (node (node (lf 1351717) (lf 1116987273641558060) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 12885770304) (lf 1630279) (lf 1630279)) (node (lf 69826438291503) (lf 1130507970007253012) (lf 69826438291503) (lf 69826438291503)) (node (lf 3473785) (lf 7453151215494289850380) (lf 3473785) (lf 3473785)))) (node (node (node (lf 581639) (lf 9371756720948718764056) (lf 855766396733489174) (lf 581639)) (node (lf 130303739076749) (lf 119858847760436) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901283135817486237712) (lf 1080983764853276748) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056429) (lf 1103490771363348516) (lf 2056429) (lf 2056429))) (node (node (lf 29138736029701) (lf 810733698726395932) (lf 855785095410728998) (lf 29138736029701)) (node (lf 65425170161687) (lf 12214435894) (lf 65425170161687) (lf 65425170161687)) (node (lf 745501) (lf 9372062999808240975958) (lf 745501) (lf 745501)) (node (lf 3195157) (lf 138004682702958) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236565) (lf 9371927859933582409756) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732696719620923899950) (lf 14362001466) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 127008828350631) (lf 1130512367248523272) (lf 127008828350631) (lf 127008828350631)) (node (lf 3195205) (lf 792708304429383688) (lf 3195205) (lf 3195205))) (node (node (lf 15369347237) (lf 981879283881033772) (lf 15369347237) (lf 15369347237)) (node (lf 1035945575462789314) (lf 8855464081656258527296) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 141303419363537) (lf 1130496975025029142) (lf 141303419363537) (lf 141303419363537)) (node (lf 810733698323546119) (lf 738667307118886924) (lf 810733698323546119) (lf 810733698323546119)))) (node (node (node (lf 614411) (lf 900803493458673688) (lf 936849887629803542) (lf 614411)) (node (lf 7449600047) (lf 9150566944242804670516) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 14362165334) (lf 14698569923) (lf 14698569923)) (node (lf 9445881521099734106302) (lf 1103490771497566246) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 30238247673875) (lf 9150404801462079504412) (lf 999900283755282474) (lf 30238247673875)) (node (lf 9076653869361651925142) (lf 9150548930943806783542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195735) (lf 9371972933313251541088) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244321) (lf 1103496271203270726) (lf 3244321) (lf 3244321))) (node (node (lf 1269911) (lf 8043591158634331406380) (lf 1269911) (lf 1269911)) (node (lf 9445602264933595545776) (lf 1144034160575987770) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121098341) (lf 1103472078054785036) (lf 8121098341) (lf 8121098341)) (node (lf 3342673) (lf 7010528434717234380808) (lf 3342673) (lf 3342673))) (node (node (lf 15503515811) (lf 9372062976718496792620) (lf 15503515811) (lf 15503515811)) (node (lf 110514274869385) (lf 1035937872303718472) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056437) (lf 137999044313114) (lf 2056437) (lf 2056437)) (node (lf 119852807700487) (lf 828759097855049740) (lf 119852807700487) (lf 119852807700487)))))) (node (node (node (node (node (lf 90117) (lf 105560230330375) (lf 909828289194442764) (lf 90117)) (node (lf 11208532105) (lf 100067638165556) (lf 11208532105) (lf 11208532105)) (node (lf 114912455598217) (lf 123158724870216) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023651) (lf 134702523695130) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 9371846792941266337816) (lf 7674701301061115166742) (lf 81000834017446539126980612)) (node (lf 62126769446929) (lf 9150593965840568942644) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232641372183) (lf 125358956118106) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249067233) (lf 1103503965637296166) (lf 17249067233) (lf 17249067233))) (node (node (lf 10256777044238889312274) (lf 10469457948) (lf 891813893100847152) (lf 10256777044238889312274)) (node (lf 12416639157) (lf 9371927874227233570870) (lf 12416639157) (lf 12416639157)) (node (lf 17114603743) (lf 1035953265735155812) (lf 17114603743) (lf 17114603743)) (node (lf 3227941) (lf 1103496271471706186) (lf 3227941) (lf 3227941))) (node (node (lf 1827007) (lf 7379517379178834346028) (lf 1827007) (lf 1827007)) (node (lf 1597507) (lf 1080989262411497530) (lf 1597507) (lf 1597507)) (node (lf 1621357445350457416) (lf 1103478675124649996) (lf 1621357445350457416) (lf 1621357445350457416)) (node (lf 3211615) (lf 882806691161735176) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597587) (lf 16107044875) (lf 7305604288900155785236) (lf 1597587)) (node (lf 58827831877675) (lf 98963160514612) (lf 58827831877675) (lf 58827831877675)) (node (lf 1786059) (lf 1026930673317609544) (lf 1786059) (lf 1786059)) (node (lf 8121147479) (lf 134701985955872) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731789) (lf 8486466127796380549144) (lf 855774093314916384) (lf 2214731789)) (node (lf 3959840787) (lf 963870381587251254) (lf 3959840787) (lf 3959840787)) (node (lf 14430052505) (lf 139653278580836) (lf 14430052505) (lf 14430052505)) (node (lf 3293443) (lf 134702523875376) (lf 3293443) (lf 3293443))) (node (node (lf 1261021641035644936) (lf 7896107269240841109532) (lf 999907981276201030) (lf 1261021641035644936)) (node (lf 9150449853405433594008) (lf 9372026953419035902006) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1859683) (lf 1117024657037197418) (lf 1859683) (lf 1859683)) (node (lf 3260721) (lf 7453115184498247565320) (lf 3260721) (lf 3260721))) (node (node (lf 6644097059) (lf 864785693569187884) (lf 6644097059) (lf 6644097059)) (node (lf 11953832472922519257092) (lf 8265042170506912530496) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129856929871) (lf 137998641659924) (lf 62129856929871) (lf 62129856929871)) (node (lf 3408241) (lf 5534689831825006821388) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11074084997) (lf 774702705905336344) (lf 999900282278887444) (lf 11074084997)) (node (lf 26941055082509) (lf 8265042163909842763828) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 15033172044) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 138004682096672) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570256915) (lf 9150620972045170425880) (lf 828753601907441700) (lf 5570256915)) (node (lf 101716973625493) (lf 864791191127326774) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107521051) (lf 8412724221582542372950) (lf 6107521051) (lf 6107521051)) (node (lf 3244301) (lf 134702926594110) (lf 3244301) (lf 3244301))) (node (node (lf 50029725442067) (lf 125354795368476) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244535) (lf 1008916274136809530) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099008066820260036) (lf 1103473177297993736) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211583) (lf 828744803935240200) (lf 3211583) (lf 3211583))) (node (node (lf 55528894275589) (lf 126455380754476) (lf 55528894275589) (lf 55528894275589)) (node (lf 98530627489893313900199942) (lf 9371909865326282195008) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16108085478) (lf 1103496267847827476) (lf 16108085478) (lf 16108085478)) (node (lf 3416479) (lf 6051207673089068548108) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9739988966106397196292) (lf 819738702179123224) (lf 6493992586751244533782) (lf 9739988966106397196292)) (node (lf 8707709974640019669132) (lf 131953475846196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15034097864) (lf 1080989262411497548) (lf 15034097864) (lf 15034097864)) (node (lf 2007277) (lf 1103512761596231716) (lf 2007277) (lf 2007277))) (node (node (lf 86321931657349) (lf 8264952078723155656732) (lf 999900283486847014) (lf 86321931657349)) (node (lf 11437512780695877238806) (lf 119858981978166) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 9371972930014716657754) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 1130517868430622782) (lf 3277079) (lf 3277079))) (node (node (lf 18143888187405) (lf 9371954881531346681884) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325175) (lf 16107044922) (lf 17114325175) (lf 17114325175)) (node (lf 1108016365720846502) (lf 1103503963624030216) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3227975) (lf 909801896485847048) (lf 3227975) (lf 3227975))) (node (node (lf 125905692565637) (lf 9150611975841031946284) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899528773) (lf 9150620994035402981440) (lf 4899528773) (lf 4899528773)) (node (lf 1153054011731837136) (lf 1130507970141470742) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 11543085063) (lf 882782497342226444) (lf 11543085063) (lf 11543085063))))) (node (node (node (node (lf 286727) (lf 13422362631) (lf 7305766414088694906892) (lf 286727)) (node (lf 12416589989) (lf 8486322028001467220020) (lf 12416589989) (lf 12416589989)) (node (lf 1663051) (lf 131954818023496) (lf 1663051) (lf 1663051)) (node (lf 2056403) (lf 1130511268944838682) (lf 2056403) (lf 2056403))) (node (node (lf 11543879812) (lf 1035911484024651800) (lf 738675003700281370) (lf 11543879812)) (node (lf 11216124835161333678096) (lf 9371972909123995729972) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14967038163) (lf 136354072559706) (lf 14967038163) (lf 14967038163)) (node (lf 17249018049) (lf 1103478677137915946) (lf 17249018049) (lf 17249018049))) (node (node (lf 12282175639) (lf 1116978477548388380) (lf 891817192172601406) (lf 12282175639)) (node (lf 136902151184567) (lf 8486529194683838267446) (lf 136902151184567) (lf 136902151184567)) (node (lf 17114587351) (lf 1080989262411546724) (lf 17114587351) (lf 17114587351)) (node (lf 3227943) (lf 1130525566220091472) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293661) (lf 8486322023603420708908) (lf 53330676293661) (lf 53330676293661)) (node (lf 5570650179) (lf 1080990361923141690) (lf 5570650179) (lf 5570650179)) (node (lf 61030076604459) (lf 1130507969470382092) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539301) (lf 999900281473581064) (lf 3539301) (lf 3539301)))) (node (node (node (lf 872488965) (lf 702645108646051864) (lf 792714901499150356) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 7379562419573154644020) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436448843) (lf 1035937872572366920) (lf 5436448843) (lf 5436448843)) (node (lf 8523800631) (lf 134702925594656) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473609) (lf 8486484142194890063896) (lf 792726996127137824) (lf 3288473609)) (node (lf 12282388643) (lf 1035927976698921014) (lf 12282388643) (lf 12282388643)) (node (lf 16711950489) (lf 139653412798566) (lf 16711950489) (lf 16711950489)) (node (lf 3482023) (lf 1103489672657010736) (lf 3482023) (lf 3482023))) (node (node (lf 101715094462613) (lf 8486403079600620503068) (lf 7305793463174249873470) (lf 101715094462613)) (node (lf 1414164371814629418) (lf 12885426234) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181459523) (lf 1103458883646619656) (lf 7181459523) (lf 7181459523)) (node (lf 3424565) (lf 6051198663690790535176) (lf 3424565) (lf 3424565))) (node (node (lf 15235063971) (lf 109962706092076) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 1008911876090331200) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129856897071) (lf 1130494775867523092) (lf 62129856897071) (lf 62129856897071)) (node (lf 3391859) (lf 6124985642184786214924) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221601413) (lf 810731500911099928) (lf 7453376399873705295892) (lf 13221601413)) (node (lf 97318390292621) (lf 12080218164) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 16107044940) (lf 1712209) (lf 1712209)) (node (lf 25233924214) (lf 1103478676735262756) (lf 25233924214) (lf 25233924214))) (node (node (lf 14161191059) (lf 1143997876692402200) (lf 855785095276511268) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 109963377180726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126021967331868874) (lf 1035945569153761366) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162383) (lf 138001998348358) (lf 3162383) (lf 3162383))) (node (node (lf 10404368996933625331722) (lf 136349911810076) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 69823350956087) (lf 1144024264971190330) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099008066820014244) (lf 1130500272620437512) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3375425) (lf 7453160220494521352200) (lf 3375425) (lf 3375425))) (node (node (lf 10773348927599370608644) (lf 139649520484396) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 98531217821735768159698950) (lf 981890278997311552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974385) (lf 134700240994326) (lf 1974385) (lf 1974385)) (node (lf 3441023) (lf 7305586270103599759372) (lf 3441023) (lf 3441023)))) (node (node (node (lf 10268778629) (lf 10201022488) (lf 6494019608349008805910) (lf 10268778629)) (node (lf 4228259887) (lf 8412679166894570913844) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 1144040757645852748) (lf 1728595) (lf 1728595)) (node (lf 2089087) (lf 1130500274633703462) (lf 2089087) (lf 2089087))) (node (node (lf 6641530511650192507012) (lf 819740897981153308) (lf 8781559997477323096102) (lf 6641530511650192507012)) (node (lf 105015777091735) (lf 12214681654) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909938767) (lf 1080983764853407834) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162395) (lf 1103492972534120516) (lf 3162395) (lf 3162395))) (node (node (lf 103914386186381) (lf 9371981903129110954012) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028272) (lf 1008923970718318650) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870067985174806694) (lf 1103463281961631756) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162443) (lf 7305649318299359805448) (lf 3162443) (lf 3162443))) (node (node (lf 56628540203047) (lf 9150620983040286703660) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528713) (lf 1144019866924957760) (lf 4899528713) (lf 4899528713)) (node (lf 1153054011731607728) (lf 1130514567211335702) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 1026919677798285323) (lf 828752500785184780) (lf 1026919677798285323) (lf 1026919677798285323))))) (node (node (node (node (lf 286739) (lf 14362001415) (lf 6493929535256949604372) (lf 286739)) (node (lf 101166882275492) (lf 9371765743541136310324) (lf 101166882275492) (lf 101166882275492)) (node (lf 58829979623499) (lf 8412697192288196706376) (lf 58829979623499) (lf 58829979623499)) (node (lf 1728691) (lf 1130525562596212762) (lf 1728691) (lf 1728691))) (node (node (lf 385041) (lf 125354526933016) (lf 882790193923620890) (lf 385041)) (node (lf 132504104607917) (lf 1144013269855191092) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967038103) (lf 15033253984) (lf 14967038103) (lf 14967038103)) (node (lf 3162371) (lf 1103489672254357546) (lf 3162371) (lf 3162371))) (node (node (lf 14429905047) (lf 7896071240443822080028) (lf 1071961177267748926) (lf 14429905047)) (node (lf 106115288703129) (lf 9371972910223507357750) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510338081) (lf 9372026978707803340900) (lf 6510338081) (lf 6510338081)) (node (lf 3195179) (lf 5460866824533992112136) (lf 3195179) (lf 3195179))) (node (node (lf 10625756950164750401552) (lf 864785690750566444) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15235326147) (lf 136347495776314) (lf 15235326147) (lf 15235326147)) (node (lf 1630361895557480490) (lf 1130514566540247052) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3342697) (lf 7674701293364533772296) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1409392645) (lf 8412417942723020161048) (lf 891794094777696276) (lf 1409392645)) (node (lf 11544125602) (lf 8412580087702768582708) (lf 11544125602) (lf 11544125602)) (node (lf 44535388872717) (lf 1080973869248757832) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114800375) (lf 134703462531104) (lf 17114800375) (lf 17114800375))) (node (node (lf 5436219409) (lf 9371954879332323426328) (lf 104465953177632) (lf 5436219409)) (node (lf 169328347856932) (lf 7379562420672666271798) (lf 169328347856932) (lf 169328347856932)) (node (lf 136353804779672) (lf 136355548954736) (lf 136353804779672) (lf 136353804779672)) (node (lf 3178761) (lf 1103492971191943216) (lf 3178761) (lf 3178761))) (node (node (lf 12416393367) (lf 1026906483658948636) (lf 7674737351848366751806) (lf 12416393367)) (node (lf 12953559221) (lf 1026926274868150330) (lf 12953559221) (lf 12953559221)) (node (lf 15504007363) (lf 1103464381204840456) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 828743704423596040) (lf 3408183) (lf 3408183))) (node (node (lf 12013887651) (lf 9150485875051465343020) (lf 12013887651) (lf 12013887651)) (node (lf 1026930679425286276) (lf 123158187999296) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826438324303) (lf 134702523645972) (lf 69826438324303) (lf 69826438324303)) (node (lf 3408249) (lf 7010429357724455305228) (lf 3408249) (lf 3408249)))) (node (node (node (lf 73735) (lf 810731502924365848) (lf 738672804677025814) (lf 73735)) (node (lf 103915728511117) (lf 1116991671688069172) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843418185) (lf 1117010363385823308) (lf 62127843418185) (lf 62127843418185)) (node (lf 2089211) (lf 1130507971080994852) (lf 2089211) (lf 2089211))) (node (node (lf 1220629) (lf 8043555121041219354652) (lf 8781505953182282924068) (lf 1220629)) (node (lf 34638307680279) (lf 8855337975369133785142) (lf 34638307680279) (lf 34638307680279)) (node (lf 9224371956382669815962) (lf 1117010363385987158) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293455) (lf 134705074077790) (lf 3293455) (lf 3293455))) (node (node (lf 120407060603027) (lf 8412697168098940895260) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216705583) (lf 126450682921018) (lf 69823216705583) (lf 69823216705583)) (node (lf 6912794663) (lf 1130507969201946632) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 738665108095631368) (lf 3522881) (lf 3522881))) (node (node (lf 125905692565667) (lf 963864885371519020) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044291) (lf 9371954901322555981888) (lf 127008023044291) (lf 127008023044291)) (node (lf 7583965233) (lf 1103473178237517846) (lf 7583965233) (lf 7583965233)) (node (lf 900803493189845003) (lf 7231817308207136849932) (lf 900803493189845003) (lf 900803493189845003)))) (node (node (node (lf 106507) (lf 105563317338136) (lf 882806692101259286) (lf 106507)) (node (lf 7449468971) (lf 8412697181293080428596) (lf 7449468971) (lf 7449468971)) (node (lf 14698602707) (lf 119861129461846) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563509310) (lf 1130507971215212582) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 810733704834072708) (lf 8043600157037493141532) (lf 891813892698193962) (lf 810733704834072708)) (node (lf 105015642742935) (lf 8265105215404137693238) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913153249393756520526) (lf 9372063002007264231514) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3293467) (lf 1130525565414785092) (lf 3293467) (lf 3293467))) (node (node (lf 103364630364300) (lf 7379508371979579588652) (lf 103364630364300) (lf 103364630364300)) (node (lf 106115691389105) (lf 1026940568519524410) (lf 106115691389105) (lf 106115691389105)) (node (lf 8121098343) (lf 1130488178260787212) (lf 8121098343) (lf 8121098343)) (node (lf 3211601) (lf 7453232278088559411208) (lf 3211601) (lf 3211601))) (node (node (lf 10847144912193109417990) (lf 1144008871808679980) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436416009) (lf 13422395464) (lf 5436416009) (lf 5436416009)) (node (lf 679987) (lf 1130525562327777302) (lf 679987) (lf 679987)) (node (lf 105557411708939) (lf 828755799320117260) (lf 105557411708939) (lf 105557411708939))))) (node (node (node (node (lf 1204357) (lf 15301640203) (lf 7674521155976508391444) (lf 1204357)) (node (lf 101166882259080) (lf 12080070708) (lf 101166882259080) (lf 101166882259080)) (node (lf 99740291179273090748661770) (lf 1008916274808094792) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007221) (lf 134701314785312) (lf 2007221) (lf 2007221))) (node (node (lf 647175) (lf 136349643374616) (lf 999900282681540634) (lf 647175)) (node (lf 3691421747) (lf 864791188308705334) (lf 3691421747) (lf 3691421747)) (node (lf 15101255881) (lf 126459138850916) (lf 15101255881) (lf 15101255881)) (node (lf 3227907) (lf 1130517867088445482) (lf 3227907) (lf 3227907))) (node (node (lf 13745439023113) (lf 9150449837458353291292) (lf 999906881764573252) (lf 13745439023113)) (node (lf 136901614280857) (lf 9371981917422762115126) (lf 136901614280857) (lf 136901614280857)) (node (lf 17248821471) (lf 1144040757645885542) (lf 17248821471) (lf 17248821471)) (node (lf 3457325) (lf 6272523563778688778248) (lf 3457325) (lf 3457325))) (node (node (lf 2617548835) (lf 1144008871808286764) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 900825483691229248) (lf 14161633475) (lf 14161633475)) (node (lf 131957302001836) (lf 1103464382010146836) (lf 131957302001836) (lf 131957302001836)) (node (lf 3457387) (lf 7453376393276635529224) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630683653) (lf 94568200896536) (lf 828755799856988180) (lf 4630683653)) (node (lf 1417261) (lf 9150449850652492824628) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 9372026963314640552008) (lf 6376005711) (lf 6376005711)) (node (lf 17114783975) (lf 134704133701664) (lf 17114783975) (lf 17114783975))) (node (node (lf 5570207763) (lf 9150611964845915668504) (lf 882809985133166624) (lf 5570207763)) (node (lf 101716973740181) (lf 8043645207327418089526) (lf 101716973740181) (lf 101716973740181)) (node (lf 6376087635) (lf 8486484176279750525014) (lf 6376087635) (lf 6376087635)) (node (lf 3293449) (lf 1103503966308384816) (lf 3293449) (lf 3293449))) (node (node (lf 12416393353) (lf 1144000075715411996) (lf 8781560015069509140550) (lf 12416393353)) (node (lf 12685058205) (lf 1116998268757737530) (lf 12685058205) (lf 12685058205)) (node (lf 6778806309) (lf 134699301470216) (lf 6778806309) (lf 6778806309)) (node (lf 3391803) (lf 8191020976244990836744) (lf 3391803) (lf 3391803))) (node (node (lf 29140078338083) (lf 117659287601196) (lf 29140078338083) (lf 29140078338083)) (node (lf 47834058006599) (lf 131954281152576) (lf 47834058006599) (lf 47834058006599)) (node (lf 110621361578709332299202606) (lf 1103489670777962516) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3506553) (lf 7674512144379207122956) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1122313) (lf 819738698957897752) (lf 882787994900365334) (lf 1122313)) (node (lf 6936768500368374268044) (lf 123157382692916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553901350691461298487312) (lf 1080987063388209228) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056381) (lf 1130512369127571492) (lf 2056381) (lf 2056381))) (node (node (lf 83417800140907063963435012) (lf 7084360458003596869660) (lf 882806693175001126) (lf 83417800140907063963435012)) (node (lf 65424633159703) (lf 981884780365316150) (lf 65424633159703) (lf 65424633159703)) (node (lf 794701) (lf 8412724223781565628506) (lf 794701) (lf 794701)) (node (lf 3227925) (lf 1103489673596534846) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236557) (lf 8412724189696705167388) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732696719070832541742) (lf 14630469690) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 135805726941351) (lf 1103492968507588616) (lf 135805726941351) (lf 135805726941351)) (node (lf 3227973) (lf 101164196823048) (lf 3227973) (lf 3227973))) (node (node (lf 12148056197) (lf 8412724198492798189612) (lf 12148056197) (lf 12148056197)) (node (lf 126458200129735) (lf 9150611986836148224064) (lf 126458200129735) (lf 126458200129735)) (node (lf 141303419363505) (lf 1103478675795738646) (lf 141303419363505) (lf 141303419363505)) (node (lf 810733698323546123) (lf 765688905285763084) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 1155085) (lf 109961363914776) (lf 999900282413105174) (lf 1155085)) (node (lf 1450033) (lf 9371927873127721943092) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 131955757547606) (lf 14698569875) (lf 14698569875)) (node (lf 9445881521099733975230) (lf 1130512369261789222) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 47832447000599) (lf 9371765730346996776988) (lf 1071957877793341482) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 9371909859828724056118) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202833862875) (lf 8855473106447699329120) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277089) (lf 1130517868967493702) (lf 3277089) (lf 3277089))) (node (node (lf 1564827) (lf 8412526040109193527340) (lf 1564827) (lf 1564827)) (node (lf 1153027620231151800) (lf 1026943867054456890) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584129097) (lf 1130493675819008012) (lf 7584129097) (lf 7584129097)) (node (lf 3359063) (lf 7305676339897124077576) (lf 3359063) (lf 3359063))) (node (node (lf 15503646887) (lf 819754092120686644) (lf 15503646887) (lf 15503646887)) (node (lf 14027399367) (lf 109958276939848) (lf 14027399367) (lf 14027399367)) (node (lf 2007267) (lf 1130493676758532122) (lf 2007267) (lf 2007267)) (node (lf 7114014727) (lf 7453277316283856453644) (lf 7114014727) (lf 7114014727)))))) (node (node (node (node (node (lf 155653) (lf 105560230330379) (lf 999900281742016524) (lf 155653)) (node (lf 12416589991) (lf 7896026217641687826484) (lf 12416589991) (lf 12416589991)) (node (lf 13490495625) (lf 125357748158536) (lf 13490495625) (lf 13490495625)) (node (lf 2023635) (lf 138001058578458) (lf 2023635) (lf 2023635))) (node (node (lf 95118293049477) (lf 10201169944) (lf 7453376400973216923670) (lf 95118293049477)) (node (lf 11215908654132681342992) (lf 8486529193584326639668) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856248672278) (lf 126458467762266) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249067201) (lf 1130525563401519142) (lf 17249067201) (lf 17249067201))) (node (node (lf 10256777044238889312262) (lf 981870486714007580) (lf 909828291610361904) (lf 10256777044238889312262)) (node (lf 101717107974297) (lf 8412724203990356328502) (lf 101717107974297) (lf 101717107974297)) (node (lf 140202699612375) (lf 8855473108646722584676) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326245) (lf 1130517869235929162) (lf 3326245) (lf 3326245))) (node (node (lf 122058542629014) (lf 100067101294636) (lf 122058542629014) (lf 122058542629014)) (node (lf 4765294659) (lf 1117018059967332410) (lf 4765294659) (lf 4765294659)) (node (lf 1621361844068073544) (lf 1130500272888872972) (lf 1621361844068073544) (lf 1621361844068073544)) (node (lf 3277151) (lf 891813890416492552) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597603) (lf 16643981323) (lf 738671705165398036) (lf 1597603)) (node (lf 32438747488291) (lf 1080962874132086836) (lf 32438747488291) (lf 32438747488291)) (node (lf 14631395522) (lf 8855464086054305038408) (lf 14631395522) (lf 14631395522)) (node (lf 8121147447) (lf 138000520839200) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473613) (lf 963853890255241240) (lf 891802890870751264) (lf 3288473613)) (node (lf 12282405043) (lf 981884780365168694) (lf 12282405043) (lf 12282405043)) (node (lf 16711868569) (lf 15435907174) (lf 16711868569) (lf 16711868569)) (node (lf 3318163) (lf 138001058758704) (lf 3318163) (lf 3318163))) (node (node (lf 1261025489527685128) (lf 8043681221830785957916) (lf 1071965575314260038) (lf 1261025489527685128)) (node (lf 34638576115755) (lf 9372062982216054931510) (lf 34638576115755) (lf 34638576115755)) (node (lf 6913040483) (lf 1144046255204073578) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 5534689829625983565832) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 9150449846254446313516) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 8412616123096857378880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129856929839) (lf 1103472078591655956) (lf 62129856929839) (lf 62129856929839)) (node (lf 3457393) (lf 5682263784414951669772) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221568645) (lf 9150359763266782461976) (lf 1071957876316946452) (lf 13221568645)) (node (lf 1351106279510458404) (lf 8412616116499787612212) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989319) (lf 15301640268) (lf 6375989319) (lf 6375989319)) (node (lf 16577650871) (lf 1130494776941264932) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 9371981900930087698456) (lf 7010510435711887654948) (lf 10134659219)) (node (lf 103915996881045) (lf 9150449851752004452406) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232909905947) (lf 9371954913417183887446) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260685) (lf 138001461477438) (lf 3260685) (lf 3260685))) (node (node (lf 50031738724379) (lf 126454307012636) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244527) (lf 1026930672914726970) (lf 35738356244527) (lf 35738356244527)) (node (lf 1099008066820260004) (lf 1130494775062216712) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244351) (lf 7010438362724686807048) (lf 3244351) (lf 3244351))) (node (node (lf 10773132750418740527108) (lf 11543593004) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217785703672605851654) (lf 8265123235300205346880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17047617775) (lf 1130525562193559572) (lf 17047617775) (lf 17047617775)) (node (lf 3359103) (lf 6272568601973985820684) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79791760533807327459983364) (lf 9371765728147973521432) (lf 828752501456273430) (lf 79791760533807327459983364)) (node (lf 8707709976289488437388) (lf 136351522422836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16107839688) (lf 1117018059967332428) (lf 16107839688) (lf 16107839688)) (node (lf 2007229) (lf 1130534359360454692) (lf 2007229) (lf 2007229))) (node (node (lf 99516339658901) (lf 8486313007608072929308) (lf 1071957877524906022) (lf 99516339658901)) (node (lf 11437512784544503480342) (lf 123157516910646) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332690034775) (lf 1035947768177016922) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293463) (lf 1130525565012131902) (lf 3293463) (lf 3293463))) (node (node (lf 2214830101) (lf 8486529180390187106332) (lf 2214830101) (lf 2214830101)) (node (lf 139650863194294) (lf 16643981370) (lf 139650863194294) (lf 139650863194294)) (node (lf 1071983720075411622) (lf 1130525561388253192) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3260743) (lf 936823494652723208) (lf 3260743) (lf 3260743))) (node (node (lf 125906229436549) (lf 9371972904725949218860) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 9371981922920320254016) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153054011731837104) (lf 1103489670912180246) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 11543085067) (lf 891789696731185164) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 155659) (lf 13422362635) (lf 7453376395475658784780) (lf 155659)) (node (lf 11879620745) (lf 819754095341912116) (lf 11879620745) (lf 11879620745)) (node (lf 58829174317131) (lf 136352864600136) (lf 58829174317131) (lf 58829174317131)) (node (lf 2056371) (lf 1130512368456482842) (lf 2056371) (lf 2056371))) (node (node (lf 11544002701) (lf 83569997873176) (lf 792718200034033690) (lf 11544002701)) (node (lf 11216124835161333661712) (lf 8855473082258443518004) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14430134423) (lf 139652607492186) (lf 14430134423) (lf 14430134423)) (node (lf 17248952545) (lf 1130500274902138922) (lf 17248952545) (lf 17248952545))) (node (node (lf 14429659287) (lf 1144000075715264540) (lf 909831590682116158) (lf 14429659287)) (node (lf 12416639129) (lf 1026920777712959542) (lf 12416639129) (lf 12416639129)) (node (lf 1144037465621479638) (lf 1117018059967381604) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3260711) (lf 1103512764549021776) (lf 3260711) (lf 3260711))) (node (node (lf 35736342700049) (lf 819749697295401004) (lf 35736342700049) (lf 35736342700049)) (node (lf 13356277955) (lf 1117019159478976570) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545429098570) (lf 1103489670241091596) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3178857) (lf 1071957875511640072) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1409359877) (lf 7084252369413516525592) (lf 101165002129428) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 864790089602433076) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921869) (lf 8855473093253559795784) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798679) (lf 138001460477984) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957257) (lf 981868288764755992) (lf 101166478606368) (lf 5435957257)) (node (lf 12282388627) (lf 100062672142390) (lf 12282388627) (lf 12282388627)) (node (lf 136354475983048) (lf 16107044970) (lf 136354475983048) (lf 136354475983048)) (node (lf 3514795) (lf 1130511270421233712) (lf 3514795) (lf 3514795))) (node (node (lf 10268893333) (lf 8855337961075482624028) (lf 7674728344649111994430) (lf 10268893333)) (node (lf 1414164371814629402) (lf 963875879145439290) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504023779) (lf 1130480481410842632) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 6124985639985762959368) (lf 3473717) (lf 3473717))) (node (node (lf 11476983971) (lf 8043681230626878980140) (lf 11476983971) (lf 11476983971)) (node (lf 125357748953282) (lf 1116998268757835840) (lf 125357748953282) (lf 125357748953282)) (node (lf 69826572574799) (lf 1130496974890811412) (lf 69826572574799) (lf 69826572574799)) (node (lf 3424627) (lf 6272559594774731063308) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074183301) (lf 98966247473176) (lf 7674755343157132083220) (lf 11074183301)) (node (lf 103915460059301) (lf 963869282075770932) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412361) (lf 16643981388) (lf 53331750412361) (lf 53331750412361)) (node (lf 17249018103) (lf 1130500274499485732) (lf 17249018103) (lf 17249018103))) (node (node (lf 12013723795) (lf 9150666008041444212760) (lf 7231979450987862016036) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 8265042165009354391606) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126021967331868826) (lf 8855473100950141190230) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211535) (lf 138002266783818) (lf 3211535) (lf 3211535))) (node (node (lf 10404369013426366930954) (lf 139648446742556) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 69823350956079) (lf 622650) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892455) (lf 134702523547656) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 7674521149379438624776) (lf 3408193) (lf 3408193))) (node (node (lf 11611185315) (lf 8043744281021662281772) (lf 11611185315) (lf 11611185315)) (node (lf 118210990497987) (lf 8855419045659984740416) (lf 118210990497987) (lf 118210990497987)) (node (lf 7584211025) (lf 137998775877654) (lf 7584211025) (lf 7584211025)) (node (lf 3473791) (lf 6272586616372495335436) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13490004101) (lf 83569997725720) (lf 828755799991205910) (lf 13490004101)) (node (lf 7449485359) (lf 8486466143189543338036) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 136347495776332) (lf 6107619411) (lf 6107619411)) (node (lf 69826438225983) (lf 134702523793446) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 702645114753925252) (lf 7084369465202851627036) (lf 828759099868315690) (lf 702645114753925252)) (node (lf 101717107859607) (lf 131953610063926) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451415) (lf 1144034160576118874) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195163) (lf 1130514570298343492) (lf 3195163) (lf 3195163))) (node (node (lf 103914386137229) (lf 1116978477548781596) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028256) (lf 1035945568885194810) (lf 175926223028256) (lf 175926223028256)) (node (lf 7584145509) (lf 1130484879725854732) (lf 7584145509) (lf 7584145509)) (node (lf 3195211) (lf 828753600028393480) (lf 3195211) (lf 3195211))) (node (node (lf 10846928735012479320070) (lf 9371981911925203976236) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436416069) (lf 9150666030031676768320) (lf 5436416069) (lf 5436416069)) (node (lf 1153054011597390000) (lf 1103496267982045206) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 864791188308672523) (lf 7305649320498383061004) (lf 864791188308672523) (lf 864791188308672523))))) (node (node (node (node (lf 548883) (lf 14362001419) (lf 828744804740546580) (lf 548883)) (node (lf 96768164659336) (lf 864790088797077556) (lf 96768164659336) (lf 96768164659336)) (node (lf 58829979639883) (lf 981894677043822664) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224480056518695862450) (lf 1130534358689366042) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647185) (lf 126454038577176) (lf 891797393312579610) (lf 647185)) (node (lf 16174817457) (lf 9150666023434607001652) (lf 16174817457) (lf 16174817457)) (node (lf 14430036119) (lf 131956428636256) (lf 14430036119) (lf 14430036119)) (node (lf 3187075) (lf 1130511270018580522) (lf 3187075) (lf 3187075))) (node (node (lf 963870386017198226) (lf 8043645193033766928412) (lf 891820490707484740) (lf 963870386017198226)) (node (lf 136902151184565) (lf 1035927976967716918) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332689952801) (lf 9372063007504822370404) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 5682227753418909384712) (lf 3244331) (lf 3244331))) (node (node (lf 10625756967207516209168) (lf 11543199788) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 13624729795) (lf 139646433312826) (lf 13624729795) (lf 13624729795)) (node (lf 16175177957) (lf 1103496267310956556) (lf 16175177957) (lf 16175177957)) (node (lf 3359083) (lf 8781505937789120135176) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483134469) (lf 8486204919017992585240) (lf 936830091722489876) (lf 2483134469)) (node (lf 1409195) (lf 8486367063997741006900) (lf 1409195) (lf 1409195)) (node (lf 5436448781) (lf 1117002666804592712) (lf 5436448781) (lf 5436448781)) (node (lf 16712130791) (lf 138001997414432) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 8486529178191163850776) (lf 107764488110112) (lf 1204243)) (node (lf 169328347856916) (lf 864791189114060854) (lf 169328347856916) (lf 169328347856916)) (node (lf 1117015867253129368) (lf 139654083887216) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3211529) (lf 1130514568956166192) (lf 3211529) (lf 3211529))) (node (node (lf 101715094446217) (lf 1035913683047907356) (lf 8781541996272953114686) (lf 101715094446217)) (node (lf 12953559213) (lf 1035933474257109050) (lf 12953559213) (lf 12953559213)) (node (lf 15504007331) (lf 1130485978969063432) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 7305577260705321746440) (lf 3424567) (lf 3424567))) (node (node (lf 15235113123) (lf 9371846803936382615596) (lf 15235113123) (lf 15235113123)) (node (lf 125357547602052) (lf 125357211287616) (lf 125357547602052) (lf 125357547602052)) (node (lf 69826438324271) (lf 138001058529300) (lf 69826438324271) (lf 69826438324271)) (node (lf 3424633) (lf 7231790286609372577804) (lf 3424633) (lf 3424633)))) (node (node (node (lf 188423) (lf 8855247886883911794712) (lf 792716001010778134) (lf 188423)) (node (lf 130304007577741) (lf 1144013269854945332) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192777) (lf 1026940568519524428) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056411) (lf 1103489671851704356) (lf 2056411) (lf 2056411))) (node (node (lf 29138736029715) (lf 8486276978811053899804) (lf 828755801064947750) (lf 29138736029715)) (node (lf 30239992635415) (lf 9150485880549023481910) (lf 30239992635415) (lf 30239992635415)) (node (lf 794715) (lf 9150666042126304673878) (lf 794715) (lf 794715)) (node (lf 3326223) (lf 138003608961118) (lf 3326223) (lf 3326223))) (node (node (lf 119857237680274) (lf 8855419025868775440412) (lf 119857237680274) (lf 119857237680274)) (node (lf 11732417495893935570990) (lf 7114162234) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 61029808365607) (lf 1103489669972656136) (lf 61029808365607) (lf 61029808365607)) (node (lf 3547567) (lf 747672307484590088) (lf 3547567) (lf 3547567))) (node (node (lf 12148121765) (lf 9371909854331165917228) (lf 12148121765) (lf 12148121765)) (node (lf 117661167575234) (lf 8486529200181396406336) (lf 117661167575234) (lf 117661167575234)) (node (lf 1657386792661942320) (lf 1130494776001740822) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 10200743943) (lf 7305604284502109274124) (lf 10200743943) (lf 10200743943)))) (node (node (node (lf 221195) (lf 9150449835259330035736) (lf 891813891356016662) (lf 221195)) (node (lf 4228243495) (lf 8486484157588052852788) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 125358687682646) (lf 14430134467) (lf 14430134467)) (node (lf 140203773386943) (lf 1103489671985922086) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 810733705035423876) (lf 8486322014807327686684) (lf 909828291207708714) (lf 810733705035423876)) (node (lf 7010591510958326464662) (lf 8486466144289054965814) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12913288357932669026382) (lf 1026943867457142880) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3178785) (lf 1130534361507938372) (lf 3178785) (lf 3178785))) (node (node (lf 846763051944411276) (lf 810742496027377708) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197744817) (lf 1035947767908483130) (lf 141300197744817) (lf 141300197744817)) (node (lf 7584145481) (lf 134699569905676) (lf 7584145481) (lf 7584145481)) (node (lf 3244369) (lf 8781397851398063046664) (lf 3244369) (lf 3244369))) (node (node (lf 88859811120685952352403462) (lf 9150666019036560490540) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614661) (lf 981894675969966152) (lf 114912455614661) (lf 114912455614661)) (node (lf 1666396739890462770) (lf 1103512760656707606) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 5100748807) (lf 7010528436916257636364) (lf 5100748807) (lf 5100748807))))) (node (node (node (node (lf 1335429) (lf 15435874315) (lf 828747003763834900) (lf 1335429)) (node (lf 1400875) (lf 981883680853540916) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 8855446071655795523656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 137999849668640) (lf 2023543) (lf 2023543))) (node (node (lf 647215) (lf 139648178307096) (lf 1071957876719599642) (lf 647215)) (node (lf 3959857203) (lf 900819985864540214) (lf 3959857203) (lf 3959857203)) (node (lf 16711950551) (lf 15301689444) (lf 16711950551) (lf 16711950551)) (node (lf 3252619) (lf 1130525563669954602) (lf 3252619) (lf 3252619))) (node (node (lf 18143619768329) (lf 9371810766343270563868) (lf 1071964475802632260) (lf 18143619768329)) (node (lf 12953526425) (lf 1116992771199942710) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490641) (lf 9150666050922397696102) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178801) (lf 6493884492663606050824) (lf 3178801) (lf 3178801))) (node (node (lf 2885984291) (lf 105564659515436) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 109964048269376) (lf 15235375299) (lf 15235375299)) (node (lf 1957999) (lf 1130485979774369812) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 7674737322161552801800) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 7895981166252251250712) (lf 855785094202769428) (lf 4630814725)) (node (lf 26941055131685) (lf 9371810779537410097204) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 9372062992111659581512) (lf 7449747535) (lf 7449747535)) (node (lf 17114783959) (lf 138002668584992) (lf 17114783959) (lf 17114783959))) (node (node (lf 1812127763) (lf 9371972893730832941080) (lf 936853181466918944) (lf 1812127763)) (node (lf 103915996995749) (lf 8265006136212335362102) (lf 103915996995749) (lf 103915996995749)) (node (lf 6376087627) (lf 981902373625217110) (lf 6376087627) (lf 6376087627)) (node (lf 3326217) (lf 1130525564072607792) (lf 3326217) (lf 3326217))) (node (node (lf 828746454143238280) (lf 117658213859356) (lf 8781650087062056714310) (lf 828746454143238280)) (node (lf 12684992669) (lf 1144019866924613690) (lf 12684992669) (lf 12684992669)) (node (lf 6778560549) (lf 137997836353544) (lf 6778560549) (lf 6778560549)) (node (lf 3440955) (lf 6051207670890045292552) (lf 3440955) (lf 3440955))) (node (node (lf 55528894275619) (lf 119858310889516) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630151028807) (lf 136352327729216) (lf 56630151028807) (lf 56630151028807)) (node (lf 140203907735783) (lf 1103490770289606676) (lf 140203907735783) (lf 140203907735783)) (node (lf 3539321) (lf 8191020978444014092300) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13745036271621) (lf 7084369463003828371480) (lf 891795194289324054) (lf 13745036271621)) (node (lf 8707709976289488486564) (lf 125356405981236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553901350691461298454544) (lf 1117015860944044108) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2105589) (lf 1130514568150859812) (lf 2105589) (lf 2105589))) (node (node (lf 10182728842672787832836) (lf 7379508363183486566428) (lf 891813892429758502) (lf 10182728842672787832836)) (node (lf 11437260579116744491030) (lf 1116992771199696950) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 794653) (lf 9371954915616207143002) (lf 794653) (lf 794653)) (node (lf 3162391) (lf 1130511271360757822) (lf 3162391) (lf 3162391))) (node (node (lf 2214830107) (lf 8486511165991677591580) (lf 2214830107) (lf 2214830107)) (node (lf 12953575607) (lf 15033172026) (lf 12953575607) (lf 12953575607)) (node (lf 131407143297191) (lf 1130514566271811592) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342661) (lf 855758700152094728) (lf 3342661) (lf 3342661))) (node (node (lf 15369412773) (lf 8486529189186280128556) (lf 15369412773) (lf 15369412773)) (node (lf 126458200121538) (lf 9371972915721065496640) (lf 126458200121538) (lf 126458200121538)) (node (lf 132507191877809) (lf 1130500273559961622) (lf 132507191877809) (lf 132507191877809)) (node (lf 10469212167) (lf 792710503452639244) (lf 10469212167) (lf 10469212167)))) (node (node (node (lf 42334217805837) (lf 8043681219631762702360) (lf 1071957876451164182) (lf 42334217805837)) (node (lf 35737416622125) (lf 8412724202890844700724) (lf 35737416622125) (lf 35737416622125)) (node (lf 981902380672499858) (lf 136353804124246) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9445881521099197104318) (lf 1130514568285077542) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 47832446984211) (lf 864776894657544220) (lf 7231979454286396899370) (lf 47832446984211)) (node (lf 9076653869361651826838) (lf 8265123229802647207990) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321435) (lf 9150621011627589025888) (lf 15101321435) (lf 15101321435)) (node (lf 3326241) (lf 1130525565549002822) (lf 3326241) (lf 3326241))) (node (node (lf 1826971) (lf 9150395803058917769260) (lf 1826971) (lf 1826971)) (node (lf 1153027620231151792) (lf 1144037459110920250) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8121000009) (lf 1130494775330652172) (lf 8121000009) (lf 8121000009)) (node (lf 3424599) (lf 7453250292487068925960) (lf 3424599) (lf 3424599))) (node (node (lf 126456052375714) (lf 7084369478396991160372) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912455614601) (lf 1144024264971223112) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007251) (lf 1130494776270176282) (lf 2007251) (lf 2007251)) (node (lf 7114014731) (lf 855785093665898508) (lf 7114014731) (lf 7114014731)))))) (node (node (node (node (node (lf 286725) (lf 1080969471201902599) (lf 1071957875780075532) (lf 286725)) (node (lf 11879637129) (lf 8043600170231632674868) (lf 11879637129) (lf 11879637129)) (node (lf 14027399305) (lf 126457259802696) (lf 14027399305) (lf 14027399305)) (node (lf 2023603) (lf 1130507970409906202) (lf 2023603) (lf 2023603))) (node (node (lf 94568470126724) (lf 963853888912982040) (lf 8191246163922941165590) (lf 94568470126724)) (node (lf 11216124826914795126800) (lf 8855464075059188760628) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104419007622332438) (lf 14630600794) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249018097) (lf 1103512761730449446) (lf 17249018097) (lf 17249018097))) (node (node (lf 10256777044238822162438) (lf 1008892084880883740) (lf 8781505959779352690736) (lf 10256777044238822162438)) (node (lf 12953526455) (lf 8486511180285328752694) (lf 12953526455) (lf 12953526455)) (node (lf 14967070935) (lf 9150621013826612281444) (lf 14967070935) (lf 14967070935)) (node (lf 3162407) (lf 1130525565817438282) (lf 3162407) (lf 3162407))) (node (node (lf 35736342732825) (lf 7896026213243641315372) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033730115) (lf 1144039658134208570) (lf 5033730115) (lf 5033730115)) (node (lf 1621361844068057160) (lf 134702523580428) (lf 1621361844068057160) (lf 1621361844068057160)) (node (lf 3318163) (lf 909828288926007304) (lf 3318163) (lf 3318163)))) (node (node (node (lf 106663500726404) (lf 17046683659) (lf 747678904554356756) (lf 106663500726404)) (node (lf 58827831894059) (lf 1116991671687921716) (lf 58827831894059) (lf 58827831894059)) (node (lf 14631395522) (lf 9150611991234194735176) (lf 14631395522) (lf 14631395522)) (node (lf 8523800679) (lf 16443179040) (lf 8523800679) (lf 8523800679))) (node (node (lf 5435957261) (lf 8855401009271242670104) (lf 101166210138144) (lf 5435957261)) (node (lf 12148170915) (lf 1008906378532044854) (lf 12148170915) (lf 12148170915)) (node (lf 16711950537) (lf 131956831289446) (lf 16711950537) (lf 16711950537)) (node (lf 3326211) (lf 1103486374122078256) (lf 3326211) (lf 3326211))) (node (node (lf 1261025489527668744) (lf 8265042150715703230492) (lf 1071971072872398928) (lf 1261025489527668744)) (node (lf 34638576050203) (lf 900825483422728250) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 1144050653250650218) (lf 7181475939) (lf 7181475939)) (node (lf 3375413) (lf 5682263782215928414216) (lf 3375413) (lf 3375413))) (node (node (lf 11476967587) (lf 9371810775139363586092) (lf 11476967587) (lf 11476967587)) (node (lf 11953940559313576148996) (lf 9371846814931498893376) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 69826572574823) (lf 1130493676355878932) (lf 69826572574823) (lf 69826572574823)) (node (lf 3482023) (lf 666609712812425228) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 9371720692151699734552) (lf 7231979442191768993812) (lf 10000375941)) (node (lf 1351104630041640972) (lf 9150485879449511854132) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731143) (lf 15435874380) (lf 7449731143) (lf 7449731143)) (node (lf 9372063017957162926262) (lf 1103475378200330276) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10403094675) (lf 1080947480969691160) (lf 828755800930730020) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 9371810780636921724982) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232909840411) (lf 8486529212276024311894) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 134703329247300) (lf 3293453) (lf 3293453))) (node (node (lf 50031738707987) (lf 10469851164) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823350956091) (lf 1080973869248479290) (lf 69823350956091) (lf 69823350956091)) (node (lf 1099004218327990436) (lf 1130496974085505032) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277119) (lf 7231799291609604079624) (lf 3277119) (lf 3277119))) (node (node (lf 10773348927599370608674) (lf 131952938975276) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 98531217821732469624815622) (lf 8412697187890150195264) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139654084813030) (lf 1130534358286712852) (lf 139654084813030) (lf 139654084813030)) (node (lf 3383707) (lf 6493929530858903093260) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205138888510980100) (lf 864774695634288664) (lf 7010501420816051503126) (lf 9740205138888510980100)) (node (lf 3288719403) (lf 139650057355316) (lf 3288719403) (lf 3288719403)) (node (lf 16107962577) (lf 1080990361923141708) (lf 16107962577) (lf 16107962577)) (node (lf 1941693) (lf 1130496976098770982) (lf 1941693) (lf 1941693))) (node (node (lf 99516071190661) (lf 9150395794262824747036) (lf 7231979452087373643814) (lf 99516071190661)) (node (lf 101717107957911) (lf 125356540198966) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825498701915) (lf 8855473103149164445786) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424537) (lf 1130534361105285182) (lf 3424537) (lf 3424537))) (node (node (lf 86322065875085) (lf 9150611967044938924060) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 17046683706) (lf 1581121) (lf 1581121)) (node (lf 1108012517094375590) (lf 1103512759717183496) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3293511) (lf 6272631650169745866760) (lf 3293511) (lf 3293511))) (node (node (lf 8412526040113556504708) (lf 1035922479409578028) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416071) (lf 1080969471202246720) (lf 5436416071) (lf 5436416071)) (node (lf 1085498367919390896) (lf 1130511268676403222) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 12080021515) (lf 909804095509102604) (lf 12080021515) (lf 12080021515))))) (node (node (node (node (lf 286731) (lf 1026930672914726923) (lf 8191264172823892541452) (lf 286731)) (node (lf 12416491657) (lf 8855256909476329340980) (lf 12416491657) (lf 12416491657)) (node (lf 50032947060803) (lf 139651399532616) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859795) (lf 1130514567479771162) (lf 1859795) (lf 1859795))) (node (node (lf 94568470126724) (lf 117657945423896) (lf 101165404782618) (lf 94568470126724)) (node (lf 12953460909) (lf 9150620987438333214772) (lf 12953460909) (lf 12953460909)) (node (lf 14967038151) (lf 125359358771296) (lf 14967038151) (lf 14967038151)) (node (lf 17248952513) (lf 138001058709546) (lf 17248952513) (lf 17248952513))) (node (node (lf 118209782161559) (lf 864776895462899740) (lf 936853188446388286) (lf 118209782161559)) (node (lf 16711622839) (lf 8855464076158700388406) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 1144039658134257764) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 1130534362313244752) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293657) (lf 9150404810258172526636) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624713411) (lf 1144040757645852730) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098538) (lf 1103490769752735756) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3228009) (lf 7231979435594699227144) (lf 3228009) (lf 3228009)))) (node (node (node (lf 2483101701) (lf 7379400274593406222360) (lf 855765297221861396) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 105565196386356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 9150620998433449492552) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798647) (lf 134703328296992) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288604689) (lf 9371927857734559154200) (lf 855777391849848864) (lf 3288604689)) (node (lf 819754100241744018) (lf 1116992771199549494) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123159665246360) (lf 16643981418) (lf 123159665246360) (lf 123159665246360)) (node (lf 3547567) (lf 1103490772168654896) (lf 3547567) (lf 3547567))) (node (node (lf 101715094462601) (lf 9371846795140289593372) (lf 8191237178713918963774) (lf 101715094462601)) (node (lf 1414164371814563866) (lf 981890277923356730) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15369789635) (lf 1103463281693196296) (lf 15369789635) (lf 15369789635)) (node (lf 3522869) (lf 6272559592575707807752) (lf 3522869) (lf 3522869))) (node (node (lf 12013854883) (lf 8265042159511796252716) (lf 12013854883) (lf 12013854883)) (node (lf 109964384813188) (lf 117660629778496) (lf 109964384813188) (lf 109964384813188)) (node (lf 69826438324327) (lf 1103478675661520916) (lf 69826438324327) (lf 69826438324327)) (node (lf 3252619) (lf 6493920523659648335884) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 8412526029114077249560) (lf 8191264177221939052564) (lf 13221666949)) (node (lf 95119232770189) (lf 1008905279020564532) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434569) (lf 17046683724) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130745) (lf 134702523777060) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161207443) (lf 9372062965723380514840) (lf 7305766427282834440228) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 8412616117599299239990) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1126021967331803290) (lf 9150621006130030886998) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244303) (lf 134704134553680) (lf 3244303) (lf 3244303))) (node (node (lf 10404369013426299748362) (lf 8043744272225569259548) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 34638576148527) (lf 119852807847994) (lf 34638576148527) (lf 34638576148527)) (node (lf 7449927751) (lf 138001058430984) (lf 7449927751) (lf 7449927751)) (node (lf 3440961) (lf 693629111553441800) (lf 3440961) (lf 3440961))) (node (node (lf 12148056227) (lf 8412679162496524402732) (lf 12148056227) (lf 12148056227)) (node (lf 127007083520195) (lf 9371927879724791709760) (lf 127007083520195) (lf 127007083520195)) (node (lf 7584210993) (lf 1103472078725873686) (lf 7584210993) (lf 7584210993)) (node (lf 3506559) (lf 828747003226963980) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13490135177) (lf 1116976278525132824) (lf 828759098526138390) (lf 13490135177)) (node (lf 3154468903) (lf 8855401024664405458996) (lf 3154468903) (lf 3154468903)) (node (lf 5839151171) (lf 1117024657037197388) (lf 5839151171) (lf 5839151171)) (node (lf 1720444884563640414) (lf 138001058676774) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 810733705035423890) (lf 819740899189112860) (lf 855785095679164458) (lf 810733705035423890)) (node (lf 135802102669463) (lf 136351656640566) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825364451407) (lf 9150666044325327929434) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244315) (lf 1103496271069052996) (lf 3244315) (lf 3244315))) (node (node (lf 86321998758028) (lf 9150666010240467468316) (lf 86321998758028) (lf 86321998758028)) (node (lf 175926222913568) (lf 1144031961552699450) (lf 175926222913568) (lf 175926222913568)) (node (lf 8121016421) (lf 1103464381473275916) (lf 8121016421) (lf 8121016421)) (node (lf 3244363) (lf 7010510420318724866056) (lf 3244363) (lf 3244363))) (node (node (lf 10847144907794593103878) (lf 1080958476085968940) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 9372026958916594040896) (lf 44535120437257) (lf 44535120437257)) (node (lf 974947) (lf 1130517865746268182) (lf 974947) (lf 974947)) (node (lf 12214255627) (lf 828753600296828940) (lf 12214255627) (lf 12214255627))))) (node (node (node (node (lf 548899) (lf 14630469643) (lf 7231799298206673846292) (lf 548899)) (node (lf 101166211170440) (lf 900818886352912436) (lf 101166211170440) (lf 101166211170440)) (node (lf 58829979607107) (lf 8855419050058031251528) (lf 58829979607107) (lf 58829979607107)) (node (lf 2040053) (lf 134701180551200) (lf 2040053) (lf 2040053))) (node (node (lf 385035) (lf 10201415704) (lf 828753601236353050) (lf 385035)) (node (lf 131954281685164) (lf 9372026952319524274228) (lf 131954281685164) (lf 131954281685164)) (node (lf 16577650839) (lf 136354475212896) (lf 16577650839) (lf 16577650839)) (node (lf 3195139) (lf 1130512369530224682) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 8265006121918684200988) (lf 909834889216999492) (lf 1253401)) (node (lf 12416622745) (lf 8855473083357955145782) (lf 12416622745) (lf 12416622745)) (node (lf 6510223393) (lf 1080990361923174502) (lf 6510223393) (lf 6510223393)) (node (lf 3260715) (lf 630578716770140168) (lf 3260715) (lf 3260715))) (node (node (lf 10625756967207516176400) (lf 981879282807029804) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 14161600707) (lf 1117024657037197370) (lf 14161600707) (lf 14161600707)) (node (lf 16175177901) (lf 1130525561656688652) (lf 16175177901) (lf 16175177901)) (node (lf 3391851) (lf 7305793433487435923464) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630618117) (lf 9371648634557661675544) (lf 7305649324896429572116) (lf 4630618117)) (node (lf 11544125602) (lf 864790091615698996) (lf 11544125602) (lf 11544125602)) (node (lf 5436465227) (lf 1144024264971468872) (lf 5436465227) (lf 5436465227)) (node (lf 16712130775) (lf 134703730999328) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 1026904285038542872) (lf 108863999754272) (lf 1543675923)) (node (lf 1387137825643986964) (lf 105565330604086) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136354475868312) (lf 139654620758136) (lf 136354475868312) (lf 136354475868312)) (node (lf 3227913) (lf 1103496269726875696) (lf 3227913) (lf 3227913))) (node (node (lf 10268876937) (lf 1080949679992700956) (lf 7453376426261984362564) (lf 10268876937)) (node (lf 12953559197) (lf 105560230330426) (lf 12953559197) (lf 12953559197)) (node (lf 1035953273856082082) (lf 1103466580228128776) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522871) (lf 7453151213295266594824) (lf 3522871) (lf 3522871))) (node (node (lf 8338730055520019054755) (lf 11543347244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125357748953220) (lf 126456722931776) (lf 125357748953220) (lf 125357748953220)) (node (lf 69826438291535) (lf 1103486372243030036) (lf 69826438291535) (lf 69826438291535)) (node (lf 3449251) (lf 7305577262904345001996) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 9150395792063801491480) (lf 101165136347158) (lf 319495)) (node (lf 103915460010125) (lf 117659824472116) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553310987325458780586000) (lf 1035947767908483148) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105595) (lf 1130511269615927332) (lf 2105595) (lf 2105595))) (node (node (lf 29139004497941) (lf 9150359765465805717532) (lf 828759099599880230) (lf 29139004497941)) (node (lf 34638307581975) (lf 9371846809433940754486) (lf 34638307581975) (lf 34638307581975)) (node (lf 745549) (lf 9372026971011221946454) (lf 745549) (lf 745549)) (node (lf 3178773) (lf 134706147819630) (lf 3178773) (lf 3178773))) (node (node (lf 1286173) (lf 9150566931048665137180) (lf 1286173) (lf 1286173)) (node (lf 11732696719620923932718) (lf 136347495530554) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 61029808136231) (lf 1103490769484300296) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178821) (lf 765686706262507528) (lf 3178821) (lf 3178821))) (node (node (lf 11611185285) (lf 8486484153190006341676) (lf 11611185285) (lf 11611185285)) (node (lf 126457260597442) (lf 1026926275271098432) (lf 126457260597442) (lf 126457260597442)) (node (lf 132507192107217) (lf 1103475377260806166) (lf 132507192107217) (lf 132507192107217)) (node (lf 10200743947) (lf 7453178237092054122508) (lf 10200743947) (lf 10200743947)))) (node (node (node (lf 352267) (lf 9371810764144247308312) (lf 909828289865531414) (lf 352267)) (node (lf 7449468967) (lf 981883681927544884) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 126458199326806) (lf 14430134419) (lf 14430134419)) (node (lf 9445881521099734106334) (lf 1130511269750145062) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1237015) (lf 819740901202378780) (lf 936849888971980842) (lf 1237015)) (node (lf 9076653869361651925158) (lf 963870382929657910) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913288357382577635406) (lf 8855464099248444571744) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3211553) (lf 1130514570432561222) (lf 3211553) (lf 3211553))) (node (node (lf 103364630315148) (lf 98967589650476) (lf 103364630315148) (lf 103364630315148)) (node (lf 869299194305118384) (lf 119853881704506) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8121016393) (lf 137998104789004) (lf 8121016393) (lf 8121016393)) (node (lf 3260753) (lf 6494019600652427411464) (lf 3260753) (lf 3260753))) (node (node (lf 12282290339) (lf 9372026947921477763116) (lf 12282290339) (lf 12282290339)) (node (lf 13490512069) (lf 1008916274136842312) (lf 13490512069) (lf 13490512069)) (node (lf 2023669) (lf 1130534358420930582) (lf 2023669) (lf 2023669)) (node (lf 475147) (lf 7453250294686092181516) (lf 475147) (lf 475147))))) (node (node (node (node (lf 1597573) (lf 868363) (lf 7010456383720266088468) (lf 1597573)) (node (lf 32438747504683) (lf 1026919677798334516) (lf 32438747504683) (lf 32438747504683)) (node (lf 14631395522) (lf 9371954905720602493000) (lf 14631395522) (lf 14631395522)) (node (lf 8523817079) (lf 134701583253536) (lf 8523817079) (lf 8523817079))) (node (node (lf 9961593105863934033926) (lf 8043744270026546003992) (lf 765702099425329184) (lf 9961593105863934033926)) (node (lf 3959873587) (lf 100060658876470) (lf 3959873587) (lf 3959873587)) (node (lf 15101255833) (lf 131956697071716) (lf 15101255833) (lf 15101255833)) (node (lf 3260675) (lf 1103512761998884906) (lf 3260675) (lf 3260675))) (node (node (lf 18143619751945) (lf 900805692481929244) (lf 909835988728627270) (lf 18143619751945)) (node (lf 16711688377) (lf 1144014369366818870) (lf 16711688377) (lf 16711688377)) (node (lf 17248821457) (lf 9372026979807314968678) (lf 17248821457) (lf 17248821457)) (node (lf 3211569) (lf 7010393326728413020168) (lf 3211569) (lf 3211569))) (node (node (lf 2886000675) (lf 8043645201829859950636) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 7896107289032050409536) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856929895) (lf 1130488178797658132) (lf 62129856929895) (lf 62129856929895)) (node (lf 3309935) (lf 8781541966586139164680) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9463472261) (lf 8412490000317058220056) (lf 882806691967041556) (lf 9463472261)) (node (lf 26941055131661) (lf 900818886621462580) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 14362001484) (lf 5302214727) (lf 5302214727)) (node (lf 17114783927) (lf 138003608223776) (lf 17114783927) (lf 17114783927))) (node (node (lf 3422740499) (lf 1035911484293300248) (lf 909835981346619424) (lf 3422740499)) (node (lf 99517816152213) (lf 8412580088802280210486) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376087579) (lf 9150566962934502342742) (lf 6376087579) (lf 6376087579)) (node (lf 3178765) (lf 1103512762401538096) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 119857237147676) (lf 1269787) (lf 1269787)) (node (lf 864795044384964764) (lf 109956263641146) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1603336999258325028) (lf 1103472077786349576) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473723) (lf 6124994647185017716744) (lf 3473723) (lf 3473723))) (node (node (lf 29140078338053) (lf 123156845821996) (lf 29140078338053) (lf 29140078338053)) (node (lf 56630687899719) (lf 139650862661696) (lf 56630687899719) (lf 56630687899719)) (node (lf 139654084813030) (lf 1130512368053829652) (lf 139654084813030) (lf 139654084813030)) (node (lf 3187075) (lf 8781316788803793485836) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133852209157) (lf 100065759117336) (lf 1071939182068498454) (lf 40133852209157)) (node (lf 8707655931444491223180) (lf 126455917625396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353737) (lf 1144037459110920268) (lf 132506252353737) (lf 132506252353737)) (node (lf 2105581) (lf 1103496268921569316) (lf 2105581) (lf 2105581))) (node (node (lf 99516071190675) (lf 810733699934355484) (lf 909828290939273254) (lf 99516071190675)) (node (lf 11437512784544503578662) (lf 1144014369366573110) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 630813) (lf 8486529214475047567450) (lf 630813) (lf 630813)) (node (lf 3211543) (lf 1130512370872401982) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 8855446047466539712540) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117047) (lf 15301640250) (lf 140200686117047) (lf 140200686117047)) (node (lf 135805189808295) (lf 1103496267042521096) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162439) (lf 882780298318970888) (lf 3162439) (lf 3162439))) (node (node (lf 15369281669) (lf 1026915280154820652) (lf 15369281669) (lf 15369281669)) (node (lf 1646665) (lf 1035933474525855808) (lf 1646665) (lf 1646665)) (node (lf 132507057660081) (lf 134702523662358) (lf 132507057660081) (lf 132507057660081)) (node (lf 10469212171) (lf 101164465258508) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 80999653353768227677749252) (lf 8412616101106624823320) (lf 7231979443291280621590) (lf 80999653353768227677749252)) (node (lf 35737416605713) (lf 8486511179185817124916) (lf 35737416605713) (lf 35737416605713)) (node (lf 1761367) (lf 139652339056726) (lf 1761367) (lf 1761367)) (node (lf 17249067257) (lf 1103496269055787046) (lf 17249067257) (lf 17249067257))) (node (node (lf 10256632912558071889926) (lf 900805692213379100) (lf 8781505956480817807402) (lf 10256632912558071889926)) (node (lf 9076653868811560468630) (lf 8486484158687564480566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202833862871) (lf 9371981940512506298464) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178789) (lf 1103512763877933126) (lf 3178789) (lf 3178789))) (node (node (lf 1564823) (lf 819749694074175532) (lf 1564823) (lf 1564823)) (node (lf 1153027620231119024) (lf 1035953265466703930) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8121098313) (lf 1103475376589717516) (lf 8121098313) (lf 8121098313)) (node (lf 3490135) (lf 7453277314084833198088) (lf 3490135) (lf 3490135))) (node (node (lf 11879637157) (lf 7379517383576880857140) (lf 11879637157) (lf 11879637157)) (node (lf 13490512009) (lf 117661166649416) (lf 13490512009) (lf 13490512009)) (node (lf 2007219) (lf 1130496975293464602) (lf 2007219) (lf 2007219)) (node (lf 12885426187) (lf 882806691430170636) (lf 12885426187) (lf 12885426187)))))))
set_option maxRecDepth 524288 in
private def p36267 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd9416882031bc2480c7525223a436027a901d20d2405485e90b809ea4431ebc370521f8ca62fbc5f385af17c1487632c86570bc9486e37092198f5e1b3a901cd4f00aa09b40558e291c0a480c08e80bd242f1b440d580fea42b1b4c14492138d4a1c92908c00907891c461368655050a46fc38e800b00aa016434a8dd91bd21c44637822b241f162c6f5520d80ea01dc6ff520b8092022a904ce51047a3a3a903c7bf0db91a6632d865923ee0974469818302fe05ec8ff807704e61a647268dd11bf6386473080af08924804350811d1ca208246a0520182ae056404380471b4d1a6646991f723fe09cc03b817f03061a647128ddd1d7a11248fd92011a951a8602a86a0a403082475251fb80aa00bc054811d2373018c04f91b90d651a6646991f723f647fc0ce827300ee05ec0bf81830cb6196412e86550ca61824300823d0d324804174836503fa0d9c14285610e3a31bc34a87110456162c6f5805523551a6632a8091015e1a64902c4231c71480e6f08ed500aa112404f52018caa378402a869908463b328ffc17b02fe060c7468dff1bb23a74710826d00ea015422480af013e1b2c34a871d1d1e09b432982e906ca0d9c8fec5cf051527663ce86f08d3309cc03b86550886162c4ec822b0e261a64366809f015e37e42638e3ea3f7007432d865923ee47d612e808a9caf395c6a083e51cb546ae13980771d6a397471c8f07047a02bc22491be91a7196c32c88d32356473c8fa91f984ba47de0d68238a3eb473c8f78ed8a3e70fd41d851f18a9a0f2a8f7c65306e6479e1748364a39f3a248f78ec123e2234c8f3824b1d4209bc03b80570ca6060c78891b3013e1b3c34e870b23820b448e751f1a3de3b047218653015235a40bf91f1239f473c1b251f18c1a180410882faa3df46ac7328e890336234c11d817b1c2a01d48f891ef015e390a8f8d1b303063c428f7c26900ae194c04f91bf0d9e0d9c34e83650e160b440f651aba3ce234c11d8653049e09447508ec100ee099c0c1817f1e2237dc72191b300aa02bc04f86cf0d3a1c2c8d58e89237e47048f6c36705a20d928d5d1e711a6093c750807704a23b0413381831e2246cc0bf8df700aa390c057809f0d961a5438e823b050a194c1b391ab06c946a68d48706a3d71efc38351e79b32234c8f28e43014601cc32d865923ce3a84131818302fe05ec7888df71c2a056c8f6811d23d547b602a91b3089e027c13781ff1d1147ae1068d68a3d31f0437651e79b32234c8f28e43014601cc11d8655049208e47328025006a05ec70a815b00fe1afc34a86eb030605fc2138f111bee3c2405e84c70295479632d865904c2478e13291e1834e08e28efc7bf0ebd477637687c10d99234e4698ed8a3b71bd40c9444f817a015422748d3846a3a843298e4311a63b041b9836505a20bac1748df71d1201540cf826f041608440f68e651ad21c1c01780a9023a3bd634a86b300c5234e11a8ea111a608f4732823f1b320124721820f1ad23bd40ab80869deb014c057826700ee060c0bf817b1e2237dc70a91b3023a1a8605e809f089f1b2c36686cf0d2a1a6434e86f50dda1b840c9814b09ca04021dec0af00ae064437a86f90df61a5434e86a10d961c1c35b8723013e07bc0348063051615341de844f00623c04787915d1de947660f691d78dc647563ce870ca3a703fc03191d18dba46a63df86b2939b1bdc3e086d891a746a432a860b0c02060c0bf817b1e2237dc4698f0918de3c0424c84831399473e1b98ed8a39b00fc04551cb8d4a1c3a8e4c4c708463c228e3c7c90f2f1f0c3cb51c58e1e470e04f86a50da547060cf81eca37f0a148dec09f23771c748dcc7bf0d95234e70a8e431b8e196c32a84c711a646de0b98171008e022a6e3c15702b2056c6e38d99236b011c04351b38caa111422087a59e0231bc78446ab8d561e928d8c4e30a4146be304860103f6158a8d6c1dd18d146ae1748ed8a353060c0bd8f11097e38528d3c6530b911cde2e485e48cf31a042de86788d5f1abc39b5185a30a1ce28d2c1af036218528d1d18b0d631ac43e251a1821e0bea8cfc61f0ce545fe8bf8738a33b0a748cdc64b056a46663d991978f861ca28c9c61b232546563a7836a8d631ac43d8864aa3270a9416451918c2e1a1c328518f8c3e192a0d4c1a9004d4636358874aa31718ac3395189831e0db2398c74b0e571f1c39846a98e560db4354874ea30f1f148c2c7c70e4d460e14d82b4a30303ec17047ad8f5a17d2374c6530c6619e2356c6ad0dd145fe3e387b0a2fb1aa439a82e08ef71f1c3bd517b8f6e1caa8bcc021004614da8bbc6090bf64552141c283031a0dba8bac67f0ca145ce315834b05bd45c600d8023075d09360d3824d046131be1ca842698d3186c1888333058d31866308c6f0ada15e46344c6f98de15bc6334c6198ca318c2b98c60a2df0a1c8b6c7070f7e1c728b5c76503571e7437141a9835206ac30a5169880e01c28b3c653172945963df87708a3b147433451639aba131c6b251618c3607742a5515f871e107a8aec3f5071a0f5a8adc3fd07ad45662018070a2af0ff41ea5155866e19a28a9c1ad046145463098605061a07ec17d514f8aba44fa8a6c6710f62452e3e387c4a293188c32551478c4a192a8a2c64b0be20aca8a1c5a30b4a027a8a0c29f06860caa89fc1ad03f9) (ReplayFast.packedGroup 6 0x15145ef856f17ad0cbe2fc860d0c1218043298659163e0be417f830f040207ec69385451a3615bc68742a3865a0cbc151829f053a087c36bc6d90dae05ec69c8e05254708441078e01047a37ea36bc23b1c0e354c0bc8de32546362c9528db91c5a04640bc8de3254a36e402a80ff0dba1b8c3df879d0dae1c3406d91c1007239cc1018e52a547090411f8e53041a3aa236cd2a31c0e38b40bc8de30152047495380530476018c35986b50f7e1f0438386d9238239cc06d8d8b048208fc72981ff1d51036e32a92a51b72036c0ab81550036021a952c65525494a9e32a802b005a362c6dc92a5818e059c0aa52a380a601dc0bd817f030637247098df90152047407f86e30f3a1b4404f92a1888248ac707529f860e0c44506529d853e0d4419647c58f8e1f148cf529b8db21f0435a52999bfe162c7075163a2c634e2917c5ed0b890a36146827b0cb6194c32b922f051a4a1c3068601252f05fc17d52958c12180432992938ace1722948c26704d2399a945d2371cce3a5c2a981f2a50f09ec179865b0cae0e0492bc65306ca07ec8d3428d846a09ec329925705e605fc0bd81830b92171490685cb250e08240fd855d24e60d941b3828d0e421ebc35b92911bb234d46f9826700a64a2c8de5291a4e601549468e211c7e38d4133844523794a3602a928f04ce46f49458efd251a3592947c0551a8e3a5c946c11d07d601a2945c44508824a269158ef6a50f195430486011baa399c70e8e850ace015413380af18de46f42208e7ca3cb111422091e4a50b4a149438d6d02b235ca943c16302b6367a942cda31bf2057c6bb5257a4e2495a93ec0af1aed495e943927d03d208d430486010ca64a1405280b3015e17246bb8e3d24ae159a6d3cda702323742943d27d046a49cc942c26903d2015c30486010ca6060c2e485c50b9605ec2b3920d07724a148de928108823a72942c26900ae194c2e485c50a9a172c8b7922ca4fb09ec179526da4fa49b46c05283823a018a940c6551d3231bc74b527f8f5e1c2a93ec243047e392293dc6f924ef1ebc35b526f8caa35746378d58a4d7015c935526980ea49da929c6550886111c8f2ce7d18de39ea75cc055013e486c08348c1817a49da179c2f3013649a49158e7c85e705fc04d923124d205fc4698eb90136196432b86090c0249c4179820f0bca158c9158deb1aba173c2a888c1023a38e28d5d18506591a563e3873885e749a475c809b11a6196c32c86570c1218042f2856305e6397493a85cf0aa2097472491ab24a50bce30485f90cb2151410a92710cb6479434a927504ba173c179823d048649ba93ac65524e91a560cd805704da499c93d81ef0b9e1c1c34a871d050e02bc71c51e58caa31bc93d85cf0aa20bcc68291e50a7a00fc77683f900e149ee11d823d24f308d474c527782f637f293ac239004a109a939c0af015634f290fc65317be487c2d38beaa4e3194c18e830d06c949be8e68d80a4d349a44698eb90136196432b86550c1218042f285630b9e15446738d170826319a936c23d1af549a604d92691cdd49ae0168062a4d3026c70e88d301363ae40bf92691cce162c6ea8055088601e413686590cae194c057809f0d961a5438e85e50b9e46f4145823d06ce39141b2820f061a351408e88c6a4d3375402a844300f209b411a823b1c3a1c460578710a4cf39f42ab8ef6a4cb1f0436051bda37a0a1a931c54f1cf5498632a8dfd1c1e155c6378e0ca4bf02bc70e525d8d96027a92dc049010d496603b8057033e48b411587090f821c4a92bc03f07fa01c290cd2190e15495602b922ca35746ac68b52538ca6279c4f685a105e549460ad924f813e0204926c6cb0f7e1afa925c03f010d235646a88e503822592924c5a112d5491e3298b8f0b422e22922c65b248601c40948170a487196c01f804102e9490622184471ded1a96383870f0d2a1a943598767242148fe367809e8d3b027c36586cf0d2a1a74359876324234844033523d813e0f14367923b8f5e1d8a91cc70f0f0e1d9a91bc05700b239ea91ac1ef2467066411c522d833e07ba75cc17f1d7148ae32a8422a357088c5c54eb99bba48ac8d588d313ee026c73582770c1218040c18ebd1c4a02c40548eb91a9648c410785630aa248b2918c65b0cae194c306860105f648be1c08364a45b00fc02b865b0cb239340cd81ef0e1e1a943b3922d004a08e48fa522d8caa109c8ad8eb51d620f2e1c48483079548ae46989f7013639ac13b805702f6380403a809f0d9e1a74385855103de06640cf82391d1946ae46989f7013639ac13b805723ca361411a8e8d2356067c13b80570d9e1a7438591ff8aa207ba8d5c073013e028c71249f78caa110c2238eb518de3ac234cc58b0712131c20e42f38ca627a417989ee8137234c8ff869901350bce2d789f68137196c32b865301360e041b282f303063a9413980771b1208fc0528ed51bc2112402a8711813e1b2c34a871d0b9e0a1a04dc27300ee479411a865304020ba4104836506ce060c0bf809b23561c446bb8d711af647ec69651ab9c4a39346a591fb1bb91c4603b823f014a1c4204dc6550136110c2248447235648a66378efca3ff1a648f2823523fe234a913c6e101fd489605e817b1bfd4856031800501fd480e90a809e8d331a64100869923ee234c32d86570ca6060c0bf817b0702)) (q (ReplayFast.packedGroup 6 0x183430486010cb205fc6e4885305f649c41058211061e34e42a2811d116e210c46482910af2231a429c1831c2605fc6e48df903fe081c92b91f71bf634e44698dff241a112413991fa854709f42fc860d0c121804329865913e60a441478d2506ca05fc4c689df05f509f613e85f90c1a182430086530cb20a8c703886305220a3c4368853068e34944c682f713bf07fc0fd85451a3615b4687498d8bf21824329865904160c3c2a292b31a4d214e13e82a31c0e218c147886d05221834300898d03f6214c17b498d8ca6170490f8e1490c70a8c703827d0bf2183430486010ca619644f9834706a2268c4c68295060e27bc17b81ff03f615144f3856d13bd0a8e13e860d0c02194c0bc82a3040a0bfc431886d051e288e4f98351131921b6329886d06860d445f5486d8ca62c7c1a38ac290c70a8c0bc860d0c02081417f885315d609f413d829f0e720cb2429c6090bf2082c32c854510a60814300865313462f5c1488be70ada0c945ef473986d6463439c4853851e0c7c14a89ef13be15e44f842a382f209f430686010ca60be4151828f13e6214c4c642a38c1a180417c827d0ca60a8c5618beb10a70d4476242a38c1a180417c827d0ca63b141a38343163d09f6306860122ce2664148828f17222cdc13e82a302f2214c17c8b0c90a72e442fc86090c02194c32c8205041615145c0856d17120c962e285628547459c2fc86090cb2381c1a58aad1c0a082c1878545172615e45c0427d82f60c9206dc0db02f6036c13e82a3064b38146fc9271042205fc192886c81b709f415191670bf21834304865901b6381c702820b1bf615145c081c1144631a41818b370daf0d2c55640dba2ce1834300817901b60be455692b110c62cda06dc17904f6459c2fc860d0c12180432c820504160bfc2a28aad1702036c59b831f052a2e4c2bc8b9081b708ec11a817906960dac6f18e911ce61d3413782d5232e036a13ec2a322ce17e430686090c02196436b885302f24a8c13e8ea923322cdc1a58aad05fe0c0c1008a231c9a15140e08b80a333196c32b837c84fb196c32b827d06fa2cda3fed199056509f6951817922ce183430086530cae19641408b9104fa0d2c55682ff03f61cda13ec27f04fa08ec11a81790ffa1fec6f18e9124d608f411f8e731ca6362c0cf820f254a08bc6a98db90e2a4a9c08d87af0d6e018a951c17922ce196c30686010cae0de417c8b37161b2ab4431c34b1d89214e7028e0105461b5c703826b05461ff43fd91670476194c11a8dff047a4a8c6fd8d39040202ac6fe819f045e1c5438987af0f821c2c38f91c1245a0d2c2a68551051638542e585c08daf08ec11a817b1bfe3814938817f254621b46fc83259b92047469c42a3864a05ec1518e04865f18a4274867285470c9411d8235065e0a8c39c87c70e4e1954329927102fe05ec0c18df91b9237fc9068e13043e4a8c69c811d1196218c456830309de214c8fd929e864b0cbc19282a30e721f1c3a586d71d524aa41058e5306d62c32954c3251d891b5e19783251c0e05e46f1823b046a3a4410f82a30e721f1c393823d047e362c9528db9016e1b5c94fc29d05650cbe19282a30e721f1c393823b053e0cbc0bd82351d22087c06d8e7325373b14935c201040a394c11e8ea881b705ec11d82351d2201dc0bc8de31d8a036c11e8ea90422354c0be8ee51c5a47ec549c441146f48ac7704a0d9dc2110c77340db9d8a08ec72982b3041e082c6a98ea901b6362c11f8e910db3069c11b40db81564a9c0bc8de3254a36e405b811b24d64a6c06d432f853e0b4419282a30e721f1c393823b0ca6381c11a83651bfe05fc6e48df91c0a49c418883732546380469c823d023a0acc42943258ca60c94197829f06a20d0c5f58653068208ec30692a918d22a4c11a85f90c12194c32c86d91c910cbe19282a30e721f1c393823b141a0cbc1a38a37046a3a3a197c32506820cbc0bc92b6946f17e43048659253e0c1c1818a37056606e42a292b8a53f17e4304865915864a7c15981b92559283619283410c1a180450642a38c1a18041518341064a0cc414f8a0d853a4adc0bc832f068e28349578201253e0bfc5614a0d8c1a180495d929f18d20be450652bb8cb617e43068a3715860c0c16352b784764ad611a8dfe864b08ec19292b7256a0d1c95d8dfb1c0a2c362fc86090cb2151495c8ac3161a070494f52b9860e0c0c51b81c117ad4ad62fc86090ca6196458f92b91bf64af418192b4a57b196c2fc860d0c12194c32c82c725694ae6702823b25714ade192823b0ca60d441a18beb256e4aee70292b98416380411f920b1ae54ade2fc860d0c12194c32c8dfb18d24ad654986d9838215146874325864a0d0432d85f90c12194c32b86590db20d441a18beb25524ac418f8d2706fa0a546928545256715e468752b18cb6195c1bd52a98cb6195c1bd81b90ca60c7c1888d2715260acc39787550f7a451a36cc179064a0d043068601065e0d1c36c81b9255e080417f8ac3253e0c7c58e82b30c3e4aa2957c1790cb618343008657255d1b660bc865b0c1a180432b86d9255f0be41bd8ac28db3183436c830318d22b0a36cc179065e17e430486590db22834561831f163a187c95592ad8382151458652ab85664aa639787550f7a192a36cc5f90c1a1824300865905fe0c1c18781fb17d2) (ReplayFast.packedGroup 6 0x1e743a386cf0f5e1d8c36587bf0d661fcc6fb866d06b20da46f082051bb91fce02986530b9215742a68de907d648423f8c51508b91fb60be817b02f2014c3f987f11b9a378c6f980a904ea4b043f692c5013e1b3c3d7870b131b47040f692331bb11fb60bc817b0fe2378c13a8dcd01521fcc306860103d20bfc09f80db00a6196c32b837d1bba0da43f6898c8fe3016c3f88bdf259302a49398e2497bf1fcc0be817900a64b2413a91d313e604746d18e3f254a35dc03992d70e1e1e1c5ef52d7a38207b4969d2331c41474e02992150f0e1c3c0f68013000e474a3f8c7f302fa014c964827525a61fc471f811d242a1e1c38791c103da4b569198e9ca42b014c35d86e524294b4e96482750fe6014c05480a11aee4a949518da31c42046c05b91c123ae03fa3f8d2c904ea1fcc02986530fe21e74368870d03da07cc007854d013e1724579c44923651fc696482750fe605e40bd860d0c0207a417f813f01b6014c32992d3259a2bcc3f892d5052217145918e430b3e450c90cd21903e54b563298ab1046a26441118e2095e71fcc0bc817b0c1a18040f482ff02fa182432986570cda13b42738e430b9217142ee85671c7a14841f98af307a22b32969c6fb0dc64b243f9817902f6183430081e905fe19543298b0325a219b455d8d9d052a171472152c98fe605e40bd860d0c0207a417f817d00a6195432992a71c5a3b94054811d00c61acc35b86b90f7e1ebc3ce86dd0df24b3407f8105160602d427492c8a5a319543298b03068e2a92967ce3918de38d2966c6fb0dc6014c32a811d01fe041405a84e525930554963c15703254afe368879d0e8d4af671082491c3136760298655023a03fc0c880b525791fce95f813f01b605ec0bc80530cb6194c32b8dcd1bc602a413a8d9d06fa4ae41b4898d0fe60d44404498d82f237340bd8de306d205f46f992c10ca6027c8df86cb04761efc11a871d1bb20a2c11185cb131a2cf26cec17902fa37cc960817b1bc609d46e680a9027e036c02986550ca64b1404f86cb0f7e1afc9638d7100564b244f98d9d018e05540ab808100fe08ec21182351bd63764216858b259737bc3da8df6a59305e49638d71005605f46f992c102f6378c13a8dcd0152014c96291b89deb3bd436552c782f205f46f992c102f6378c13a8dcd0152014c962809f0d961efc35992a51b3a00b408f8062a58b01dc0398dd925874a8c6b852c18caa11042228deb18de37a295fc17b00a6195416b92a71c5a02a408e80630d661ad43df87c10d961b7436092bb012e09a41378ea91d2208d495182390476362c010807f257b055c0aa52bb82f638b408e80a902fa3b940298655257636e405b810109063b7c6378ee100f2110404f52bb82f638b4054817d1dca014c9528d8b00e62a4c04f52b99d520b5c6ee52b7817a01dc19382d7029245bc91086eea5671b5c59b47198f0e1c628f0ce4d23c23a32958c2eb0f114abe9578e148493069c12452af864e3a82956c4271d691d6e3d7875aa5531b541e487698e921da2951c24b04694936926809ea50f1b3404f51dd864e027c8ee8148a2cb027c22e91650d9549ae0548e1ca4b302e405b8dfd02f2375292bce8d064e3aa28f3c65323cd0dbe4ef836e9b13055c0ad89e71b110926124823693e7046c4f951cf864e05228ccc0a90142389470c89e71aed463693b86c2a2df02f407f5167864e08a2692c34706d52f7e369809f088248ac71c4b1f8f921cee3e1873a961b014c054819101fe288e91086f88e2f1e7438b49f3823e37324f8c7790e921b224f7c7190f0e1b1a4f3c25124b5277e3bf874e9347298444b80d7128d266638c80190f0e1a8a4c6c1790ca605f42e28df30cda37da463c79d0da11f3e32d865702560dea3dac5dd0b891e26329837306c91dfe3db87b48e231b4c04f45c19c0e05e46f142a38efe1e243e7428d82320ad213ec29d0569036e32a865301b609f414685c102f20a8c7548de300aa38b4057817d1dca1c44748823923ee0094739842704d23b8403c8441237a172c2e2886d8b9e3b9a388c0af0ca601dc13387111dce17142e485cb0a9a46f492c84451ce6157476f471188921c42431c4271dc11c4613380770e21214e1008ec4900b08e474842a382f2196c32b82a3100a0df442148058cb61834300865905fe0be48fb8201060e097440242a38cb61834300865906ce201436b82ff05f247dc15146d786ce21b436b9166900b194c4cc89f3068e268a2e0c28d04fa036c32d8657100a0df42e048059c0e196c329865723ee2014429899913e60d1c4d1830706f1214e32d865910a52016703865b0cb22014429c25d04023812421c86d166d20163298a23133117066fc8dfd00ae09f4700828d1c0e09ac06d86550c1a18043298369015e2cdc4028bcb17d621b48df82ff09de0604709428d84fa036c32982f302f638041468dfd00ae09a42e08365234e0b442a685c51bf207cc2e580af22dd170613e80db02f6380414682f306ce37f413480570caa060c6fc92951c2602bc6378e0f00f211048df428d851a196c32c91f7250e0a8e100825c84fb036c13e817b01b609f432982a306ca0dcc70242a381b60a8c13e85f90c02195c421828f06e60a5411a89ef1bfe17040fd865113ce15cc4f845c18ca637f413792590a9a169c2e091ce9087036c13e8df90bf2))) (q (q (ReplayFast.packedGroup 6 0x3b7c1f484631dc549ae08e92598152489e0298068a42b195432986ef0dda1ebc3e086e10dee0404724c1931b4711fc287850c8fdb0d9c329822105a20d9408e80fd0cb639cc1a1834b1cde21c43f6890d827205c23f6c0fd1bfa194c486815902b636ac6be8227808e0222110c11d015203dc07e8053044207c46fe807522de1b7437187bf0f3a1acc3688227013e1fb47228b6b805e018a3f6c0a900a6018c014802b1afa279c0438e6b049e4a421e3c02b16d5089e32a860d0c121804329925323ca3a2474285c903060bfc73992d10dae105473e8c6f0acd07c608e80a901fa27cc1138e0103e237ec12483c71bfd07c608e80a901fa014c329819b23a6485413b87871c2a1c3c0f8422793e6089c08e80a900a645bc36e87bf0d661fb46c2802b00c527ce08e80a904d2474a3f6c053023a45bc371879d0e1a1b743df86b30152194c3f691d300c609dc003802f13e607c60f88cc58a9a17225b5c15b00fd27ce75082491cc91fb608e80a9078f09bc8e943598b923b02110c2210cb603f40b9822780a60474113916f0dba1efc35986e30f3a1c3408e80a900a6194c8e9806304d209bc13b8007005e47840f892a30a9a17247504227823a02a407e91d304d209bc70092a31bfd088607e8157023a02a407b80530caa37f403a80bd22de1b8c370879d0f5e1b443778149029608842118e7c844301d43068601098e3a140c182ff1ce61b5c1a28415013d03f632a860d0c0205e40bd817d0fda0d6407e822105fe49ac7398e851c3a4aec96d8e67046a08e411d8021004a055421381571cfa01e4113836925a239ac96692a30f3a35f4362807e844f047495d926b03222c3437d92590f3a36ac36292a500fe35f2110c6550ca647dc11083c723e2089a1e3c07700f20d4e9158e98844f08848fb80fd06b205f40bd817900a6089c7488e21015204741a9809f0d9e0f1c3d78005244d0d4e8fb8e210c02194c32b860b04f209ac7508e8d0b9217142ee855d0a423a6c24c8e970a2a120c662835316d50f1e1ac91f71c4204740548e48844f0d640bd817900a619541e3822713e604747148e2d1b3a368c138802b018e027c0aa86cb02ae1efc35f807f047e4a32113c3c701fa0d640bd8053044e001495380ff04e2488a1e3c05b015249cc1e38e24844f016c11392c902f6089c77a91b980a646e277ac27104ce3aa2113c22106b204fc06d817d02f605e402986010ca6195c30583c71c92027c1388273044e38b477385c90b8a17742ae85211dc6126476f851509062daa724c0531de936766bb92a51b450f1e09f80db0ca602a40568e3d2456392471c4221a3ee03f41ac817d02f6014c7728e3f1d3a02a403b82710442027c36586cf0f7e1ebc37a86e11b3a0da476a82051d7908860be92df24563c1a07ec3590fda05f40bd80530caa0b441108e851dca38fc8fb80a9023a3a7476a807704e20804730802f033a47ec03186b30f7e1d7c34992df1e0e31bc2138efd004a0e0c1c781fd00323bcc2a680fd07ca0f1a96fc653087e110c77e8f1125bb15742e446c18b163c1a110c3590fda05ec0298655044249ac7398e1d023a479495d92db1cce08d411c823b004200940aa842702ae39f403c92dd0f821b0403f8d7d254639ac1b4826b237d4b7636686f7013e0d240c852db8fda4aec8f283591c3a04740bd8e7324d6014c03b827123714aee015802d1afa4a946d5528380a600c41f88064a3cb19548f242218caa194c11091f18882112422291b30b9215742118ef684430d640bd805323e21d7c3df86b3044200bc95d92831c594aee110802f23e21d7c3df86b323ee0d6402992bb1c424a0e0549282a5b309e475052bba3e21d8c3d786cf00a6016c03b827125b6027c0549273251b08147124e498b161ed47214221a3e21d8c3d786cf02f6014c11082011c92394c70c807704e24b62110d1f10ec61ebc36791f702f63a3c110807725b6394a110c17b06b247dc74791f10eca1e7437187630f5e1b3c3af87bf0d660b4409f80db02fa016c32981a503fa07fc9158ecd00f2162c76c85c50aba172c96d8e2d25763aa4054822125194b6e02982711c524b66054809ea58b47dc32b86590b9617942ae8e971d6238d476f8271015648461b4828aa3e30b441ac80530caa48448f88e57034a08040fe8ecd0a9a31bc2138ecb07060fac1e24e5780a6016c32a8e5d18de109c72d8383071e120c72b83c29c9347dc74782011c9147c61ac805302f60b4490891f123ee195496c8e9925024b1421351f18caa3b8463784271dbe00941c1848323e207f296cc07724220d64029865504e247ec71c8c6f084e38d4962c38309060fac1e15211a3ee0d6409f80db02f601e4908858b1d22388413c8e8f040248ce8fd8e48a4230b441ac8053242248cc2a683cb1db2157472d82011d953b6673282011db148ce32981fd0b920694732521180f247dc1ac817b0ca648cc2e4807923ee014c2a683cb0aba3b7c71a92111d2d48ce7738e431d42484613891fa86b31fb409f80db02fa05ec0bc80531baa37346f18df323ee02a49608dd900ee09c404f86cb0d9e1efc3d786b30ec60d6416892111bd6162c3f98df6a423014c32a8c6f084e37a40128383071e07f46f3854d17bf0f941e2435982f205f46f992c102f6378c3f68dd523ee37641388dcd0152014c03b809f0da2) (ReplayFast.packedGroup 6 0x2b0a8ead2bf013d466611d823496d7194c2e485c50a9a172c5b581f2a2db03f46fc405d80ba02d47164e7784ee014c055809f0d961b3c3df87af0e3a1c2c14581ef0b96167c2a6921e9ca309a432985c90b8a15342e581ef16d745b4145405d816a367c71f87ed089e03f43298df900ba2dac134826f04ee38947108e43046a0a4c2e24b6b80a6194c71483731c4a02ac5b58e430b9217142a685cb05161c843d7870b03de48b49694dab847238825b5c59d05e51fb605a80fd0fda367c5b58df89b3f060c7164b6b816a1fb471f836700ba38b2460c3d707be019a3d5c7c30f5617d202ec44f016a194c1b282d100ba09a413782771c4a388472182350522171202ec053017a230471c84c7088201d402d92d70e1e1e1c36986a30dca1bcc04f916f020e052c93980ad00ba11fc24181571c7a38d48cc83fb03360f541c180189183195463784271c6a00942418239020e3884371826f23aa47023f6c44f016a03dc07e860d0c020d0416b82ff25a21b5c6fc81850b530b5c13a85a88dbb08ec11445a9817a01d402986550ca61b7471a85a91c7a1464286847f020e1b8c3ce870d25ad16a602980ad087216a236ec07500a619543298c6f091e38e428684150a3238f405685a9813e1b3c3d7870b25ad113e05a8e1c85a7195432992d106860d2c5bc42218caa194c55d8bcf06a22cba05ac22105a602d422785a905a21e2473745a9889e088416980b503063a148f288c124d203f46fe811d0152014c329916f161a1b74371815b0f7e1e746be86f50da24a8c0cb809f1cce14541398e810f6a3a22227c2d30306088405a8e851182047405480f700a61824300865324620bcc2e4856703e201a4031928307be00a473b83bd871a0eba0f8c6b30d6e1efc3d786dd0df204043f68196816b060c08e80a900a6113c5b580b50df21bec3d7879d0d6e1b8438586d10e46018c08e8053000a040423f811d0152014c03483df03e2478475e826f245a120c2a683db1d6107c60158007000600a405480530ca609a46cf828b013e07bc0ab85cb0b5217141de40b5889e047405480530322055c05a86dd0dc61efc3ce86b30e3a1b4438680630052000c003802b03e2367e3298269050a0a2c04f81ef0476172c2d480870b8a36620f8c0891b0902d6054811d0322055c0cb8b6b0cae194c0f882d106ca196c2278381030603f402980b5017a056c08087ed1b2e39846c4c049011102d66fd8e130fda040405a80b71b3e0134161813901d52dae32b865303e20b441b2865b089e0e0408e80a901fa014c36286b30d6e1efc3d786dd0df21c840cb819116d638041348285047608f495a4b6b82ae060c05e815902b604043f68ebd1b2e37141348285047646d23f6c6550ca613942749271115d113e0f882d10306047405480fd00a61e247028ed500ea02f42278e51005e066c36286b30d6e1efc3d786930dba1be400c8101032e0e0c23f84830a2a3b2c76883fb07a9113e07e8e0500ea0474054805304923624747844f04de027c220922b1d991b160298b6a85a7088408e80a901fa014c16986c513e61fb47038ea9017a45bc58686dd02ae056c3df92a71b161acc03289e7005e394a3f6c2d30d8a0474054827523a51b1616980f701fa0614110811d0152014c6fe8e73017a45bc3628b0d0dc235f40ab81590f5e36ac3a291b525d6399c13882d9864e0d52169c0f701fa06142718221023a02a402987ed1bfa39cc16c82d31cde1b146be92e702ae05646d591b525d6399c19392ed259204e443352ed81fa37f47398e67064e09c411d8dab1cde01d4029865b0cae1964735837d04ba0b0c50a82b50e5e1d543e88653167a46fc929866ea5d708ec02992a3049e39ac722826b005e0a1403192e9a4ee1c82973c6c51afa03f46fe8221023a02a40298191251a1bec1a783270f3a399c3918235254608ec1428e6a8d8b03f46fe807504420474054805302b6064494686fb064e1e7473386c5046a08ec015807ea59301d432992a313ce399c7228271064e067494681591b5646d411d8293045217143898e890f82494c943528d817a01d490a81488fdb03f408e80a900a6196c32b82d71c0e3b144028075017a1fb40ab8173251a06441be86f90df64a8c3d7879d1d221a6c35b86e10da209bc080809f08fe4b24032801907be0eec1c183d51dbd4b26017820b1ca51fb616b92c88443194c1b3822105a20d943f682d7251a4b22972c0fd1c0e02f403a811d0152014c32a80650d661efc34986dd003204041c1847f084e3b841c383891dba3b7c971c3f707a94b2695380fd1c0e02f407b8185023a02a402986550ca64b8c03286b30f7e1b74080847f0a1a143c96452e3805200ac0448d8aa59303f470380a900a6019435b87af0df24b340c948058332067c40252a781ee03f40c283df254e4b2477152a787d24a9c2478edea59303f470380bd01ee061408e80a900a64b2408086dd0f7e1bd496692e183264b6e2878462a59b05640ad8db9044e362a964c6550ca611fc28c850ca51b03f432982d106ca0b5c70380bd01ee061408e80a900a619540ab928d03261be43d786b70dc249ac080847f0a1a4a9c95dc5191dc54a9e1ef83e907de3b7c76e9291871a0f52946c0fd0ca60b441b282d71c0e02f407b8185023a014c32a850f0a1a11fc08086dd0f7e1acc93583df091e)) (q (ReplayFast.packedGroup 6 0x17242a6844f02fe02d402e80530b8238b44028ee500ea02a454986c68b63194c0d385c5089e05fc2d8827504d209bc74883c71d5116c632981a70b8a113c0bf8e7304e209ac7338e6b078f0a4411a41a7889e05fc0d3835586aa09dc13c8e7286ab3a2413a8ee6834f16c4227817f016a03f402983551d1238547218ee71e2246cc03a809f0d961efc35986ff078e3a8411c82350332069c11d8e65005e1b1c033857103910f1e07e8e1500ea014c8d9809f0d9a1f0438986ed0caa0c9c0cf82290476371c8e4814c86ab16c4227817f016a03f432a83551d0a3b9470983c71d3a0c9c3f68443088e20269148f068fdb0f1c74e819f01fa384c03a80530caa027c36686cf0f821ebc3898763045e162c7838c6f084e3bf41c1838f0aae13de5ef8ef2878f03f4709807500a6195411c80250332069c2138e611e0e00bc22186c7013e15342ab86cb1dfa1efc46043558b62113c0bf80530cb61954329865708920f1c1be8355101201d404f86cf0f5e1d8c3f684f71c3a39cc73e8e6b0cda263227bc4f70cae196c0bf837d0caa194c0cc819b100a08e48f0866d1c423a644c6c369098e2f3a27bc44900a601d404f86d10f3a1e1436787af0e161b2c3df871d0cae196c0bf837d0d8e07b42ab82d109ee19b44c68e771c72131c16944f78a9a11247708edf1d223aa42638239046a009411d83dd050e11fc2d384f6931b19b473b8369131a0b4a73bc075089219543298bcf1cee26362638eb49013195c32d844f02fe0df422480fd0ca637f47038df91c0237fc3368369047220240cc8e7686ab195c32d844f02fe0f1c1be844901fa01dc1aa8dfd1c0e37e4700819f06d239da1e3c4490b6203f40298655078e036c6fe898d241a37fc94c809f0b1631bc21386cf24c238341c1838f0f5e382c3b18bde931b03f40298239254600940cc8d7300e600ac04f86c70d9615342ab87bf1c1a230635988c0878f11242d8844f02fe014c03a809f0d961b3c36887bf0f5e1e7435987630e161e141aa87ed078e38747168e391c424af433684c704721b1427b802125ae045c23f82d102290f1e22485b100a601d404f86cf0f5e1d8c1aa87ed0da21e743c286cb0f7e1acc35f844f02fe26348e2866d2286131c74c8235254608ec1e38d92a38b01d47488235254608ec1e38d8aa28716c4304860109ee13d423f851522863a5c74d83fb22db158c1ed514381fa196c32a8653254609240b989590312056c3628d7a931b11242d8805300ea027c36787af0ec60d543f686d10f3a1e14227817f0c1218041dc856b131a39cc73e8dc98cda131c28984f4931b11240298075013e1b3c3d7870b0aae48d432a86531d223a6433684c719d11fb602986550816109c0128383071e08e474a8e670fda4a021aac4490b62014c03a809f0d9a1f043b686ed089e05fc32a842306a91fb62ab8bde86ab01d422485a90fda3b84263858b06a91fb632a86530cda0c9c25f8b788b5319542d48e2c8daf162c5bb45b1889e05fc05a80fd0caa02a405580a11bf238b471f8e431c4a35dc951922b1c4216a671c83270b16131c5bb444f816a017407e80531b9237546f98075089e4b042d48dd90b6237dc13b85510d8e02ac05092c31bb916c602e80fd1b9202d46f985a91bb2375411a92c1089e01d402986530b9217142a685b10d8e09a41488ddc8d8f47140f745a980ba02d46f992c11baa113c07e8dc900ea014c329826f0b5237dc2e485c50a9a07bc38787870da6027c2d8c0ab015a37742ee8dee8b5301746ea826f016a37cc96080fd1b9201d4029922b1bd6131c2c58dcd0152027c36687c10dda1db41aac41d002a05740a540b580ba06046ea844f01fa372403a81831bc609d46e680a90c1a180417f80530caa182432980b506d21b5c1698ddd06aa37dc2e485c50a9a17740f785671bde1c3c63787871bd61b4c21b809e86ab113c07e8dc900ea09d4054805306aa1c3c3c386d3013e10549158dea86ab09d48ff40b580ba06046ea844f01fa372403a81831bc609d46e680a90c1a180417f80530caa194c05a81ef0a9a16a42e48ddd1bee155c6f48c6f1bd6110c04f86cb0d9a1efc3e086bf0e260d546ec83270b1608ba2d4c44f01fa372403a8dcd0152378c029865b0cae09ec1be88431ca237dc2d88e76889f06640cf82391bb102d6029805d0302060c6f180fd1b9237546e680a9016a01d413a860d0c020bfc32d86530cae1c3c38387870f7e1b4c38e844f25720df414588430b96450c2e28df6889f060402e8dcd015203f46e480751baa060c6f1827500a61c3c3c386d3013e1c2c3d787450e2a1b1c32a86090c02194c1aa8dd9033e0c9c1ab822f0b6637dc2e485c50bba159c6f78c6f086e37aa1aac0fd0302372403a8dcd015208d4951823b078e35c205ac07504ea1954329898d0e1e1c1c38587870f7e1ebc369871d0e8a027c1aa83271bb208e411a80250476109c1428deb1bba110c21b92ca80bb014c306860101ee02d422787ed00ba0d0413a82d705fe45b491880a124d216a496b8d770e164a8c3d78e210e8a0b62934c34101ee03f40c25231868203dc07e818505ae09d48b680bd00a6195432985a925ae1c3c38587870f5e1aec3728745020e0d5423f83270a1a4af428c802f1c7a0fcc0334ac38caa110c22392ce8b530b5c8b683410cb6195c1be82210b52) (q (ReplayFast.packedGroup 6 0x47bc76a40b587d6026c32985c50bba172c2e4854d00a6218c0bf8b39017a02d2431c6551dc6145422e87750f5e1d8c1e283830712218a59cc09b00ba03f40c28b0da3de37821acd2770ee902d6029811d1619026e02e80fd00a6194c05a8e0106b23aa40bf8183013638946ee8ebd0b9228dc08e80bd0a9a3ac41f58445161b120c080916b07910d6602e80b50caa0d644fb8ec1146e3ac421f84231d690d6602e91f7016a3a3407e8e01064e19541ac8eb118de3ad451b8ec10b1616b251bc65325b921b61388327002a005c0a78417045d0d6607e805d23ee483405a8e8d04e2014c04f86cf0f5e1d8c32a83eb06b20f141c1838925590d66329854d0a9e0d62429c3eb0d3917062639288816b214c13586530b8201742e4855d0a9a02d407e91f7241a195471a83eb0d3a10fc902469d80a61a72429c5c100ba194c2e4855d0a9a02d407e91f7241a014c6cf8e211c5a38d471f826702fe0fac2228dcd013e120c95445c1816a017404d8e2d0b8201748fb809b03e202d407e920d00a6196c32986571c862b0c04f86cf1bf238841be87af064e2cf459b87630b1621b22e0c0b51c86014c07e805d016a026c8fb81f11c5a48342e08e210b162b0c04f86cf0f5e1d8c43688531bf121b656180530caa16bc71c8c6f084e38d41c1838f078a0f9471844f780a619547838c6f084e3bf41c1838f09ed214e19380b500ba47dc32d86530cb238a41008e1904ba08f44cd45c1a41a036c71083270b821c4c3e086cd1586027a3f9cc6f1e0d170632b8659045a0a042f28b908b5b130c5bb45a380ba47dc74880fd241a014c32a802f033a006411583830b16218a05ac05d0ca602d42e2809b0b82168c1b4886c8b4702d402e86530b8a026c32b865b06fa17043f991f703e203f490680530caa16b42d192af165e2cdc8df841524563c222d1c0fd00ba47dc90680530b4516b607e805d23ee48340298ee70b4746fc32985a30b5a2faa3f9c6530b8a21b414086530b8a01748fb80fd0fe62cdc42192af03f6487a3f9c2810ca6171402e91f70fe62cf42d08ea1047a3b623f9c6530b8a03f402e91f70b9e4aba2e0c6570cb6017432980b50b8a026c1be91f701fa19542e087f317de2f3459c8be704463a846ff8e910cda051c0a283511d3a06046ec811d16191fce8fb836925363a422e0c05d23ee194c05a85c5013607c432b865b06fa03f402985c1241a194c9018bef16722f9c2d992af1dcd17061b48ee70b82110c51b45c181fa01748fb920d00a646f205ac6570cb202d42f245b1a4823c0421f8f0885133b940c08de2816b02d407e805d23ee483402986530b921574144823b0b62099c11e823f0fe6214c0c185c124561acc78387bf25be49723f9c05d0fe6060473082011da9214e14485b1047e08ec02e86530b9215742e085b104ce017432985c90b9603f48fb920d00a61acc35b87bf0f5e1b2c390809f258a484421f8a368fe704746e882011bc11706029806900c60fac014808b1b2116c602e86530b92157405a85cb23ee016c74e8183030207c47488dd924224ba4947428980ba194c2e4855d016a172c07e91f7241a014c91582891d3a3a5c74c8183087e07c48de428980ba47dc91586530b92157405a85cb01fa483402982670b82060c2d8828906d23834707843f2405170602e86530b92157407e91f7241a014c77e8f07087e46f2144c2670cae017432d91f72456194c2e4855d016a172c07e920d00a619541be85b106d20c9c9018289165e2cdc390871f082a1ebc3e08ef70d6e1c4c1f58229000e019a2d8c05d0ca617242ae80531dca3b7c0c083eb1bc60a1c08e872500d21e1c35d444f86d20c9c4c940b580ba195432991f10b96195c32c85e501fa01748fb920d00a602d40f8809f034e1b2c3df871d2422214a0f8cef504d63a420d3c09f237a1b2c3df871d24223a4411e8e52816b017432985c90aba03f48fb920d00a602d48f38367034e099c2e0809e834f01748f3836702fe47dc029805b1bb2489408e81f1251d02d602e865302fe47dc32d865707020d9416880b504ce3a3a05ac0fd00ba47dc9068053013e1b2c36787bf0f5e1acc3b186e10fe604748b78e0480bb03f40298653016a113c0bf81a70b8a172c2d8805d1bfa38747398e8523ca01d4054809f0d961efc38e8dab242239aa6d5c05d1c3a02a407e8dfd00ea16c402980b51d0a479404f86cb0f7e1dc432981a70b8a172c2ee8e81100b14541f9845c80bb16c432981a70b92153405a80fd00a601744028e131c7e01d40548e3d1cee3af41b48e510332067c6d54e778ca617142e486550c1218042ee85671e1631bc21b8f069c7b027c36787af0e161b1c91692d49b5708e474e48058b62194c0d385c90a9a03f40298655100a37e405492a117be08e40128199084e1b1c03c8e0e97bf48346ff819f0d8d20162d88653034e17242a685c500a6195403a8805118226343638441088a4b3a4c6c0ab015a38942ee8e3c918306640cf8daa900b01d402e85b10ca6069c2e4854d0b8a014c32a86090c0202a42b383b918de20140cc8013000e067c11c92810882131c04f86cb0d9a1b3c36887bf0f821ebc3ce86b30dda1c2c3c28063029e052c0f98351031213d2402c5cb0d8e07bc21d84410e0e3c143df85dd0e3a484475a47ed813e0da42e0d1bb051501762d88653034e) (ReplayFast.packedGroup 6 0x1bd4370822d0b8237cc6dc8e3e8b8308b402e91f7016a050407e8143030a0d5c469827301361b8c9068655098e1a646378e390b8237aa34cc0b501fa01748fb920d1c6a37a42e0c11d0d4108b607e805d23ee483404d80b50dc6014c0a08143030a0d5c4698273013e1b343e087130caa055c0a285c1045a3bf22e0c14502ae03f402e91f7241a026c05a86e300a605040a1818506ae234c139809f0d9e1ebc3b186cd0f821c4c32a84c70b8231bc71c8deb02b2056c6e08d9313ce46d411d8e5686af026c02e80fd030a47bc05a8a371d9501a635b80688287017404d80b50dc647dc0a080fd241a014c32a817f02860c9c138809f0d321b2c36687bf0f821dc437687130b4605240028013045208bc11d83571dfa3c4463786c086af03f402e91f7241a014c04f86d30f0e1e7c368879d0e8e1b2c3df86b3016a026c2fc86090ca61964263860b0cda0d5c1b3829703fe172c03385450b7615c45c346e38caa1b8c5798efd25be1fca371c6530b8a28dc2ee8efd08763bea34cc15700ba47dc05a814102fe050c138832701fa48340298655013e1b2c36686d10f7e1f043ce87710e261d1c2d186991dfa3c44116ce3f18de05640ad8f071b8a365c2c591b5047608b234cc14304e20c9c32a84c70c1619b41ab86991c6a31bc2d446998ca605640c38871026604b46da460b8caa1e922d1c0b50136017432985c5146e172c2ee8efd1c6a201477d41438caa3b7c7728c6f098e3b820a0d281098e3a7205ac0fd00ba47dc9068053016a2ce40a08e151bfe46ec139809e828335ec05a805d23ee19540a0814316ee168c0c18e911dce33042c58ee08b4719540a0814316ee194c5bc8699016a0ee407e86090c02061446985af0ac22dd20a1c1410d3235ec02981430b46060c6cf84f71bc5168e34c8b39016a03f402e91f7241a014c0c288d30b46027c13986e3017a37622d1cbef02871a6459c80b50286168c0c186e31b1505060a086991af62ce405a80fd00ba47dc90680531bce2c3404f8e490772195430086530c1612640c28cbd11a52c3634c8d7b013603f402e91f7241a1b343e086ed029602f45868de29bcf050434c8d7b167202d407e805d23ee483402981471bce027c3718e4983063a441398ee68dc701748fb80fd00a619540c288d304e638846ec8e9d0906131c6e48e990dc6109c3ce8383071e1d941e183e51d29379e6bd86550ca61b2c36787bf0f5e1bd43708bef09c6060c144cd9f051204747248dc897df1b3c3d786e10d961efc37a86990136017407e80530ca606148f78e2917de36e608e819123da45ba5f7c6990caa37cc2638deb084e2fbc1c78de68d3335ec59c80b501fa01748fb920d00a603dc0bf82891d223b9c139809f0d9a1f043b68cc10d323b82660c0fd00ba47dc9068b3900a635ec05a8ee71d2209cc04f8655084e2fbc1c78edc828305140a085a3030602d42d188d302fe0ee402e91f70caa1804329860b0932362c65ec2731bb23a742418cbd0b6a33026c5c5a302fe026c02e91ef167203f48fb920d00a6027c36787af0dc238a46f08dc909063b522d1c1571af62ce405a809b01fa01748fb920d00a63a447738e2d04e605640ad809f1b72362c36689e7236a1f04729823b0d2e1c4c2d14e5781fa01748fb920d045208b40ce8e651cc2162c72b51c5813e1b2c3df86b300cd46ee05a80fd0caa450c2138bef071e382a8d9ce2102b236b236ec19d0db93726029811d020135ee07e805d23ee483459c8053016a36ac04f86d10f3a1e1436787af0dc21b2c3df86f52456450c6bd8ea11d32388471e8dc900ba47dc0ab8159044e36b26bdc0b52456450c07e805d23ee483459c80531b56027c36687c10e260c9c8d98229047635ea8d9c0b501fa01748fb920d1672014c6d5809f0d961efc359800707d6019a6bdc0b52456450c19383eb01fa01748fb920d1672014c05a8dab013e1b343e086ed0d961efc359809b03fe019c002802b005e052470c92011af5450e02e91f701fa3bce06d92991c2910762c5841c9db3022c0b94dc99c26372474e4e1381fa01748fb8dff00a6384a71ec05d23ee388407e8dff00a6196c6c0817302b6256474e8e138302376408e916f251a0d0c0c849598caa194c33684c712b136ae13892d897df1b2c3df86b300a600c41f28066967302d41dc8863a45616c227bc11d251902d604d86550ca617142ee80b5087e10e42118f04816b02d432985c90a9a03f402e91f700a619541f584f710c60f141c18389084e38e2431d20d0ec61ebc367809f04e2388227bc05300ba47dc07e920d0ca617242a680b507d6218c2e285cb0caa2fbc59c845d0a1e13dc3b187650f5e1e7436786e3013e09c46ff8e9d030214346ec847f023a02f408044f780a6195432983c9078a11fc1c4850d09ed2ce61f580b50136194c2e285dd0b92153407e805d23ee483459c4bef80a601748fb80fd241a194c2e4854d016a0fac431809b0b8a17742e587f116733a6c138869c90c719543ba87790f5e1d243b186d5078a027c1c1838904e2109c74c40b58136017407e80b51c0e47bc70240b5816a38b404d805d0ebf47bc71440b587d6026c32985c50bba172c2e4854d00a6195405a84e303060a24771811d017a218c1e2875f0eca1efc3ce87710dc611746d1810090c7002400b92e4816b026c02e80b51dca))))) (q (q (q (ReplayFast.packedGroup 6 0x339c110480985fe37ac16b8aab162a2c6c19383470b423a645608809162d103616b840d064e3762360cb79064e1b0236ec05d1a8e0c9c36e48fb80ba35a42218d4500ae371a476c65311f623ac1a388ec94471804304856b00ba19543298d451ad235648b18a231ac91ade35b86c29b8f01746a28d611a8234b413a8035085a029c6e2d24d010537061088de09b7f36fc6a9440d85ae37a46fb8b8908191b7602e8d451a6a1b746b44b798caa18243008e970ad62de42618afe9b7f08447624a9f88262a7a6dcc15b1b31367e78886570a42367c7874b918b161d1c5c84dab89861b5a6cfc655064e26345b885151c85364e10882f69b2302c43634d8b9e0a02c471c4d7b80ba34f40588d6096d32da4138826f1ce52da65b48e9099e30b4402e822122c608447668ce7898e3b52660c2290026067c0a78e7d098e3a1265ec36903212e265c48df697df3ad4746858b1d812e5622f85ec83e33bd40f88e8c9713162c6ec4b799d42155c7334b6984ea399a5a9d1df0d650b4e1b48b2e84430b4c1104b3986d208824fbc9f71d812c362e78cf0958708d47484a238cda155c6744a0d8ca6195c32c922e933319543298cf119d616bc673498d8caa194c193866d16f11b5e32a8efd1d3a3c4463783270dae3c1a4acca23032d21b632a865316f22dc42748b6890c7486404f485384de47023dac6530f6920261498234900b056c4ac476d8f821db23f9c655087610dc40447cf80a6027c36587bf0d66019c00386c68f4b399c9518d7c8ebf027c90d81008e8f172c3298b950b4e491c5c546e38b5e2d4a36ec2d70d83162c556469987de115a305c3410cb6195c7588e3506fa0da459b45c183321b1a2d4c47f1d71168e16b91d289ef13dc0348e9689ef0ee421f80691d31107613582751cd5103e2a78b88881b155c5c4435791a63b9a1a9cf090c121804329856b24ce2e3a144c05307d20f12116c0ab088a154c42941439b26098407ec23f089d02d632a842680d31824300865323ee4a4a02ec65301fa01a405580ad00ba3804708922b0f6a450a04dce9d098e0d4a02ec069015602a402e8e250ebe01a4054922b1c7201748fb8e210136390c2c586551c5a02d41938b77081e2d5205ac069015248ac71c805d23ee388404d8e430b1602ac712809301fa483471685a9064e38fc0c08dcd017a02d40ff8e18816b014c017819d133208ba04dc0690152194c4c685c480d3017407e8655016a01a47068c6f146e450a034c143016a03f402e91f7241a014c32a865306ae060c0c0828900d2026c3a38c6f045a103437687c10d9a027c4028a0d064e2de45bb84f70b66390a206c14b029a02f41938de2845b017405a8183051203f48fb920d00a61a643d2809e813701a41ab8183028602d432a865302ae08b404d886318de28341938b7916ee16cc305840d169d026e0ab822d00d2017405a835703060a240c08143013603f48fb920d00a6195404f86cb0d9a1efc3e086b30dda1c4c3b686dd0b4631bc2e080bd029e0c9c7168ee1254e047420e800900c917066f18deb10da10722d1cedf064e1702116c06900ba02d41ab8183051206048fb8699045901a602e80b506ae060c144818123ee28dc74b87471dbe0c9c034435780ba47dc2d18357016a0a244698273013647bc74745a386ae017404d80b50dc6050c07e91f7241a014c04f85a323de05fc46980fd00ba47dc9068053013e1b343e0876d0286195436087cf18de1fcc00a80bd083a37aa3f9c7cf0d8238a432a8c6f01fa01748fb920d00a6027c36787af0dc21b343e0876d0d961efc35981431bc2372408e847f0fe6107476647f380a60e0c00483d507be01923e7c0b51d951b0602e91f71d1d168e368879d0f0a1b343e0876d0e261bb49068655030a168c0a6814b002a1b041938edf1dce31bc20e8ee08d831b443ce87851d223a5c7108e9d1d4219b427a850f0a2a3a6c1fd84628b47055c2d186dd0d824b3471646c18caa194c19385c116f22ddc637866d0d811b767218ee71b8e0c9c11d814f002608a22d1c6550ca63a4471091b31d3a3a8433684f5031606245e787cf115d0d5e02e809b016a1b8c07e91f7241a014c2d183570ef205fc3a482890dab1b5404f41479e22131c3054143816a017432a81430306060426c8289028e1fcc3a38c6f146e2834193880509ee1b72402cdf7088637aa27bc05309ed1d1e0c08183016a03f402e91f7241a014c71a8de90e8e02f408e92148fe747dc74b8a370d310a26144827104e63b7c51b8ee6851347dc7488e97146e36aa0a3c4d9028606040c180b501fa01748fb920d00a6195404f86cd0f821bb4389874718de28dc3d281470292004c05e822f241e37da0a3c14309b21e9436787af0dc21b2c3df86f50306138c32a8653028e0c9c14447a58d9e1ebc37086cb0f7e1bd40c1805d23ee3a447098e208e8f37a474b8edf017a473a36ecac31c851ade3d7869a8d334a042218ea080d302d404d80fd00ba47dc90680530ca6171451b85dd1c6a37a474b8efb07e604742e087150f5e01a22e0c1571c6a05640ad8dbf1b22279c8da86dd1cb508b607e805d23ee4834029809f0d9e1ebc37086cb0f7e1bd405a809b1d224a047108dd91d4238f44f39232828702d404d80fd00ba47dc90680530ca605043718143030a0d5c4698273013e1b2c36787bf0f5e) (ReplayFast.packedGroup 6 0x50404d8e7d1d32067c07ec0571d6a38e41b480af1ca1026e32985c50b9617242a68141083a01d432d860d0c12180432b865906fa026c0c082ff044203f40a3832705a600fc2f6856707fa01c408b840d0452387492f8dd506d2484402a8b370e4a10548e14229864e01d402b819f245a1c3c38587870f5e1b4c38a822f0452105411d809f249602bc0ab92b71b99103620e8e6b1bba4ae402b922d23ae45ba169c05d1a8a352c69e8d3506d20b5c54d41478302051a07ec6570cb605041be860d0c02194c2e485c50136060417f82210a9a107403a865904c205cc0a3832705a6103470e80fd1af9103602b922d033e015c387870b0f0e1ebc3698715045e08a420a823f24fa027a169c60d0c020bfc7358e2525721b5c6c24147883a3a347338e211bb2015c1b480af05ae2daa04dc6570cb605041be865905a610340a383270bda026c36e8e85098e103a0a3c6570cb605041be8e670136051a0a1ce991d6a196c32c81428da30c9c1b48b37165e104c59446cd8da2027a04dc0570cae196c0a0837d083a01d4169840d01360c9c36e840f098e38fc1b480af166e105404f86cd0f821bb43898cc1047a39841078ed4881f00fc32b865b06fa17e432a860d0c12180432c835504422cbc17f8369025e456410785491c62103c70c46dd807e17e432a860d0c12180432c8ebd098e0d5411082ff025e45641078ead0a923934207c53d16e5026e01f86570cb60df420e80750c1a18047468e211d3a026c0578b3908820d5404f82d105fe1b3c09787af00e21c2c1fe928a881b196c32c826102e61034193840f0dba131c71f80fd1b2d1b7632a8b2f132e0da411f8d76881f19547128d851d7a056c2638904881b19547468d811c423a740ad8369098e2452169c05d0caa351c6a58d3d22c60c9c16943558cb61834300865705ee0de41104353893e126c03842d9847647320a3c6570a4219547468e211d3a3a6c1b484c70a2a2f120a0c1411c0e383c6fe807900ae09d40a38ef31c2a09249518235088637ec6b9823b006a0b646e280a31bf10b6602e8d39085e10b47058e1108060a4423241479bfa09d402b8e0f00f2194c3da85c91c22153421b82d9254608e46b98199028d0b6670787b51c2210dc32985c90a9a37f416c80b11bf10b6613a805717bd05060a0840c828f029c3634141828201746ae82111d99050616c835506a6196c30686090c02050417f840f04924a8c11c8173004a1b740a3807500ba19546a28d351ad234f46a08d2d00ae0b5c221803502b6028c47b9251082623ca36ec40f0472009411a823b2546092430082d906a601d430488fb0ac60ffc1eb46c18cae19642f18f0f1b3210b4630440f881e1834300814105fe0b641aa83530c121b7436083fd0ac61d1624783da8de7015c95b46d782b623aa360c6090c02195c32c85e30ac61b041938b911d1237dc16b856a8d833a8473385511011103e0a08184828f158c8ad414185b20d4c1dc818102820f1c1fe9245081e007401f8239028d103e304860100e204348b641478caa103c19381470dae26344828db91c85051e26381471c7e365c2c5815b1211103e7508d811c42201474e43c780ba196c6b491631aca34f44c68d47254605cc4028d2c8283060416c83530772196c32b83c7081e0504951817304220dec67886c0828305046d584c7131a367a207c60d0c02364a1e3c6570a42017432a86531ad2458c6b28d611a7a19b428a8cdc85b30d4c03a86530f6a17242e2854d0b96103c73e805704ea1fcc6f580bd05ae0f1c193819f03ea1c3c38587870f5e38e437286f30e8a03fc0a4818705b10f1e1e38e988fe73c141dc81811c72362c78387f3013e1b2c3df87710fe20f7c1f68eed10db0e3424a83d4881f194c2e283c7081d1b06110856b028a23b2207c60d0c02103c17f86530b9215342e287b500ea2da43608809064e21b46ea8e811c3a015405e84370162027c36687c10dda05240ab8291011921b602e856b05ae370469a480980ea3a6c7108e671bb210dc05887a580ae0b5c43146c18cb605cc3d283270ad6202416b8e811c3a1b046be48099b9a37bc3608d708f4b3a6c7108e671b023764216815b05ae23ba207c6530b8a0f1c0c087b506a60ee403a8b69081e050419386b710123a140cf87a49013196c32b84c7044208441bd47a580ae060432985c90a9a1ed473b8e3f1b223c2a0a0c6570a4219543298e9b1c42050474e851515fa33741a88b708d83056c21689008d6f195c290805d0caa458c6b28d611a7a14545b8456b8caa2ab454f8aa4881f06043da86570a421834300811305ee084402e91631aca351c193886c86a70d4c206c05d1b7d0d4e30092950c1215ac3068653081a39f4784926710124a5478492670c0218242b5865b0caa194c0c08f070cda0d4c6748327028a3a644b592a302e5103694a83550c0218242b585b1246e01d432d860d14460bfc5bc840d043a09249518235047205cc11d8199081e1b0473d8dd51c3a1e947228389017a056c01a80a300321adc03f46c185ae37a46e68d710aae028c363440f881e498c2a8840f8caa2aac57f814511e9103630086090ad61b042068e7b1cce0c9c2c5840e96f31804304856b0cb619547448df71e020b5c2a98aab15fe4abc0a292a302e623d2511c601252a196c30686570302288c10882f706f6)) (q (ReplayFast.packedGroup 6 0x200c6f48a371711098603c817900ba352c9398d351a7a01541b482611a6202dc08c817d1aca110404f86cb0d9e1efc3d786f50dc2065c07f810105a21394110426180ba351c6a5865b0caa19649528d2d04c208fc4cf817d097a35921aac0b7023203fa0a1c05d028608141038d4e85a7008c1da422f80720062114c05d1a9d050e02e81431b7d07be0f782208287026c0bc860d0c020bfc0a182110cb6195c1bd809b02f2183430082ff1d9a08840bc813f01b607be2098de103de0b5c73741ef845e2ad20d3c05500ae37520a1c13f01b605e402e86550ca635146ae8d3d1a6a015c13a807905ae05046b484430b16351c11a8249254608ec6a08d2d014600d46e2841302fa2c0c3368d64828301e402b805d0f6a35846bd8437013e1b3c3d7870b028207d40cc819f0472351a0a0c6531989026e02e809b028234e41048e048283050404d805d1aa6082476241418cae196c0a0837d013647dc02e81a71aba38e40a1803f23ee196c32c840c834f195c32d814106fa026c32c81ef05a608a40d383fd0bca11920d3c09b0282195c32d837d03de0b4c0d3832706aa47dc0f886590b620f1c206c20323e90f1e19391f7241a182430082090406158420684c30cb619641308ec11c8649b422741a78cae196c1be91f703e2483432c8e8d1d42388422180af06d2080c2f285cf100e069a114c2d30136050432b865b06fa07bc8fb8659081e0c9c1aa820304ba0f1c0458228878f10dc2218f0e8453026c8fb81410cae196c1be82d3081e0c9c32a82290ff21fec20987f48453196c04d91f70282195c1be81ef040617e410486010ca20b4c207832703e2483427a83c703f608a42e98ed089eb18242fc86590a8a1b04261c3c70b161d1a207c6570cb217a432a8e8d1d42388474d83690ba2130c5e642d38136050432b865b06fa07bc8fb81f1241a194c32c8a370b8a17242e582d3064e0d540fd82090406088412e840d081e022c1e3c3c709c238940528d7689c302bc0518d84881f10fc20a860a881b016476543c7813e1b2c3df86bf078e38947268d8502b600d4120807e878f49b48de43558caa010401f9243250a2414484841312010b4e7468e2109ee3a5c05780590fd907be8fb805d0caa351c6a586d11a79050604d805d05a6026c02e81ef0282026c10391f700ba19546b48d470b160c9c2d6414181360174169809b0ca605042e4854d0b8a172c51b87b523ee483432a83551d323c146c58ef704e2016421c83e7013e1b2c36787bf0f5e1dc43b1845d1b460f221aac09b0ca617242a68a370f6a47dc906820700ba351c6bd8d611ab209c421b805907120f9c91e4141813601740a082d3840e354a0a0c09b00ba05040f7c2071ab9050604d8141040e0f1a0a0c09b23ee1ed4103805d1a8e0c9c35b409b813637f402b8e0f00f20504703841d1c02036c32d865706fa37e41b480af03de3bcc70a8443013e1b2c3df871d237e484411d859f0b8208da0f7c0af1c0e0da46fe805701b607bc20a8b3905a22daa0f7c07905a6172c0f742d3815e015c3f641ef8ca61712097c04522b1026e04d81411dc204bc26183571d52182430086570cb217942b185cf133104be7628ea91c5a02bc739826900ae01746a98653025e2834203820f1ca6066c16985cb0b9215340f787070f7e1c74143823b047a2b0a169c44b257611a2097ce2d00ba354c03a8ee508820b4c1aa806904720ff400e8185025e01c21aac05d1aa63aa4057805704d2027c36787af0e163a441aa820f034d0d5613480570ca6172c2df854d24590b4e71680751d5202bc02b82691dca110404f86cb0f7e1e042638ee30a2a057421584e0845f194c2b5834715bd03f62cf8ce88137026c0a0841d00ea196c30686010ca6195c1be80fd1cfa3ad47848e3900ae0da405782d31e0e060417f8deb10860b5c54d8ac7064e16cc2d08e992332480a07ec14101fa0604306860105fe195c32d837d045d08a65f79257256503f632b865b02820df404d805d0452352c7358e2513ee3b0475e805701f90b4e02e8d5d1c723c2403a86550ca62bcc336809f179e2cf436581450f7e247437a9243032a064428a811722d23c12117c4c3044108a632b865b02820df404d865504520b4c1b4822f1d12494c74284c7100203f2169c6570caa194c32c8e431c7e131c33685e5161908be32b865b06fa19543298369045e130c5e58bcf0b4248745e6422f815e015c20e80751e222bcc263809f06aa2ce436782d10f5e1c2c10781ed03363992114c05d0caa194c6b48d3d22c635941b4866d179d051e02b81ee8207196c32c91e3046903f620e80750caa18343008653098e19b41aa8221179e0bfc09788af031e063427a809f118e1e1204dc09b047206640a0810301fa39f2081c6570282196404d823504720664012823b0c12180432985c90b8a051c0c08103045217b42b383fd22ae1404231422980ba351469e927300ae0da472841038a9a0664012801d083a017430486010cae19646a58e6b1bba4ae402b80bd03ea17b42b3870f07fa455c3c3807108fe1b9408b8102828f195c32d837d004a007420e80750c12180432c81850452051c2f6856707fa455c0868070828f01746b28441028d08a6012805d0c12180432b86591a963af426385ed0ace08840899156828f01746a28d3d24e6015c1b491be8137) (q (ReplayFast.packedGroup 6 0x14c4297802691eb17c432548f393be0db2477c29d066123b6147837891d71dfc32548d38a4e164a463c0570ece48ec8e5923f001e051a460c38d25c50d6e193835a915f0e241f588ad878a218e5a9806690a700c405583f100cd210e5a98064901320247b180a11fcd202605480a31e45201e2ee85c2900b11cc265478580fe1e140c9480385ae03fa400c47309f2132a3fdc04b01151e4e3c982168ff300bc03342ef892a0fec08a83d505ce0bbc3fac399072e18523f9c07704e247723f8c33b058d1fb68d4814681b7036c88647c780961f0e38983ae8f830fec1ed425584aa022a3dfc4e503251ede24a81148f6b180c26947af854a0b1a3d6c3ff00e11ea621d86ce8f4f18f434184ff0a8d1e7e8c68080825704ac075479d8e620daa3cdd20723b517862ee84648bbf17842ef86688f2b028401580628f2701243c8c25101151e3e07680f501920b1a3c4c38507851e1e0c980810f0b499437b4781828e005c1e2477d8da21b0a3bcd27b03251dae14e832a8ec710cc040475d809e0ef23acc2b3232e1d341b545f9820206ac2fc425784b2095c3344755891e0f523a9c6cf23b51d2633a83648e8f0e341ee45b380ce46a42d94741a4ee019a39ac61b0c2e0c8a397c553070a0f1212fc63d0a91096e12f866704b51ca601080cd0592079a392d277244d1c6e93b80628e2f0e341d947158d820db2389c393072218522d8c06323a216c2387c6830c7a13fc2a4470b8e561c9a17ec04d05f91c1e08e85b08e0712541ed42fd858603c217ac2f50c0e0bf2380c1f30df748e41e246c780ae1b1a378c05710c508b6134822c8d4b016435246ed80ee459a34cc0ad0d311bae21d87f08dcf09ac90843cb88820f2a144c4390511017602e916280cf014c033406380a6018a032c05300c9052603a814883db015c0f6408380e6020a115c0770455052e03a814a829f01d40a743c580b20f1203fc07300fd106e03c841a878701641e143c980b20f220a6c075029907d602b81f483e7015c0f9410780aa041a080c0550201041602a8104883301e420c408180e60202372c7b70f591b863db877c8dbb1edc39a46db8f6e1b9a2f4c7af0bd11b5e3d7878e8da71ebc38146d18f5e1b6a367c7bf24b917063df85c08d971efc3b546c18eaa1d4a35bc7550e811a9e3aa872e8d471e9c3cd45f58f8e17d234fc7c70f291a6e3a487928d2f1d243bc46938e921d7233ec7870f3d19ee3c387908cf31e743c246778f3a1bea2e8c7c10ba119463e087588c171f0438045f58f5217d200cc6a7003117e634f80188bd31a6c00c45d18d2e00622e0c693003116ce02b88528b6302f407fc05501fd16b602580888b17194c33c456b8c2e45d22a2c6190a890b2e30d82ca859b186c166454b8ca619f22a4c6530ced151e329867a899b195426644cf8caa133a268c65509a1132e32a84ca8a8718642a144f78c32152a27ac6190a8d138630c85488593186c16442cf8c360b3a163c61b058d134e30b865089871954269409f8816027a227c05d24dd10761ca83d4882f01746b2440f80ba3572206c05d1ab10f1e02e8d4686ff017469a437780ba354a130c6830cd108be03a80b902b20522110c7a70e3507c619a825c83df09ac05783690509069e01f8088828713b427591d506b5040e38b86f081fb0dfc330837681b7437c16b9076813f026c0bd809b0ca6027c1b286550c12180407e80db19da0a542e28ceb0ac6040c46940db81fa036c04d809f028503f604d809f0f12381404d809f0ca60d9432a86090c02069c14a85c501f9069e04d814383061e24673409f81361834300809f252d040e2d38ce481fb158c46989990b4203f204fc09b00f2060c04f814304220b4408180db013e026c1b9818304f60d0402e86551a7a458c6a38bcb16ee0ca41b5874d0f861ca49388303115a0a3453b4103813e026c0c180790206050e12492a3046a08ec108805d1a7234f48b18d411a5a02f401a815b014601fc0a586bf02831efc3754103842201746a28d4704de162c0a08d68813f026c958805d042234d204dc09f1d9a027c762809b0286027c1148079027e1834300817905f2036c32b865b06f2088420a810323ee080c0f881a703e23a947148055015e0da490491be834f01e40bc8dcd1bba10341b483c68207026c09f860d0c0205e404f82f901b6195c0a1865b06f207ba04fc09b0286027c02e8d5d041239f41078e5d03363b8420e81791bd6015416b81ed0e0e1efc38e860d0c020bfc75a813f01b6196c32b837d1c7202bc1b48a9b050a088c11d9278813f0984104820f02f2069c03c8653013e39cc7168ea91ca609a4057819b02fa3b9454986c70a9a15442e48356813f195c32d837d02f2069c306860105fe098403c813f01b610741108415082e104c20681031c4a387470c82d711824b5c38787870da61a8c04f80a51b3a02dc1174103883a05e40d38103254a103c0578369013e46fc365823b0f7e08d492586f502ae113a081c4e10206130c1b4926d237d130e6c28e4d1d1a090401a8dc4889f064408c8da7047a36b2207c1a71cd636c472692b9033647641aa440d82f237346ee8dd1015e0da48df823b047a08d46ec426180f204fc06d817900ba196c30686010cae354c6a58d3504d601541be92731a7a09841b4823523ee08ec17f91bf082a2ce21e3d1f700b2) (ReplayFast.packedGroup 6 0x3c2e2d085af19f53c262d085af194d15a62b487b29587185c5614f078d1a1482782c5f70cd123be4779185253d3c06340854a9dfb167c65547c58f8a192a71cce39228d3bee4b585a11def1a8c3e686709deb40f4822866d20853bce2d38cea971301545c44eed83b213da773c3fb0ac93b9631985469dc70c842574ee186a24a7458fcb1f0ce12da63158b688f0b028c3c242ef82660bba394c0c50e511e1e05187869bdf02b46f74d2d80ae34b2172c0ad05c90d6e138835a9cef015c73b4e4987d63922616c56f18591d8e0538762972b1a345ca46ed84e21bb2375c0b10dd51b9e05786e6879701641e54e9d886e3a7259bc33b166d39ce0198e729dbf0d2c8c54a238622288a1aac05506a93b560bd809a9b5703946d54db98d0236e2374c67f0dd13b4602481e69d9b01d403b88ee9d97123c46042478382091a760c31f0ad53af630885668b4704742d14eb58c260bea758d1d100c907be11e81ee8d4b22b43524ead8a0a03d261bc6830a8d30c62bc857316fd18b631686230c523482617c89109b220c2615c57b0aea15fc6834c27984e30c42cf8c36984f169c2d08c2a984b15b42bd8579185d30866138c2518413aa60cd827503d93a9630a87131d4314d40134e9d870e10a420c4e9b807a0fb429e83a49c9b0cf43468e4c9d3306940fe4e9784d602cc2e991649bcf155c6f34e958bfa17dc24c4427899a109a358c6b10cdd1e1e01987869d231c240a3416582ca064a747c0af0ebd3996054802d1cc93a3634086689d13120c0804e85897e052a72ec3f11cb93a061f88ee89cfb02a4732471b8e361be273dc51f0cd139ce0b18e729cef01dc0cf85d09ce7028c0404e6b8c8a0bfa733c6d10ddd1e1e0b187868efb00cc051877c9c930f9c7244e65823a1de40314e618d66018a72ec3f32271396e2ca8d9c9caf088c8a041a3823a02a40d14e53833e1b1a728c26f24a91c7e305871e9c9b165c334409f813e103a71cc7b3232e460a0d1c15b1c7106860d181a10be939261f18f989c8b14b42a245a384ea168a2b4d197057115962b486030ac9390e839811d216938fe1f291189c7b43cc11f91029c7300ac5ef80808efb058c3be4e359c6a42540af8fe49c6b058c0ac8fd49c63187c3374e2d85ae09d45c44e29868e467a712ce251e523c4c0ad8f269c4b389478b815f1e9d38960b181591e291df6040877d01b938867098f84915b005c00388ac9c3b16542a14e198062019470ac3a50ca21ad2709c3e907de4452708c639061635da707c5990cd1383636286b303d61b3a3acc29b0eb1382e97482869c0f04647a14e059c0a047408f90149c0b40b408d9056820f07d48eb81069c033d3408c8f389bff0d2c8c58dfd86d637ee36087d09bf3047408f901a9bef0c842b54df38a5a159a2b5c6330ad537be35c876507d20f0c00480649bd709a436346a58d4a051a398c73106d937a60cd8de784ee051a3a0c7410ee9378e01f80709bc302e40af814a9bbb0e7430a4dd9899231ba2f5c04f0769179e2f3865f0bd5371e6e68dc70c3a11cc27f80f5100205e424c8dd5872a10826e8c39d0841373664484d71895371e3118c7a9b8b04fc20584ce8d3f1a7c3934dc1827e0cb26dfca5d1286035c4494db98b7a18ec2a44db18c8a18526d6c10f0c8a128c6d34dab860a2de26acc63f06be35626d3c47309962b7c24c4da3863e35da6cfc667236d367629685429b3315142a180511569365e2cf85290b19364e1d483ab004d0b4e00d82d29b230d2c1b6408f8096023a6c5cf6d21b60f9486e4aad8c6a35da3c5caad0f1536160ea82ce8fdb1fb4033458b8c76162a6c0c333058d35f61218ff29af718d42694d778d16134a6b9c35116d535c62ca86689ad340b480e815b1f6119f614d80d7056916ee2dd867d0e2135963d99197253d358631891809abb149c11184130b25356634285469a8b1a8c39f48af887e22ba6a0cd411a89352e3128d4a9a833504817815f1fc1354e39d87329a9f45f43e54d459a8a42426a3cd4705c1352e170864b1a8f1abc3de49998c36266259cc3351671351680f81631fa135060ac815b1f6506d60d981b50c2934f6045833d011134e605e875e9a6b03d42134d3180f211043674d2d84ea48fa678c04719db092c0454ceb8c4e19c2194c3290f5533a63a6874f232e1dfc8a24ce7808601c2616c57d0af230b2612c5730aee15bc61247c58f8a1ec229fc5270a7d23ce21684291f69218e47991469087210c1e142e588720fa443183c885bb0b742f882e499bb00ac2168080998b131c20c4cc1809a03c25f7c55d03f9052605e814897bf1c6c3614bcf816e02f47d24bcd8ba21ad23afc0550ebd2f2e3418548978b14cc32186149723111c2a783c49713488c0824b79854a0cec1644b77a2f61d3a5b5c2230b4243fa5b4c35123450c6e18d82c896730a3c1c04b3781ca0b22586c1d5058d2c0e31c919081eb11cc26640ef81ea006c0774af38b4219c256fc39507ad2b0e3438668876f16542f643ad875a007c1db4ab5871e0eba556c6a705652a7e0f082cc9527043c51bc6450931288e19981dd059d2836346866893ef0a6c1a582e0933f183c2a2854300a20e441d74999866619a24cbc2a50595263619982c892d716842c849158a5e150a484c6670cc2178a482c68f052a0e0247dc7b30c9523d647a82b491ef)))) (q (q (ReplayFast.packedGroup 6 0x54426652f988c617b26a3c61f1a8e463a97bcbbd16ca32bc53292e384463d3a967d2cf25c5036e5928d2718e233cc20980daa5eb0d1c54e52f3805a01925f5cb3d04462faa978cbbd068e2d92067c2fb019e1852548ca2704462a42977cd2704462e62976c3e707e63e12975c5450c2214bc29882cd25cf038401350f9854e0aa4013509b85560ab4013507b8b92179a379d0f921c641ec84d86f32221469e3468a0d234e17928a6c61f22994b96286815109a1427684e90fb21ca444c379907c8d63187c35852e396760d445625297a52e0bda5aac17b02e11b8e3718b5497272e4c2d78b8c88ef191423b82ad0c2939ae0c1850d030239aa8d0c64523414b7e5b3929f14cd4b7608782f4a5b3039416752d78c260bda549c4b7152612b296ac34706962a8a966cfd1259a19c2969c34310e14b465958351156d4b3e1a592cd868e2aba965c18105e92cbe0898a3696532cbc26b8b28a5931b743e540c98192032c30a4af98c3e2be2962c2ad05ed3d3e94f83471e9d2ac66ee8ab0a5870d1c77952c188f6133295fc50102261262668c62119a14af64fe835114294aee23c8420982b19042b149ad9352135c4d64bfb97f6135c60a4cd78c3e188c66b4b238c3e18945914a7782f205c2528ca5109ae29da53dca7b14ab135c52a52b98b363f8295bca3b0382269295ac38d07b14ace293858ca56308646738212a55f15c468e4c538826314a956c31112094aae1a5836aa55313fc6dc52a793ea070454a52a58c560d2c2d0828123dd2be6314862b15f137ee6fd86708e2b0d2c38a8fd0a5471db43b951c3a386322a91bc4db15b13a962be8a2a9d4314cc75048eb8a6a48da151c2a309091f163208ea48f17187c3e243798d1e0de2197c32f11d61f2a29fc78b0a7d4a860e781db004d4a6e32181fb0a660f3c2b3529989b6313a94ac59d0ac9490618e8904a46b191491a4c6589ae31924f8c9f108ad1b2e0c18db88d7f1b2c35f48fb8c4a23ea8c6c34b0b42463233cc6cd0cf213ca785c2811bf9340678592411a014a4e09f8170a51f0c7c556528d9dbe461c6ee4a058c5218ac5024ef79dee4a2e293858ea5132ddc15a5285852e0852940c01d004203c293ec02508f949e626d8c44a4e70c642b5527195ce224c07d8c74a4df1fd41ee526d8b3619a2934c17124cf05cc931c04701e145368a6864aa4c3033c08a525f8b3a0d04374525d862e2cda92bc1dd09e9495607481e50599494e2028216a4a30c7c482524d89c60d0477252478b423f42922c2010acd490e1d584f4a483167c67f523d89b6292a64bcc9709b6313291cc47322d9312626d8c48a4531904914523783f2159a91ac30d234148ce29684f4a463190c914522f8b2a3912916c59509ed48a61e8856682eb022c0ba5225803a00941d75223808a085290fcbf309b6300a90ec1df09ed486e29485af0b1d486639581e9242b0a6c31282dea12b2a6454790951521484630f86250c422c6a907c53103a21382906c5290b3e163a904c57f0aea2a3a452c5c50ac1221e4528413110d2b6e26d84d515b548160ef84f4939b03744e681929d1b18642ca8e8ca4070e3c21052018c3e466a718c5a11c6147fe7a68420a3eb190c0fd852d0ac547c62ca8ac2a3df37f433851ed89da38c28b6c3d50acd342e31d8ea4986719fc8b64c23986615e42bf8c229867342c2be8c32a3cf16742f251e589b62fea817c4e7205d478e06b81871e51478614d919a998713b466151dd91ce137c52943b1809e0ec28edc53103a215128ecc4df18c9317e320861498bb07e429a81b6949f293c49c84db12c1293e26f84dd18b9243e48789179756137c48b490f89b61374487493b9276317c26f89629277136c26e893a91bf237c471ca4f09be238a46fc4db09ba237a7a6c5951e99475e2d79163238e33aa8eac4d71261320656c84d715c5250664084d509b22502640cc8109ba24fa8e9c4d71751473e64684d7189d472e64184d7188947260e0875986961d628e1c4d71899310e8e184d709aa310a8e1cc4109b632028e0ca5909ae292a1d9c051076546fe2d786270cdd23ee14d87ab11f546ee4c889d501f6211a8dbc4831f7946ce26f89b6a353292c26f88e08ecf19ec3b351a389d219ba8cfca89233315c45474379852a0de28c6cdfd1fa146162968643227146060e087fd8ffa451a8bec29b255545d6343916f8c720c3c269516d8c6615228b4c4df1889459e13d85e6a2cb07046eec29b05650e6e1cd8ddca2c714a42d7858ca2b3117c2f15157a2ae24c426d8940a2af137426f8c42a28b252c26f8c4ca2872ea426f8910928f312426f8946a27b09ec12e50b5853642d289cc1fb0acd43fe00f8088a1e70a4482b4f2986963ca229bc39d0a6d42d62a882dea12b16bc3385091852217b238ac7150fa1415e0ec825ca08b187c3138d068ffb0a6c3fe504384fa0ad414d8aa88ad315a4325492d8af215f4496502f89d232e280fc5790af630d280ec73d11d7187c475501b860e0bd2431c34310c53b9633f8ee4a02b0d2c4314fe78046007c07842b785360ada7f0c6170d1219a223ac475004d0dbe1b7864a9fab0a441324fd18c560d2c3384f9983f615927a7d1850ed53d361ce838f0a853ce68c386709e531aa48c14f1589da3c52788cf1119593c9e31a85609e2b0efc89e4f118b4e3292787c0fb20f9) (ReplayFast.packedGroup 6 0x18740324e9b88523a6a996c43f07120f0a995c0b902954c9e203931b8a32118a98ac089003e107a809c11f023a404a96ed2dd0e994c360558066a5f30a749004dc1853e370237dc44703361bea972c3410f154b7639d927aa5b3192425852ad85362a7293dc29d06590646054819124f60192944c11906d9495624190e2a42f0a742fa4bcd979a019a907c29f06860b7a902c5970d1e0a4c2f251d3a642184417f41b5836a08e26f7c4391bdd447608c9308a13b0cec96c509986664ab283dc33b24a93a363298e8c9eb71a442904f4d8b323bb20e9c59903a5383602b8e0c9c5b015c7164de780aa485a350c0750d411bee2ab86fb1bcd210e1f7803100c9001608e8def07d206ac6e48015000a210a69cc0751a713d0614881d504352a4e3418a929e2b013c8b880ec9c0b14cc1ea4d99808201c2586c33916191b2e365858a99a3150c8ed8d92997f0ce43344b29809e0eba55dc5030a412a9614e8a9d81ae466a549c4fb0a4129ee944930094a30ab4155852d2536364c902909a84c708e413149fd8096013c0b740db8b2a036c19d81dd0a8a184492a92ea92130d1c8f747c782120bea06dc5950c32036c19e81d9052213dc2a282650c12184430187c691970cdc4824847a3a62ec2379c4f70a8a14bc1d7455b823e04647a041a5840a0bfa0d1c6110c060be206dc59501b6396c0d1920f243a150c29781a50d1a1cda0d1c59501b6150c301861109ee07fc10592970b2a036c2a186090c32267c907921d1cb613dc0dc852f04f60a540d28a0d0346022c105820d0c06156c07880c509661bcc2e489088de70f5c28c84988c3b47a435a455b82de05e442341a38b2a036c27b820b03fe150c30186110346042c17d41a38b2a036c90e808b09ee082c0ff820d052a150c2978609241e08dc72d899f02ae18641b281a50d1a28342ad816923fe172426885e3022e04b428c909d0de6473c88e866d20e242cc7fe8f81221a426421781a28ab705bc248c1790279069698d8c4281b71654248868d01b617940d287c50b910696248868d0b2a036c2f687fb0bca47fc8b8899f0c32187498e812f10e20d94191809b0432086c0d28541055e17242ad861490e30cdc0bb461d8c321654248868d01b61fec668865b0bca45c44cf861d009e0ebc012852f055e1854438849f0c8d21c62ad885b827204dc10c461d8b2a124434680db0ff617940b7813f0c32165466883370b3a172430e8e450372473c8e1918f229a1ecc4fe88598696176e1a38aa081b7036c8b885db263a12443fd87c50b2a267c0b784b302fa191495f915d1e0d18760a8816e8bb712443fd85db01b61f142ca830d10b20ebc2978f4d0a8a06e410681ff0c3a034c7ad812d05ea0d048e791c30c3e470c2b4914d14a216bc52f4859808a013c30ec10b0279176e2ca861919a1036e14a849122e216544cf86190bb606e40ef854103a208340ff820b075e3664157809f071a185430e83650ff609ec42c85650b3a1774783818109c613f47028a7b01b521668b88647093e125c98e884782de2ac409f930d10b621c44658847197e216242dd18f0f661ef44fe86c106d64aac371c34710b5176e3fd829504f612442ca86191c8a151430486110c0614bc29887c303fa01140278217064605bc09f849f07b205440be85c9239e470c8c787b30f7a1cec36085db06d64aac1a38a9d0dc62aac5528f151545176e59491d3253a2aea248c4910bb61f1483d45db89221f143fd85da8f8b1654722852d03f64c840ef83bc8bb716544cf85db03be07fc10583af071a12dc2568a9303064b722edc5950c32151430486110c061f0c02785c908c624240bb4491a2e216544cf86190bb64be41b2932703be15040e88d99055e026c24887c525ca4c5462144918b2a176c99385411b32267c30c92f906ca026c8b881d1055e18543238c4309224c52994d23d14fd4c9e30c85951c8a151430486110c0614c43e18045264b07f410a52f98d1e4be22edc595133e176c2a08d9918864c8e265931982fa13422edc7fb0b2a186472285450c12184430187c3009e4c8c2ed9318a64743b423185e2a643190c2b341d38a62074c2a2531f82ee05cc0638cc0a0f7118c83d531d809e03c298dd2ff004d4c6623193038b92178a97bd30317e1334650681730caa05ec98b462d8c5a33425e2c2a517893ce61a38f39253d3d6e0278169075e0e44268424584460912703c4f901e9381635892f6956338147ad8e071e6529ee32587b314f6465c558469f8d3e163a98bc42301352dc611e836a969f2d3c5b884d716a12d3e26a84db169d4a6611e876aa1db19840bb50c78b2a15126bed0ed1afa431a88ed109223619b488e4c99a532326298ac595133e47fc2654a9b8cc217924bfc34b068e25fa50ac347065927f639d9197142a4a7494f89fc942b28543fe8a9aa627136c5d44a138686284a91cc60524714b060a992c09b6311cc6d85311a2023ff412190caa61f01442a14763806e1d8a986c86f1192215c4228cbf844623ba629ccbf18a6334a985c38f004d4c2605b810095232a444be40b5816a026a558d29f15611aa635482b2a60f1cec3d584c506591b8e37184d716b54bbe97789f8a5ef4bdc4e449f78c5627da982c4831a714c0e5cc834316494c061a3836ca5ff11ec0a9842109a14bf621084ca8e17377438589f6a5f7)) (q (ReplayFast.packedGroup 6 0x5ec0c18fa71f463e945e78fbd023a07fc7d4802f00c616c435986bb05a2481c33d81fd1b923a24102854d08fe3edc09e855911823ed427a93b907e221fc2c183fb0b9a3eea9f9c0751a7246e423f803111823ed2730c05304ee154436386cf000e39828dbd3f30aba46da9f9c47f004a0f748dbd1b71f6d106e21b838708354f8e1048fb09d73174c22c471f833e09bc7da8fa9277200f411e93e30e3e07220fac3871d35041e00f83d4801f015416b800f247e3ae493f801303e9003e006800f020d4fc613586cea7df01dc138923ea7db00bc9f551b7830646da9f5c0ad00cd1d9e3b383c4a7d33ebc9f3c2111f61117605985d308b94f962a98146a7c708f414347678ece160a9f0c131025d4f3608582f89ca701dc7294eff82763ec23f6c5510fda3bfa9d7c20f1f611fb6001800f0fd94bde1008fb08e470da4391425184a21fea62ac4d918a93f3e2cb8291275d35a67e78d68966b2ed41a38b5e93372cd45c783431635264e5898bdd06862e1a4c8c991157e0d44599499186960d1c5544981966a0d2c9e6497f92fe26044c98351134d25fe4bf89910686266a969c6e325a621da432ce9904351b8e3718864a0c74b3c97b4b31957a0d445984fc79b9e09046b74fc39f86090411e8fc69f873f0c11f9062a7bf4f742e449779076234406b8976a7bb1a049b74e439c863e0a826d3dd209a10bc7dd53dd886610a47dc4741815a1d0422c4105823a04129edc38517214f6624a811b1bbd4f5e02883b4a743012c30c93a081e7013c07944598852116277fc2770f9d1efe0d589d90cee04043df814a9cf339e42a885531dfd39e6743854f1cf14f5609c8d4ca7a70f9c1f98d5690bb00541e146e38dc621729e8c3eb27812a9e1a3834b154d4bd61a592f4a79f2bc45b38343177d2dbe5b78afb06862f0a60fc1870e292ff660f84db17f926664cc833701dd4f361a38aaa988f137c6235325a45e4c929e5c1fb0431265e1828996a7930a0439c517fa28e45fc8a053c783ba48ba8c2c3d123094f1614885e496a700ac5a9913aa787181c3088560a78300ac2c3913b277f1a6c35e53bd84461ce2811d0b3023a41c27cfc11b207929ee14e8a7a9cbb0fac72e4f698aa63e7a78ec61109e938f671e90009e3704ec0384e359c6a408a78ccf1b1ed23c6411e8f1c9ed308fc1208f68a77708242b34ebd8c0e3af29dccfa90a7a3ed27bbc67f22dd3d9e0ad81929e373c6c7b382431eed4ede0128023055d4ed60ea909c9587165c56153b3920613745ae53b196b6136448142618ca60982483c4db09be241a9d7c33903aa097212fc50504bd37ee1a38dfb26014b761a392dd26014eb6125924aa757185c65951398bf617dc1e89138a753197433185eca74f02b40558eb6a74b2d4c99653a389be22129d0c38f07694e7e1348146a73b0eb47744843815a210a9cdc61907594e6639d929ca72f011438b5395875a35529c9cc050af2302a9c8c6190c2e4e3e6508cb30ada32a29c6c4db188d4e2e93c8c8ea70f18649c393898ae615e464d53878c324e1664f93838ade329a9c0c64305fd0cc614e822306610de6188837891db0c7c476513d868645041b5821d22794dfe1ff83d4a6fb123c20e537b8192009a9bcc17d09954dde05586c4a6eb16640f08e44a6e7192425b537183b216642a2536f8c7a142c2a345e38b2a178a9b6c213042a01bc191428580a6015402c8f48838b02ac133819d005e08f4142871f03894dae02980ab04ce1b329b1c66702e54ba697486c48dd3195433446739866060c37442a38c520a8c33949cd816e2732847c351053e0caa7e7d363211e3f3a9b4c3030f5d4d9e69e8170a6cb19940b8536382c63f3a9b0d10b0aa6436296bc60525ad4d7e32088eb267e009a59acbe5166a0d445604e1580620e1c2178e15227702840334739a2820d0c39c50eb860e07ec10950e98d0a0d842a346e18dba1b8417090938be6121a7f1cfe321d2153c8754fe38aa6154489d4fd39fa6057c0ac8fe29fa73f4c0b19092a0473edc819815b20453f3e7ef81591f9d423e0af908ea6bb25641d74723832a19dc391471b80561c6a9adc0bd02014d6605e814aa6af0cdc0b94191823a0642974d2e905094d561fa9290825703140955013871210fc1e24fcd80560192196c29f0659156e809855b1e6139de03b80751f9925761378e7692b3009401182af0e2524664ac80fe8d931a4c364483592ba20d40c7891892c7010407848c7822a006c0384017872a0f72008c8c7078a004400b86c6916722cc5e9887703122472459d35512c6061c4595355831e062c41b5353978a134490184f49d23015402b82e29cef39dc74841f18b2e07c29a8c4fb09994d3e06281149c1702ac7058066a6730c3414a9338a4830cdc92051a1a67e426c8d0534d83721ff222cc43708b11ed618c81dd269a0b1c33386610f6a15129a6c6070c22134c32f8544a6970d2c8a6534988be3c1a9a3c303268b0a94321934383f64a5a9a0c1dd0a5a0b1c3338544a67f14cc1e98566978b183c6e884d08f07186c5e244f389e6052c8f48782a67b10ac2ea533b89e21b3299cc35d01f94cde1999336a3270ccc0ee933686030c048c9533786021eba99ac33505261a3c1be533380a24c2a385c62b0e154cc626390969a9f18ac6a7918aa38b014c8e2532f805a02e40ac80a90296) (q (ReplayFast.packedGroup 6 0x6b604e8f1302023eac0d6826927d106b67d280111f7610ec04e8f1300060f7c0a780051f6e34e423f83d51f62007c78d409d800600441f98fba800700447dd814f000610ec7de809d035a3c4a04ec0111f76000c21b8fb908763ef40028fb707fe4df2006c0971231000e0018f131dfe000c78980051f6e0ffc0088fbb1f4e0da47d981831f7a14540a7809d001a04047d58ce700e23ea400f804503360f547da86c705de07ca1b4c0111f76053c04e80031e2600347d380051f6e04047d5805704ea1b3433b800f1f4606047de8515012e065c08b83ff092a0f5400f8070812f0da49f4400f82023eac0088fbb029e003413a87a4801b00447dd814f000a3edc0808fab00f201d404b8fb91f4a0e540bc817b1f463ecc007847f26fd000e7d380111f76053c0808fab0b5201d4001800d1f4a05e40bd8fa31f66047475888028b533e9c0088fbb029e02740808fab035a1f3c7de82751f6605fc0bd869d1f463e945e792270d7205743df45a38d2e115a0a7c0b11f4d02762a680051f6e027478983ff029d0bbe0028fb7072a04047d582751f6605ec0c18d3483e700447dd81011f56015c7dc904d070e115c3ba87710eb61b3c74d826f04d2168c7d4414f800a3edc0088fbb02023eac1eb83db15be007c1c6839708fe3ee4038807911e6045c0868fa31c5a3ecc0bd81831f4a130c7de84c717e902762a680051f6e07cc0a783d715be0e347dc8fb500f202720f9c1011f5609d40f58fb30d3a0bbc383414f8a9a00147db81011f560fdc7da81f300623efc8e2807900ea3ee47d280170b8605ec9ef409d80624712002c1011f5600147d1817f1f6609d40088fbb1f4e02c404e8f1307d210e42a986a4813b04047d5805700223eec0028fa31f4e02c421c81791f4a01d40bf8fb304ea48fc93f923b029e04c404e807105a201144638fb508fe0f261f08788829f00447dd8439000a3e8c0bc8fa500ea04047d580571f4e02c40bf8fb304ea48fc91d814e800b00447dd843902023eac02b8fa7016200142418fbd030605f47d98fa5179e09d416b8075247e379c91d927f022e0474789809d029f0f7c202872f1f6902760808fab19ce053a002c0111f763e9c058843902023eac02b809d1f6605ec7d280750d8a001491f923b07ce0f22002c1011f5609a47d780111f763e9c21c80b1000a16a2362c1010aa63eaa04ec0111f763e9c21c80b102023eac13a8553001d004604e8faf002216a69f38f12813b0044789840708ca00447898fa7015e04047d5826900ae172c9d78fa90b52066c362812f00e24ee4916801f101e21fc37887210e3a49fc3678147013a15348ad8fb68de33e9c05781011f5609a4373828b1f66061c0bd816f12511b1608080111e264ebc13d813b042516a62e5827b00223c4c08082130d8a4ee42d446c5827604ba2d4c1011f563ea40cd827b042600447898fa7015e09a47da871f007a0f8c7d68fb7027601c400e801f22b615340a387090c16072411d8230829f3aa47d44011802202a47d340958bba11a2008c09502023eac0a78fb70aa60fac00882751f661a7498282efa3a2489a0a7c1011f5602546b68d6b1baa3ee403c83fb029e1a747d98d2d24fe16a47d1849507aa008c1778fb08b5309d416b86f103da153400985a907b51a760bf91fc829f0fec6ea8fb900f204047d581ad1f7a02547308fbf029e4a0c36280631f6a3ea4003915d0a9a1b1c6f5826f0b473ebc1248fac829f01e40808fab00ae1acc35c9277240e050469886771a5a09bc1348fb31f5e05fc0bd87070bba3e9c7d18fa508d22f3c263850f029e1ce40cb41f384ee1fb204ac095035a3ef422284411f6e37547dc41ad82023eac0c081831f4606b47d9409d813a04047d58553088a07cc7de818103063e8c16b8fb283df0fec20e41ad8b463e9a080cfa727ee040408e81ad01523e8c7df8fb102fe05e40c08201040a3ecc7d28fbd1f523ebc1358075005e07bc34e8fbb0e063edc1f5844523891c0e2ae83fb0e051a7602983f308763a5a0f7c101023a3e8c7d882ed04023ea401781791f4a01d41028faf02fe3ecc13581811f7a06b47df80a90a1e14547dd885303de1b9c7d685cb227e453c234854d1f6e0f7c222869c90a71c8493b80670b630f7c23141019f6208249748853240e4bdc0bf817b260a3e8c5e78fb70b6204047df91b717dd4c160bf817b03063e8c5e78e891f79214e35993f7260a4bdc0558853244e1b147da83eb1f523edc74c855d11823efc24a85b11f454bde97b8fa9260a4f8c789802f05a202ac03186b3240e4ba4383c17f02f63e9c3838fa2835b4fe40d64dc9892a12ca0d6c1ad1f5637248fed3f31f45372613b8fa701524fd43f641ad80a6016c2d881ad1b923e8c7d981791f4a3e9c03a80a90d9e3ec438e91fca7f3111c224843d08863edc7de8fbb1f720fec9be53f587be0fac1f88fb710da3ed22d8d3f51f4e16c408e93f7a7c63c4a9fad3e31e264ba49f9c11d1f4d4ba69748fa6a60b4c147d745b1a7c6060c7de844902f63e9403a8f13015206b42d852e9a60a4ba2383c7071f494ba67d78f131f660da413580a925ee3ea4974823b047a454c7d65305840a3ec28fec2051f5e0da48fe4dc982fe05ec0c18fa71f463e947de80a9023a01d42d8d30527e63eda0d6cf13012609cc13c826d1f5a3ecc7d781ad02fe) (ReplayFast.packedGroup 6 0xcf497488e31c0e04fc24f89fb02f2126c002894d203a240a414c8371052407441540059c0e04fc002884d113a40744354005800a2d4653381870c8b277c50d4005830e13e423984df189e463c4ef8f2924021ef455082990d82191451b836d1b4e0d0400249fb867a4bdc471849f0672381c0bc84f910020cd49748473196e27ec6ea8a369427226c4a580d714c927ee077836506464b3c44d817925a5243e1a5834713f5241e5098a2891c7238c9854901923a13745e948e3a656238c19a833d121d238e471833d0672237a471c33d11c6137448048e388e6238c26684e325460cf44838b5092772d8c2b98b609203136c78e890091c70cf497b8a4f067a0ce419a813f25d2238c19e893a91c74ecc4878513203a238a995d2f7067a293a985c33d25d224ea4afc4db09be257a982c34306594bde24e833d22ad239653f84dd11c94bae31385af1bf5407680e9292800b199432d800505fd4ba63308eaca5bb240c06b886aa5a740f4859811920e109c613a827121a94afe30f8aa4a55f076491652a3868e1e2a756c5051d5a18f40bd85469327369c249817901e926464c88992a5270d1c93d52398c0e17fc91c52438c0e48e63068613036948761a8918a95f7189430f8afaa41b063c4ef480f83ba203a006c2750019468e31491a291db0cd447651fd80ee4daa055c0ab244d41ae307906a883710a420d51f387e64fb25f7c5fb17dd0f2621c83c88f7f19043df4369826e0da28dbc3172769461e9c393909f9b02847e641f1852607c289dc02b2275459e320933ea2b70564995462d8c9218b28a7c407179d39de0398e769a17194c68550f386764baa067c2ad019d41ae23c92388e53006c3944db18caa36c2316c61f0c59419632292bea0c31664879486590ca08620d4c04d03513d9e0518f66a09b110421485151d3a4a8c34c5023826a36621bac33d04610dc61b883750cd131be1fd8c6f072a0f5470384628aaf09dc2ab501b87c64f6a75ac6051d6916ee33685ba9c4338848904bef8c0618443048bee9fab0e348f949dfa602277c8c74fc586863eea7e1c3071bd535c630c8d709f7f18d472282011be53ef619e8ac29f770a7c6b04fb981a64a4a7dbc3070e813ed60fd901a9c1f186470747c58f8a396a7d9c1d1153d3ec60c3914913be4c02391c0af0e453ebe2cc8335051e415a7d6cfad1a3a16bc6914fad8b42169c68c4fab9a4234a42cf8d269f53408c7c04701a17241f408e8f8c8aaf111c2ab87009f4f141c97d4fa58c7e0d8c17b45358a6a08e27d1c23904b53e66258845f09653cc619a89049ad735ac7e18fc49e5f013c8b880f09e57429c834811d1ed925760cf895c9b5b473409e46c9853e1eaa1d1c5051b5900de01b83a30d920202289c347231e1e2c3de85131e553c761a38f1d0f153cae36093009e3b138c28980f5027e4b726b2cd65231d3c6e34e85629e27430c86582d720c91c8e39186e69dff10141d64c3d8af615e461e4eb198160e8462546758cea1722754c11f265d3a6e30882ad0556364c70e4e6181ae2442729c687278938b61b093dc9bd71a141bd4de7a6f205526b6c33b1fc135ae03d8fc320c2090c8354d4580f608fc6be47f58fea0f5269cc01d004203b269ac0e901c23a82698c945112a035c52f4d2d8b424a2a682c3131b01334631d8546998b3cbc798823d1e5532fe5a1818f164d30e61a18351174d30b62208cc4985705cc0238170984b088c9064475819611d2270c58f1a8a0caa0f0c8f703c213825f7c7f507b12ae696a8ab8835b06b46158bef0afa15dc6824bef98562fbc6884c2189fa4bea5f7c53918564aba5e7c1371b312e262cb8d9e95bf0c5c84e4a9f91ee13d2212c39d084924662cb81d71fa923ce66891db11ee364c90e48679bba461c7e848538d1e165c14985ec901f3c748d648038a5a490a182c2a5060a039c16547ed867a05c23e7c3d11f311efe29983d30ac11ebe2a286670f5d1eb61e88df28f4b0a949a14781867207549b440eb8046007c07547719292035c531475b927e035c52c47559c2212c23a0c691066e0dea397c07304ce08fc8de471f8b2e1192383c26f1ca5134609f832709a2102c8eb470386720aa40708a9e8de3186c65f44e18b321382115d18f27321eca081d08f253a08ac081814a8dc70d4414f80fb1a8d1b36111908e8d8b463c1a587bd229a1b042ce916706d51a9653b813c8d3b184430182f68b5316640ec8e448abf045c0778ab0812f02bc04b45598dc64b4c1a5835110cd113619b837c86d301043d6430182f605ba177c5dd052d07ce045801f084107b61998300835b30846168c251871053e025930a820300c41f793ea813b00c41f78740812f09b491f401184d210e41f3855308ba1dd491d927f0f01003e264841e801b0b5c0f640058ab2157c30a400382023eac0088fbb029e000c04e8f131f4e003c7de8181030605f47d18fb31f4a2f3c13a82d700ea00146f3844d001900160078fbd013a3c4c00183df000a3edc08b8071003e1d52007c09d1e26000c1ef80111f76003c08b8071008a0fb47da400f80223eec04e8f131f4e145421d814f02023eac02b800f1f4605fc0bc8fb31f4a09d403a86cd0cee025c0cb400f80223eec21d809d1e26000c1ef814f000a3edc0808fab035a05ec7d9827505ae003c2a683db15be11fc7dc80791711)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30642bf8cf6942b13a435849cda5424cda23ac47518bd202e8f28c1a8d4304644e645b5845630321bcc33306f108ae07a8ee281f307a42ce8c1481eb487c07a8acf159630f45a0924106a20a7c287815716d2463c8a68d4709c61ecc2248f5b0e763e6423f88e910f62fcc52080f9045649ea273c1771c9a482a115c4d709e503d656586250a0a051461e8b41045616d45d18b690c960cbc27184e70f662e7c5d0873b1b8203d22dac157180648342da422b96822b3c2828365028a2b2c61e8c05173a08ac0ab86a114820c8c7618ec51c9a46044d546a1822e16d614f914716d24d2c4ef8d4b0f661ef4224873b0d82423c50a8d2504ce1a82115c22b173a143c406880b181221ec29386e3053e18948a38b692696277c3d984490b6a0634983867884570cec0728171027e08aa61ec505181d30ee1118ef6987303ec2768d4e8d4302bc3504ad78d221132569c69107012b3e6068ee316822acc5678ad30359218e1a8829f0c3e4d2c8a388630f661ec43de8b690e761cac3608449211e0b7c69280af0e0d2b4e0ab862b06a20a7c2a6864b1a962da43d987b10e761cac196832b05be02f4728870923d23a12567cad3159d2ace2828c29187a30ea0a2c14515ae2aca60bc02f1cf92b5e0a28c39164d05160a2834325ea2b5a5fac3432655290e26e8a42923f2fd448f482f905e137c43c4bf78f3a3f12492c4d9182d247e49284d7123d249e49384df09ba2fda4afc57912bd249e49384db123d41de47f84df167d3d0e83c90751e8641dc05688ae9fff445c21684291ffd445e88b843320054e4613390d4a70f05ec28185c30a953fae0bd8503186d13ae19b8fc2890b0a048a487bd0d820dac3d8877b0e56188c1b7818d08da0a6c3fe80fb069215cc0dd848505c613ac3634acd959a136c5644b439fd62d0a5cdcb9b09b62e8a398c343031e1cc47dd49af89b626ba51fca4309b628fa876d0ed0602151a9b5c071042d4be60228070a5d34ba45a452dda76e1fd2389c71307693b8e49084df17e5141697c92dd0a0a4b749b58ee30c664dfe27d8c3726f705ec9bcc4fb26a24aee95d84cea6d74be496e8c05181a487c27d8db90c7b15bc60345058a0a36e431e534386c630da99fc605265f05ec9a8532b8a4e088c27052f9a5f219fc96e921f09f64c2e2328520a5f33014605857918194bde31d90e89f870d7c7e152e9968a15e45a34ad395a615e456a52e7891e1592729c5971ca549f6010927c97eb137c26c8bf4a5bb2fcc26b8c009dc73b8c2b54bcb89f62f2a4c9c4b30c7b18f44c949998cce26624f7c31d01f900d601a8241033a01fc4f786eca59f03a497351598d1a456295fc60709a54936348837aa3ab1a3c1db51ab8d220cdc1c05141853a4c1a844c11d023234ba843c439078540d614d862b06963f443e487cb0e2a465c36e828d05c13d9681a811b1ec92dc61a18b712281407e2cc913ca03b0cf42cc8fe09fef1a342cb86f09bd70d846f54feb89b62cfa6d6c1791b593f5e0c0817f1dc93eb692684889f5703ec3854fa386c64f727cfd1f704b53ca63f691cc9847308c686901f1a453c7609888c69d7308f47f54da780e601e47eb4afb8c462bea6c2c07700e601e47fb4cc38b2e2e52645c7610ca20e9a3a1c743210a11048434743888a10fc844435b86b60c9c3a191e9029911ee32a861508f311ec23c802698b7137c625461da2b6187448d4c4f9f3e3e025e3c067227600b40014b79867236124afc95f126e137462d4b5181660fb475c4a7b83364f92539ccc319f127ee020937a9283137c62749359a4234a42b68d14923b27ac4fa856d13c5246e01680a9023e018a488cfad1f5523f605480a11fc9078e2cc81e303a6364a47ac30316f123a618888ca91c7181c308856291b70cf44a548d98c7e13ec61b484989b229ca0a2d2f5169500160a28005067a250241bc4db126920b60ec8291245a074c2d68fa29053069c12d41e383c6150a3edc89d129a035c53347a7974215f45e341e391ee078c27b4145893e05123adc1cd03ae009a079d17101e519163ad8890866b0cd496e8848866b035c50d4145800a0cf419c849d066a1e9c0a288e1129620c49d8861f0c961ecc8cb827d203a4a8c25f875a828b1e9c19a849d0672001419e8145109a061c3228a64828b05140c380d714f64ec20a2c7db14264b7480e814511211f6e44d92f910d51e9e19a849b093a001419e83390fb620a441683410f4e1364646482d905a224444d886b113a21ec0a284ff24f61cf48bd827d0aee34c42bf8db9113120b60c380d70efe20ae26c8c8a8eff0db43a6874f232e1dfc47a482994ce290453284ff0afe15dc5318db914bd1f6e19e80050fb3475449f4335893a001419e8339066a1f644888661145e2ec44398bbf1656035c31e84ff0a8e0a740a2827d068246aa3ecc33506720cf43ed8910800b0cf419c833525ee4ba400287d91052247448d88fd11b620b414e8e61240120a69748bbf0fb721cc5178b2b257e2ef23ecc49f11c50016471849f1c0e04fc287833d25d212e423f833913f600143ec87db109a227480e92dc8fb7035c5a847d990521f6496e901d129900164fd88e3093e126c19c833d1c0e05e409f850f25d212e423f8005105220ac3ecc8e911b21f6c3ec918f068e4a8c4ef87bd229a11240c686c10cf209b4692482b8672) (ReplayFast.packedGroup 6 0x1ecc0fd861f182a148c8b3848906821e2c2108801096a15f45a09141180112d65af9141190512260fd88e30aca12549c0446d812e07ec8b3846c890f07b404b810f03f6459c2ce846d229a0d1c59a857d168111b62108801239d038e071937283db025c071810f26e5049e0289222821f0ab404b81fb07a21f3c75e85bd021e14042838e6a821f2e8c30783d1165d038e0fd8643021e0c348d0806b042e013409e4097855a07b404b80e3268e049c7528a32824f0ab42c580e3012e4d1c24481270b3a45341a3836f942e15f450f40e3855a07b404b80e30b1621240fd846d06de463c3d8877b22961d6c30f8643229a47b41a087a7090e132c266841d02f2474a236c4e30d620dbe2ce812681c7025c07186490965049e0fd8643235e238c2b185650bf61fd2071c2ad0b1607ec321830d08da0d0425a813100d6454417d88e31d7a426c2ce8183072a45340bd84c3239d025e04b934723520ab42c581ed01c64d1c04b8a67024e0dba04bc097055a162c0f680e3024212a43568bbf0c3e2ed44ce8873038239842b446ad812e0ab42c581ed01c6117c346852109c62efc972836e812f0ab42c581ed01c6025c093c45f0d1a060c29041218522330a04bc1270c3e0ab40fd858b03da038c254918f0f761ab41b7809709d6048449e4097855a162c0f680e3095207ec093836f231e1eec356861f09d604844a187dd0fbe025c48144eba74620c21b7c1fb08be1a3429084e30d6216744719159270205e45c44127855a162c0f680e309521e0c1ef85cb18fe45243dd86ad0c46328c44e894d030e035c1b7877f024e13ac2b44783855a162c63f82ad0b1607b407181fb0c4645243d8877b090e30848e741ed860e0a5479890eb279607b499c8ce683db010c18381fb0c864a6c0f6878303cd162e1b1858a90ff29042be8a5c891329242be8a8a81c7038c244934714b512260718489268e295a244c48901c64d1c533475b978215f45cf448983f6463c3d8877b2296187c19791a309d20d042ce88e30912159214ccc0f0afa328a071c0e325b1048606b8a9d030e048414c8c5e89130ee49c080f70911038e3ad80e3176a15f45cd4849974e15f45ee40e388da0d0418681fb253601bc0718901122e0cbc26e89128eb71d6c2368341061a01bc25a478385560bde1ae82f68eb71924256453b8e420a1a25ac1fb2796085c13d81b91835038e321810b05f604f4071909a88db0c340fd8b68855b0ab43c1857d08da15e424d8c0a88db1e0c2bc8309992a136c62542ad855a1e0c2bc9382855b11b418487830af20ab425a853b01ae15e48ce8b628a7714ec3c18579113114ee156830903f61e0c2bc857d09521414424887f124913ae0e181c104d6382a184c3090f0615e41568d4712910c263c183090af231ea25acdc719ad0c2625a830908db1e0c9a3857914c50c2615683090f05025e04b89de861315e45dd86230af245243d987b1232e0c245b189df08da32d2184c5791046208444c91490f66465c3d8862308da32d45b18097a2921ef436087b122961ecc8cb8623233a4a7c71483471a4a0c2406c80d5037a13c4338809708de17a2236c6431ca22d8c644846d061112d615684a90f0615f49c94309a53e14ec90b42ad8f0615bc2bc82ad19ee33ea156c649055a12d43c185790afa0ab460e864903f63044559830d17410ab63c18309055a15e418381fb18f62e8464a42ad86120ab43c1857917761e0c2bc8c95113248345b14309855a1e0c4af87830af20c242758cb486131e0c2bc93471132325463d8a63177645243d987bd16c6465c360929f231206e41a08ce8855b0c2432181fb061a0ab494d806f0eb51e0e64f857f27261e0c24d938a90ff41ac9914849883a1f1e2e285648f07327c2b987831862259432484df18c11e0e3c1938b186221fc3e38b4512a11f1e3e38783271630c443f81fb125224cc42482a506063e92499c62318322a9426c8b729253254c26b893290ff190c72847c78afe1e0c28284a927151e0e63a86230f8e190c2bf8c310c9207ec1838cb91b822acc49492e910fe2a9452282a503da1e0c66f8c128f07195483587829b830c1c32181fb253607b44a18a5d0c46224c5528b5e997315fc9c584a927251f1e3e38c74968b136465c47c78afe19243e38ab30afe2e942bf8b4499bf13b423682f705f60d0407b82a29833136445444878c8611ac307861326420bfc1dc80f7090d1f1e0fd864318624e2c25487c714ba2ed44498dbf1286328c0c391492402300c3dd829906821ab417f80f702411f1e0fd8643054a0c0c17d817f18310ab615687c696ef4a7c5bb8d249863327c6e08573271630c47428cdf0c92135c6304e858c7e3942618cdc12716327c2b98d091a8e15cc5ea8d591861370664f8643271637048e58e5189f64d0a6e0d38b1a8e2ed46518b5f1ab30d1c6014d47860e0d743a04b4598060d1c5a24c6389b6318a5d0c64309d21ac43c5859d06823c6a184c309174133de32484db18c133a68a487bb0d5a188c94d81fb031e0dbc13d821500b601b4092909b18bf03dc9c04c1b99d20daa60cc1fb0c860bdc962929b213601b43add3cb042e1d6c14b4c03a31e1ef4360914d0b9e0daa4e6cea108f507b615281ed139a031417d4bf386be35640c08fb4974707ec9184ba183f60d745b4c10b05e90c160ed8304959f)) (q (ReplayFast.packedGroup 6 0x1c341b18379231e1ef436087b10e56452c3d99197022e08ec23f85cb0f5e1f3e76f934b0892405495580af04da0a1c39092210f9e1fac3f491bc8f9f460c98489f68f5f0d8c386829317690de60218ae6852700140218649063a0a3c1498ad30b6a2b3c2bf8c628527165c798829306df1a3c41b837c86c7010c1b1836f0e1a30a42bf8d1313ca343c5898b87044642648bf8bdc86df010c3248363045615fc2be854d06de327c84c836486df0dbc1bc84b580861924115857d16be218c236437980861924115857d15cd0dbe0218649045615fc2be8379193d0d8e14c83630682010c386914d0b3a1efc8c787b30e7610841b7918f0f621cac3c584e3229a16743d9861f0c822b9c90a81e90ac6183c29184cb09691dc618e8043052a2b9c3fe918f03721ec490c82128e1b010c324857d04550d8e021864906c616d21fcc0430c9208aa1b1c3630a9a15f41fc887f008611fc573829b231e1ec439587b3232e010c4c8914d1a961c34146901508d90fe62be857f193e010c8c787b30e760fe41b7ca61141225ec366836e87f3010c573829b0d1e0a5430f919b089a36fa1b1c0430c9216d423f857d022e1534021918f0f661ec48cb873b0e560fe42b48991229a18b4386836306dd1c363fe92150536410c6f48d4b0e1a06ac984462d95522afc50487cf131115a618e856887f315fc2be80430c92308c58789e10d9a2e0a1b1c8631465074609c837a81e72e2c2bb8b46808703cc1d18042824f0cf47074109a39a05da021c1270c92010c25840e3935615dc4e1404381e60e8c02180f301c60c343b883f903be0744316863f0b2a3a6c424810906c60be21fcc0e301e6010c1fc862c8ee3192409384ac87f30c3431f90c70c220d8c9e640e381e60e8c079804307f207440ef852d0c7e18640718a5111110fe607980430c7e07ec6f985a90d96049c72292330cce11dc1fc8fc325091ab606480ec897b0124026817688ef14b46f9838d22d9049e093849b097a11dc316c925061112f67d180f288ef049c8c28042824f03cc09383a38d061fd2093c0f3024e192425b83a31885049e021861901e6194c29684770d9607ec2d491670d5a20fc3339233075e3f0c14b8126860b04fc19840f3860a18b425e80f300861dc42b987af06060a948c981dd0fe24d045db893b128a32ac7d88c768f5f244c52f47718c5a03cc4958042860b18b4079804312a61dc42b98a5f060a22523b8ca6311320c1618181dd060a265c3d780df11ed18b648a87710ae612f407989530c5a192c3d8914b194a32ac63b85a115e628541a08c91127615cc5528d59128a3edc5db459184460cc46e28590922b1dc42b98953195632942d084bd0ae622542bf8c0718ee28542548c908ee303cc4a985bf122a0ac425e8cb5195a3c2463d8a15192a4534358834109c61dc45dd834716c51dc608b83070e8203bc3b88ef4922b03cc4a98915194e22642bb84a91815259633388f292bf1a448aa495381e6244c021495186821d02499c1dd26d124ae48985bf14c632d46568f0906061e044e3823516c6088c87d4927851e46aa25ec4bd0afe15cc493804301e6244c24d8c06897b249c02180f31226329c310864b0f661ec43cb914b196a32b48b191bf081612f44008c88924f03cc0218913122a24962b98917a71a324248ac0f30611244e2e291f4907f077c0e880268d5b39148ed81df004d044617a81791b3d03ce02185950d5a03cc5ca845f1d3604443e2c68d260504462ca88f30c8648bc0fd820b0221178e19d8a0c81e7010c356868d01e6178c3e285c8905f3b8c2bb8c4681e7010c356864901b61f142ca89170d1a03cc39b42fb85ce1f0a079c04303be165441f81ff041a082c48982fb1c3a03cc48a813d0abe20ba17dc6110c0623dc088c11105f5244e0898912922f010c2ca86ad0f8a1a3498180430b2a13dc356864901b61f143798045107e03cc4cf915d20ca245c18684b2922f245409e8ab1105d2456324810b0965244e2ca899f0a3228dc1eb915d12291ab602186ad0b2a23cc011915712034bfc621488988f6310a424cd9311ee150a41fc303054a07748b08545059614bc594418b906a061c0c588b08d5b010c32480db124e038c021864901b615dc3568c90906f1a3c1a0837323ce4532417c82f0aee22523adc4e519fd0ab614a91d481c7192407184ac80870ab43ad868d0fea010a419d17901911fd631f83630a06151a3eec2910b2e0cf48d347cfa31e1ef436087b30e760d1c6b292991a4902361ed808d200118f649584df17f1010e31e8043055a1d6c22f868d188a135c64187bb89fa14823d3d1691285162e419888900fa20fa021c2ad0eb618f422f868d008615bc2c58cab16c246c4951458b808615bc2c58bb68f07311c4a2463d8c7a1e0c2bb8c048f07010c31e8c9a8eff2f542bb8ba48c7b15f4021863c8eb71d6c647875b008615bc648475ba4f2010c2b7938c8d5b137441b458b86ba0ab41838569852a03f2283ca7319b5130e19b8151091330ac045935688e711cc7d34487804a08c217bcfe701de4bfc0a8926683db199c54d410f8aca38142b14097a59e05da021c643055a07ec04b9167021e0c1c14a82132796010c84d82f6821f043c9a3887f055a025c0fd81ed0b7a4b9c6dc41ed83da043c236cb9d0afa2ed20f6c1ed090e11b404b810f231e) (q (ReplayFast.packedGroup 6 0x2e023c5c0f50a2715bc48b44b5808612d43c5856f1582144c555487f81ea426443f478b80861e2a43fc8e910fe0d4447248e980861bca472c9170ade2d7a470c0050952222607a89170ade4e2a43fc0432422463c8a687b10de6245c2ed872b216921de02189910ade2602430c00501ea455c22f88610b2a1f12430c0f50f0615bc3d3484980862c4c2b78b1a8f172c1c2b78b048c3f187c589466d852a219207ac6cb01e9176e91e8a5a81eb03d400280430cda12a424d8afb0f1623a42ed864b0f661ec439d872b0f5b2bc49e787ad139632c472b8b668f5b2b1c5e18b3d1f7621da3c5c00501ea19b422f849b0d1a12a43d685db00862bec32587bd0d821ecc8cb864906460d9411a878b21de21241b58521030241c48dd823d25bd21265f589a68f17010c9e745db800a03d433687ad000a117c34685db0d8b46c43c545db8086117c3dd88470d8a176a3ddc45f0d1a1eea416c2050bcd1bce91b8ae48b771dfc0ed81cf0b7519b602180f510923264621918f0f661ec439d914b10c219b43c584e302a24aec97d466d99321bcc336882d246e2a9c55e4861988611cc07a484981ea20be2618c42905b3b7c1bc47ad88be3d6c14a818315ad1dfe19d87f1059e03a487c46f3a5a24b548d18aa68b770cec96790f905910dbe19b836e81eb03d4002804301e6455c22f86cb22861b142bbc94112990de61bc899c87f311242dd437996561b345dc40f5a1320de491781b901e90de68d4804301e60de44a1918111a10de602180f309be26dc8c08c4481eb010c07980f50ffa238207ac4df0ffa292a079cad909be23c2071c6410f59001600280e310fe0014071857f0aee329a071c37901e6038c021864907f203d21bccee301e7038c079837907f316540ee90f3218e184483d4379800a1fd2182c3390b2e3f3c0ea8291227e099410a8213062e378a115c6230c4a2bd2079c577000a20bc4a240e3800a03cc43f80f301c608ac19e864911c60fe2115c0f301c620b41fc40f3800a15fc2bb8ca701c6001407985770afa20b464d40f3867a165c2bb857d19360a440ec8265010a1bca071c0f3000a21fc071830500861924079822b0c32165406d865312be26ac5a0886115950c1677180f381e615dc0028a5e81e715dc2bf80e3000a2124444862506f203cc4f48d170ad22f8419b830486f3222432483790efe036c71c87fd01a606e491690c70c06140c3fd90ec8eff15dc2be800513ba340c5bf85690efd238e74680da911315dc002804315d1038e071921e90ff301c2b98c0a90c330242b48b9c81c715dc00288610fea4ca42bb857f000a329c02180050c92036c340857715d21ff40dc80e3218e16548bb48618aee00144728849800a1fd42bb857f00862ba4653884901c700146528bb701c615a45b048498b2a476c14a8e390ffa34c40dc831d106f07f410947f58aee15f464d47eb8fd624dc26b89548fd7137c26c8c588f9f13ec3e747e99b8e2c8a182d19d0c96034c3d981710e760c123e7c17b186d1ebe0ee8ade8ee305dc6d681708e1b39747248f9707da3e72316d2ed1f120fac89044e793422f5c3668b32896b2afc5828b1310c248345544379852a0a66312864b0f621cac56b8341242a07a43fe91e10372034c10a91cd10e1001600285a90532010c25a8acb181226ac6058379173a0a049de8b4086f3001425a852d09ce495c0ee8e4514460c44027862d06f2487a316c4b51dc5139e25a8043159629049a684b5135629040218acb0536189460480052466139c5ce85691681139e520862d1dc512d600282990afe139c0ee8e4500862bb465689c7096a1dc43868bba8ee3288c18880e906f20c22273c2990afe010c5768cad09ce2eec4e3870d8ad22d8a273c2990afe298c0218aed0c4a0014273870d037245f2386ca6315da0a6c31292330c5b466c06987fb10e1139e14c84b58afe11b662d894886f31d048d5836384aa05ec9b1432f8e4e1cac8b94299800a396c021922f240607740dc829919021ff48e04299a45e16548ed8e5b00a211e49914005800a14142be857f193e1b2c002c0430c9200142da857d0fd1039e1a58ef6800b1c340738597000a010c1b18ae7053231d4236829106964d2c197859d0f9e323a1b1c7af0531039e38680e706f2153425a861e8527186c92e833b01ca2b7c30684e681cf426438680e700860a4c1b1861f97ba343c4f28b870ad3088c8bf43638086039c38682930a9a12d2149c62d1625039e002864909661c342b4834110fe1dc414c4005800a14142bf857d01ce327a12fc3331bd5039e00286810b7a4aa412f8c42800b0a4c1b1800501ce187c0ea870d185215fc68985970fd5187e02186490b6a1c341498363008615fc3fa8b0f03aa451c3d8872b00862c3c30f854d17060a7c1a8914d05be16740f488e318d2218c5ec47f581ce0a4c1b180050b2e07543f5c2911f9e09946f191f704291f3e34685e481cf0d8c00282930f9e075418b82cf058e039c87c87bf8b8a1efa3e7c363000a0a4c30d81d5062e3f3c92182c685270a6414983630086192438687cf0b6a1fa62bf8c9e8f9f0de48c787b3232e1ec4395889314ba1ebc236918313ee046480a47af8b2e3cc441b933485270a6408b8363047611fc02186490e1a0a4c1bc918f0f661ec43de919722961cac36087af0b6a15fc3e78bd88f5f) (ReplayFast.packedGroup 6 0x4cf2090c04300d21bca064c04301b215e45738069819203642bc80692715035619b831d0d4901a600284a900d2032431280d90ae615e4002864b0f62206c52e88931032327414d87fd1c7200e406a8121093631d2090c72b01f63584171819b04ea051c38485d10a5611bc2fa406980d2032406c8579271501a600284a901b2032403486250af200142ec864b0f621cac5da8893093631d47e28b5e81bf05449bc406980d20484064c0c9000a061406f85db0b52455c28986250c9638e43fe87b301a606e439d8e450cce05d409f81bb0533312464941bb8376136c4db8331169906ee4df833116b9032600281850b5214b40ee86b124ae39141d48667059a032496781f9046a06da071c6b103ba391433382cd0cb2144c296861901c607e423a418581b215cc48b80df800a12a400280d901be06140dd849b08fa144c2d487fd1c7206e406980391c8a199c0ba8179074e0de471c80d310e2095414c43a7800a48cc1d48043093616a4324836f037e0e9c2108323108e141c26b8811136e22142428c3e8a0f15cc4488c7301f60fdc2028f4288fb001406f81bb0936295c525884d09ae29640df8a670dc6286a0dfc63b26fd06ee00284a901be03642b9800514be329424d88950536207431287fd1c72192c01c87b30f621cac7488c7701aa03ec6b082e3033609d40a387090ba214ac23787aa81bf032400281dd0d620cec16680e120f62a7c6c981bb235a037c0df81f901c607841bcc62501b2010c32587b30f621cec39583790f5a0d2c60141e1953e0ea430c83a71a162a4c23e41bf81b201a4002849b0c4a192c3d8872b0ae631dc5db88951f8a24ea064c0050d6246b40ee80df0c3203642b987830a5a144c72286590cce0b34076914301960324063863b26a64ec443185768377074c3818d9303c103660df80050952036206fc1dd0d620c5c16582c701be259207acd130ade347a06cc1bf0a0e01a406c84731b99036603481bb193e15bc6568527113203d4410882300861fa463d80fb0cea298c14d91491c7223ec3fe8d4b0f62036406a846f037a1cac2e882e30e1209d40a3467580d231ec0dd889901ea141c8a487b10e561ef419d86750d8a2eea2ecc33b062246ac3a085bb051e007c045858382f605ca0ddc06903760c220dfc069061106ee002849b000a0f7c29c86f10a9a160c3c685a90bb2010c03487e915da32b444c8823104231ec53189c70ffa47840dd81bf01aa1704295846f11f51bc6002849b008601a43f486f100d2176428380430d221e2c576889918f61ef665a86e316c51e2e3c58337270e30aa3c5c3370ca6383c30c82610f1603c40638d9e8f17022c43845d98a0e00142ec878b093600123c5c04300d21fa4378c64b0f621cac5768899177631ec362cfc516c51ac630882a70552364c92b45d9944646b440780e90bb11a9e07d89f68d27031c07844bd897a1e4233ac3111bd518860bf837a8c3f33242b78ccc83cb079440145d9875243e20c2c185235115a649484df18a906160c285070ae61e0a0c2c185000a455c034804301e612a414d86250ffa192c0dc87b10e5615a4418923309360fdc49e80fb05c607a46f985650c7617122b4c625255a13aa1bcc379177d144e0ef88028a0f01a423644d98fb2137c26c8c40874f1004919401980321a4c1d344e780862c3c2b78b1686df140c97b418580d204863d3857908d903d60218aed0af22b9a034c0f50242214c034836f0c3e0cf42cb8043052207543c58fcf0bda179c33a821d0d021674908864b0f661ef439d87970d8215a442481850ade4a2c68d4185970e44f45ee4121800a01a41b780f500860a440ea8fcf227e101c10a4069808603d403488530d960d941b7861b0c3e0cf42cb8005052204840ea91b70f163f3c2f3826523ee490c11c82cd0042059c0c2840387a24d7a0c2c59d022a061427186b119310ff6817850680d30dbc07a861f067a00142cb829103aa3f3c27391f707fa159403485d90de10dbe07a861f067a0014021864906de0a442cb85a903b23bb48308861227e214c201821486df03d4289920506de17241b0933486df144c00280f50c3e165c09086cb05223cc41b78c988a2703d43248043000a165c30f833d05221b1443081b90242176c021851310ee1a9c3de864b0c4a18845854877a53e37745544861a6da44fc12e46c58c3e1b1423988608d8b010c07a86cb15f6192400285970522187c19e86c503720484430815102e2034c32587b3232e0ae42ed4861800a03d40908c428f170cf404289188d8b47e49b6461f800a03d409091568ad321dc8a644e7a3f2085225ac67b0b0508ae4c0899a81eb12d400280f50d02117c55d40f581ea1654273915681eb12d407a80051112117c24d86c5008608ac2b4864b0f661cec30f8b5e8ad3010c2b785688d8b140c7ad456996c232945748bb70ad2270a30fcae7193a270472b8bb48457188411544b5896a165407a80050c3e117c3e2467583ba43ca30fc4b510c21654273c00511e6008c48044b581ea12d4430800509ce19d442480430c3e15bc4f68d1b17ca15a45c746758d1a117c7ad8295089a19d42f344e7993212d643084b5000a117c273868d01ea21dc36244e79eb60a5427192e515ad12d6470804301ea484443f8877096a463c8a687b30f621cec395878b09ce326c2a885af241e)))) (q (q (ReplayFast.packedGroup 6 0x3b60769157094e23a243fd10121b2443c008910a901f32dc6598af915e632ba394c72902291e3e2df88ec81eb03d449a459f919221bc466884516d6233a1fec3fd19c6135467c40ed897a03b22c5c3e707c644b226cc8b910fd11be59080fb19a903b60768b7903aa1e3c00f846f1e82455c474849d0d121ff41ec8ee308ca0ea224cd143279e0d2c07942cf852e2192076d15701da0b3c16481dd0c0e126434491910ffa11b224cc0ed05920aa416781cf03b6009c308861303ba455c2598499075a136224cc2c90c0e184c5588c2f09f220041ca849889b305e424a8e070b3d03b647487b5101e23a48ab86890ffa12749a787b5019613648c88607058e076c92d80ed00460f64771836503a23ea447d88b50b1622841df900a91f715c444a44d99dc623a48ab86890ffa455c23284d891e7418c476c911222523a60029144917315fc2be88b88f070f6c2cf44d987521d14290433386ca15646a088308623001452741d1845615c44c84109a162174c85e40cb81960424254809e837734542d08d0c81eb03d42b985791a110426065809f00de06ec8ab40cb86220ccc48283330622042430d80cb14462de4164860d0d2249b2065c8e903aa0c44084861b019646ac106822903a111b63d3846d0ada1e0a065c8e903b6042407680cb018e0ccc18884d90d22060c1bd48e991da05ec0c183110c360424634860d11d223ca47bc3fb0a4123ce30984d891db0c44199924d0211136626684d891d346ac14781d18e8207444af48e1a4f22382468c17f03061262430c467081120be14f877f844616bc2704109821207544179156879b319467041d182f6367a084c3111b02181c6bb84b1013e07441888d810212186c19982cf0c1a181c30882a713f6184c1e68405073e11cc21141d186220ccc1678109013e01b43c741098622086c18893370666027c1678d8122ae1dfc0748861051e181c6bb8613079e12c4084849902fa3b62084c1791db1027e084809f03a20ccc188849f097b339c0388041059d04261889157013e0ccc25e80e5236e042225ec5bb003e01c404fc8d106220ccc47491ab097a183416381ff2456027a25ec8d103a223a4188874123561a44199861b097a0c52474c8d10622074447480e5021a04f2474c31103a212dc31b8d7691cb313c83848e1960a2dec67a89db1ae633e2468d09922ae0744348888988ca140429048619b021e4610b82a703f912f62ef85011eb50d8e73d84608637474498443139c6a38941f28fd300060c4c0ad9020862740c41f2903283a30ccc189831103a20c6c43041d186220c4c0e884ad2356083484e84b2862b060c985431383a2222418a831306c646ac19982cf097a21c21b1c1d101d2222418983150e8246ac19983630f22160a1b1c3150e8246ac3f8860d06c635b2189c1d111121a2c18984ae91130744256869109660c4e072831287d30fa47b6487f919a15ec45d48778c0a0e7a431c8630aa2154c8924863a1ba153c872481d90c63dc42a78f7487d343741f490e083a342640e8431386260ccc40e837a90c715447b448619aee181c67382c686370c4c1998d77026e181c18d41d183a2251a429c023003e03b2424c1fd042d074600281d09057166c73d41d186ce074240ec17f0279065e0548196900715d42bd8c9a8e37200c1f983ed1f05167e211839e8753388440e8e3f1f11097e308839e83a30744259928f0b3e097c38d83151c220ea42df8c2720fa21ec565881981f62ffa2cfc25f0e360c5470883a9251e1ed42cf857b24e1167e2df859f1dfa41f238dc25f1c2231ec65a8899062a0ea457680fb251e167e2df8f0920f9097e18a825e83a30744255914489bb088c4e444559056252a0e8ca4f06262ab440c85bf0e3620642df84dd062607444a484690b3e44a48938455124613a4497459f8b3e492226ed28f103216fc26e871b9a021a2c1898117066635dc3038d05059204dc1c090b91f1a279c05490070e36065a40ece1307c23e0a0e8c68b06260ccc0c181d1257e0b2240cc3130ad5203e02783b1004603b2401cf8907e24462237c46f059d1ff631a831909a51fa68d988d08f7b1414524463f8c7e1ef23ecc3511de51ef634085468f730cec8ab47b189b62d323d6ca4311b91e2e9898bb28e5f19547fb47099cc221ca381c11515611bc61b293168dc716642a286110d611b860fe92528d8b16548b046b1a0f643ca2f1c61b0bc51a9638181e2890b196c24243318c0e0cc233ac68b11d9192e01192fe8c4b01d46d345d98cb600fc02081768ba3014c5e64591814a1cba295c6310dc1144e13d8d448a0f02bc9f844858cc2266223ed34f14ed11be027878e87534d3c08a82a913190e9e1cf86050acd0de60fc81b68663184c3e7935083cb17149e141e1874222120dfc1f90b8a30520ddc0e501a906161408d24828f0d447dd412181f6424c6b040d998f203ec44b40c9a7761022034d2c915e5001606c857300d2010c57480d900d2032400281210086051c24d85a915c22bac5018ad9130a452426b87b30f622b8c39d8797229606fc57885a11c62138c2c88aa0828f010c03480d90ae62ba4021800501b201a4064812103ca4dd429681dd0d62038c92b8e45235a03cc1d48667059a4b3c07081f903c206dc57d8af1043a192c3d987b90f2e1aac5758ad9130a2adc2d0896b0502) (ReplayFast.packedGroup 6 0xcec6cc8176837f0eb403783170632032c0df83650b6a001483188b9052613620dfc2c500de0c5c18c80cb0c360aec074800506ca418c1bb8d35096606fc23a431197b62c44165c34b1a290b1603782bd863223a2149d0471f1e047c85d41bb837634420edc46f1199074658e80fb19a5039646488cd0b42233a037c06f052612ac1cc406f88da0b1403781dd218e1844165406f88da153c03783390676074404782c5073e032c16980e50942464408a84050c0a2ac42cf81cf2666379c19940e583a211b42a782c5073e032c03783650676186c24c8311080a167c24d81db057a191c0724311862201ba2cfc7910595153e0e8839f25f20eb491281dd10910746037833b073e11b40e886670cc2455c22f930283a311b436282c5073e01bc19c833b019607448c886370c0e0b2c1ed849919ce0d9492d84bd124221ec47281791a8112f625e8f8f07d644aa25ec3f107c63e421c9c7f511710746065806f073e0cec2da81d106ca44241c985b4858b0e7c0378667058a167c2a784bd23b61b8225ec06f067612f42cfc06f058a0e7c23680cb06720cec32d86670c3634e4149854f094e2e548ac845f109246d4103859d00da126c1ff86470d5a374424c8365228a443c8a693611ffe31aa2a7c06f067634e4162839f1b322122188c33b062112f60278853076911b6037846d07320cec253915688e700144fc80051a4e2e645f88e57164911b60378473073e0cec0ee846c88e70e64037866108e64afc165447385260e64239806f073e0a4c1cc833b095634e44244473808212ac0384451809e2ad21cfc29308a20e66037833b11d10e4e45c857d0f4d0b3e5c2822313c50a4e3dc806e81db0e645ab40e588be0ddc9378713081101be072806f05261eec07642c988f21332076c0ed0c3601bc07280cb06ca0e4c0ea829308be11cc98b8a0c852701bc076861b01ca0e4c0ee81d5052612f439481db01960d942a784b32322022c30286010c0e180c1d68a0d059221642cf83db0b760e7c0b984c91e0e175c8a78fa910f60b3c47d88b5116e16bc45e459f80de03b4072839303ba0a4c25e854f0966464430186050b3e16ea2a7c06f01da039414984bd08a212ca25ec06f0936032c037849d072607742da800520c60d941d688b922110e4e076806f0c36039414982c70c1a181c5069191072612cc22f861b0c1a3934239cf0702fa367a1c9c0ed01ca0b1c3039191000a11cc8e140e581da16ec065800500de0394253906306ca0e4c3c740e580de186c2a787b50d1212f437480e516f2166a072c0ed072601bc2a784bd0c361a2437487b5004a039449e81d50b3512f62a7806f095601bc2a787b501960d9425e8705161a21641bb92b88e0b01bc2a786110c2612743da83930b3f0eb43c1454f872616fc065800506ca23ca26ec68909a50e4e07685bb01da153c1c98b3700de114426e80cb0a9e2c3407687f1052e0e4c0378451166e0b249a08729000a418c36c83650a1e167c101914f10fd1bee464886f1176233c61d88448b3f17147d4859e8a9f03b42a791b70aaf03943b8454f81da16ec1c9806f08a2079426ec3cf0965124600291c288a31a243fe439381da1efc2dd406f81da16ec037893701960d941c9892f232218d48898c99122e16bc14c4399975a2b744dc8e5718d90e4e0658858859f44d41f58f9484bf2e4c5cc41cb995e13745b2417592463c24788406f804a01bc0ba81cb04be0094037838d0732495c065893706ca08dc47081750c99097e0ea83ff1091072e0ba806f07320e3492b80cb03960d9490f825f1006327a12fc4610af615c46338eb119f6114489641cb8196155a0bac06f01da24dc1e783d3095a0f4c1e78399003e18d42b184af236e039484e817504061242037c025039601bc12f82cf03aa1b82167c023004a072c0378d9304be032c77f82ce84bf01bc1c98005126e3c9c64b406f81da01bc12f87f101962c3449b854f03ba009411b836511c21936184858b8ada245a2a7c53310ee15820e5c0ed0a9e1ed40e5454f875a01bc49b80ed0196097c3f881dd0a9e162a2abc1d10289153e2998f271275097e309825e83971ebc25b406f819600141c18023004a24dc1b282b1073a0e3c49787b51e4e250c1ef84a110c201bc08a84070a9e08ec0ea864d03fa1bec88985570e0a071e0e3800703951c1637f870523be1a6c5c885870b9a44ca37dc8370aae14f489586fb21cd20de898853d21a519364c8822b0ada0c222a7c38f125e250c43091cd0f6a166c076861b18861954374864d0736153c15f81768a9f032c1b2892f0f6a009411b838f126e0e74793894309422184037840710b247341ef8949106e44c48959009225a43f486685cd0a9e09044f4494986ca23864708c9e906f0094011811506ca20dc1c182070a7a434c2abd0c5219e3c4c2ab4943926e0e744978f270f6a0e3c065858a927b12f4424458b88c20d9490f81d10b1644ac1f691329277158432084ac926f171449791910c6a172249acb7d17a60d0c58443a78a660e9a492c92516dd24be0028c969257007c012847b084524a62228590924b2ae41a892d51659248e65a8efd1961246665985a1196d22e645c8ca081db03b48ab84ab11d124565c28d1117b634549618d0692034e146594859a79e216496848ed800a24446908be31fa22c6245cc3a11899)) (q (ReplayFast.packedGroup 6 0x30848e141dd812e098c0df806f11ea001419d93691266186c3c081cf01d2470c2cd86e90a36079207cc4b3238603e464b4097a4e606fc04b8b0d000a097c64b4097a4e624bc30d82630676098434181bf000a025c15881dd0b360aec38784ff0bae148215dc4b308be2a4c8e142b1800a06fc131833b04be0b1a153c63909b9098e1588263037e23a403791570956129c1534263837e098a158c8e9093a455a154c8b918190a9e31c84d30d1212ba149c2cf1a19098e2b588e8837f0c6406fc005192e0af4181806d01be06fa12fc331238507960a882c883b737e470041d580063c5c08d8fc083a338d41f58e24838f00740fe41bf863212420ddc17b02fa151a0dbc50925f506162ad902b1eb2046c82a40f99b6214dc40040f59f321022076c4b11f321f12070c1810999032e0bd81830999025e19d8556811f2c3c2b98b0a80db023c04b806d278e0384182408f819601bc18c806d012e07740029063218e1844291859523b64f1c9168365062e08dc076808f01f203d44fc897125de31c403e8ff481eb226c0c280f511f22c7458c818725d503d60db829f01ea25b43bf8968836f263c07a88d6830b2abc485825f183d03e60029063134a2f8c5f48ac517e220bc59d40ed83ba1ac204bc0cb012e01bc18c800520c5025e0f280cb06ca01b40378319000a025c2cb872f01f2115204bc00503ca032c03783170632025c5cc88cf1a2a2c944fc92ef08e6349c638873d0e7e1b743518fbb11a6357466c840b100233ca04bc06f000a025c18c8aee812f01b403780cb06ca07941628319000a0cec0768317030a0a7c04b81b709c613e46a780fb18f906de783845f096616d41d688051baa07cc25e902302ed0616037800506322d9207cc61b06761a342f186e9262d03d60c3836d0e9a1cec0e5908e81db01bc18b831901cf001444d40e584f6479a071c0051779030e49a8aa7166101b603783170632032c03681dd000a030c69188cd17da2c84694862b172e038c4888fd11bf61f243e881870e761b044b786cd0676407c4fa40e3972e2c84315852d0b5227d4366873d0d6e1b743e88fc5241e4b3407c8cd48187032c036806f0632039c07180e101860742070c1dd067216643528f4d03a60eac04482628187001483180e11392030c1408dfd1de5038e065800500de0c6403680e720c616a40e880e101c6039457c89c91e164b32073c0cb00de0c6403681dd058a039c37181d081cf032c03681dd00de0c6407382c50dc6001483180e101863bcc3e886c106d60a042ba89b281cf01b4065806f0632001483185a903a203840728caf13920a041b5874d0ea21d2c39d86ab229603b42ea924708a62b52072c5a1195d03860028be9158a0a4c2d0862b163d030e0028b1911da27ac1a58f0a80db032c037831900da001448890630186348c68e8d1117da2c846948b970a52475c3138ceb1dee1f2439d86c9260a11ac26084d119dd030e037831900da03d403680cb000a01bc18c891106ca418c2df831701c20754869823b05620394061856d000a24444618b19171a23b43158dfb0f921f2c0c7873b0dba33f49828fc5027e333c70391c2818700148318911122a34346839045170a22ec58881c70f9214a48eb8dfb0dfe1cec3648187065a050426080c30295039618c80cb01c903860029063122206ec0e880e501c206144f58d1904462c6468c862b01cd06162b68b8c81cb2f8c2b68bda81c33bcc3e886c10ada2e144f1818517b5025e0378319238501b60378319000a32dc0df82c500da03843038611054e0aa44528339079e009c042809681c30384037831915f2032c162806d03aa0ce40f28123000a418c16680e501d234d42488caf03b60de423c8c208247001465040e5819606fc0378319058a01b40ea8339059a34d40f2800520c603841e792cf03f206dc10e8123184203920f2c06f063224ba0edc21d23ee4a5477b41238c1e18148fb83248213084441440e5879a2be46578ef70b4232ca070c06d067207540df864107a223ac08482cd01c20392084c3d103c903960df806d03aa0f4403787c7040a089c7cf406d819600140378319062e01b41b290630246076c0728319062e083c1bb82c10c3612c44158108852700145f48ac5134a1b3459d41098582082c10782c3000a0c640b88179021232ca0edc06f00da08040df83d10f8d048e065806f063206fc091800520c6203c3e4873b195e27245b28aef1cae2ef2091c00500de0c64188406d819601bc18c81bb000a06fc18b836520c60b1403681f9040a082409180e5057612c419d82cd055204541bb861b105607941fb82930a7a04240ed906685770014831836506ee0cec0ab861b269e12c42e2850f10560aec65985d30b9a441a091c33b07a203840f282cc81c31efc967406d819601bc18c81d1058a0cec0029063037606fc18b806d059a0a5c06980e901c234d410a840300b610141ff80e515f215942ce82350ce206dc09192cf08160e9a0e8c00513f22e646948bf1164a4bbc9e441238f921f2c3cb86db2566074409140e581ca1bec57c88ce8623126c527406d81963af41e7829721f201b410a41bb800a06ec1888d1113c62c4468a8bdb1e163f42084c109073204242e9855a873337e47c9433382c639f215dd0d11f26420c60b90bc837f01bc18c81ad00de0c5c0df8de3058a) (q (ReplayFast.packedGroup 6 0x1b432a861705324e2c18486f30bb63264293862b05361684157861508f611ac04287ab0dca096c3d187c90f3209ec2ea92470cde4acc288842b17550abe307853325f906be0d782af039b073462e42af8c6a185c1828151178906be03681af0c960aba0d7c6110c6a06bc192430588f60cf4042817d02e5042e326938a81970c2406591572716192c2cc85a91e9a476c48b8d930aea487a065c30f22ae192c0658f77062e162a065c30f00da455c19e8151019630ac934810b08f10c0e2938ef70be21382174c0df22ae3ef432a8c42857b18d432084b283e321ec49080d71481076e98b8668836318ac1e64081870e10bc61686bf010104ae2318e4d08c90346307861101a103de07b83b6810f0614095808681ef10049164087810e001403680f7148e48248cf8a9501b601b48ee40f7836203dc03681c50ae229720e2c06d148106c6100806d038a48b40d841c5861e48940fe41b194be298c2ba8a40810f194c043861903620714187863303fa007401081af0f860af20e2c1b100da08040438005148e482454a90c70a6207f41d181c4836304ac0c2c00500da2992095c06d094e176a043c66b000a021c036812b030a0c8418781b1141228cc542884f150e15d43de84a7094229f45358731143d06c60d887bd094e12840ed856d10aa283c51c8a8114de1cc451241db941628d44288a7f14da1cc451041b18af615c4546418586062a22095c00500da1a04095916f05d2294c0e2806d11b2135c53c412b800a021c09581fd036206143298617093a18cc8d2937b24f906c609581fd00da06c419088df0ca6008400e80f11f7a022c18041b180da00140e2412b80da001409581b11dca07120d8c12b00da00140d881c594a6136c54141b18ca6185c31981fd234a122c284927c825700140438209030a04ac772418580da2a2419184a9060904ae25387450a3207dc28240f780da297a043c005060e0c7c18e82050412080403681b103b625f45088857227e0d9c09580f7030a047478c8047236a021c22686851532289c1a885bf08d906164be913f038a428485590b104823f748da8167030a42320e2c97d142244fc0e2909f215e090c7ed91b5089a1a140f88a98838b25f411f823d1fb2428c8da8167211606161938a2681ef03dc0c2846f023a046c81281c5205111be07b8185198a04647ab823d1ea504ae4be8a11025611bc0fe897d151e18bc0f4801d144e0a7c17187330f2e021c54a8c2514c1021e347844d010d11be508913f1ad605e40b788e7144e35041a88a990d0a07f4010936f022904ae4be913f08de35ac0bc81fd003a4d5c095446fa36a2b5c2ed41f186a2289a0edc31f00da0c1c89f820103e23ebc0ed41b1863e01b4183913f040207f40d8897d03a607c40edc30308dd06c611d830703fa05fc00e913f040a08040d8808b1ad506c618e830703fa00840bf81b1003a0c7c0368857151e0814104820108e60af48638a950aea291c07881850802174c0ed8f6488e701b418f831d10ae0c1c50880fb14e20d04547862f03d211bc181847305be1abc3e88e2d00da4252239c06d000a284414f8a2688df0c7c0368005151111b67ca8455800a2442227c0051641108626384f2882f48ac02e440b86a21382201c2230d3e09f21fcc31f1e610f3e2ea842b0b190f363668351163d01a6315806905bd069605b80fe8347180c30881a503450eae02c8079087e48fa0c5c17702e6031c4b14189822e20d40c5818917a10e9e7c38f8b098e3d421cfc59523b648b4022932484b3070412c439b86ca026a1ccd2dd07a90e4620b848306fd09660368a108093012469e920b04b2147216cc43708521a62059c0b305b246f21bbd20723be120c222885d1d1103e632983650136102c1bb80f9089d0e062ee867286f30e6c21042f58086384418382f50ea90c46302831086bf008400d81e686bb437422290e28673060c96543358d1245ba198c29506be03f2196cbf31225033e31c84d30cbe367472286570a5a185c0fd8df3019e0e3441f43198c864a5a18bc63903f61a7419241ed8b9207b218ac65f0cce0e0217ac691228a0cdc1ae837a81c307ec17a817901c218e4188c613252d0bd60fd82f51d6a032a182d199148d0c0e54a856d151d07de1d6870c821707dc0858eb4809b01340f342f987422ea2164d1970e760b22166c28f05990bce3008f04859f031493442cd866e0c741c042c984fa3ee493d40df81be26fa163c17d26150b160bd81be811f010c04741e183c221ea161c36113dd0b063418aba857b00747d941218c62048215dc27907f1062e1b3818a8563197c18a426382ae0cd212fc1570c89079619b86e883bb046c82e41cf852a03a20dfc3370911044614782f281f324940a283bf045503d6626807d80fa2722076d27d234903a62ca8b9481bf136c4db406f85020612036c06f01be0c643fe86350cfe1e9403640df925e037c037934500de01b4002863b1fd64de48e14097a5f20852037c1bf012e01bc1528263067623d407480ed0f0218e4045858305f205e40b940ed837e025c037826306764da40e789331b560a94002861b01f203b424d8c9681db001464b82630c36001404b81bf00de1e04152833b126636ac47a9369039e03e407481dd03ca03b432c91c301ea080c23c80cb022103d607a926f0c0a30820f2c5eb0722) (ReplayFast.packedGroup 6 0xf9401880650d661ae493b91df06ee19dc3c49069032e11fc096934f02fe1f4c1d190d9247e0d34441404781960064254804e806f0064065850f002602cc42183590d3100d609b804e8033032c287801302ae05247f7804702ce429c84b8075006a436c02490e10162064c37c927710863db41b48037008243748348059070a10e405e8018809300d486d90a70196055c2878013229e3db4054812a806b05247f790a702da011c0ab80cb029a0a6401a850f002639b473780a903261be433b92770092430c9bb90d702d3095473d40498ff639b47378251049e012486b90d506ba47f20a6c14d006b00d47b6414da14e032c287801302ae438405881930df249dc92c83f321c1052606581570a1e052486d814d1eda429c0b481b307be1d741f441b38142004c3bc8fcc82d306cc84b81690292436c0658e6f0802147c1d68d7108c90a661fa9355093a3f5447184648367429c0a68f6d0292436c03d80cb0a1e004c09f8f6702e61be4330833b24ee48847e683df0366032c00985191e5e2ca4871812d071a41a486e80bd1d1106ce2908ecb07d106a625c915e829b052401a90da8293052405380a121c2453c7b6414982ae032c2878149229e0da45e790e121ba0f7c21c81e28293055c28780131eda429c095c1930df249dc94141299f9a02843cf40eb8062015400980a903224a0c35981410d9e060c86c834502fa052484b4041818a0104094814c819f3db40098724803302c40f180191fdd02ce21982271fdd00f614d832f230500d609b8034806f0f841f790dd06d23db2013c887113d004e853811700263db40139069023240e41b480350082453c86e90db21c20e141f0806d01621a4c84b803d1fde056c01b403d804e41a408b81192072004c7b68041006a436c8a790e106d243741c283e100da1a4c84b80bd00ea10e402a80198116006486b82130ba602cc12793908033083467690c321aa00f429e819d003100de2198036804f05e40098f6d022e009c0c0801b819e006c03883ff21ba101c870843901620f7c01a90db212e40e40ac90e30a2a078c070cfef1e52069a067c03521b6425c81c80b902b201d40c090e3019e0f7c20383ff21c243741ae80b10a2a01640f18fef007e038408a82f502fe0c4486c8e970fe6435c86a820d04964eb48618a9f052e4bec29e863f1e0e0ff2070c3530195033e0c090e3207200d486d803b212e05646738de300e23fbc00f80a30102437c861818121b614f406781150622109a067c03b08fe125486e835d070a0f8c6458788806b1014022936b041a4ac2013c0131eda045c062806d12c5004e08b805b023e3cac81c80c5019e438c0138013092a1edc0bc8319212e1d1c00b83db21b6437c1fd84c7209a4382009c05b019e047c81c8f2b022e00d4009804f80da03ba009c06d02fe055c84b90e3018a02a498e90db0062004c08a92d725f63f9c9318fef0102107c86f401380b6362c86d90d9212e0d7486e80531cda39bc23f848d092e04ac7f781b5002500d602d81791e55009e02d80cf21c6047c81c8f2b018a02a408b86130c0e009c7f7802b01c20b4417882ab054a436498e90db01d600d486e835d009e050e0bc9096809f02a40ad813f21b2438c029804f047243541388142806b03147368e6f02f2425c0ad808121be0e540d490c3047200d486a40eb818a4c7486d802b00b60f7c6c58495083a0f540bc90df01d6425c0ab808081c3009c7f7805b019e047c81c8f2b018a02a408b817f02f24d3c3db909708fe43741ae815b01c2013a0a6c06d01e1013e84b90d90256436c02780f1057e430c01a923921a904ae1c28b530785009e02d80cf023e40e479580c50152014c08b804702fe05e484b814d269e1edc044835d21ba11fc03a90d9008e055c00981b3004e0e0c09583c3247648fc1358cf121ad04ae7368e6f07be0fa46c5812b0ff5004e86e807521aa09c43f993ef0e220054009923b0e321bb41e1823b0ff6362a0a6c047018a0a620a1c32700ea050c1938075029a0d6c4ec933a85330a9407841e3886627c43b141df9d52425a0dbc24f0db104460b1879b2239042e098906881ef2ad486f40e19b1601b498e40cf83023caa065c0cf0de601b42ed80cb01ee4e2c8b287270d2a04443c580e1019503de49780cb02221e2c06786f30216078c140830904f61a1c0db90c7245a03dc297839f075d06de8ab8c43019604443c580cf0de6042c0f182810612165413d86870bca16748ed806d0bb606e40ef886708f206dc64c410b82221e2c1a1810a83c704443c580cf0de6032c1b5874d0e76038614c8e570215033e088878b0196010c64b9175061e0c242b58281193203849c580cf122e169c31391ef068e042a070c043192e45d41848c430ada038448b41d7844607362d0832b09c21adc2f787d115e504466219157019608ec26140dfa51e0fe433a85bf0221032e06580df22ae310c32a892f1f7a0c2419b868b1c1e4e2c947858a819724bc06580de835f0b243e440e1861e0382065cc4305d2032a085c7b116b9032e18480cb22ae192c0d7921f03c6042a0d7c0cb0aea245a065c06d22ae032c6fb864b22ae0cf40a89268819718d406591f70a6a0c92065c0cb00da455c0d781cd0c264edc97e41cda2ae032c0d792c10c6a185c0e682af03ae2732157c1cd22ae032c0d785a90c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x437c01590dd087e0e2401b804721b6054c075877302960f1402c807921c202c422c92870b9615342d585c321c9054e86d801521be00ac86e843f003240e4009850f0a3243840588429006a115c7b687730eee499433b8e731fde053e96381a68297011c01b801521be00ac86e8389087e1d8491d877501d6143c28c90e1016210a422b40eb803240e401d801521be03ac23190e081d719443b684291d3a0e9425c85390a0a1432023c02b21ba005486f8019008e40e201bc0eb006d011e23f8493265a011c83440eb87be005486f802b21ba10fc02c8079003240e40098401080a43847b680b1005a019406786b30dde481c0c190d90a0e4fbc0be8181212e41a405c8159045e064439c80fe806f0f7c00a90df0056437421f8079003240e486d8037080e3db40be8181212e41a40ac80ea806f00ac86d90dd081200dc09bc17d212d00de00a90df21c202c400c903900760e2421f805900f2004c05c815900663fbc09b8b51006e435c861818303ea43643ab87f30b8243540cc8149849608ca09bc15901621ddc33b8517032500de00a90df16a2083486b402b802a437c03c80192072004c76590db00760e1c01590e1016210dc214803707be0ffc7b688431c321acc35e853d02821a5c861817d16a2425c86b8249017208bc8dc85d1044a435201bc02b091e00dc24783d5072e005409b856b2632143209bc48f095900ae247851907f611a43a2812d0959005609b80151fde429c00c903902c600ac0194137a14e00547f780192072058c01980a300260fec0f7847f092a41a496d8110808f45ac88e4015802a3db48e681a7026e00640be87ec802b052487090a70a2e004c0a490e1002a436c42186b90cee04dc85380b1008d04de853814921c202c400c90390026438c28a8165002a436c00986f90dea49dc09b88431eda052c86e83ff0839052e37a81370296004c00a90db0df249dc4218f6d2476438c8538019079202f402783770037006c834414b802a436c1ef83e1083a43720a4d0a71baa00aa09bc47f002a436c8ef92070792052486e4015803240e40a78fef002a00cc0b190a6802b053c7f78015029604da0a7c38f00960ed43fd81d3029e012c044915f02a600643f6414d82ae16b2094c019207205e40ef90a681ef4e940324033a1c2029c00c90390066004c07b8f6d0252437c5ef8cdc825303dc7b6814d21c2006481c8033002600540a583e9025103de0a690e1003240e40098045080a429c07b842d0a2e1e1a0a6d0e1003240e4019801321b61d8c36186d101ba006481c80b70172050c8344129886a04a20a5c3f70839052600c9039002611fc24a930920d1012609590a6802b0e3c23f801300920f7c1fb8405080243747b690e11f9a10e435991df078600540a490690926438c0a590a68093375402490e1026f00ac8534049826e01247b64137a1ba006481c847f002637bc4ec8137212e06a46f0414b803240e40b18515036504de23f838f21ba04dc0538013003240e4019806508721acc8ef83c3002a02cc0a4c0131bde06ac9ad8e89212e003c8714049871e012209bc38f08960f7c02483e8825b1a1c6bd410ba0d201cc00c90390026020486d842f0f0e143c2038462810311fc834935521ba4c9c92a4073803240e488e86df24ca10c4739402ba1ba39b4737807300563db4203932708ca118c87180811fde00fc0458e4d034d00ae03990dd003240e4009805b0152038435986b923be19dc015815702c63fbc98a85ad0992362c8718377016500ae009812d21b604ac233901b21ca177486b810b005504ae009812a825b004c20092e08257143c0c940e18032246c81c4073a1ba006481c8013212e02e40ac80731eda00b405480e10df21bdc93b91e900ca052c0d48d8a81c343740398f6d0152006481c909702b2004c0c9850f08c60f7c26a8ea880e7425c00c8407264e118c871807301c1042e0578cbc8103143c85380192072004c051816303261be49108179010101ce00c9039006601cc22280590a1e004c05c815f214e028c7b387850ea61bdc11d91e9029608bc25c821f083e121c86a40bd890602ce0bc9068810341a405b8e88809f120c0854049808a0eba01bc8c1006d011e00c90390026012201bc50f21c2006481c801321b600dc7b68843015a1ae433b80470876438c024c17d214e425c0ac8192808f004c8708f6d10861af434b850f07de1a6422e843321ae1e4c7f74037a1b6143c87080192072004c1ff841d07aa437c00f8079086e10a403890a7026202c43c390691fde01540d3815703261d4c16086f70dfa1db434b841b08b616942e585c521c900d6421835905b100ae0bd90d88033012402380190eba436a00cc0cb003200d47b680b31fde00ac0508013006e438428c90a721c6013c86f8441070e10bc0409097025602f43b7412b818e437c00c84190972055205ed2770f2902060ad8080809f032c02480470032107424f804e806f011c0248019006a3db401b843b086e438c9be90de816700641134049803200d47b690dd008e012487083e9087200dc86d80ad0032032c28780130b5a2ca47f7838f1f9a437c35e842d0b45012602390dd0196006401a8f6d0a32438c02490db016604b424f906909060fac5ff40b380323c52024c0cb214e14648718019006a3db4054835d008e437402c850f0026) (ReplayFast.packedGroup 6 0x35c9e08ffb0166403a06bc3eb07e244da068c5950d1a124427b8e5b0a86180c269820b0e6d033e07781f100064f0479b40bd8b2a12442a186031b464abc2ca868d092213dc72d85430c06134c10585e50b923f5c34684910b2a13dc2a1860309a601b405e916f041617942ce8523037202640498ee5068205ec06880d3019e035c4258839111a100c43440d7893a035c06d89b708062d3206dca01145a25d4526802b1431033e24e80cf01ae104c06d8a3112f22874503802b14d1036e4de840316b5035e24e8a6115d60ae414d87270e56358463c40cf9122104c44b40bd8b2a13dc2a1852f107d02ce806822d1fe102c60498f068133001425591c2811b4c3c2a24045812a165430c808d0a8a48b430486110c0601143e1408d81320834101820f03b212ac8e6885b093e04c4049859523b608cc21180950b96143c009808d02ae036c365800519520f6c2a98301216e440c391910a811b361405880b3000a0232059d0ad1fe6058c81d408d84de067c07a8ff91fbe40148018fc9015e110462984830d8e153404640b1800a25b44ab893911ae104c80190f5047e441204cc09501261a34673922d025e148204ad34901271654036809322b203a40e7827b0a06172491784a7037207fc106820b0306060419c800520c63ea425488cf10ea215c5bb886e8127024c34685950a3200cc281930281271a3428c85030b2a17b414882ad00da186406d8183067e076a040c20108ed01ce91683b7025e086a032c259162101462a99010809f035c5014049890620f201fc173185600fa023cde3031500de1118302806b129c0654025804a007c0f340338c6a367472284d31f7e01441de40158a5216bc00a402b9f8a354c72b401b869647ba00cc17903024984266401584460a7c2054013a14e00d486d8047009241a4015886d008e00dc0198fef21ba004c1f481311bc5004e00a90df071249dc91d803721c202c400c90390026421c00d92f31ed900ae01b802b21c2145405880192072004c37c819302b2050a024c0370056438428a80b1003240e4009804924421be40b24049803240e405b803521b6011c0158013223a3a2423f929121b900d601b80331fde00ac8708515002a437c2208013085200d47b683ed0162115c3bb8677029d011e015803721c2145400a90df0026012486e804721b600d41ff8f6c80930f7c024804721b5012600a90df071200ac01b90e10a2a02c42208013085200d422b8f6d0eea006c91d9086808f0f7c01b80331fde00ac87085150162004c20280cf0df205340c94037802a437c00c90390026011c86d803b009200dc1ef840707f63db486e80a900ca49dc1d5403f8e3e022a01bc0192072011c86d803b0056005486f8013006e425c05c8159098e013c06e4037808e436c00a90df003240e40098e6d1cde118c28780811fde00dc05480af1eda435c01f82551cf6094c0394037806e02ca040c42f0f0d00de231850f0092006481c804721b600ec00a90df0056110403c8013016e1a8401b875f02ae3fbc23f848321ba43fc1ea407382d6492a027ce6722b501260248f6d00e6101c23f801b21ba0f5400f8071004a005486f8e6d1cde04c40279097021605ec7f790d904d609c413c90d7275a0dd487281690129013e0248f6d0056101c049801521be006481c8159098e456c0a086f50256118a00dc02b09c6006405e8483009e006a024c093003240e402390db007600ac009804907be019435983fb01324372024c04721b60fc4023805b0126006481c90db007600ac00980650d7219dc040813d08c601240ab806d03e102661bb90690103005486f8179266204a2039c093003240e402390db0076005486f801300e641a40408f6d0132038486e8d8b01ed038624a83f117fd026600c9039008e436c01d801521be00ac220801307be019435991df0f120fec86e4081880e01cc83480192072020405c8142810301cc834809921ae038487282790101038600a90df0056110400c9039012a05e4287909702b2108204cc26b010305fc86c40738132005486f804721b60e1c00c9039007601e400980b7223a17e40408f6d00e63fbc07090d704ce43540db821281c300fc10690c3033a03aa040c1ab0d720382023c15320d2006481c802b0296447491086f9008e004c0ad80930326143c2d8808082b700ac0a990690296006481c80b701020f7c00a90df088201e40098e6d1cde1d7c74780a30152435c7f78f6d007e1fec69e825505220d8a0a5c47f0906052a0a9c08127c23db41f590dd092a4d520a5d35521b902060a9909702f200ac00c9039002641a40408f6d005a02a403286b3240e0ddc0a5408182a6425c200801521be0114097810b1fde16b40b5808117fe0d4c2528eff11c611820a9c02b002a437c00c9039002602e42638ea922b63db4377812f244204c48348e890297447486e847f26a9011e00c903902ae058c2d68fee806f10bc3be402ba1c600ac86e8047006e0f9c87041378dce141c38e4037806e438a023c013003240e487180471eda00b405480650d660504903801521be00ac86e843f00b201e409b9069016e03fc367817d0306425c86c834f045d04de0c090e281d733b486a4047806e00cc7f78047026e011400c813f26ce16b2019c0192072058c0194037806e4c6a023c047006e054c2314047802a)) (q (ReplayFast.packedGroup 6 0x332c71e822307ce0f8c87b812f21e103ae5ff811707b608d409580eb026217248924131822e15c42a989cf0026080c039412b9bc638f42a98013038e01c2094cde307b608d40958129130e2a8c57b8e3d0446154c6be8203002504ae6f18aab162a262c1118ce71af904a66f182350252260c2b8898919ce01ca094ce3d077e2b2a088caad22ea19b414a868f0217101c18a85ec8213126c06540f79b6636d433440b3a4c202cc30a40f59f760b24399404f90be013c47840eb93aa16bc4e940e98ada15c460540e1936615c44f1408f811e15e407084e6811f03a404780fb198d03a62b78573011e038607d861e81bb24049c4938e81b7416c7af811b2061035e3438597212103460368322819f0c2c11440cda51e45bc1b240958a5a0252059c0cd019d02c61078108814f2b2c051c0a3014b0cd406540a38086303204dcfbb17fd02661a0831f0e81025631a847709e900ee0e08527053a088c94f88ef0a7e1cb4393803b04421a8c34a8247048a163c2c9876b014a057c21782790886493a022c4fb008a1a0c668809502f6133a04ac0450c76195404a85fd0c260de204ac04509f61a0c9978cd0808b13ec022937b1dc9024e2538464808b2a4c04984a908ca01b4549937902a21f3c2fb80448127024c54984fb1326117c2e1409389f61a0c5e5933f0a95023605381e280cb010c9c74063800a284a02ec065131d014624e80ca8097009c065404588be1a3427d93791d5a05ec0228ee50965011627d937902f63c042eb82611b72009c22f8505095601140028ca9067e236c2b891d8808b0a541614027804e1eec0138595133e47fc27e84ca804f025424880b309220cd434685950922012c86380b1012a017401386190132457c04680d1075e0e0c051849d0c92011404985390b9601b4797806300a216043c691df01360fac79b8f3b07963c9204dc3b910f61d9c56880fb0e8501462a983bf00a2409c796811d10f5018e5ff83eb1e6e3cb42a980d6804f0254248804b218e1a34059802700bb45bc74c4027812a12440588595009602340228099093a457c30c80d101b602cc0518bff07d6017401388a30aa63dca02ec095092202c42ca804b011a024c0228099093a457c30c80d101b6018c069865b013605ec02e817100da097c4a740d181a205fc04d40db8146011404983910146124404c8095016603741df80db00c7025424880b10b2a012c04680d3075e011430c806281bb025424880b10b2a012c04680d3075e0264022861910f6018e0318ab081b722ac26b888a81a345c424e8115054e18e417d40cf85ce045205ec1f11a620efc44740b38b2a1a3401940a38b2a124404a868d0066124419a85950096023430c80950922011424e83db081a02cc05180b122e202f4327806d26b902f6022840d0b2a012c04680b122be124424e8099012a18642878b03223e42dc7c28115023e00b483a80bd0c5a39ec69e8333200102ce0588099012a01b479740a3808a124424e8595012a0f6c206804b011a02c430c9041075e018e03683350c9e2562025c0b10922127404c809522e2012c19a8114809702cc05884910c32182430880950c061f0c025868d22e214bc594852d093a2fbc2a085310c920264022809300c6000c05180d11e763c9424180d70aa6033c79640d7999632ec2098c5081a314e42e593d08147143c79a9033203240dc08e80bd182e055c0aa81d080c7143c04980450132124424e85310a5a02c42a0809517de180c2978b290c32182430887c30052012c059806d0c9214e403180a301a23d8408c8f4881a3047c0ee40a38a1e14e40498095008a02642488649093a14c429680b10a822fbc2978b290c32182430886030f8600a4025806d0166018c2e580a3023e0fac9e081d4814702cc21f850f0d1a14e40498095008a02642488649093a14c429680b10a822fbc2978b290c32182430886030f8600a4025806d00c6028c2a980d10232033c7aa40d19e7e033e8b781fc8147124404a868d0c06134c03680b10c32182430887c3009614bc594852d0a62026402285951a6221c47de89fd046e3fac0bd85c90bca08140d1822b1ede3de47ae8f1f01461c1a031c027017a018c06783bf117e22ac209888a819f3c847b08f6b02c61e1411d824104663dea031c0790b96033c03183eb01a2036c60b815704be268c20a80d681b70ccc7f640d787d6246c60b91fb0d661ae40e88163240e19dc0bd900b034a0d240cb40d19f96058c3bc891a817b21f4440841310f1018e06780bd01a2018c9e8905c81a34f44860406380f2110424190a500c61acc35d92070cf606942c082d11c1a07f485440bd9fd202f47f240cf91fa02a40508fe9017b120c7e040b38922127404a868d0c06134c03680b10c32182430887c3009600a48b8852f165214b45f7915f0c92026402280930a72172c28780b30096202424e817902fe04544fe86251dca0bb42e48fe31a62413c79b904920a2014c15d40b39012172c05980bd02ae033c1f590bf2096058c80640bd817a0fac5e393bf0b0d02f685f8e7d210902ce4048f631f423cdc7cd8f231e96046424181108163124424e8649008a025404985950c3214e434685cb09ee396c2a183db0c12180c21284d3016239ec10580bd01a23b94100824d02fe0a147a6920b1b0a02cc7d08f9b1e463df44948f7e8167) (q (ReplayFast.packedGroup 6 0x29c0e8835105360b4401d86270cd6153460585a70fb201e43e487cb232e1cec3cb86dd1bba09f43b58e9105be0b8401c8161017206740f580cb01be12e49ac81030dde14a46cb814d07161b2206fc91f01be26b20e8c03b1356029c83b81d11816169c168866b0a9a2d0c06fc33d026206bc7f085bf01be05141ab41d18a9a06bc30b812b07f2394c43d8b270b3a1c548f18cbf0fba23fa0e2c33d059100ee01d80a6836f0a0448441b393fe06bc19a8a3e807706dc0d98c0501d201b4168823b035e04ac43d803b03a628aa0dbc1b3180a01b40d7834b025621ec0db8fd10f921f2c8cb86dd22ca032c24e809b142d06de03681af036630142b68c0b0d0e0d2c31381310b3a15442f2827b06d61d343a791970dba45949078a168367189c0258c0b0b4e06cc140801a8367012c60581b70d5e1f443ec81b3164d06de0d7866b026e06cc0db887b038a071e0288bfe838b0a6c168866b028a35820dbc12b035d06ce0d781310d16368c17983371dc504de0d7806d026228ac3458da3026e285c02882f317fe0cdc7dd81d50f5904c60e281b3173a199c32c81c7180a197c70789ab0262199c32c81c7180a06bc8f88c0b0502029c8c68c088263303c0db81af0cbe19240ef80450262135c0e841df835e45bc56641b7981e199c32c81c7180a197c70781b703bb26a44d78045135906de60781af038e3014333865923e2302c14081b703b74ef4405804517f506de5a18b3f035e303c3248045036d0756255887a838f14e428281c7181d07468b78ac8838f071c0d981af03a2302c8ba812b10f6074e0d789ab0196006456581c1093a206438541d183a2197c0d7916f038e26ac14081c10eb22b2a0e8c1b31739071e0e380ca839f03ec0dd41c7835e071c32f916e838f199c0d786591586302c29c8505181212742558bff10f6303c0d981af159603ec00c81bba48e4b244fb41b789ae04c20dad28f035d06ce33381b3036a302c0d7928f063e15ac61385bf1b4618dc565812b17fe199c32f887b0c423c3a0dad251035d06ce70881af800a30320d4c0cb008a18cc24841a7819601148e540ed8ca603b40fe40fd9afa03f475c8ff8834b3b44026800283471d04065419f822e4c74381409d813a3e0201dc31f007500660528018833300640cf80a51779065e10e9056803306645ce80191776065c2ba8bb6832f065c071419f80322eec0cc857f1739065e00c8bbb03322e740cb857b1769065e03685a9133a2ee40cb819f177d065e6fb80510332065c257419f80322eec3358ab7145e0a6c595885903ad066600280351779006607180cb094e01b4255849d177245d44398baf156e03ec517829b173a185c0138bb517520eb417c84d71762195400c853f0382267472680ef0e12405a0cbc045108d064e104809483232dc46ee416d819601148e1413794920d4450b407580ea04da0b5c0750ea505a603a87a882cb01d48dc415f80ea19e20adc0752389055603a8e8e82a701d43af415180ea1b520a6c0750bd1050603a86c6821f01d48de40b194820e84525408980a205048ba8089021e3b92044c13d07be050404480b107b618cc0a08539011204f41ef91910422032c28c81f6816304b410285bd1b724b9c0584089827a15c40a6806d14ea0504044814d22ea2bfa0a6c14d028102260a0829b011205366dc85bd0bce050e28c80ca8113022409e8ce513ae07040a6853e821f05043658143011204f40368183186616742b88a7517922dd467289d715fe0a745fa40d782f605f477240b18c6616f408740898282035c06585190282185c3298e4d0a7204f46fb83df075a19fc3198db91866201c2b5849d07b606ec0a7917500da03bc09e80b1127e0c4c6c48089038e08520a7c1b524fa08e20a1c66b028505361d08c56829718cc8c88db90b7a1464416810e82431dec395863101f63eb409041439d8232320a0cdcd0af604f2098c131238504f62488131806a3002095c4ab019504a624692608217042c12082431d15042e723823f1c9503f66be851304824322075d26901dd02ce09980b30c9e0342059c1330e6a02ca04fc5f3054502662a9912280f318ac7704077835e2bca03ac07500861fbc03b87b3228e01d203bc06d0e761fdc76687e680eb2094065807500da127425586890fce1ffc3eb88150fee3b3439e86dd1f8a45bc3f740758196209425384ab013e01d404c8337008e1f9403c807701d60f1c93a840e81d740747de880d103615ec411407580ea02663ef84df102101d6253809f093a20543f3807900ee204426b8817008a209c31480751036009c40f882301323bea03ac07500ee070447787f681c303bc039c06301ed00ee14a868f00760c542f2403b852a1a3c2ce83150bda01cc0708117025e396c798823501d60a54203914f1bc6001407e887102f639dc6b488e70fc2242c4b688d712ce00ec293840281c30a5407e811702fe24142428ab080e701cc336833101c101ce14a868f021601ca070c29503da2412039c0eb022e044467381171bc63cc411a80eb052a1a3c039800501c235f414985711692088c61a4111800a32a2075c2950d1e172c08b9175155a3b048c883f90c6e19b411a811107b6378c463812901d603ec837907520da3f2402c812b07821642095c23f00b226c41dd859081d7045c6f183db046a2ffc07589d116da) (ReplayFast.packedGroup 6 0x12c400785210102159c1fb81831aaa0bfc6a8853d05ae2b9a040c61707ba355c2a98110801f350c30c85fb0bee185c1fd845f011e355a006c05100ba01ac105820507be006c30c85fb0bee199430b861b0102385c70d809b00f2372c258800f24d205cc010800d015a38ec1fd845f1c66023e2b38553011e32a2006c02f0336185c3fc86b323d60034715837301a20b442d981491c3d003e00d8617096201e46e5861b1fce00bc0cd815707be19740638167263a35d4717913b014214f470a86b30d6a38dc8f59265001e003403f85211c5608ec22f8373052d026e3328da102e2046c0bc8dca810301440358665023a047c040817102f2366a040c05100ba01ac08e80a902ae082c10283df0036185c30d80791b9e12c401787f90a1e1ad435c92650cee0204063816701e235bc00e807f04763f1c1188dd68103374c05481570cca185c30d926902e600840ca836701a20b442d981491bad01e6332861b02f20b3a02ec61700a2017407380419a9a389c332865d0cc6186c020811f02f203dc06280ea80d7185c073405d803617ec2fb8207041a004c72783ff1d92154c2b388950c32199430b8ca918ee010c03c847d080a377c76380fb0a7a2c2a028c4a9019501060288dde8037010402e806b010207fc1028e4f1a9a00bc04d801b07a2119200dc081003608142fb86650cba17f4468837a813735342a6847f014e3b3c00c82e507a23b22040c5fb008248a400c806b00ba006c040831d093e11a40534081808217ec30b9229096e010402e85fb24521974444406b8036017402085fb0bee081c10892290ace01ac6cc80791bc621c2035c0190c32127c03584690e2e3b3c1f68ec680f3199432e86170cc6186c070405d852a006e03c809b000a010403c808105221b2c0678e4f0b96153423f827b0c32185c30d805d01722a245ed8581014634543c68ec30c56481c8f5817f003637a46ef8e27223a00f205cc6170c3602e495b40cf8082020414885fb0c32186c0ff820d004a48a460a83b30032177438d40b98172185c4e48cb723922bba05cc6170c362992053cecf07e63532040c0410cba185c040817f03063a541e880a7261612da053c041010219740c1817f1d2a0f4400c83d302f611fc30c86650cc6127c23480b9019e3b3c07b83ed014d033e0c1817b0c32199430b80d316aa3b4c7138e03019e3b3a05cc1170032186433286170422243409c80b91a6e357c69d8d631a5e033e28a815912c224b44ad40b987e638ec6e18ded0636246a053c3b11d8d020604080790137026c39a408180821974040850b19a1020603c80808147186430b82cb17b5020642c8ec280f3044c02085fb0bfe197430b81fb227248d49c08183182a12dc2f0852080e7185c30d80631b350106020807280a301446a640738c32185c08481ac808301e4332865d0c2e198c30d821101460434020808100e5028e06585011d2a0d4c1ff801f07ad01e614a809b00f2185c0028ca91136028c0dc82170e6a029c6a181131ba6047470d40a7852a026c03c8617000a32a444d80a30372085c39a81130c2e0014654855100f2026c14a889b014606e410b87351f460a4432e86630172029c6b340b980f217fc2fb82950136185c0028ca91136028c0dc82170e6a0bfc14885cb017237d417781831bda37c41f991f31b961af434b86ea8173026c30b8005113604747208079052a026c30b80051952226c05181b9042e1cd47d182910cba198c053c2ef2605028e14880a30e6a082c69f81131b9e047470b40a38c32199432e86630c36085c6a6801306be154c6608ec927b203da00dc6190c2e2f6c588801b1a29026e24f80ca80f3081c1028079094600646a683f107e60fac7638ecf22ba3b2203cc205040e199432e86170cc6186c6a6807903fa007401080f101ee018c0408ddf0236039a040c66514ed01e610282071a9a044c30b80431136377c028c11d1c4d006603681af019604c430b80510956127443d8bff0032257c19b8047019e11f41bf80fb1595006600c863d036a01465a08079035e032c3448b9d093a2ffc255887b22de020460280511816026c5208acb039e3022028c0cb035e026c24e8bff0c520d1c5208689026201440e080a3052226aa051c0cb035e026c24e8bff0c52290434481310bca167433887c91dc60b2419e89aa813701e461e8081835e18d4065868909a612740988e450102367203cc019180d01465bb80e51e7100ee1a587330e9a1f248b98d6106d63b7c7e88277015e13c40b540398902055200cc1af007200647608c0e803300e400c8c0f035e194c282867f024e3b8a00cc0a300722b2c00c89b517fa00e40368a49174e06bc01d8c05009612ac605849d10f60a045ff814517ee2d2a01dc1af22ca1c9c095872b093a21ec0a2809b169500660ee8acb035e2d0400c85050096302c14081da807300ec01c806d036500ee01c803b00da285a01dc039007619ac09880510096302c2d387d900f21f243e587d100da1cec36e86c112e604dc98081d9227a057419e88dc80a30d4414f80390076189c0d78c0501d201445ff806d025625cc43d8e5301f6167417092c919d5014602881ae807300ec0d780a703a200e40258c05025621ec0e3852506a20a6c3138fbb18721ccc35791970e761b243e88ddd0cfa1dac2388ceb037a09cc2d781028073)))) (q (q (ReplayFast.packedGroup 6 0x3c003861700363e6423f84951aae01642228029096e0f7c2008d550f1205fc3b48d5104d605440578d3a8053001c30c845f00320eb4051401b82663532007c007001300349d44007803600640288007001e00bc03280090ba6185c71d811f01cd0026003800f005e019400486170c3601042e98e7f1c76370c66080c51bda27cc16a82db023a226c8cd884c800f003400482190c2e186c531800d001e00bc9d3801b00ca002430c86650cba00a4134804306ce0c1c18e837d0516113c1a08721053649dc93f87f900ce001c0168031273e0adc31787270e560b849358e171b4238bc7f393d6808701ac39a8043275500a600693a71cfe386c03c807d005a00a409c8da880fb019c35986bb0d7a481c90986970dce1bac7388e8300fa0c343a48e8704da10f40ad407d8c2e186c531873505a20bac6e9811d06aa041444d80ff0c4602fc8cd40799c360034332865d063a0df401480670d7a1a5c37581831d0500a630c861b005200b40188da91cea0b4c078406b803601aa017c00f1abe00bc032401b8c320f7c00d9395001e020400dc00f07e6006c04d404180120102032c00f001a3adc6a483f3001a003c75b8d49001239a49d3806500d7014400c406580d601e435a92650d66014c00680651b5e046c6ed817f1d4e09d40b481811d75019608b800d0c32186c7f380ef02ae01946c187630bd63aaa032c1170c36003493180c500c901e600686190c360404755807900ce489c01681171b5e3f9c2f54079801a0404755801b8c32006a004c009230d01966ed811d1c4500be00285d327550026017800d00120804751402f805e00340048d49001e3adc1f9854d1c9647cc35d867b015500be00680091a92003c75b83f3003202b42a686650c2e198c2e68ebf0aba3abc204843900ca08044568e4b23e600bc35a88af24ca182c75993a11b0609948a980a10392020c03f857900f901960068ea30013153400780650012173c2e98f0d0aba003c77c83eb0032102400693a7011e00bc45792031e050026032854d001e01e41ef808d04da029c10080ab001a4e9c2a6878d0d36477c35e80670ff200240478e630512157472c40a7811a09b42a68065001e01e41ef8ecf01723b5c3c6869b0aba477c35e8ec927d60024144408d8a9a0194007807907be07e40fd861b14c600349d38619011a023c053821b01721b5c34d87210d7a0a1c9f5913b047600b40d240b987be153405540a787be00349d38617014e02ae0028584814f1b5c34d87210d7a0a2c0558367022e0342047ce5f04023b3a046c02f261a382c35d81c1096901e630c8019011a0fcc03c4065801e18640328019011a4e52032c54d000a0f7c0078d5f0ba6003430c86650c2e198c30d85851a221e348ef8d4d040234fc03292a707ee09946ab93a12026356a007c00f08c9019669f853d1aa9003e03285c500ca050c2fb8617011e170c007800d043607ec874805101a10286006810b1b0635e411e8d7e80cb0fec047800f001a18642fd85f70cca185c331856101420974032913e8143003c1fd808f0bee17ec2b081430cba152400686190c2e00148a9891d12223afc731823d1d3d023e007804080f70eb4778405d8c2e04cc6e4405b923232ba020c00d0429006e1ef83ac801f461c232800f07f617ec2fb9244801f119423384a9008201aa006c01b001a006402d800f00f64a4402e8d550bc2023203dc0a1001e003430c85fb0bee185c2b381ad0bba01ec007800d0c32185c0d685dd00b600641f3808f1abd003e02d800f040e08146a6400f814e003400d83db014e003c00680190c32185c0d68e79052232a42be89dc814f17ec2fb85630143003402d86190c2e081c045c005075a0aa46aa405b8c3200341d6805b0032022c23283f301370234777408b801e185c1488073800a2722012c05b0145003e0068019003618642fd85f70c3608ec0078025041a0ecc0ff916d07b2028a007c23b001a006c0078073013602841ea801f014e022c69540a7801a006c05083d5003e4d5400c83f101163632050c09b001a006405087fb0147028c7408d5681470f8c1f58d548143363c1f58d2a813708448e68d8680e7026c039808f84223b3a039c09b001e01cc11d800d0032023c6af83eb1df1026e00780730476003400c91cd27a6023e006801b020e022a039c00d0c32365403983ad1b1901ce006806387da0062007c00f047601cc031408d87e202061f68d5e80bb186400683ad0c2e084402e8ec680f7006430c8ef907da4e72031c00d003218642fd85f70c2e01ec0318ee907e2355c1038567072501ee006801b090e0f52039c00d00320fac0394079875a3bba039c00d00320f8c1dc807b0c3217ec2fb86650c36018c6aa8e55040e2f3c2b38e751b7605dc717855302c62352031c00d2735003e0068619075a003c00686190c2e017600282a8801f39541208e92801b0f7c00d865d0c2e186c028805d040a082c108806b001a03bc0318da51b523684697802f0152047403380730d6605fc25891eb1b6e09d453d818111ee36f2006c05100ba0844035820507be006c32e86170c36055c0068d3b00f205e46999089018e059c258931d1a56143c0078d550812357c290808d1bb210dc6ad407980ba0844102800d1a86082c69f805100d6006c30c85fb0bee17fc32e86170c364d947f380791a66) (ReplayFast.packedGroup 6 0x41d204fc49d094e4a3c18f806d002a03bc02dc05b207e4ad482080cf25f23cca02dc0c907b64102013c49d094e4a3c18f806d002a009c46580ef075a0f6c81f80c9208101061a88040802b01b402d809f0956010402d806d013e12ac06a804f0d220c7c59c897700061f6c9478d31002a268a06ac4ab093a0bd204fc05b11d1017604f8d4e80b71a44070852100ba016c24d846480b7034c19b817102f6034c01f8871239a035419b817102f21a4490587fb0e820df418f820501ce12cc02d860309ea048c06d80e502323d7c29e8f5281cb3cf429e8f4681b7034c08f811b01b614f4829405b8d22038429083fb01ce017487485c51dce044440e811f0236016c82f40e181a60cdc0be817080bb034c19b817102fa034c19b8171007e21c478381f301c23b5402e40e181a60cdc0b8817b15ad037e29587ca81bb12cc344803789660af42694025804a00da00cc3e10031035e1f3801880c3018400c405f80be0062068c3f30031033e1f5801881930f8c00c40ad877e0062050c57b0031003632a800c813700fc0df4097834e328a044c653073501e61ce8078806f02b40478a63013602240d88097006e031408880a124361a8c3e68ceb06820c1c0d188e8806f026c04780890196298c06280a1065a0c1c091803712a223a2062c1b7068e17c40eb403b86961d3401d836c817f0e8400c40b981960116001804509210016002816c815f001465940ad800a2a42055c005039502a60028c7c814f001497840a3800a3132050c0051475026e0028a26812f00145084093800a2992047c005195d02360028cb6811700145b24089800a2a62041c5710031016e002829500b500960028a99004a298a040c4cd001901fe960800c801f02bc136800e80fb0b143a0403f807e01b41478927066e2b5c18f8b5505ee124201fc691059900be2548741030605ec017803f1eb501963ce8d6080b316841b591ef0e9a1d442f787970d560f3a001c50300061a2429040038126019424e84ab229e01643198519186e30cc03f84a70ca6012c6dc856b00fa0bf400140658c661464619806500b230dc03f849d094e43b404991cd2416000a032c0590c66146461984a700da194c6d1833f00ca175c232407f86c20bba02cc07f00b2083c2b5405980fe076403684ab00fe194c34480590106129c1d6808081070cf498f408180da12ac077868900fe129c24e80830a3202043298059003202246dc80d70626069c2b889448113011425380190fd615ec2b440838d12129c24e8081094e00640fb81d900ff01fc25382c10702119203fc0830c66096c24e80450ca601fa041c49d0956129c6f1808300070114319814b22ea000a041c4a7093a12ac6f180890d12024c0414089808a18cc19a85a90007000c10a40838032378c1d6870d010318cc036865322de01ea001c00301d901fe001814e80fb000c419407b80060e6203cc003125501d600187dc80d7000c726406780060dc2032c0031cf5017600185de80b3000c12b4053800619a2020c263120500be001869112be0cdc3a081e5030605ec0068b55179e105a007c44902d50036006800f17610036065800d09220c7c493868b037e0cdc928802f058d00c61d48018805f00d4248400f80da003c8e040258b422982007c00f0256124200dc5750031003e017800f0096320a007c00f1902009400d8c8905024634643402f804a070400d8b5b25c6321a014c29b06961aa2012c0cb137a00940148335092100a624884a723961244006833d003619ac1b380290de22b0a014c019005200bc2bd8b00805f373400d889118e6073c6434029893a1242012c491001a032c34489bd024e18249b8401b804a1244646801b0ca60034065901d13790096248801b009632244488c8d027a009424e8c730922003c640829b050218cc07d86311882114c014872b02420b8c2ba83b903d237cc64240298e961e841b5925f0ba90096007802515b62bf2012cc870036012c6448281277a2d3a00dc491191a02246414011815e057a007c0a50921003662084df127d002636e85cf2329001e057810e8007000c003800d0cba198c20385ed080a0ffc00486190bf617dc30b80c901b9000e0048007027600140048007001a199430b861b041e378c0238a13001e082404b8663001a199413286190c2e36946d78dbb000614f412189e2801f001c30d813501dd002606580070c32003c767800900320fb41f38ec7272e3b22004c00d1d46003c76780090a1e001c30c86170ba60ffc2028ec91d8e004400982031c9e14f40028d10801f001c20384650013186430b800908be00641d68ec7000a22e2003c007003600bc007401b803600649cd80a28037006c30b800f091e1464256401b806218641d6800f005200c402080190036001c1f88024808702a40b24025804a010c2208dd51dd5010e717802500ba379408e800d1d56006402985cb0c32185c2fe80751db605ec2668e0918de3bac263861d1b7604e444d857d115100960128018808300c400d80190c320fc403d4031801e00bc0034029801e001c014802f88be032a014c01b0c320eb400c83f11d8d006e6b1801b1a66003c003861700523e6408b802f07be0fec2008d571aaa120c22287890eca06ac98493d51a5d00be30b8619011500a600d800f0c32185c74a83fb0115006e6b1800d1a92)) (q (ReplayFast.packedGroup 6 0x12c05340018536169c2dc86270696001c02a800100160244748870b0dba07243a786d30a760daa003c5a706960a6c2db85b9000e15448b940078dba1d3c1b6800706d5009614d87c90f961f448cb86dd0d820ad494489f6800b028c0024023812a0012010c0250009007e0138004803b021c00240198412001200bc0e10009004e30680130111005600a8063019244ca00ad12d01ae44aa009c0790169003e014928d0e16219c3ac8055001d0016002810d0195001600f8051002a042408a934f0302023400e8005017201b4009801700b2026c03f8d31022240b200bc013002a05fc0c0801d000a02e407b91108027007c028801502120454010801d000a07f4009802d00460f740bf8181011a02e400b8099003201fc27280c28033007405c801f011a00540288181021205fc08a8023005a008400281fd002e0f740098099005e4d3c036801901ce40b2017c4e9018500b600f8109002a014400e8005022a00840fe817f017231dc0858016803f024c00e800500960054036810701b63c7408a80670522219200ec01f0212022c2308015003e1254084801d00bd007e049801f01c6032a00fc015022a008c010817f269e041400e80a501aa07f42e383dd0026218c07b91131f0240f488590b3088e09dc016811f008500760598015006a3c7200ac0cb003a022c04683db01ca01b400a801f008a1f6c045808d0a1e00bc0188037017a3e1401690b700c239f201bc06d002a157a018c02f003e005404580e5011a01b483a855f017900be072806d002a007c698808d0062004c2a9801501ca023401790748063378c036913f0406081c07e825b12ed00be6f19001216e04640b18830803f01b4072801501de022c046805a80331f6c020804e802b00dc00f801d01ca02340458019002a00bc02d8157008a143c0788030806f011404e40319f0241c473290b2805f0394036808d1e5d005600c801f005e1464046808b003a4ad40ab850f00da2ac40cf8451018e01fc00a83a6803f0074045808d003203e407280e300da01240528603003e00dc0188ab125020134424403789ea150c9058667263d00c604680e5008e44540678f82803f023404580490062146407281030202007c01b8046809302341ed4037808a16fc0ba8700803f022c0728e4320e6445488d848318ee22842b688a68033023407292f90031007604580e5011a037200cc0e5011a022c02280e3013a01240388037003e0f6400e807d01d2006200ec0e5011a01c400f808b01c600dc1ec85d9003a2f3c1068207008a02746f1806d0316014c1ba80eb10c603dc8658ffd25a643bc12088408093011404e80e5011a378c045806d022614648a7818b00e2339c19e801d003e0f5402480ed046e03f2024c08b01ca41c498892d322220124885411381ca02346cc81128033442400c910a822703940468de301c614840be816e805f022c072808d01c600dc01740b38116032a04fc09f120e02a2013c027016502260138088800b04b400240cd819a0012019c03300090446013818881f3009c07c410d854e0012061c0270185042e0138924820f464400241059fae0012081cfbd0009040680e800481ff394c00240f7804e08aa078c0270ab103b6013897e81d7009c17740e9804e2162073c02711650396255800481c71a2400240e18c9e001206dc6370009035631a800481a31a1c00240b1804e2f5a057c027033102ae0138bd88153009c51e40a7804e2f9a052c4d30009021601389a080a70cf40bb8053010a095201ac0350009028e002820f03250256002820504160252030c15700c1027e013890f25790096002830f064205e40c08024813b009c1b2407d800a00d403e40938256001203ec005025600140658689012614843a29121013a4be403e409d800a032c04986890a421d1489080c92231024e002849d01b9000e0658061000a000c4a04061800a12ac030808d894e0012030c08f011a01842758027011e06648f180f280c3009c03686290332280c426834b01f6061c02e8d9109e21d3c3a586db0dba14ac8a5812505c20b740568fd100c20a8413b8140811f0294002408d89be032c61f808b893a001203bc0b918fd01ce0588a5c804f032c00284ab004d00be03e92b5005d019e010835f1091017e03e802f9f0a01f401740178a9a172c9b0801707ee1f041ff910d221202748874059916223142748c76805f03448904015819e017c06a400591d2001419b80cb00ce00bc00a400591d20014046806d011e0164091809f0156024c0458073014e0cf406580a1093602a4314807680b3038c055809f0126022c0518073014e0a7419e859900b209ec0cb81cc8157038c04f818501160d1c14e81d7011d027e05780e300da23a404980ab013e01ca055c0a30196135c006806a813f02e4046808b0476012c09181c101563d3a04dcc7709da1d6a03ec0cf01ae3e22033c31d002900fe2d08af3238e4aca012c12901010056012801515ae0b14013803f11d1005600a828f004e01f44744015852a019c2e28015040a0a540138691013e05f404d88e8813f1484773846480cf0dbc00ac015004e23a40d48feb0135009601388e8802b009c0368111051e0a5400a808f08aa14a403980250806022a023c1e11125009e01384a7063e01b404f8337008e46ac3a082290562019a06ad0b71cfa) (q (ReplayFast.packedGroup 5 0x4042754009801a002405c800500da213404780af0196022c44e8893110a143c0ab885f0faa223c14d834b0c56003c01d81c3232e1e5c8c18897037615b4034803f1a5a104405b895c801b001444c400989d60016036808f002202e40698009196a02cc06580e3001a023400280a1012d001605785a9006614b400280231396196400f806e801b02e465a8cab006a006a004c00d015e00840048aed00521a9c0598c7a8053003405780251fa2462c224829b10421ccc36e91970e761d3c159836d06d60634136810f16e22d8a004c021001a004405780cb0052046401680251fa200244fb402d811602bc0798ae10c522a845758af30b4203143e481c5130900a600680af0042032c045811706da1d3c3a586dd229600a457580d913ed00a60578af3248e18a45704021817203a2006c029001a02e4168809e801b032c046802905a202e400880cb01c6022c01780fb001a2a5c016805d01aa138c2768036801b00bc065808b005202e4008803914aa008405480fb05a20034514809d053e019400b85d30062420a01cc029005e03ec065808b01c60b4405c801100ba138c2768017006f003401085210063045c04e802720b2420408f80c91e8a04bc83f402f8196022c52b402d952e2a345378001015a03ec06f8cea8053023c50140118022023c0368a030196022c036808f002202e4530809f14ce28145318a5715e61f2c36e81471435004605980290022023c05c8aed15c218a40748aa104fa1c9c8a58af315d500a605c8011011e2bc2008c0af23061c9c39580b90196022c00880fb1f8a27dc5b340118196143c8c191970e9a1c9c8a58c7f18f6204c01e862b1dbe3f441a582831de6004427784bb04ee06840a04011a306465c3a68727229600f476f8fd10696112413b836b00220db2013c06d00f5002e271862b0e764a4c847813f097e1624040846b0651000600085af011e2baa000c00100da16bc53040018002001e01a80828003001c00085af0161001e00085a70b5e001a000c54d0cd6000402581748003000414d85af004e45cc0058b80804f0d2c14d85b70b72189c2aa80290e7a1cec8bd86dd0e9a27dc1b6828d004d00a631385b90b6e000402b85550052024c017886b211e00b411e8dfe805f189c2dc85b70002015c2aa8029069616bc0128edf170200b6271834b05364a745b8813f0e9a1eac983846b010100a614d82b300521c2c94687590e4e09fc34a85f5018212040a9818f02be131494e8b5e804f0d2c14d873d0d6e1cec8bd86e50fa21d348c180bb1dbe0db401c836a80171ccc36e91970e761d3c0c840018b5e169c2ce8001000e02ac07f8084800f) (ReplayFast.packedGroup 4 0x3500da002405c8001000602bc0068093011e001444e8af11962032c045807701d22d9c01580f5067a272a002c005001a02bc00380cb01aa0014047809302ae143c04580e9013a003c005801300d5002e4c2883b0fc626544e289bb053640d4012921d001600ea007c08f0126070400792e315d60364385400f811e024c550886b1f562d62003c0af011e024c006889315ce327481a859d01fe2704065808b18ea00ac5af40018002001c0498894800f02e40008cab193602bc006808f15d240d42ce817501fe270c0e0870b019603ec0458c768007024c00180050f4e02bc006808f017215dc49884eb128e03cc05f829b206a14fc2ce81c101fe1fa2000c007001e0024049800d112602bc0008096801f023c004800715cd00060009034801b032c002804b006a01cc1d6808b011e02e404f809d1dba005c006801d21ce009c895855314bd00360578093109a0014025803500e602e4047809d075a027c85d818d0a9a022c00b8edd001a08d487e800f00f60052007c0171dba023c0138519225644bc06784451f1e1c1c00c90e6801b023c00280b901a246a403a806b01aa03340094009809600160498005017222740478005015e0034004889710764a9442f40098012032c00293710c12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36267 : (runProg 6 (evenMask 217) (s36267,get4 s36267 0) p36267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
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
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h79 h80 h84 h93 h102 h106 h108 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s36267 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4437,(R Z6994 u28 28),(R u1 Z3 1)⟩,⟨(R u84 Z998 84),(R Z5316 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 Z1855 108),(R (R Z5664 u42 42) u106 106),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2954 121),Z6252,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z269,(R Z4845 u117 117),Z7258,Z269⟩,⟨Z1197,Z5400,Z1197,Z1197⟩,⟨Z2202,(R (R Z5761 u42 42) u106 106),Z2202,Z2202⟩,⟨(R u126 Z3292 126),Z6432,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4968 u93 93) u102 102),(R Z7688 u28 28),(R Z515 u15 15)⟩,⟨Z1421,Z5485,Z1421,Z1421⟩,⟨(R u79 Z2434 79),Z5851,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3489,Z6652,Z3489,Z3489⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5209,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R Z1658 u80 80),(R (R Z5573 u93 93) u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u52 (R Z2688 u20 20) 52),Z6056,(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩,⟨Z3742,(R Z6839 u28 28),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4577 u42 42) u106 106),Z7060,(R u65 Z31 65)⟩,⟨Z1027,(R Z5335 u93 93),Z1027,Z1027⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z5693,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u57 Z3020 57),(R Z6304 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4870,(R Z7400 u80 80),(R u7 Z335 7)⟩,⟨(R u57 Z1250 57),(R (R (R Z5421 u42 42) u93 93) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2276 108),(R (R Z5777 u42 42) u106 106),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3324,Z6492,Z3324,Z3324⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4992 u42 42) u106 106),(R Z7749 u28 28),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1440 84),Z5506,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2504 u80 80) u110 110),Z5868,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3547,Z6724,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z825 1),Z5241,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1724,Z5590,Z1724,Z1724⟩,⟨Z2827,(R Z6110 u80 80),Z2827,Z2827⟩,⟨Z3826,Z6871,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4779,(R Z7130 u28 28),(R u65 Z63 65)⟩,⟨Z1082,(R (R Z5353 u42 42) u106 106),Z1082,Z1082⟩,⟨(R u7 Z1992 7),(R (R (R Z5709 u42 42) u102 102) u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3058 121),(R Z6346 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4895,(R Z7471 u80 80),(R u1 Z402 1)⟩,⟨Z1325,Z5438,Z1325,Z1325⟩,⟨(R u46 Z2300 46),Z5795,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3373,Z6532,Z3373,Z3373⟩⟩,⟨⟨Z605,(R (R Z5014 u42 42) u106 106),Z605,Z605⟩,⟨Z1553,(R (R (R Z5522 u42 42) u93 93) u106 106),Z1553,Z1553⟩,⟨Z2596,Z5976,Z2596,Z2596⟩,⟨Z3596,Z6753,Z3596,Z3596⟩⟩,⟨⟨Z882,(R (R Z5271 u42 42) u106 106),Z882,Z882⟩,⟨Z1782,Z5619,Z1782,Z1782⟩,⟨(R (R Z2873 u87 87) u117 117),Z6148,(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩,⟨Z3868,(R Z6902 u80 80),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z159,Z4807,Z7203,Z159⟩,⟨Z1126,(R (R (R Z5378 u42 42) u106 106) u117 117),Z1126,Z1126⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z5738 u102 102),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u126 Z3203 126),Z6392,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z472,(R (R Z4942 u42 42) u106 106),(R Z7592 u28 28),Z472⟩,⟨(R Z1364 u28 28),(R (R Z5464 u42 42) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z5826,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3425,Z6580,Z3425,Z3425⟩⟩,⟨⟨(R u46 Z659 46),Z5040,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u79 Z1589 79),(R (R (R Z5546 u42 42) u93 93) u106 106),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R Z2660 u116 116),Z6012,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3644,(R Z6786 u80 80),Z3644,Z3644⟩⟩,⟨⟨Z908,Z5300,Z908,Z908⟩,⟨Z1819,Z5644,Z1819,Z1819⟩,⟨Z2924,(R Z6196 u28 28),Z2924,Z2924⟩,⟨Z4113,(R Z6937 u80 80),Z4113,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4467,Z7001,(R u1 Z7 1)⟩,⟨(R u84 Z1004 84),Z5321,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1867 u116 116),(R (R (R Z5668 u42 42) u106 106) u117 117),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2958 121),Z6262,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z4853 u102 102),Z7280,(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1206,Z5406,Z1206,Z1206⟩,⟨(R Z2214 u44 44),(R (R Z5765 u42 42) u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u126 Z3302 126),Z6448,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z522,(R (R Z4975 u93 93) u117 117),(R Z7733 u28 28),Z522⟩,⟨Z1426,Z5493,Z1426,Z1426⟩,⟨(R u79 Z2443 79),Z5856,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3500,Z6672,Z3500,Z3500⟩⟩,⟨⟨Z771,Z5216,Z771,Z771⟩,⟨(R u1 Z1672 1),(R (R Z5577 u93 93) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2732,(R Z6064 u28 28),Z2732,Z2732⟩,⟨Z3763,(R Z6843 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z35,Z4735,(R Z7070 u80 80),Z35⟩,⟨Z1044,(R Z5339 u93 93),Z1044,Z1044⟩,⟨Z1925,Z5697,Z1925,Z1925⟩,⟨(R u57 Z3030 57),(R (R Z6312 u28 28) u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4877,(R Z7416 u80 80),(R u7 Z339 7)⟩,⟨(R u121 Z1271 121),(R Z5425 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2286 108),(R (R Z5781 u42 42) u106 106),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3333,Z6500,Z3333,Z3333⟩⟩,⟨⟨Z574,Z4996,(R Z7767 u28 28),Z574⟩,⟨Z1464,(R (R Z5510 u93 93) u102 102),Z1464,Z1464⟩,⟨(R u57 Z2518 57),Z5872,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3564,(R Z6733 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z845 65),(R Z5247 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1741,(R (R (R Z5598 u42 42) u102 102) u106 106),Z1741,Z1741⟩,⟨Z2831,Z6118,Z2831,Z2831⟩,⟨Z3833,Z6887,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4785 u93 93),Z7139,(R u65 Z67 65)⟩,⟨Z1103,Z5362,Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R (R (R (R Z5713 u42 42) u102 102) u106 106) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z6356,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),(R Z4899 u117 117),(R Z7512 u28 28),(R u65 Z421 65)⟩,⟨Z1337,(R Z5443 u102 102),Z1337,Z1337⟩,⟨Z2336,Z5804,Z2336,Z2336⟩,⟨Z3380,(R Z6542 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z5018 u42 42) u106 106),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1558,(R Z5530 u93 93),Z1558,Z1558⟩,⟨Z2611,Z5986,Z2611,Z2611⟩,⟨Z3613,Z6757,Z3613,Z3613⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5275 u42 42) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1790,Z5627,Z1790,Z1790⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6172,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,⟨Z3882,(R Z6907 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4815 u93 93) u102 102),(R Z7217 u28 28),(R Z166 u20 20)⟩,⟨(R u7 Z1135 7),Z5382,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5745 u102 102),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6406,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z483,Z4951,Z7612,Z483⟩,⟨Z1372,(R (R Z5468 u42 42) u106 106),Z1372,Z1372⟩,⟨Z2407,Z5831,Z2407,Z2407⟩,⟨Z3437,Z6602,Z3437,Z3437⟩⟩,⟨⟨Z684,Z5049,Z684,Z684⟩,⟨Z1614,(R Z5551 u93 93),Z1614,Z1614⟩,⟨(R Z2664 u116 116),Z6028,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3651,Z6795,Z3651,Z3651⟩⟩,⟨⟨Z917,Z5304,Z917,Z917⟩,⟨Z1825,(R Z5648 u117 117),Z1825,Z1825⟩,⟨Z2928,Z6208,Z2928,Z2928⟩,⟨Z4289,(R Z6943 u80 80),Z4289,Z4289⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4515 u42 42) u102 102) u106 106),Z7040,(R u1 Z14 1)⟩,⟨(R u84 Z1013 84),Z5325,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1877,Z5677,Z1877,Z1877⟩,⟨(R u121 Z2962 121),Z6276,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4860 u42 42) u106 106),(R Z7298 u80 80),(R u7 Z303 7)⟩,⟨(R u84 Z1221 84),(R Z5413 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2221 108),(R (R Z5769 u42 42) u106 106),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u126 Z3306 126),Z6460,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4981 u42 42) u106 106),(R Z7738 u28 28),(R u79 Z531 79)⟩,⟨(R u84 Z1431 84),Z5497,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 Z2456 46),Z5860,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3517,Z6708,Z3517,Z3517⟩⟩,⟨⟨(R Z779 u15 15),Z5221,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R u65 Z1694 65),(R (R Z5581 u93 93) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6076,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3799,Z6849,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4741 u42 42) u106 106),(R Z7074 u80 80),(R u1 Z39 1)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z5344,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u46 Z1933 46),Z5701,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z3034 57),(R Z6320 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4884,(R Z7435 u80 80),(R u7 Z343 7)⟩,⟨Z1288,(R Z5430 u93 93),Z1288,Z1288⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R (R Z5785 u42 42) u106 106) u117 117),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3341,Z6508,Z3341,Z3341⟩⟩,⟨⟨(R u108 Z581 108),(R (R (R Z5002 u42 42) u102 102) u106 106),Z7775,(R u108 Z581 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5514 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z5960,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,Z6737,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z853 65),Z5253,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1761 u102 102),(R (R Z5609 u42 42) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2837,Z6128,Z2837,Z2837⟩,⟨Z3858,(R Z6891 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4794,Z7162,(R u65 Z71 65)⟩,⟨Z1114,(R (R Z5369 u102 102) u117 117),Z1114,Z1114⟩,⟨Z2041,(R Z5720 u102 102),Z2041,Z2041⟩,⟨(R Z3119 u116 116),(R Z6364 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z436,(R (R Z4927 u42 42) u106 106),Z7534,Z436⟩,⟨Z1341,Z5449,Z1341,Z1341⟩,⟨(R Z2346 u110 110),Z5810,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3386,(R Z6552 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u79 Z629 79),Z5023,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1566,(R (R Z5535 u93 93) u102 102),Z1566,Z1566⟩,⟨(R u52 Z2620 52),Z5994,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3617,(R Z6769 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u84 Z894 84),Z5280,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1799,Z5633,Z1799,Z1799⟩,⟨Z2888,Z6180,Z2888,Z2888⟩,⟨Z3886,Z6923,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4825 u93 93),(R Z7248 u28 28),(R (R Z189 u67 67) u72 72)⟩,⟨(R u7 Z1143 7),Z5388,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2099 57),(R Z5752 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6414,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4956 u42 42) u106 106),(R Z7644 u28 28),(R Z490 u106 106)⟩,⟨Z1379,(R (R Z5472 u42 42) u106 106),Z1379,Z1379⟩,⟨Z2418,Z5836,Z2418,Z2418⟩,⟨Z3446,Z6618,Z3446,Z3446⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z5056,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1634,(R Z5559 u93 93),Z1634,Z1634⟩,⟨(R u52 Z2669 52),Z6036,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3689,Z6811,Z3689,Z3689⟩⟩,⟨⟨(R Z941 u20 20),(R Z5308 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u52 Z1834 52),Z5652,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u57 Z2941 57),Z6222,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4367,Z6965,Z4367,Z4367⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4565 u42 42) u106 106),Z7046,(R u1 Z18 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5329 u93 93) u102 102),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1893,Z5687,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6296 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4865 u42 42) u106 106),(R Z7353 u28 28),(R u7 Z312 7)⟩,⟨Z1235,Z5417,Z1235,Z1235⟩,⟨Z2241,(R (R Z5773 u42 42) u106 106),Z2241,Z2241⟩,⟨Z3320,Z6472,Z3320,Z3320⟩⟩,⟨⟨Z547,Z4986,(R Z7743 u28 28),Z547⟩,⟨(R u84 Z1435 84),Z5501,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2485 108),(R Z5864 u117 117),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3524,Z6717,Z3524,Z3524⟩⟩,⟨⟨Z811,(R (R Z5231 u93 93) u117 117),Z811,Z811⟩,⟨(R u65 Z1701 65),(R Z5586 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2816 126),Z6100,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3805,Z6858,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4773 u102 102),(R Z7097 u28 28),(R u1 Z43 1)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z5349,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1984 7),Z5705,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3048 121),(R Z6328 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4891,(R (R Z7452 u28 28) u80 80),(R u1 Z392 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5434,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2295,Z5790,Z2295,Z2295⟩,⟨Z3355,Z6516,Z3355,Z3355⟩⟩,⟨⟨(R u108 Z588 108),(R Z5010 u102 102),Z7798,(R u108 Z588 108)⟩,⟨(R u126 Z1544 126),(R Z5518 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2560,Z5968,Z2560,Z2560⟩,⟨Z3589,Z6743,Z3589,Z3589⟩⟩,⟨⟨Z864,(R Z5266 u102 102),Z864,Z864⟩,⟨Z1765,(R (R (R Z5613 u42 42) u106 106) u117 117),Z1765,Z1765⟩,⟨Z2843,Z6136,Z2843,Z2843⟩,⟨Z3862,Z6895,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4798,(R Z7193 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R (R Z5374 u42 42) u106 106),Z1121,Z1121⟩,⟨Z2053,(R Z5729 u102 102),Z2053,Z2053⟩,⟨(R u126 Z3197 126),Z6374,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z454,(R Z4938 u93 93),(R Z7588 u28 28),Z454⟩,⟨Z1360,(R (R (R Z5454 u42 42) u102 102) u106 106),Z1360,Z1360⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5816,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3413,(R Z6568 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z653,Z5035,Z653,Z653⟩,⟨(R Z1578 u15 15),(R (R (R Z5542 u42 42) u93 93) u106 106),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2655,Z6004,Z2655,Z2655⟩,⟨Z3633,(R Z6782 u80 80),Z3633,Z3633⟩⟩,⟨⟨(R u84 Z903 84),(R Z5288 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1815 u67 67),Z5640,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2912,Z6188,Z2912,Z2912⟩,⟨Z4057,(R Z6932 u80 80),Z4057,Z4057⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4838 u102 102),(R Z7252 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),Z5395,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R (R (R Z5757 u42 42) u106 106) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3259,Z6422,Z3259,Z3259⟩⟩,⟨⟨Z496,Z4964,(R Z7649 u28 28),Z496⟩,⟨Z1390,Z5479,Z1390,Z1390⟩,⟨Z2428,Z5842,Z2428,Z2428⟩,⟨Z3471,Z6634,Z3471,Z3471⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5200,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1654,(R Z5565 u93 93),Z1654,Z1654⟩,⟨(R u52 Z2677 52),Z6046,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3696,Z6820,Z3696,Z3696⟩⟩,⟨⟨(R u84 Z947 84),Z5312,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1848,(R Z5658 u102 102),Z1848,Z1848⟩,⟨(R u121 Z2950 121),(R Z6236 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4389 u93 93),(R Z6982 u28 28),(R Z4389 u93 93),(R Z4389 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4453 u117 117),(R Z6995 u28 28),(R u1 Z4 1)⟩,⟨(R u84 Z999 84),(R (R Z5317 u42 42) u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1857,(R (R Z5665 u42 42) u106 106),Z1857,Z1857⟩,⟨(R u121 Z2955 121),(R Z6254 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,Z4848,Z7260,Z270⟩,⟨Z1202,Z5401,Z1202,Z1202⟩,⟨Z2207,(R (R Z5762 u42 42) u106 106),Z2207,Z2207⟩,⟨(R u126 Z3293 126),Z6438,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z516 u15 15),(R (R (R Z4969 u42 42) u93 93) u106 106),(R Z7690 u28 28),(R Z516 u15 15)⟩,⟨(R u84 Z1422 84),Z5487,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u79 Z2437 79),(R Z5853 u117 117),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3491,Z6654,Z3491,Z3491⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5210,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1659,(R Z5574 u93 93),Z1659,Z1659⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6058,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,⟨Z3752,(R Z6840 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4579 u42 42) u106 106),Z7061,(R u65 Z32 65)⟩,⟨Z1032,(R (R Z5336 u93 93) u117 117),Z1032,Z1032⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R Z5694 u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u57 Z3021 57),(R Z6306 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4871,(R Z7402 u80 80),(R u7 Z336 7)⟩,⟨(R u57 Z1254 57),(R Z5422 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2277 108),(R (R Z5778 u42 42) u106 106),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3325,(R Z6494 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4993,(R Z7751 u28 28),(R (R Z570 u28 28) u44 44)⟩,⟨Z1443,Z5507,Z1443,Z1443⟩,⟨Z2507,(R Z5869 u117 117),Z2507,Z2507⟩,⟨Z3548,Z6725,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z827 1),(R Z5243 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1734 u42 42),Z5591,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2828,(R Z6112 u80 80),Z2828,Z2828⟩,⟨Z3827,Z6884,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4780 u117 117),(R Z7134 u28 28),(R u65 Z64 65)⟩,⟨Z1088,Z5356,Z1088,Z1088⟩,⟨(R u7 Z1993 7),(R (R (R Z5710 u42 42) u102 102) u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),(R Z6348 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4896,(R Z7491 u28 28),(R u1 Z405 1)⟩,⟨Z1328,(R Z5439 u117 117),Z1328,Z1328⟩,⟨(R u46 Z2304 46),Z5796,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3375,(R Z6534 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z606,(R (R Z5015 u42 42) u106 106),Z606,Z606⟩,⟨Z1554,(R Z5525 u93 93),Z1554,Z1554⟩,⟨(R Z2607 u116 116),Z5978,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3608,(R Z6754 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z884,(R (R Z5272 u42 42) u106 106),Z884,Z884⟩,⟨Z1787,Z5624,Z1787,Z1787⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6150,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,⟨Z3875,Z6903,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4809 u117 117),Z7204,(R Z162 u20 20)⟩,⟨Z1127,(R (R Z5379 u42 42) u106 106),Z1127,Z1127⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R Z5740 u102 102),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z3204 126),Z6398,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z477,Z4945,(R Z7594 u28 28),Z477⟩,⟨(R Z1365 u28 28),(R (R Z5465 u42 42) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,Z5827,Z2401,Z2401⟩,⟨Z3427,Z6584,Z3427,Z3427⟩⟩,⟨⟨Z663,Z5041,Z663,Z663⟩,⟨(R u79 Z1598 79),(R (R (R Z5548 u42 42) u93 93) u106 106),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2661 u116 116),Z6018,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3645,(R Z6787 u80 80),Z3645,Z3645⟩⟩,⟨⟨Z909,Z5301,Z909,Z909⟩,⟨(R u52 Z1821 52),Z5645,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2925 u116 116),Z6200,(R Z2925 u116 116),(R Z2925 u116 116)⟩,⟨(R (R Z4213 u42 42) u106 106),(R Z6938 u80 80),(R (R Z4213 u42 42) u106 106),(R (R Z4213 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4473 u42 42) u106 106),Z7002,(R u1 Z10 1)⟩,⟨(R u84 Z1007 84),Z5322,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1871,(R (R Z5669 u42 42) u106 106),Z1871,Z1871⟩,⟨(R u121 Z2959 121),Z6264,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z4854 u102 102),(R Z7293 u80 80),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1207 u20 20),Z5407,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 Z2216 108),(R (R Z5766 u42 42) u106 106),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u126 Z3303 126),Z6450,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4977 u93 93),(R Z7734 u28 28),(R u79 Z525 79)⟩,⟨Z1427,Z5494,Z1427,Z1427⟩,⟨(R u79 Z2446 79),(R Z5857 u117 117),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3501,Z6680,Z3501,Z3501⟩⟩,⟨⟨Z774,Z5217,Z774,Z774⟩,⟨(R u1 Z1677 1),(R Z5578 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2735,Z6068,Z2735,Z2735⟩,⟨Z3783,(R Z6845 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4737 u93 93),(R Z7071 u80 80),(R u1 Z36 1)⟩,⟨Z1046,Z5340,Z1046,Z1046⟩,⟨(R u46 Z1926 46),(R Z5698 u117 117),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z3031 57),(R Z6314 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4878,(R Z7423 u80 80),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5426 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2287 108),(R (R Z5782 u42 42) u106 106),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3335,Z6502,Z3335,Z3335⟩⟩,⟨⟨Z575,Z4997,Z7769,Z575⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5511 u42 42) u93 93) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2524 57),Z5954,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3566,Z6734,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5248 u42 42) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,(R Z5601 u102 102),Z1754,Z1754⟩,⟨Z2832,Z6120,Z2832,Z2832⟩,⟨Z3835,Z6888,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4788 u102 102),Z7152,(R u65 Z68 65)⟩,⟨Z1105,(R (R (R Z5363 u42 42) u102 102) u106 106),Z1105,Z1105⟩,⟨Z2030,(R (R (R Z5714 u42 42) u102 102) u106 106),Z2030,Z2030⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6358,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4900 u117 117),(R Z7522 u28 28),(R u65 Z422 65)⟩,⟨Z1338,(R (R Z5444 u42 42) u106 106),Z1338,Z1338⟩,⟨(R Z2342 u110 110),(R Z5807 u117 117),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3382,(R Z6544 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z5019 u42 42) u106 106),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1560,(R Z5531 u93 93),Z1560,Z1560⟩,⟨(R Z2612 u116 116),Z5988,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3614,Z6758,Z3614,Z3614⟩⟩,⟨⟨(R Z890 u20 20),(R (R Z5276 u42 42) u106 106),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1791,(R Z5628 u117 117),Z1791,Z1791⟩,⟨Z2878,(R Z6174 u80 80),Z2878,Z2878⟩,⟨Z3883,Z6910,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R (R Z4816 u42 42) u93 93) u106 106),Z7227,(R u84 Z181 84)⟩,⟨(R u7 Z1137 7),Z5384,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R Z5746 u102 102),Z2083,Z2083⟩,⟨Z3211,Z6408,Z3211,Z3211⟩⟩,⟨⟨Z487,(R Z4952 u93 93),Z7622,Z487⟩,⟨Z1373,(R (R (R Z5469 u42 42) u106 106) u117 117),Z1373,Z1373⟩,⟨Z2412,(R Z5832 u117 117),Z2412,Z2412⟩,⟨Z3441,Z6606,Z3441,Z3441⟩⟩,⟨⟨Z686,Z5050,Z686,Z686⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5552 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2665,Z6030,Z2665,Z2665⟩,⟨Z3661,Z6799,Z3661,Z3661⟩⟩,⟨⟨Z935,Z5305,Z935,Z935⟩,⟨(R u52 Z1828 52),(R Z5649 u117 117),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2929 u116 116),Z6212,(R Z2929 u116 116),(R Z2929 u116 116)⟩,⟨Z4291,(R Z6949 u28 28),Z4291,Z4291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4553 u42 42) u106 106),Z7042,(R u1 Z15 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5326,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1879,Z5681,Z1879,Z1879⟩,⟨(R u121 Z2963 121),Z6284,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4862 u42 42) u106 106),(R Z7299 u80 80),(R u7 Z305 7)⟩,⟨Z1223,(R Z5414 u117 117),Z1223,Z1223⟩,⟨(R u108 Z2222 108),(R (R (R Z5770 u42 42) u106 106) u117 117),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3317,Z6462,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z538 79),Z4982,(R Z7740 u28 28),(R u79 Z538 79)⟩,⟨Z1432,Z5498,Z1432,Z1432⟩,⟨(R u46 Z2458 46),Z5861,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3519,Z6713,Z3519,Z3519⟩⟩,⟨⟨(R Z780 u15 15),(R Z5222 u93 93),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u65 Z1695 65),(R (R Z5582 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6080,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3800,Z6851,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4745,(R Z7075 u80 80),(R u1 Z40 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5346,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z1937,(R Z5702 u117 117),Z1937,Z1937⟩,⟨(R u121 Z3045 121),(R Z6322 u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4888,(R (R Z7444 u28 28) u80 80),(R u7 Z344 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5431,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R Z2292 u106 106) 108),(R (R Z5786 u42 42) u106 106),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3351,Z6510,Z3351,Z3351⟩⟩,⟨⟨(R u108 Z582 108),(R Z5006 u102 102),Z7777,(R u108 Z582 108)⟩,⟨(R u126 Z1539 126),(R Z5515 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2547 121),Z5962,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,(R Z6738 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z854 65),Z5256,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u106 106),(R (R Z5610 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2839,(R Z6130 u28 28),Z2839,Z2839⟩,⟨Z3859,Z6892,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4795 u117 117),(R Z7188 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1116,(R Z5371 u102 102),Z1116,Z1116⟩,⟨Z2042,(R Z5723 u102 102),Z2042,Z2042⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6368,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z440,Z4929,Z7538,Z440⟩,⟨Z1353,Z5451,Z1353,Z1353⟩,⟨Z2347,(R Z5812 u117 117),Z2347,Z2347⟩,⟨Z3388,(R Z6558 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z632,Z5030,Z632,Z632⟩,⟨Z1568,(R (R Z5537 u93 93) u102 102),Z1568,Z1568⟩,⟨(R u52 Z2623 52),Z5996,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3619,(R Z6779 u80 80),Z3619,Z3619⟩⟩,⟨⟨Z897,(R Z5281 u117 117),Z897,Z897⟩,⟨Z1805,Z5637,Z1805,Z1805⟩,⟨(R u52 Z2897 52),Z6182,(R u52 Z2897 52),(R u52 Z2897 52)⟩,⟨Z4003,Z6924,Z4003,Z4003⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4828 u42 42) u106 106),(R Z7249 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),Z5391,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2121 121),(R (R Z5753 u42 42) u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6416,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z491 u106 106),Z4958,(R Z7645 u28 28),(R Z491 u106 106)⟩,⟨Z1384,Z5474,Z1384,Z1384⟩,⟨(R Z2423 u15 15),Z5837,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3447,Z6620,Z3447,Z3447⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z5196,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1637,(R Z5560 u93 93),Z1637,Z1637⟩,⟨(R u52 Z2671 52),Z6040,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3690,Z6812,Z3690,Z3690⟩⟩,⟨⟨(R Z942 u20 20),(R Z5309 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u52 Z1837 52),(R (R (R Z5653 u42 42) u102 102) u106 106),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u57 Z2947 57),Z6224,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4371 u93 93),(R Z6972 u28 28),(R Z4371 u93 93),(R Z4371 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4567 u42 42) u106 106),Z7048,(R u65 Z21 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z5330 u42 42) u93 93) u106 106),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1894,(R Z5689 u117 117),Z1894,Z1894⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6298 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4866 u42 42) u106 106),(R Z7359 u28 28),(R u7 Z313 7)⟩,⟨(R u57 Z1239 57),(R Z5418 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2273 108),(R (R Z5774 u42 42) u106 106),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3321,Z6476,Z3321,Z3321⟩⟩,⟨⟨Z548,Z4989,(R Z7745 u28 28),Z548⟩,⟨Z1436,Z5502,Z1436,Z1436⟩,⟨(R u108 Z2486 108),(R Z5865 u117 117),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3531,Z6719,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z814 1),(R Z5234 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z5587 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2821 u102 102) u117 117),Z6102,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z3806,Z6863,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4774 u42 42) u106 106),(R Z7108 u28 28),(R u1 Z44 1)⟩,⟨Z1076,Z5350,Z1076,Z1076⟩,⟨(R u7 Z1986 7),Z5706,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3055 121),(R Z6330 u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4892,(R Z7453 u80 80),(R u1 Z396 1)⟩,⟨Z1317,Z5435,Z1317,Z1317⟩,⟨(R u46 Z2296 46),Z5791,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3357,Z6522,Z3357,Z3357⟩⟩,⟨⟨(R u108 Z592 108),(R Z5011 u102 102),Z7822,(R u108 Z592 108)⟩,⟨(R u126 Z1545 126),(R Z5519 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u52 Z2564 52),(R Z5970 u80 80),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3591,Z6745,Z3591,Z3591⟩⟩,⟨⟨Z869,(R (R Z5268 u42 42) u106 106),Z869,Z869⟩,⟨Z1770,(R (R Z5614 u42 42) u106 106),Z1770,Z1770⟩,⟨Z2850,Z6138,Z2850,Z2850⟩,⟨Z3863,Z6896,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z141,(R Z4799 u93 93),(R Z7194 u80 80),Z141⟩,⟨Z1123,(R (R Z5375 u42 42) u106 106),Z1123,Z1123⟩,⟨Z2054,(R Z5735 u102 102),Z2054,Z2054⟩,⟨(R u126 Z3199 126),Z6376,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z461,Z4939,(R Z7589 u28 28),Z461⟩,⟨Z1361,(R Z5456 u102 102),Z1361,Z1361⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5817,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3415,Z6570,Z3415,Z3415⟩⟩,⟨⟨Z654,Z5036,Z654,Z654⟩,⟨(R Z1579 u15 15),(R (R (R Z5543 u42 42) u93 93) u106 106),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2657,Z6006,Z2657,Z2657⟩,⟨Z3635,(R (R Z6783 u28 28) u80 80),Z3635,Z3635⟩⟩,⟨⟨(R u84 Z904 84),Z5292,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5641,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2913,Z6190,Z2913,Z2913⟩,⟨Z4059,(R Z6934 u80 80),Z4059,Z4059⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4839 u42 42) u106 106),(R Z7254 u28 28),Z247⟩,⟨Z1182,Z5396,Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R (R Z5758 u42 42) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3260,Z6424,Z3260,Z3260⟩⟩,⟨⟨Z503,Z4965,(R Z7651 u28 28),Z503⟩,⟨Z1391,Z5480,Z1391,Z1391⟩,⟨Z2430,Z5844,Z2430,Z2430⟩,⟨Z3472,Z6636,Z3472,Z3472⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5202,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R Z1655 u80 80),(R Z5566 u93 93),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u52 Z2678 52),Z6048,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3716,Z6822,Z3716,Z3716⟩⟩,⟨⟨(R u84 Z952 84),(R Z5313 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 Z1849 108),(R (R Z5659 u102 102) u117 117),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2951 121),Z6240,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4405 u93 93) u117 117),Z6986,(R (R Z4405 u93 93) u117 117),(R (R Z4405 u93 93) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4455 u117 117),(R Z6998 u28 28),(R u1 Z5 1)⟩,⟨(R u84 Z1001 84),Z5318,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u108 Z1859 108),(R (R Z5666 u42 42) u106 106),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2956 121),(R Z6256 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z290,(R (R (R Z4849 u42 42) u102 102) u106 106),Z7272,Z290⟩,⟨(R Z1203 u20 20),Z5403,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2212 u44 44),(R (R Z5763 u42 42) u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3294 126),Z6440,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4971 u93 93),(R Z7691 u28 28),(R Z518 u15 15)⟩,⟨Z1423,Z5488,Z1423,Z1423⟩,⟨Z2439,Z5854,Z2439,Z2439⟩,⟨Z3496,Z6656,Z3496,Z3496⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R (R Z5212 u42 42) u106 106),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u1 Z1663 1),(R Z5575 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6060,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,⟨Z3754,(R Z6841 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4583 u42 42) u106 106),(R Z7068 u80 80),(R u65 Z33 65)⟩,⟨Z1034,(R Z5337 u93 93),Z1034,Z1034⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z5695,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u57 Z3022 57),(R Z6308 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4872 u117 117),(R Z7404 u80 80),(R u7 Z337 7)⟩,⟨(R u121 Z1265 121),(R Z5423 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2278 108),(R (R (R Z5779 u42 42) u106 106) u117 117),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3326,(R Z6496 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4994,(R Z7753 u28 28),(R (R Z571 u28 28) u44 44)⟩,⟨Z1458,Z5508,Z1458,Z1458⟩,⟨(R u57 Z2509 57),(R Z5870 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,Z6731,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),Z5245,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,Z5592,Z1735,Z1735⟩,⟨Z2829,Z6114,Z2829,Z2829⟩,⟨Z3829,Z6885,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4782,(R Z7136 u28 28),(R u65 Z65 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5357,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R (R (R Z5711 u42 42) u102 102) u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3060 121),Z6352,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4897,Z7492,(R u65 Z415 65)⟩,⟨Z1331,Z5441,Z1331,Z1331⟩,⟨Z2308,Z5801,Z2308,Z2308⟩,⟨Z3376,(R Z6536 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z609,(R (R Z5016 u42 42) u106 106),Z609,Z609⟩,⟨Z1555,(R Z5526 u93 93),Z1555,Z1555⟩,⟨(R Z2608 u116 116),Z5980,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3609,Z6755,Z3609,Z3609⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5273 u42 42) u106 106) u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1788,Z5625,Z1788,Z1788⟩,⟨(R (R (R Z2875 u87 87) u103 103) u117 117),Z6160,(R (R (R Z2875 u87 87) u103 103) u117 117),(R (R (R Z2875 u87 87) u103 103) u117 117)⟩,⟨Z3880,Z6905,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z163,Z4812,(R Z7205 u28 28),Z163⟩,⟨Z1128,(R (R Z5380 u42 42) u106 106),Z1128,Z1128⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R Z5741 u102 102),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z3206 126),Z6400,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z478,Z4947,(R Z7596 u28 28),Z478⟩,⟨(R Z1366 u28 28),(R (R Z5466 u42 42) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2402,(R Z5828 u117 117),Z2402,Z2402⟩,⟨Z3428,Z6592,Z3428,Z3428⟩⟩,⟨⟨(R u46 Z665 46),Z5042,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R Z1601 u87 87) u93 93),(R (R (R Z5549 u42 42) u93 93) u106 106),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R Z2662 u116 116),Z6020,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3647,(R Z6788 u80 80),Z3647,Z3647⟩⟩,⟨⟨Z910,Z5302,Z910,Z910⟩,⟨Z1822,Z5646,Z1822,Z1822⟩,⟨(R Z2926 u116 116),Z6202,(R Z2926 u116 116),(R Z2926 u116 116)⟩,⟨(R (R Z4215 u42 42) u106 106),(R Z6939 u80 80),(R (R Z4215 u42 42) u106 106),(R (R Z4215 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4475 u42 42) u106 106),Z7016,(R u1 Z12 1)⟩,⟨(R u84 Z1008 84),(R Z5323 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1874,(R (R Z5670 u42 42) u106 106),Z1874,Z1874⟩,⟨(R u121 Z2960 121),Z6268,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4855 u102 102) u117 117),(R Z7296 u80 80),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1208 u20 20),Z5409,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u108 Z2219 108),(R (R Z5767 u42 42) u106 106),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 Z3304 126),Z6452,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4978 u93 93),(R Z7735 u28 28),(R u79 Z526 79)⟩,⟨(R u84 Z1428 84),(R Z5495 u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2448 u103 103),(R Z5858 u117 117),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3503,Z6686,Z3503,Z3503⟩⟩,⟨⟨Z775,(R Z5218 u117 117),Z775,Z775⟩,⟨(R u65 Z1689 65),(R Z5579 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6070,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3793,(R Z6847 u28 28),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4738,(R (R Z7072 u28 28) u80 80),(R u1 Z37 1)⟩,⟨Z1047,(R Z5341 u102 102),Z1047,Z1047⟩,⟨Z1928,Z5699,Z1928,Z1928⟩,⟨(R u57 Z3032 57),(R Z6316 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4879 u117 117),(R (R Z7424 u28 28) u80 80),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R (R Z5427 u93 93) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R Z2289 u106 106) 108),(R (R (R Z5783 u42 42) u106 106) u117 117),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3337,Z6504,Z3337,Z3337⟩⟩,⟨⟨(R u108 Z576 108),Z4999,Z7771,(R u108 Z576 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5512 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z5956,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,Z6735,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z849 65),Z5250,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5606 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2833,Z6124,Z2833,Z2833⟩,⟨Z3837,Z6889,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4789 u42 42) u106 106),Z7158,(R u65 Z69 65)⟩,⟨Z1107,(R Z5364 u102 102),Z1107,Z1107⟩,⟨Z2035,(R (R (R Z5715 u42 42) u102 102) u106 106),Z2035,Z2035⟩,⟨(R u108 Z3103 108),Z6360,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u65 Z427 65),Z4901,Z7531,(R u65 Z427 65)⟩,⟨Z1339,Z5447,Z1339,Z1339⟩,⟨(R Z2344 u110 110),Z5808,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3384,(R Z6548 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z5020 u42 42) u106 106),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1562,(R (R (R (R Z5532 u42 42) u93 93) u102 102) u106 106),Z1562,Z1562⟩,⟨Z2613,(R Z5990 u28 28),Z2613,Z2613⟩,⟨Z3615,Z6759,Z3615,Z3615⟩⟩,⟨⟨(R u84 Z891 84),Z5277,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1793,Z5629,Z1793,Z1793⟩,⟨(R u52 Z2884 52),(R Z6176 u80 80),(R u52 Z2884 52),(R u52 Z2884 52)⟩,⟨Z3884,Z6920,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4822 u93 93) u117 117),(R Z7228 u28 28),(R u84 Z183 84)⟩,⟨(R u7 Z1139 7),Z5385,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),(R (R Z5748 u102 102) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3231,(R Z6410 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z488 u106 106),Z4953,(R Z7633 u28 28),(R Z488 u106 106)⟩,⟨Z1375,(R (R Z5470 u42 42) u106 106),Z1375,Z1375⟩,⟨Z2413,(R Z5834 u117 117),Z2413,Z2413⟩,⟨Z3443,Z6608,Z3443,Z3443⟩⟩,⟨⟨Z695,(R Z5052 u117 117),Z695,Z695⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5554 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2667 52),Z6032,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3663,(R Z6808 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R Z938 u20 20),Z5306,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u52 Z1830 52),Z5650,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2930 u116 116),Z6214,(R Z2930 u116 116),(R Z2930 u116 116)⟩,⟨Z4319,Z6952,Z4319,Z4319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4555 u42 42) u106 106),(R Z7043 u28 28),(R u1 Z16 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5327 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1885,(R Z5683 u117 117),Z1885,Z1885⟩,⟨(R u121 Z2964 121),Z6292,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4863 u42 42) u106 106),(R Z7300 u80 80),(R u7 Z306 7)⟩,⟨(R u84 Z1226 84),Z5415,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2224 108),(R (R Z5771 u42 42) u106 106),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3318,Z6464,Z3318,Z3318⟩⟩,⟨⟨(R Z543 u67 67),Z4983,(R Z7741 u28 28),(R Z543 u67 67)⟩,⟨Z1433,(R Z5499 u117 117),Z1433,Z1433⟩,⟨Z2463,Z5862,Z2463,Z2463⟩,⟨Z3521,Z6715,Z3521,Z3521⟩⟩,⟨⟨(R Z782 u15 15),(R (R (R Z5225 u42 42) u93 93) u106 106),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R u65 Z1698 65),(R (R Z5583 u93 93) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2809 126),Z6082,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3801,Z6855,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4746,(R Z7077 u80 80),(R u1 Z41 1)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z5347,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u46 Z1939 46),(R Z5703 u117 117),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z3046 121),(R Z6324 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,Z4889,(R (R Z7445 u28 28) u80 80),Z387⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5432 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2293 108),(R (R Z5787 u42 42) u106 106),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3352,Z6512,Z3352,Z3352⟩⟩,⟨⟨Z586,(R Z5007 u102 102),Z7781,Z586⟩,⟨(R u126 Z1541 126),(R Z5516 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2548 121),Z5964,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,Z6741,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z856 65),Z5257,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5611 u42 42) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2840,(R Z6132 u28 28),Z2840,Z2840⟩,⟨Z3860,Z6893,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4796,(R Z7191 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,(R Z5372 u102 102),Z1118,Z1118⟩,⟨Z2047,(R Z5726 u102 102),Z2047,Z2047⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6370,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z443,Z4932,(R Z7568 u28 28),Z443⟩,⟨Z1355,Z5452,Z1355,Z1355⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5814,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3390,(R Z6560 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5033,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R Z1574 u15 15),(R (R (R Z5538 u93 93) u102 102) u117 117),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2626,Z5998,Z2626,Z2626⟩,⟨Z3620,(R Z6780 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u84 Z901 84),Z5284,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5638,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6184,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R (R Z4009 u42 42) u106 106),Z6925,(R (R Z4009 u42 42) u106 106),(R (R Z4009 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4836,(R Z7250 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),Z5392,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),(R (R Z5755 u42 42) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3257,Z6418,Z3257,Z3257⟩⟩,⟨⟨(R Z492 u106 106),Z4961,(R Z7646 u28 28),(R Z492 u106 106)⟩,⟨Z1388,Z5476,Z1388,Z1388⟩,⟨(R Z2425 u15 15),(R Z5839 u117 117),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3469,Z6628,Z3469,Z3469⟩⟩,⟨⟨(R Z703 u110 110),(R Z5197 u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1641,(R Z5561 u93 93),Z1641,Z1641⟩,⟨(R u52 Z2672 52),(R Z6042 u80 80),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3691,Z6817,Z3691,Z3691⟩⟩,⟨⟨Z943,Z5310,Z943,Z943⟩,⟨Z1845,(R Z5655 u102 102),Z1845,Z1845⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6230,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4377 u93 93) u102 102),Z6973,(R (R Z4377 u93 93) u102 102),(R (R Z4377 u93 93) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4571 u42 42) u106 106),(R Z7058 u28 28),(R u65 Z22 65)⟩,⟨Z1023,(R Z5332 u93 93),Z1023,Z1023⟩,⟨Z1897,Z5690,Z1897,Z1897⟩,⟨Z3018,(R Z6300 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4867 u42 42) u106 106),(R Z7361 u28 28),(R u7 Z316 7)⟩,⟨(R u57 Z1242 57),(R Z5419 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2274 108),(R (R (R Z5775 u42 42) u106 106) u117 117),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3322,Z6484,Z3322,Z3322⟩⟩,⟨⟨Z551,Z4990,(R Z7747 u28 28),Z551⟩,⟨(R u84 Z1437 84),(R Z5504 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2488,Z5866,Z2488,Z2488⟩,⟨Z3545,Z6720,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5237 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R (R Z5588 u42 42) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2825,Z6104,Z2825,Z2825⟩,⟨Z3823,Z6864,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4775,(R Z7128 u28 28),(R u1 Z45 1)⟩,⟨Z1077,Z5351,Z1077,Z1077⟩,⟨(R u7 Z1987 7),Z5707,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3056 121),(R Z6332 u80 80),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4893,(R Z7456 u80 80),(R u1 Z398 1)⟩,⟨Z1319,Z5436,Z1319,Z1319⟩,⟨(R u46 Z2297 46),(R Z5792 u117 117),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3359,Z6524,Z3359,Z3359⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z5012 u42 42) u106 106),Z7831,(R Z593 u80 80)⟩,⟨(R u126 Z1546 126),(R Z5520 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u52 Z2576 52),(R Z5972 u80 80),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3593,Z6750,Z3593,Z3593⟩⟩,⟨⟨Z873,(R (R Z5269 u42 42) u106 106),Z873,Z873⟩,⟨Z1771,(R (R Z5615 u42 42) u106 106),Z1771,Z1771⟩,⟨Z2856,Z6142,Z2856,Z2856⟩,⟨Z3864,Z6898,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z152,Z4800,(R Z7195 u80 80),Z152⟩,⟨Z1124,(R (R Z5376 u42 42) u106 106),Z1124,Z1124⟩,⟨Z2055,(R Z5736 u102 102),Z2055,Z2055⟩,⟨(R u126 Z3200 126),Z6380,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z462 u42 42),Z4940,(R Z7590 u28 28),(R Z462 u42 42)⟩,⟨(R Z1362 u28 28),(R Z5462 u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5822,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3422,Z6572,Z3422,Z3422⟩⟩,⟨⟨(R u46 Z656 46),Z5037,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u79 Z1585 79),(R (R (R Z5544 u42 42) u93 93) u106 106),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2658,Z6008,Z2658,Z2658⟩,⟨Z3641,(R Z6784 u80 80),Z3641,Z3641⟩⟩,⟨⟨(R u84 Z905 84),Z5298,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5642,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2914,Z6192,Z2914,Z2914⟩,⟨(R (R Z4081 u42 42) u106 106),(R Z6935 u80 80),(R (R Z4081 u42 42) u106 106),(R (R Z4081 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨Z267,Z4841,(R Z7256 u28 28),Z267⟩,⟨Z1184,Z5397,Z1184,Z1184⟩,⟨(R Z2131 u106 106),(R (R Z5759 u42 42) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3261,Z6428,Z3261,Z3261⟩⟩,⟨⟨Z509,(R Z4966 u93 93),Z7652,Z509⟩,⟨Z1392,Z5481,Z1392,Z1392⟩,⟨(R u79 Z2431 79),Z5845,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3475,Z6644,Z3475,Z3475⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5206,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R Z1656 u80 80),(R Z5571 u93 93),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u52 Z2680 52),Z6052,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3719,Z6823,Z3719,Z3719⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5314,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1851,(R Z5662 u102 102),Z1851,Z1851⟩,⟨(R u121 Z2952 121),Z6244,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4407 u93 93) u117 117),(R Z6992 u28 28),(R (R Z4407 u93 93) u117 117),(R (R Z4407 u93 93) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4457,(R Z7000 u28 28),(R u1 Z6 1)⟩,⟨(R u84 Z1002 84),Z5319,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u108 Z1862 108),(R (R Z5667 u42 42) u106 106),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2957 121),Z6260,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4850 u102 102),Z7275,(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1205 u20 20),Z5405,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2213 u44 44),(R (R (R Z5764 u42 42) u106 106) u117 117),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3301 126),Z6446,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4972 u93 93),Z7704,(R Z519 u15 15)⟩,⟨(R u84 Z1425 84),Z5489,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u79 Z2440 79),Z5855,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3498,Z6664,Z3498,Z3498⟩⟩,⟨⟨Z770,Z5213,Z770,Z770⟩,⟨(R u1 Z1666 1),(R Z5576 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 (R Z2692 u20 20) 52),(R Z6062 u28 28),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,⟨Z3756,(R Z6842 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4587 u42 42) u106 106),(R Z7069 u80 80),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1038,(R Z5338 u93 93),Z1038,Z1038⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5696,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3029 57),(R (R Z6310 u28 28) u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4873,(R (R Z7413 u28 28) u80 80),(R u7 Z338 7)⟩,⟨(R u121 Z1270 121),(R Z5424 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2285 108),(R (R Z5780 u42 42) u106 106),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3327,Z6498,Z3327,Z3327⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4995,(R Z7762 u28 28),(R (R Z572 u28 28) u44 44)⟩,⟨Z1461,(R Z5509 u93 93),Z1461,Z1461⟩,⟨(R u57 Z2512 57),(R Z5871 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3563,Z6732,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z843 65),Z5246,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1736 u42 42),Z5597,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2830,Z6116,Z2830,Z2830⟩,⟨Z3830,(R Z6886 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4783,Z7137,(R u65 Z66 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5361,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R (R (R Z5712 u42 42) u102 102) u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3069,Z6354,Z3069,Z3069⟩⟩,⟨⟨(R u65 Z418 65),(R Z4898 u117 117),(R Z7502 u28 28),(R u65 Z418 65)⟩,⟨Z1336,Z5442,Z1336,Z1336⟩,⟨Z2310,Z5802,Z2310,Z2310⟩,⟨Z3378,(R Z6538 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z618,(R (R (R Z5017 u42 42) u106 106) u117 117),Z618,Z618⟩,⟨Z1557,(R Z5529 u93 93),Z1557,Z1557⟩,⟨(R Z2610 u116 116),Z5984,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3610,Z6756,Z3610,Z3610⟩⟩,⟨⟨(R Z886 u20 20),(R (R Z5274 u42 42) u106 106),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1789,Z5626,Z1789,Z1789⟩,⟨(R (R Z2876 u87 87) u103 103),Z6168,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,⟨Z3881,Z6906,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4813 u93 93),Z7206,(R Z164 u20 20)⟩,⟨(R u7 Z1132 7),(R (R Z5381 u42 42) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),(R Z5744 u102 102),(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z3208 126),Z6404,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z480,Z4950,Z7597,Z480⟩,⟨Z1370,(R (R Z5467 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2404,Z5829,Z2404,Z2404⟩,⟨Z3434,Z6600,Z3434,Z3434⟩⟩,⟨⟨Z683,Z5045,Z683,Z683⟩,⟨Z1606,(R (R (R Z5550 u42 42) u93 93) u106 106),Z1606,Z1606⟩,⟨(R Z2663 u116 116),Z6026,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3649,Z6794,Z3649,Z3649⟩⟩,⟨⟨Z915,(R Z5303 u117 117),Z915,Z915⟩,⟨(R u52 Z1824 52),(R Z5647 u117 117),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2927 u116 116),Z6204,(R Z2927 u116 116),(R Z2927 u116 116)⟩,⟨(R (R Z4275 u42 42) u106 106),(R Z6940 u80 80),(R (R Z4275 u42 42) u106 106),(R (R Z4275 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4491,Z7024,(R u1 Z13 1)⟩,⟨(R u84 Z1010 84),Z5324,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1876,(R (R Z5671 u42 42) u106 106),Z1876,Z1876⟩,⟨(R u121 Z2961 121),Z6272,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4859 u42 42) u106 106),(R (R Z7297 u28 28) u80 80),(R (R Z298 u69 69) u102 102)⟩,⟨(R u84 Z1219 84),Z5410,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2220 108),(R (R Z5768 u42 42) u106 106),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u126 Z3305 126),(R Z6456 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z529,(R Z4980 u102 102),(R Z7736 u28 28),Z529⟩,⟨(R u84 Z1429 84),Z5496,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2454,(R Z5859 u117 117),Z2454,Z2454⟩,⟨Z3505,Z6688,Z3505,Z3505⟩⟩,⟨⟨Z777,Z5220,Z777,Z777⟩,⟨(R u65 Z1692 65),(R Z5580 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6074,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3795,Z6848,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4739,(R Z7073 u80 80),(R u1 Z38 1)⟩,⟨Z1049,(R (R Z5342 u42 42) u106 106),Z1049,Z1049⟩,⟨Z1931,Z5700,Z1931,Z1931⟩,⟨(R u57 Z3033 57),(R Z6318 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4882,(R Z7425 u80 80),(R u7 Z342 7)⟩,⟨(R Z1282 u93 93),(R Z5429 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R Z2290 u106 106) 108),(R (R (R Z5784 u42 42) u106 106) u117 117),(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨Z3339,Z6506,Z3339,Z3339⟩⟩,⟨⟨Z580,Z5001,Z7773,Z580⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5513 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z5958,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3570,Z6736,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z851 65),Z5251,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5608 u42 42) u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2836,Z6126,Z2836,Z2836⟩,⟨Z3854,Z6890,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4793,Z7160,(R u65 Z70 65)⟩,⟨Z1108,(R Z5366 u102 102),Z1108,Z1108⟩,⟨Z2036,(R (R (R Z5716 u42 42) u102 102) u106 106),Z2036,Z2036⟩,⟨(R u108 Z3107 108),(R Z6362 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z428 65),Z4903,Z7532,(R u65 Z428 65)⟩,⟨Z1340,Z5448,Z1340,Z1340⟩,⟨(R Z2345 u110 110),Z5809,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3385,(R Z6550 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z625 u15 15),Z5021,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1564,(R (R Z5534 u93 93) u102 102),Z1564,Z1564⟩,⟨(R u52 Z2619 52),(R Z5992 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3616,(R Z6764 u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u84 Z892 84),Z5279,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1794,Z5631,Z1794,Z1794⟩,⟨(R u52 Z2885 52),Z6178,(R u52 Z2885 52),(R u52 Z2885 52)⟩,⟨Z3885,(R Z6922 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4824 u93 93),(R Z7238 u28 28),(R u84 Z187 84)⟩,⟨(R u7 Z1141 7),Z5387,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2097 57),(R Z5750 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6412 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z489 u106 106),(R Z4955 u102 102),(R Z7643 u28 28),(R Z489 u106 106)⟩,⟨Z1377,(R (R Z5471 u42 42) u106 106),Z1377,Z1377⟩,⟨Z2415,Z5835,Z2415,Z2415⟩,⟨Z3445,Z6610,Z3445,Z3445⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z5054,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5558 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2668 52),Z6034,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3665,Z6809,Z3665,Z3665⟩⟩,⟨⟨(R Z940 u20 20),(R Z5307 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1831,Z5651,Z1831,Z1831⟩,⟨(R u57 Z2939 57),Z6216,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4331 u42 42) u106 106),(R Z6961 u28 28),(R (R Z4331 u42 42) u106 106),(R (R Z4331 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4559 u42 42) u106 106),Z7045,(R u1 Z17 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5328 u93 93),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1888,Z5684,Z1888,Z1888⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6294 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4864 u42 42) u106 106) u117 117),(R Z7322 u28 28),(R u7 Z309 7)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5416,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u108 Z2225 108),(R (R Z5772 u42 42) u106 106),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3319,Z6468,Z3319,Z3319⟩⟩,⟨⟨Z546,Z4984,(R Z7742 u28 28),Z546⟩,⟨(R u84 Z1434 84),Z5500,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u46 Z2469 46),(R Z5863 u117 117),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3522,(R Z6716 u80 80),Z3522,Z3522⟩⟩,⟨⟨(R Z783 u15 15),(R Z5227 u93 93),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R u65 Z1700 65),(R Z5584 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2813 126),Z6092,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3803,Z6856,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4750,Z7088,(R u1 Z42 1)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5348 u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1981 7),(R Z5704 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3047 121),(R Z6326 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4890 u117 117),(R (R Z7446 u28 28) u80 80),(R u1 Z389 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5433 u42 42) u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R Z2294 u106 106) 108),(R (R Z5788 u42 42) u106 106),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3353,Z6514,Z3353,Z3353⟩⟩,⟨⟨(R u108 Z587 108),(R Z5009 u102 102),Z7797,(R u108 Z587 108)⟩,⟨(R u126 Z1542 126),(R (R Z5517 u93 93) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2556 u117 117),Z5966,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3579,Z6742,Z3579,Z3579⟩⟩,⟨⟨Z859,(R (R (R Z5258 u42 42) u102 102) u106 106),Z859,Z859⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5612 u42 42) u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2842,Z6134,Z2842,Z2842⟩,⟨Z3861,Z6894,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4797,(R (R Z7192 u28 28) u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R (R Z5373 u42 42) u106 106),Z1119,Z1119⟩,⟨Z2052,(R Z5727 u102 102),Z2052,Z2052⟩,⟨(R u126 Z3195 126),Z6372,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z452,Z4935,(R Z7578 u28 28),Z452⟩,⟨Z1358,Z5453,Z1358,Z1358⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5815,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3412,(R Z6566 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z652,Z5034,Z652,Z652⟩,⟨(R Z1577 u15 15),(R (R Z5540 u93 93) u102 102),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2632,Z6002,Z2632,Z2632⟩,⟨Z3632,(R Z6781 u80 80),Z3632,Z3632⟩⟩,⟨⟨(R u84 Z902 84),Z5287,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5639 u117 117),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2907,Z6186,Z2907,Z2907⟩,⟨(R (R Z4011 u42 42) u106 106),Z6926,(R (R Z4011 u42 42) u106 106),(R (R Z4011 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4837,(R Z7251 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5393 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),(R (R Z5756 u42 42) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3258,Z6420,Z3258,Z3258⟩⟩,⟨⟨Z493,(R Z4962 u117 117),(R Z7647 u28 28),Z493⟩,⟨Z1389,(R Z5477 u117 117),Z1389,Z1389⟩,⟨(R Z2427 u15 15),Z5840,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3470,Z6632,Z3470,Z3470⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5198 u42 42) u106 106),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R Z1653 u80 80),(R (R Z5562 u93 93) u117 117),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u52 Z2674 52),(R Z6044 u80 80),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3692,Z6818,Z3692,Z3692⟩⟩,⟨⟨(R u84 Z945 84),Z5311,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 Z1846 108),(R Z5656 u102 102),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2949 121),Z6232,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R (R Z4383 u42 42) u93 93) u106 106),Z6976,(R (R (R Z4383 u42 42) u93 93) u106 106),(R (R (R Z4383 u42 42) u93 93) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4575 u42 42) u106 106) u117 117),Z7059,(R u65 Z23 65)⟩,⟨Z1025,(R Z5334 u93 93),Z1025,Z1025⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z5692,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u57 Z3019 57),(R Z6302 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4868,(R Z7399 u80 80),(R (R u7 Z317 7) u15 15)⟩,⟨(R u57 Z1248 57),(R (R Z5420 u93 93) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2275 108),(R (R Z5776 u42 42) u106 106),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3323,Z6490,Z3323,Z3323⟩⟩,⟨⟨Z557,(R Z4991 u102 102),(R Z7748 u28 28),Z557⟩,⟨(R u84 Z1438 84),(R Z5505 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 Z2497 108),Z5867,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3546,Z6722,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z823 1),Z5239,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,Z5589,Z1706,Z1706⟩,⟨Z2826,Z6108,Z2826,Z2826⟩,⟨Z3824,Z6868,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4778,(R Z7129 u28 28),(R u65 Z62 65)⟩,⟨Z1079,(R Z5352 u102 102),Z1079,Z1079⟩,⟨(R u7 Z1990 7),(R (R (R Z5708 u42 42) u102 102) u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3057 121),(R Z6340 u80 80),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4894 u117 117),(R Z7468 u80 80),(R u1 Z401 1)⟩,⟨Z1322,Z5437,Z1322,Z1322⟩,⟨(R u46 Z2299 46),Z5794,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3372,Z6530,Z3372,Z3372⟩⟩,⟨⟨Z599,(R (R Z5013 u42 42) u106 106),Z599,Z599⟩,⟨(R Z1547 u93 93),(R (R Z5521 u93 93) u102 102),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5974,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3594,Z6751,Z3594,Z3594⟩⟩,⟨⟨Z881,(R (R Z5270 u42 42) u106 106),Z881,Z881⟩,⟨Z1773,(R (R Z5616 u42 42) u106 106),Z1773,Z1773⟩,⟨(R (R Z2872 u103 103) u117 117),Z6144,(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩,⟨Z3866,Z6900,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4803 u42 42) u106 106),(R Z7201 u80 80),Z156⟩,⟨Z1125,(R (R Z5377 u42 42) u106 106),Z1125,Z1125⟩,⟨Z2073,(R Z5737 u102 102),Z2073,Z2073⟩,⟨(R u126 Z3201 126),Z6382,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z469,(R Z4941 u102 102),(R Z7591 u28 28),Z469⟩,⟨(R Z1363 u28 28),(R Z5463 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5823,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3424,Z6576,Z3424,Z3424⟩⟩,⟨⟨Z657,Z5039,Z657,Z657⟩,⟨Z1586,(R (R (R Z5545 u42 42) u93 93) u106 106),Z1586,Z1586⟩,⟨Z2659,Z6010,Z2659,Z2659⟩,⟨Z3642,(R Z6785 u80 80),Z3642,Z3642⟩⟩,⟨⟨(R u84 Z906 84),(R Z5299 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1818,(R Z5643 u117 117),Z1818,Z1818⟩,⟨Z2920,(R Z6194 u28 28),Z2920,Z2920⟩,⟨(R (R Z4083 u42 42) u106 106),(R (R Z6936 u28 28) u80 80),(R (R Z4083 u42 42) u106 106),(R (R Z4083 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨Z268,Z4843,Z7257,Z268⟩,⟨Z1196,Z5398,Z1196,Z1196⟩,⟨Z2189,(R (R Z5760 u42 42) u106 106),Z2189,Z2189⟩,⟨(R u126 Z3291 126),Z6430,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4967 u93 93),Z7659,(R Z514 u15 15)⟩,⟨Z1393,Z5483,Z1393,Z1393⟩,⟨Z2433,Z5846,Z2433,Z2433⟩,⟨Z3488,Z6650,Z3488,Z3488⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5208 u93 93),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R Z1657 u80 80),(R Z5572 u93 93),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u52 Z2683 52),Z6054,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3722,Z6833,Z3722,Z3722⟩⟩,⟨⟨(R u84 Z997 84),Z5315,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 Z1853 108),(R (R Z5663 u42 42) u106 106),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2953 121),Z6248,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4431 u42 42) u106 106),(R Z6993 u28 28),(R (R Z4431 u42 42) u106 106),(R (R Z4431 u42 42) u106 106)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36267 ok36267)
