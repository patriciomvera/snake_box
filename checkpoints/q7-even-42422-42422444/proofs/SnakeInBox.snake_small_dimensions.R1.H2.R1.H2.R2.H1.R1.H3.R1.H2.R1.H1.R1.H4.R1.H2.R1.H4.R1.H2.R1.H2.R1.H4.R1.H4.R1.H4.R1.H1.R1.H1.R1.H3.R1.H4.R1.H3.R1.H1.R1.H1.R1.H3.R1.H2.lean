import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s31646 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83572212711448) (lf 90117) (lf 90117)) (node (lf 14966841503) (lf 1116978477548650524) (lf 14966841503) (lf 14966841503)) (node (lf 105565935485086) (lf 1117015860944044122) (lf 105565935485086) (lf 105565935485086)) (node (lf 16712016101) (lf 936831191771381782) (lf 16712016101) (lf 16712016101))) (node (node (lf 9887580933094851559428) (lf 7114014731) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15369412773) (lf 131952938975276) (lf 15369412773) (lf 15369412773)) (node (lf 15638012101) (lf 1130491477332590612) (lf 15638012101) (lf 15638012101)) (lf 1859795)) (node (node (lf 12013707411) (lf 6715389545532692463640) (lf 12013707411) (lf 12013707411)) (node (lf 95119232770189) (lf 8265105215404137693238) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 1130525563401519142) (lf 1728595) (lf 1728595)) (lf 3293453)) (node (node (lf 88520954929289) (lf 1026904285038542872) (lf 88520954929289) (lf 88520954929289)) (node (lf 12282388627) (lf 900825485704495168) (lf 12282388627) (lf 12282388627)) (node (lf 53332287299617) (lf 5534689831825006821388) (lf 53332287299617) (lf 53332287299617)) (lf 3350935))) (node (node (node (lf 1597579) (lf 10470121500) (lf 1597579) (lf 1597579)) (node (lf 106113677910173) (lf 7084360466799689891884) (lf 106113677910173) (lf 106113677910173)) (node (lf 17248559265) (lf 1117015860944126048) (lf 17248559265) (lf 17248559265)) (node (lf 1941677) (lf 738678305724858400) (lf 1941677) (lf 1941677))) (node (node (lf 253959) (lf 1117002668079775816) (lf 253959) (lf 253959)) (node (lf 12282355879) (lf 8265006135112823734324) (lf 12282355879) (lf 12282355879)) (node (lf 14027415693) (lf 1130507970141470742) (lf 14027415693) (lf 14027415693)) (lf 1117028512710705334)) (node (node (lf 99516339626131) (lf 819738698957897752) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 1026920777712959542) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 138000521166896) (lf 1761367) (lf 1761367)) (lf 3162395)) (node (node (lf 85232590957989897410068490) (lf 8855211860285916020764) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11437512784544503578662) (lf 8412724209487914467392) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7181459491) (lf 6272640659568023879692) (lf 7181459491) (lf 7181459491)) (lf 3277139))) (node (node (node (lf 9463472261) (lf 1116987274916986924) (lf 9463472261) (lf 9463472261)) (node (lf 1335331) (lf 94565114003500) (lf 1335331) (lf 1335331)) (node (lf 55530236715075) (lf 136355548954736) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407076245678) (lf 1044928583044513828) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 927837191354318986) (lf 125351439925259) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1351817) (lf 1116991671688183860) (lf 1351817) (lf 1351817)) (node (lf 7449731147) (lf 137999044771866) (lf 7449731147) (lf 7449731147)) (lf 17249018097)) (node (node (lf 84023517438318590189256710) (lf 8265006119719660945432) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446959) (lf 1008916274136809530) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287234073) (lf 138004280197194) (lf 53332287234073) (lf 53332287234073)) (lf 3227943)) (node (node (lf 88521223397525) (lf 8412535038512355262492) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581237) (lf 8265105225299742343240) (lf 1581237) (lf 1581237)) (node (lf 1062977070778040484) (lf 675621313871790100) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3457387))) (node (node (node (lf 9740205143287027277830) (lf 100059450884103) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 55528894275619) (lf 8486466138791496826924) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503794371) (lf 1130534357481406472) (lf 15503794371) (lf 15503794371)) (node (lf 9445818464107210014896) (lf 8191264200311683235902) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10805715081) (lf 16643981323) (lf 10805715081) (lf 10805715081)) (node (lf 90068884532267569981440010) (lf 1116992771199549494) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396644407632502259728) (lf 1130494776941264932) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3318163)) (node (node (lf 13745439023113) (lf 8486466127796380549144) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174686381) (lf 1080987063388209210) (lf 16174686381) (lf 16174686381)) (node (lf 12913153249393488019486) (lf 5682272789415183171592) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3309873)) (node (node (lf 4228128799) (lf 864776896402423836) (lf 4228128799) (lf 4228128799)) (node (lf 12685058205) (lf 117654858448982) (lf 12685058205) (lf 12685058205)) (node (lf 16577847527) (lf 6272613643467817746454) (lf 16577847527) (lf 16577847527)) (lf 3473785)))) (node (node (node (node (lf 286727) (lf 85765799510027) (lf 286727) (lf 286727)) (node (lf 35736342749209) (lf 9150593952646429409308) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356162593) (lf 126450951569498) (lf 35738356162593) (lf 35738356162593)) (node (lf 16712016073) (lf 6272613645666841002010) (lf 16712016073) (lf 16712016073))) (node (node (lf 10537279629) (lf 136348770959418) (lf 10537279629) (lf 10537279629)) (node (lf 125905692565637) (lf 819754094268170292) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638012041) (lf 1130500273425743892) (lf 15638012041) (lf 15638012041)) (lf 2023543)) (node (node (lf 14161207443) (lf 9150359763266782461976) (lf 14161207443) (lf 14161207443)) (node (lf 8707655931444491223180) (lf 1008906378532306998) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12470404365078690807826) (lf 1130507971483648042) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3260687)) (node (node (lf 10805780629) (lf 10201415704) (lf 10805780629) (lf 10805780629)) (node (lf 169328347856916) (lf 8412679173491640680512) (lf 169328347856916) (lf 169328347856916)) (node (lf 141302345375905) (lf 5682272791614206427148) (lf 141302345375905) (lf 141302345375905)) (lf 3473729))) (node (node (node (lf 873787397950750852) (lf 819749699509993516) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 106113677893785) (lf 819749694074175532) (lf 106113677893785) (lf 106113677893785)) (node (lf 5033730115) (lf 136354475212896) (lf 5033730115) (lf 5033730115)) (node (lf 62129856929839) (lf 1044931881311010848) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 647215) (lf 123154631229530) (lf 647215) (lf 647215)) (node (lf 1035927981531652258) (lf 7896107282434980642868) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14027366541) (lf 1130525562327777302) (lf 14027366541) (lf 14027366541)) (lf 206716307161176)) (node (node (lf 10537345173) (lf 819738701105381400) (lf 10537345173) (lf 10537345173)) (node (lf 11879702695) (lf 126456051843126) (lf 11879702695) (lf 11879702695)) (node (lf 12618104419557713788950) (lf 1130511271360757822) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3293467)) (node (node (lf 85772310036618) (lf 7084360458003596869660) (lf 85772310036618) (lf 85772310036618)) (node (lf 12282388647) (lf 123158187999296) (lf 12282388647) (lf 12282388647)) (node (lf 15504007363) (lf 765688908372852748) (lf 15504007363) (lf 15504007363)) (lf 3277151))) (node (node (node (lf 11074117765) (lf 819754097556504628) (lf 11074117765) (lf 11074117765)) (node (lf 11208532131) (lf 7896071249239915102252) (lf 11208532131) (lf 11208532131)) (node (lf 1614019) (lf 1130488177992351752) (lf 1614019) (lf 1614019)) (node (lf 202317723713584) (lf 8781505954281794551846) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 3288473613) (lf 15301640199) (lf 3288473613) (lf 3288473613)) (node (lf 15637815433) (lf 8855464075059188760628) (lf 15637815433) (lf 15637815433)) (node (lf 14966989007) (lf 1130493677161185312) (lf 14966989007) (lf 14966989007)) (lf 17248952513)) (node (node (lf 84023517546408279781031942) (lf 8855301930079440338968) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62126769446929) (lf 1008923970718318650) (lf 62126769446929) (lf 62126769446929)) (node (lf 6376087627) (lf 138004280246352) (lf 6376087627) (lf 6376087627)) (lf 3195179)) (node (node (lf 88521223348365) (lf 100066027552796) (lf 88521223348365) (lf 88521223348365)) (node (lf 2040001) (lf 1117002666804461640) (lf 2040001) (lf 2040001)) (node (lf 1892455) (lf 693635712381304852) (lf 1892455) (lf 1892455)) (lf 3342703))) (node (node (node (lf 1138699) (lf 1008906381418037302) (lf 1138699) (lf 1138699)) (node (lf 55528894275589) (lf 11543461932) (lf 55528894275589) (lf 55528894275589)) (node (lf 15503909071) (lf 1130493675819008012) (lf 15503909071) (lf 15503909071)) (node (lf 9445818463007429755056) (lf 127556100227134) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14027071633) (lf 6715317487938654404632) (lf 14027071633) (lf 14027071633)) (node (lf 95668988559498) (lf 864791190053584950) (lf 95668988559498) (lf 95668988559498)) (node (lf 16174948559) (lf 1130514568150859812) (lf 16174948559) (lf 16174948559)) (lf 3514795)) (node (node (lf 48929945346057) (lf 117657945423896) (lf 48929945346057) (lf 48929945346057)) (node (lf 8855301943827497320592) (lf 1080989262411497530) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123160269340878) (lf 693629115311538184) (lf 123160269340878) (lf 123160269340878)) (lf 3473717)) (node (node (lf 4228112407) (lf 864776897476165660) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244535) (lf 8855446079352376918102) (lf 35738356244535) (lf 35738356244535)) (node (lf 132506789404901) (lf 1044923084546768918) (lf 132506789404901) (lf 132506789404901)) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 85771235835932) (lf 548899) (lf 548899)) (node (lf 53330676293661) (lf 125354795368476) (lf 53330676293661) (lf 53330676293661)) (node (lf 1441187619047604256) (lf 868442) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1630363545429098538) (lf 6493992588950267789338) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11611119757) (lf 1026926277485690944) (lf 11611119757) (lf 11611119757)) (node (lf 56628540203047) (lf 100067638165556) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979639883) (lf 1130525562193559572) (lf 58829979639883) (lf 58829979639883)) (lf 7986798679)) (node (node (lf 1220629) (lf 7084360455804573614104) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 12214550582) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 138000118513706) (lf 14430134467) (lf 14430134467)) (lf 3195157)) (node (node (lf 1269787) (lf 6641602571436743295004) (lf 1269787) (lf 1269787)) (node (lf 12148170901) (lf 117660629778496) (lf 12148170901) (lf 12148170901)) (node (lf 1153045214564843680) (lf 5903651734897633214476) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3195205))) (node (node (node (lf 2483101701) (lf 963864887586111532) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454621) (lf 8264961094718503436332) (lf 123708011454621) (lf 123708011454621)) (node (lf 1614019) (lf 1080989262411546724) (lf 1614019) (lf 1614019)) (node (lf 61030076833839) (lf 1044939577892519968) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433745) (lf 737287) (lf 1433745) (lf 1433745)) (node (lf 15637733541) (lf 109963242962996) (lf 15637733541) (lf 15637733541)) (node (lf 129756332376204) (lf 1130493676758532122) (lf 129756332376204) (lf 129756332376204)) (lf 140754200477928)) (node (node (lf 12147990677) (lf 8855256894083166552088) (lf 12147990677) (lf 12147990677)) (node (lf 12819226795) (lf 900825483422728250) (lf 12819226795) (lf 12819226795)) (node (lf 1108007568553951382) (lf 1130525565012131902) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211553)) (node (node (lf 18143888236557) (lf 8412526031313100505116) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653868811560468630) (lf 125357211287616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 55531981545509) (lf 855760900920426508) (lf 55531981545509) (lf 55531981545509)) (lf 3391845))) (node (node (node (lf 13221798021) (lf 1008905281906409524) (lf 13221798021) (lf 13221798021)) (node (lf 11476983971) (lf 8855301941074556616748) (lf 11476983971) (lf 11476983971)) (node (lf 15369576645) (lf 1130496974085505032) (lf 15369576645) (lf 15369576645)) (node (lf 132507192074417) (lf 855777393594843178) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5435957257) (lf 131948912394247) (lf 5435957257) (lf 5435957257)) (node (lf 32438747504683) (lf 131953475846196) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714443) (lf 1130507970812559392) (lf 16040714443) (lf 16040714443)) (lf 3187075)) (node (node (lf 118209782210711) (lf 900803494398197784) (lf 118209782210711) (lf 118209782210711)) (node (lf 91882494649641645491191824) (lf 123151745499194) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 794715) (lf 138004682096728) (lf 794715) (lf 794715)) (lf 3391789)) (node (node (lf 720662262378037388) (lf 85767947239452) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34638576050203) (lf 8855464086054305038408) (lf 34638576050203) (lf 34638576050203)) (node (lf 1612353544697692198) (lf 6272640663966070390804) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3539313))) (node (node (node (lf 614411) (lf 12214255627) (lf 614411) (lf 614411)) (node (lf 12148056227) (lf 123156845821996) (lf 12148056227) (lf 12148056227)) (node (lf 126458200178888) (lf 1130507969470382092) (lf 126458200178888) (lf 126458200178888)) (node (lf 679987) (lf 127556502880324) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 7895909108658213191704) (lf 1543675923) (lf 1543675923)) (node (lf 24741897609229) (lf 864791191127326774) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399313) (lf 1130534359360454692) (lf 14027399313) (lf 14027399313)) (lf 3211529)) (node (node (lf 48930482233353) (lf 1080947480969560088) (lf 48930482233353) (lf 48930482233353)) (node (lf 3557187603) (lf 131948912394298) (lf 3557187603) (lf 3557187603)) (node (lf 122609909481630) (lf 6493992579054663139336) (lf 122609909481630) (lf 122609909481630)) (lf 3522871)) (node (node (lf 10805829783) (lf 7896107269240841109532) (lf 10805829783) (lf 10805829783)) (node (lf 35738356211743) (lf 8855464093750886432854) (lf 35738356211743) (lf 35738356211743)) (node (lf 136905372803303) (lf 6494019608349008805910) (lf 136905372803303) (lf 136905372803303)) (lf 702645114081869848)))) (node (node (node (node (lf 1335429) (lf 85769020735499) (lf 1335429) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 1116978477548781596) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691323553) (lf 8486529217773582450784) (lf 106115691323553) (lf 106115691323553)) (node (lf 1974509) (lf 7010528444612839030810) (lf 1974509) (lf 1974509))) (node (node (lf 253969) (lf 1116998268757737483) (lf 253969) (lf 253969)) (node (lf 10847144912193109417990) (lf 1026919677798334516) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12175328519692063694858) (lf 1130493676490096662) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 16712130775)) (node (node (lf 29139004497941) (lf 8264952076524132401176) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 8855446061760190873654) (lf 7449485359) (lf 7449485359)) (node (lf 1720468) (lf 1130507971886301232) (lf 1720468) (lf 1720468)) (lf 3277079)) (node (node (lf 50031738740763) (lf 774704903854850076) (lf 50031738740763) (lf 50031738740763)) (node (lf 1499191) (lf 105560230543424) (lf 1499191) (lf 1499191)) (node (lf 7181475939) (lf 7453178237092054122508) (lf 7181475939) (lf 7181475939)) (lf 3244363))) (node (node (node (lf 4630618117) (lf 1026915282369413164) (lf 4630618117) (lf 4630618117)) (node (lf 8265006124671624773784) (lf 100067101294636) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1663171) (lf 15435907174) (lf 1663171) (lf 1663171)) (node (lf 132507192058031) (lf 127554086961184) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695883) (lf 1117015862219309152) (lf 1695883) (lf 1695883)) (node (lf 1368201) (lf 8855401024664405458996) (lf 1368201) (lf 1368201)) (node (lf 5436465227) (lf 1130507970409906202) (lf 5436465227) (lf 5436465227)) (lf 2105581)) (node (node (lf 30238650343447) (lf 1035911484024504344) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 105560230330426) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882121) (lf 1130534361507938372) (lf 66526426882121) (lf 66526426882121)) (lf 3195173)) (node (node (lf 18143888187405) (lf 7084369465202851627036) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581239) (lf 12885770304) (lf 1581239) (lf 1581239)) (node (lf 1603336999258325028) (lf 5903633724897170210836) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359079))) (node (node (node (lf 1122313) (lf 1116991671687872523) (lf 1122313) (lf 1122313)) (node (lf 15235113123) (lf 8412616112101741101100) (lf 15235113123) (lf 15235113123)) (node (lf 1876165) (lf 1130517864806744072) (lf 1876165) (lf 1876165)) (node (lf 141303419314385) (lf 8781505959779352690736) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9731940489) (lf 1138794) (lf 9731940489) (lf 9731940489)) (node (lf 58827831894059) (lf 100061598400566) (lf 58827831894059) (lf 58827831894059)) (node (lf 1712209) (lf 137999447425056) (lf 1712209) (lf 1712209)) (lf 3252619)) (node (node (lf 963870386419859607) (lf 109961363914776) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12953460911) (lf 131948912263226) (lf 12953460911) (lf 12953460911)) (node (lf 1826911) (lf 6051162634893771505672) (lf 1826911) (lf 1826911)) (lf 3178801)) (node (node (lf 846764701413179532) (lf 85769020981276) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1414162721943142426) (lf 13422641224) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16577798375) (lf 7010555462912068419604) (lf 16577798375) (lf 16577798375)) (lf 3375481))) (node (node (node (lf 1663115) (lf 6040272907) (lf 1663115) (lf 1663115)) (node (lf 12148121765) (lf 125355869110316) (lf 12148121765) (lf 12148121765)) (node (lf 44535120437257) (lf 138004279689228) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023603) (lf 130857453863000) (lf 2023603) (lf 2023603))) (node (node (lf 5570224147) (lf 702645111867277336) (lf 5570224147) (lf 5570224147)) (node (lf 1351104630041640972) (lf 8265042165009354391606) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132506252353737) (lf 1130511269750145062) (lf 132506252353737) (lf 132506252353737)) (lf 3178765)) (node (node (lf 10330573015638421438472) (lf 8855446045267516456984) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12282405043) (lf 16643981370) (lf 12282405043) (lf 12282405043)) (node (lf 53332689952801) (lf 8781505937789120135176) (lf 53332689952801) (lf 53332689952801)) (lf 3473723)) (node (node (lf 12819095707) (lf 8486466129995403804700) (lf 12819095707) (lf 12819095707)) (node (lf 11732417495893667069982) (lf 14362165334) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15638257865) (lf 1044939577221431318) (lf 15638257865) (lf 15638257865)) (lf 900803497686532120))))) (node (node (node (node (node (lf 155653) (lf 1116976279800709144) (lf 155653) (lf 155653)) (node (lf 8191210140627843104918) (lf 10469720092) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864796144030826654) (lf 15033172058) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638241481) (lf 127553415872534) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887652990688889487364) (lf 9329000506) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15369281669) (lf 136350985551916) (lf 15369281669) (lf 15369281669)) (node (lf 13490495625) (lf 1130493676355878932) (lf 13490495625) (lf 13490495625)) (lf 1859763)) (node (node (lf 14161191059) (lf 7084324427007554584600) (lf 14161191059) (lf 14161191059)) (node (lf 97318390243469) (lf 8412679167994082541622) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 138004279902246) (lf 6107619411) (lf 6107619411)) (lf 3162383)) (node (node (lf 10805780631) (lf 8855464059666025971736) (lf 10805780631) (lf 10805780631)) (node (lf 819754100241744018) (lf 109964048269376) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 141302345490641) (lf 5682263784414951669772) (lf 141302345490641) (lf 141302345490641)) (lf 3375425))) (node (node (node (lf 1335443) (lf 810742494416699403) (lf 1335443) (lf 1335443)) (node (lf 123705863954589) (lf 7896017206044386557996) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197630113) (lf 15033253984) (lf 141300197630113) (lf 141300197630113)) (node (lf 1957999) (lf 747685504979615776) (lf 1957999) (lf 1957999))) (node (node (lf 647175) (lf 13422362631) (lf 647175) (lf 647175)) (node (lf 15503646887) (lf 8412580087702768582708) (lf 15503646887) (lf 15503646887)) (node (lf 13624713357) (lf 1130514567211335702) (lf 13624713357) (lf 13624713357)) (lf 2039929)) (node (node (lf 10537312403) (lf 7084369463003828371480) (lf 10537312403) (lf 10537312403)) (node (lf 7449468967) (lf 8855464076158700388406) (lf 7449468967) (lf 7449468967)) (node (lf 52232775720983) (lf 1130525564072607792) (lf 52232775720983) (lf 52232775720983)) (lf 3195163)) (node (node (lf 87421711769747) (lf 94568469331996) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437512784544503578646) (lf 1008911876761583680) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504023779) (lf 747674509863337996) (lf 15504023779) (lf 15504023779)) (lf 3359063))) (node (node (node (lf 10000343173) (lf 11543085063) (lf 10000343173) (lf 10000343173)) (node (lf 2617548835) (lf 1080958476085575724) (lf 2617548835) (lf 2617548835)) (node (lf 55530236715013) (lf 1130480481410842632) (lf 55530236715013) (lf 55530236715013)) (node (lf 1974385) (lf 8781505953182282924068) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 1080989262411497483) (lf 1187857) (lf 1187857)) (node (lf 1908901) (lf 12080332852) (lf 1908901) (lf 1908901)) (node (lf 7449862223) (lf 1130525562596212762) (lf 7449862223) (lf 7449862223)) (lf 17249018081)) (node (node (lf 84023517546408279848181778) (lf 8412580072309605793816) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 35737416605713) (lf 1026930672914726970) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769369) (lf 1130534361910591562) (lf 66526963769369) (lf 66526963769369)) (lf 3260711)) (node (node (lf 88521223397517) (lf 8486322014807327686684) (lf 88521223397517) (lf 88521223397517)) (node (lf 1482905) (lf 8412679177889687191624) (lf 1482905) (lf 1482905)) (node (lf 1044961022799544484) (lf 6051225691885624573972) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3244399))) (node (node (node (lf 13490069641) (lf 100064886734902) (lf 13490069641) (lf 13490069641)) (node (lf 29140078338053) (lf 117659287601196) (lf 29140078338053) (lf 29140078338053)) (node (lf 15503843529) (lf 1130485979237498892) (lf 15503843529) (lf 15503843529)) (node (lf 8892402629997261095088) (lf 1044946176975650878) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11879456905) (lf 16644137080) (lf 11879456905) (lf 11879456905)) (node (lf 783720904639398026) (lf 12214288438) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12396716473473078771728) (lf 1130496975964553252) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3326211)) (node (node (lf 48929945346069) (lf 963853890255241240) (lf 48929945346069) (lf 48929945346069)) (node (lf 106114751766673) (lf 15033172026) (lf 106114751766673) (lf 106114751766673)) (node (lf 12913148743045081579550) (lf 675614716802023432) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3375413)) (node (node (lf 2080595991) (lf 8265006121918684200988) (lf 2080595991) (lf 2080595991)) (node (lf 12684992669) (lf 1080981565830021206) (lf 12684992669) (lf 12684992669)) (node (lf 16040911015) (lf 7674566193072293806102) (lf 16040911015) (lf 16040911015)) (lf 3506553)))) (node (node (node (node (lf 286731) (lf 85771235573788) (lf 286731) (lf 286731)) (node (lf 18143888220177) (lf 123155772080156) (lf 18143888220177) (lf 18143888220177)) (node (lf 1441187619047604256) (lf 15435874394) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9150666052579048063176) (lf 6493974574551758274586) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11611021453) (lf 475147) (lf 11611021453) (lf 11611021453)) (node (lf 125906229436549) (lf 8264961099116549947444) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455598217) (lf 1130507970007253012) (lf 114912455598217) (lf 114912455598217)) (lf 8121147495)) (node (node (lf 12013756563) (lf 94568200896536) (lf 12013756563) (lf 12013756563)) (node (lf 8707709976289488486540) (lf 1026920777310224438) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1761491) (lf 1130511270018580522) (lf 1761491) (lf 1761491)) (lf 3293455)) (node (node (lf 10268876937) (lf 9150666008041444212760) (lf 10268876937) (lf 10268876937)) (node (lf 1387137825643986964) (lf 8486466149786613104704) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 140752589668560) (lf 6272568601973985820684) (lf 140752589668560) (lf 140752589668560)) (lf 3522881))) (node (node (node (lf 1089541) (lf 94561892663303) (lf 1089541) (lf 1089541)) (node (lf 123705863938201) (lf 7084369473998944649260) (lf 123705863938201) (lf 123705863938201)) (node (lf 5570601027) (lf 1035953265735155812) (lf 5570601027) (lf 5570601027)) (node (lf 62129856897103) (lf 7674701306558673305632) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 81605370723245044590002182) (lf 7114276871) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879637157) (lf 900818887560986676) (lf 11879637157) (lf 11879637157)) (node (lf 15906513037) (lf 138004279771158) (lf 15906513037) (lf 15906513037)) (lf 25233924184)) (node (node (lf 10268876933) (lf 8264961083723387158552) (lf 10268876933) (lf 10268876933)) (node (lf 12819243183) (lf 12214681654) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856315822102) (lf 1130514569895690302) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 3326235)) (node (node (lf 86871821664394) (lf 7896017197248293535772) (lf 86871821664394) (lf 86871821664394)) (node (lf 12819292327) (lf 8486529200181396406336) (lf 12819292327) (lf 12819292327)) (node (lf 15504007331) (lf 1044928581433901068) (lf 15504007331) (lf 15504007331)) (lf 3293535))) (node (node (node (lf 13221601413) (lf 98965375107124) (lf 13221601413) (lf 13221601413)) (node (lf 11476967587) (lf 864785692495446060) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 1130491476527284232) (lf 15369543875) (lf 15369543875)) (node (lf 202317723467824) (lf 127554489614374) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 5435957261) (lf 15301640203) (lf 5435957261) (lf 5435957261)) (node (lf 1908873) (lf 125356405981236) (lf 1908873) (lf 1908873)) (node (lf 16040730831) (lf 1130494776672829472) (lf 16040730831) (lf 16040730831)) (lf 17248821441)) (node (node (lf 118208171548823) (lf 9150449835259330035736) (lf 118208171548823) (lf 118208171548823)) (node (lf 11215908654132681342992) (lf 1026938369496236090) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376087579) (lf 1130534362313244752) (lf 6376087579) (lf 6376087579)) (lf 3244331)) (node (node (lf 103914654638229) (lf 864776894657544220) (lf 103914654638229) (lf 103914654638229)) (node (lf 2039961) (lf 13422510152) (lf 2039961) (lf 2039961)) (node (lf 65428391780391) (lf 6272613642368306118676) (lf 65428391780391) (lf 65428391780391)) (lf 3408241))) (node (node (node (lf 106507) (lf 100062672109579) (lf 106507) (lf 106507)) (node (lf 10773132750418740527108) (lf 8412724198492798189612) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117661570236610) (lf 1130494775330652172) (lf 117661570236610) (lf 117661570236610)) (node (lf 974947) (lf 1071961172301512766) (lf 974947) (lf 974947))) (node (node (lf 14027202705) (lf 702645108646051864) (lf 14027202705) (lf 14027202705)) (node (lf 1417261) (lf 8265006136212335362102) (lf 1417261) (lf 1417261)) (node (lf 123709085573321) (lf 1130517866685792292) (lf 123709085573321) (lf 123709085573321)) (lf 3547567)) (node (node (lf 18143619751945) (lf 1008889885857890328) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466419) (lf 15301640250) (lf 1466419) (lf 1466419)) (node (lf 1008928926440472734) (lf 720650713075810312) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3506485)) (node (node (lf 6375596055) (lf 8855301932278463594524) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244527) (lf 9150593984532266614870) (lf 35738356244527) (lf 35738356244527)) (node (lf 136904835916005) (lf 6272631657866327261206) (lf 136904835916005) (lf 136904835916005)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008892087766876188) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35736342700049) (lf 1035913683316555804) (lf 35736342700049) (lf 35736342700049)) (node (lf 175926222913568) (lf 1117024657037197402) (lf 175926222913568) (lf 175926222913568)) (node (lf 1630363545428901930) (lf 6272640667264605274138) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 6346382602072256233604) (lf 1035933474257108999) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10846928735012479320070) (lf 963869282075623476) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979607107) (lf 1130534358286712852) (lf 58829979607107) (lf 58829979607107)) (lf 7986798647)) (node (node (lf 15944596496403) (lf 7379508360984463310872) (lf 15944596496403) (lf 15944596496403)) (node (lf 3288719403) (lf 8412724203990356328502) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 1130525563669954602) (lf 14430134419) (lf 14430134419)) (lf 3277077)) (node (node (lf 32437673631771) (lf 6715389547731715719196) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058197) (lf 1008911876090445888) (lf 12685058197) (lf 12685058197)) (node (lf 140752589553824) (lf 6051225687487578062860) (lf 140752589553824) (lf 140752589553824)) (lf 3227973))) (node (node (node (lf 4630585349) (lf 94567328858156) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454617) (lf 8412535047308448284716) (lf 123708011454617) (lf 123708011454617)) (node (lf 13624713411) (lf 15301689444) (lf 13624713411) (lf 13624713411)) (node (lf 110620845065368920025317422) (lf 882793493800976416) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695889) (lf 737291) (lf 1695889) (lf 1695889)) (node (lf 1450151) (lf 963869282344288308) (lf 1450151) (lf 1450151)) (node (lf 129755929673868) (lf 1130494776270176282) (lf 129755929673868) (lf 129755929673868)) (lf 2105595)) (node (node (lf 12147925125) (lf 100065759117336) (lf 12147925125) (lf 12147925125)) (node (lf 16040452267) (lf 963875879145439290) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348809) (lf 138004280098878) (lf 53332287348809) (lf 53332287348809)) (lf 3244321)) (node (node (lf 2214830107) (lf 9150395794262824747036) (lf 2214830107) (lf 2214830107)) (node (lf 12953510069) (lf 1035933474525855808) (lf 12953510069) (lf 12953510069)) (node (lf 195719848542276) (lf 1044939576550342668) (lf 195719848542276) (lf 195719848542276)) (lf 3424613))) (node (node (node (lf 73735) (lf 1026919677798285323) (lf 73735) (lf 73735)) (node (lf 12013854883) (lf 105564659515436) (lf 12013854883) (lf 12013854883)) (node (lf 13490495621) (lf 1130500272620437512) (lf 13490495621) (lf 13490495621)) (node (lf 141303419363505) (lf 1044939578563608618) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3288604689) (lf 136347495776267) (lf 3288604689) (lf 3288604689)) (node (lf 58827026571307) (lf 136351522422836) (lf 58827026571307) (lf 58827026571307)) (node (lf 1827023) (lf 1130511269347491872) (lf 1827023) (lf 1827023)) (lf 3195139)) (node (node (lf 819742003801809042) (lf 8265042148516679974936) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 11216124835161333678096) (lf 125351037190202) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 745501) (lf 138004280361054) (lf 745501) (lf 745501)) (lf 3440941)) (node (node (lf 846764701413228692) (lf 1008892084880883740) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1414164371814629418) (lf 9150611991234194735176) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15638257891) (lf 6494019607249497178132) (lf 15638257891) (lf 15638257891)) (lf 3359091))) (node (node (node (lf 1155211) (lf 105557411708935) (lf 1155211) (lf 1155211)) (node (lf 15369281699) (lf 8486529189186280128556) (lf 15369281699) (lf 15369281699)) (node (lf 126458200178882) (lf 1130514566540247052) (lf 126458200178882) (lf 126458200178882)) (node (lf 1666396739890462770) (lf 127556905533514) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1812111379) (lf 8264843990133075312664) (lf 1812111379) (lf 1812111379)) (node (lf 26941055082509) (lf 8855301946572114755638) (lf 26941055082509) (lf 26941055082509)) (node (lf 16175079633) (lf 1130496976098770982) (lf 16175079633) (lf 16175079633)) (lf 3227913)) (node (node (lf 10330573015638421454868) (lf 10201284632) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 3959873587) (lf 136347495776314) (lf 3959873587) (lf 3959873587)) (node (lf 1843297) (lf 6494019600652427411464) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 12819112095) (lf 9150485866255372320796) (lf 12819112095) (lf 12819112095)) (node (lf 34638576148527) (lf 125358687682646) (lf 34638576148527) (lf 34638576148527)) (node (lf 16175145191) (lf 765694405930991638) (lf 16175145191) (lf 16175145191)) (lf 774702708119928856)))) (node (node (node (node (lf 1597573) (lf 85771235967004) (lf 1597573) (lf 1597573)) (node (lf 87046201075363972919820304) (lf 10469851164) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953559201) (lf 8855464099248444571744) (lf 12953559201) (lf 12953559201)) (node (lf 16175177901) (lf 1044931880908357658) (lf 16175177901) (lf 16175177901))) (node (node (lf 385041) (lf 12885426183) (lf 385041) (lf 385041)) (node (lf 88859811120685952352403462) (lf 12080070708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 1130494776001740822) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16577781975)) (node (node (lf 83417800140907063963435012) (lf 8412526029114077249560) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3154468903) (lf 9150593966940080570422) (lf 3154468903) (lf 3154468903)) (node (lf 14094467220) (lf 1130511270421233712) (lf 14094467220) (lf 14094467220)) (lf 3293463)) (node (node (lf 85231410240267290920763402) (lf 8412490002516081475612) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 30239992635415) (lf 1080969471202115648) (lf 30239992635415) (lf 30239992635415)) (node (lf 6778806339) (lf 693631314334793740) (lf 6778806339) (lf 6778806339)) (lf 3293515))) (node (node (node (lf 2483200005) (lf 94565113888779) (lf 2483200005) (lf 2483200005)) (node (lf 8265006124671624773776) (lf 864785690750566444) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1728707) (lf 136354877866086) (lf 1728707) (lf 1728707)) (node (lf 131957436235982) (lf 1071944679627096096) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1433759) (lf 15033171975) (lf 1433759) (lf 1433759)) (node (lf 1908903) (lf 117659824472116) (lf 1908903) (lf 1908903)) (node (lf 6376005711) (lf 1130511268944838682) (lf 6376005711) (lf 6376005711)) (lf 2105533)) (node (node (lf 47832447000599) (lf 83569997725720) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651750) (lf 1080969471201902650) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106505241) (lf 1130517869235929162) (lf 48934106505241) (lf 48934106505241)) (lf 3309861)) (node (node (lf 2214830101) (lf 7896026204447548293148) (lf 2214830101) (lf 2214830101)) (node (lf 1499289) (lf 131954281152576) (lf 1499289) (lf 1499289)) (node (lf 195719848296484) (lf 6272568606372032331796) (lf 195719848296484) (lf 195719848296484)) (lf 3457383))) (node (node (node (lf 9739988966106397196292) (lf 1116991672963498036) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8338730055520019054755) (lf 109962706092076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613957) (lf 137997836812296) (lf 1613957) (lf 1613957)) (node (lf 132506789224625) (lf 1044949474571059248) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805715085) (lf 1117024657037197323) (lf 10805715085) (lf 10805715085)) (node (lf 90067113590792198824411146) (lf 1008906378532044854) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750412361) (lf 1130525562998865952) (lf 53331750412361) (lf 53331750412361)) (lf 3260675)) (node (node (lf 963870386419851410) (lf 963853889181499416) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16174686383) (lf 737338) (lf 16174686383) (lf 16174686383)) (node (lf 53332690034775) (lf 6272523563778688778248) (lf 53332690034775) (lf 53332690034775)) (lf 3211569)) (node (node (lf 1302559) (lf 1080949679992553500) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 131954818023496) (lf 12953559213) (lf 12953559213)) (node (lf 15638257831) (lf 1044939577087213588) (lf 15638257831) (lf 15638257831)) (lf 3408249))) (node (node (node (lf 1155085) (lf 9328869434) (lf 1155085) (lf 1155085)) (node (lf 11611185285) (lf 1035922479409578028) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 1130534357749841932) (lf 48933166948361) (lf 48933166948361)) (lf 2056419)) (node (node (lf 5570256915) (lf 9150287705672744402968) (lf 5570256915) (lf 5570256915)) (node (lf 1351106279510409228) (lf 8412616117599299239990) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123709085524113) (lf 1130514568285077542) (lf 123709085524113) (lf 123709085524113)) (lf 3195149)) (node (node (lf 88520954929301) (lf 9150593950447406153752) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148170915) (lf 7896107289032050409536) (lf 12148170915) (lf 12148170915)) (node (lf 6510288977) (lf 1044942874816839688) (lf 6510288977) (lf 6510288977)) (lf 3211583)) (node (node (lf 14966579355) (lf 963856089278496796) (lf 14966579355) (lf 14966579355)) (node (lf 11732412989545260630046) (lf 131955757547606) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 132506789388489) (lf 882787996242837526) (lf 132506789388489) (lf 132506789388489)) (lf 83572212580376))))) (node (node (node (node (node (lf 286725) (lf 774704907143184412) (lf 286725) (lf 286725)) (node (lf 1318945) (lf 8412724189696705167388) (lf 1318945) (lf 1318945)) (node (lf 105015575691422) (lf 1117018059967332442) (lf 105015575691422) (lf 105015575691422)) (node (lf 16712081641) (lf 1044957169407737878) (lf 16712081641) (lf 16712081641))) (node (node (lf 9887652997285959254020) (lf 131948912001035) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 99517413499013) (lf 7084369478396991160372) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638077641) (lf 1130494775867523092) (lf 15638077641) (lf 15638077641)) (lf 1728691)) (node (node (lf 10403111059) (lf 8412490000317058220056) (lf 10403111059) (lf 10403111059)) (node (lf 6936768500368374268044) (lf 8486466144289054965814) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151171) (lf 1130534359494672422) (lf 5839151171) (lf 5839151171)) (lf 3211535)) (node (node (lf 10268893321) (lf 125354526933016) (lf 10268893321) (lf 10268893321)) (node (lf 1482805) (lf 963875879414054976) (lf 1482805) (lf 1482805)) (node (lf 123710025113761) (lf 6272559594774731063308) (lf 123710025113761) (lf 123710025113761)) (lf 3408193))) (node (node (node (lf 1597587) (lf 810742500255236140) (lf 1597587) (lf 1597587)) (node (lf 106113677910169) (lf 8412526040109193527340) (lf 106113677910169) (lf 106113677910169)) (node (lf 9445602264933595480224) (lf 9150666047623862812768) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 62129856929895) (lf 765699903489130528) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385055) (lf 13422911560) (lf 385055) (lf 385055)) (node (lf 127005875298467) (lf 864790091615698996) (lf 127005875298467) (lf 127005875298467)) (node (lf 15906463885) (lf 1130517865746268182) (lf 15906463885) (lf 15906463885)) (lf 206716307161176)) (node (node (lf 12147925139) (lf 7379517368183718068248) (lf 12147925139) (lf 12147925139)) (node (lf 7449600047) (lf 125356540198966) (lf 7449600047) (lf 7449600047)) (node (lf 12618104422856315822162) (lf 138004279984176) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3244315)) (node (node (lf 711654513434574986) (lf 6715425576528734748700) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 11437512780695877238806) (lf 8855446067257749012544) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15369789635) (lf 6494019602851450667020) (lf 15369789635) (lf 15369789635)) (lf 3178845))) (node (node (node (lf 13221568645) (lf 11543085067) (lf 13221568645) (lf 13221568645)) (node (lf 2885984291) (lf 1116987273641410604) (lf 2885984291) (lf 2885984291)) (node (lf 1459205866317692932) (lf 1130484879457419272) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 62129856716849) (lf 6494019617145101828134) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1140957193) (lf 1080989264223535204) (lf 1140957193) (lf 1140957193)) (node (lf 1450121) (lf 8412724202890844700724) (lf 1450121) (lf 1450121)) (node (lf 14027448523) (lf 138004279803930) (lf 14027448523) (lf 14027448523)) (lf 17249018049)) (node (node (lf 84023517546404981246148614) (lf 8486367048604578218008) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 62126769446957) (lf 13422362682) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426767385) (lf 138002668650576) (lf 66526426767385) (lf 66526426767385)) (lf 3309863)) (node (node (lf 86322065875085) (lf 819740901202378780) (lf 86322065875085) (lf 86322065875085)) (node (lf 2039989) (lf 9150548940839411433544) (lf 2039989) (lf 2039989)) (node (lf 1062975421309026468) (lf 6272586620770541846548) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3285391))) (node (node (node (lf 13490135177) (lf 864791188308672523) (lf 13490135177) (lf 13490135177)) (node (lf 55528894341157) (lf 94565114265644) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503909065) (lf 1130488178260787212) (lf 15503909065) (lf 15503909065)) (node (lf 9445818464107209818288) (lf 8191291221909447508030) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14026940553) (lf 6346382606463792283672) (lf 14026940553) (lf 14026940553)) (node (lf 95669055742090) (lf 7379562420672666271798) (lf 95669055742090) (lf 95669055742090)) (node (lf 101553901350691461298454544) (lf 1130500274499485732) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3449251)) (node (node (lf 18143619768329) (lf 8855401009271242670104) (lf 18143619768329) (lf 18143619768329)) (node (lf 132504104607917) (lf 1035953265466703930) (lf 132504104607917) (lf 132504104607917)) (node (lf 123710025162959) (lf 8191029983444245594120) (lf 123710025162959) (lf 123710025162959)) (lf 3391797)) (node (node (lf 4228112411) (lf 8412580074508629049372) (lf 4228112411) (lf 4228112411)) (node (lf 864795044384964764) (lf 14362034262) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16577781927) (lf 720658409657204758) (lf 16577781927) (lf 16577781927)) (lf 3539321)))) (node (node (node (node (lf 286739) (lf 864776894657298439) (lf 286739) (lf 286739)) (node (lf 35736342732825) (lf 1026906484061798428) (lf 35736342732825) (lf 35736342732825)) (node (lf 175926223028272) (lf 131948912394330) (lf 175926223028272) (lf 175926223028272)) (node (lf 61030076604459) (lf 720660608680460314) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10537246853) (lf 963875879145439243) (lf 10537246853) (lf 10537246853)) (node (lf 8412526040113556504708) (lf 8412535051706494795828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476249731208) (lf 1130514567077117972) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 8121147479)) (node (node (lf 14161240211) (lf 6715425574329711493144) (lf 14161240211) (lf 14161240211)) (node (lf 8707709974640019669132) (lf 100062672404534) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728707) (lf 1130514568553513002) (lf 1728707) (lf 1728707)) (lf 3326223)) (node (node (lf 10805780617) (lf 131951596797976) (lf 10805780617) (lf 10805780617)) (node (lf 169328347742228) (lf 963875880487796800) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709957996704) (lf 675616915825278988) (lf 123709957996704) (lf 123709957996704)) (lf 3547567))) (node (node (node (lf 872488965) (lf 94567328596012) (lf 872488965) (lf 872488965)) (node (lf 106113677893777) (lf 7896026213243641315372) (lf 106113677893777) (lf 106113677893777)) (node (lf 5570650179) (lf 8855473108646722584676) (lf 5570650179) (lf 5570650179)) (node (lf 62129856897071) (lf 855771896036704288) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1187979) (lf 9329000538) (lf 1187979) (lf 1187979)) (node (lf 1368229) (lf 8412616116499787612212) (lf 1368229) (lf 1368229)) (node (lf 129756332376260) (lf 1130534358420930582) (lf 129756332376260) (lf 129756332376260)) (lf 16712130793)) (node (node (lf 12147957909) (lf 8412535036313332006936) (lf 12147957909) (lf 12147957909)) (node (lf 16040468655) (lf 131953610063926) (lf 16040468655) (lf 16040468655)) (node (lf 16577716439) (lf 1130517868430622782) (lf 16577716439) (lf 16577716439)) (lf 3391773)) (node (node (lf 1286173) (lf 810733700873879580) (lf 1286173) (lf 1286173)) (node (lf 12819292311) (lf 1026926275271098432) (lf 12819292311) (lf 12819292311)) (node (lf 1035953273856082082) (lf 7010555458514021908492) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 864790088797028363) (lf 11074183301) (lf 11074183301)) (node (lf 12013838499) (lf 8265006130714777223212) (lf 12013838499) (lf 12013838499)) (node (lf 15369543875) (lf 1130493675550572552) (lf 15369543875) (lf 15369543875)) (node (lf 141303419363561) (lf 7010555475006696325162) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2214731785) (lf 126450951569415) (lf 2214731785) (lf 2214731785)) (node (lf 1044931881714614408) (lf 126455917625396) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1695947) (lf 1130496975696117792) (lf 1695947) (lf 1695947)) (lf 1157561459784024256)) (node (node (lf 118209782161559) (lf 105563317338136) (lf 118209782161559) (lf 118209782161559)) (node (lf 11216124835161333678124) (lf 117654858416186) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6107521051) (lf 138003608223832) (lf 6107521051) (lf 6107521051)) (lf 3260715)) (node (node (lf 103914654638221) (lf 900805692213379100) (lf 103914654638221) (lf 103914654638221)) (node (lf 1116998272919437464) (lf 9150593976835685220424) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1612353545167495266) (lf 720657310145576980) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3457393))) (node (node (node (lf 221195) (lf 100064887128118) (lf 221195) (lf 221195)) (node (lf 10773348923200854310916) (lf 8486511174787770613804) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 126457663258818) (lf 1130496974353940492) (lf 126457663258818) (lf 126457663258818)) (node (lf 974899) (lf 1071984267414585406) (lf 974899) (lf 974899))) (node (node (lf 7674638256168252833928) (lf 7084252369413516525592) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941055131685) (lf 8412580088802280210486) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206729) (lf 1130525563267301412) (lf 15101206729) (lf 15101206729)) (lf 3383707)) (node (node (lf 48930482233365) (lf 1026904284635807768) (lf 48930482233365) (lf 48930482233365)) (node (lf 3691421747) (lf 126450951569466) (lf 3691421747) (lf 3691421747)) (node (lf 123160269340830) (lf 1044923083607244808) (lf 123160269340830) (lf 123160269340830)) (lf 3522869)) (node (node (lf 6375858207) (lf 9150449837458353291292) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244511) (lf 123159664394326) (lf 35738356244511) (lf 35738356244511)) (node (lf 128108608659657) (lf 738672808166719510) (lf 128108608659657) (lf 128108608659657)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 1026906483658555403) (lf 1138821) (lf 1138821)) (node (lf 53330676293657) (lf 126454307012636) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575601) (lf 16107044954) (lf 12953575601) (lf 12953575601)) (node (lf 1630361895557480490) (lf 747682206444732442) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 139275) (lf 105562445267008) (lf 139275) (lf 139275)) (node (lf 10847144907794593103878) (lf 98962086772788) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175256455500754599946) (lf 1130488178931875862) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7986667575)) (node (node (lf 29138736029715) (lf 7896017195049270280216) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 8486511180285328752694) (lf 3288719399) (lf 3288719399)) (node (lf 14161584277) (lf 138004279935018) (lf 14161584277) (lf 14161584277)) (lf 3162391)) (node (node (lf 32437539397651) (lf 7084324429206577840156) (lf 32437539397651) (lf 32437539397651)) (node (lf 12148056213) (lf 1026926274868363328) (lf 12148056213) (lf 12148056213)) (node (lf 1859683) (lf 6272586616372495335436) (lf 1859683) (lf 1859683)) (lf 3342661))) (node (node (node (lf 1409392645) (lf 1008900883859898412) (lf 1409392645) (lf 1409392645)) (node (lf 7084274890716363292816) (lf 8486322023603420708908) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 14161584323) (lf 131956697071716) (lf 14161584323) (lf 14161584323)) (node (lf 13503521126143398363182) (lf 909815091565248544) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1302667) (lf 1138778) (lf 1302667) (lf 1302667)) (node (lf 11879637129) (lf 8265105214304626065460) (lf 11879637129) (lf 11879637129)) (node (lf 129756332327052) (lf 1130496975293464602) (lf 129756332327052) (lf 129756332327052)) (lf 2056429)) (node (node (lf 6641530511650192507012) (lf 83568923983896) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 105559156588602) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769431) (lf 1130534361105285182) (lf 66526963769431) (lf 66526963769431)) (lf 3277089)) (node (node (lf 15944730714125) (lf 98966515908636) (lf 15944730714125) (lf 15944730714125)) (node (lf 1499317) (lf 126456722931776) (lf 1499317) (lf 1499317)) (node (lf 195719848542244) (lf 127552744783884) (lf 195719848542244) (lf 195719848542244)) (lf 3457381))) (node (node (node (lf 188423) (lf 1026919680415924276) (lf 188423) (lf 188423)) (node (lf 15235080355) (lf 7896107278036934131756) (lf 15235080355) (lf 15235080355)) (node (lf 15369576645) (lf 1130507969201946632) (lf 15369576645) (lf 15369576645)) (node (lf 132507191877809) (lf 127554758049834) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436088337) (lf 136348770959466) (lf 5436088337) (lf 5436088337)) (node (lf 32438613270563) (lf 864791188308705334) (lf 32438613270563) (lf 32438613270563)) (node (lf 1958095) (lf 1130514567882424352) (lf 1958095) (lf 1958095)) (lf 3219847)) (node (node (lf 963857191877664914) (lf 8412616101106624823320) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11879702701) (lf 126450683035706) (lf 11879702701) (lf 11879702701)) (node (lf 794653) (lf 1130534363252768862) (lf 794653) (lf 794653)) (lf 3457325)) (node (node (lf 846764701413228684) (lf 1026906483658801180) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1414164371814629402) (lf 125357748158536) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16040927463) (lf 7010528441314304147476) (lf 16040927463) (lf 16040927463)) (lf 3391859))) (node (node (node (lf 1269899) (lf 105557411708939) (lf 1269899) (lf 1269899)) (node (lf 125905692565667) (lf 1026915280154820652) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 1130517865075179532) (lf 1646665) (lf 1646665)) (node (lf 2056439) (lf 127557308186704) (lf 2056439) (lf 2056439))) (node (node (lf 5570207763) (lf 8412417942723020161048) (lf 5570207763) (lf 5570207763)) (node (lf 1351106279510458404) (lf 105565330604086) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15101206673) (lf 1130500274633703462) (lf 15101206673) (lf 15101206673)) (lf 3260681)) (node (node (lf 10330573011789929414664) (lf 8412724187497681911832) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3959840803) (lf 868410) (lf 3959840803) (lf 3959840803)) (node (lf 53332690018385) (lf 1044931879700398088) (lf 53332690018385) (lf 53332690018385)) (lf 3391803)) (node (node (lf 14966595743) (lf 109961632350236) (lf 14966595743) (lf 14966595743)) (node (lf 96111964126363120197550110) (lf 1035945569153761366) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136904835915977) (lf 855766398478565398) (lf 136904835915977) (lf 136904835915977)) (lf 819738704393715736)))) (node (node (node (node (lf 1204363) (lf 1116978478823964700) (lf 1204363) (lf 1204363)) (node (lf 87046201075363972919787536) (lf 9150666010240467468316) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115557105825) (lf 9150612004428334268512) (lf 106115557105825) (lf 106115557105825)) (node (lf 1941733) (lf 855768597501820954) (lf 1941733) (lf 1941733))) (node (node (lf 253963) (lf 12885426187) (lf 253963) (lf 253963)) (node (lf 12282290339) (lf 7896071253637961613364) (lf 12282290339) (lf 12282290339)) (node (lf 113263322349706) (lf 1130496975025029142) (lf 113263322349706) (lf 113263322349706)) (lf 16577781943)) (node (node (lf 10182728842672787832836) (lf 810731502924365848) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4228243499) (lf 123157516910646) (lf 4228243499) (lf 4228243499)) (node (lf 14094467220) (lf 1130514568956166192) (lf 14094467220) (lf 14094467220)) (lf 3408153)) (node (node (lf 85232590831888008332066826) (lf 8486276978811053899804) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638307581975) (lf 1116998268757950528) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181492323) (lf 6272613637970259607564) (lf 7181492323) (lf 7181492323)) (lf 3178833))) (node (node (node (lf 4630683653) (lf 94567328989228) (lf 4630683653) (lf 4630683653)) (node (lf 8265006124671624741008) (lf 94564040261676) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1859779) (lf 16107044970) (lf 1859779) (lf 1859779)) (node (lf 131957436235950) (lf 6272640672762163413028) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1695903) (lf 15033171979) (lf 1695903) (lf 1695903)) (node (lf 1450149) (lf 1008905279020679220) (lf 1450149) (lf 1450149)) (node (lf 7449747535) (lf 1130514567479771162) (lf 7449747535) (lf 7449747535)) (lf 1941693)) (node (node (lf 47832447049751) (lf 10201022488) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450033) (lf 12885426234) (lf 1450033) (lf 1450033)) (node (lf 66526426882073) (lf 138002265997386) (lf 66526426882073) (lf 66526426882073)) (lf 3162407)) (node (node (lf 1946329101) (lf 819740900128636956) (lf 1946329101) (lf 1946329101)) (node (lf 2039991) (lf 136352327729216) (lf 2039991) (lf 2039991)) (node (lf 128108474425541) (lf 7010438369321756573716) (lf 128108474425541) (lf 128108474425541)) (lf 3391851))) (node (node (node (lf 79791760533807327459983364) (lf 12080021511) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351717) (lf 963864884297777196) (lf 1351717) (lf 1351717)) (node (lf 15369543813) (lf 1130525561388253192) (lf 15369543813) (lf 15369543813)) (node (lf 141303419117745) (lf 127555160703024) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11879456909) (lf 16107044871) (lf 11879456909) (lf 11879456909)) (node (lf 90068884478223274941366282) (lf 1026920777309962294) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843434569) (lf 138004279853088) (lf 62127843434569) (lf 62127843434569)) (lf 3285391)) (node (node (lf 1253401) (lf 8265105198911463276568) (lf 1253401) (lf 1253401)) (node (lf 12953460909) (lf 1026943867054456890) (lf 12953460909) (lf 12953460909)) (node (lf 105784551419033653416149022) (lf 6493884492663606050824) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244337)) (node (node (lf 2214846491) (lf 10469457948) (lf 2214846491) (lf 2214846491)) (node (lf 12953559197) (lf 136352864600136) (lf 12953559197) (lf 12953559197)) (node (lf 16040911075) (lf 6272586621870053474326) (lf 16040911075) (lf 16040911075)) (lf 3424633))) (node (node (node (lf 24740152582149) (lf 123154631229498) (lf 24740152582149) (lf 24740152582149)) (node (lf 15369347237) (lf 126455380754476) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852041) (lf 1130485979774369812) (lf 48933703852041) (lf 48933703852041)) (lf 2056403)) (node (node (lf 10134659219) (lf 85772107743256) (lf 10134659219) (lf 10134659219)) (node (lf 97318390292645) (lf 109963377180726) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353681) (lf 1130517866820010022) (lf 132506252353681) (lf 132506252353681)) (lf 3244301)) (node (node (lf 84122774184073) (lf 123155503644696) (lf 84122774184073) (lf 84122774184073)) (node (lf 12148170899) (lf 8265042170506912530496) (lf 12148170899) (lf 12148170899)) (node (lf 6510288929) (lf 1044949471886704648) (lf 6510288929) (lf 6510288929)) (lf 3244351)) (node (node (lf 12819095703) (lf 117658213859356) (lf 12819095703) (lf 12819095703)) (node (lf 105565935550638) (lf 136353804124246) (lf 105565935550638) (lf 105565935550638)) (node (lf 16175145189) (lf 8191237156723686408214) (lf 16175145189) (lf 16175145189)) (lf 1008889888743620632))))) (node (node (node (node (node (lf 548869) (lf 819740903416971292) (lf 548869) (lf 548869)) (node (lf 18144022470681) (lf 1008892085552283676) (lf 18144022470681) (lf 18144022470681)) (node (lf 1581121) (lf 15301640282) (lf 1581121) (lf 1581121)) (node (lf 16175145161) (lf 6051252716781923729434) (lf 16175145161) (lf 16175145161))) (node (node (lf 95118293082253) (lf 136347495383051) (lf 95118293082253) (lf 95118293082253)) (node (lf 125906229502117) (lf 7896026217641687826484) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399305) (lf 1130496974890811412) (lf 14027399305) (lf 14027399305)) (lf 1126035161941164210)) (node (node (lf 12013723795) (lf 774702705905336344) (lf 12013723795) (lf 12013723795)) (node (lf 8707709976289488486564) (lf 117659958689846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839151123) (lf 1130500274902138922) (lf 5839151123) (lf 5839151123)) (lf 3244303)) (node (node (lf 88520954912905) (lf 1035911484293300248) (lf 88520954912905) (lf 88520954912905)) (node (lf 169328347856932) (lf 8265105220901695832128) (lf 169328347856932) (lf 169328347856932)) (node (lf 141302345490593) (lf 7010429357724455305228) (lf 141302345490593) (lf 141302345490593)) (lf 3440961))) (node (node (node (lf 1597603) (lf 819749693805658123) (lf 1597603) (lf 1597603)) (node (lf 123705863954585) (lf 98967589650476) (lf 123705863954585) (lf 123705863954585)) (node (lf 1597507) (lf 131956428636256) (lf 1597507) (lf 1597507)) (node (lf 62129856929871) (lf 792721501253402656) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 647199) (lf 14362001419) (lf 647199) (lf 647199)) (node (lf 127005875364007) (lf 105565196386356) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906513093) (lf 137998776336406) (lf 15906513093) (lf 15906513093)) (lf 25233924214)) (node (node (lf 99516339658901) (lf 7896026202248525037592) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 8855473083357955145782) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151126) (lf 1130534360165761072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3277083)) (node (node (lf 86871888846986) (lf 810733698726395932) (lf 86871888846986) (lf 86871888846986)) (node (lf 12819292339) (lf 9150593972437638709312) (lf 12819292339) (lf 12819292339)) (node (lf 15369789603) (lf 7010528436916257636364) (lf 15369789603) (lf 15369789603)) (lf 3162463))) (node (node (node (lf 10000375941) (lf 11543863340) (lf 10000375941) (lf 10000375941)) (node (lf 2886000675) (lf 11543199788) (lf 2886000675) (lf 2886000675)) (node (lf 13490495683) (lf 1130485978969063432) (lf 13490495683) (lf 13490495683)) (node (lf 202317723713616) (lf 1044939578295173158) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 2214731789) (lf 1117018059967332363) (lf 2214731789) (lf 2214731789)) (node (lf 1908913) (lf 123157382692916) (lf 1908913) (lf 1908913)) (node (lf 1712335) (lf 1130534358689366042) (lf 1712335) (lf 1712335)) (lf 17248952545)) (node (node (lf 84023517546408279848181766) (lf 864774698452910104) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 62125695672337) (lf 117653784674362) (lf 62125695672337) (lf 62125695672337)) (node (lf 6376087635) (lf 1130525566220091472) (lf 6376087635) (lf 6376087635)) (lf 3162411)) (node (node (lf 103914386186389) (lf 8855256896282189807644) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581209) (lf 117661166649416) (lf 1581209) (lf 1581209)) (node (lf 1062977070777794724) (lf 6493947549655459119124) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3309935))) (node (node (node (lf 900803498022609028) (lf 100064886997046) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 55528357404677) (lf 1080958476085837868) (lf 55528357404677) (lf 55528357404677)) (node (lf 15503909059) (lf 1130491476795719692) (lf 15503909059) (lf 15503909059)) (node (lf 9445818464106941382832) (lf 999903577189843006) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 11879587985) (lf 6641530511643681980440) (lf 11879587985) (lf 11879587985)) (node (lf 94569476931722) (lf 7896071254737473241142) (lf 94569476931722) (lf 94569476931722)) (node (lf 15101206735) (lf 1130507971080994852) (lf 15101206735) (lf 15101206735)) (lf 3482023)) (node (node (lf 48930482233367) (lf 9150548914451132366872) (lf 48930482233367) (lf 48930482233367)) (node (lf 132503030833297) (lf 125351439925306) (lf 132503030833297) (lf 132503030833297)) (node (lf 123710025162911) (lf 1044917586049024008) (lf 123710025162911) (lf 123710025162911)) (lf 3424565)) (node (node (lf 6375596059) (lf 8486367050803601473564) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 8412724221582542372950) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394278) (lf 8191075027137100775446) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 963856091493089308) (lf 548883) (lf 548883)) (node (lf 53328528777241) (lf 8855464061865049227292) (lf 53328528777241) (lf 53328528777241)) (node (lf 175926223028256) (lf 136347495776346) (lf 175926223028256) (lf 175926223028256)) (node (lf 1630363545429098570) (lf 6272631660065350516762) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11610988677) (lf 1026926274868150283) (lf 11610988677) (lf 11610988677)) (node (lf 1368103) (lf 819754095341912116) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1130517865612050452) (lf 1663051) (lf 1663051)) (lf 8121147447)) (node (node (lf 7748434236364146507923) (lf 810731499703140376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707709976289488437388) (lf 1080963973643976758) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728659) (lf 1130517867088445482) (lf 1728659) (lf 1728659)) (lf 3178773)) (node (node (lf 720660063086346376) (lf 136349643374616) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12685058227) (lf 8855401031261475225664) (lf 12685058227) (lf 12685058227)) (node (lf 140752589668512) (lf 8191029985643268849676) (lf 140752589668512) (lf 140752589668512)) (lf 3178821))) (node (node (node (lf 1409359877) (lf 864785690750451723) (lf 1409359877) (lf 1409359877)) (node (lf 123705863938193) (lf 819749696221659180) (lf 123705863938193) (lf 123705863938193)) (node (lf 6644392003) (lf 126459138850916) (lf 6644392003) (lf 6644392003)) (node (lf 61030076833871) (lf 8191210140623480274976) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1302673) (lf 136348770959450) (lf 1302673) (lf 1302673)) (node (lf 11208532105) (lf 9150485879449511854132) (lf 11208532105) (lf 11208532105)) (node (lf 114362766885004) (lf 1130491477735243802) (lf 114362766885004) (lf 114362766885004)) (lf 17249018089)) (node (node (lf 10537312389) (lf 8486322012608304431128) (lf 10537312389) (lf 10537312389)) (node (lf 11745452199) (lf 136351656640566) (lf 11745452199) (lf 11745452199)) (node (lf 14967038103) (lf 138001460691006) (lf 14967038103) (lf 14967038103)) (lf 3178785)) (node (node (lf 18143888236565) (lf 8264952078723155656732) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015642742935) (lf 8855464081656258527296) (lf 105015642742935) (lf 105015642742935)) (node (lf 1876069) (lf 1044931879968833548) (lf 1876069) (lf 1876069)) (lf 3342687))) (node (node (node (lf 13221666949) (lf 98965375369268) (lf 13221666949) (lf 13221666949)) (node (lf 15235063971) (lf 864785693569187884) (lf 15235063971) (lf 15235063971)) (node (lf 1646789) (lf 1130494775062216712) (lf 1646789) (lf 1646789)) (node (lf 132507192074449) (lf 1044931881982099498) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3288473609) (lf 15435874315) (lf 3288473609) (lf 3288473609)) (node (lf 1400875) (lf 12080463924) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 1130500274231050272) (lf 14966972619) (lf 14966972619)) (lf 3162371)) (node (node (lf 118209782145171) (lf 7896107267041817853976) (lf 118209782145171) (lf 118209782145171)) (node (lf 11216124826914795126800) (lf 14362001466) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232909840411) (lf 16846225496) (lf 52232909840411) (lf 52232909840411)) (lf 3309867)) (node (node (lf 103914386137229) (lf 963856087936090140) (lf 103914386137229) (lf 103914386137229)) (node (lf 34638576115755) (lf 123158724870216) (lf 34638576115755) (lf 34638576115755)) (node (lf 13208400242012121219110) (lf 6272631656766815633428) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3482023))) (node (node (node (lf 352267) (lf 1116992772475125814) (lf 352267) (lf 352267)) (node (lf 11611185315) (lf 9150593961442522431532) (lf 11611185315) (lf 11611185315)) (node (lf 126458200129730) (lf 1130500272888872972) (lf 126458200129730) (lf 126458200129730)) (node (lf 811059) (lf 1044949475913236548) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 7379400274593406222360) (lf 1204243) (lf 1204243)) (node (lf 26941055131661) (lf 8486367065097252634678) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948553) (lf 138004279885860) (lf 16174948553) (lf 16174948553)) (lf 3178761)) (node (node (lf 48929945329673) (lf 1035911484024766488) (lf 48929945329673) (lf 48929945329673)) (node (lf 3959857203) (lf 15435874362) (lf 3959857203) (lf 3959857203)) (node (lf 123160269275294) (lf 6272631650169745866760) (lf 123160269275294) (lf 123160269275294)) (lf 3359031)) (node (node (lf 10805829787) (lf 105563585773596) (lf 10805829787) (lf 10805829787)) (node (lf 35738356211759) (lf 8486529212276024311894) (lf 35738356211759) (lf 35738356211759)) (node (lf 15638257893) (lf 747680007421476886) (lf 15638257893) (lf 15638257893)) (lf 9329000455)))) (node (node (node (node (lf 1204357) (lf 85769020735495) (lf 1204357) (lf 1204357)) (node (lf 87045020344130017658339344) (lf 1080949679992946716) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12953575585) (lf 16643981402) (lf 12953575585) (lf 12953575585)) (node (lf 16175177957) (lf 6494019610548032061466) (lf 16175177957) (lf 16175177957))) (node (node (lf 139271) (lf 1080969471201902599) (lf 139271) (lf 139271)) (node (lf 10847144912192639614982) (lf 1008905279020417076) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12175328513094792527882) (lf 1130491477466808342) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16712130791)) (node (node (lf 29139004465171) (lf 810731501850624024) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228259887) (lf 1008906379203444790) (lf 4228259887) (lf 4228259887)) (node (lf 1720516) (lf 1130534359763107882) (lf 1720516) (lf 1720516)) (lf 3227927)) (node (node (lf 50031738724379) (lf 7895981168451274506268) (lf 50031738724379) (lf 50031738724379)) (node (lf 846776247694688404) (lf 1035933474257322048) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6913040483) (lf 6493947545257412608012) (lf 6913040483) (lf 6913040483)) (lf 3195211))) (node (node (node (lf 2483134469) (lf 1026915279751708683) (lf 2483134469) (lf 2483134469)) (node (lf 8264866511433774596240) (lf 819749697295401004) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 15235326147) (lf 136354743648356) (lf 15235326147) (lf 15235326147)) (node (lf 13503516619794991923246) (lf 936836689329520672) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433739) (lf 123154631311456) (lf 1433739) (lf 1433739)) (node (lf 15637815463) (lf 8412679166894570913844) (lf 15637815463) (lf 15637815463)) (node (lf 1695823) (lf 1130500273828397082) (lf 1695823) (lf 1695823)) (lf 2056381)) (node (node (lf 1237015) (lf 1026904284635545624) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 1008911876090232890) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348761) (lf 1130525565414785092) (lf 53332287348761) (lf 53332287348761)) (lf 3178789)) (node (node (lf 1946378261) (lf 819740897981153308) (lf 1946378261) (lf 1946378261)) (node (lf 12282405017) (lf 1080969471202246720) (lf 12282405017) (lf 12282405017)) (node (lf 1603336999258325028) (lf 5682272796012252938260) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539301))) (node (node (node (lf 319495) (lf 98965375500340) (lf 319495) (lf 319495)) (node (lf 12013887651) (lf 900814489514475564) (lf 12013887651) (lf 12013887651)) (node (lf 13490495621) (lf 1130514566271811592) (lf 13490495621) (lf 13490495621)) (node (lf 132507057660081) (lf 1044939578966261808) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5436219409) (lf 868363) (lf 5436219409) (lf 5436219409)) (node (lf 58827831877675) (lf 963870381587251254) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 1130517866417356832) (lf 16040845519) (lf 16040845519)) (lf 3227907)) (node (node (lf 963870386017198226) (lf 9150485864056349065240) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 132503030849709) (lf 7114276922) (lf 132503030849709) (lf 132503030849709)) (node (lf 191321466421276) (lf 138004683096174) (lf 191321466421276) (lf 191321466421276)) (lf 3522861)) (node (node (lf 846763051944411276) (lf 1035913683047759900) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1414164371814563866) (lf 126457259802696) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 131407277777063) (lf 765693306419363860) (lf 131407277777063) (lf 131407277777063)) (lf 3252619))) (node (node (node (lf 1400971) (lf 117657073008698) (lf 1400971) (lf 1400971)) (node (lf 125906229436579) (lf 8855464070661142249516) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852101) (lf 1130525561656688652) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023635) (lf 127558247759960) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 8486204919017992585240) (lf 1812127763) (lf 1812127763)) (node (lf 1351106279510458380) (lf 7896107283534492270646) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16174948497) (lf 1130507971215212582) (lf 16174948497) (lf 16174948497)) (lf 3293449)) (node (node (lf 10330573015638421454856) (lf 1008889886529028120) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 3959840787) (lf 16107044922) (lf 3959840787) (lf 3959840787)) (node (lf 53332690018337) (lf 855758701897170952) (lf 53332690018337) (lf 53332690018337)) (lf 3440955)) (node (node (lf 10671579287) (lf 8412679153700431380508) (lf 10671579287) (lf 10671579287)) (node (lf 11732417495893935505438) (lf 126458199326806) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 16712016103) (lf 8191210135125922136086) (lf 16712016103) (lf 16712016103)) (lf 83572212318232)))) (node (node (node (node (lf 1335435) (lf 10469212171) (lf 1335435) (lf 1335435)) (node (lf 88521357631641) (lf 136349911810076) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953460897) (lf 125359358771296) (lf 12953460897) (lf 12953460897)) (node (lf 15906676909) (lf 127553684307994) (lf 15906676909) (lf 15906676909))) (node (node (lf 385035) (lf 1008916277022687304) (lf 385035) (lf 385035)) (node (lf 15503515811) (lf 864790090541957172) (lf 15503515811) (lf 15503515811)) (node (lf 14027415749) (lf 1130500273559961622) (lf 14027415749) (lf 14027415749)) (lf 16577650871)) (node (node (lf 10268876947) (lf 98966247473176) (lf 10268876947) (lf 10268876947)) (node (lf 7449468971) (lf 8486529194683838267446) (lf 7449468971) (lf 7449468971)) (node (lf 1605780) (lf 1130517867491098672) (lf 1605780) (lf 1605780)) (lf 3490073)) (node (node (lf 85232590957989897477251082) (lf 774704904928591900) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 65424633159703) (lf 12885639232) (lf 65424633159703) (lf 65424633159703)) (node (lf 7181459523) (lf 720652912099065868) (lf 7181459523) (lf 7181459523)) (lf 3342673))) (node (node (node (lf 4630814725) (lf 1116987273641295883) (lf 4630814725) (lf 4630814725)) (node (lf 8265006124671490523280) (lf 1026915279751823404) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1613893) (lf 16643981418) (lf 1613893) (lf 1613893)) (node (lf 131957436039342) (lf 7010528450110397169700) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1695919) (lf 15033524320) (lf 1695919) (lf 1695919)) (node (lf 11879620745) (lf 1026919677798596660) (lf 11879620745) (lf 11879620745)) (node (lf 6375989323) (lf 1130517866014703642) (lf 6375989323) (lf 6375989323)) (lf 140754267504828)) (node (node (lf 84022336846697872777953286) (lf 864774697379168280) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737416622125) (lf 963880277192015930) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526963769417) (lf 1130525565817438282) (lf 66526963769417) (lf 66526963769417)) (lf 3211559)) (node (node (lf 10477894764999764770828) (lf 8264961085922410414108) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16711606425) (lf 963880277460566088) (lf 16711606425) (lf 16711606425)) (node (lf 1062977070778040516) (lf 7453160227091591118868) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3441003))) (node (node (node (lf 9740205138888510980100) (lf 12080021515) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 55528357404707) (lf 8412679162496524402732) (lf 55528357404707) (lf 55528357404707)) (node (lf 15369543813) (lf 138004279656456) (lf 15369543813) (lf 15369543813)) (node (lf 9445818464107210014928) (lf 909831584239665214) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14026940557) (lf 16643981319) (lf 14026940557) (lf 14026940557)) (node (lf 90068884532267570048622602) (lf 100062672142390) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 62128917192777) (lf 1130534359092019232) (lf 62128917192777) (lf 62128917192777)) (lf 3293443)) (node (node (lf 18143619768341) (lf 8412679151501408124952) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879686289) (lf 123152416636986) (lf 11879686289) (lf 11879686289)) (node (lf 12913153249393756454942) (lf 666607517547266056) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260721)) (node (node (lf 2214846487) (lf 7896071240443822080028) (lf 2214846487) (lf 2214846487)) (node (lf 12685058221) (lf 1026938369496268886) (lf 12685058221) (lf 12685058221)) (node (lf 15504007335) (lf 693636811892932630) (lf 15504007335) (lf 15504007335)) (lf 3449251))) (node (node (node (lf 80999653353768227677749252) (lf 125351036928011) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148056197) (lf 11543593004) (lf 12148056197) (lf 12148056197)) (node (lf 14027399365) (lf 1130488178797658132) (lf 14027399365) (lf 14027399365)) (lf 2056371)) (node (node (lf 10403094675) (lf 6641602569237720039448) (lf 10403094675) (lf 10403094675)) (node (lf 97318390292621) (lf 963870381855916086) (lf 97318390292621) (lf 97318390292621)) (node (lf 8855446076609906933904) (lf 137999850078246) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3260685)) (node (node (lf 10268893333) (lf 8486529178191163850776) (lf 10268893333) (lf 10268893333)) (node (lf 12282388643) (lf 8412616123096857378880) (lf 12282388643) (lf 12282388643)) (node (lf 6510223393) (lf 127552476348424) (lf 6510223393) (lf 6510223393)) (lf 3277119)) (node (node (lf 14966579351) (lf 1026906483659063324) (lf 14966579351) (lf 14966579351)) (node (lf 105565935550622) (lf 1026943867054456922) (lf 105565935550622) (lf 105565935550622)) (node (lf 136904835899593) (lf 8191264178321450680342) (lf 136904835899593) (lf 136904835899593)) (lf 1026904287253135384))))))
set_option maxRecDepth 524288 in
private def p31646 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12746aa8cad1a8603dc2a7819c9ea7028420a8f4d8d6e1ad4185830f00ee0cc47a7436381421adc35a80ad015e02c420083631e9a0c2c7a8c30f1e9f092c1744f4d811602827a5c1f30ae215a405f823108013d263f48704883307cc195841908013d1607b80551e893c2e03a81a6908f3c2c0d8807318f502867928d17108e3cc466f80a11a4e10541fe8399075a0eac6568d0500aa091c18d82bd058a0a4c6788c610e7a00c406681651e871b44377805a9e6307cc20b840081433c9468b80a105da33c41778c7b009201cc189884719be3c741608c611e8606b404980af0f9a069c1cc83ad0756331c6568d0501ee091c7984f4380a6034c78e831300de3d0c10081fd03f235546568cc71e0e05947a3c0f701563d1638187050e0e1b4436a86d90e5e1c8c38b8219033a156c0a04f43862601bc2028401075a0eac2038cad1a0a05941238f389e8307e43dc484781423c9468b806f016202dc05d8311066a0cac6828d27048e0bb41778cf118f6012404981ad108e0ff4203841719be3cf479fc2c118c13cf679c815d02d605946498cad1e7703f40a94f3981a63c7402b82170e5e1ccc39a86d10db21b74381873d0de61d7c055829500c2016c1a985c909ba00cc6a58ea31a71211e05880b71e4a345c050832b1a4e0bb467882ef18f6012404983351a0a091c1888399075a32b41608c611e6e337c0e181c9108d3cde02b82930e7a1b4437780cf1e3a3cc40b2800300b53cc602b8165027e3c361498e898e321f143a14847998e03dc0f1805719260b046308161005e033c27dc13f00b61c543f386ee8143028453442d9890e019a050c0a11e4a345c0378843108e291c53f82d91e6e13ec2038f31016202fc1958d271e1a17b620b8cde89f70ff41d68f251a2e3cdc1fe8a7f148e02842f68a79195a3cbc1de83b50776140c5418a2712161a34744836f09f61f643f687d29e6f08040fc8d55198e3cd62a78f049e6310542038f251a2e291c53f82d9108602840378d271e6208040f98d5519be3c1c0698f169e4b01dc7924f33875a1012797cf2f1e0303bc07b8f009d6701e47594f3187721012797c05507fa10041cc8311066a05246828f2d8e36091c14986e10e893cae11885908f7b1fac3de4f298e8a3c9e05586e10e153c9619882e49e473a846aa40a19e3a337c0508cc703c632b4790c3ad1e3f105c1fe40a19e3a337c0ed809d013201d40d381c1035a070c6498c7b006a01fc37d86d50eb63c7466f81db014a02640508401080e10641a58d269e3b076c0ee81df198e32b478dc0751e31066612382928143076c05280a1016e02fc19a832b06623c6c6828d271a2e355412385710ade14840cc83fd07320a4c3a186dd0e323c7466381ab01de041407f8cad192605140b18d509e3b078c4ccc3ad195906660ed80a5013a02642038f1d0696331c3ac81dd0da2337c3a3823105b606640c989989e3b069c0d58231020a337c0ef8cac9e3707ac0f38cad198e3c6608281aa9e2f0d2c78ac0ab1e271d64788c7e70e053c3e06b834b0eb21b4438180ab09723c12786c0d306961d643af86d10dba1c0c39a80ab1e0e35542b78573043606b478581a7198d3c2e0d681af0362324c63d8f09808e024a783c4bf1e0b3b1c6a147cd815e02c420246e78dce1f32781c4590b7d17b66ab86010bda2a0a780c7b9198d3bfe22a85169db7136425647b980ea06aa2f6cd5714fe3b6c52d85ed14fa167434586a70ddb1f6437687b90b993b6e5348a47108e354433e85450a72242c53185191dbe047c0d489a3032e331a1ffc4d30b150ff61ff80bb07f91dc619c8641017a1002375c6eb0ee1095676d877284a7094c12a86869dfb17d43584089811212d276bced70ee53bee3548ef987123bde3ed87658fd61d92372c7dd0dca1e1c20647a38f461bb43ec86a89deb113c28b4ef382220e22778c3891ddf044428c45f18d8217c2776c24d00513bae37687829dd3142c09885189dcf1bb43c1840e9dcb103c1d18ee38f061dbe3f6876e9dc304a40e94edf8a163b7609485189db71fb43b14ed986da0e2238fc13b07451ba6374871e9daf1fb43ec45f18be21ac276ac2310b253b4e3f687a28ecf1f7c3b34ed18d2a14dc09d85269d9f0d2410984129d9b0cbc1714ecb8c3a11642564ec98d861ac23c7c44500261e3c3f386ce9d8f01e4266843909393b160bd80fd02693b0e1a78ec18e7a3afe3f387589d7b0f6c35f418781c2061c0334ebb88da17662e9824f8bb21a1a126c24d049e1a1a75cc69b099a11b275bc4cd08d53ad603c8c5d1d67133c24e4eb181c207c40c082349d5f135c06044e38972138a3d3cea11d4d08fe3f387a6847308fc05782389d5b132427f4eab81ce0da2754c6750a622d32753cc570a9e3172752c5310d363a8e263847f0adb10c423645698ada02f42b44ea183ea1614264856e9d3f131c243846c8917039424580669d3b131c243846a9d370a2c13b80289d331a3c2a186a89d2f0f8c35f4e9587ba1afa749c33305c93a4635385b51d1f1f6c3d8c7eb0f613a3633e8e8b8c421afa27dc5990ce513ae27584fb01813a26346853d0d513a1e34786a89d0b143428780288c53189c31480aa9d070d143254e8186e60fa41e94e7f84a20cbc1544b7d9cfe14d429c8b7c9cff2dec29f8b869cfb39ec57b853f160139ee29a853915f1) (ReplayFast.packedGroup 6 0x3e3e2a78c109f1b0cc47a94f8b80da01bc65b8d071f131ee41988f8780460ba27b0cf810646015c05587070db21d047b08f1f014b349416182cb01493d8602b829303320904683833105d13c7e1cc8f1e9e3301cc78c8f611efb3d7c667433581423e0404b8cf50646015c7a68c6f1e4a01ac683833507fa3e1c7c48f7d0156101405b80bf1e32333c7c58c9f1ec207ac7858d23046215ba78cc1dd03be32dc78c8c9e9f173c6c65b81e70756348a7c4c24700d60c8c38286d50e9234947638d1d0c1a0b7417882c319c93e1e19a83fd18de031c20b8cce866b025c67a8f4d1e4a341c1238c6f01423e04191805707320a4c3a086d90e0e0cd47bec06b03b607cc05580c7199d0cd67be8d1f19ea3d347928d07048e0c8c02b839905261d0c36e87190e821b643838c6f00d63e0419a80ab018a3e166298f83859634927c0c4c11eff3b1c68e4335866a3c6c65b81e703ba348c7508cce9efb33d47a68f251a0e091c191805707320a4c3a186dd0e321d0436c870718de01ac06584bd0156076c19a8f1b196e079c691805700d612f419187410db21c1c06580ab03b63d2e26983ab8a5e15c219ac1db073233d402b8c9f1ec2077c0f587b91e16333c69180ef01fe3d2c6448521028a058c6904097866a025c051c1db1ea5025e0508f7d012e0cd4798831f00de3d347928335055a0eac15c83fd080a101c10081fd014602940048c6718c631a47a28c42814b333c6728c531e8a327a004c06f05de032400440a38146130476380a49efb025c7a68f251e393dee38b813e9ef312f42618d0f1d42344a7bbc0ef01ee3d0465a4f759d8e32f27b9c05b000604fa1a8c35101551b8637084bd18b13dc63f4875a812f0ab404b4f6f9ed602aa7b6c7d70e2d3dae38b8f698fae1c1a370c31913323164055864506a31c2c1a886e10ec13d9e1588cc49ecb0ac462f400986320d2c78b8759001201543688c9d0e8e3b1c16e860d19453d8e036806f1969266606b80cf18b1112e22585be812f0cd404b89989ec332dc0f18c9e9ebb32d40f18c9c9eb301cc0e48f089e8f1e5c24b40978d6e1ad419a80731e7e0c1c05080af03b608040fe81f903e63c74037831f012e339464c8cb1199233b406984c31eae3d1c0b282b918993d5e03981ad035e024c0238c82812f028419a80731e7e3c7418f806f03e607f410081db012e333c64f8d2309863d1415c8c529e8f01547a34f4580aa00c406681651e23016c1d7c0ab1e221bba04bc0a1066a01cc79f8f1d048a0c7c03781f303f207f410081db0d6e1ad418382ed012e0eac1fe840706961d6476386d10e8e0b743068ca300aa029204bc09701a6035c1d78cd70942335278ec2bb1a290ebe18f806f0982183453282dd0e921b5438280ab01a632bc2a78cda814b0c7c0378d1d19d2335469f82ed01a6130c78b40a18d6e1ad40508f4500e60ebc05283351e3a0c1c79fc25105d13c760528363882a3c8a052c3af19e23414121805701420bac35b86b506c6026405281db1e3a337c20c8d27060e0cc420284010732101c7ac43639a0a0d8c693832b1e7e3d5c0508f4505fe345c18d806f00ae08046aa8f0701561c1c36c874103323cf61cc8f3c9e7f0d8c693841919be03341628c609e7b10541fe4363875e33c468282431e8a01cc05082eb0d6e1ad419e830706620ba40118f41198e01b41b18f2f01a63cc466f436386623d140398363096e3c1c06082011aa93cbe18a805701563c5c38384070db20ff43a0839905250ebe7a280a105d60c041818d171a4e01bc18983af03b608040fe81f31aaa32b466f8f0700aa034c05587070db21d047978d051e2e3cde0cc840707320ff2797c3af03b63d1405083011a2e01bc1818d27062608046aa8f0703fa32b402a81f319be034c05587030da21d64175834b080e3c8e1d583fc875f0ebc780c33513330eac20243af875e06b47858cc71e8a02841808d171332337c79884171e4202fc65681e31e5e354429085231eb926667a280a10606349c1608c61019e0c0468b8d05048e015c1d781ad1e16331c189806f05d63c7479b83fd080e0d2c78787591a961b4425484a10d9e1d1c69c8d4305b600cc2148195002517b67878f171a963c1c79143af8bda05747a28f3d19be3d7c6638f3f07320b04630805301420c0c69383011a2e0c4c4cc86d10e2a1cf40cc8d05075e32b478081e3027d26662f6815d1e8a02841818d270582318406780531e7a337c377805b005e062464945ed9e7e0e647a280a10606349c1608c61019e014c79e8cdf0602345c18983630bda100411a8335039234146498199005e1cf436886ef00b605844cc45ed9e7a17b27afc1c31e153cfe79e8f1f19bd3cf679e8f3e9ebb15c46aa4f3d9e8a02841808d171ea60cd468282470606349c189806f1e6e0ff42038f3c9e6f3d1405083031a4e0c0468b824706260e6479b89989eb30d2c76082929ea710141dc84009e8b3d1405a8f5c9e8b31ec0508f4d0832337c063806b0d6e1ad47a98d17061a3d7410081fd03f235546568cc703623d140b28f589e8b01547838f1d1e8a02ac18d82ab1a093d760508f4d1eb70cac7ab4f59857e31827abc41508013d563f487229ea731ec0508f4d0832337c0638f1d065601ac17582fd05d233c40118027006e3d0466381b100fe1be436887211ea6100405e820103fa)) (q (ReplayFast.packedGroup 6 0x2847638d0d19f601dc19882e505d23cc420082eb048233540ed820103f2034c69f8cbd098601b47974f378b960d1c79b8fb71946327403c8fb89f6f3cdc2e58095012e02847638fb69f730cc41748027093a0ee405e84049f6f343467d807706620b941748f3105d6008c1208cd51e820ee406981df197a101403682011e5e130c69f4f378b96105c79b8fa59d8e350279bc5cb012e3e8c04a82cb1e3e0b0c03785cb01420c6479b82ed1ebb3b1c6744f1f81a6033c62545cb812a172c06980cf1e3e105c7d94f1f8b963c7c7ae82470142183402b8071012a0c641fe839903321cfc36a874905ba0d0c5dc45cb81423d743068fa51e3e130403880950632172c0ed81df03c63cdc17682ef1f6e3ee41618cb11ebe31a27dccc791ebe33127dbccdd0586332279bc24700ae0b743a387490da21b543ac873f1e6e0d2a7d7c3c707760ff22e5c24700ae0c6479780ab05da1c1c36c87410dba06642e5839907360ff41e483c1159e30fc1c38f779dee1a9a7aecfa501421304038809506323ebc7928f5d199a3ddc6288fb5859634527bbc1df1e8a3ed27aec0a1012a0d1c03884c11e3e3e947d78fb91f6e3c947bb8057063207cc7988417016202fc1fe8399077608d40d68f5d1ebe31b41798fb49ebb01c47ae8cb501561c1438386d50db21c8c38b819d0292153c29085711a253ee679280c301a6035c06780c9199a343c6288c6d03e6105c0c6804100ce13b411e4fb79e4a3ee40ef8f5d1f6e33327dccf2f04863ed67da8ce29f6f3c940fc87b901fe321c78581ad00ae0c6420b8f5f07fa31b41cc803500fe1be437d86d10daa1cf43ad8299069e189453f4faf8d6e1ad47d783071f6b0b0c68a4faf9e9a01cc1758fa51e3e02842608071012a0cc41748f31004609047a08faf1e5e034c0678fb398963ec61658cdc9f5f077c0f18cae9f4b3c7c05084c100e20d1c04a8fa5193a01dc19882e505d23cc417580230482325c7a080d3192a07747974fa58d6e1ad4167860d19560b0c64c83071f493eb63a48fab9ee20d3a5f0c52317c13ea61768c68830f010c0c34fa7805e016a78fc0a1012e02541a38f1f19e6183435b86b51a060b0c1838ce11f4b0bb453f4ef99df21a9a78fcc9b098201c418c807706620b94174802304de3d046708cb303c63cc46658f45189e0b2c681434783fa3c7c1a34fa39d8e33ea7cdc7e90df53c5678a834e919b128433243478142025c7cd8347012a3b1c4668fa19a820bb41618ce89f3f0e640cc4f9b868e07f478d8f63012a025c050860d1f3632cc6628f9f05da0b0c6584f9f83fa3c6c662824700ae0c6416e87470e921b4436a87590e7e06641cc83fd080e0d2c06782cb18913e7606980d719963a8467e4f9b81420d1c306854d18213e667a58d469f2f3d2c63b4f8f8c1a3e3a3e1c43f0a2d0d1e0fe8f1b1ec60d1c05080950632025c6798cb500ae3b1c7a587c31a1a344c26081e70a9e02ac38187050e0e1b4436a86d90eb21e5c3a08f9705260e641fe840706a618946084f979d8e343426088d09e430124049434783fa3c6c05080950632025c7638f4b068e3c846798d13196a343426180710f86015c0fe8f4b1a26079c7cb80ab1e2e1c1c20386d907fa1d041cc82988f87030c06980d7019e03246668d0f18a21f0c6364f9783fa3d2c689854f03ce01c402b8f1b05d63e5c05580c301ae033c0648d0f18a231b47c6848702f93e5e03880570e0a1c1c36a86d90f2e1d0414a88d1802212521a3c1fd1e963c6c05080950632025c1a388cd0c1a3da465988d11a013da60378057048e1b747a3c2dd0e7e30263f4874891a3028404b809503fa0d1c466860d059e1adc35a867b0cea153c6048a650bce0b0c18348cd80de07f47a58ec71e3632f467d8d3f03ce091c2618f2f0186034c06b80cf0192335469d8c5718e61f0e0c0863380820b621a3c06f1e963b1c78d831905da0bbc3198645068e1f0c65e8cfb1a7e079c02b86dd09863ca2455cf690e811f0e260860d119a1f0c02b8f9911551f0e260860d0f861b643a086dd19c20b0c68147c38f8618da466c06f18ee34046a380570dba12a439f8d370daa10a47a346339e963c6c18c8f970982183431987c30db21d044668d0100ae1b72466c6b50d66234433085f3119a3e6c60448d191a230347cdc6dd1f33153c6594f9785de0bb4175806f1e963b1c78d831918e632f467d8ce91a7e015c36e80490986079c39f87410daa1b6439187070f8602ac31980d705ae34ec0398ec71e3632f418c80df098e024c1d581ad1a7e130c0f380ab0336034c0798cd51eb232327cac2c319893e4e0ee81b1015602047c8c7030fce1be27c6c0730082024a0bec6b71f16019c0c0817d03a53e2e35b80410086075a7b0c70701553c860fe8f1f86623cca78cc24105d11b761238294812b3c6404a8f830db912262448d248dbb314c0668f21199d0cd623d8d20814b18342a78498812b3c640618099066a028404b8cf50646015c64f80951f1a341c1238f8318a603346678f5f1e3e32dc14980f70e861b7438c813f02ba05846448417039208d204acf19013202540508f81012e33d419181f301493c660508f81012e33d41918f1903b607f40fc81f3196e01b40524f19866a01cc04b8cf501423e2c7c68d071ea602fc7c88f191ec13e4678d8cb71d8e347430683ab1a46) (ReplayFast.packedGroup 6 0x1dca157c2c71989046e08d8b7483873bdc1c3411b82363f741758f251ea63ebc7988f3303f232bc64a8cb5055e31240b289888237046c1bb83750ee61fb43c181c31a320af4673840d151d070e08d837719723c6c65082eb092e342416883750ee61fb43b182ed05de31c47f38c8b01e2070c1e7c36f070d046e1bb83750ee61fb43b182eb07320dcc1e7879b092e3424168811b19ee2a9615682b319ce0bb468c411b87321e6c17584971a1201bc78d8ca102360bb41788d1918e20b1462a8aa503b607ec0f78d3119a23d147f2c4bf1fb73b1c6954aa581ba3c6c650807503563d7c0128cd103be3d1425b80c1093a0cb448ecd2b098234d224bc075092d046e03a82eb19ce0e1c16082bd18aa346408d8c7105de342412582e68237033c7f48f1b19423f9c64580f102c23e947ed811a8f373f741ebc1f908090f3e1b9839906ee0dd43b987ed0ec60bac65c8f251fba0ff42028cb503fa07cc64a8caf1f5e0f0420a82af196e31241768165070e24721bbc2eb079e0ddc1cc837307d223645dc83d7196a0b9c172802304a202ec659839d078e054c64a43d791b20f9c1758f1b1fd60f0456783d7092f0b9c172802301761ee21ebc67b0d6a3274671839d04ca33cc61982bb0b810dde1e783e705d623641eb8f1b196a125c12082e686eb0ddc1f383cf07b20dd41b984971e360f5a24bc2eb0d661ad465a807705ce0b94013824b04a202fc1888327066612746588cb3196e331c65e82f300ae0a4c03884c118ca1d143d6879b092e10a465d84a9197e19943228c3c879f0f3c7f28fec951f19ec35a82c70b822a945788b2104ca2a3a552c3b9076a2a941328bac9fdb0f9c33d86b516560f5c7f68cb105da32dc16383b5159e17041328c329fdb1acc35a82c3057a0ee41dd8cb717720bbc1a2840918ca30f465780db0cd207c4279823c9fcb0f3c1f382eb0d6e19ec35986b507320fa45dc8fe5055a0b0c15e83c1078e32cc65b8425073a0bbc64a8c6503e2054c02480231e060a327f2c67b0d6a32c41e082ed159e32dc1328c33058e17021e7c3cf07ce1adc33d86b30d6a3f941f48bb91fd60f045678fed03de109416385c1186609946774fed878e26241e08acf1e3601d435b867b0d661ad40d580ff1fda109416385c1186609946418cc89fdb0b3c20f8f5f1f5231bc1788ce49fd7097403a86b70d660af41e483c1078e109461f8acf131207bc0d3838704621db4611878d0fca3a627f2cf1b07ce0f5a388c1ef1ebd0f5e33f867b0cea1ad459583b1077a0ed415682bb054630fc56785c118721a2c61982650b2e3a421bbc3d507ae0ddc1b9836f05a2070e38881c31fc23124157c2c5058232dc1768cb083870bac65c8c551e3632847f28c7101b23e347f381c3191633440af8f1b194203647c681c319a2077c7f38c8b00aa04fc38a87190fce1f1438787430236066401d8cf7055e339a7f2c2f105de339c15f8d188e233f9465c80751e3632847f58cd103de06ac7af80ff18e2322c06281610e213fae78d8ca1019a05943884f1b83ee3c6a388cfe900a60bac02d86ef0de21f9c3f4873d0e22066467b811b18e20bc41778ce70556346208dc0751fce322c08d81ad034e06a4057801701253f9e03a8fe69fd301d4016802f18e2322c7f3c0ff038a06a27f2c05300de3f747f08a8f0802076c0fe820103e632546618caf019a059409f87190f8a1c240558fe3897e3dd2547c3b907822a3a7f0cfdd1fbf07e47a94fdd86720cac04a4f5981b63d627edc7110fd21bc27ecc36f07aa1dcc3f687d90d4d3f5e65a860d19793a9e7538c489fab132c0604fd386260c5467940a39e4a0cf4051809506723cc47998f53017a076c0fc82010c8218fc7b186430bc6326c6798ccb1a02015418980d31d8e3c5425f8cfa9fa312fc7d14f3383fa3cca7e7c0d91f193f3607f8f409e1302bc05a8f0881473ebc0514f2f81a6319a051cfcd01463eec19c8f311e4a3d4c79780af0192035c0698c670c66335a641cc8302be32627e6c0a31f760ce47988f251e3e3cbe19c831500ae3d4c05e82010c7e190c0fc8f631e5e3c547e584bf1a250eb60fe83ac9e5f0ce418a8057048e3cbc25b86410c7e17243218ec30db9028e7dd833901453eee19e8094875b0eb40a946d586de1b527d4cfbb1f5231b27e5cec71a193f2620383529f8f00b40404fc58fae1d027e1cc9d190e31447e0c161027d3efe06780c918853eee17982ef19c53e9e3eb86f29f4b015c7d34f8980d201b40378cb319e607e47c44f3789823e8a53ec05501563dac0a445cb81de03dc79b4095812e172c04a8fa28db3035c05540958b9602541618fa48dab0e1c12a83d48da31fb43b943478c8a352204ac6d50b96025404b80a10d6a1acc33d8675068e19842f38cef0d6a1adc6a086d1060e1b643128d1505da29f236cca8105da3452368c07906620ba4013849d017a3d4a1a3c0570daa172c1a380a1012a0c641658ec7194633a462b8243019e00c47dd86d9069e189414a873d0da21bbc02d8fbd82d234f236cc0570eb21d7436886d90e7a1bcc149805b073205941fe841719a93eee17582ed1e4a34327dcc43309693ede03582f301051b562e583470daa3e867638ca29e6f3d0465946d5812e028404a85cb1e6e0ff41cc8fb700aa3b1c037831919f6091c0cc873f0daa1d247d082dc9f6f))) (q (q (ReplayFast.packedGroup 6 0x7e433f8675051e0ec40f781fb00a63fa46688d31019a059402d86f50f8a40c4588503399ba194466f50318e6a1c640ed80b500a6059409f814701de156c0d481ad04311dfe05583f90e121f143bf502b999a0bf4664502583b602d40298165027e085c0779024813f027c0c8811b03de07e478d80530d6e1acc64b8ca1019a0c848158425203e102444e902d9e3607bc64b81f9194210240fd8ca92046076c78b82eb092e327416b8b3ca0573c6c0fd8ca9204607e4650832103de325c06681db017602d4029902901561c0c3f386f92056318c016902d1f5631f407f81a9035a0202817cca50ee632b2816cf1b2056318c01681fb1952408c0fc8ca1064207bc64b80cd03b6014c05d90291e213d0e7a18702a0573c6c0fd8ca9204607e4650832103de325c06681db00a602ec81480ab0e061f9c3778fe718fa00bc0b5805aa05301bc0358c9d204f405c6315023897e3e8204fc1ef03f202ec05a8053073a3fa466880cd02ca016c37786f10fce1fa438186fb2046027c18a831b1a32342424b901705d20bac638802300fe40960d681a8a04707e40f78cd1019a07ec69881db00a63b1c6958071204312fc055501f9a320e7464f501d81ee078c03783d1073a066c7ff8f6d0e493d2600980ab1e921b4a3a7c70b05b61eb43a74f4f99ca341c03b8f4ea037406c66342fd84960bf280dc3d11a2d1e4e3eb8792a033092c185501780e60bfc17250158ca218fa809cf910155404638280aaa01f0cb432f500d819a0314665871118d5402e07980f119663c6c64d50099a0e0f4468c500780ee0cba802cf3f08250bf603b82fd05cd3eae0b08faa8f371f743cd5003832e25b2800c053018a01fc02e8fa70df93ffe07b813e9ffb0f4416d4ffb865610027fcc06f05b53fde41e80aa9feb05bc0b48c7c9fe71adc35a830f061a0c9c1744ff18e1602ac7f7c4bf1fdb3b1c66a4feb8952351a3bac7eb0ee93f8602980cd03be085c09f8f6d0e653eae0b58c969ecf1eb4380430380e603741818f209e7f1d1c3c3432f84a20cbc1744ee78e9e004c66cc7ad0dbd20f63e287088fbb1f7464b8171188d1f760b4816718951e6e6538cd902ca316a3b9c6550c7d1dc677387728e8f1f7c3ee44eb8e1602aa157ccb91e3632820d3c36f0711046e08d82af0ee220f42758f1b0f36346465080550e8e33440ef81a7017602f40fd8d311ece34241748f3f004e092c67b849d19ce0c546958071097e3d147a3cf4718a93d9e1898f671a6a19042e48f690bc633da7b3c4c31fd5069e78d879b19421d1c66881df00aa346441e86b70356069c01280ff03b23d9c6848fab1fc234d47f584b7098212746954feb862601bc06980ab0e0a1fa4699874905760b741238cf69fc3135435986b5018218fc32080df0be619a27d5cd191a120c4c03780d3017e3f8419b8cf71ed2091c2e482dd0c761d243218faa9fc30cec7cac2bb1a653d9e04884969e8f0b2c6994747907a1e6c78d8ca100aa34640f781ab034e3d7c011802501fe06b46388c8b00d6032401a807f0df61be43f487e70e0a1d6c3a38f4705d202fc1888333093a0d3c69a8d2b0c8a130469680ab1d4207ac6984f4798e201ac68c8d0906260b74123824519ee0ab46734f339a321adc3598407084a07bc0d581a71ebe008c07f81ad18e2322c03580c9006a01fc37d87e90eb60d2c1888313112b0ba4684479b9e361adc35986b50f36225453f8a8f084a0f040f78f5f061e2dd45678b2b06de3faa44ac83d0d6e19fc33a86b507620a8479f82ad060e29fa3cdc83d0d6e19fc33a86b514fe3bac1d882a10f3513ae3b88cb9112a13ac775c4071d7f1e0c5ba44eb82361dc465c8a7f055e32dc18b86b70d6a13ac65a8f631dd60c1c65982c1048e312416e80cf0e8e3afc1a544eb8ee232e444a8a8f078e13ac05d867d065e32cc595839d192a23660a980fd0a31225627582af196e1dc465c831702360e641508cb3076a225416788d916e93bc63228b7091b319f4567836f07b21dcc3f687631de1225602b8cb51ec6091c7a3819889d71dc465c82af02361adc3598f33196613ac44a842507722362799c83d1e7e3bae35b86b514fe3d9c1834a8f8f062ce244ac11b055e20f414784eb07720f1c44a483d8d6e1ad403b8073061620f246cc1f1192a0e74595489596560abc3b88cb902361adc35a839d14fe32540a9802305d23e5418344eb96ea2a3c6578f330ee23bac65982af196e32e408d87830776225406180cf01ae032411a823d189232fc632817d00e613aa44ac7830732015c18b889507da23647ef87450e7a1eb43f3870b0eb20d3c3218fe111ae02aa7f0c4b7018218fc0748cc7097a32fa7efc0571fbd225602b889506961d743eb87411fbf06641498f1919693cce3b88eeb151e07c46574eeb996632e433f8675192a0ec41ce8ec38f062b7a547c2af196e1dc465c840917711dc6157811b1fba02547f08cb7151e32cc02b83151dd60ff42008771073202f40f985c90c7e32bc14c864301a63b0a775c2af02363f8465b8a8f080e32cc18a80571fba3d4c79881db040232bc66180d31d8e32f403884bf1e2d2a3e0518f4d00e63f7435b86b50f373cfc1568306855f046c3cd8fdd1fbe0aba3cdc2af16ea19fc33a8f1b05660ec41bb878306ba29fa3c1cb2b07d22ee21bbc2c71a650dd620682d19dd6) (ReplayFast.packedGroup 6 0x32e407b8165019a076c05e8053035a3dbc10c87330fae1bcc38b8cf9028211d42908d2f08f634a47bdc43108d53dbe35b8205001607541cc83fd073a32e407b8137040605940ed80530ae615a429081410e2a1f9c3778cf91a5e1604696847b1dc312a46944cf982ca0334029806089f71c9439187d70fd21c5c3988141043214842b98568852f101c124839907fa0594102800b0d6e33dc1f4893d1dc2002c65982050d6627740d8821118d62d8c67f8593095213b467c847b168909260b280cd026e002c0ed805304920a3c659806d1ffe1c5438c87e70f8a1bbc3848297015613ec6708f458062016a27dc0cd015e02d4029805b005600b46358303012633d41808fd285a700b47a242978cfe19d47e88d0104020ec467b8b111dd612447d1428f82ca033400581db1eba0a3c65b829719620bf41698cb4852f0594066800b03b602f405d8053048621c47b983230f5a331c3a28296851f076c7ae828f02ca03340298fff0e2a1f9c37784fb18de00b402d4f5d82ca033418a887089f7014c0b281db1ffe1c643e287430e2a1f9c37780cd017a02ec27d887100b60c8c00280310bc60a5e14b85c90c813d160d8807e8bc7345c17e8cf089f705940ed80cd05a70c6c438424984921adc102800b03aa0a3e029816503b60a3c7ff87150fce1bbc38c87c50e86059406681db017a02ec029887100b60c5418d8323000a00c47a78297202e17243208d16851f0594066800b03b602ec4388315063632dc80b8cb48493002c0d68165019a04dc0ed8053196601b407b8fff0e321c5c3e287d70e121c940cd819d1f4601b40ed867f0cea153c6808201076233dc77583eb092202aa005c1db017a02ec05a867f0cea3c6c0fc81fb03de002c147824905a60ec48068cf71a02332c81f904119e6125c17482eb0046009c0d4849d035a33ec03884fb08122c4467a9031202e1f1463586ff00fd13ee0b2903f201a085c7f0873520161f1464286ff1fce01fc63542d3817a02ec8038f4509f640f416944fb80de01c47e542d3a00e092414781ef03f2076c02982d31a12333406681650bc602ac38384fb0fae000c7bd45e3a00e02f405d83252052345a27dc28f03de401c6668165019a3c62169c28f03de07e478d81db016a014c2f182d31f56059466886fd19020c7401680ff015606a438181ad0fce1be403f82ef1eb90b4e2f18249051e07e40ed805305a6000c7f4813f063a3dba169c5e304920a3c0ed80b500a60b4c0d480ef09f5178e0f78059019a3c7c06285e3199d0b4e0f7805905a63fc40fc82d3204a076c821c0531e21409618e83131a310b4e0fc81db017a02ec02982d30bc63c640558f43863a0c7c8148d349e33014c7a146fd98ce3f9c64045e38322046c0f780bd017603340688cd718ce128478c8cd485a706b40c8811b03b6014c06285e305a63c422f1c0c504920a3c0fc81db017a014c03f90010dfa1bec23a87d70fd21c5c38281470156148418e831f1a6a178c2384f45a00e092414781ef03f607e40ed80531a62336c68980cd00de0c747a280ab0e061c1c3f387d70e5e1c5c81284090566348a7a2c1fb20850926147800b03de07ec0fc81db049234046988cdb200e344c037831d055a33b47a29043a08641167638d3ea08702f405d84c120523552124c28f001607bc0fc81db017a02ec05a80530492403467b8ccb02ca3f4481f904119e6125c17482eb0046009c0d4849d035a33ec03890430fd21bec03f8c6b202e33d420483171e2d410e382873101560fbc10b5041801640fc7e8828f03de332c0b281f919ee40340ed805300de0c74788503f805a00bc6358fe71909092605e80bb049240f626190291e0d40b61928d169ebb0acc6674f198c1a1dcc66f42a988120d4a124c24905520ab47ae42a983f209247ed90071e3a01bc14781ef03b60c747a282bb19b90926803828f0322046c0f781f903b601c4124860d1a12333419282ad1e8a338a124c3991e3209242f182ad19e1092605e80bb055219041248cf09e3301c4803828f03de07e40ed80bd01763c64814c5e30c813c6669a8cdf1a2e0c747a2428f8016064408d8f1b1936401c64e8ec7194618346568cab013f02f405d85d70c81002e0f781fb03f23c6c0ed80bb00a6027c0058c97194232a4066832120460a3c81480ab0e0e1f5c3a086f5817602d40cc82931e323272147cf1b03f2002c650832103de325c066809f0cfe19d414783b10322046c02986b70d66109464f840910ca40b2005c1ef00b2002c37a8ff1819a3c7c66746f5813e07bc0fd8f1b03b6014c37a832110e23eac0b28c8119b63f9c633806b20761d143d68ff0a07702ec05a8199052640e678c8ccc90e3014c7b987ad0e8a0a4c006800509f5002e04f81ef03f6076c05d80b500a61bd419088710016336c0b28f730f5a1d140cc8293206f3c646894f7380a61bdc38d8f7290e31bd4190809f03de076c05d8053019a03146338fe7202e3204666816101e20664744813e80171bd4190809f03b602f405d805310e21f14384874305260a6400585c90156190481ac4c31e0d21c637a8321013e3c6c0fc867f0cea0a3c1d88191023607bc0ed80bd0176014c81a903110e240dc1b0863f165a337c3128629115722ac14c503795c6125c51c82d7199940d604f8f1b03f219fc33a828f07622c4237ac09f1e36)) (q (ReplayFast.packedGroup 6 0x109c003839f88da11d402f439b9e720e7c1cd889501ee04dc029842d052a1d143d68ec71a5612fc205442d817a19d433e85c91a6612142988470881701b40ed80530e161b7c05580cf1dc2102c0098785085a10bc3eac7eb0faa19ca79cc89503b6014c79c82930e8a1eb438d8fff02d234ba79cc0bd017602d418a831b0646346469bcd091a6a34dc1724f0980ba000405e80bb1e620ff41cc84db062a0c6c1918ccf199a337c7928d3786c218fa26dc053026e076c02c84da99c334c47988cda80c3017400081370016076c05d80b50d6e19fc33a86b507ce0c841ce83b1162201841a885cb0406338469180cf10e205846488ae307a2065c68989c905d20b940e4824b061d33861ce8ae300da0c8405d80b500a60f440cb8d1305d20b9480b824105d631dc14980c5005a01fc7b387448b970e74190813703b6014c02c81f509b71e6c7ff87190f8a1d0c81d4351998607d46574061873a0d4400580610a463302030c559026e19d433e806086a30f9c09b800b0ab2080c58886750cfa2b8c0cb89c904462c742ad80618a622c1a02ec001026e002c05d867f0cea32cc6658f3103ea0ec467b8d0100ba0184147cb1104930fa45ad405d8002332c0fa8d011fa202ec7988cf7001632cc03681db017a02d4029805d1a0a18fc321824919e60ba4172802705d6127467d854f173e0d9467a80cf062e0d42124c001199602ec7988cf7001632cc1e88b3d017600046658f3119ee0c7405e805d1a0a18fc32181f51a023f441108249083e33d2124c00b196601b40ed80af016a014c067835105d60bbc1768c6b1e42338202ec001199607d468080bb1e6233dc0058cb300ba33cc1e88b5b00c3153c7d1405d8002332c0fa8d0101763cc467b83251fa2002c659806d03b602f405a805305d20b9401382eb093a33ec2a78b9f083e33d40678f16800301740308f3d00c2092402e8001040234047e885cb1f12002c6598165019a076c05e80bb00a63ffc7f087150e3206c43f387c518d61cbc3849017043a02ac6798579063e33f43b98d0480c301741248001017a02ec04a86410baa340a000c165019a014c1478f4509b61ccc39a87d70f8a1bcc38b87410e121d7c02d816503b6014c00181410a42059406680bd0176014c030847500023d3c18d86dd0dff17242384001805a0014000802b019a076c05e80bb00a60c5469b835301560a540d686430c5618fc79c44db851e08040b280cd03b6014c10e8217035a136c38a87190fce1f1437787590e121d0c02d802b0002001401680331a6e348c2bc86fe9a6f076c05e80af017602d418a834b06a602ac14a82eb0c8618ac049863f18f51bfe6378d1b0952347a26dc1db019a059410b821d051e080400580531ef601b407b81b11e1205043ae87610dfe1f5c3d68d2318ee1bcc385831500b60184055803309b63fac69b4f7b998615dc6604f45851e0594066800b03b602ec05a8053052e1bbc37987e70fae1c54399875d043a085c7848cb7062a0d2c17582ed05ca32d2784c1ad0402076c07b81af0362050437f8d2318ee324418a834b05d63c2237fc55b1f5e25ca147cf3d051d0a5e0298f4480bb09240b280cd0016076c02982970dfe3d747bd8cb91a3203dc7ff8fe10e2a06b40d887e71ede31c4377805d060600c46734f7b83b60a5c37f8165019a0c8443846ff852e081409b800b040609240b280cd03b602ec0298cb319ee03dc7ff86ff1fc21c5c63581ad035e1f5c642877d1e123dec679831d07e70f441fa4297840a04dc00582030492059406681db0176014c14b8cb319ee01b407b86ff18d60fcc0d681af190a3c241758f7b19e60c741e88fa706063384018824519fe0b6c3a587490fae1fa437987170e6201740a0853304393e9e0058cb319ee33cc1e886b70d66109459e4f7b85d6014c80b830119ea338418b80310696016c67ccfa70eb90fce37f8c6b001632cc1248165019a076c05d80b500a6085c27d873507e60f443e28cf30ebe0b9480b82eb069633d237fc00b196601b41248165019a076c05d80b500a606c410b84fb0e6a0f443e28cf30dfe0b94175802d00fd13ee07b806d09f6066a14bc2050016059406681db017a014c35b86b3073a32e444a806d01ee0a5c0d68cf9042e109439987d70dae1bcc38b81410a423dec02e801308ea109c2354f7b80620af4673429780160e7465c806d112a033409b81db015e02d40298f6f1ef634b47d5802b005a00c40198c7119ce34a4049830305d6128c80f8d2b062a12e478b424982ca033409b800b03b6014c203824907320ff414b839d197201b467c8f6f112a3dec6968fab005a00c40198c7119ce34a418184a3203e34ac18a84b9075f0ebc0304fab801632e407b8205026e080c0b280cd03b6014c359805d0dde1f9c38a81410a42164c2b44f7b9ede002c65c80f700da081409b820302ca03340ed80bd016a014c770805d0dde1f9c3678715002605042138521093a15a469585731ef53b8601680331dc231c27bdc00b197201b406681db00a6017437786f30fce1f5c3678733002608642148f7b1a51225605d80b50482091c44a4f6f88ea3eac6968f6f1a5211ec6974fab88fa34ba7b7c00b197203dc0368165019a076c0298f6f02821c543f386f91ef612a47e38c709ef706c42548c709edf02f42908f7a99f3002c1cc83fd073a) (ReplayFast.packedGroup 6 0xb6c17588471e6a067a09bc3f700c207f4004800b026e34046988cc305a6344c1e886f50efb130482246f585a6344c123800b198601b40ed805301561c143f4874905c2183482242d38016330c03681db017a02ec05a805305d2009c120824b093a33b469f803109821df209bc3f700c207c40fe86b70d660b4c2128137113a1bd45478ccb19ee33ec6708cf49dc310245cf4a8f951e1acc35b81fd03e2109405d80b50482090c44a82e91e9e33346868ce18812153c5cf4a8f8986076c029806d01561c243e287a90e0e1f5c3a086b30d6e07f40f88425085e0a4c1cc8ee1151e338466a854f051d3b862e484c303b602f405d80b51a5634242a782e9004e11cc2908562951f33842048a8f051d338603684c3173e3b84547c54f1a39227635986b700c207f40f884250986002c0ed80bb016a32cc65c8caf196e32d420482e9113a090477041378d661adc03081fd03e20b4c21284c30016076c0378137196632e46578cb7048e102477042d389860fdc00582d3023632cc5478ec71fad2a3e00581db017a02ec05a805305d2405c013824118ca01ac016877d81560e7e21787030b921f9c377839e85a7130c1fb806103e2076c05d80b500a601b405587030e0e1c243f387d70f8a1bbc3a087a9026e1bd41698ccb19aa3334815854f05d20a5c2b1802320760574290839902ad0b4e26183f703b6014c03680ab026e1bd438487c50f521c0c3f386ef0df202ec05a877d0a9e3434172901705d60b4c639477d87ee01840f881db0abe15dc3be8d108cb711c427f865b0bcd1df600580bb0d6e405c17e81d51406083c0d8829718d11bd605e80bb016a123c24e80270c530ba47e5413789860fdc0ed805300da02ac38287e90f2e1c8c03081f103fa3b1c03684c303b60fd43148d2b0a9e183409b462987a2152c5ad43f587ea33422e5c60d16ad0fde03081f103fa002400580bb019a033c06280d1195e334466d8cdf199e319c66b9017094233341faccd507a218342a78b5680c30024000800b03b602ec05a8053192a326c654806d00c2408c1fa8c9d05d2009c1fb8cad0646172c21780cf018a409c64f45cb817a19d433e85c909b714c423943f78002002c64a8009195202d405e80bb07ea327464d82e52046018403681db00a6190431f85c907ee10bc18a8361193d10be794829487eb00040048ca92046326c030800b192a01b40ed80bd0176014c18d83f5195a190431f85c9052a1d143d6870b01560fde06780d1193e195465243f580020024654800b192a3b1c7c78ca2826f126c00781b30339017605e80bb2029002600081ff040232840fa8c970012102464f82c71955002600081ff193601840058c9500da0804650832103ea325c066867f0cea0ec40ed80bd0176014c00482950b9204dc3208c9f195a3b1c65184c101561c0c38287e70fd21be43a4805d193a0f4430682e0826f01840058c9500da325c0668ca103b6014c35b86b3067a10945478ec1195a18bc7704061817602d4120824705d23272004c053000207fc1008ca10016325464d81f5192e0334004806d064219fc33a83b103b602f405d86b70d661d1439e87ad0fce1c2c3ac8061203e10941a98a8f0c8618a431f8cac80c307fc000800b192a326c1008ca10642076c3a287ad0e821f5c3be870100ba32741e883f680bb002c0ff8c9500da07d464b80cd017602d4172901705d60b4c631400980da0c840ed80bd017602d437a87450e7a1d043d687e70fae1c2c3ac877d01560fd41e88c9d05d20b9401382eb093a0d2c6518c9f098212e481740018cfe19d409b800100ba018400483e70762136c21743f983b60fe2217c39d19c20c841f381370016076c02985cb040610bc12183f9052517b62608fec89b7000402e806100120e7409b867f0cea0f9c1d88ce10642014c0678d3709b6172c2f68d548b970e742e58ce08bdb01b419085ed1a261dfe1e88ae28bdb076c05e80bb016a0ba4172802705d6127478b84c11a7d136e0298321073a033c69b8ce100da002c0ed80bb016a136c57185ed09861dfa2f6c5ed20360bac1724d37817a02ec320863f0b92190c69b829899c30c8400581db017602d47ef83f98e821f5c3be83f8885f02ec57183d11e9e107c57a4009801610bc65c800119a2017444a81370176102c670806100a63ce40048f211a6a3cf480f80cf1d813cf605e80bb0c7e02d47638d2b0a9e2cd45cc836105ca292c16b8d089e43002c65c806d112a04dc0ed84c31dc20ddc80f4f098c1a3422770c32300a6033c05587030e0e1f9c3eb87590e820d4c14a8625177100260058cb900da22540ed80af017602d40298221083e407c06783151d8234d42618f1705d60b94684800905da31c47908ce69d830c5405e80bb0c8218fc2e48643052a34de7608352885f02ec000806100ba002c05e8f31195e3c24217831506360c8c6678ccd19be3c941b2863e885f02f405d80b500a6105466780cf0736337c320863f0b92190c1a9875d0fae1d0414a86dd207110b61748ccc8737188c04a40618002002c05d806108160e6c65c8f31195d102e0fa820119a10e6e05d813700020184670840700ba02f405a8f091e720e6c18a831b064634dc80f439b912a01b40ed80bd00a60e6c69680d1097602ac38187050e0e1f9c3f487d70dde1e5c3a082950b923b1c695854f092a)))) (q (q (q (ReplayFast.packedGroup 6 0x7cc78983d103e2334c33e854f0c1a35347548169127608941138b3916be3bac29a83bf16e53b9e1e88b5a99a73ce463184a11949211e6898c6d1a1e153c2508d0c87eb341c32a8d0e8557002406780cd0002333c1b18009019a031463380d119ae128466a82ab085212a466942ab801203340628c6701a2335c2508cd50002401c666884719be18340678ccf0136002c7b18cd107ea0f4466d81ff192e03dc77382ab19913b9e0298031048a3b9c17048478012033405e80bb108e18fa7b3cca119463d5e158849a9e9f12547e54f459d8e34ac7a1c60d09313cf638680aa9e7332a42a78ca29e6b3cd46aa4f29995a13046514f239e86401c684902909853c867e584c11a2d33be2618cee9e2734c4763854f1a553c1e7e5854f1a2533be684831f1a69338605e80af016a1ad4049801b009612742564c6981561c0c3f386ef00bd2a9602981650281002600082b300111d76000900700161bd608d8fd7198d126e306849a8de7153c50144c3863a40b2205c0f702810ac618e83d1001e00440d0849305c100260048d2505760002004c001017a02ec8148008814b0f4459e40098002401c04b809f0012002c7b181db00a602941588cc719be406c0f881f5195a355407b8f0701561c143f487231e6a0682158c053001600040048097200e027c052840b0de6183415886f51ee90ac62f684c305611bd61e88b5b0012002c00090071ec6076c02980ab0e0a1fa439186f503e23e8407b855303351bd680386b70d6a0ab4664830705da291a379cf6303b6333465a8f7903e207d40558c9d1a261c1438487e90f8a1c8c3d48fcb01ee153c0ce85550abd102e08d840b199a07d46898c110a9e3f2a205c3d116e90ac60fa9044826f15345ab40a5a00e3d8c0ed840b197234d46848d311fca02ac38287e90f2e02947ed4009800202f405d80090c7e025c09b84091f2904de0048001017a02ec31f80970d661adc1028425026e0ac4803809f00163d8c0ed80530d6a1bd43798cc71a2e406c0308b3516720c2c78b8f0f0922352c2508d428de7002c00090071ec6076c02986f28deb002c00090071ec6076c0298d350de73c5c314c62717710ac61a28bb9068a2cf4000900705ae3c7209bc6b30d6e081400080bd0176002431f8097084a04dc1588bba89f705947f042b1a00e10245528d08826f000480380bd0176002431f8097013e1acc35b8205084a2eec2048d35026e13047ed4137801600048038f6303b6014c78a4009840a000480386b70d661ad40048629012e1984212809f026e0ac418341378002401c27d816502e21bcc688813705da1bd2379cd3103fe328227dc643001600048038f630de6338427d81ff005a1d741778137197232847b781b120011d7635b8205001601ec0ea8001200e32d468481b1081227ba379c0530062016c37987d70eba0d3c15482ed1a1113ee00090070016076c057805319c207fc6778c9919ce32c46348f5719c60f4427d4cef85620002670c2b119d91bd600086f503fe0ab467646f582ca0ab464c4629800202f405d9028826f1024529406188120f4451d4009800202f405d903d0c86002c00090071ec6076c02986b30d6a002404b8661013e401c15880608013002c00090071ec6076c0298009013e0ab4030409fa04a0c5c684406181563c5438187e70eb20aa468482ed19cd0026000809f0016401c7b181db00a63c8c203800906262a3c05540098002401c68a40018016076c05e80bb00a6002403081fd03e204dc31f86430dea00046598ccb19ee34047e8806d019a02ac38187e70eb218a41548cf48c53000409b805d1a05000637a80bd017604dc32085c900c207c4004800b016a014c00086291986336c03680cd19de3c4c69184091d8209041238ce09e2702f405d863f0caa351c6a4cec7097234fa677c1db01561c1c3eb8741017602d421786dd206d33861748d128c531bd405e80bb026e19042e4806103e2002c0ed80b500a618a465780cd1fc622741748027048212742178071197922767b18cb5048e10ba314c6f5017a02ec09b86410b9218fc03081f103b6014c0368629085a211c7f7842e908f033c0688ccf0caa335a216c0bb016a0904123842c8c53033403680010dea02f405d81370c82172431f81db00a6211c121842f097618a402e86551a91211e066806d00021bd405e80bb026e18fc321806103e200240ed8053108e18a444e80ab08122a3e78983528c5302f405d8641016a12fc44a84091d8209041238628913b002c09b8ce100c207c431180bd017618fc44e8a8e99c332dc02e8cc4951f40cc667489d817a02ec09b864100c207c40048847112b17546924847817a02ec31f86b300ba195467785911a923b1c17e85791a8234542a783d116a1000637a80bd017604dc32085c900c207c40fe80090002076c02982af19a22254698806d019a3f9421746f5817a02ec09b863f00c207f405a86f506420c5418d8d0907ee346237ac0bd017604dc31f806103fa02d467b831d062e33cc67a83f786c20b9209bc06103fa04dc169c2d306460c9467b42d39a0a0c8469a413787ee01840f881fd0012002c0ed80bb016a014c09b8d05198e337c69a8d551e0e01b405587030fce1bbc1698d1705d2092c678829702e23542169c00b198e01b40ed80531e0e02ac38287e90e921c8c05783d1048e) (ReplayFast.packedGroup 6 0x1fa43cb84b7012e01b424a8f04923b1c0c3f386ef1f5d0e6e175808286c7194469942df8fd21e5c24a42339d5212c204bc00117c208cc04b80cd019e03448178f5b1f79025e00080971e020b7c04b9007202e08cc68c8ec71a8a027c48e904685bf025c1b19017012e0ca4814800105be08cc48e8f22812f025c697902d0735412e397821ca09303dc552502d9a5e3f4e0008f5a9a5f025c311823320961066763891c812f08cc050809701420ebe19c80011ea5025e5f08233202e00042b8856f012e0ebc2b9852100da016467b8d2d1a3234bc8178ec71e963de47508fd30fba07746958ca11a12411c24880f7048e2a9438a87190fce1f14397874d0432065c17043af8d660cb4816863f0caa164a04bd01704660ebc6a280a1097a106404b8d190632411a20cd01717c200042b783af09b21acc19484190466405c1d78d45014212f4791cf23208d0ebe26c8be10002405c11983af014212f482590490129412e1699046a09315bc35984198832164a823cbe10002405c2b88521046601b4029903d9e96328469780f703c605a40558f6b02810ebe26c901717c21acc35a9039075e0c4481e43af97c208cc80b903909b241041d78ec7097234aa820c6b30d6a0ce481ec63f201a19021d7cbe1000208cc03680531e96328469781e302d211f41d7503989b2000435a832d1d8e40de7ef903180e612c2817cd2d1d423342816cea1083234b2813c0790939405e2698be09ebb18345ba423397c2000433f867507ce08cc06180cd019e03140688fbd1eba0f4480b807309a6408c76390271d4233546658f4b20160ec464b8cdf20570e743068adea04f0f9c2ac867f0cea34ec7cc8fef19fa0ec41ce900b15be18346a550238652030280bcc751d42319a7decccf1d42347a7aeceeb1d4233347548c669dd731d47548d0e99a7345c7548c7a84673b1c11948838d661ad426c84bd1e0a13ee19b84fa8f231bc43f48791088913ee7ae863e85bf01e424e84330d6a0ca41cf8cd3018108ce27d83d103ca2f84036800100a63ef425b85710ade14842b982331e96328c69e80f702d2050438a87170fce1f5c397872503360b7c6a28d43097a34ec7508cd5043a06c42048c731a3a01cc1948fde85bf328c18e8f8f19f508ce5f084fb1f7a000425b856f0ae60f4418e81e500da016426084b90922220c1198d451fe2352c7a587150e323a8427984f50fce1f1466f879b16e20304397874d0652087416f83451a4d351619b90288467220c00084b70ade0f9c33f86750466402c7f58d051e960e741d88ade84670f9c2ac80010d6e19fc33a86b31e960ec47758b39084a08cc750893b1fde05a46a2501588122ce2806c5d50cd1402e1968fde9f7b13ec18e81e517c201b4000805301561c1c3eb87170a9a3d2c2698ca30ae203dc2908fbd02813fc600084d30ae214840298feb01ee05040b48d509fdf3e646524fed80a600227f5cf4b19593dbe0f2806d1edd002e029800a9f5f014c003805e9ebb19042eb86689e43132426b8d4a89f73b1c0f28be100023e9c27d8faf097a13047908f4b1a7601dc1978f291d423cdc1ce8cd51eba34741938fde9f5f13ec19281e517c201b4000805301561c1c3eb87171f5e401c7a584d3193a15c407b8521028205a468842b7a00e0adc68a4faf89f60c9403681e500a602ac38387d70e2e2f840008fe10a9a3d2c2698faf19453f8600080531e96134c64d857101ee14840a0816919fd051e029901f1a42327c0b481469fbf1acc269856f018203ac07385929f8f0c9403681e5000233cc7a584d31f5e327227dcbe11f4e0f9c000867f0cea345c6a18077065e34147e384b909223d2c6a583b1195a3a8477580f7073a337c56f819709f53f1e68b8077065e34141f382d303ca01b40008f4b09a632b47d7c57101ee0e742908a7c8bc71c1c3eb87410e061f9c3778d1700ee0cbc68283e705a6000402985e3064e090c14b82e9052605740118399073a054c6564fa789ae3e9c80383371f5719042eb8d149f4f000426b81e507ea3e247a58f7919e6344464e8fa182d23e3e1ce88709f130c5c1908cf49ef7135c2b8852103ca01b47a58f7919e63dbc64e4f798d661ad4199863f0c8217543ae866887eb135c2b885210ade079403686b3067a0cb431f86551e96164c07380c100ee343467983f5193a0c8425c8f6f81ee0e7453e4ea9864e405a1cfc079073d34d62198cd381ba12d21cfc4c501d60302050c0a11a690c8e0298077065e0ba467d80270482092c1918ce9015600c41cf4be19d8e152c2a68d3e96e7033c0628c6e96bf15e443e406185de01823aec6b70d6a01dc17282e90182092c3ae4b4f8c860d4a3aec0df061d0aae03b833305d2009c268849c80171904004c5c9085d000605d80bd0016002406780c501a2000465b8c65197e12843b9875c8003000405e80bb055607cc0fa8ec7169e40a45af8b731a6234fc6aa83d10b952dce5a78b5b16be02ec05e800120522d3c76382ab03ea07cc0f886750cfa0f446508d351a5618342988be11a5d2d7e0008b4f055607d40f89007193a344c5af8be50a4634425afc2ab03ea07c433a867d0a612d3e00480c501a23b1c15581f503e607c400090070cea19f47898f0719a60f445af8d3f0a6234f42918b4e96bf0aac0fa80bb017a000400480c501a240a479a90071e0e)) (q (ReplayFast.packedGroup 6 0x33fe0508d090c8a3b1c67f436380da014c05587090f8a1ea4803800f012e134c1b185ca99cf134c0f38097001e136400586b30d6a19941198ec705a602fc05c806d00a6339c0508d2b0c8a303478a860d05d60b946844ce7812e003c26c800b0d661ad433280bf0172339c17482e504820bac12488ab1a090926036805301561c1c3eb8741012e3c5c124829299cf01b402980ab0e0a1fa43cb87490e46136400586b30d6a003c332809711562f8678282b11a2d08ce26c800b0d661ad40078665012e01b40298d191a4e2f840f28ec7064a01dc1978d1d015633d438387d70e2e339c0a38d23093208ca0a3c0010ae214bc2908146846707940368053064a02ac38587ad0f8e1c243e287a90e0a1fa43cb87030fce1bbc04b855f0c6a137c1194ce7801601dc1978cf5064a079404b806d00a602fc1748241085e126660886251829003e26c800f00161354820400f89b2002c00784d509f5003e00084d5001e0eae0f281e303ce0eac650400f9a921354005809700da0004029800f19ee3b1c7bc83151a56342405582470e0a3fb43f486410c761c8c3cb80b70162190c78a82eb05de0bb46388ce70092024c0d6849905ae067a007c0971dce002c35984d90d6a003c3348d49062e13547808d2f0baa11d423c846d0862342a780c0011ef1003e03680531a920c5c05587050fd21e5c39184d5012e18ec78083d10342003c0068fed092a3e8a780c4d50c7618fc19985d51a2935260058097000213547bc8be089f71acc35a84fa9a5f01b402980ab0e0e1f5c3a087050fd21c8c38187e70eb21bbc04b8cf31a1234bc02f85c90006001431d81a10526190c1f4835299ff34ac3068c0c97c340245ad48ab8c8a30523eecee71a310c8e3ee8ee706451f762638d0e85bf02ac16f87048efb164c2b747738a42014c2978c9d1a2203dc0b481408b97344c6aa8ec707a2172c69f465b80e601e425845e39e8a02821b1d00716b6157c1e885751a21079e0f281e71a61002e15980011eb6002a008c8ab0155002e008800b1a5a0d8c25b83f508310d8e008800b1a5a01b4000805306c634c481784c903ba0fd42b882d30a4202ac3838f4b0fae328438b904886c700440058d2d01d6025c036800100a6079c1b183f505a6028405587050fd21e5c7638d2b0bc603041938cfe8bc701dc78488ac87eb0cb43b943638022002c191c4c71a59002e0088097000219fc33a81e5001612dc191856f07ea15cc7638f4b07623ca414783631e6e109e1ce8b1086c701646a58ff11aa23a8438a87dd19be1f9c8254323864640d43be8d54864712dc196863f1d8e19546a384bf1a75002e0f2809700da0004029800b07ea0b4c05587070fae1c5c7f0800b0022134c0f2806d00a6000404b83f505a602ac38187e70e5e15bc2b985710a42156402c867f0cea3dbc7f78ea11e960ec464b879b051e0872005c1e500da014c008836300160b4c05587090f8a1ea438287e90f2e1c0c3f386ef012e178c7738ec703ca01b400084270cb63f2c1938322884f351c68980eb084d196e03681e50016025c000867b0cea158c45a855f0a4215cc5f080c1064e343c6a484750cb5352604b806d04652f860c886b701d603740738eeb19ae0754379c1b10de5178e0f2806d00a602ac38287e90f2e1d2439180970bc60ac4782400b80020cb431f865506ce33f46878321048e002a1b1c1e50022025c0368053017202fc26a82d301561c0c3f386f90dde1cdc2638b5b07a2343c77582fd05d20b940168ceb0032008c12082eb052e09ac03f815d070a04640d68135191d0ac61588494802300441b184bd097240e4782436386c60044036800100a6134c2b890390a420b4c81e43638022025c0008363097a12e41fa8f0486c7079400884d9012e01b400080530d660d8c2b8856f0a420fd416980ab0e0a1c1c3f487d70e461d243cb87171fe23f847638f4b1ede3d9c2c98fc701ce109e03b832701810fd61968ec71fbe0fd41cdc3d110f50d8e269801084673ebc24a4011812e01b4029839b123a08cc6988cf703ce3b1c695836305a602ac38187050fce1fa43778797092a109c0088faf08ea3c021b1c32d06c618fa48ec4bb1a9108ce0f2839b012e01b4000805317c20b4c05587090f8a1ea41198d0116b622d42af83d10af233cc665832701ce0302119cec700da079402980ab012e24747918ee70e0a1fa43cb809700da08ca791c47500da0794029842700223c06004846c923b025c48e8ee71d8e1c143f4879703ca025c03685e31e9e0c9c24a832297c30cb431f86411d8e19442e48be11a06079404b806d00a60c8405587050fd21e5c24a8d409a5f014c05587030fce1bbc02f8005085d2f865f08d0286cf01dc172836701812f8600881e500da014c190842e8737025c0368053017202fc25b8be11a62079c76384d51a560b4c05080ab0e061c143f387e90df21e5c24a8007073633fe7a18d0887373aa4172839b18e12f8625b809700da014c0f284d505a602ac38287e90f2e3b1c5f08ee70467136435a849504663f2a5f0c053012e135425b806d03ca0b4c05587090f8a1ea467f8be108fa11d438387d70e82109c0088d2f0a4211bc2e482949a5f079425b85631a9933fe0f284b71a02157c2ba8cfe97c3136404b86b30d6a24745f08c111796118c6058625182a181c32f4be18e0a) (ReplayFast.packedGroup 6 0x335c63a8f5f197d0926017819982c2016a061c0dd01ce0762054c4cb07e9026600380011972342403a8098814f0cb400084d50c8218fc2ea83671a29026e0038001197a343404ccf870355025e0f481ed19523c6c6614007800e033406780970132333c04a83391e6102667e98097800e033c04b80a70fba029c0008097000e033c06280d10132026c06680c3015231c40508073094234ac30684c701820d541ad835914ca30345cc84110f161e343e88e82828f1f443c6878b082502a604b8ee7014f025c00380cf018a034404d80a701523a8c68d8d25090a0cd45e540a9800e033c053809901a2025c062809b16e601cc683832f0cf619d42f38485179612a4690847b1a35029e15b8007018a02646698001012e030c33d8675014e304445a80c106b630543128c0b058e179a053c097000e033c06280d1098e026e68f8d2d1dce3baa04cc00701a2033c06180970002029c26583f5028e2dcc68c807307a2030419b8cf50132126456c901f078e24d40a980fd1a4205bc64440998002029c26583f5000e034406781471a320f4404b80c316e601cc060833719ea03346678099013601b4029867f0cea0e641d881990772060c2f18744814f001c06880c5019e030c0008d1f18ea0cb4039800b89aa0302003c00b000e02541d78007812e0d8c7738006801f102459a4007800e106400384b71a8a172c1b18007014e02a425b800f0002014c02c86ff1fca33dc6988571205e3a84297852119421e6c07b8aa50e2a1c643f387c50dde1d0c02d86dd0066172412446ff969e0d8a2f1c7ad046a1ca40d6819e8baf0bbc51e45cb86c6001c25b800f0016025c000867f0cea34b427d83d119fa3b1c69d84bf1fde3e641ce83b115b112661478b9e86c7001c00580970d6e1acc1b190350756126424d84c1208a3a8421285ed1d8e3b84695449b8d6e1acc0508d551d4210947708cde8933001c0078d4b09823b1c69d43ab9f02349a1b1c007001600041918d091f96123c25f8fa71a250c8e25b8f78828f347c68383330eb9001e0058007012a0ebc003c147001e002c04b806d00a61bfc0039007013e02ac38287e90f2e0d8c1918ee70bc50c8e1b1800f0dfe01b402981470016001c803809f01561c243e287a90e0e1f5c38b80971a12343c19183ab1a2a12142ed84708757025c29087730ac6172a1b1c00f0dfe01b402981470016001c803809f01561c143f487490e460cdc1b183ab1a5a132c32085d71a650eae19b800f0016025c036800107a221ec0d0819f001a03cc0d682db05d60bbc17683ab0996190406085d701be31e21d5cc8f18ea33ac27d804d0166024a1b1c337200e343c2658faa800f003c37f809700da014c1b182d301561c1438387e90fae1e5c3a08007169e34b467b80a11d8e34ac36e849b0b9210a4124cea31a51001e00786ff00da014c1b182d301561c143f48797012e001c6968cf71d8e34ac1248ea31a5210a424a424981561c143f487970b9223442174007801e1bfc036805306c60b4c055870b0f5a1f1c38487c50f521c1c3eb87170016025c00086b30d6a001c6828cf31fc233f42638d010eba158c2af80b10a4215cc1d54007801e1bfc036805306c60b4c0a3800b012e1acc35a849919ce01dc1248be1017e17240038c110c4a305478a86610c0e0bac236802705cd001e036805301561c0c3f386ef1e0a001c751805f1a7211ec6a84ce786c6051c007800b012e000435b86b306760c8c45a80c101d210947708ccc89331acc35a8d0f0cca352c24c8be180ee02ac38187e70eb20044217839904820a3c17382eb0695092603b8249028d22ae17382eb1e290926174824905c90d8e00786ff001601b426a8363204a22ac5a78cf7048e3fb431d864f1a652d3e04b8ee69157003c37f806d00a6002c1b1902501561c1c3eb87410e061f9c3ac84d5028e025c67e8d2d048e06647f683990c760a3c5a7436389aa002c00083631ef234221b1c363001e1bfc26a814700160c5c7808fcb19e622ac3278d14915701b402980ab0e0a1fa43cb84d5012e18ec4688fec8dff07940ee902f03cd0d8e0a3800f19fa343c696832100ee0ccc17482e503ca092612082eb0491051e0058147012a0ebc0a3c00f0016347c04b806d00a634640f283631a4e0c9405587050e0e1c2438587e90fae1f143d687230e921e5c38b87a90f8e3dfc0a390071eae341a0a3c4c71a32349c19281e5012e000435986b519ea051c69187dd0ac6341c290855f0eba15cc05883ab8756190c3308635090a1bfa1d5cc11098e19ec33a8c1509fe189424285e718150d8e005800f1a3e132c1b183370c7e193c6924363801e002c68f84cb1a32079404b806d0002014c7c480ab0e0a1fa439187490f2e3dfc7bc82b11a0d003e0058097000219fc33a84d9001e12dc25e84b9123a3c1444190411d8e3d2c6958cfb1f4e0ec4651823387a20e7456c400f8016003c04a84d900161acc35a800f0cca025c11988ab001e0d8c8038cef00da014c04b84d900161acc35a8665046633fc0f280ab0e0a1fa43cb87490e462f821b1c36300020eac007823309b2002c35986b50cca025c455800f05a601b402980ab0e061f9c3778f05000e017c23e8d50800f01b402980ab0e0a1fa43cb8097000e12521b1c23309b2002c35986b5001e199404b8ce7200e33bc67f81e506c5))) (q (q (ReplayFast.packedGroup 6 0x3d7c0408c7080b702640178d19000e0abc65c8075000206ac07f8c8b02c2029c7d286ef0fce1c54381831500e203bc02980ab028212dc25f85210ae234c2017cec7000e046c04d805b200e0fd478d83670136016c80383f500ea00040d580ff0132029c78d800702360274261805300b21adc35980971e0a328c6468d0d005e05840378f19015612dc44190351a7634fc75084250bda10240c7894c812f026c02d900707ea01d400081ab01fe02640538f1b000e046c04e84c300a6016435b86b300e2051404b80ab097e130424884b9192635546a581611d42109466f818f081224fa04bc0070236401c0a280530e061f9c37780970c1a092464340978e061f9c37780530492324a02dc09b0132001c00086b505a6016c78d819903d2078404b8c971d423d7c25841998132026c169805b00ea00040d580ff014e3c6c197809b05a6026402d800702360adc0cc83ab097e130424884b90936352a0ccc49700e201d400081ab01fe03bc0538f1b00a602ac38187070fce1f5c377871708220d641ad903f19360664642435b80e2014c05587070fae1d0438187e70eb21be4175800702360d3c312842f05320014121839d010632641808c6286b3014c64f8c8906b633d215bc075000206ac07f80ef1e361214271405b800e000466383f5196e32f465980710982016c0b7c1e9012e3d2c64a405b819e01dc003811b00a602ac38187070e121f9c3eb87c50dde1d043d4805b192a0e7400882930c4a0904455405b819e001c02d80fd18fe3e940b78cc080b701dc0038053056e0a5c02d8cb1005600cc1258029086232ea15bc00700023d2c661805302ba054c0aa83990a420a4c2b08cc1000a150402f414586c632b204ecd1d1a0e1834693409b89aa351426a8099000e00041cf80751e363c2c0d581ad01fe0d64199809b013a07a40f681e1012e327c63e8c9d192e00bc7af8ea1194e318c7f78ff505de11f4800409b813213541cf80751e36000478580a7035603fc1ac833301de3e2402982b70ae214840a28cf31936321467d806f02c2050438a87190fce1f143778709013602aa0a2c4d500020adc2b78099073e01d40d580250d661ad40a2863b08da13e43038668828b135400082b70ae2148404c839f00ea3c6c78580a7035603fc1ac833301de3e2402985c9028a1b7403782470e8a3fb43d686f70e36026c6518419873a052204dc67f0cea0ec404c800702361adc35984b90922026c24c8ea108490ade04c84d5073e01d478d80011e16029c0d580ff06b20ccc7c48053056e33cc81f8c9b190a340403781611fa23c4215bc09909aa0e7c03a8f1b00023c2c05381ab01fe0d6419980251f12051424e8419056d127633a867d09b51066123806f00a617247f686dd097e1d146548c910f5a0e740b08f7286b3000435986b50c8218fc060900d0d6e0d620a2cc87028a32721cfcf89000e000465b8cbd1966033c1cf85710a5e325466081e91f410e7e00380011ef232d4123811b00e232dc0678053012e330c7f18fed0c76190c78a82d70a922d6a1acc0e901be0762197ccfb056f328c6468145873a058443840a7800203340678f7d16e5027e812809f1a0d026e15b8cfd194a323c0b08fa48133001c08d80a70136028404c860d1fb5026604d8099064e342204dc0a700021ad404d8145200e0ca4197839f07ea136403c849d1a6a408a0a2cec7014e0b4c04d800702360004029867f0cea106403a8f1b1e1606ac19783b1035a03bc07f832706b215c429084e30b96183467d8ca3191a0e740178161028a1c543f3870f0239172e78d8d0d193a07a424244e380a632b468b8d0503d20e74796841086b30c9c03a8001035603fc0778f1b000e046c029809706b212147e58cfb19463234123839d02c22b8c09f82d70e3228e43e283570e862cb4312829a890b01d400081ab01fe03bc78d80070236014c03884c10c1a33cc6438c9d02c20e7409f87190f8a1c2405580cd018a33347af8c6c86b3001c04b8075000206ac07f80ef1e36014c68b8d55082201bc81a87190f8a1c241ac80aa883300041fa8077064e0b941af80c086b303340628358865f1adc19743f5800e1bd204dc2b301350e7e003811b000232fc663839f1fad026e00383f50832025c05f80b9014e000416984851e3606ac01180ef01fe0ba4763809b098e0ada242c4c7197d106605f80b9000e046c00084c91e42133c65f8d3b0356183401182e91a1d0fd6159800709a6025c05382d301a202fc05c800107ea3c6c0d5802301de03fc1748ec7013712dc003811b00a6026c03780ab0e0e1f5c38b84110c1a33ec651835b191910460298cad19260d6c682409b896e02fc05c805300b2026c6798c9d00e20e740558f6b1f850fd606884b7017e02e4003811b00a6331c7638fd7197a0bf475482e500e232c463282eb015600c47c8808286cf07a46568ca306c7183464e435b873a3f021acccdf1ebe31ea19ac6b50cb5030e1908cf2814f0cb400380010d6e029c65c80751e1606ac07f84d50185029e054832d000e000435b84d5014e32fc197c0751e1606ac07f80c381860302053c0a90d6a3b1c81880a9056e1354763832d0c7e1944053831d00de001c00080532016030404b891d01ce02ac38187e70f3a3504328864301520adc31184e31aa615e481942b7800e000406680c501a2) (ReplayFast.packedGroup 6 0x1d2416d82eb1f1a3d640d68c91033703cc0cd41db8d6e1ad41858c6f18ee153c51e819f85823ea20c0c01100ba3e2435b86b3084a025c015817d81b2015c0f2806d028a0f4412381810e0a1fa4391874905b60bac7c6817d035a067c0cd80f71e7106060c08d1f19ae351c0699020830312e405580d701aa333a0bec0d90d6a3e340be84830959051635985911a0e33346898d0f0812153c2bc8b9280bb3e240f2806d0002313c62c8c5118a6015c06b84b907a2091c05587050fd21c8c3a482db05d60bbc1768c43189a01cc024805d1eb2036c622809301e606b40cd405d87a21acc0f3802b89ae1df2008c67f0cea19f401580b50176076c0088cb9197a32cc03880570642017437a8cc705fa3aa417284c11962319417580370106031c1a88caf0ab207c41d88c95198214c41ce8523160d0176659832100ae32f403881db017a02ec05a80a90c8232fc2e484b9028a3aa41748c65048201720a2ccbd015232fc25c80bb017a19042e48cb3000231240ed80af016a19fc33d867d043e032c06a8c65195e01040a281f10301087e19080571139004600883768303087c0e48067057e043c230825b0051051605e80bb0c7e02a419a405d819610ba008c24900220b4c01580bb016a19ec33a818103ea017417e8ea905d2009c0a2832f00da00046278c61189631346218057098200dc1acc0c71f25051602e8ea9012d017633f867500ba0ec40088144859306c44db4145828a0b2468a83d11eba355a0c0c67f0cea01741d88011005602ec05a867b0406060475482e9004e025c157832f8592179c74f42af8002313c6238ea7084d06060c083d1055e0d620c0ccf3193a0e740c0405d802200ac05780bb016a07c40ff805d056e121c0be835b00320104174832e86b702f4057867b0cea019c0a582c90bce11c2197c32f07a23b9c2a78f3519b631dc30681b113b10d6656f8ad90c1a3cd2197cc6d199a1bcc68942b780021adc7538c5d18963b9c6288ea903aa1bcc621405d805607fc0f882c50d6616440008ea718ba31640f58c4a802300ac02e80111a810ac61ce877e802300ac05e80bb0c7e02d41fb867f0cea0ac41d8802b017602f432085c90c7e02a403681db01320adc0fa809700220f441978c9b19fa332c02a80f70972035405587050fd21c8c0cd81ad066b0d84670432f83ea0004197839d058a311a197c24700ae02ec05e86410b9202a40ed80af0d6a2b7c56c829b095a12443a287410862012c3d687d70e161d2c05582db01420bac2418ce100ce3b7c235401183ea01b40ed8d0f199a33cc64e84b901aa015c1ce8010856f19fc33a82b1076202a401580bd00021ad433e8203012e0adc24c8ea7095a120c218853108d50ade05e80bb0c7e02a4110836519c10ac601580bd017618fc05a83f7005607fc05481f105620f4416281e685631acc2c88d0f199a3c1c68981eb8af2300a0f3c6b30b2200047538c5d18b2312c2bc8b5082df00047538ee718a105160008c5107a20ac2015c02b00ee0c9c754809701d6026e26380c0812f1ad42584083a026020a015c02b012e05bc65c409783ca078c0f38f4b194100ae7b18001012e026c37a81eb005e19fc33a83b107a200ac67d8ca3073a2b8a015c3d10cfe19d41d880990562038c015854d16ae0514306839d1a090abe157807d8a9e3ce41ce8d0080570f44430886315b22b7c248854f028a183424980f71a0a355426982470ae214847b781490e321c5c3e287d70db61d34392801305b6066c015807d05d606b40498c7a856300046278c47205631820f5c09b0dea19fc33a8097076202640008c511a1233cc64e805701ee0e740c084d30ae214840a487190f8a1d0c15f8ce304860a4a0c0cf071621026e000832d01520604054832d012e1ad40f584d5206e02a419686b50466038c04d42af883e1262119c67f0cea0ec40008c4f188e3154753823283d702a419680010d6a314407184d5013740c406040978136025c37a82c50187000462a8c5718c20f443068b571e963a9a04bc09b00020cb406180e7012e03047a582c518920004753839b18a9025e000809709ae000412481eb058a3172124c001058a315a0f5c09b058a153c0008ee718a906663cb87490e46153c00082b118a9030e054832d0002030c0c0cc4901c6135419a80c0818702a4196809b01323d8c26a86411e9617240618d011a7e336c6a38057048e12e406a842e818702a43598f4b0b220cb400080c31d4e3c4c2a780e307a234ec66a8b5f0181030e05486b31e961644196800101860f4462a8d2d19a2038c2bc88a90181030e054832d000221ec5a880c101c6316c2ba8c58814f153c5ad40a18002312c06a8c58813f1c243e287a9013e3d2c689409f800231440c08d0d1a2e130465a854f0abe158c4b985371a21026e00082c518a1026604c831d063633da04cc0c31a11025e1628c48805f31541648d32801b0b6c0068247034233ec2a78d00800f135c27d4001800e0004017809480b71f14389402f875e0002003cfd3000300bc7ed8007005e0abc65c8075000206ac07f8c8b02c202640538fe9023601c402d8cf7200e342404f860d0142025c82181eb03be34c466884d71d4213ea04bc4b71a89016e0388007005e0abc65c8075000206ac07f8c8b02c23c2c0d68099014e3fa47d286f10fd21bec02d81df19a2)) (q (ReplayFast.packedGroup 6 0x15c20480d31e2e3b0419140618d66004435a800300ee0ccc17282e90482009c00c82eb1f12018405780bd0c8218fc2e4864300fa07fc0a181450be619a42438e9d00ce14840ae8d0303ca015c14a87450e7a1eb43f3871b0eb20d34204840b192d05160008c4f18963c7c02b84091d81050e2e48241004e00647c481e500021acc35a8c5319ea327c80f85f300ae03dc14d86690e8a121c74e87ad00ce148438d815d028501f605786b30d6e109401380191f12079403686b50406051403e85f30cd2121c74e814b00cd01f60008c5d097e01f20a2c02700021acc35a8c531a4617cc2a786690932054474e40618d6a1adc03b833305ca0ba4125830f05d63e240f2806d00020c8c03084d70182036403e8c5280c33e240f2806d00c201f406c800a80fb00046278c4b1e3e015c2048f1680c300043598c53199e348c06c854f0182132c2c881eb1a3d000e008867f0cea000c0308cfb1a1a01f40f883b10562328a03ecd0d048e015c68e8cd50812034c7604061800602f405d863f0c8202bc008867f0cea1acc35a867d00c207c40fa83b1012e05141e88233008217cc33484870be214c40338225044e12642a7807d1a9a2b8473d8ad6828b07d40f885c91f1233cc6898c9d00ae153c1ce828f07f20a6204bc011028a076c11b8096828b1adc35a830b0cfe19d41d8800118a2341c6798d13193a153c1ce819f145d018600180bd017618fc32186410b9202bc0088f8903ca01b435b867f0cea1acc35a8425028a07fc1d8849900c206041e88199008217cc334848700ce05740cd821f19963e7464d84090552015459c876109223c9a10fc3d103ca01b402b82470dba1d143a087ad0fae1c2c3a582e105b6124417580ab1f1a034c0d6901d192d066e7c481e519ea327c80f80570dba3a247ff41998002313c6298c4b188e10241ce8ad4830307fc0c040618d661adc00884250cfe19d400180bd0176190431f814503fe0ec424c85c91f12079403686b5061607540c083d10332066c665806118d5066e02b86dd048e015c3a287410f5a1f5c385874b05c20b6c24882ef1e5e02aa0ccc67f0cea0ec467a8ccf203e0b2463741819f12341c6798ccd193a015c20480d3073a34da0a2c6b30d6e004421286b5001e00341e885f30cd201ec7c1802b9a02153c0c0400d8d661adc008842519e601ec0a240038022000435b86b50006315c68683d1001200ac00684d70ade3a8410f400d8002315c02083d119f6015c68e8f8903ca01b469f800d0fd21c140cc83511a75066606b84bb015500360008c5701c201b43918749001a0bac7c68f59035a066c646402b9a1a347435b86b5061631cc1778a46801334341e88d1d0d6e1acc2128cd508122cf2001c0110056002475080e9000608dc0ed819900820b621adc04106a303a416cc18d05b1066675080111f1207940368001189e08cc7538c5d00ae091c25f819903061fa439f877b06a23e7c24c435187a2079403680010cf61ad420383f30732054c011801701de068439387c50e9a0b6c17582ed189a12a416183c10b7e0a320edc3d100223e240f2806d0d6e1ad4185835103b60bbc0648a3d105629042a784911a0202ac123874e86a3000475385d7188508de1e880e91d42000435b86b50cfa314c691854f031a0b041838ce5147a0bc463780411dea019a001c0e91d423e240f2800118a2341c6798d1300ae12fc2a7818d0c660004628818d1d42344c074806d18da032405587030e0a1c243f387e90f8a1be439187a9000608dc2b9855d1a2214842918c9d02aa009474e4003819201b40d6819d0582000c7d4807e801300ac26580111f12079403680010d6e1acc2128009189e33cc67a8ccb01ca0f4420480d310e62ce459a84910a9e02ac68087030ade1f9c2b984ed0e5e086c10e81af036205746428c6b008e019a004c6b30d6e0044212802b09963e240f2806d00ae01ec2b7835107a2091c1b3835b0012132c279863b0baa33721cfcf6f1e96325a004c057099610240698b39092213cc004863a87373dbc7a58c4686cf0044015807b09960d9c2b7437789da019a1b3c4cb09e6225431d43639ede3d2c64f4351899615bc2b986b30d6e10947c48d07199a1024069835b06a22ce42488f7a86b719fc33a833509310d460f2806d0cfe19d40cb821b0e6a1f1438480ab09221e0c19acf4b07610cbe0f2806d1a0e31b466681b10192102415fc21b13d2278439a84911fed01ee02b86b30d6e00442128f8903ca01b4007805d00f60f447c181810a9e336c20480d31672124405587050fd21c8c3a4800d05da0b0467641818d661adc2128b3508123ec203dc07b0d661adc21284d91a0e33344238ee080bb1adc35a830b03aa01741e881810492153c66d806118ed092659a8a3d08120bbc6334181999e31bc69181b10a9e274202ecd0718da333468981b10812153c4f0400f800231446298c4b1d4e0f44007402b80221adc35a805d030200ac12484d70ade025c10fc21f057d092667980a787a2029c680402b830233cc1e8801119ea1adc35984251996102459a854f005634020c0c01100ba06040f384d70ade025c12482be85a712e436c42bf8082038435a8f8d045612b4241806684931adc35a821f85820c1a0f3c0571f12079404b8fb507a2091c0538d47097203840368d2301ae02ac38287e90e46) (q (ReplayFast.packedGroup 6 0x3312004c0450915000e00180011e8d000e0368011000207947c48003001200340fa8ea10016315c67d8d1d1a8634ec02b84bd01ae191405587030fce1d643ce8019031a038411a823d1f1615cc0a140199f923472005c0110006002400681f51d42006404d809709821acc35a86651f12079403680010016313c7ce8cfd01c206343228235047a3e2c2b9806708ea13943cf87810e1a2374169400b80da07940088f89000600240068ea10d661ad4332801903ea026c260800b012e01f435b867f0cea029c070818d05820b2c11a83470d62030c0e48397066a0f32061c6b70d6a01ec18780bf150215c41a185211ede030a053cea1000219fc33a8c590c8a029c1d88c47073a2cb2053c1f51e9501f605382cb068e2eea005c01100060024006800b1d421acc35a866501360184165834700f9050e033847509c9006635986b51d4219940fa8f8903ca01b420380190982025c05382cb068e050c7ce8cfd06a61d843d6870b02fa0b4a0a1c2cb03ea0ee4596839d01873d2c65540a78002313c4cc8c5900ae027e0558645151d025e0008f8480fb153460a40618002314462c83d10c1a3bc200cc4071d4207d40008c611a4e34146a580e1058212e406b8cf1012e01f463d82eb05da3e3468b8231028a15ba006c0010186029c0048003002200040a1800d0032018462e82cb1aa501862608f8903ca19fc33d86750d661ad42a78499076207c40c1809f00da000403080db046a08f40d681c90ae631142af80f30f5e06743c0872a80c322c403d8fbf016202ac11e87090ae61f143d4855e80330044004800d02de00646808d1303ce0d6c0ed40198012029c33f86750a9e3b9c24c8cf300c207c41d8400d803200320a1cf8903ca01b4000867f0cea31846828d5501c2015c81a854f093206341608399076233c40f88eb1048608f40d682930ae61d143d687290f5606742ae80ef0a420552053c001014e030e62b82cb1a81029e00880090006029a04fc2cb0cc2179c04f40a7813619ec33a86b30d6a029c16586610bce027c6a940a787720abc0c181f10cfa236204fc54f182a30443128c0a8137000463082cb1aad025e67880c905e601f200cc0770002314c070818d0582025c00c80411fe60b9a04bc00118a6122403340618022000c004800d00c2130419d867f0cea025c03980db013e0ec4157809b03cd027e00484c1012e036c039800300220cec060809f01860d6c0f3409f8002314426381e6812f015c0088009001a000c7c481e500da025c0ed8c6d0192027c055406180021adc35a8c611a2e406c6aa82c10a9e0c1c678805d85da28f2006c00118a633d4683823703cd002600180111f121adc33f86750d661094004800d19f6347466a80570812034c0308d3f03fe0ec4651839d15e900360048011001a07fc02e407d9a0a015c78b405d8cfe19d41d886b30d6e10940a5400d8d661adc0088425000600040538c5319ea333c1d58d2300ae0172004c6b30d6e004421280031f1207940368001001a315c67d8d1d1a86335402b840901a600240308d3f00fa050c2b7859302921cd43e287090ebe02ac31482a8828712dc0c0407d99aa1adc63981d5036227ba030ccd503ca01b481a80ab173e2cf438181970fce1cbc10d85771a79003635986b700221094001800d00fa029c0a1806100023eca0a5c54d093101867c481e500da0004359840901a6052c6828c4f1e6e01842b7859302921cd43e28709015605f602a8f4b1935018668286b30d6a1324332806119f9052e069840903ca01b435980570296130405587030fce1cbc0be81810ade05242c9418180ae01dc05f82e505d63c5a0bec1e500da034c02b84c1081200040be85710a420e6a0bec077000202fc26482e505d61b820a5c05701a610240f2806d00021acc63081450ade15c4290859302921ccc3eb87171fd603dc20c41498ae60364020821d02ba0dda0a2c05700ee02fc79082e505d63c3a0a1c5591f121adc0ea807b017e15bc2b885730a42050c6658cdf0bda319c064839e82870794036840901a6050c63581b1101a0afa0a1c1e500da015c15f81b118f613047b78f9718c5029e35986b7002210940538fb10d661adc212854d1dc1029e0008c4b1d4e3b8203ec6b30d6e10947c481e50002314c67a8ccf0756015c02e8d2300fa134c2b88521014e3d2c64f901f01ee3c340a440a780ee090412182e70602339204ec057052901f663780c700f602fc2b8852106c501ee03b86b70d6a3d44172405d9f120794036867f0cea153c24c8b9f076206144b982150426157c055883d0f51003635986b700221094001833b00160034015805d00e6036426980c080c319145dd405d8022000c35986b7084a002c0ea805d07a21ad4185854d049101767c48cf3199a31b402b840903620cbc2a889e0805700046308c51189618341e89014801b004400186b30d6e1094005800d001e0f4402e807b0055017602e800f1f1205f4053400b813a402409b400380161ad4008800300ee0ccc17480610482009c7c4867f0cea1acc33e80bd03e207d4320863f0762172403e85f30cd214c474e407d83ea07c40008c4f1d4e311c02b828f052a0e741fc400b8d6a1adc008800300ee0ccc17282e904960c3c03080db00150186001833300ee0ba412082e505d600447c481e500da018467d8d1d19aa) (ReplayFast.packedGroup 6 0x3ee4813435b8c4212ca172c0b3016218fa03fc07f05ca0862085c10b027d00167cd8c0900090ac6176824505610d4e04881d486a317742f08686869b16b43434347887a10ec34343358846107435f432f8a16145a0f9c1f308010ca6269847286471204236431b82fe04d2184c32d06d2186432986be80231d2c7b68010860b197432b86be8603165c2dc42fd8c321afa171c20105c50ba62858ef485cf03f40ad42e59f361cc2171c3391d5d0b86003819c85bb0dbc1e942db898e11aa16cc3870eca1e1420642d3816202bc200405b80b60612164c24d05190afe0cd8762856f131c239408589da02120fec1fd1e750ad618486bd06090ac61898fad04810abe0e68092800b01fc0028240855310dc21a868685371bc47cd80808533015c21742958d1e3f62149ceb90a610a3e0378ffc84970c6c7b4405f80a6017a124c0570525090603782dc833b01b40ce41a180da068203fc06b00fd050602a8140846f01c424a408180d60202119c7df0f65089e3f58750844b1fac39641838fae060a0bec7e702f9087e3c6878a843b1e343b6421b8f1a1d5a10bc7cf0f81080e3e787ba83ff1f3c3da419b8fda066a0f5c7810f91079e3c087ae83b71e043cf41ab8f021e520d4c7ad0f8d06963d6873a831b1f140c641818fd206020cfc7e90e71066e3e9867283331e942ab418d8f421422009c6e30025061636d801283071b5c00941818da6004a0bec6cf002505ee7ee8f5282df01dc766414b80ee0ba20a4c07705c5051603b82e4828701dc173409380e6024a09fc075034904de03a81a881df1a5c2f840c388723ada055c00118b502a60008c52814f000462840a58002310a050c00118a9026e30e86be813307c40bd8f3a812f1f3c3aa40858d8e19a2041c4210d7e18741e0828c80f71b2c75e406187be1884183405d8d8600be34c86b080573dc43a440198d960f6c745401183ca015c1ce8ffe801f07d42b8400d89de12b2003c7e70e41000e00380031e3600040068c571a56347465182b905823e2402a8cfb19d20e7412182930e8a1eb4380800f03de3d7c7858c73035a01ac06482f3006e01fa007c003000e00340008c57057233ec1608ce9048634ac7c48f1b194601541ce82930e7a1f9c3ac867f0cea0ec468e819102361adc359842519aa034c2048ad506960b5c17584971a1900360c8811b1e3601d435b867f0cea1ad401782b905960b041d8800f001a07bc7af818d1e160c3c0d681c1092e0e5c04c8cab00223ea400c840704623ccc03881e900563c5c25b84bf092215bc680839d145d00ae0648c78803319d435986b10799004604c800f00e233d46448c6f19ca341c80f803b05e2090c14987450f5a1c04042400d9a661acc35b84251e36003c33f8675076200bc038819102363e2424c8491092601740f48083017602bc0068ccf199633241ce842d20761d143d6870b0dbe02ac06486fd01e20062006c1e91f123c6c007800d1fce00ac069840901563c5c38182eb0fce125c7c6872f035a0182006c01100f600342048fa91e2d00366378ce51a0e0bc400640839e36003c7c4805d00ea06ac07780ff0106332c6648c81073a090c01d8293002633643a2408380ea06ac07f8f0b035a07a47c48f1b001e00ac069840901563c5c38182eb0fce125c3978061842e057c64182ed190d00ae0078cf51912339480f82431e1a00aa02ecf1b192e327c64c81e101a6102478b82eb05da125c64e402f80e2064408d8f1b00021adc3598c5518a6311c02e831700aa07a42128f1f189600bc204849705d63c5c2488ee080bb01c40f78f0b038206b47af8f1b0002314c6238fbf1886311418b805503d200d402e807f0df61fa438282d30156316425f8ea118b9017600082eb05de125c628402f80e23c6c0008c531e3e311c625805503d210240178c4501e2057c02e81fb18ba12fc05587030e0e1f9c3eb872f0e2e087409f81410732156c24c405d80023c6c623805500e23c2c0d682170e661cd43eb87c50e2e1c240a080ab0a4212dc25f857118b900be0008c5118a61adc35a8fe701fe310c18587b905de292c0fd854918b900ae078815f027d001e1598006803300ec00940078006001c0f78f0b038219f428c4007800200bc00182c5000d003e02a80571935001e0c8811b1e3601d40008c4f18ae312c6238057064201c40f0839d000e3184260860d18a2125c17e8ea905d6313462180c7001b00dc041400780e2015c000832d0152316405084b901561c1c3eb8741000e0a6c120824705d23142003c32d0002172431e865118bd000e0008003000e0ae46244007800600040078003057200ac1e88019001a000c803800100c2001c7b2800118a61adc35a8c4d060e0172003c0011d4e1e9c00340618002314c62b86b30d6a31840b78ea10cca0182015c003200e3c7200cc2b3000500360068f950005003e15c8c54801b1acc35b800d084a000c803800f1a3a335468684090149004606980c718dd003e001800d0d661adc21282b9200e0004629800f00560cdc26b84fb0c7e193c62f400d8006000400c8003000200440068003056a401c0008c6118a218341e88136801b000c194800d09ae18fc32882b500fb000462f400d800600040068019856a3152006c00300020034008c2b518ad003600182b5056d002e03b8e928007000c0008c490596)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18d435546f3831210b2377c621012212d214cc24305311bae16386648dc71d941c346e18b2e16ca0bfc17f0d551b7e13285ba85b30db416c42bf857e0e1a36ec48509311b6e67c834e89370f8c24d4299862a0a6236cc1e303ca3b9236bcee3081d0366340868504b5010602080d900cd1b4e00d8021004e146e742851a846f08dc22287930f31199e26a846c8cc7198c35c86668d9f117c02685c48d2b0854339c3f30d5519761f181d503b203fc3dc4657891e183a329c6c70ca313cc2c946358fb61ec42d946338a161a7c34342b7856e1232314c5990b65184e34f85308717184c0ff85b50cd619bc3538ef70715184e3b487e1071619b4353443d887a0e222fdc37d024a0e5a2f8c6250b3a183a2f6c3e30c42024418545ad8b3216d4242c4850f6d106e03980770c3e0a1c186441784f20ad20dac2810b8105fe3ed8765034d020e0bf8083082e16b44148833083606d42a88834883720cc1e08825078e1fcc03a8805083604640cb8db7027610b441845e18c3219422ebc5b50b9707fc3b4441787921784431868f082e149e3ed86a6882f020c41683c90bc2218c20b880b0eca0f1c1e087f71096107e1b681190711106e00e8015078e0f0409a4417836a17b443e825d082e04441ca884b06da0e2c10e87e51d320f1c3fb441787b6058e039807503ad020e1e485e102fe020c0b18862836b0f7403980750c65058e3478079003a005403b83c707821fdc425836d02c604d4405811907121d8c769887b085a21dc29e813b0a06149c6dd8dbf0a9e19720b1c84b06da1fdc039807507ba14bc118887d1d321f6c3b286130711020e1e485e10c8a05fc0b183dd0a5e08c404188690aa2219a041c3c707820f74297841f082e08c40da807300ee020c2e5841b0bae0bcc6c5839d1b41175e6f8839d1c89106e15d841a8b9701cc03b8e4d05e6369a20dcdab05e6393a1e8c4c10c6a06a42754083878e0f041ee852f083e105c11881b500ee020c31482bb1c81020e1758015003e0f74041852e836b01cc16b841b07a2195c0da441b85ae194c0dac86d10ae200445b83cf1dee3a620b1c3c1078e0bac322817f002a007c0b1841f082e106c41081b50b96194c04185fa8b97007400a813500e6065c1e885f11b0e0bbc6ec41b58836105c20f801d002a04d4175807300ee007c0da88490fea04646c28dd305e6020c6e741b5803a005409a807300ee01d42e58197036a17c46c282f30bad17c63fd8119109d175e2f88dd51b9e0e741568dd08b9736546ee8e171c320e741798e13055a383a0b6c767079d058e1e383c102fe172c0b182d71035058e3f8801d002a04d403b81631b9636ec0b38dd682c71fc403b816d1bc2058c712416d82be05b46f945cb803a0f1c00a83c1026a05fc03980750bae0b5c2e5865d0ce636246c8815f1001172e1e383c1003a005409a85d705ae172a339c2ef05e206e470582bd1c0d197603980751b060bbc1788dc7057a370a0dac07300ee36940da8dd28caf0bc41768dac8ca701cc03a82f105da365a328c07900e613cc258464f8b3216d22ebc0770bae193c0d881b51b95193e2eb807300ee36140d78d9c8c8b02dc05a8079080a000a2e5c5cb103518ce11881d48c5338fc6f5839d1c79184e08881d68be317c430984171b79184e6db8d81036236e22f8cdbb07a236da2f1c6950e3d178644485e10bc620740cb88ae8bc70f7429782311172154445745e180e601d42f0881d07ba17c42f688410bc601cc03b80750bf6235416b8d9505e6385a2fdc07300ee01d46c98e0f05de38422f8c3c110b621bc1b9825d079e1d8c36883d90b5a210416b88d48bdb0f74039807700ea0ad42f1c41f03a917862f085e3035a01cc00e801500ee01d41e383c1100604d442d81191b06370c1788dc48bc706b4039801d002a01dc03a83c7057a0f04401813510b604646c18dc705de37122f0c84100e601dc2f0884107b601cc03b82bd0c420c2a2f0c35d0569158e1ef85628b5b18841ed807300ee16b22eec61b0615175e039807700ea365470481b91b89172e0cb88ac8b5b0d74185456384f20c320bfc0b5003a056c0bf842c8ac31a3c1d186a90dd61f922aec4ff096105fe00e80b502fe054a2abc07300ea08ac0ea454989da164a297c07300ea0752291c455065d095e12b82590d0d0c8e21883228a13090c13540e781ce07d406044fb8b7613be74786a689cb0e7c30844e38dce1f8226dc3f31d0d13262cb859d1641130e23e84791bf50a6e14d805e897f10c428b403d807a047225dc0770662030225bc6850a3107de2d4869d0d0d00ae189834b00563fe2082c1f7020a056a248c4cd092112763b38786893702440ec44998b2e16d224ac6810b7d0bf636082fc8927165430a4491887211b2245c6770a2d122633785b8890b08741c34483889e147a21ec66f0b6510ee2fd85be886f142c28d44358d8e1afa217c6c709f2164a216c50b0a31109e22c851e8847114428f441d8456163220cc4590b8904fe07f813e88231ddc3b381a688171a7c0a685308813019424643f787ee0e221fcc5a70b4a00a21fbc66d0d510fd6038806f0c2508be117859087e73cfc207422f845e088c06043d782620e5a17bc34505ed0f4e22c8516875f0dbc1ec43ab80e201bc1cd439f8e8e1efa1cdc5990c290dde19883d686cf01cc06d80c086c7) (ReplayFast.packedGroup 6 0x28c17780a6807300e404040ff83aa076403a8b5f01fe3f3402780030df310cc014416182c2373437c8d5e81e303c40a04b7386ca0c3a0b0c1611ac605ac6f2416182be05846b54b5f804e008c3dc8f41017a13d6813800288db02bc27a41a389a611b2087c1a303a607c40874ad795ae2a0a5a7cb7907d22cba571c69d156a1a1a570c3e916e920962188abc8aef20942bb4adf82121a1a56bcc3f05ae2de255ec37b06fa00a255ac37f070200a2552c5fb072e0dec0144a8f8d3e144c1c08686950f3a1401481230a3129ee04884b094cb0fa449e4a4b92e6156c4b44a3d8202040c3434a2f816602f411e4a0986de0db456d4087810e075214cc26505310d8e1b184b0857f1a3c15f4a018a023bba34dc69b0bcd16ee2dd838693db2bc44a3813b171926be3478b2c935b113c2768ef50a3e14344d686b9096a12b40e48eb30b1926b62c9858b03923acc2574999859e123c30a4403816202bc2014975886211ba307c5990c1d257621f863491071b0c44149538c4a173243ec6050d610bee43e82fa86c7133c1b1494f8d2e1b0c77e44f5816615c2273c4f509ce030248ec9750a7a2f9a46ec5350a86257a242c4850b69236634088d58a1a2012468c69b0d0e18f62d4863c801b1864227800c901710fc40547c38a7a25f238ac69b0ccd16e638a85b4857f099415f850104ca0db41c3876903fe1f0c2dc48b98a1a146245bc4490a3922c6138827f005122be30c84b48e2b07fc38a48ad85da184244ec89d0d551c06347870091571a9444ece8f0c9d0afe1b682be912b02340ec486d84ca21b2444c43f065d220e30486b08c231664308487d84361eda43dc36d10ef09942d64147828e192a439c551153d1c763b2871c90e304c4241486f889e1fb20f3c1e7002521b61b686dc90cf04240ab4863891e3b6a430c48f087e12b2025c04b03ad215e281855b1da1212e1a286488877185c21d48498c2e171a423c215082520f62fe82830b8d139627286a688bb187400d808d08ba1d822aec0991d4902e60398079015a02e42ae45799cea38e42bc8e76906b169c13985c49067048c28e48318b3a1894308482d8d1e1a3454344958a2e1ae424a48299052246429e8ab490570af421248298a8614d448a48258a8614d429f894e8b0302b405a823d0a5d15de2bb853d0a8a2f022bbc9530a7225722bac5751cca160471745758aee15d471547618ec212ca410c34508192076346868f1601203634e82a30b4617bc2f348038a0219c4401480b8a02145a402c5e709aa11aa401cef30a39200628583d28ff718d453d47f78d1e2caa16cc34504ca0b623b3c76707191fce74887db0cde1b8a1c5c265071604443f987f5887e147a3f9c26509f61b7c242c66d09091fc602380928fdb04a428f47eb8aaa27123f4ca1b0fcf155461147df980a154460e47dd8fba30042a98a088fbb15442aa8a008faf1f5c4d7855315791f5e2a8855513591f4e589855116151f3e5ca855117411f264f0855113c51f1e74285168f8b10fc27747c19d1e1a923ddc1111db11ed65d3855513d91ece2d382730b8117a630b85a30bd216fa3d7c59d0dd91eb634d86868baf0a7c2d5825a8533175c1c640d381a60a623d5c051009a1472372c6e50d4d13be27786288f370cf43cd470186da1c02376c5390dda1aa23d4c5970d163a423aac4f30ea91d6631187590cc91e9e2e5838c8f4b403c33447a38bfa19a23d0c0bb04691e7e13281c383863a1a3cec4f30b211e6e10284128f3313cc32f47978d161a9a3cac2650f270db41c3478b86da1e2a3c6c33d060d1e2e12e83868f07134432041c386da070a262c49f098a145c3c0c50d204d1dfe29c89548efb131427f47738166409a3b6c1a707120db456e474587b61d123a6c74d0d511d9e77b86aa8ec3409c26284b48ebf084447c44db87d2136a3aec023004a052c05f90268be302ec05e85f083f307e420043af83220eba3adc6c30d7d144628880288eb30cf42094757a00a1aa23aac6c70b1517c60a58027204d0e7e345839f0be11d4607484fe8e9f070c35547238e46104a3a6c6fb0fb5127624e84128e9302ec11e4255875e09541e7474586ba0c3a3a1c5f50bcd1c0e2f785c08d2b08741c445098e063a1a144c45d051217121afc5fd0b81063e13e85c680cb01940c7431d86be0c3a147c5430d2901fe063807e806f00dc7db40cb80621422040c0cb010106e618e828e806b00d40dc400180023ad23a0c06d00e23dd209bc137004a3c2c05e902703f2000a39ec1fb0219106e1ef841a8e7721fc39cc06d00de0eba39ac26505f11cc63a386a68e5f03f421642af81b60aba14dc0c505350e7e1cf86a88e5b192c27186aa8e5708042b7424984860c84124413f83f604fa333c687055218f62d580288bab10c416d42518baa199a0b7c25102dd043608687b88c7718ec05f863c8e53067c39f47278096024a31ac68b0b2e18d435346ff8b2e1bfc3534725822210b2391cf3f0d551c861a28412839b073435f45258f46149238fc1110a3d06e60dc80c701011c6e33b85188e331a0428e47178d7212d238ac7e10d551c4e12182488e1b0b5c740470b9f7602a22ddc5cb0b750d3e1a78709833e1d6a383c68f0e0b3ddc76c47038fb61d9476c47018d4a1bfe0cd87d886b301b41ac46fd86423e3a37dc76507191be60b28dc08deb)) (q (ReplayFast.packedGroup 6 0x63a665c6031995334e2058cd1885a142c2ae85168f3b1b1c3ce4ccf8b2e17324e9c68b0c6a10fc3cb87db18ba1f6236ec2650db91eb660b8197143d13fe61d8c410c4a30fa265c4cb09fd0ad664082b481cf039c334455d8b1615742c745b58b461eb21a3c9d3068d0e1e1b987d482ef1b9c3b4405584ca1ec43b283870b69014e02a805302ed33365ee8bcf0a6a2f1a2ddc36f0b75332e2288c848f430d1c235424781621e820dcc3e9170500461238011037108ee05680b50475332616b88308a23040c2884cc787f20a1c6514aa587be0a1c552471d823205cc38e8ed8998b0ef458e4cc38aa22b0a00cc67500310bee17d85b49983186421a4cbf87d208341f94cbd8a1614344024cbb8d92186c1b286689973116c28e4cb7841a046424e4cb5841a19ca659c3e303a532c635581730dd21f8a657c4f30cd117066578ac30d1e2c443468be50cda0eec4b98cb10d561f6c3b285c099631a2c605868d17ca15142328bca995f1a3c1da8b10995b009400d8134995713b425a4ca9889e12d23d9c36d0f65329e3128646994b3f742004ca38c3e17121ebc3e107ad0a161428133072d327e35c8c9b895a12cc06f809294f7188453d41838c3e09f40c146f787ba10922f2c2430062326c13681a5834a1bda128c43104a1177e2ef85e50d0d195600d806689ff195427f4adf820e2b7a64ec4391d39326e068805e8f03133c3c042518902094264bca110aa6301a5b7c55313dd0dc630d836106e12ca65da8b6f07d22ca2532cb2517620fa45b547ef94a628e41f48a46863f24cc532894c82a33a1c592406982a2184a002c069063e183426087ef000922a65458a3104ca2c4a428c0e5189d01fe0d8807e85e7142c3d6428d802a007c1468c9305e506d630e81b4909f187464b48139d0e3b5c740456380e601dc30d8562902301cc03b8562824301cc0108015003e22a4427812110221544409484f909e15442f088509027178440948a98aaa154c2f088a8993301cc03a84e0992f116403c4c9584ba060a649c015003e324a179c3e305e5058e1f0813102c5324e1b0828c8bbb1aec2c042f380e601dc2ee42f185e60bc46ac82ed1ab90bc617782f11ae108660d8821896a30ee404142f39ab635bc1798d7293a7009c01283828e33116438c80c88d2b18a427787b70cda1a523e0c7c10c5127464e98b510aaa27424e9c5530aa2274a5c9ca030aaa300a3e4c7c90aaa154c5c9422984523246094849a991f169c13a80c8991b1164645c6ef098a0d6a1b8c3df04f20c1a08bc371022e0e22371c48f0c1d12263d884890dc531e63478f770f250e1e33783868cbf08c42c743f38d1e0fca073c0e70cbd292e525897c813f035c04f478d86de0b5c1ec44e58b3a1894272470987d23a0420682cf0f191706392838889af166435387db0fb213bc21f8c5c86971874781426b84fa187c2e040e789ae039a122c0cf0626091401882ed06961c24135429798f20a5a219c4f50866000a18dc50b085a145c027831a8817142c2054c89885a321e0278516990b18742e34c4b89e612b2199c0770666312a641c1e101aa3cf2640c333029531fe263847086eb3a041f483748ce319c429440e98b1603a42c744e389c6192a63ec3390c7d050607b814098f728f409a44e187ba07520edc1db09c131e667c834a82b7056c6b481651bbd31de12986fc88ff11fc2ea431b81fa0c6a0adc17102ce3582084c10902b50c661b983d480a30144014844d18d5027e18c809e80570914176802a98eb009c012838305510c0e361859285ff0c0c17f825a98e3038411e4c6f899a10e423947038e062ea44a6820f13dd1c0e3818a0b041a25f2381c215042223f20c1c5a30e05015e02a8057074903c67b681830a0a03c23f9c0fd02ad12163f9866b09091fce3f986a68db7033c36d805e98d70144146426384c60f3a62cc59903fe085c62c85b498d30f6c1b286c90849319e0f7836698cb014c63445cf8bb60c8a1f5c3eb08190a4614885ce98c71a8c1e64c618c92138e27186a698bf0dbc0cd4c5d8eca0dbc401819a98b7044477c43a186e60fa41d04c598c220974167830698af186c36483650cc1315630f87190b89314e12b814a86b702441ad44198d963caa144c6210511032630e8418806f032401b4c1d8c3e3072628cec700050f4603883d08db3077436c449d893a069a627c04300cd31361ef8e8a8d7f0f7c35f4c4b81d23f52624c3e31d150d7e30b835e87e70fcc35347fd86de1ece08c8efa81cf0cb407341b58b4606d23d2c0bb017a18fa37ecd691c3a385437e8dde8f07116430b86c709e61e9432f85e90f0612b22dfc7fd0c2e17f43d98459089616fc340851d024600a403cc07300f212ca44fc14f034614c241ec2ad0761201634e82a31009112e2d2844a8ffb185c22f883c8ff31ff429f85430ff11ff63fe8545113d311e1ee823103b1311610084009887058c0948580983b169c13a85c08e9302c43a44c0583de1ee25a7c4d70c811c565a78bbc800b00148084357861a0c3c1ab814a83a304a4115858f03a21cf428c412187c207640ea812118090bd616b82f4814b142c38a4081815202040524c0985da1032369c44d0da5301603a802898031aec0ec46f980f21be25f0ca9b159a2b3c513859d05ae18525e0c69b0185029e193814481471a6c23540819e4a) (ReplayFast.packedGroup 6 0x1c9e56f81548e3716744a946fd8d963b52379c53d19611a2612e81c28bd717ac1cb45ff826217fa25bc131096e0f5a341c4b7072d19e638d8ec88cc3189442545ff87ae17ae342851c8bb70fa46048e808ba714f41068cb08b9f04c428f458f8d161894630458582221c622b3c3e30122188418745659c460e746f2422d8c361afa043c22d010d012e027804a8a6f13fc736452d86e60dbc54544958bfe115424a86b08a43189c26e864689fb19dc77f44e59cda398c3068e5289b3401c183409f897a027a267c06b00e236620d8ce291b5e06c470d44cb8d1a33ba042c61b010907d63108caa81af164c0fa858a80571a2c312879709021ea463087e100561b9c06b864689031a2c27244018a8a14e44b243ff89fa1992008c01113b90fde2908577179a14dc4ab43bf8d8e13cc33484b101ba0cea1d4c6850a1a143c45883d6874f15dc4b38bc50a822faa0fdc1fb099e1ee40129026870719e434185e6867712c439384ac8647024431087608623143c09a42b58a1e25da080c3d30d020322002c3e3000a04043ee83e30d761adc1ef82b5005e0c44191431b8aa62afa188c3bf0d320cbc1888c7506350c8e216832f062232b418dc48103450c4634c850b06210ad6080800507c60ad43ee4311863614c215ac6bb0bee00ba0efc50b0a2e0944205410183be04041b78725056a3be42a985c0856b00141f18a0b000a0f8c2a88b9284a7154c5ff42518862068a10cc50b085a079625f861683bf00141f183df0fad06262a988f282030f8c4e880058e4a0014080818907d20dcc0f283e307be08640ef83890ec61b443d6831884330014080818907c60f7c063868f07d21a9c3ed8775063226d40cb8ac283c709f41b088490cc2307426584a90569031e34781e2800b00141f180c683cb001402e86bb065e33442b285f70645078e1b98ef880d3159c034415b8d76131c1ff40058776062400283e307be0ef40ad41df9582154c4d9419591ce154c48b415b82b6064e3c389b482b710b4088819302b623f20c9c1a70326287c2a282e913e9064e10e87e50aa6305c2e086a683130f8c0a0cb5b0aa6277209fc55316a9040609f86bb0d6e0f6c1ef83e3020210b408881411396154c59a414186de2dbc5ce85c11df104fe1ef83db07c603a607489a882030cbc21f842d02223224285869900ba094418d8481086214c40d1856701de17ac2ed85d3032628f41b583a7026a0efc0c483830b26007c12b84d909ce0cec19e810107122a9a080c7690dce1d7c3b481ff018b18a45d84005818a001435d86f30b25031e588807f8aa62722016c26f04f600a2008ca0713dd001606283e307be0f6c175831b065e127c35d8cd30b0a10b46448573031612a435b813f023e142c290852d1d4610c4008835111a2064c03b8e391caa39cc6da8e790362077406380048023047c0ae83a7005a185c1298257002100b600f807707060ea4008c02d1b1a36c46d480111b4500b608081411ac63794016807e828305047b68733043238b471280111c4504fe254813f023e142c0ae8ddf1c1a366c0ef80c70a5a3a8c2188195074e078c00f838307521bf20f1c15d0d6e31dc30b41958d6e387c0c9c5d305e504060f281e31be903a62a98a9e818b0f8c1ed86bb01d233cc2c783e307be0f6c35d85671e160fdc2c985cf018a04040adc55312e504061068119173e065c6e4850b0a2e3224004813501fa056a062c5cf0d760fdc2c983e30ace3c2c679858f0a420f7c1ed8e0d00da065c0ca8193173e25cc08c8dcd034e1dac285851719120c6c374849f095204d46f281791c6a367c08080c50d1232dc1888a7d07320fa420045cf8b9e163a200c3fd1c590c461888317080238b2344c6b7098238ec1a88ea287ef163c35d86b707b60f7c1f18cf307ee173e2a98b5a87ef159c12384011e1615941fb8553173d0fde102850b0a2e3224216813502223b1408085cf1c3a065c1fb8c170d32017434486868b9f10b4088850b0a2e0dbc1f4855316221a7c1d885cf005e305c2e08efa99e7163c1ef87878aa62b0a2c7c3e307be26d41f186bb0d6e0f6c1ef89dd06de03a42b2850b0a2e32242168111026a0e24080821d0fca163c3438689005e1aac50f46898ba60c8a2c7c6890d321aa450f40e98b1603a42c7823503e2142c752851687ef103c3c287870eca1d1c1fb4cf19c8e092c7294aa387d20c62503c3e91391084656289b104222a8a4bbc08f0269083e1078ba3140e08344bb43a7874e0ff2640c6830cf219fc3428257200e32042f345258d1a140c2ad852499df1a3c58347a38d1a2f9230bc11f025600a210cc1dd0431132e30b87a281d703ac265465f8d96197a0c7c621031d0a161ef828481033d340404c4b8c32312a5b9c61b16e532262858c8898fb13547638c7d00050d5e30d835690fb1b0443e4ced8d1a1bb237fc68b0dfd03fe35b80fe96e70f6c5b945d5818617542584ceb809a3bb210cc0c7043105060f1814099d3121c428c18b10a1339e2c986b90959251e09781230c791d7e3258bb6841f1d7c107821513d11d7e3af894699cb04b42164649868218b43244ce38c462032670c33d19bf13643254cdd8c363a5a66dc3e905cd336622c87ec996304ec6584cd78bf21232152c2a504b533562fb8ec885cf0dcc2f1410982120b9c28c44518b4603220c7c4510c06))) (q (q (ReplayFast.packedGroup 6 0xf0426586a50fca087c65783a5165624cc51c8af50f8222ac1a2843f04ba103439085ff0917083400843a58d4a1f9410f87d90ede1f6c3de848b074a1f044558599075610fc221825d0bfe23744a6889b167a19c45c848dd90261c844ee820d127922de29c854512d10e965dc87e5043e1f643b783a5091521a6672800b100f142c2168c890a2e0494233846907820ff421987eb015a02dc033836907220e542ef8ebb05991fae41288d08fd32e4c2a8855314151cfe4e08553161519c61b983870a0e02722f1c553173115e65a189d48ad71a3c35287e10dce204c74184df16b914164c98555146112363f58b1686f70dec1be8391197222dc014448b94a6291c4858cdb14c50e961a28ae108190c8609d86710bc5002e43883c100150b9e167825a80170f0c2fc800b051713b4227848d1d8e3f3c257400b876a0c84227828b0d7a119435587d90ede1f6c3ba87b1047217e43e487e913a206cc3e9864f04ba17ec2f58133074a18f4173837b053e096c0a2800b017602fc245856b0af22c721d2c8070aaa21a2173c46100510a2e19085f9089e119435587d90ede1f6c3ba87b10f921fa44e881b30fa6193c12e828b004e0dec2d5829f04b61d840538fcf059906ce4098aa307d2136c0d9899705ce2392190c4650f850a2e2278ef5090601e42868b5284a7237448e424384a628142a889fe830327542aa8b5c813b1dbc09d85e3074a090c190809d0e7e06042cf8505033509de09885ff0a3a0a2c13b4cfb82ae1fcc287851893b72c642aa89c69343271c50b89a113d61c344ed42538aaa094a67cc5510aaa27fa67bc68d0d1e2c0a4bbc44f0c423bd4241850d0a1e25dc3b0448b8bce11fc2454cf5879e1e4c56e44d989b20b32582c68b160920ce340883307f133ce1748c6f001932be6578b24888f115c2238abc99df070c5504ccd999a2a42670c60f1771334e106892a945728ac1328aec999b28e41328b2499833b1c0064cbd87be186c1b8827906c239fc18782cd07860102582c68d0d1e2c123c5c78b0acd30c64e185551629078e30d81e284ef09dc74244b782621b4c25b85190a1e3a6a2d4c2f30b5616a25b4c6a30ca10aae6188b2314ee2da44098bae845b08b41b882ab000532de2aa8ba0996727042aa8b12880b1e942024cb1895203fc6044caf976230cc53c8b6b10270b5c40945098a122c92655c63d0bcd321e28984e885030a0408042838a1e0a0a63bc2b718eb143428b4c61889a145a604c6cb1d29301663784ac97ff187c03d4283850609cc0144b9d9d0a2e725efc5a50b4e2d4a5e9c3e10869227e5a98aa48c73142c03444f788aa1fb2153c69d0c720a9c2f344e98d3e227a060c4f709d2030232bc7990c32195c1df4bd18d8e074232bc6230cad2f36005825a97932e540144bc5800a0c322d4c6810b522d4c28c4b3f8a7a151459f4b5382662d4a0f2cbbf03ca14625dfc50d1d0a185c22d851e973b185c28c4b95990e14623ccc6c70c321e625bfc545178d02161b0808492d7154c4b547c38f862fb42a189688f8714d43e144c7898e1e825b7cca509e92d5634089470a312d4e0928028957f2afc4fb4b438aa62d4a55fc55317bd1eee4f28553172912460978a86852b1eec216419d8ca20a543288abf033a19442488abf979a15445e444918ca2124414a479f8c3232ba328cb31018f031c2b0cbcf0aa22f2a063c0c7033b067436482310ca1031e0dc819d018e2bf2248cabf0339031e5a28bd51706031c5e784910a86333476f895889233a1c26d87db040a08543ba8959063204a40c881d319660f8452d879f1561031e5a286c703a22564248853d178e3ba42168ab10222031a248c3730d1e158426d813b02be2f1c77d8ee915610a4e149846709212d061f18352957f1b1c0e889f395be0f3214ac9f30aa62f220cecbdd16622d0414a8bd515620e2c242819d14b50a565a081b9052a2afc3ed8775168a2bf41b9831903221a3c5588b831df20e2c1f9811114b608146594b4195be2cc64fa855317952b7e0b18aa982622aa2560c09113911bde36582310ded2afe353868f15f906e655f8ae5157e06e45984abf968a0fa457e4aaf9bea35dc0b28e2c8e3b083438e49d38b2e274a00dc01b19812aa61d48518857f166415f4a7d8a16234252cce850a31295e1068720939b27342aa8b40940f123c16b839a86c70d8c5e641b1868a06c219bc0b1066e019c16649cb816602f411a49c98a32143c3af487786de21da3afc75f03ad26ce55789130a7a2aa24aacbd312aa14f45e149a9889200a24b2cce10ddd255e3c98ed904ba04443cd4953887e25464018700922f1f9412e8111043e1e6a473cbc912a214f45df46d787d2085436b82e69163095c3c3479b89361e6c2b3478787c61e1a14acb4317a62f445bf8afb052a2ab23a2c68119791b8e34287a083a30744094822b0a3e12a42c943638aaa27ca0cec25d109103de311860e800f0dcc55183e90ac21b6420780f70366067400381988677188c371429587d21a3c1b78ef9052a1b941f9811103220d141028cb314b1049e093849a855f09743a2401b89e618643aa859306c6036c157833b00363aca424c35d0acd1eb61c58a568f2f08ac24d47878c420244186476b8122075a1fbc7cb10950e9e1fb83a68ebf30140ec43578122126c0eb835700463012399c0fd02a9) (ReplayFast.packedGroup 6 0x18a41d583550886204c44b8b8f14a2154c09d86ed04be0c8429585290c5e07b42af850703cd04fe58286a50fb21dbc3f086e70fb61dd42a981b3027e0c541a789050cc2260a1a7c6a50fc2080c4098970862b2c1435287db0aa62da43f2821f0fc61ba43f082030f7a1ec41068cb50826014c1f883ef062a30d43f2821f0fc2080c348872114bd0c5632783ab06aa204c521829786860bb41cd861109820b7a09fcb050d4a1f643b787db0eea06cc09f427f960a1a943ed87bd04fe26544f289e713d63324015427f960a1a943f08a1504fe1b9c10186250d22212c4cb427f8d4a1f6c3ba89a08273027c2178b050d4a1f64769813904fe2e345d98bad13da18d42958529087e156428084cf0f3a3d6428e427f960a1a9413f87e5043e1f6c3ba8297130e241c4c087a90bb624ea14bcb050d4a1f647698cbf041a2db45b38b4d0c6a04ec379843f0a520444280851c84ff1f643b789e911f227ec66d89d88273027c2178b050d4a1f9410f8b6902722ee44c48cbf041a29043908b7082731a943f2821f0fb23b4c3f086e70fb61ec44f48a1711f2205c40c8a1313f628344cf87210c923b3c2cb87a9027633b41aa825f04ce0824294862b04fd027e35183cd08360d8430d82eb085e0e1413c837107be39fc1878041045a08e404f87031c42389c7118d6b062a032c3948712813f10bc20d836107be0dc473f82790bf6055c116861b061e010411c82eb0e0638847138e231ad6379418a839d013e19cc14b409f883608b411c827907be17ec0ab842f160a1a943ed87bd06e20d841c28e7f069e186c187804101561c0c6f28e27197a158c21a82eb0fc61ba435f864d0cb211342258e3b00a638dc09c83ab013d11361068565196910d61ef8121072e044447e89fd0e061bca116c61b04f20d841ef830f0d8e10d41fe8003045a23321a7c61b061e010432182eb089a08e41078e211c4e388c6b583150196033c1a7444d8c3610d475f83fd0141106e35183cd113610bc351841a8897388471b82bb0596388c6b585e508f225d4719441b84fa112c20d86a10b8e113422f85bd0fd62af428a8687059602aa2e3c3df0bf61c6c09985ea8897106c30f844b183a171c22f889e91371a8c44d83cc8b63070c21f85b112a1226e2178b050d4a1f84101889b116e23765918b1f16421a4458148b7960a1a943ed87b1116e2caa44dc279085e2c1435287db0f62226c46e88b7916e18a246ec6a30c160f7c2fd81571c062fe409d898711ab18d445bc43f18ea11ba44dc89b10d122be5d786911711226e58286a50fc2080c5f98c350d2230ba434ca0d13022eb465f8b66902718946674807822217aa0f1c5fd03c50d5e1f1835687ff1b1c1ff408787b6021a292c5350a4909de0b18276896f058c25b40858c0e0212267c4f3115d03e603684ce81e303e407847eb88362a923d9c68f0f650a5e06782968e37106c66346918d221c6a3cfc7b1071616643148a2d145210fc3468c5c8d371fcc0ab86518a1e147227cc5db16cd136647f870d121d122e3ed87bd0f621664314864f088310fc12e83a4885f002c631440196420e2c51b43bf8f36097467a43a58f0e26641ad43558882166c2d9431d863a1554669431d937e0854474431b8d561f6c3b287b10b32254c31442858fea18a211ec31b1361002e1e1800a81171884045831c829712fc5a9400b8782002a052c30f061a0d540a5400b801602941da83fd07be09e42fd8621102204841428c5114f90296052800b076a060c2fc8279058e132c35387db0f7a01842b383a5059e188428b850d047a123c16d84ac874b132c35387db0f6210fc64b862906f7262450d8b2b177232fc5ba423d992e0e6c50d8553182106d62a989d882431a141bd40a58782002c090823d0c4220441ef8279036a0ed40c186a30ca217ec05285eb02660e4431e83bf0a160e9446843bf8a2e19dc46a423d84f2401c1598060814b188440883df04f217ec1da8183087e112422d8abd005218f414f823d014a0e9663e869a847b055c265823d0a8a14e44af84ef12c508f61fe8e031c9639a41ce8a650f823b0a0dac61b06c21364020830e82430f0400586a30c4200440908cc10d990486626867d1de9004622784ed1d8e12b2005c00b0bde06d2005c3b50786002a007c5550021002e1e0812100161a8c11e800f0ca22b7c2f983a48753154c58643a5899622dc35287e5043e1f6c3de86c70c321e641df879f0c46123c19e83a519c232ba1d2c41308021032007cadf0d8e13e4217858b1396003a11ec6c71dd20ff4763800300350486005838502422aa41d2800b0be608f411c87031c7108f66608576824302b405a823d02410e9600585f308ca1a8c32883a507511006245831e8753142c1c28d4f085a145c5ca8125026208e409087ea874b0ff4232850b0ff215142168517172a0c7c0928d330fd5002e1e183b50782002a13fc5071e91002e00589af0d461a9c3ed87b1100e09fc1d2819d08020aac409816302620ea428e843f0c5230f2409c9af0d4e1f6c3ba89a10aa6204a13fc807001626bc35387d90ede1f6c3ba8adf04fd201e2328806902730345cd8b0f16b2204c53343a595be0a2e2fc828a84ff0e942aa89a084e309c413f839514b119c62ff844707ad0e964bc8be9174a2c6466d8b6080170ed41e1886900161724351819d116e)) (q (ReplayFast.packedGroup 6 0x44e550879514990166631800d1d0e1f6c3d88059065e10fc3148c9680b33ba400640538d1e06f2015c8890c510036029805900562cac01581130e7e044c63181590056014c2178b050d4a1f6c3d88629087e003428b850d09da11cc76380619396339a006cb050d4a1f6c3d8864f0fca087c3f086e70f7a30c40308505063a198420982ed0736123c00689da80c30f7c1758b050d4a1f6c3d88629087e193c01f825d08ea1f9410f87e30dd21ef43f0831d0bd61884209840f02220cf418b806118b20b3c312839b0db6123c0bc800d1261079e4d28555151506f624586a482b300ac2178b050d4a1f6c3d8892315de2bc457684c90c5210fc0ac85cf1372154c57441598d4a1f6c3d88aed0c9e097431487bd150a28ac0f689b90ffa2b52015c02b0227014c35188710799033e52f870d1695027627c8a748057014c01580598c0610bc22a8c7705823212015c053085e2c1402c809d019e044c3dd86a50fb61ec4314843f0c9e00fc3de83ab0fc2080c12f81e70b3a11d43f186e90a2e147c67d850102220e1c0158159040e06d62a9893e82b323b44f5813b0369044e4ef85531709033e067842f00a6016404e8b0502b2044c35287e10dce33ec105855312da33ec09d820d0de637940de81b7048e272c6c68c671bbd082e4cd88f50cc204ec50781b58c0e380a0d9c5531269056635287e10dce06cc679815883671a943ed87b10c5210fc2ce81b282eb26ac2a98ab2821f2adc4fb841f12bd033e217805300b202740878b050d4a1f8c37483df04f217ec0ab81b50426033c4f28943027632dc13c83df070a08b43418ded175e0444240858f048a05d2067c27907be11d458286a50fb61ef43d8864f0c520eac21f803f04fe033c47685551281033e35287e10406097c0f387e30dd21f6476980cf100e081e09d86f302ea081c1058c64819f033c4f1427f8f6218a421f859d160a08b428b8501070e00ac59d4213960a1a943ed89df1712084c2aa8b8684271ec4314843f0b3a08b428b8b8f0a020e1c01541b584f20f7c58286a50fc2080c0f387e5043e1f6c3ba81b504be044c10986210e1224da109c5fb02ae1a943f186e9027611d43418ded02221bcc0ba820d0412084c018881518c9044e582811284bf167431785cc82271a943ed87b10c5210fc2ce85170a020e1c08989350aa623aa0dacb050d4a06d43ed41e78b3a18c414841b58b3a1ec45828bf30c5210fc0d9c5170a020e1c0cfcb470aa6273a087c97700a5027643480590b2e10bc58286a50fb618d421f85170a020e1c0da8b5680b310bc58286a50fb21dbc0d98c6300b202744f38553172d027635287db0f621ef43f186e90fca087c04e87d90ede043c35287db0f6218a421f85170a02044c47b855312dd044e35287d91da604ec294409d94c22e2c4fc896117de0834327872103cd0166175842f160a1a943ed87b10fb21dbc0d988cf00a61f8c374838507be09e42fd815717ee097c4f3894511262eac3278629087e00fc02c811102260e5c1b5809c80b304ec23a86f302ea082c02c805f18ee1bc415d819f019637ba12fc42f160a1a943ed87d90ede06cc5fb810f04f20f7c3d88b050b3218a421f85eb0222145c28083871272174c4eb41b383662eca107cb03071628b20f6c43f074906ee30f827d1946315441a85a50921056652f866117e1014e02986a313e5043e4bf8bef19b62d92083c15702b2041c08741b397ea261c66d8b6c80a71a8c02983cc833317f4642414983761c8209cc25d0b0903762fe878280a70a04029409f8192213c5ef871880a710bc029809f01ba155407bc553161103764e188d51381027e029809f0f91033e42b89e0813f014c067809f085e2c1435287d90ede1f6c3ba81b313a1033e3518239013e10bc58286a50fca087c1078e390c160b0c16382bb0596190c7108e271c4635ac06782b11c4a03746f289ed081e0e7424640dd82ae056401180bb0291014e04f842f160a1a943ed87bd00a62cac06e86c701ee2b945768aef15ce1664376862309e61864375865681ef2c143528b2b01ee1f9410f87db0f7a1ec409c8b690b3a1b1c0cc892d160613cc30c820d0eb233b20ccc629087e06644808c4b140e24820ccc6c7041a104c19e84f30c32312c09fc33b0cc904e64978b29196903de58286a50fb61ef44c989c3138218d42798619087e26dc50384ac81bb2c1435287e10406237406e80f715de204c57940f7960a1a943f082030fca087c2a980f710262c3a07bca35125e295c59340dd938e26ec34889c280a7027c2178139027e014c0cc8bb1160a1a943ed87b10c5210fc2cc87bd0aa62cd41c385010a3a04cc30c84cf1896024c24780dd01ee0ffa029cb69160a1a943ed81990eea014c0f6823f920a1c3449b41ed997e2daa029cb050d4a1f6c3ec876f0fc61ba43f2821f03321ef43ba87b10c9e0d542a981b3126a0eac1068cb50826014c1f883ef052e1fba0f3c20d196a104c02983f107de0d0c176839b07a218420ccc9ef160a1a943ed81e716d21a943ed87750332239438688ea83331a943ec8ed30ede1f6c2ce85730eea06cc4e7813b19da0c8429585290c5e0fc42a3855f047e06620f3c775133a1c344eb413f8ae62c1435287e104062da413f813f176a22bc0f388131291079e2ce86a50fb23b4c3b787e104061f6c3de87b10c9e) (q (ReplayFast.packedGroup 6 0x3304121815d02ea0c6c3eb417582b2004c3eb415982b22f9c29f8bc282b314e45ea40c78d1e003435387db0eea002c351812902b205d406381950a72147c3e280ce832b002c5e88175195e063634786a70fb616643e0831b087e145c2808387152e154454a417587c604a4560415990de002a09fc84f191e2efc1e9400d80160034089c61d109e11641e98835177d03a60968426818b10fc089400d818a0034005812d0a3e1a3c07441138c421b1c1b08c4b09e604fa062c00d018904162cc85b31016066a062c68f018a044428f80e9887e13bc3dd40c58d1e1a9c3ed87651db203a2006c00b19b2003202dc6bb03a1003600583c30016003409480650f2e016c062853916d1031634781290d4a1f6c3d8851f087e0312032c22b00ca04140e986bb0a91027e170870e801b1a3c005809f16fa0034293409f8016027c094811308b21c6413b825d19dd044e09484590e3209dc12e81c310e5027e34786a50fb61ef43b287b1013e2e842cc86290c9e10fc12e85ff074a044a04fcbb10d1e0c6c45584ef04ba10fc2a885ff153d00363f6843f0f6218a427b87ce8017002c4c4809f001a15140058bd9065e10fc232852302b1043e56781110e09027e006853d17f2002e005880102e9002e005809f125a05d40c6850b15be10b428b810f121905d6005809f02ea06364748553125105d604f800b001a249c29a892b0a7226b4492409f813e00342a2800b02ea0ba457e41758a7a26ec2a98afe813f0034005853d0a8a150c04f818d100205d20c6cb010a462be204fc00d15be002c2a2809f085a0444197843f030a0ba457d41858d2a2a4204fc53d0a8a150c04f8175935a2bda087c111087e1a5204fcb1316022be4232832f12ba2c5201ec25d1995002e00681750016043c400809f050200f204fc68f0d4e1f6c3b284550a2e108c081850d032a213c04f410f801605d400684b7050a26b4400803d807a03d663c825d020100f648a85391225002e0ba803d0d1e061435387db0f621dd4005850b0a2e10fc314823e801705d4006819f033a003401e8175033e03d40c68ef50a1a120c099844f09da002c6378329193e162a07ac68f0d4e1f6c3b280f50a72065408788ee832b120c0888ed90329067e0c28175007a003456f8285135a067c3bf895e833f1a3c35387db0eea004c26c418582ea250c0ba803d120621ec4888adf036a23b20bac175100200340c2827f167e003401e853d0a8605d40c2827f033e1a3c35387e5043e1f6c3b2842308aa044428b8ed90d02040c286843b135a06cc1058213041a154c3908be28427203c04fce9b013d082e52e8553132d06ce4d58ab914ae288a0cfc801169106160ba800d0a8a14f40c28523170506163478b7b084604445c286a70fb61d9476c8a9d15be154c4ef4175801a15140ba82e916d105d6006817515be061413f853d033d05d634786a70fb61d943d88175065e10b421f81110c5206ae76c8aca82eb00342a2853d007a1a8c0ba8a5513660afc5e14175801a05d429e89ad01e905d6122800c80b72a74524887b171100f601e817500b506760ce810f8d46154c473853912b5016e087805b130a043c347820b06e606ca02dc10f00b61a3c47a820b06e623aa0c6c18d0aaa25aa0c6c8f30a6a23c2087c00d0a8a00f40c6827f0356043c5a241ab801a15145b482e903560634006827f0a7a154c5a341ab831a003413f853d00b60ba44e7418d807a05d40c2c00d0a8a2da4174800d0a7a1a3c5c4820b06e62cca0bac287013d043e14384550b8d00f602d800d02ea043a009c68f0d4e1f6c3b28ed918f200ec3ec876f06da015c3de8599075613bc130803d0faa045c2a9842b030a004c0c681ab0a721112087c68f0d4e1f6c3d8810f12ee244c29c8915065e2004148410f8d1e1a9c3ed87b106da3be4088842d0a3e10fc3148459021d0676478853911dd043e3b286a3021e14e44bb895482eb00342a2853d00b61a3c35186a70fb61d940ba8801031e26cc20f89f082eb1a3c35387db0eca1ec407a832f085a10fc08886291db225dc55640f58d1e1a9c3ed8765021e13bc21f851f02223b640ba405b95be084c0ce8294807b00ec35387db0f7a16641d584ef04c21f5407a842b00b600f214ac68f0d4e1f9410f87db0eca255c48f425f8d4e1f6c3de825e850b1a3c35387db0f620a1448c88290a7e142c489851708aa0a4621f862912350a1634786a70fb61d943d88ed90222147c2168577050a1154129427f8d1e1a9c3ec876f06e60fa41d1816707e5097e2cc84ef08823a42123c68f0d4e1f9410f87db0eca255a0cecc8d001a15143518245135a0672122c5430d1e1a9c3ed87650f620914285842d0a2e044421f8ed90c522b12122c5430a7a1a3c35387db0eca1ec44148be71db204441424213842624441b6868f191a082c4a14213801a1514109818f1705084e00685450d4606744d6800d0a8614f43478aa1166e14b45c38c5b0859082e35387db0b3213bc40587d483b7228c0ed8c82840f154c00341ed825e048c1fc40598dde1be453d400d80b2003459541e792ca159a0bcc43f022210f2006c00d100201640bc800d0d561f6c3d8832f087e18a439f41bd996614141c581e682f300347748c6282b330e431a8c3280b301641bd800d1dd21a3c02c86a50fb61d940068295159d016602c88010019) (ReplayFast.packedGroup 6 0xff411c800702ba066c38a8121072e06ac07487f3155d06ae28583fd07220494099800703361c5405088d0834b1314259410983e2042206bc0d7046a164a0cfc0071506001c61f8b79177a1c34597419d82b611c20c2c63b000e0ff40c2419b800e238a0c0c18119e106563be84b282b30ff40ac41858e2a06120c6cb6317520fa458e41858c1614da0c0ce531cae0bbc6d9417d980e05d62a88c1e81cf15a45f5811f01ce37da0b2ce5f1ca21834735415d800e263a0acc31f0ad2292c7334149888e147209ec625185d049e2a88c24823f30a460b855b17f903c635a8433096902a637b80a901e23eea087c10f023e11ec23b8d7c823f35ec23e8e6e823b38042618d62822702fc0a2825a821f39c473a84791afd03de342850d16a60e5a069c0d3143103a61d3857701d1032e0d280ca81e738e46bf81651c0503c619c840481d303a42a0853312cd03a64bd853b17d5039e4bd80df82762c6a069c553181d033e1fc8ab50c65031e4278459106501260248718813f11b42c64049909e116430e86d30ec2012428d8c8f012602cc06f90271d9502762a2853912bd00ee276803a80af2f542a2898480a71ec43de862910c2183a015c1f70c7a2b8a009c5670f0e0c9c629400d8736184421484c1046d002e34687ae800f001c006800b07522712005c00b19b2002c1e1800d000e004c005822b159e32442004013800e003458b855116190036006800b0786001c5928007002610b41978111087e0612009c0070056004c3ed87b1199a193a015c4cb000e00ac005801b0d4e1f6c3ec87b1020a05041b78a908077102431085f9180900ae015800b01d2001c005803b0056001c35587db0eca002c02b80530aaa15444de4065909e1c64064811f02560fe202bc1290e32097402b855115160f3c56d405795120f3c56c402b80160f0c003800b007600ac003800b0d561f6c3ec81bd013a06b40ae8edf00ca015a04ec5510fa622a444e40658eea1d940328a8d14662b743b6878d04c60b5c07982dd023a0fb404f40658f3e2a2202bcaed0f3e2a12015c007001600ac01dc03b00a615442aa89bd007721bc76f8e7c805700ec015805381ee26fa01dc03b0d561f9410f87db0eca04a403280528057155401d86ab0fca087c3ed87b100ae1a340328cb3005626ea032c68d1dbe04a43cd882d1606097424240578aa2155401d86ab0fca087c3ed8765137a04a4029c25f077e2a3201dc6ab0fb61ef43d88aeb15da15542cc85b90c5211044dc40138d4e1a34107882c800f004c00580e9000e2b3c34786a70fb61d943c9825d06da3be408887190027004c005815d000e014c0328acf18f21a3c35387e5043e1f6c3ba809d0d1e1a9c3ed87750fb21dbc1b68ef918f200ec02b838b04c220ec52083e915463a041d086e507461b64189824104961d2c2cb80f118bd01960038bad0026001c0298a4f07162b3a029c013001604fc00380530016019434786a70fb61dd4567836d1df2031c2a981b715462d5a063c36d0d1e3be408886a70fb61dd463c825d1036283428c85010d021a145df86ff1426276414f82e71d0101962f189e880a7001c347800b00a61a9c3ed87e50eca087c4ab83c3159d014e0058edf000e1a3c0058b8d00ca2e8c1158053021e126a032c535000e01945db868f0d4a1f6c3b2800b10de0f0c5c08acf09be138c19e878a80cb002c76f800700162e345e8800700162e8c29a812907860d5c3448ace800f001c400800b000e0194672868f0d4e1f6c3b2850b0a320cbc088843f1db213bc11e408580ee01cc1864065800e3b7c00540538456049a003c00700270f0c0054007800e0036089800a800f002c003800d00a6004c11e868f0d4e1f6c3b28ed90222120c5b48539157d004e0058007001a014c34786a70fb61ec43ec815d002604141b9808480a71a3c09480650a3e2da421f853909de2fca006c68f0d4e1f6c3b2815d001a05d424181111db21f5a006c68f0252147c21f84ef089e0562003c00d195e0034003800b192e006e0948796801b002c34786a70fb61d942cc87c1033610fc28f81290325001e00d868f001a1a9c3f2821f000e063402980c7159228941088720818f1a3c35387e5043e1f6c3b28ed919f2281460d814914d5014e0c6800d0036001c34786a70fb21dbc3f086e704061f6c3ba800b0556033c4378b690a4215ac348883714d6289451f84df06da31e426d83a10e5a031c069400780a62b2c0068053048e1a3c35387db0fca087c3ba8cf9140a154c0038180818f0fc409e83a280a71a3c35387db0eca1f042d880530fad03163de83a4810b269c2a98a9480371a3c35387db0eca031c0ca86c7010a05f4062801b02223b6442a8ab70c3213cc32987550a72039c3038aac818b1b1c34780c509dd05f634786a70fb61d940be801b022206aa00dc6c7003614620bec6c70d1e1f04062c43f0a2e006e33e801a810b065400580c70d1e003435387db0eea1d940ae808516d2031429c817d13ee2adc5a58ed907d22a8c0d783f282fb1a3c35387db0f621f64009810506e62a4a062c2eb0ae61a3c35387e5043e1f6c3ba80c502fa26c41038a9882fb1a3c35387d90ede1f6c3ba876506da31e476c819b00ae00ec2cf85a104da15e439b8aa30e7203cc0be40c58d1e1a9c3ed87bd018a1f020cdced914021c020cac0c70016))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc039830a8237023c22981f481cb02ec05e864081533bd4188848280770024174844f1dea120c0fa803b05690226003807b801201fc1ee80a90452024431080e5023608c403d8163135a03fc04440e581220d945b980e50bda08840c2411b83021f6c0b08125087e1ec4314807f0152188404883dd0fee05740eb819102360cd42b3825d09f50576088815c82c301fc05481810fb61ec424d8111024a10fc314815d8c42024456782af0df5049603f8c8b015301fc054823102c2147c03f80a904620572054c07f024a067c37e84a719610226604808903360b1c054419f824a0cbc365807f02d6056423582db09a610620cdcc09011201f20cbc15908dd0226044806682c3060421f87db0f6218a40b04163825e2252092c07f19320f740c087db0f6204940ae889502c2193c314825d087e065c28e851b01761a140a285d682c3058c567412583021f6c3d8815d0fea04920aec11102c205743838cc2832f074c086851c83031aac353868f030106161618cbb0666315a072c09109c20d9463483770bd90226072808882bb0574563416182c22a420c0cb1d0a7e14d457e82e9160d01fe003800900fd05ae276844f0b16145c28f85930f023d64257407f82d6064c0a084d70d1e01fc2e0416b82d6188450d8b750fce01ec08d8197182105ae56781658716268c2a98a6882c70e2c53f4161871628e20aec38b14e1056e0128c8681e316ac07841598a1a12fa0aac4fd0929054e763800306561054622414b87c62b020a4c32d066d04ce00482c8824b18a43708c388243172c36f411383be03a2085c10b0a7a14e44ac410b96fe25a207ec50318bd03ee34081ed0a39039e07385350a7e2f1a073c0e7179d03de328815481e30dfc15240e9885a32242858cad09d204d2073c53917d9038e071830e81af0aa406b40e181c21a1a069c4e701a60d9c2c940e184b63a1206bc24d06990306060866281a7139c2584009876a0022065c16b0e4102c60fc81f303a9029e0568066814300a428880fd0a61002e6198c2f00162fca030cca5000501166538863073d00c627986eb0f3100261e08009078a001c38a400980620f04004822d02420114004803107820ff403083c50786263c1e08a1f041a1dc40cf40618c321b1c5e980a109e60b2c1628668808b0f041e28121177900c61e083c5000e1c5400483c3008a30a401882cf06e22b5a022c3c1078a001c56f87b480632de44c78b2f042a1dc4740400985020f041e2800718820f041e280070e2a0ff402284ff0c76002423a838500c20bac13c8e43177a39b416382bb059639647248d79069200c4065805e80c3001c23a8061014e2b7c50e40a78aa6304a030c71516f230ec4708c371506237c5de8b2f0b2e0d143498375081a0b543c287b10eea0e1c24c86e1063210ac13380fb0f1d0116022800900c20046310801080c30f041e280070e2a0ff403080450d9a0f7c7458569023e34c2030c46500110116022839500c101161e083c50012066c33883c1078a066c00480450d0a0e440a4404587820f140cd8009008a0e4c053829f0a32147c22b8e84814f066c2fc85190a3e19dc340850d0a1e115c6558bcd005101161e083c5033600241cb8045053e11845a94045872e0f0400383c50e2a0ff400485f90786029c2328e6905161fcc38a83fd19d20112053c39707820f140cd80090bf20b340538125026618f412d80f680c3120c00440458472039c2b4857480130f141e0818501a60f0c0308041058200241f0813103b2075c1cb822306fa1ee2004c06105820b141e18041059602c400483df01ae105a004c3c1078a0f0c03082cb058a0b0415c800701621c541fe804100120e5c1be83830f4a0b94085823502a603a40a540098786034c03086bb01e20114004806701c2164a078c06101620f0c21686bd008212cc64e84b481d3376c6fc815f1c6102c61e083c50786018416582c505820ae4020804307220e4c4288067015a02c4059840305ca03c404580070b921c540a285a901860562030cadf00c1035e640839680c3035c030812108fe0f141e0842d07220ff438a819b014216a206bc061065e145c28682da80c3034c03080e904f20f7c0ad868304f20f7c2fd83c307820e4409985150862022c31080d710221acc2d4863d16a6177c2ea82ff059903a6069812100c20f141e0815b02260ff438a80a101d1044e1e283c1072a0e4409981250a2a10c41fe8715033602842d4863d16a6177c089846a82b701841e28121021e2f720a5c8fb1316252c0d8890881d310b428c80e90cee1a1415687a102b60e5a090c3c1000d018615d82c307820f140308683071e1464287850d0d0219dc34183df0d6e10b428f845b033600a412d8145017e1b8a030c2c301a60f0c1e283c107220e4c1fe81330bf6001c38a80a1033616a431e80f7004e0b6c05080610a2a093a030cec700c211aa07bc0f70295034e1e283c1030a048416080d307ae173c0b180451049034e09082cb0572034c1c980e98a3210b433b88d881a70f041e283c302420b2c16082b90d0617ec1fe80410d9a010c1c8885100ce02b4059863d01e20bcc07480b107fa313400382e501a6051438a8bc102c9048656f812082b313940c0412187820f141e1823902b20f041e283c30242066c1384159872610b428c80e90a1e05640ab81608243) (ReplayFast.packedGroup 6 0xb1c03e402b801213d4763802b0e56142c00087ab0d3e146413780a08057142c00087ab0d661ad41dd8069085a034c02c832b066217b2000c02b029a142c1748621065e146422d818b000100ae174842d0c423224027800501020cbc000c005010a013428586130862156426981a3004a1acc0a984f500020c1c198872b0402034a012c50b0c6600ac4a38024809f0014042804d0d3e142c0a7832f009e0304154802904ae1e1c004805881833b1c1d68002811f095c5e24051831e3224026850b00a216d431985a5000a187c13e808502b6033a02cc025026901361bc837f070201643108079009a086421b8029026a10e41ad4059811e0dfc1c0805900e626a202cc08f00b20e041bc850b018201a4216865d077604d2060c37f06f20e04002850b05d218840fa884f014a02e46498124811f0dfc026405986fe0164026c0050a1618840478cb9009a029202cc67f000a3a2c1c0837f06f2030421685890b0e102c02c813481830e041bf80050842036c060802881b7310c11d40c181821124210837f004208641ad823881830dfc1c086f9065d020602080e300cd016e01485810269009622780e7057a0ee434f8025003a005c01180a101ce056c060820101c2144c1c0805b030e08d406d82390102161c2da813301d3001474540c1829e0e0434f883c80b70384073814f0d3e056c00b8009003a009428980230142134c12e8381087e0f9c10080c100820b0c5b785b5018a016a060c69f004a007400b802301420804269815b01ce0e0407480c101ba1caa060c5f30a26009400e802318d62dbc002862106160d4419880c081d31a7c012801d002e008c050820109a611646358b6f077a0014745862106160b0425d80ed0b061b32073c0e1029e0e0400b869f001203a415183b10772039c169806681cf0e0400480e9029e1a7c28980250772007400b80230142134c15183b104022dbc2ec82cd04023fea062c0f302ce0312070c023003a009430b40438a3e010c08140c59ace05c46f4409382421e5203fc975021d016e48f893d0b761b5480188f4801b039c0068049135a042a024c7ed045606cc02d8edd025212a40e9873d083900fe12e80c4801b012407380930d1a14e40068a1b09de10fc4fa851f0076027a006c5531822154c34686a70fb61ef43d885390a7a13bc327803f001a0b3c4b9807f0d1a13bc21f851f0a720edc070809f0f5a2aaa070c68d09de10fc28f812b0d4e1f6c3d8864f04ba145c340867d0cee1f64082836b0c4201e40f2829d01c1024e4fe855317c9012664b8093001201220d0c1a716c5039e3f487c310de039a0cdc009158d06661e78b628307193c567404988b201240fb810082ef00241e641698d1e1cc2081c1030a3d04763d381b682271b0c10540eb88aa06aa018c61900610256427819a80631b1c01840518d660252022cbd515fa0ef408e81a101d606645ed838517b201140df8050808b09f40c1861f00ca2f5c089845902161a2c02240eb8ae606645ed8385191a0ee4075880d08a2188c12e8b8314b605a40bb884a81d706645ed80eb0fb61f843f287750dce087c5a287391706296c5eb83451d06212c390862d0c56103406a81da80a30e1435380eb114a1a342f7880d0b4611445e3874518fa2a3c13980510a2d06fe3ed876503b22d1208ec11d034322840cd411d83322f6c1dc811d179e2e0c52d834503d9066606e83bd0b7e11642f4819904ba0d8c07587db0eca0f3c4e6409f889e0ba4276816b0e2e1fc47ac809e82f3079c0bc879a806f00dc0d081be841f06341fe8df884171b140c6413f8c0604fa06fc0df17d5081e34b8cd483f30ee403d41f7809a040a0fac1591791041e3f98867020d04fe1a58459109e03ea049c04908b218740958159027e1d8404987731935030e23a832f0186312a0ebc3e30122075c3c341f3801204d20f8c4290f21047e08f808902f9040e09a81030a2d05b617a816d0ea5075e0eb82cf075d07be1b786ab02fe245c3a741ed83da15fc2bd872283db1cb42be814683c7069c3b186d106de0f8c3c38567059e0cf41ec849d032208141a9411d84fa040204ac61f0cfa19d433d867f0d6e060c0f1827d04d618ec08e80950006128c163830e812b0b1c04a41df8be21ee20ecc1a702720f3a0abc6c919b904762e286b50d0d02ce09d8475016625d42378c7f004a055c08e40d18a8a20a41748ab0819b03340688de283a317dc0d141cb8c0201720e1c05507ed029e1e585f70cee3b2411c86b10d76272200ac015014d06f60e583e482d32ac41e78b4481d71a9c3458bd68163022434e80890b5e1864058868101d601e44a3851c81d716bc04480b10d023b74227843f0b5e0224058859516aa17843fc86f4816317cc1dc82a3054e05a42f3844f08b6112426a88050e8a3b7c0758ae30d6e01f42198041016103ae0048619015a178432d828d00ce03ac16641698be6145c660874482cf059c0b48d6c836f099418041b58d96026a0d9c12900b608ac0ec41b1945e1d42059c47108de02cc32a41af8d7630040eb81ef18e106ae0d781ab0a2d06be30f85a704ea17120d5c68105123a120cfcb9d1d0a3182022c6a50fc21b9c022419b82b2040414183d2809704bc025851c830b0564543845b025e147a0c0ca5b04ca2ac20b1c0c30baa12ca0b0c05b0aad05760598472824b)) (q (ReplayFast.packedGroup 6 0x15e02c838b00ad016648f85451561014660f801314e1006600c8c82809b00647a4404b8032404201ec0191ec100de00c84ea8057075c168879a802300dc5e5801105d22f92008c03d1806004460b83c9173e00ac588804b00d225ca025c01100b100f60088c17006e2f2c0aa8c0700122b0c0158b11129e302c01e8ec90cf219dc08885171db210fc3b481ff0dc100f60088c17006e18245e5402b80220ef460b401180560044534803d0716301a01ec0371796115438f803d006e2f2c1c6821d0fca1a9c34587a308ca302a01ec037007a2f2a008c011180e00dc5e588b501d5004601b8bcb0022300c24281f9173e09743f48567067a0d840f68c14806f00dc02c80370776002456186a3006e2c440258c79180e0974032403780122b0c026897300a2305c01b8a0302321aac3ed8765034e2d6a01bc037173e014460b8009158601ac12e805d180e0e2c4248a6880d7014460b80091586013435587670e9e1f6c088866f0f62147c21f85b708b2301a01bc0091586014460b8973009a170435487db0fc61f9411287650dd2087c0358a03083e083408c81170ffa1d5c0b9840f0e9a07a418b83fb0ef63d547cd803680d7014460b8009009a170435487db0eca2b0c0358c0700ba09741e78b5a80d7014460b804d0b821aa43ed80091586015453481ef16b5017622e80c7019101461e48b9f00a22f944b9805d18060ef458880698dae2d6a02ec051040e0ef45f28973009a02cc588405180122b0c0268801180e0144361805d077a17dc1658b11181602ac1b686dd01d229a2028c9730d32300c1e48b9f042a21f460a84df028e0d1453480030fd101360268c0700a225cc2a285410a76305c60181cb17c9014602880598796305a028c04d180e22d429c8be502023224139819e809b11d402689730a8a150429d8c1718062f943618207085a142c19783bd04a21572026c3bb0796012e0448c168057002456140298122311a00ec11103ad006600c804b11ae0eac3df874704661aac31488890019006646b804b00321efc3a386ab119620040064019809600642038007003a233c1fa8ce311950076038806f0b3a185200cc04b00321a9c026888b00961a3400e8725114d006600c80290fb600243de877500b20eac01540298fb61dd4014888501ba2d8c2a888788053002439c885e80330144034804b00f6232c035804d00522ffc3ed87750e722d8c646801880d7012c03d87db00ea232c3de806f1062233c30e83c1192a1d94113806b00da209a035c06b00de0be203ac04b00f61f6c3b2822700d601bc43588c1107600245678ed902720be2036c793104501a602887db00d20ecc3de83ab0eea00ae03a8ace805300ac014406980121f6c034806d159e1f6c3ba80758e722202036c7bd009601bc24083f519c6233a034c7750012016639d885280a301444178875001201a2028c06d00960144353868d00022232028c051070a219402581690eee0162036c7db0eea002402c404b809622cc2a9881e80b3213439c8874809b002442f404b809a221c025804d1132002442c8059107e01b40378739003a09543ba811104ba1e143cd4059809a012c44c806d00e201ac037800910b2221c39c82550ef209741328097042e231c17b88db06be124c469404d809a0162034c84d00da01bc00e825504ca044412e8719111d016e34b874280b322f42a888b280a30024426404d8d860134624802b80e201ac0378741012231b40158c72809b1b0c038806b00de01343a0849718da343438884a103f61642026c04b00120134361816a809b217c02888450eb6013443a80590436025c3e8878900b61864442405b8d860d14390820519be164a02cc06b00de1cd443f82f701ba2212028c0510d8610b419781bd039e071c2c9849f01f10146103819c809b01b4035806f0e72007412a87790222099404b8679009a0bdc300888e809b181430088c280970f24470402b8eba077a014c1370e81007620887388033155440440138112004c1d9838b158e0e2c6614013802602241c58019076e3b7c5638abb0a4a2b0a00cc38b00260bac0048ac7123e2a9c42e885f01a2085414786ab0fb61f943d887bd043e211c3908343067e2b440588acd0c6a154454d8acf17c200641f6862f08520b7a009c013071600244da4019959e22b40c14013871615540cd400583422b1a001c005003a1dac76f8029000205dc0ac8b510a16000c091801919d6004a00cc019003a00040158099168100ae285851705d200ac752829314f500ae015801d010e0ba47598ead14f500ae76f8003005200040ab817680073b7c17480010a16191433a8ec700061f340fe8c4f0a62054c171870a805300041e4802907fa3142014c32f1dbe10b428586990862048c1e48ee9000a007402580e90d86177402d8ceb116100762858075085a04bc09181c50382007434c832f01fe10c4074802919d61ae4047401d9dbe00040bb835d0bda3b7c0008177085a07141ae81c100ea00141bb84250d720074091850b03e9007680c830e802b007c00e805a80030ba400082c3002a0004028804d0d3e142c19780d7004b0b0403e4015800209ec0268015005600742168025065d00ae00a80051d16188402683bb14fa196c0928305017210b42c4852f03e50056285846708d2145c35a83bb000a00ac00a8125009f) (ReplayFast.packedGroup 6 0xe60088095002605d201bc3e30c4202442b386ef01160d840ca40239916005401f80c3004600dc04a801314f100de3f68095002600745d88095002a00fc009809d000e015c3f2821f0fb23b4c3ed876500121c845f9868d00662b2c4c2880302fe057c2944033812a004c5b54023812a008a013c0950012004c565402585860092011c013186900761dc8032802700dc04480570fb61d9401187750026007400887d90aa6009c028808900ae1f6c01b87750eca004c00e800113f9009e00885530b32286a011c0370026022402b87db0fc21b9c3f2821f028218841f18091004e22e43af8761004610fc052825d0911009e04883e30eca1ec431081110df6097405280270ec210fc314825d0ace0d841ae8b7102f22ce201bc08900ae1f6c3d88009030609743de8acf00261664314843f074a064a009c1f900120124021803b035a004c044839900ae0e2c3ed87e10fca2b443d8822704061b9c10f8e831096208439081e101aa0c9425e838b1536217401e804b006e3f147cd81a9007218dc3458597093209242e840398c520b5c01c82f6809301240048aa680930e2c021c0430012288451d808900ae1f6c3b281a702221f64008842d172201442cc8a4e80870024513808900ae1f9410f87e10dce004c54080430692104c06a864a8087004c04480570fb61dd43f2821f148e0dbc02d804300761d940d380490f62014c242826904c2210c54080590fc21b9c3de804d00be191c25c860f14fd017e0098a810c4e29fa02dc3ed081e07741ea405986820faa029c1110b361fd42d94049822a012448540518d1a03f2021c09914e1004e01d80430c320024028801300aa13cc56780530c4600c2028c015007e02c402187b100b2014421f80c280b300240588a270b5e00442a88b6313a601d2028c6290ff5010e3ed8057011100ee0b280090b5e00442a98059132100ce00a8006804318a453b8a730d22297a00bc265023900560048017002a3bd433b8882802f00541e48ef50cee113c01087ed0c121ac42ee80151dea19dc00b83c9089e008430486b10d761ae4286806307fa0ba42b480110d0219f40c28033053e016c231803b090e13141ad8309059a097404c8ac702262d8c36a854b0a9a398201dc44f1dea143481384ac8067005477a86770c121ac435c844f05d2143415b84871809008600a83cb002a3bd422780430792005c174869b0a1a004401085f5006615440c4403384720312010c609056d0056004803b002e00840198089002a090a01dc61d0076005422785170906040c34086ce8077120c0888021002e0ba4019803b0132282440e8ef88077120c0968021002a1f5a019c0150fba008600a803b010900564d6844f0a3e04fc0988111089e1fb4008801705d200540448064802b113c3f6898f006604c41748017023e15a400a802702221a6c00883230ec207240348de700be35940b880208067113c3f6813105d2005c08f856902221a6c008847500a201a4019805f85963812028c00d00a100ce0d68d651bfa00cc14d8d8f0392129425580cd1bfe07c402f406584a633dc35480650fb501a6034898e802b113c00a8079030900860288046802b04bc098844f0fda005c35e81850042020c00a40698aa2037a032c5510eca0012023c04716f1014604486ab0fb61d943b68aca808f2b4c61b8a8310ee30fa00bc3bb001201942278047002e040a023c0650012120c2278051026a011c0434065935a0ba4227805100ca015c3ed87750eca026403c8009158e00140348b630222097428e88b903ae19dc34086850ec2023428d829d04b6051479280bb013e0ec2032c3bb0012019404783bd0fb901961de89ad0022154461440518c420ef435c816b00a218743ef8051077a004400486210d7205ac30c81270aa229bc5638265077201941a28ba680a3187431086b902d602640284063889e0ba403184f119ae057204fc73301ed021e0d28ca8800f0254003407b8f5604ca003c007078e027c03d803f010e1514035892d02221c1a043c3c70166021c04f807b16d629e40a880ab0a121f6c1ee823102221dd40e981910f1a30ca059c07b02f902ae5928a110f662612043c07b010e05f2014c2310d960f6c3108029189202445a08b5f1f9a20ac05240878d960f6c04f807b164a0db43478ef90222021a054c5530021028604c8ac6813f0f0403d8aca8133154400840978a8200fa00ec3cf034e097400e402b8056078a047c085023602a2043ce8d0a31021604f848280eb30640098a6c80e330cc3128c34808b30ac09e8c2c807f00fc2b08207008a2f5a015c1110055011603880450022154c4fa80910006058a022c075168a296c0048ab106de0e6436e804480eb2bf452d8009156221b404a8bd480e301c4042862114b601d45c1808715fa023c5ed81b905b1023e35e86b505fa00fa043c3bd007d021630e8bd480eb0f2401fc00915622f7403a8b3117aa022402b87db0f622f64314843f0b320024242803f030101d65ee80710b5e03d4022407180122ac2037c4e7045e164426881cd096101b67398e770a9e387a035c42d013901a60cc8ac680cb2b1c6108a6f00bb05b45b1405780ae00343554057865e10fc216811100021a9c336866b1002015c53c85b30f6e087400480010712289a02bc8010d560ba400480571dbe01660c9838b192d))) (q (q (ReplayFast.packedGroup 5 0x2f40018a8706d2019c2b684f500f60a7c2fb82cc800b056400d850b172a1a641e5887d002a200426981a3002e17dc35886b3000a000c543894700f60a7c05181490c7d001634c8159003600041e5850b172a145c004811110020f24017859507fa10fc002800f04721c0c7184005800a1da40ff85b3183d006e0008699002a1b0c76481d119a1005e05a856e8003200400483bd085a044434f80010a16001c0098123025e00740068599004600941978639087e112455a86290f6e087401380310016005c00d40278cce01842668b6e804b001c2168111001a166400080a105320092011c0230532009a00ec011085a004c091801d07ba0cbc31c82310dfa12a43dc81d4803b154400e40298092197c026800907921b2c02483dd00521bdc100817b013600ca026c3c900260d7400483c907ba0b1c162807d036a00ca00dc1a7003501261e48012805f10b401786b318f500fe26e803e808f137c01f404588fa00fa021c53b007d00f6299803e802700442a98012807701fc01f403981320072003c007186d00ce00380468063001c61d4027800e216a012c0071505008e00388408043001c5de401f800e2de200ec0071851006e0038a448027001c50f400d800e30fa005cad3000f02540038013192d001e00383e30c42024400585ed057a0c32005c039000e0f8c310801b0046116c00a800b004a159c040804e8017001c00580230892116c00682570a2a052a006c077150d001e00580230892116c00a8007003e2ad400e800d028605bc0a28f2504b202ec05f8433076218cc393400d80660054003809500ae1f6c3b280090026003408881a71595003600a8013012a00fc00e806b085a001c00682a1017e02ec00f80230892061428c80d9021a004481382c30ae201b200ec0150776001a006c015000e008c22d8449003e2ad4019803900ae1f6c3b2800d004e0f3c0d3825d022229643638619053a03c412d867b006203945a7806e801b0254009801d001a30d200ec01d0066008c21f8095002a001c02b87e104061f6c3b287b10012004c53a8a25079e069c12e811101e210b4010401d803e0612006c033012a00740098bb1012a005400380570fca087c3f086e70fb61dd43b282270012004c02c884b1d061c8425e8c331596232416b878d04c6003200fc0330072008c22d8095002a001c02b87e5043e1f6c3b2801d0012004c00f807700e602b405b889110aa20e40b085e118d60da403381a70ffe231406582f0801b0d6417b400b807200340188013012a0054003869d0d3e00fc311800a801b0054003869f001a1a7404a80130d46182c31d8e7900e20112011c32f0046) (ReplayFast.packedGroup 4 0xa017c6ad000500ae34b800280531b04001402780162e42012c00b0471008e005894c8043002c529401f80162bd200ec00b1775006635c8162800f001c5fd400d80060f2c001800b001a006421f800117da25f41de8605163a1a6c09d820e8033000c0008009158e00340098017198a000c005897d00022fb404a8c1f0d822ea41cc8093027629c438e861b14163a5c1f1818d07fa041c650400d80122b1c00e800d183e0064005843f1752007c12e826514e200ac5b1401f8b762d8a00cc00b184e003460f801d17522b1c45d87ed12fa007c538826503860d1402a87850f963b3c390840d1d060824192803f0032012c0f58f9b00420a6401a82fa8043165c2cc8636803f007445f803704de09ec3e3400d803a2b1c61388bf08b203ec00f8c8d14e200342e18c2304ba017200fc00b175222fc1a281bb14e100760548a0a803700040cb4017802e25a401e897c802f010c04b8bec80270f2c001400f877a000a006c6010005002e1e48002800f1b5c5bb40058bee000e04a8013000600141c28032800b007c005800706de00ac12e80048017008401480388007002400540018002004c00080091002000c01940058b5a0032000c42d0a162e540ac851700021a641e5800910fa005440083c9000a14c439781fd1e7604d405a80bb015e)) (q (ReplayFast.packedGroup 3 0x2428c8091000500260158035006200940e48039007e2d54004800b000e1aec35986b9006e18fc00b802b147a179c01682b3061d005e0158035001e1acc1a34007801e00ac01a8031006e004c0058043002e00540034017800200845388a3914c6242c36b8a46800f01340188001001a005c0258049008a001c0138023003e007409d80471c01001e0008345131a001c59640498062009402081870091011672e8e5b008a35d2026c0010211002e00587488007000c00580a68097002c0d84049801606ba021c00b1d5500fe00585dc807b0c0c0014039801628ba01bc0ef000500d6358800280671abc00140318d86) (q (ReplayFast.packedGroup 2 0x540018001000a00d4015801a8003000401780070a2e19f434284c6800f000423f4003800e000c00a801a800f00f400a800c800b005400980050082000400c40058002003c0098cfb000a00cc01880c5002215444be4005806600c401480010006004c02580490075000e0028013005600d40188025000e) (ReplayFast.packedGroup 0 0x132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31646 : (runProg 6 (evenMask 217) (s31646,get4 s31646 0) p31646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h84 h92 h93 h99 h102 h106 h108 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s31646 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4036 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z751 71),(R Z5034 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5821 u109 109),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u84 Z2707 84),(R Z7283 u108 108),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4407 u93 93) u117 117),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z905 84),(R (R Z5311 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u99 Z1847 99),Z6112,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z421 65),Z4769,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1108,Z5474,Z1108,Z1108⟩,⟨Z2083,Z6440,Z2083,Z2083⟩,Z3378⟩,⟨⟨Z577,(R Z4890 u117 117),Z577,Z577⟩,⟨(R u121 Z1277 121),(R Z5594 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2472,Z6884,Z2472,Z2472⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4120 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z787,Z5195,Z787,Z787⟩,⟨(R u92 Z1651 92),(R Z5848 u117 117),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7407 u108 108),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z311 7),Z4508,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u84 Z948 84),Z5345,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1954 102),Z6200,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R Z3069 u127 127)⟩,⟨⟨Z472,(R Z4799 u93 93),Z472,Z472⟩,⟨(R u7 Z1146 7),(R Z5495 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,(R Z6520 u108 108),Z2189,Z2189⟩,Z3441⟩,⟨⟨Z625,Z4934,Z625,Z625⟩,⟨(R Z1363 u28 28),Z5632,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2525 57),Z6959,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4248,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z811,(R (R Z5231 u93 93) u117 117),Z811,Z811⟩,⟨Z1715,(R (R Z5872 u63 63) u127 127),Z1715,Z1715⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7510 u52 52),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4679 u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z5395 u109 109),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u7 Z1993 7),(R Z6280 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3301 126)⟩,⟨⟨Z515,Z4831,Z515,Z515⟩,⟨Z1191,(R Z5525 u93 93),Z1191,Z1191⟩,⟨Z2260,(R Z6668 u52 52),Z2260,Z2260⟩,Z3501⟩,⟨⟨Z679,Z4960,Z679,Z679⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5673,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R Z2608 u122 122),(R Z7049 u108 108),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3806⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4313 u93 93),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z873,Z5280,Z873,Z873⟩,⟨(R u99 Z1794 99),Z6028,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2926,Z7784,Z2926,Z2926⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4731 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1049,(R Z5429 u93 93),Z1049,Z1049⟩,⟨(R Z2052 u38 38),Z6352,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3326⟩,⟨⟨Z548,Z4871,Z548,Z548⟩,⟨(R u84 Z1221 84),(R Z5569 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2426 u63 63),Z6748,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3550⟩,⟨⟨(R u7 Z713 7),(R Z4983 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1545 126),(R (R Z5792 u109 109) u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u99 Z2656 99),Z7190,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4067 u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z764,Z5040,Z764,Z764⟩,⟨Z1614,(R (R Z5828 u109 109) u117 117),Z1614,Z1614⟩,⟨(R u84 Z2712 84),Z7295,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4416 u93 93),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z909,(R Z5319 u109 109),Z909,Z909⟩,⟨(R u99 Z1854 99),Z6128,(R u99 Z1854 99),(R u99 Z1854 99)⟩,Z3018⟩,⟨⟨(R u65 Z428 65),Z4782,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1125,(R Z5481 u109 109),Z1125,Z1125⟩,⟨(R Z2105 u42 42),Z6460,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3386⟩,⟨⟨(R u92 Z584 92),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5619,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2500,Z6901,Z2500,Z2500⟩,Z3617⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4196,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z796,(R Z5208 u93 93),Z796,Z796⟩,⟨(R u1 Z1666 1),(R (R Z5852 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2829,(R Z7442 u52 52),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z316 7),(R Z4624 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z969 u67 67),Z5354,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u102 Z1963 102),Z6224,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u106 Z479 106),(R Z4805 u109 109),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u71 Z1161 71),(R (R Z5502 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2213 u35 35),Z6572,(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3447⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4939,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u92 Z1369 92),(R (R Z5637 u63 63) u127 127),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u121 Z2547 121),(R Z6978 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4256,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z840 65),Z5238,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5968,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7604,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4689 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1015 84),Z5405,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2012 71),Z6296,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3305 126)⟩,⟨⟨Z519,Z4835,Z519,Z519⟩,⟨Z1202,(R Z5552 u93 93),Z1202,Z1202⟩,⟨(R u46 Z2297 46),(R Z6684 u52 52),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3519⟩,⟨⟨Z689,(R (R Z4965 u63 63) u127 127),Z689,Z689⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5685 u109 109),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2613,(R Z7064 u108 108),Z2613,Z2613⟩,Z3825⟩⟩,⟨⟨⟨Z194,Z4344,Z194,Z194⟩,⟨Z884,(R (R (R Z5291 u63 63) u109 109) u127 127),Z884,Z884⟩,⟨(R u99 Z1808 99),Z6048,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2930,(R (R Z7792 u52 52) u108 108),Z2930,Z2930⟩⟩,⟨⟨(R u71 Z369 71),Z4736,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5435 u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u102 Z2059 102),Z6380,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3337⟩,⟨⟨Z555,(R (R Z4875 u63 63) u127 127),Z555,Z555⟩,⟨Z1232,(R Z5574 u93 93),Z1232,Z1232⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6775 u108 108),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3568⟩,⟨⟨(R u7 Z722 7),(R Z4987 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1554,Z5799,Z1554,Z1554⟩,⟨Z2693,(R Z7200 u52 52),Z2693,Z2693⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4092 u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z774,(R (R Z5046 u63 63) u127 127),Z774,Z774⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7309,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z293 102),Z4448,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z935,(R (R Z5326 u63 63) u127 127),Z935,Z935⟩,⟨Z1885,Z6160,Z1885,Z1885⟩,(R u57 Z3032 57)⟩,⟨⟨Z440,Z4786,Z440,Z440⟩,⟨Z1129,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1129,Z1129⟩,⟨(R u121 Z2123 121),(R Z6480 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3413⟩,⟨⟨Z599,Z4921,Z599,Z599⟩,⟨(R u92 Z1317 92),(R (R Z5624 u63 63) u127 127),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z2504 u110 110),Z6917,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4220,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z800,Z5215,Z800,Z800⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5857 u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2838,(R Z7459 u52 52),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4645 u63 63) u109 109) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1000 84),(R (R Z5362 u63 63) u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6240,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R (R Z3118 u108 108) u122 122)⟩,⟨⟨(R u106 Z485 106),Z4810,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u71 Z1169 71),(R Z5509 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2238 u108 108),Z6592,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3470⟩,⟨⟨Z654,Z4946,Z654,Z654⟩,⟨Z1393,(R (R Z5642 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2570,(R Z7005 u108 108),Z2570,Z2570⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4288,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z849 65),Z5244,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1750 102),Z5984,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2911,(R Z7656 u108 108),Z2911,Z2911⟩⟩,⟨⟨(R u7 Z341 7),(R Z4709 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1025,(R (R Z5416 u63 63) u127 127),Z1025,Z1025⟩,⟨(R u71 Z2019 71),Z6316,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3318⟩,⟨⟨Z538,(R Z4841 u109 109),Z538,Z538⟩,⟨Z1206,(R (R Z5559 u93 93) u109 109),Z1206,Z1206⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6700 u108 108),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3528⟩,⟨⟨(R Z700 u110 110),(R (R Z4971 u93 93) u109 109),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1461,Z5695,Z1461,Z1461⟩,⟨(R (R Z2637 u35 35) u52 52),Z7095,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3832⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4367 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z892 84),(R (R Z5297 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6068,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u57 Z2947 57),(R (R Z7813 u52 52) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4742,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1082,(R Z5439 u117 117),Z1082,Z1082⟩,⟨(R u102 Z2069 102),Z6400,(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3352⟩,⟨⟨Z564,(R Z4880 u109 109),Z564,Z564⟩,⟨(R u57 Z1245 57),(R (R Z5581 u93 93) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6795,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3579⟩,⟨⟨(R u71 Z736 71),Z4993,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1559,Z5804,Z1559,Z1559⟩,⟨Z2697,Z7227,Z2697,Z2697⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4107 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z780,(R Z5052 u117 117),Z780,Z780⟩,⟨Z1640,Z5838,Z1640,Z1640⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7334,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4463,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z942 u20 20),(R Z5334 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1895 u38 38),Z6180,(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R u121 Z3047 121)⟩,⟨⟨Z452,Z4792,Z452,Z452⟩,⟨(R u7 Z1139 7),Z5491,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6500,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3427⟩,⟨⟨Z615,(R Z4929 u109 109),Z615,Z615⟩,⟨Z1341,(R (R Z5628 u109 109) u117 117),Z1341,Z1341⟩,⟨(R u57 Z2512 57),Z6926,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4232,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z807,(R (R Z5221 u63 63) u127 127),Z807,Z807⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2858,(R (R Z7484 u52 52) u108 108),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z326 71),Z4668,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z5387,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u7 Z1981 7),Z6260,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3201 126)⟩,⟨⟨Z499,(R Z4821 u93 93),Z499,Z499⟩,⟨(R u71 Z1175 71),(R (R Z5517 u93 93) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2250,Z6628,Z2250,Z2250⟩,Z3489⟩,⟨⟨Z663,Z4953,Z663,Z663⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7038,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3784⟩⟩,⟨⟨⟨Z141,Z4307,Z141,Z141⟩,⟨(R u65 Z856 65),Z5252,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6012,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2921,Z7704,Z2921,Z2921⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1038,(R (R Z5423 u93 93) u109 109),Z1038,Z1038⟩,⟨Z2030,(R Z6336 u108 108),Z2030,Z2030⟩,Z3322⟩,⟨⟨(R Z544 u67 67),(R (R Z4848 u63 63) u127 127),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u84 Z1213 84),(R (R Z5563 u93 93) u109 109),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2401,Z6717,Z2401,Z2401⟩,Z3545⟩,⟨⟨(R Z704 u110 110),(R (R Z4975 u93 93) u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5704 u63 63) u117 117) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u99 Z2647 99),Z7119,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4391 u93 93) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z901 84),(R (R Z5302 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1831,(R Z6096 u52 52),Z1831,Z1831⟩,⟨(R u121 Z2957 121),(R (R Z7851 u52 52) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4747 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5447,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2073,Z6420,Z2073,Z2073⟩,Z3372⟩,⟨⟨(R Z572 u28 28),Z4886,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u121 Z1265 121),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2463,Z6855,Z2463,Z2463⟩,Z3594⟩,⟨⟨(R u71 Z745 71),Z5024,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1578 u63 63),(R (R (R Z5813 u63 63) u117 117) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u84 Z2702 84),(R Z7263 u52 52),(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4044,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z754,(R (R (R Z5035 u63 63) u109 109) u127 127),Z754,Z754⟩,⟨(R Z1604 u127 127),(R (R (R Z5822 u63 63) u109 109) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u84 Z2708 84),(R (R Z7288 u52 52) u108 108),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4408 u93 93) u117 117),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z906 84),(R (R Z5312 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u99 Z1848 99),Z6116,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z422 65),Z4771,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1114,Z5475,Z1114,Z1114⟩,⟨(R u57 Z2095 57),(R Z6444 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3382⟩,⟨⟨(R u92 Z578 92),Z4891,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R Z1282 u93 93),(R (R Z5597 u63 63) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2488,Z6885,Z2488,Z2488⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4191,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z788,Z5199,Z788,Z788⟩,⟨Z1652,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1652,Z1652⟩,⟨Z2825,(R Z7419 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4509 u63 63) u127 127),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u84 Z952 84),Z5346,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1957 102),Z6212,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3071⟩,⟨⟨(R u106 Z473 106),Z4800,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u7 Z1148 7),Z5496,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2196,Z6524,Z2196,Z2196⟩,Z3443⟩,⟨⟨Z626,(R (R Z4936 u63 63) u127 127),Z626,Z626⟩,⟨(R Z1364 u28 28),(R Z5634 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2535 121),(R Z6967 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4249 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z814 1),(R Z5232 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1728,Z5956,Z1728,Z1728⟩,⟨Z2878,Z7538,Z2878,Z2878⟩⟩,⟨⟨Z334,Z4683,Z334,Z334⟩,⟨(R u92 (R u84 Z1011 84) 92),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u7 Z1997 7),Z6284,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3302 126)⟩,⟨⟨Z516,Z4832,Z516,Z516⟩,⟨Z1196,(R Z5526 u93 93),Z1196,Z1196⟩,⟨Z2261,Z6672,Z2261,Z2261⟩,Z3503⟩,⟨⟨Z680,Z4961,Z680,Z680⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5674,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R Z2610 u122 122),Z7054,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3821⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4316 u93 93),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z881,(R (R Z5284 u63 63) u127 127),Z881,Z881⟩,⟨(R u99 Z1797 99),Z6036,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2927,(R Z7785 u52 52),Z2927,Z2927⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4732 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1072 u117 117),(R (R (R Z5430 u63 63) u93 93) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2054 u38 38),Z6356,(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3327⟩,⟨⟨Z550,(R Z4872 u117 117),Z550,Z550⟩,⟨Z1222,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1222,Z1222⟩,⟨(R Z2427 u63 63),(R Z6760 u108 108),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3563⟩,⟨⟨(R u7 Z716 7),Z4984,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1546 126),(R Z5793 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u99 Z2658 99),Z7197,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4068 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z769,(R (R Z5041 u63 63) u127 127),Z769,Z769⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2713,Z7296,Z2713,Z2713⟩⟩,⟨⟨(R u102 Z289 102),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z910,Z5320,Z910,Z910⟩,⟨Z1857,Z6136,Z1857,Z1857⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4783 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1126,(R Z5482 u109 109),Z1126,Z1126⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6464,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3388⟩,⟨⟨(R u92 Z586 92),Z4901,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5620,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6905,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3619⟩⟩,⟨⟨⟨Z35,(R Z4197 u93 93),Z35,Z35⟩,⟨Z797,Z5209,Z797,Z797⟩,⟨(R u1 Z1668 1),(R Z5853 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2831,Z7456,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4633 u109 109) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z997 84),(R Z5355 u109 109),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1966 102),(R Z6228 u52 52),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u106 Z481 106),Z4806,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u71 Z1163 71),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2214 u35 35),Z6580,(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3449⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4943,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u92 Z1372 92),Z5638,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u121 Z2548 121),(R Z6980 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3755⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4260 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z843 65),(R Z5239 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1744 102),Z5972,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7628 u52 52) u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4691 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R Z5407 u63 63) u127 127),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u71 Z2013 71),Z6300,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3306 126)⟩,⟨⟨Z526,Z4836,Z526,Z526⟩,⟨(R Z1203 u20 20),(R Z5553 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 Z2299 46),Z6688,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3521⟩,⟨⟨Z690,(R Z4966 u93 93),Z690,Z690⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2631,Z7070,Z2631,Z2631⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4355 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z885 u20 20),Z5292,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6052,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u57 Z2939 57),(R Z7793 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4737 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1076,Z5436,Z1076,Z1076⟩,⟨Z2061,Z6384,Z2061,Z2061⟩,Z3339⟩,⟨⟨Z557,(R Z4876 u109 109),Z557,Z557⟩,⟨Z1235,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1235,Z1235⟩,⟨(R Z2449 u109 109),(R Z6789 u108 108),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3569⟩,⟨⟨(R u7 Z723 7),Z4988,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1555,Z5800,Z1555,Z1555⟩,⟨Z2694,Z7203,Z2694,Z2694⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4096,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z775,(R Z5047 u117 117),Z775,Z775⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5835 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7320,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z294,Z4449,Z294,Z294⟩,⟨(R Z938 u20 20),(R Z5331 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1888,Z6168,Z1888,Z1888⟩,(R u57 Z3033 57)⟩,⟨⟨Z441,Z4787,Z441,Z441⟩,⟨(R u7 Z1132 7),Z5488,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),Z6484,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3417⟩,⟨⟨Z602,Z4922,Z602,Z602⟩,⟨(R u92 Z1326 92),(R Z5625 u109 109),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R (R Z2506 u108 108) u110 110),Z6918,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4224 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z803,Z5216,Z803,Z803⟩,⟨(R u65 Z1692 65),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2848,(R Z7464 u108 108),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z5382 u109 109),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6244,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u106 Z486 106),(R (R Z4812 u63 63) u127 127),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u71 Z1171 71),(R Z5512 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2247,(R Z6596 u52 52),Z2247,Z2247⟩,Z3471⟩,⟨⟨(R u46 Z656 46),Z4950,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u92 Z1421 92),(R Z5643 u117 117),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7007 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4291,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z851 65),(R (R Z5246 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1751 102),Z5988,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2913,(R Z7658 u52 52),Z2913,Z2913⟩⟩,⟨⟨(R u7 Z342 7),(R Z4715 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1027,(R (R Z5417 u63 63) u127 127),Z1027,Z1027⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6320,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3319⟩,⟨⟨(R Z540 u67 67),Z4842,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R Z1207 u20 20),(R (R Z5560 u93 93) u109 109),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6704 u52 52),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3530⟩,⟨⟨(R Z701 u110 110),(R Z4972 u93 93),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5696,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u99 Z2642 99),Z7107,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4369 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z894 84),Z5298,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6080,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7838 u52 52) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),Z4744,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1088,Z5440,Z1088,Z1088⟩,⟨(R u102 Z2070 102),Z6404,(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3353⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4882 u63 63) u109 109) u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u57 Z1248 57),(R (R Z5582 u93 93) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2454,Z6818,Z2454,Z2454⟩,Z3589⟩,⟨⟨(R u71 Z739 71),Z5000,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1564,(R (R Z5806 u63 63) u127 127),Z1564,Z1564⟩,⟨(R u84 Z2699 84),(R Z7234 u108 108),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4108 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z782,(R (R (R Z5053 u63 63) u117 117) u127 127),Z782,Z782⟩,⟨(R u92 Z1644 92),Z5840,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u126 Z2813 126),(R Z7351 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4465 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z943,(R (R (R Z5339 u63 63) u93 93) u127 127),Z943,Z943⟩,⟨Z1897,Z6184,Z1897,Z1897⟩,(R u121 Z3058 121)⟩,⟨⟨Z461,Z4793,Z461,Z461⟩,⟨(R u7 Z1141 7),Z5492,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6504,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3428⟩,⟨⟨Z620,Z4931,Z620,Z620⟩,⟨Z1355,(R Z5629 u109 109),Z1355,Z1355⟩,⟨(R u57 Z2515 57),(R Z6928 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4239 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z808,(R Z5222 u93 93),Z808,Z808⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5868 u63 63) u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7485 u108 108),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4669 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z5389 u63 63) u127 127),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u7 Z1986 7),Z6264,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3203 126)⟩,⟨⟨Z503,(R (R Z4822 u93 93) u117 117),Z503,Z503⟩,⟨Z1177,(R Z5518 u93 93),Z1177,Z1177⟩,⟨Z2251,Z6656,Z2251,Z2251⟩,Z3495⟩,⟨⟨(R u46 Z665 46),Z4957,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z5651 u63 63) u127 127),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7041,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3789⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4308,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z859,(R (R Z5257 u63 63) u127 127),Z859,Z859⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6016 u108 108),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2923,(R Z7725 u52 52),Z2923,Z2923⟩⟩,⟨⟨(R u71 Z362 71),Z4723,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1044,(R Z5424 u93 93),Z1044,Z1044⟩,⟨Z2035,Z6340,Z2035,Z2035⟩,Z3323⟩,⟨⟨(R Z545 u67 67),(R Z4868 u109 109),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u84 Z1215 84),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2402,Z6719,Z2402,Z2402⟩,Z3546⟩,⟨⟨Z705,(R Z4976 u93 93),Z705,Z705⟩,⟨(R u126 Z1541 126),(R (R Z5706 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u99 Z2649 99),(R Z7143 u52 52),(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3859⟩⟩,⟨⟨⟨Z247,(R (R Z4392 u93 93) u109 109),Z247,Z247⟩,⟨(R u84 Z902 84),(R Z5303 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1833,Z6100,Z1833,Z1833⟩,(R u121 Z2958 121)⟩,⟨⟨(R u1 Z405 1),Z4749,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5448,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2074,Z6428,Z2074,Z2074⟩,Z3373⟩,⟨⟨Z573,Z4887,Z573,Z573⟩,⟨(R u121 Z1270 121),Z5589,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2465 46),(R Z6861 u52 52),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3608⟩,⟨⟨(R u71 Z746 71),(R Z5025 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1579 u63 63),(R (R Z5815 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2704,(R Z7268 u108 108),Z2704,Z2704⟩,(R Z4020 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4056,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z758,Z5036,Z758,Z758⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5826 u109 109),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u84 Z2710 84),(R Z7290 u52 52),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4411 u93 93),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z907,Z5314,Z907,Z907⟩,⟨(R u99 Z1850 99),Z6120,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z424 65),Z4778,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1123,Z5476,Z1123,Z1123⟩,⟨(R u57 Z2097 57),Z6448,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3384⟩,⟨⟨(R u92 Z580 92),(R (R Z4893 u63 63) u127 127),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨Z1288,(R Z5617 u109 109),Z1288,Z1288⟩,⟨Z2489,Z6889,Z2489,Z2489⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4192,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z790,Z5202,Z790,Z790⟩,⟨Z1656,Z5850,Z1656,Z1656⟩,⟨Z2826,(R Z7430 u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4512 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z958,(R Z5348 u117 117),Z958,Z958⟩,⟨(R u102 Z1960 102),Z6216,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u106 Z476 106),Z4801,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u7 Z1149 7),(R (R Z5498 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2210 u35 35),(R Z6528 u52 52),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3445⟩,⟨⟨(R Z646 u93 93),Z4937,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1365 u28 28),Z5635,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2541 121),Z6971,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4251 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z817 1),(R Z5233 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5960,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2888,Z7567,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z335 7),Z4684,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z5397,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u71 Z2007 71),(R Z6288 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3303 126)⟩,⟨⟨Z517,Z4833,Z517,Z517⟩,⟨Z1197,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1197,Z1197⟩,⟨Z2262,(R Z6676 u108 108),Z2262,Z2262⟩,Z3505⟩,⟨⟨Z683,(R Z4962 u117 117),Z683,Z683⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5678,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R Z2611 u122 122),Z7056,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3823⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4319,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z882,(R (R Z5288 u109 109) u117 117),Z882,Z882⟩,⟨(R u99 Z1799 99),Z6040,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2928,Z7788,Z2928,Z2928⟩⟩,⟨⟨(R u71 Z367 71),Z4734,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5431,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2055,Z6360,Z2055,Z2055⟩,Z3333⟩,⟨⟨Z551,Z4873,Z551,Z551⟩,⟨Z1223,(R Z5572 u93 93),Z1223,Z1223⟩,⟨Z2432,Z6761,Z2432,Z2432⟩,Z3564⟩,⟨⟨(R u7 Z719 7),Z4985,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1547 u93 93),(R (R (R Z5795 u63 63) u109 109) u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u99 Z2659 99),(R Z7198 u108 108),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4069,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z770,(R Z5043 u117 117),Z770,Z770⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5832 u109 109) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2735,(R Z7303 u108 108),Z2735,Z2735⟩⟩,⟨⟨(R u102 Z291 102),Z4435,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z915,Z5321,Z915,Z915⟩,⟨(R Z1870 u108 108),Z6148,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z431 65),Z4784,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1127,(R (R Z5484 u109 109) u117 117),Z1127,Z1127⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6472,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3390⟩,⟨⟨(R u92 Z589 92),(R (R Z4902 u63 63) u127 127),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5621 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6913 u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4200 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z798,Z5213,Z798,Z798⟩,⟨(R u1 Z1677 1),Z5854,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2832,(R Z7457 u108 108),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4636 u109 109) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u92 (R u84 Z998 84) 92),Z5357,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6232,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u92 Z3106 92)⟩,⟨⟨(R u106 Z482 106),Z4807,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u71 Z1165 71),(R (R Z5507 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u99 Z2232 99),Z6584,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3452⟩,⟨⟨Z652,(R Z4944 u109 109),Z652,Z652⟩,⟨(R u92 Z1373 92),(R Z5639 u117 117),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R Z2556 u117 117),Z6983,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4263,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z845 65),Z5240,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1746 106),Z5976,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2909,Z7634,Z2909,Z2909⟩⟩,⟨⟨(R u7 Z339 7),(R Z4693 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1019 84),(R (R Z5411 u63 63) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6304,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R Z3315 u127 127)⟩,⟨⟨Z529,(R (R Z4837 u63 63) u127 127),Z529,Z529⟩,⟨(R Z1204 u20 20),(R (R Z5555 u93 93) u117 117),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u46 Z2304 46),(R Z6692 u108 108),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3522⟩,⟨⟨Z692,(R Z4967 u93 93),Z692,Z692⟩,⟨(R u92 Z1443 92),Z5691,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z7078 u108 108),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4356 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z887 u20 20),Z5293,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6056,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u57 Z2941 57),(R Z7796 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z386,Z4738,Z386,Z386⟩,⟨Z1077,Z5437,Z1077,Z1077⟩,⟨(R u102 Z2067 102),Z6392,(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3341⟩,⟨⟨Z559,(R Z4877 u109 109),Z559,Z559⟩,⟨(R u57 Z1239 57),(R (R Z5577 u93 93) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6791 u52 52),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3570⟩,⟨⟨(R u7 Z725 7),Z4989,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1556,(R (R Z5801 u63 63) u127 127),Z1556,Z1556⟩,⟨Z2695,(R Z7211 u108 108),Z2695,Z2695⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4099,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z777,(R (R Z5050 u63 63) u127 127),Z777,Z777⟩,⟨(R u92 Z1637 92),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7328 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4456 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z940 u20 20),(R (R Z5332 u93 93) u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1893 u38 38),Z6172,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u57 Z3034 57)⟩,⟨⟨Z443,Z4790,Z443,Z443⟩,⟨(R u7 Z1135 7),Z5489,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u106 Z2171 106),(R Z6488 u52 52),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3422⟩,⟨⟨Z605,Z4924,Z605,Z605⟩,⟨(R u92 Z1328 92),(R Z5626 u109 109),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2507,Z6920,Z2507,Z2507⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4228,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z805,Z5217,Z805,Z805⟩,⟨(R u65 Z1694 65),(R (R Z5861 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2850 u63 63),(R Z7475 u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1002 84),Z5383,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6248,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u126 Z3197 126)⟩,⟨⟨Z487,(R (R Z4818 u93 93) u109 109),Z487,Z487⟩,⟨(R u71 Z1172 71),(R (R Z5513 u93 93) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2248,Z6600,Z2248,Z2248⟩,Z3472⟩,⟨⟨Z657,(R (R Z4951 u63 63) u127 127),Z657,Z657⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5646 u63 63) u127 127),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7032 u52 52) u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4292,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z853 65),Z5249,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u106 Z1752 106),Z5996,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2914,(R (R Z7683 u52 52) u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z343 7),(R Z4716 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1028,(R Z5418 u93 93),Z1028,Z1028⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6328,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3320⟩,⟨⟨(R Z541 u67 67),Z4843,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u84 Z1209 84),(R (R Z5561 u93 93) u109 109),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6708,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3531⟩,⟨⟨(R Z702 u110 110),(R Z4973 u93 93),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5697 u63 63) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u99 Z2645 99),Z7109,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4371 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z897,(R Z5299 u117 117),Z897,Z897⟩,⟨Z1818,Z6084,Z1818,Z1818⟩,⟨(R u121 Z2954 121),(R (R Z7844 u52 52) u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4745,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5442 u63 63) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z2071 102),Z6408,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3355⟩,⟨⟨(R Z570 u28 28),Z4883,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u57 Z1253 57),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2459,(R Z6837 u52 52),Z2459,Z2459⟩,Z3591⟩,⟨⟨(R u71 Z740 71),(R (R Z5001 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1574,(R Z5807 u117 117),Z1574,Z1574⟩,⟨Z2700,(R Z7261 u108 108),Z2700,Z2700⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4116,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z783,Z5054,Z783,Z783⟩,⟨Z1646,Z5841,Z1646,Z1646⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7366 u108 108),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4467 u63 63) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z945 84),Z5343,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6188,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z462 u42 42),(R Z4795 u117 117),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u7 Z1143 7),(R (R Z5493 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6512,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3433⟩,⟨⟨Z621,Z4932,Z621,Z621⟩,⟨Z1358,(R Z5630 u109 109),Z1358,Z1358⟩,⟨(R u57 Z2518 57),Z6934,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4240 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z809,(R (R Z5227 u93 93) u109 109),Z809,Z809⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7489,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4671 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5390 u109 109),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u7 Z1987 7),Z6272,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3208 126)⟩,⟨⟨Z512,(R (R (R Z4825 u63 63) u93 93) u127 127),Z512,Z512⟩,⟨Z1182,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1182,Z1182⟩,⟨Z2252,(R Z6660 u108 108),Z2252,Z2252⟩,Z3498⟩,⟨⟨(R u46 Z670 46),(R Z4958 u109 109),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5652 u63 63) u127 127),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2589,Z7044,Z2589,Z2589⟩,Z3803⟩⟩,⟨⟨⟨Z163,(R (R Z4309 u63 63) u127 127),Z163,Z163⟩,⟨Z864,(R Z5277 u109 109),Z864,Z864⟩,⟨(R u102 Z1757 102),Z6020,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2924,(R (R Z7728 u52 52) u108 108),Z2924,Z2924⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4725 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1046,(R Z5425 u93 93),Z1046,Z1046⟩,⟨Z2036,(R Z6344 u52 52),Z2036,Z2036⟩,Z3324⟩,⟨⟨Z546,Z4869,Z546,Z546⟩,⟨(R u84 Z1219 84),(R Z5566 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2423,Z6720,Z2423,Z2423⟩,Z3547⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1542 126),(R (R Z5707 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u99 Z2651 99),Z7176,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3860⟩⟩,⟨⟨⟨Z259,(R Z4396 u93 93),Z259,Z259⟩,⟨(R u84 Z903 84),(R (R Z5306 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1836,Z6104,Z1836,Z1836⟩,(R u121 Z2959 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4750 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1103,(R (R Z5453 u63 63) u127 127),Z1103,Z1103⟩,⟨Z2076,Z6432,Z2076,Z2076⟩,Z3375⟩,⟨⟨Z574,(R (R Z4888 u63 63) u127 127),Z574,Z574⟩,⟨(R u121 Z1271 121),Z5591,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2467 46),(R Z6876 u52 52),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3609⟩,⟨⟨(R u71 Z748 71),(R (R Z5028 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5816 u63 63) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u84 Z2705 84),Z7269,(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4064,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z759,(R Z5038 u117 117),Z759,Z759⟩,⟨Z1606,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1606,Z1606⟩,⟨(R u84 Z2711 84),Z7293,(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨Z287,(R Z4415 u93 93),Z287,Z287⟩,⟨Z908,Z5318,Z908,Z908⟩,⟨(R u99 Z1851 99),Z6124,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨(R u65 Z427 65),(R Z4780 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1124,(R (R Z5480 u63 63) u127 127),Z1124,Z1124⟩,⟨(R u57 Z2099 57),Z6452,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3385⟩,⟨⟨Z583,(R Z4894 u117 117),Z583,Z583⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5618,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2490,Z6892,Z2490,Z2490⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4195,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z791,(R (R Z5207 u63 63) u127 127),Z791,Z791⟩,⟨Z1659,(R (R Z5851 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2828,(R Z7440 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4619 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z961,(R (R Z5351 u63 63) u127 127),Z961,Z961⟩,⟨(R u102 Z1962 102),(R Z6220 u108 108),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z478,Z4804,Z478,Z478⟩,⟨(R u71 Z1158 71),Z5500,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2212,Z6532,Z2212,Z2212⟩,Z3446⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4938 u93 93),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u92 Z1368 92),Z5636,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R u121 Z2542 121),Z6973,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4252 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1740 106),Z5964,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7603 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4687,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R (R Z5402 u63 63) u127 127),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6292,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u126 Z3304 126)⟩,⟨⟨Z518,(R Z4834 u117 117),Z518,Z518⟩,⟨Z1198,(R (R Z5551 u93 93) u109 109),Z1198,Z1198⟩,⟨(R u46 Z2296 46),Z6680,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3517⟩,⟨⟨Z684,Z4963,Z684,Z684⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5679 u63 63) u127 127),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R Z2612 u122 122),Z7057,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3824⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4340 u109 109),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z883,(R Z5289 u109 109),Z883,Z883⟩,⟨(R u99 Z1805 99),Z6044,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2929,(R Z7791 u108 108),Z2929,Z2929⟩⟩,⟨⟨(R u71 Z368 71),Z4735,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5434,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u102 Z2058 102),Z6368,(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3335⟩,⟨⟨Z553,Z4874,Z553,Z553⟩,⟨Z1224,(R (R Z5573 u93 93) u117 117),Z1224,Z1224⟩,⟨Z2434,(R Z6762 u52 52),Z2434,Z2434⟩,Z3566⟩,⟨⟨(R u7 Z720 7),Z4986,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,Z5796,Z1553,Z1553⟩,⟨Z2661,Z7199,Z2661,Z2661⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4088,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z771,Z5044,Z771,Z771⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5833 u109 109) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7308,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z292 102),Z4447,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z917,(R Z5323 u117 117),Z917,Z917⟩,⟨Z1871,Z6152,Z1871,Z1871⟩,(R u57 Z3022 57)⟩,⟨⟨Z436,(R Z4785 u93 93),Z436,Z436⟩,⟨Z1128,(R Z5485 u109 109),Z1128,Z1128⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6476,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3412⟩,⟨⟨(R Z594 u108 108),(R (R Z4903 u63 63) u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u92 Z1315 92),Z5622,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6914,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4203,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z799,(R Z5214 u109 109),Z799,Z799⟩,⟨(R u1 Z1678 1),(R (R Z5856 u63 63) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2837,Z7458,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z320 71),(R Z4644 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z999 84),Z5361,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6236,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u92 Z3115 92)⟩,⟨⟨(R u106 Z484 106),Z4808,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u71 Z1167 71),(R (R Z5508 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u99 Z2233 99),(R Z6588 u108 108),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3469⟩,⟨⟨Z653,Z4945,Z653,Z653⟩,⟨Z1384,Z5640,Z1384,Z1384⟩,⟨Z2560,(R Z6990 u52 52),Z2560,Z2560⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4284 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z847 65),(R Z5243 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5980,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2910,(R Z7641 u52 52),Z2910,Z2910⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4707 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1023,(R (R (R Z5414 u63 63) u117 117) u127 127),Z1023,Z1023⟩,⟨(R u71 Z2018 71),Z6308,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3317⟩,⟨⟨Z535,Z4840,Z535,Z535⟩,⟨(R Z1205 u20 20),(R (R (R Z5558 u63 63) u93 93) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2310,(R (R Z6696 u52 52) u108 108),Z2310,Z2310⟩,Z3524⟩,⟨⟨Z695,(R Z4970 u93 93),Z695,Z695⟩,⟨Z1458,(R (R Z5692 u63 63) u127 127),Z1458,Z1458⟩,⟨(R Z2635 u52 52),Z7083,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4364,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z891 84),Z5296,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6060,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u57 Z2946 57),(R Z7810 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z387,Z4739,Z387,Z387⟩,⟨Z1079,Z5438,Z1079,Z1079⟩,⟨(R u102 Z2068 102),(R Z6396 u52 52),(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3351⟩,⟨⟨Z561,(R Z4878 u109 109),Z561,Z561⟩,⟨(R u57 Z1242 57),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6794,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3572⟩,⟨⟨(R u71 Z733 71),(R (R Z4990 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1558,Z5802,Z1558,Z1558⟩,⟨(R u84 Z2696 84),(R Z7223 u108 108),(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R Z3958 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4105 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z779,(R Z5051 u117 117),Z779,Z779⟩,⟨(R u92 Z1638 92),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u126 Z2809 126),Z7332,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z303 7),Z4457,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z941 u20 20),(R Z5333 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1894 u38 38),Z6176,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u121 Z3046 121)⟩,⟨⟨Z446,(R Z4791 u109 109),Z446,Z446⟩,⟨(R u7 Z1137 7),(R Z5490 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z6492,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3425⟩,⟨⟨Z609,Z4928,Z609,Z609⟩,⟨(R Z1339 u122 122),(R Z5627 u109 109),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u57 Z2509 57),Z6921,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4231,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z806,(R Z5218 u117 117),Z806,Z806⟩,⟨(R u65 Z1695 65),(R (R Z5862 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2851 u63 63),(R Z7479 u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4660 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1003 84),Z5384,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1977,Z6252,Z1977,Z1977⟩,(R u126 Z3199 126)⟩,⟨⟨Z493,(R Z4820 u93 93),Z493,Z493⟩,⟨(R u71 Z1174 71),(R Z5514 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2249,Z6620,Z2249,Z2249⟩,Z3488⟩,⟨⟨(R u46 Z659 46),(R Z4952 u93 93),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u92 Z1423 92),(R Z5647 u117 117),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7037,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4300 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z854 65),(R Z5250 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1753 106),Z6008,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2920,(R Z7703 u52 52),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1032,(R Z5422 u93 93),Z1032,Z1032⟩,⟨(R u71 Z2023 71),Z6332,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3321⟩,⟨⟨(R Z543 u67 67),Z4847,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1212,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1212,Z1212⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z6712 u52 52),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3534⟩,⟨⟨(R Z703 u110 110),(R Z4974 u93 93),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5701 u63 63) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2646,(R Z7114 u108 108),Z2646,Z2646⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4388 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z899,Z5300,Z899,Z899⟩,⟨Z1829,Z6092,Z1829,Z1829⟩,⟨(R u121 Z2956 121),(R (R Z7849 u52 52) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4746,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5445,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z2072 102),Z6416,(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3357⟩,⟨⟨(R Z571 u28 28),(R Z4885 u117 117),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u57 Z1254 57),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2461,(R Z6852 u108 108),Z2461,Z2461⟩,Z3593⟩,⟨⟨(R u71 Z742 71),Z5023,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1577 u63 63),(R (R Z5810 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u84 Z2701 84),Z7262,(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4119 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z785,(R (R Z5056 u63 63) u127 127),Z785,Z785⟩,⟨(R u92 Z1649 92),(R (R Z5842 u63 63) u127 127),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u126 Z2816 126),(R (R Z7393 u52 52) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4488,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z947 84),(R Z5344 u109 109),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u102 Z1951 102),Z6192,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u106 Z470 106),(R (R Z4798 u63 63) u127 127),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u7 Z1145 7),Z5494,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z6516,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3437⟩,⟨⟨Z623,(R Z4933 u117 117),Z623,Z623⟩,⟨Z1361,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1361,Z1361⟩,⟨(R u57 Z2524 57),(R Z6942 u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4247,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z810,(R Z5229 u93 93),Z810,Z810⟩,⟨Z1712,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1712,Z1712⟩,⟨(R (R Z2875 u117 117) u127 127),Z7503,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4672 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1008 84),(R Z5391 u109 109),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1992 7),Z6276,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,⟨⟨Z514,(R Z4830 u109 109),Z514,Z514⟩,⟨Z1184,(R Z5523 u93 93),Z1184,Z1184⟩,⟨Z2259,Z6664,Z2259,Z2259⟩,Z3500⟩,⟨⟨(R Z673 u30 30),Z4959,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u92 Z1430 92),(R Z5672 u109 109),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R Z2607 u122 122),Z7047,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3805⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4311 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z871,Z5279,Z871,Z871⟩,⟨(R u106 Z1758 106),(R Z6024 u52 52),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2925,(R Z7783 u108 108),Z2925,Z2925⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4729 u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1047,(R (R Z5427 u93 93) u117 117),Z1047,Z1047⟩,⟨Z2047,Z6348,Z2047,Z2047⟩,Z3325⟩,⟨⟨Z547,Z4870,Z547,Z547⟩,⟨(R u84 Z1220 84),(R (R Z5568 u93 93) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2425 u63 63),(R Z6744 u108 108),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3548⟩,⟨⟨(R u7 Z710 7),Z4982,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1544 126),(R Z5790 u109 109),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u99 Z2655 99),(R Z7184 u108 108),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3861⟩⟩,⟨⟨⟨Z268,(R Z4399 u93 93),Z268,Z268⟩,⟨(R u84 Z904 84),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u99 Z1845 99),Z6108,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u65 Z418 65),Z4768,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1105,(R Z5473 u109 109),Z1105,Z1105⟩,⟨Z2081,(R Z6436 u108 108),Z2081,Z2081⟩,Z3376⟩,⟨⟨(R u92 Z575 92),Z4889,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u121 Z1276 121),Z5592,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2469 46),(R (R Z6879 u52 52) u108 108),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3610⟩,⟨⟨(R u71 Z749 71),(R Z5030 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5817 u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2706,Z7280,Z2706,Z2706⟩,Z4028⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31646 ok31646)
