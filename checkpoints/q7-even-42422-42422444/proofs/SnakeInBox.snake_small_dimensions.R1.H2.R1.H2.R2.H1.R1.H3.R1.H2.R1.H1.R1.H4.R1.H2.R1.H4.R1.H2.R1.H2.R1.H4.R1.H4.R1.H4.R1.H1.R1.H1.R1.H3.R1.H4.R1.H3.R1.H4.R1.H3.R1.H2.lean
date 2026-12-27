import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def s27427 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8412526029114077249560) (lf 57349) (lf 57349)) (node (lf 12416589989) (lf 900819986804178998) (lf 12416589989) (lf 12416589989)) (node (lf 5302214727) (lf 7674566187574735667212) (lf 5302214727) (lf 5302214727)) (lf 3293449)) (node (node (lf 10537246853) (lf 8412490002516081475612) (lf 10537246853) (lf 10537246853)) (node (lf 12148170915) (lf 1116998268757999680) (lf 12148170915) (lf 12148170915)) (node (lf 12913153249393756520526) (lf 8191093047033168429088) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3522871)) (node (node (lf 18143619751945) (lf 8634103132980131954716) (lf 18143619751945) (lf 18143619751945)) (node (lf 1548469) (lf 1035953265466703958) (lf 1548469) (lf 1548469)) (node (lf 1621361843396968520) (lf 891820490707484740) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3359091)) (node (node (lf 53328528777241) (lf 819754094670823476) (lf 53328528777241) (lf 53328528777241)) (node (lf 13490495621) (lf 6272523563778688778248) (lf 13490495621) (lf 13490495621)) (lf 974899) (lf 1116992771199516683))) (node (node (node (lf 1335443) (lf 8855301930079440338968) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 8634058111277509328950) (lf 1417261) (lf 1417261)) (node (lf 5839151123) (lf 828744804740546580) (lf 5839151123) (lf 5839151123)) (lf 3277077)) (node (node (lf 5435957257) (lf 7379517370382741323804) (lf 5435957257) (lf 5435957257)) (node (lf 846777897163571364) (lf 109957605933128) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15369789635) (lf 909828290536620064) (lf 15369789635) (lf 15369789635)) (lf 3211591)) (node (node (lf 12416393353) (lf 7379508371979579588652) (lf 12416393353) (lf 12416393353)) (node (lf 1581247) (lf 119855223930970) (lf 1581247) (lf 1581247)) (node (lf 1062978719843958954) (lf 8781587036667273412678) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3408255)) (node (node (lf 2885984291) (lf 8412616116499787612212) (lf 2885984291) (lf 2885984291)) (node (lf 126457260597442) (lf 7305658325498614562824) (lf 126457260597442) (lf 126457260597442)) (lf 8121147447) (lf 1026940568519524359))) (node (node (node (lf 10000343173) (lf 1080947480969527320) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 9150620988537844842550) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12618104422856248672278) (lf 7674701299961603538964) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178785)) (node (node (lf 7748434236364146507923) (lf 9150449837458353291292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 1053952271081799752) (lf 135802102669463) (lf 135802102669463)) (node (lf 125909249589412) (lf 8191237164420267802660) (lf 125909249589412) (lf 125909249589412)) (lf 3424599)) (node (node (lf 2214830107) (lf 8412616112101741101100) (lf 2214830107) (lf 2214830107)) (node (lf 9445602264933595545760) (lf 1035953265466703968) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 69826572574767) (lf 1026906483658555403)) (node (node (lf 10773348923200854310916) (lf 8634058110177997701172) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027399367) (lf 8781541966586139164680) (lf 14027399367) (lf 14027399367)) (lf 2105581) (lf 1117018059967332363))) (node (node (node (lf 9740205138888510980100) (lf 8855464059666025971736) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416605713) (lf 1026926274868330560) (lf 35737416605713) (lf 35737416605713)) (node (lf 122060489244826) (lf 6494019608349008805910) (lf 122060489244826) (lf 122060489244826)) (lf 3440941)) (node (node (lf 10537312389) (lf 1080949679992782876) (lf 10537312389) (lf 10537312389)) (node (lf 106115288703129) (lf 9150666034429723279432) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108016365720846502) (lf 7305703380186586021930) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211625)) (node (node (lf 846764701413228692) (lf 981879285223211052) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 14161633475) (lf 9150621013826612281444) (lf 14161633475) (lf 14161633475)) (lf 7584210993) (lf 1116987273641295883)) (node (node (lf 10846928735012479320070) (lf 8855473082258443518004) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027415749) (lf 8781316788803793485836) (lf 14027415749) (lf 14027415749)) (lf 3195139) (lf 702645111196188696)))) (node (node (node (node (lf 548869) (lf 810731504266543128) (lf 548869) (lf 548869)) (node (lf 101166882275492) (lf 8486403093894271664182) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449731143) (lf 7453232280287582666764) (lf 7449731143) (lf 7449731143)) (lf 3244301)) (node (node (lf 139271) (lf 9150359765465805717532) (lf 139271) (lf 139271)) (node (lf 12282388627) (lf 8855464081656258527296) (lf 12282388627) (lf 12282388627)) (node (lf 53332689952801) (lf 8191102054232423186464) (lf 53332689952801) (lf 53332689952801)) (lf 3350935)) (node (node (lf 1261025489527668744) (lf 8634112140179386712092) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12953559213) (lf 1053968763756265558) (lf 12953559213) (lf 12953559213)) (node (lf 61030076801099) (lf 936857586492899398) (lf 61030076801099) (lf 61030076801099)) (lf 3252619)) (node (node (lf 53330676293657) (lf 8855256909476329340980) (lf 53330676293657) (lf 53330676293657)) (node (lf 15369543813) (lf 7674512142180183867400) (lf 15369543813) (lf 15369543813)) (lf 1666396739890462770) (lf 1026926274868150283))) (node (node (node (lf 1089541) (lf 8043681219631762702360) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 1026920777310273590) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728707) (lf 7674566191972782178324) (lf 1728707) (lf 1728707)) (lf 3277079)) (node (node (lf 1543675923) (lf 8486322014807327686684) (lf 1543675923) (lf 1543675923)) (node (lf 846777897163456660) (lf 1080973869248593992) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 15504007331) (lf 7305793446681575456800) (lf 15504007331) (lf 15504007331)) (lf 3342663)) (node (node (lf 10404368996933625331722) (lf 7379517379178834346028) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 35738356162593) (lf 9150612001129799385178) (lf 35738356162593) (lf 35738356162593)) (lf 15906726061) (lf 3539327)) (node (node (lf 12013838499) (lf 9150485879449511854132) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 855785093397463048) (lf 44535120453701) (lf 44535120453701)) (lf 7986798679) (lf 1117012562409111563))) (node (node (node (lf 11074117765) (lf 8486484142194890063896) (lf 11074117765) (lf 11074117765)) (node (lf 3288719399) (lf 1080963974583681078) (lf 3288719399) (lf 3288719399)) (node (lf 1646745) (lf 8191291198819703324692) (lf 1646745) (lf 1646745)) (lf 3195173)) (node (node (lf 29139004497941) (lf 900805693824106524) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076626847213796245654) (lf 8486529204579442917448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7449927751) (lf 828759099599880230) (lf 7449927751) (lf 7449927751)) (lf 3277151)) (node (node (lf 2214830093) (lf 900814491930394668) (lf 2214830093) (lf 2214830093)) (node (lf 1597507) (lf 125352782102624) (lf 1597507) (lf 1597507)) (lf 69826438291535) (lf 1116978477548142603)) (node (node (lf 15369281699) (lf 1026919677798645812) (lf 15369281699) (lf 15369281699)) (node (lf 114912455598217) (lf 5903624713299868942348) (lf 114912455598217) (lf 114912455598217)) (lf 69826438225983) (lf 1117019159478976523))) (node (node (node (lf 13490004101) (lf 9150620972045170425880) (lf 13490004101) (lf 13490004101)) (node (lf 11216124835161333678096) (lf 105561572687936) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 745501) (lf 891813891356016662) (lf 745501) (lf 745501)) (lf 3211569)) (node (node (lf 1237015) (lf 8486484144393913319452) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 1026940568519524438) (lf 12953526425) (lf 12953526425)) (node (lf 7584145509) (lf 7305793452179133595690) (lf 7584145509) (lf 7584145509)) (lf 3391851)) (node (node (lf 1319067) (lf 1080958476085887020) (lf 1319067) (lf 1319067)) (node (lf 1459205866317692932) (lf 9150666049822886068324) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 132507192107217) (lf 900818886352863243)) (node (node (lf 88859811120685952352403462) (lf 9150639001836842729524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906463885) (lf 6272568601973985820684) (lf 15906463885) (lf 15906463885)) (lf 3293443) (lf 8855139800492854706200)))) (node (node (node (node (lf 548875) (lf 8486322012608304431128) (lf 548875) (lf 548875)) (node (lf 101166882259080) (lf 981884780365398070) (lf 101166882259080) (lf 101166882259080)) (node (lf 12396644407632502259728) (lf 7305676342096147333132) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3162383)) (node (node (lf 647215) (lf 8043591149838238384156) (lf 647215) (lf 647215)) (node (lf 169328347856932) (lf 9150620994035402981440) (lf 169328347856932) (lf 169328347856932)) (node (lf 6913040483) (lf 8191120068630932701216) (lf 6913040483) (lf 6913040483)) (lf 3473729)) (node (node (lf 12416393367) (lf 8855491083462813499420) (lf 12416393367) (lf 12416393367)) (node (lf 12684992669) (lf 128651317035094) (lf 12684992669) (lf 12684992669)) (node (lf 1630363545428901930) (lf 999913478834339920) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3449251)) (node (node (lf 10625756967207516209176) (lf 864790090944610356) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 56630687899719) (lf 828750301493461000) (lf 56630687899719) (lf 56630687899719)) (lf 1859795) (lf 1026930672914726923))) (node (node (node (lf 4630585349) (lf 8633977029991542095896) (lf 4630585349) (lf 4630585349)) (node (lf 1351106279510409228) (lf 1116992771199860790) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1728709) (lf 7674593213570546450452) (lf 1728709) (lf 1728709)) (lf 3490073)) (node (node (lf 5570224147) (lf 7379562406379015110684) (lf 5570224147) (lf 5570224147)) (node (lf 11437260579116744491030) (lf 8412697192288196706376) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1876069) (lf 828753601907441700) (lf 1876069) (lf 1876069)) (lf 3260747)) (node (node (lf 10537361555) (lf 7379562415175108132908) (lf 10537361555) (lf 10537361555)) (node (lf 1441187619047604256) (lf 9150621008329054142554) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1941733) (lf 83569326358539)) (node (node (lf 15235113123) (lf 1026919677798563892) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453641) (lf 999900281473581064) (lf 44535120453641) (lf 44535120453641)) (lf 16712130743) (lf 126450683084811))) (node (node (node (lf 13221798021) (lf 981868290106933272) (lf 13221798021) (lf 13221798021)) (node (lf 4228243499) (lf 8412616123096857378880) (lf 4228243499) (lf 4228243499)) (node (lf 1794139) (lf 6493974572352735019030) (lf 1794139) (lf 1794139)) (lf 3227943)) (node (node (lf 10537312403) (lf 8855337961075482624028) (lf 10537312403) (lf 10537312403)) (node (lf 12416639157) (lf 1026930674659786824) (lf 12416639157) (lf 12416639157)) (node (lf 61029808136231) (lf 891813892429758502) (lf 61029808136231) (lf 61029808136231)) (lf 3408225)) (node (node (lf 88521223397517) (lf 1053936877918928940) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570650179) (lf 126452293746784) (lf 5570650179) (lf 5570650179)) (lf 132507192090855) (lf 864785690750451723)) (node (node (lf 15369347237) (lf 1116991671688233012) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 6493920523659648335884) (lf 1663051) (lf 1663051)) (lf 1720444884026638398) (lf 128651317035019))) (node (node (node (lf 221195) (lf 1053925884144992280) (lf 221195) (lf 221195)) (node (lf 16174817457) (lf 8634058116775067467840) (lf 16174817457) (lf 16174817457)) (node (lf 53332690034775) (lf 828750302701420570) (lf 53332690034775) (lf 53332690034775)) (lf 3391797)) (node (node (lf 10256777044238822162438) (lf 981870489130188828) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12684976283) (lf 1117012562409111638) (lf 12684976283) (lf 12684976283)) (node (lf 7584145481) (lf 936849889374634032) (lf 7584145481) (lf 7584145481)) (lf 3285391)) (node (node (lf 1269911) (lf 9150611975841031946284) (lf 1269911) (lf 1269911)) (node (lf 13490495683) (lf 9150666050922397696102) (lf 13490495683) (lf 13490495683)) (lf 132507057660081) (lf 1080962874132037643)) (node (node (lf 127005875298467) (lf 1116991672091082804) (lf 127005875298467) (lf 127005875298467)) (node (lf 114362766885004) (lf 6272586616372495335436) (lf 114362766885004) (lf 114362766885004)) (lf 3482023) (lf 7379472332187444281368)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864774697781821464) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234467) (lf 100064014549046) (lf 11611234467) (lf 11611234467)) (node (lf 16107839688) (lf 7305766414088694906892) (lf 16107839688) (lf 16107839688)) (lf 3293455)) (node (node (lf 3288473613) (lf 8633886960198017777692) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740197) (lf 9150666030031676768320) (lf 101716973740197) (lf 101716973740197)) (node (lf 7181459523) (lf 8191147090228696973344) (lf 7181459523) (lf 7181459523)) (lf 3195205)) (node (node (lf 10268876937) (lf 1080949680932519964) (lf 10268876937) (lf 10268876937)) (node (lf 69823350956079) (lf 1035947767908532314) (lf 69823350956079) (lf 69823350956079)) (node (lf 131407411765419) (lf 7674737355146901635140) (lf 131407411765419) (lf 131407411765419)) (lf 3219847)) (node (node (lf 106113677893785) (lf 8855301945472603127860) (lf 106113677893785) (lf 106113677893785)) (node (lf 98531217821735768226848774) (lf 6272631650169745866760) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2023543) (lf 125351037157387))) (node (node (node (lf 2483200005) (lf 981868287690981400) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125901) (lf 8855464076158700388406) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232641470487) (lf 882806691967041556) (lf 52232641470487) (lf 52232641470487)) (lf 3277083)) (node (node (lf 14161191059) (lf 8412580074508629049372) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503480342) (lf 9150566955237920948296) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 125909316706469) (lf 936849888569327652) (lf 125909316706469) (lf 125909316706469)) (lf 3260753)) (node (node (lf 14698111123) (lf 8855301941074556616748) (lf 14698111123) (lf 14698111123)) (node (lf 106115557105825) (lf 1053962168028708954) (lf 106115557105825) (lf 106115557105825)) (lf 62129856929895) (lf 864776894657298443)) (node (node (lf 55528894275619) (lf 98964502921268) (lf 55528894275619) (lf 55528894275619)) (node (lf 4899512329) (lf 7305793433487435923464) (lf 4899512329) (lf 4899512329)) (lf 25233924214) (lf 8456503307))) (node (node (node (lf 581639) (lf 1080947480969609240) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 9150485886046581620800) (lf 7449600047) (lf 7449600047)) (node (lf 12765570287405265141786) (lf 6493992586751244533782) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195179)) (node (node (lf 10537345173) (lf 85768350122012) (lf 10537345173) (lf 10537345173)) (node (lf 136902151184567) (lf 1035937873914544200) (lf 136902151184567) (lf 136902151184567)) (node (lf 135805726941383) (lf 1071957877524906022) (lf 135805726941383) (lf 135805726941383)) (lf 3539297)) (node (node (lf 103914654638229) (lf 8412697176895033917484) (lf 103914654638229) (lf 103914654638229)) (node (lf 15235326147) (lf 1117024657037197408) (lf 15235326147) (lf 15235326147)) (lf 16108085478) (lf 1026915279751708683)) (node (node (lf 8412526040113556504708) (lf 8855464075059188760628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15772246211) (lf 7305577262904345001996) (lf 15772246211) (lf 15772246211)) (lf 17248952513) (lf 6641530511643681980440))) (node (node (node (lf 80999653353768227677749252) (lf 7084324429206577840156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3557187619) (lf 1026926274868412480) (lf 3557187619) (lf 3557187619)) (node (lf 52232909938767) (lf 936849887898239002) (lf 52232909938767) (lf 52232909938767)) (lf 3522869)) (node (node (lf 1253401) (lf 1080949679992864796) (lf 1253401) (lf 1253401)) (node (lf 104466222497946) (lf 128649974775894) (lf 104466222497946) (lf 104466222497946)) (node (lf 8121000009) (lf 882809992917844030) (lf 8121000009) (lf 8121000009)) (lf 3408241)) (node (node (lf 1826967) (lf 1080958477025542188) (lf 1826967) (lf 1826967)) (node (lf 15369543875) (lf 1117021358905032810) (lf 15369543875) (lf 15369543875)) (lf 1085498367919390896) (lf 100062001020939)) (node (node (lf 11208532105) (lf 8412580088802280210486) (lf 11208532105) (lf 11208532105)) (node (lf 5436465227) (lf 8781343810401557757964) (lf 5436465227) (lf 5436465227)) (lf 3178761) (lf 6715425574329711493144))))) (node (node (node (node (node (lf 90117) (lf 8486313005409049673752) (lf 90117) (lf 90117)) (node (lf 11879620745) (lf 8043681236124437119030) (lf 11879620745) (lf 11879620745)) (node (lf 6375989323) (lf 8191075021639542636556) (lf 6375989323) (lf 6375989323)) (lf 3326217)) (node (node (lf 11610988677) (lf 8486276978811053899804) (lf 11610988677) (lf 11610988677)) (node (lf 12148170899) (lf 105561572769856) (lf 12148170899) (lf 12148170899)) (node (lf 1827034) (lf 828753601639006240) (lf 1827034) (lf 1827034)) (lf 3211583)) (node (node (lf 1261025489527685140) (lf 8855464061865049227292) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1548461) (lf 1080989262411497558) (lf 1548461) (lf 1548461)) (node (lf 1621361844068073544) (lf 936856486981271620) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 3391859)) (node (node (lf 53330676293661) (lf 8412535051706494795828) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571875973) (lf 6493884492663606050824) (lf 125907571875973) (lf 125907571875973)) (lf 811091) (lf 100064014286859))) (node (node (node (lf 1597587) (lf 9150449835259330035736) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 8855419040162426601526) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586627) (lf 7674521155976508391444) (lf 6107586627) (lf 6107586627)) (lf 3162391)) (node (node (lf 3288604689) (lf 8043600157037493141532) (lf 3288604689) (lf 3288604689)) (node (lf 846777897163571348) (lf 1026930672914841672) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 15369789603) (lf 936849888300892192) (lf 15369789603) (lf 15369789603)) (lf 3227975)) (node (node (lf 6789122479188201341064) (lf 8043591158634331406380) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953575607) (lf 8486529214475047567450) (lf 12953575607) (lf 12953575607)) (node (lf 16175177963) (lf 8781650087062056714310) (lf 16175177963) (lf 16175177963)) (lf 3441023)) (node (node (lf 2886000675) (lf 8486403092794760036404) (lf 2886000675) (lf 2886000675)) (node (lf 15436677319) (lf 8781397851398063046664) (lf 15436677319) (lf 15436677319)) (lf 8523800679) (lf 1026940568519524363))) (node (node (node (lf 11074084997) (lf 83571340132376) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 1035927978309894198) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12618104419007622332438) (lf 7674728321559367811092) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3211553)) (node (node (lf 1220629) (lf 864776898818342940) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 1080973869248675912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1062975421309026468) (lf 8191246171619522560036) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3490135)) (node (node (lf 15944730714125) (lf 8486403088396713525292) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595480224) (lf 1053967664244621408) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 69826438324327) (lf 1035913683047514123)) (node (node (lf 10773348927598900822020) (lf 8855419039062914973748) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912455614601) (lf 8191291192222633558024) (lf 114912455614601) (lf 114912455614601)) (lf 2105533) (lf 125352782102539))) (node (node (node (lf 9740205143286557491204) (lf 9150611964845915668504) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 62126769446957) (lf 1035933474257289280) (lf 62126769446957) (lf 62126769446957)) (node (lf 122060489179290) (lf 7453250300183650320406) (lf 122060489179290) (lf 122060489179290)) (lf 3457325)) (node (node (lf 12147990677) (lf 85770363387932) (lf 12147990677) (lf 12147990677)) (node (lf 136902151184565) (lf 1080973870188331080) (lf 136902151184565) (lf 136902151184565)) (node (lf 1071983720075411622) (lf 909828291207708714) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3309929)) (node (node (lf 846764701413228684) (lf 1026915279752134700) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15235375299) (lf 1035953267077333092) (lf 15235375299) (lf 15235375299)) (lf 62129856716849) (lf 94566456066059)) (node (node (lf 10847144907794593103878) (lf 9150620987438333214772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906513099) (lf 5682272791614206427148) (lf 15906513099) (lf 15906513099)) (lf 3227907) (lf 8412417942723020161048)))) (node (node (node (node (lf 286727) (lf 7379517368183718068248) (lf 286727) (lf 286727)) (node (lf 96768164659336) (lf 8855337975369133785142) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449862223) (lf 6494019602851450667020) (lf 7449862223) (lf 7449862223)) (lf 3260685)) (node (node (lf 385041) (lf 7084360458003596869660) (lf 385041) (lf 385041)) (node (lf 1466531) (lf 9150611986836148224064) (lf 1466531) (lf 1466531)) (node (lf 6510223393) (lf 828755800662294560) (lf 6510223393) (lf 6510223393)) (lf 3375425)) (node (node (lf 84122774184073) (lf 8855473069064303984668) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559197) (lf 1080990361923141718) (lf 12953559197) (lf 12953559197)) (node (lf 61030076604459) (lf 999907981276201030) (lf 61030076604459) (lf 61030076604459)) (lf 3375481)) (node (node (lf 53330676293649) (lf 7379562419573154644020) (lf 53330676293649) (lf 53330676293649)) (node (lf 15369543813) (lf 828744803935240200) (lf 15369543813) (lf 15369543813)) (lf 2023651) (lf 1035933474257109003))) (node (node (node (lf 872488965) (lf 900803494800850968) (lf 872488965) (lf 872488965)) (node (lf 1351106279510458404) (lf 1035927976699232310) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1728659) (lf 8191075026037589147668) (lf 1728659) (lf 1728659)) (lf 3293463)) (node (node (lf 1812111379) (lf 8855256896282189807644) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 1117002666804428872) (lf 1499191) (lf 1499191)) (node (lf 15772442819) (lf 8191237162221244547104) (lf 15772442819) (lf 15772442819)) (lf 3162443)) (node (node (lf 1270064574753816586) (lf 8043600165833586163756) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 175926223028272) (lf 1026940570264436826) (lf 175926223028272) (lf 175926223028272)) (lf 16175177957) (lf 900803493189844999)) (node (node (lf 15235063971) (lf 900818889976905780) (lf 15235063971) (lf 15235063971)) (node (lf 4899528773) (lf 882806691161735176) (lf 4899528773) (lf 4899528773)) (lf 7986798647) (lf 119855223881739))) (node (node (node (lf 13221601413) (lf 8634058094784834912280) (lf 13221601413) (lf 13221601413)) (node (lf 4228259887) (lf 900825484362317888) (lf 4228259887) (lf 4228259887)) (node (lf 2039961) (lf 8781587009179482718228) (lf 2039961) (lf 2039961)) (lf 3227941)) (node (node (lf 10182728842672787832836) (lf 8412616103305648078876) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 8634103157169387765832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7449927719) (lf 8781442903887011250214) (lf 7449927719) (lf 7449927719)) (lf 3318163)) (node (node (lf 1946329101) (lf 981879282807259180) (lf 1946329101) (lf 1946329101)) (node (lf 4765294659) (lf 1053968763756265568) (lf 4765294659) (lf 4765294659)) (lf 69826438291503) (lf 85770362912779)) (node (node (lf 125905692565667) (lf 1035926877187604532) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490495625) (lf 6051198665889813790732) (lf 13490495625) (lf 13490495625)) (lf 1720444884563640414) (lf 126452293746699))) (node (node (node (lf 13490135177) (lf 1035911485635477528) (lf 13490135177) (lf 13490135177)) (node (lf 12953460909) (lf 981890278326222912) (lf 12953460909) (lf 12953460909)) (node (lf 794653) (lf 936849887629803542) (lf 794653) (lf 794653)) (lf 3244337)) (node (node (lf 47832447000599) (lf 8634058096983858167836) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711688377) (lf 1035947767908483158) (lf 16711688377) (lf 16711688377)) (node (lf 8121016421) (lf 7453376411968333201450) (lf 8121016421) (lf 8121016421)) (lf 3441003)) (node (node (lf 1319063) (lf 1116987273641721900) (lf 1319063) (lf 1319063)) (node (lf 11953940559313576148996) (lf 1080989263351119972) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 141303419363537) (lf 981883680853491723)) (node (node (lf 12282290339) (lf 1053941277307781172) (lf 12282290339) (lf 12282290339)) (node (lf 15906513093) (lf 6493929530858903093260) (lf 15906513093) (lf 15906513093)) (lf 3318163) (lf 9150287705672744402968)))) (node (node (node (node (lf 286739) (lf 7379562404179991855128) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 100062001283126) (lf 1400875) (lf 1400875)) (node (lf 12396716465226540187664) (lf 828759097855049740) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3211535)) (node (node (lf 9961593105863934033926) (lf 810733701276532764) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 169328347856916) (lf 1035933475868033088) (lf 169328347856916) (lf 169328347856916)) (node (lf 7181475939) (lf 7231916398394055458848) (lf 7181475939) (lf 7181475939)) (lf 3522881)) (node (node (lf 88520954912905) (lf 9150638988642703196188) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564735) (lf 131949851967574) (lf 1564735) (lf 1564735)) (node (lf 1630361895557480490) (lf 1071971072872398928) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506553)) (node (node (lf 10805813401) (lf 8412580087702768582708) (lf 10805813401) (lf 10805813401)) (node (lf 56630687883331) (lf 7231844327605877866504) (lf 56630687883331) (lf 56630687883331)) (lf 1859763) (lf 1035937872303685643))) (node (node (node (lf 1409392645) (lf 8855337958876459368472) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 100064014630966) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728661) (lf 7674611227969055965204) (lf 1728661) (lf 1728661)) (lf 3162395)) (node (node (lf 10134659219) (lf 864776896133988380) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 8486484168583169130568) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6778806309) (lf 7305676355290286866468) (lf 6778806309) (lf 6778806309)) (lf 3178833)) (node (node (lf 14698127515) (lf 8043645201829859950636) (lf 14698127515) (lf 14698127515)) (node (lf 175926222913568) (lf 1035947769519194202) (lf 175926222913568) (lf 175926222913568)) (lf 15906676909) (lf 1035911484024225803)) (node (node (lf 8338730055520019054755) (lf 1035926877187522612) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528713) (lf 1071957875511640072) (lf 4899528713) (lf 4899528713)) (lf 16577781943) (lf 128649974775819))) (node (node (node (lf 73735) (lf 1026904284635856920) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 8486403099391829803072) (lf 7449468971) (lf 7449468971)) (node (lf 6376087635) (lf 828750302432985110) (lf 6376087635) (lf 6376087635)) (lf 3260711)) (node (node (lf 12147925139) (lf 9150485866255372320796) (lf 12147925139) (lf 12147925139)) (node (lf 101717107974297) (lf 8634112164368642523208) (lf 101717107974297) (lf 101717107974297)) (node (lf 131407143526599) (lf 909828290939273254) (lf 131407143526599) (lf 131407143526599)) (lf 3440993)) (node (node (lf 86322065875085) (lf 1080958476085805100) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 1080992560946430048) (lf 13356277955) (lf 13356277955)) (lf 131957436268774) (lf 900814488306286603)) (node (node (lf 12148056197) (lf 98964503003188) (lf 12148056197) (lf 12148056197)) (node (lf 12175256455500754599946) (lf 828743704692031500) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 14093884494345342271550) (lf 1117024657037197323))) (node (node (node (lf 352267) (lf 9150666008041444212760) (lf 352267) (lf 352267)) (node (lf 131954281685164) (lf 8855419045659984740416) (lf 131954281685164) (lf 131954281685164)) (node (lf 69825498701915) (lf 828753601236353050) (lf 69825498701915) (lf 69825498701915)) (lf 3424565)) (node (node (lf 10268893331) (lf 1026906483659112476) (lf 10268893331) (lf 10268893331)) (node (lf 12819194011) (lf 119855223881814) (lf 12819194011) (lf 12819194011)) (node (lf 8121016393) (lf 1071957878195994672) (lf 8121016393) (lf 8121016393)) (lf 3309935)) (node (node (lf 1564827) (lf 9150620983040286703660) (lf 1564827) (lf 1564827)) (node (lf 125907571876035) (lf 1080990362862747750) (lf 125907571876035) (lf 125907571876035)) (lf 141303419117745) (lf 1116991671687872523)) (node (node (lf 126456052375714) (lf 7379562420672666271798) (lf 126456052375714) (lf 126456052375714)) (node (lf 129756332376204) (lf 828747003226963980) (lf 129756332376204) (lf 129756332376204)) (lf 3514795) (lf 8043555118842196099096)))) (node (node (node (node (lf 1204357) (lf 8412580072309605793816) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 981884780768084022) (lf 15772000427) (lf 15772000427)) (node (lf 1728595) (lf 7453376395475658784780) (lf 1728595) (lf 1728595)) (lf 3326223)) (node (node (lf 5435957261) (lf 8855247889082935050268) (lf 5435957261) (lf 5435957261)) (node (lf 99517816152213) (lf 1080969472141819968) (lf 99517816152213) (lf 99517816152213)) (node (lf 7181459491) (lf 855785095008075808) (lf 7181459491) (lf 7181459491)) (lf 3227973)) (node (node (lf 12416393365) (lf 1116978477951549468) (lf 12416393365) (lf 12416393365)) (node (lf 1432179870104207406) (lf 1053962166686449754) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 129207851638955) (lf 7674755370644922777670) (lf 129207851638955) (lf 129207851638955)) (lf 3416479)) (node (node (lf 105563922071704) (lf 900818887292551220) (lf 105563922071704) (lf 105563922071704)) (node (lf 127007083520195) (lf 6493992579054663139336) (lf 127007083520195) (lf 127007083520195)) (lf 8523817079) (lf 126450683002887))) (node (node (node (lf 4630683653) (lf 83569326866456) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511117) (lf 9150611981338590085174) (lf 103915728511117) (lf 103915728511117)) (node (lf 47834326425623) (lf 891813891221798932) (lf 47834326425623) (lf 47834326425623)) (lf 3293467)) (node (node (lf 10403111059) (lf 8486367050803601473564) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 981894678385999944) (lf 101717107957911) (lf 101717107957911)) (node (lf 130307497435301) (lf 999900283352629284) (lf 130307497435301) (lf 130307497435301)) (lf 3342673)) (node (node (lf 1286173) (lf 900814489246040108) (lf 1286173) (lf 1286173)) (node (lf 141300197630113) (lf 9150666044325327929434) (lf 141300197630113) (lf 141300197630113)) (lf 69826572574827) (lf 900805692213133323)) (node (node (lf 29140078338053) (lf 981883681256456244) (lf 29140078338053) (lf 29140078338053)) (node (lf 5436416009) (lf 7674728314962298044424) (lf 5436416009) (lf 5436416009)) (lf 16712130745) (lf 1035953265466703883))) (node (node (node (lf 1122313) (lf 1116976278525444120) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 900825487046672448) (lf 1450033) (lf 1450033)) (node (lf 122610245066955) (lf 828752501456273430) (lf 122610245066955) (lf 122610245066955)) (lf 3309867)) (node (node (lf 99516071190661) (lf 1026906483659030556) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639129) (lf 8855491107652069310536) (lf 12416639129) (lf 12416639129)) (node (lf 135805726941351) (lf 7305766428382346068006) (lf 135805726941351) (lf 135805726941351)) (lf 3391845)) (node (node (lf 103914654638221) (lf 8634058105779951190060) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624729795) (lf 131949851967584) (lf 13624729795) (lf 13624729795)) (lf 16040935654) (lf 1035922479140667403)) (node (node (lf 1368103) (lf 9150611980239078457396) (lf 1368103) (lf 1368103)) (node (lf 15772377291) (lf 7453151215494289850380) (lf 15772377291) (lf 15772377291)) (lf 141303889133760) (lf 7379400274593406222360))) (node (node (node (lf 9887580933094851559428) (lf 7379472334386467536924) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3557187603) (lf 1035933474257371200) (lf 3557187603) (lf 3557187603)) (node (lf 69825364451415) (lf 828752502127362080) (lf 69825364451415) (lf 69825364451415)) (lf 3359031)) (node (node (lf 18143619768341) (lf 1116978477548699676) (lf 18143619768341) (lf 18143619768341)) (node (lf 103366039781530) (lf 131948912312406) (lf 103366039781530) (lf 103366039781530)) (node (lf 8121098313) (lf 909831590682116158) (lf 8121098313) (lf 8121098313)) (lf 3457393)) (node (node (lf 1827007) (lf 1116987274044571692) (lf 1827007) (lf 1827007)) (node (lf 1646789) (lf 1117024657439916144) (lf 1646789) (lf 1646789)) (lf 1153054011731607728) (lf 1026920777309929483)) (node (node (lf 12416589991) (lf 8486367065097252634678) (lf 12416589991) (lf 12416589991)) (node (lf 5436465223) (lf 6272613637970259607564) (lf 5436465223) (lf 5436465223)) (lf 3211529) (lf 7084360455804573614104))))) (node (node (node (node (node (lf 155653) (lf 8855247886883911794712) (lf 155653) (lf 155653)) (node (lf 12416491657) (lf 900819987475267638) (lf 12416491657) (lf 12416491657)) (node (lf 7449731147) (lf 7305649320498383061004) (lf 7449731147) (lf 7449731147)) (lf 3178765)) (node (node (lf 11611119757) (lf 8633850931400998748188) (lf 11611119757) (lf 11611119757)) (node (lf 1499315) (lf 8486529200181396406336) (lf 1499315) (lf 1499315)) (node (lf 6510338129) (lf 7305658338692754096160) (lf 6510338129) (lf 6510338129)) (lf 3244351)) (node (node (lf 1261021641035644936) (lf 9150611967044938924060) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1548445) (lf 1117018059967332438) (lf 1548445) (lf 1548445)) (node (lf 1621361844068057160) (lf 999906881764573252) (lf 1621361844068057160) (lf 1621361844068057160)) (lf 3424627)) (node (node (lf 35736342700049) (lf 8486322028001467220020) (lf 35736342700049) (lf 35736342700049)) (node (lf 1876165) (lf 828743704423596040) (lf 1876165) (lf 1876165)) (lf 811059) (lf 981890277923356683))) (node (node (node (lf 1597603) (lf 864774699795087384) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 9150566945342316298294) (lf 26941055131661) (lf 26941055131661)) (node (lf 12470404365078690807826) (lf 7674539170375017906196) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3211543)) (node (node (lf 5436088337) (lf 819740900531290140) (lf 5436088337) (lf 5436088337)) (node (lf 828761849185206420) (lf 1035937872303800392) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15772475619) (lf 999900283084193824) (lf 15772475619) (lf 15772475619)) (lf 3260743)) (node (node (lf 1269787) (lf 810742497369554988) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 8634103167064992415834) (lf 1564855) (lf 1564855)) (node (lf 15906726117) (lf 8191291228506517274698) (lf 15906726117) (lf 15906726117)) (lf 3473791)) (node (node (lf 11208532131) (lf 8633977045384704884788) (lf 11208532131) (lf 11208532131)) (node (lf 15436669122) (lf 6494019600652427411464) (lf 15436669122) (lf 15436669122)) (lf 8523800663) (lf 1035947767908483083))) (node (node (node (lf 13221568645) (lf 981868288093667352) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 8855491097756464660534) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12618104422856248573974) (lf 7674737328758622568468) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3244321)) (node (node (lf 29138736029715) (lf 900805693153017884) (lf 29138736029715) (lf 29138736029715)) (node (lf 9076653869361651925158) (lf 1117002666804510792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 129757741613220) (lf 8191291207615796346916) (lf 129757741613220) (lf 129757741613220)) (lf 3391835)) (node (node (lf 18143888187405) (lf 8855337969871575646252) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933327044768) (lf 1080989262411497568) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 69826438324303) (lf 1053928081825431563)) (node (node (lf 11611185315) (lf 9150566944242804670516) (lf 11611185315) (lf 11611185315)) (node (lf 13490512009) (lf 5534689831825006821388) (lf 13490512009) (lf 13490512009)) (lf 1941693) (lf 1053968763756265483))) (node (node (node (lf 9740205143287027277830) (lf 1026904286380720152) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11215908654132681342992) (lf 1053947873035206720) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 120410617757850) (lf 855785094336987158) (lf 120410617757850) (lf 120410617757850)) (lf 3522861)) (node (node (lf 12147925125) (lf 981870487116922908) (lf 12147925125) (lf 12147925125)) (node (lf 12416622745) (lf 1117002667207360584) (lf 12416622745) (lf 12416622745)) (node (lf 1108012517094375590) (lf 936849888971980842) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3342697)) (node (node (lf 846763051944411276) (lf 1035922479141093420) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8338874188302428700867) (lf 8855491123045232099428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7583965233) (lf 864790088797028363)) (node (node (lf 10847144912192639614982) (lf 1035926878798266420) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027415693) (lf 5903633720499123699724) (lf 14027415693) (lf 14027415693)) (lf 3252619) (lf 8486204919017992585240)))) (node (node (node (node (lf 155659) (lf 8043600154838469885976) (lf 155659) (lf 155659)) (node (lf 101166211170440) (lf 9150485880549023481910) (lf 101166211170440) (lf 101166211170440)) (node (lf 1712209) (lf 828755799320117260) (lf 1712209) (lf 1712209)) (lf 3293453)) (node (node (lf 647185) (lf 7379508363183486566428) (lf 647185) (lf 647185)) (node (lf 1466515) (lf 1026926276613275712) (lf 1466515) (lf 1466515)) (node (lf 1585320401457250336) (lf 7305676353091263610912) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408193)) (node (node (lf 10805780631) (lf 9150620974244193681436) (lf 10805780631) (lf 10805780631)) (node (lf 12685058221) (lf 126452293746774) (lf 12685058221) (lf 12685058221)) (node (lf 1630363545429098570) (lf 1071965575314260038) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3408249)) (node (node (lf 10625612834976674545680) (lf 864790090273521716) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 1630279) (lf 7305586267904576503816) (lf 1630279) (lf 1630279)) (lf 2023635) (lf 109956934729735))) (node (node (node (lf 1409359877) (lf 8412616101106624823320) (lf 1409359877) (lf 1409359877)) (node (lf 1351106279510458380) (lf 1053942375477149750) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698569923) (lf 7674584206371291693076) (lf 14698569923) (lf 14698569923)) (lf 3326231)) (node (node (lf 5570207763) (lf 9150404801462079504412) (lf 5570207763) (lf 5570207763)) (node (lf 34638307680279) (lf 109959619199048) (lf 34638307680279) (lf 34638307680279)) (node (lf 15772442787) (lf 7674737335355692335136) (lf 15772442787) (lf 15772442787)) (lf 3195211)) (node (node (lf 10537361555) (lf 819749696624312364) (lf 10537361555) (lf 10537361555)) (node (lf 175926223028256) (lf 8634112174264247173210) (lf 175926223028256) (lf 175926223028256)) (lf 1974509) (lf 900803493189845003)) (node (node (lf 11476983971) (lf 981883680853770292) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 891813890416492552) (lf 40136939708425) (lf 40136939708425)) (lf 7986667575) (lf 125351037239303))) (node (node (node (lf 11074183301) (lf 8855419023669752184856) (lf 11074183301) (lf 11074183301)) (node (lf 7449485359) (lf 8043681241621995257920) (lf 7449485359) (lf 7449485359)) (node (lf 16711753881) (lf 6051252714582900473878) (lf 16711753881) (lf 16711753881)) (lf 3162407)) (node (node (lf 86321931657363) (lf 8486403079600620503068) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653868811560468630) (lf 8855464086054305038408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6912794663) (lf 855785095410728998) (lf 6912794663) (lf 6912794663)) (lf 3342687)) (node (node (lf 10477894764999764770828) (lf 94564443144236) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5033730115) (lf 1080990361923141728) (lf 5033730115) (lf 5033730115)) (lf 110620845065368920025317422) (lf 810742494416699403)) (node (node (lf 12148121765) (lf 1053941275965521972) (lf 12148121765) (lf 12148121765)) (node (lf 14027399305) (lf 6124985642184786214924) (lf 14027399305) (lf 14027399305)) (lf 1720444884563640382) (lf 1080992560946429963))) (node (node (node (lf 109961364447364) (lf 8855491081263790243864) (lf 109961364447364) (lf 109961364447364)) (node (lf 16174686381) (lf 8412697187890150195264) (lf 16174686381) (lf 16174686381)) (node (lf 191321466421276) (lf 999900282413105174) (lf 191321466421276) (lf 191321466421276)) (lf 3309873)) (node (node (lf 10256632912558071889926) (lf 8855419025868775440412) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16711622809) (lf 1053962166686400598) (lf 16711622809) (lf 16711622809)) (node (lf 6913040457) (lf 7674755355251759988778) (lf 6913040457) (lf 6913040457)) (lf 3457387)) (node (node (lf 1564833) (lf 94566456492076) (lf 1564833) (lf 1564833)) (node (lf 1459221259681832964) (lf 1117018060370149476) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 141303419363505) (lf 1026919677798285323)) (node (node (lf 15503515811) (lf 9150666023434607001652) (lf 15503515811) (lf 15503515811)) (node (lf 14027366541) (lf 828744804203675660) (lf 14027366541) (lf 14027366541)) (lf 3326211) (lf 702645113209454616)))) (node (node (node (node (lf 548883) (lf 864774697110732824) (lf 548883) (lf 548883)) (node (lf 10994466657705893576714) (lf 1026920777310191670) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 101553901350691461298454544) (lf 7305703363693911605260) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3244303)) (node (node (lf 1140957193) (lf 8412526031313100505116) (lf 1140957193) (lf 1140957193)) (node (lf 1387137825643986964) (lf 8855491103254022799424) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6778806307) (lf 7305703374689027883040) (lf 6778806307) (lf 6778806307)) (lf 3547567)) (node (node (lf 10805780629) (lf 1053928083168247836) (lf 10805780629) (lf 10805780629)) (node (lf 35738356211759) (lf 136347898544214) (lf 35738356211759) (lf 35738356211759)) (node (lf 130307900137643) (lf 1071978769453793374) (lf 130307900137643) (lf 130307900137643)) (lf 3539321)) (node (node (lf 12953329821) (lf 8486367063997741006900) (lf 12953329821) (lf 12953329821)) (node (lf 98530627489893313900199942) (lf 7305631303900850290696) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1728691) (lf 119852807929867))) (node (node (node (lf 2483134469) (lf 9150485864056349065240) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 8486529194683838267446) (lf 97318390292621) (lf 97318390292621)) (node (lf 1613973) (lf 7674638249566820237332) (lf 1613973) (lf 1613973)) (lf 3195163)) (node (node (lf 10403094675) (lf 8043645193033766928412) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 8634058121173113978952) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6778560549) (lf 7305703376888051138596) (lf 6778560549) (lf 6778560549)) (lf 3211601)) (node (node (lf 1269907) (lf 864785692898099244) (lf 1269907) (lf 1269907)) (node (lf 106115691421873) (lf 8855491117547673960538) (lf 106115691421873) (lf 106115691421873)) (lf 1941677) (lf 774704900767711243)) (node (node (lf 1351717) (lf 1053941275965440052) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 7231979435594699227144) (lf 5436416069) (lf 5436416069)) (lf 136356019617974) (lf 131948912312331))) (node (node (node (lf 188423) (lf 1035911484024815640) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 8633977051981774651456) (lf 4228243495) (lf 4228243495)) (node (lf 6107586635) (lf 7674566193072293806102) (lf 6107586635) (lf 6107586635)) (lf 3309863)) (node (node (lf 86321931657349) (lf 900805695837372444) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526455) (lf 8855473093253559795784) (lf 12953526455) (lf 12953526455)) (node (lf 131407143526567) (lf 936849888703545382) (lf 131407143526567) (lf 131407143526567)) (lf 3490145)) (node (node (lf 103914386186381) (lf 94566456410156) (lf 103914386186381) (lf 103914386186381)) (node (lf 13624713411) (lf 1117021358502264928) (lf 13624713411) (lf 13624713411)) (lf 131957436268774) (lf 981879282806915083)) (node (node (lf 15369412773) (lf 8486529193584326639668) (lf 15369412773) (lf 15369412773)) (node (lf 12175328513094792527882) (lf 7010429357724455305228) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 17249018097) (lf 136347898544139))) (node (node (node (lf 614411) (lf 1080947481909264408) (lf 614411) (lf 614411)) (node (lf 1466419) (lf 9150566950839874437184) (lf 1466419) (lf 1466419)) (node (lf 53332690001999) (lf 7453250302382673575962) (lf 53332690001999) (lf 53332690001999)) (lf 3473717)) (node (node (lf 100615582834835) (lf 1035913683048071196) (lf 100615582834835) (lf 100615582834835)) (node (lf 104466222563498) (lf 125351037239382) (lf 104466222563498) (lf 104466222563498)) (node (lf 8121098341) (lf 7305793455477668479024) (lf 8121098341) (lf 8121098341)) (lf 3342703)) (node (node (lf 1826971) (lf 1053936879261270060) (lf 1826971) (lf 1826971)) (node (lf 1614019) (lf 1117019159881777254) (lf 1614019) (lf 1614019)) (lf 1153054011731837136) (lf 864791188308672523)) (node (node (lf 11879637157) (lf 8043645207327418089526) (lf 11879637157) (lf 11879637157)) (node (lf 129755929673868) (lf 7305604284502109274124) (lf 129755929673868) (lf 129755929673868)) (lf 3547567) (lf 774702705234247704)))) (node (node (node (node (lf 1335429) (lf 8486367048604578218008) (lf 1335429) (lf 1335429)) (node (lf 15771984035) (lf 8412697182392592056374) (lf 15771984035) (lf 15771984035)) (node (lf 6107619411) (lf 7674737324360576057356) (lf 6107619411) (lf 6107619411)) (lf 3195157)) (node (node (lf 2214731785) (lf 9150395794262824747036) (lf 2214731785) (lf 2214731785)) (node (lf 103916265447589) (lf 1116998269160849472) (lf 103916265447589) (lf 103916265447589)) (node (lf 15504023779) (lf 882806692772347936) (lf 15504023779) (lf 15504023779)) (lf 3342661)) (node (node (lf 10805780617) (lf 6715425585324827770924) (lf 10805780617) (lf 10805780617)) (node (lf 1432213954964668462) (lf 1080983764853325914) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1071986469458690250) (lf 8191264204709729747014) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3359103)) (node (node (lf 1335331) (lf 8043681235024925491252) (lf 1335331) (lf 1335331)) (node (lf 13423403202) (lf 8191093033839028895752) (lf 13423403202) (lf 13423403202)) (lf 8121147495) (lf 126450683002891))) (node (node (node (lf 4630814725) (lf 1026904284635775000) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 1026920779055136822) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641372183) (lf 936849887495585812) (lf 52232641372183) (lf 52232641372183)) (lf 3391773)) (node (node (lf 12013723795) (lf 8633941003393546321948) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 1026930672914923592) (lf 101717107859607) (lf 101717107859607)) (node (lf 129757741859012) (lf 1071957877390688292) (lf 129757741859012) (lf 129757741859012)) (lf 3342675)) (node (node (lf 18143888236565) (lf 8043681230626878980140) (lf 18143888236565) (lf 18143888236565)) (node (lf 7121298999747529801888) (lf 1080983765792981082) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 69826572574823) (lf 981870486713761803)) (node (node (lf 55528894341157) (lf 8412697181293080428596) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455614661) (lf 7674737322161552801800) (lf 114912455614661) (lf 114912455614661)) (lf 17249018041) (lf 1053967664244621323))) (node (node (node (lf 9739988966106397196292) (lf 83571340214296) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 35737416622125) (lf 981890277923536960) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610245001371) (lf 828753600967917590) (lf 122610245001371) (lf 122610245001371)) (lf 3375405)) (node (node (lf 10268876933) (lf 1035913683047989276) (lf 10268876933) (lf 10268876933)) (node (lf 16711622839) (lf 9150639012831959007304) (lf 16711622839) (lf 16711622839)) (node (lf 131407143297191) (lf 8191246172719034187814) (lf 131407143297191) (lf 131407143297191)) (lf 3424613)) (node (node (lf 103914386137229) (lf 8855419034664868462636) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161600707) (lf 136347898544224) (lf 14161600707) (lf 14161600707)) (lf 1974385) (lf 1053936877918584843)) (node (node (lf 56628540137507) (lf 1026919679543509044) (lf 56628540137507) (lf 56628540137507)) (node (lf 129207314768067) (lf 7674512144379207122956) (lf 129207314768067) (lf 129207314768067)) (lf 3162371) (lf 702645110525100056))) (node (node (node (lf 9887652990688889487364) (lf 8043555121041219354652) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282405043) (lf 1053947873035288640) (lf 12282405043) (lf 12282405043)) (node (lf 69825364451407) (lf 7305649331493499338784) (lf 69825364451407) (lf 69825364451407)) (lf 3408183)) (node (node (lf 13745439023113) (lf 85770363469852) (lf 13745439023113) (lf 13745439023113)) (node (lf 104465551409306) (lf 136347495694422) (lf 104465551409306) (lf 104465551409306)) (node (lf 1621361844068073572) (lf 936853188446388286) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3482023)) (node (node (lf 1318945) (lf 7379517383576880857140) (lf 1318945) (lf 1318945)) (node (lf 15369576645) (lf 5460866824533992112136) (lf 15369576645) (lf 15369576645)) (lf 1153054011597390000) (lf 1053942375476805643)) (node (node (lf 11879637129) (lf 8855301946572114755638) (lf 11879637129) (lf 11879637129)) (node (lf 6376005711) (lf 828750301761896460) (lf 6376005711) (lf 6376005711)) (lf 3227913) (lf 7379508360984463310872))))) (node (node (node (node (node (lf 286725) (lf 9150395792063801491480) (lf 286725) (lf 286725)) (node (lf 12416589961) (lf 8412616117599299239990) (lf 12416589961) (lf 12416589961)) (node (lf 6375989319) (lf 828753600296828940) (lf 6375989319) (lf 6375989319)) (lf 3195149)) (node (node (lf 94568470126724) (lf 8855211860285916020764) (lf 94568470126724) (lf 94568470126724)) (node (lf 12282388643) (lf 8634103152771341254720) (lf 12282388643) (lf 12282388643)) (node (lf 6510338081) (lf 7674593220167616217120) (lf 6510338081) (lf 6510338081)) (lf 3309887)) (node (node (lf 1261025489527685128) (lf 1026906485403975708) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12953559221) (lf 125352782102614) (lf 12953559221) (lf 12953559221)) (node (lf 1925227) (lf 1071964475802632260) (lf 1925227) (lf 1925227)) (lf 3539315)) (node (node (lf 53328528744465) (lf 8633895980591412068404) (lf 53328528744465) (lf 53328528744465)) (node (lf 1613957) (lf 7305577260705321746440) (lf 1613957) (lf 1613957)) (lf 679987) (lf 105559559241739))) (node (node (node (lf 106663500726404) (lf 900803494129762328) (lf 106663500726404) (lf 106663500726404)) (node (lf 24741897609229) (lf 981884782781349942) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794259) (lf 828750302298767380) (lf 1794259) (lf 1794259)) (lf 3227927)) (node (node (lf 5436219409) (lf 8412535038512355262492) (lf 5436219409) (lf 5436219409)) (node (lf 846776247694688404) (lf 1053952271081717832) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15504007363) (lf 1071957877122252832) (lf 15504007363) (lf 15504007363)) (lf 3293511)) (node (node (lf 1270030489893355530) (lf 810742499382820908) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 1581121) (lf 8855464095949909688410) (lf 1581121) (lf 1581121)) (lf 1941739) (lf 3506559)) (node (node (lf 11476967587) (lf 8855337974269622157364) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 7453250292487068925960) (lf 1646665) (lf 1646665)) (lf 8523800631) (lf 1080983764853276683))) (node (node (node (lf 10000375941) (lf 8412697165899917639704) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 9150666024534118629430) (lf 3288719403) (lf 3288719403)) (node (lf 2040009) (lf 7674755343157132083220) (lf 2040009) (lf 2040009)) (lf 3277089)) (node (node (lf 29139004465171) (lf 8043681221830785957916) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 109959619280968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892455) (lf 828755801064947750) (lf 1892455) (lf 1892455)) (lf 3277149)) (node (node (lf 2214830101) (lf 9150485875051465343020) (lf 2214830101) (lf 2214830101)) (node (lf 9445602263833815416992) (lf 1117018059967332448) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 69826438324271) (lf 1080949679992307723)) (node (node (lf 12148056227) (lf 981883683269722164) (lf 12148056227) (lf 12148056227)) (node (lf 14027399365) (lf 5682263784414951669772) (lf 14027399365) (lf 14027399365)) (lf 17181802684) (lf 1080990361923141643))) (node (node (node (lf 10268778629) (lf 8855473066865280729112) (lf 10268778629) (lf 10268778629)) (node (lf 11216124826914795126800) (lf 1080969471202082880) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 794715) (lf 882806692101259286) (lf 794715) (lf 794715)) (lf 3178801)) (node (node (lf 6641530511650192507012) (lf 8412697168098940895260) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711622837) (lf 119853210615894) (lf 16711622837) (lf 16711622837)) (node (lf 1108016365720617126) (lf 999900283755282474) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359083)) (node (node (lf 846764701413179532) (lf 1053936877919010860) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1613893) (lf 9150639028225121796196) (lf 1613893) (lf 1613893)) (lf 1657386792661942320) (lf 900818886352863239)) (node (node (lf 10847144912193109417990) (lf 8855491096656953032756) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13624713357) (lf 6051207673089068548108) (lf 13624713357) (lf 13624713357)) (lf 3260675) (lf 8633778871607937433624)))) (node (node (node (node (lf 286731) (lf 8412535036313332006936) (lf 286731) (lf 286731)) (node (lf 101166882275464) (lf 900819989488533558) (lf 101166882275464) (lf 101166882275464)) (node (lf 62128917192777) (lf 7010528436916257636364) (lf 62128917192777) (lf 62128917192777)) (lf 3326221)) (node (node (lf 385031) (lf 810733700605444124) (lf 385031) (lf 385031)) (node (lf 1482805) (lf 8855473088855513284672) (lf 1482805) (lf 1482805)) (node (lf 1859683) (lf 7453250305681208459296) (lf 1859683) (lf 1859683)) (lf 3440961)) (node (node (lf 10268893321) (lf 1035913684658733084) (lf 10268893321) (lf 10268893321)) (node (lf 12685058205) (lf 1080992560946430038) (lf 12685058205) (lf 12685058205)) (node (lf 1630363545429098538) (lf 936859785516154954) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3424633)) (node (node (lf 10625756950164750401552) (lf 8043645206227906461748) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 47834058006599) (lf 7674521149379438624776) (lf 47834058006599) (lf 47834058006599)) (lf 2023603) (lf 109956934729739))) (node (node (node (lf 2483101701) (lf 8486403077401597247512) (lf 2483101701) (lf 2483101701)) (node (lf 1351104630041640972) (lf 1080963973644025910) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698569875) (lf 828753600833699860) (lf 14698569875) (lf 14698569875)) (lf 3408153)) (node (node (lf 1812127763) (lf 819740902544556060) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 981894676372734024) (lf 34638307581975) (lf 34638307581975)) (node (lf 8634112179769926238370) (lf 8191246169420499304480) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244363)) (node (node (lf 1286299) (lf 8855256905078282829868) (lf 1286299) (lf 1286299)) (node (lf 1441187619047604256) (lf 8855473103149164445786) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 16175177901) (lf 981868287690473483)) (node (node (lf 12013887651) (lf 98962489655348) (lf 12013887651) (lf 12013887651)) (node (lf 5436416071) (lf 936849886690279432) (lf 5436416071) (lf 5436416071)) (lf 16712130791) (lf 125351037239307))) (node (node (node (lf 13221666949) (lf 9150566928849641881624) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 900825485033406528) (lf 3154468903) (lf 3154468903)) (node (lf 16644636824) (lf 6272613643467817746454) (lf 16644636824) (lf 16644636824)) (lf 3211559)) (node (node (lf 10268876947) (lf 8633977032190565351452) (lf 10268876947) (lf 10268876947)) (node (lf 106115288719541) (lf 9150611991234194735176) (lf 106115288719541) (lf 106115288719541)) (node (lf 61029808365607) (lf 882806693175001126) (lf 61029808365607) (lf 61029808365607)) (lf 3375457)) (node (node (lf 88521223397525) (lf 1035922479141011500) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 1117019159478976608) (lf 5033746499) (lf 5033746499)) (lf 110621361578709332299202606) (lf 819749693805658123)) (node (node (lf 11611185285) (lf 1080962874132398132) (lf 11611185285) (lf 11611185285)) (node (lf 936859236700815496) (lf 6272559594774731063308) (lf 936859236700815496) (lf 936859236700815496)) (lf 1720444884563509310) (lf 1117021358502264843))) (node (node (node (lf 106507) (lf 9150638986443679940632) (lf 106507) (lf 106507)) (node (lf 132504104607917) (lf 8486484164185122619456) (lf 132504104607917) (lf 132504104607917)) (node (lf 1826911) (lf 8781650060673777647638) (lf 1826911) (lf 1826911)) (lf 3375413)) (node (node (lf 10256777027746147745798) (lf 9150566931048665137180) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9150449853405433594008) (lf 1080983764853276758) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 8121098343) (lf 909828291610361904) (lf 8121098343) (lf 8121098343)) (lf 3539307)) (node (node (lf 1826977) (lf 8855464070661142249516) (lf 1826977) (lf 1826977)) (node (lf 13490495683) (lf 9150639029324633423974) (lf 13490495683) (lf 13490495683)) (lf 132507191877809) (lf 1035926877187244043)) (node (node (lf 15503646887) (lf 1080962875072053300) (lf 15503646887) (lf 15503646887)) (node (lf 129756332376260) (lf 6125012663782550487052) (lf 129756332376260) (lf 129756332376260)) (lf 3449251) (lf 7084324427007554584600)))) (node (node (node (node (lf 548899) (lf 8043645190834743672856) (lf 548899) (lf 548899)) (node (lf 90068884478223274941366282) (lf 1035927976699150390) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16174948553) (lf 936849886958714892) (lf 16174948553) (lf 16174948553)) (lf 3260687)) (node (node (lf 2214731789) (lf 8486313007608072929308) (lf 2214731789) (lf 2214731789)) (node (lf 169328347742228) (lf 1053947874377547840) (lf 169328347742228) (lf 169328347742228)) (node (lf 7181492323) (lf 7674638256163890004000) (lf 7181492323) (lf 7181492323)) (lf 3178821)) (node (node (lf 101715094446217) (lf 9150666010240467468316) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823350956087) (lf 1026940568519573594) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407411962059) (lf 7305793463174249873470) (lf 131407411962059) (lf 131407411962059)) (lf 3187075)) (node (node (lf 12953329817) (lf 8633941016587685855284) (lf 12953329817) (lf 12953329817)) (node (lf 98531217785703672605851654) (lf 7674566185375712411656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 135255098540210) (lf 6443155467))) (node (node (node (lf 4630618117) (lf 900803496814116888) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 8634103147273783115830) (lf 95119232770189) (lf 95119232770189)) (node (lf 14094467220) (lf 855785094202769428) (lf 14094467220) (lf 14094467220)) (lf 3244315)) (node (node (lf 12013707411) (lf 864776896805077020) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 8855419050058031251528) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1603336999258325028) (lf 855785095276511268) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244369)) (node (node (lf 1794203) (lf 8412580083304722071596) (lf 1794203) (lf 1794203)) (node (lf 141300197744801) (lf 9150639022727563657306) (lf 141300197744801) (lf 141300197744801)) (lf 1957999) (lf 810733698323546123)) (node (node (lf 29140078338083) (lf 1080962874132316212) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535120437257) (lf 7305766411889671651336) (lf 44535120437257) (lf 44535120437257)) (lf 2039929) (lf 136347495694347))) (node (node (node (lf 319495) (lf 1053925882802733080) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 8855337980866691924032) (lf 7449468967) (lf 7449468967)) (node (lf 52232909840411) (lf 6272631657866327261206) (lf 52232909840411) (lf 52232909840411)) (lf 3326247)) (node (node (lf 99516339658901) (lf 981870486714236956) (lf 99516339658901) (lf 99516339658901)) (node (lf 106115288719513) (lf 9150620998433449492552) (lf 106115288719513) (lf 106115288719513)) (node (lf 127008828350631) (lf 999900283486847014) (lf 127008828350631) (lf 127008828350631)) (lf 3514795)) (node (node (lf 88521223348365) (lf 981879283209945132) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 128651317035104) (lf 14161584323) (lf 14161584323)) (lf 16108085482) (lf 94564442800139)) (node (node (lf 15369281669) (lf 8634103146174271488052) (lf 15369281669) (lf 15369281669)) (node (lf 14698504387) (lf 7231790286609372577804) (lf 14698504387) (lf 14698504387)) (lf 17249018049) (lf 6346382606463792283672))) (node (node (node (lf 1155085) (lf 1116976278928293912) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 981890280339488832) (lf 3691421747) (lf 3691421747)) (node (lf 69825498701911) (lf 909828290133966874) (lf 69825498701911) (lf 69825498701911)) (lf 3506485)) (node (node (lf 100065759912082) (lf 1053928081825988636) (lf 100065759912082) (lf 100065759912082)) (node (lf 104466222563482) (lf 126450683084886) (lf 104466222563482) (lf 104466222563482)) (node (lf 7584129097) (lf 8781541988576371720240) (lf 7584129097) (lf 7584129097)) (lf 3375473)) (node (node (lf 1564823) (lf 9150666019036560490540) (lf 1564823) (lf 1564823)) (node (lf 15369543875) (lf 9150666053121420951658) (lf 15369543875) (lf 15369543875)) (lf 1153054011731837104) (lf 981884780365135883)) (node (node (lf 12416508069) (lf 864791190456238134) (lf 12416508069) (lf 12416508069)) (node (lf 129756332327052) (lf 7453178237092054122508) (lf 129756332327052) (lf 129756332327052)) (lf 3383707) (lf 8855211858086892765208)))) (node (node (node (node (lf 1597573) (lf 8633941001194523066392) (lf 1597573) (lf 1597573)) (node (lf 128654404575394) (lf 8486484158687564480566) (lf 128654404575394) (lf 128654404575394)) (node (lf 5839151171) (lf 8781541968785162420236) (lf 5839151171) (lf 5839151171)) (lf 3227925)) (node (node (lf 3288473609) (lf 810733703289798684) (lf 3288473609) (lf 3288473609)) (node (lf 101716973625493) (lf 981894675970048072) (lf 101716973625493) (lf 101716973625493)) (node (lf 15772459235) (lf 891813892027105312) (lf 15772459235) (lf 15772459235)) (lf 3162439)) (node (node (lf 12416458905) (lf 7084360466799689891884) (lf 12416458905) (lf 12416458905)) (node (lf 12953575607) (lf 1117012562409160794) (lf 12953575607) (lf 12953575607)) (node (lf 1071986469458690218) (lf 8191291226307494019142) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3383707)) (node (node (lf 2617548835) (lf 900818887963639860) (lf 2617548835) (lf 2617548835)) (node (lf 126457260597442) (lf 828753600028393480) (lf 126457260597442) (lf 126457260597442)) (lf 8121147479) (lf 119853210615819))) (node (node (node (lf 9463472261) (lf 1035911484024733720) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486564) (lf 8855473083357955145782) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12618104422856248672326) (lf 999900282278887444) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3440925)) (node (node (lf 14161207443) (lf 8855301932278463594524) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 1035937872303882312) (lf 135802102669479) (lf 135802102669479)) (node (lf 129757741858980) (lf 7305793448880598712356) (lf 129757741858980) (lf 129757741858980)) (lf 3359063)) (node (node (lf 18143888236557) (lf 900814489917128748) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595545776) (lf 1117012562812010586) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 62129856897071) (lf 85768349646859)) (node (node (lf 55528894275589) (lf 8486484157588052852788) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490512069) (lf 8191246156226359771144) (lf 13490512069) (lf 13490512069)) (lf 140754200477880) (lf 1080989262411497483))) (node (node (node (lf 79791760533807327459983364) (lf 8486529178191163850776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 62126769446959) (lf 105559559422016) (lf 62126769446959) (lf 62126769446959)) (node (lf 122060489244874) (lf 7305658333195195957270) (lf 122060489244874) (lf 122060489244874)) (lf 3391789)) (node (node (lf 12147957909) (lf 1053928081825906716) (lf 12147957909) (lf 12147957909)) (node (lf 12953526453) (lf 1053952272424058952) (lf 12953526453) (lf 12953526453)) (node (lf 1108016365720846534) (lf 8781650069469870669862) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3178857)) (node (node (lf 720662262378037388) (lf 9150566939844758159404) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235342531) (lf 8855473108646722584676) (lf 15235342531) (lf 15235342531)) (lf 7584211025) (lf 1080958476085461003)) (node (node (lf 56628540203047) (lf 8634112153373526245428) (lf 56628540203047) (lf 56628540203047)) (node (lf 128657491845314) (lf 8191020978444014092300) (lf 128657491845314) (lf 128657491845314)) (lf 3187075) (lf 8043483061248158040088))) (node (node (node (lf 95118293049477) (lf 774704904257503260) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482931) (lf 1080969471202164800) (lf 1482931) (lf 1482931)) (node (lf 69825364418639) (lf 7674584212968361459744) (lf 69825364418639) (lf 69825364418639)) (lf 3424567)) (node (node (lf 18143619768329) (lf 8486529180390187106332) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581245) (lf 8456503382) (lf 1581245) (lf 1581245)) (node (lf 1621357445350457416) (lf 999903583229689918) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3539313)) (node (node (lf 35736342732825) (lf 8043600170231632674868) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369576645) (lf 6051162634893771505672) (lf 15369576645) (lf 15369576645)) (lf 974947) (lf 1080963973643681803)) (node (node (lf 12416508041) (lf 864791192469504054) (lf 12416508041) (lf 12416508041)) (node (lf 7449747535) (lf 7305631306099873546252) (lf 7449747535) (lf 7449747535)) (lf 3260681) (lf 810731502253277208))))))
set_option maxRecDepth 524288 in
private def p27427 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13346ddc34b072d36de20b857c842f091c6dd82169b3f149c2e3471f804202f415181d88e3717f403247198a52090238bc61f01951c4609d864c8e131a4c196435986b20d5c2cb470780ba369c70647018cf619ba37ec5fb0c0e01ea165c0ff1c190b0e161858f05951bd60f38dc5072d1bce02b8d9e8de3015c6db45df80b2177a376c0a11be91b9e1258ddc8dbb09546f9406180a6018202ec05300b9018e029806280bf014c02f412780e2049a0f0c05703c101f6037807c842f01cc10b412980e204a2095c07102550e5e02c839680f301bc03c43d580ea0f521cac05907290e6602c839883cb015c0f241e980ae07a20f3c05703cd03c602a80f081df015407743d380ea0f4a03dc06f00f518c638886308d831c44360467f8e2219fa36bc7110db9197e38d865e8c7b1c6c31e45e38e12178a325c7090c95187e384861e8d571c5c6f445dd8e2e177234ac7170d551a4e34a86928cf31a5433c46658d2a199236ac6d70da91b9637e86ec8bdb1c7c2f646898e3e1b9a212c68908491b8e34486f48d9b1a2437246cb8d121b3235dc6890d751a76344869c8d931b2c37946c78d961b8a236c6f108d91af637886c88c8f1bc432345e18e32178234cc7190d31192638c86488b131c1c2c445ed8e021622236c6c708d9109635e8424803317b400c45e78bce00622f1c5e3003117862f080188bbb177400c4e0d815e03b602a80ec9aeb0c046ba496f8a6225ba6abc04d1aad382e1ad839c9a9b01146a64e098a62171a703c071015604f40934e058956009a701c22f0cea198e37e86628cd3092c051832904c9196633486589c0314d41f74dd980ae0abc6ec4687878210621a2c6cb0d0d0cf61a285c3067937fe23b894a9bfb105c1f746338e2e18ca32ac06f013208a401a80788bd300642f48654879301141e44ded943e288c2748a1c83c7015c0f14617822610da049c6170125188637886208c23024c6f686109bf71a7c2fc461381261ab43094df996722c6c23b8aec9b6f36dc04946ad8e321ab26fbc0530126184438b85f900c2001c6cf4dbd812636f40774df5876e10426f9c0711be536a61578da89be702bc1578dc88c37186c0494df18126184438b85f900c137be02980ff01dd37b638b86b3082537ae2fe86b68bcb014c2f24de98c22024a6f3c3b10821367e6cf81e28e071c6c38185889bc7014c6f14de58bfa19aa032c05300c9378e017805c9bc3014c6cc4ddf80a600c41dc805e9bbb0ca41344da980a63704365865503c2004c0038da89b83014c300862b1b8136de6db81e69b5b00640498dad0bc1196e365865a8d371c2434d46a98d121aa26d7c6130125352e0498daf024d105604984151a9618426edcdd50665376605780ec842b01cc10a4dd78d761a24307460d8cb61b2c3064dd58e1e1a3a2f4c6cb0bd11b1638d86c48e1f1c4438746198c32024a361c6c30dae1c9a6e9c0fb052537360da8dcc9b2336441484dd18b4a11dc2e74dcf88ce2d5a6e6c2910cf21a5438a8d309b970a4433c86950e2a16e2328c7090ca117f638485fc831b04f40c64dc980aa024c6de80f09b8701bc114807c9b77196433482668227010408946078e32181a6cdcd9b04cd36de6dd86509107015c6e146a3813208a4133464d807e021a2f5c883112e06f447f45df8c9a19542ef85eb0bf21a9c6db46158c2a024a2f2c0930c2218542ef85e50bf21a8c6dbcdb700c1371e38486a29b8b195436586a69b87068c0f14dc180ba00140764dbf8c0e19a638c86689b7336e404946278e12189a6dec6271b771c2430a4db98c2e353c076466d8bd619b26dbc009072d36d61bb84bc9b67055c6cb46238e2e188a6ccc05d012636642fc46398de218e26d2cda50c9936c638b864c8c6b1c6431a469f8e2e1a7a6d7c6351b5b1c643094dab8c82063a314c6290de2194a6d4c0ed00ba369e3118da58e2e17e230ec7190c39368e2f586549b431c84374c71b0dd1367e32a80930bd618626cec2651b37024c3338d998e2e18426cbc047010d1bee16e85be8be317c437d4681870a12f22fac5f50d011c762cd8d950bef17dc38e4d958b36173a6c9c5b90526364638686718e3619c22f7c70f0bde1a3c19546bf8d7e17de2fb870b0b71363e12d832a9b1b16a41c8843e9b1709f41514d8981860a4a6c3c5d50b7d36162cd85b89b0706a40134d818b4e173a6bfc189065935f6345867b8e3e19ea6bcc3011af119ce339832d0bde1a3a6bdc71d0e3e19ba6bcc2e51ae935de13b82929aeb09fc06f82a29a4314f41c88d209ae703ac15a470588d62202318c7050b1117ce2f986309ae317bc33f82b49adf1c7c35f4d6d85ee0be4145821e9ad7359c2cb4d698e2219ca6b3c021004612ba6b2c1b1043d358e2d68d6181d611026afc52707b60fba6aec5a7062e0aca6adc2fb1ab3069c10f4d57853602dc0734d5586b60f7a6a9c0b301cd354618182fa8227044c0364d4f8de218a20d5c30104fe0a820d4c1a90356165a4b7c52d0a6a25ba6a6c11d079601b26a5c7170d6535261de8d4786a60e7a1e1c3c3073d0f261e4806c9a8b0f0c1ce4d438622171a6a0c30b0b8d1b6e38d86da9a7f14d42e34d3d809e059a69dc4dd1a5134e62e68d378e1634d638f871c9a67167c2dc4d318b4216e2697c4290856009a696c5b91a5716041484d29835a07ca693c2630455) (q (ReplayFast.packedGroup 6 0x139c2c584e29e83319c07f8c9c9e7f0eb46814f3d8ae2083a79dc3bb17593ce60a28eba9e6f166c2e54f3587b61472799c535010a0fda798c19f1e093cbe1a783d29e5b17642968efe9d773aec03d4f2b9e462eb2723c017000e391a794c52b09793c9e018805f06d61a642fd4f2584fe0a8a791c3b1076e3402775c5b105b23baa70cc2771c3138f61a58e3c9e4337a41484f1f9bca099a78ec313059938de2728e3709cd2e2e07d8b8a9e373c6c07f810118413c6e61380fd18a53c660f4862901e12e3e5c780fb17113af675e81289a4703fc6524cdf976231b407e8c3e99bb348c66e84c919bd348e26684cb1a453c5e18b8d811e2b0cac789c6930e511f2618887c89e230c1409981609e1f19c41494f0d836a096c1054f0b81fe04046114f098602171a783c49d09c900262ff86a507620e54004805e9e0b092437945df8bbe078a6f9c5910b2a06ca357c30305ed196e0cf825703c518ee2088df30d6d183601f806c842b1a6c3574127844a085409380050026183210ac63b0c72196c3058215000e01e2781c45702551836123860c8c33015430c4f0182a2021a2bdc3630b2d15e62bc85c10af531c617f8c709dff0bfc2e34efd8a1a36842e54efb85d63baa77cc3db07e93bde24e84bc9deb0a0c06982a69de714e424b850c87070c4429a808504810dce1b98383004d3bc618b832c9ddf2e7c66783ad19a13bb62d78eeb8bae16fa774c1cd055136966d280609dcf35bc2204ee58b5e16fa771c2710af93b8613b80c9052535ce2d68d729c9310047244edf8b423b7a6b8cd710e453b7676e82b49dbf0ad42dc8edd8bea1c5276dc6310e451f1e18487c69db306bc0d885969daf165c0d882fa9dab02bc6de4ed380ea100c3554ed184aa1852767c5a30b993b361968d2d8d1a1a3c338870f1a593b2e021806c9d9314b42bb4ec789f213d456a4e6589de13cc2758acc9c77124c25b450b9cca34c215cce3b07290ac615885810571085e28582169d8b115c1e9460d844a01e430682149d871bf40304ec189ba07ca75fc35307e13af631c860b00f53aae01a8eaa9d771c5c3044eb98a6212f275bc5270a3d3ad605480af178d3ace2f085fa9b7b01546de4eb1823a01b2757c4a71d5b16cc2cb4659848e099432c82149d5708a403e8dbf9b7e099a754c27d061e0a8a753c50f1d2f0c4c73bc21305e939a66b4868e98e30c7c14282f488fb11f42a285ca8f9302140b347c784d60d1a3d8c2e70545035e06b82a28f4b0734150479381be0b84151478b8bae171a3adc53b0b991d0e1898dd08e6739dc3998e690f491cce3a187c9060a1d6c2e387b10bae1e2c09985bd0f2601c421380d908c21ccc0c4816f18e11d6e3ad87b08f77175470e47938e861f243d8875b0b8e3a5c2ea84470f761f1c27b87929d4b148c2e34ea386b60e7a750c5d50b8d1f2e2c284b68f8b14ac2be47438f961d0c3b7c70d1b091d0e3b787bb0dd21f143a187b08f3b0c142e347438d8a119c23587a50e860f6c3ce8e9f826611923cec7cb00e201d420d84270f3a1e9222cc47b08b11dbe3b787b09d3b109c21b476f8ede3a5a74dc2e105513a66042813302c93a5e23387a5084e3a561c284369d27176413885769d2309dc18b82b49d1f09f41524e8d860e0a8a745c6890cb93a260998e8787b611923b7c76f1cef39dc3a14e7f870a130a73bc46b0f611f1672b87c48edf038c3b78e870f4a109c061807500e639dc38686710dd20a4c2c281330a2639fc2324e8781861f2c038807508d21d0c071876f1cee1c3433886c50526161c3cec45908f61e72742c21b1aa13a0e29d85109d03127c28e4e7f87b61f1273ec31305ed39ee1ed845e9cf304cc2304e779b0a1f2a73ac5d904e20d1a739c6990d6939c638685b89cd739ac1494e6f81c210da736c4a30942009a735c5810b7139a623387b09ccf109c22f4e659baa0cb2731c0e3054d3986131822c9cbf14d472ec3030b8d1996332822e9cb7086c28f4e5984360bd272bc07500e6393a3adc5c500ea01bc039846b0e8614b429a85270a621f1c3ad87c50f76124c28986ef0cca08bc11681b5037a098c3b7878b01c60b7c1544e558e1e1baa729c26b067d394638785b89c9f124c2894e4d80ae1a9c6e38da30c2a003c0f14e4b86a60efc1ce4e49869e0ecc723c3971bf60182722c24b06520c6a721c031013e39061dc80609c7f129428e4e3d80620eb41cb8e3b9bf6017a71cc53507e938de25285569c630abc07642178446068410b4e05878203dc718839c9a4b02140b14d1d895a381268dcd1d07fa101c68d4d1d9a4a0fec68e4e35804602dc05c83a509a7134c26c85969c67109c2324e3185760b0411ec35f06ba165a11dcdb302ae08f411d819a9a9701cc1288d4a9bb30dec1f74da59b4a078a19cc2af1bb218a40f0423b86760ce42e3415d847605743264e2f88e2063a6e2cdc503c938b613e82a09c570f140364e2986a60e722b6c52d0ada171a713c5270a41389624f84bc9c4709ac32645718ae615c42e34e2188a204aa70fc0af024d387629685c69c370d2c1ca4dc59b8a0e6260dc4cd1835386614886710d1a0caa2f3c0ef1a9e179a70bc43d01e136ae3558daa9c2b18d40934e1380420762708c30502c1188606586210bcd383e1a983a49beb0d2c6d641a9835207626f9c5fd00c137a62f6866e9bbb) (ReplayFast.packedGroup 6 0x42261e8841720ba0f7c7458b4906c2426c26390172111427682e88e708ce23ca72ad09d20fe3952853c31305f1429621483de9cab04ec6aa846908d62c842cd90a51caa0dec27c8aae9cab0f4485382131caa393a853c26d0a5a4014181823f038a34bc1ef84f9086e008c7f78aaea14b14b427c8aaf21470dec20b83cf214319341fb509da0fe427284fc59305e942761e8846908d62c8458b859b070a1b2c8348b18a1372d042798abca1332c5c84bc47b15e9420e6b486d7052a420c25b5095950211ac460508f8d96425438685b90b36423a84ac52b0ce20a5c0da84c4a127128c848c1c9097d423e2ce8b50a11b24142358b46a11713e45635089a0fa28a2843c2db203d421670584e2a1070d9c0618436a1032744235889ca0ff109c09b8460a0fb0c5c13b8d310a161c3438587150ce21ba433d8693205e14346ae832b0a8a028c798507b862e34c4285870b090e34d46c0507983063bc283bc42720eb0144839c04d086d39f60928e7ca0e3150c8138da11d9d40b6295902ca0df0a142d88596a0db35a48174fc59f8a087a771c5d91dc541ae295849d097a0ddc1ef50699caa409a833c50d1b423cda832c1bd20c70c5c70c503b84b640ea830d0271b42415282fcb5508ce2cda82ec52b1fc1416e0cc8166a0b3163c26f505788ce23aa7e2c4a31f891f2e3e58290a0ab150c2d185ca9ce309dc3818e70a03f07bc80f50538626414c3184d2b9ad234aa829c27505e9414613683829fc33f841ef504f887a2f7a826c28518e20c7c2d882d91ee20b12825c4770b95403633886e9201a0a4a6c7c3131b1d4126138833ea08f14dc81950459e2a3f9a821ca31206225aa820c1bd1b2336446984dcb837a09dc6e5503f8baa1bea81ecf711f2940ee0be8332a073165417e5037830605fc3ff5035882e15d237dc5b10df540ce12d8578a06306f4817c27705213e6e1828f9a8af70d842bd502d8baa15d2815cf4709c607d42bc502985fe1e2a813c4970a861432812c5bf03f615da811c53709bd408617f8285063e0bda80fc5b31f29406e13b901a9fb30c5c7ec501d86c612ba80dc1b505214066217813908c1405e1428eae9fb73f6c4f547098e121ca280aca271a622cfa120c30307ca15c41204d9184ee3642809c18302fe214a808c467108d3f0e1848fc2a01f3a8420b844e89cf139c2dc500d8b0a144a805c355086a009c0988164a01313d427c89a6a00f13d427c88d09f47009c0738fa29f573eac45c5005803e0f7a801c1830fcd400623b8ae89fff13d427b8adc9ffb0e1c7374ffb8b3639427fcc2d505853fde184878a9feb10dc2258ff3816a039a285c3170a153fc61bd84371fdf11240734fed84ee0a526edcddb0b713fae13682449fd33f5c4e84fe78b4e0c5c2e64fe583de138a7f1c12f02c53f861b1835509793bce2ce8e551de53ee637283131f713f7e1be8ef69fbb05c41634fdb862e261a7ecc6731aed3f5e23389c49fab12747e84fad84d63eb27e9c5a30a7a172a7e8c5af09bd2b5629d854315a93f3e29d85431699139e273870c9f9b11ec78b4fcb88f62bda7e4cd771cd20cca7e3c0a70c213f160d384c29f8709ac1224f819f022b6a7e0c0e908813efe02883f69e933d246984fbd9d0614ec7ddc6e51f731c942e64fb78a7a3b3a7dac4f316813ece0e884c49f63234c27a88d09f5f074425f4fad83a209127d5c18110353ea60c487d88c77028431d41278496049a702c1111c091c7e059871e801302840044ed180ae3b4219cc255067135962c98d649ed314a47b44dc3806a370a0d1c05703453b1e2758ec69f4f026c03d4459883a116274cc3051d3136de2968db68dcf028c3734f7387f23dca06bc30f01ad3d6e0198f5a8f270c1c3c94fa1862e36027c7c27f1f1d3a062928e809d173e8403780730eae1ebc74587b28ccb01bc03987450e6a19943a04fa5809207627d1c355086d3e863ab81bd0f5d3e7e26885de9f3b04cc2314f9b826611842ca82fa9f3306f41174f9782663de2332ce57037a19943774e8b845e3a2c72b4f95850a0b123b9c7730ed214b43b8853109ee1db23b9c52d0ee2111c3b9853109ea1db27c9c5a50b953e46233876a9f1f0c0417a4d6585ee0bf41818d649cab39542dc4f8d8b2613927c5c49f0a4a12fa6d4c0ff1b513e266d3805e9f0f09fc18082f69c8f088c33445df9c8e177a2d4c5a90b3e16945ba4f8589ee13c427d8b609f073e0456c853915bd3e0629e853b15a53dfe41a84ef105d2b5e27484f709ea2b5a732cacf1cca2b227bec3cd0c193dee0cf825503c13de621384609eef165c1ac8f758952009a7b9c34d07a53dc60d6821e9edf00f41da84b506d53db629384ab07b214727b5c1a503e53da610d823e882b092c053856508293d9e11a8f658096021a739c3691ce610427b1c46107bd17de2fb85ca9c8b051c0c74345868a391219bc3371dfd3d8621e80ee9ebf098c1994f5d840212fa35fc59f0d7e10fa7adc1451eb5068e03981a30bc13d6e04b807a9eb308047abc49d1eab14b425f461f8c3e18da79cc033012e3ce27a9c3851ea312f47a7c591086d1b2e2958ef68c5b1204365862c9e9b067c0f048838a7a0c5c767465b8996196a127c24f11053d2e099828505ed3d2638686711aed3d1e24e84be9b5309546d44f458ad6171a7a1c5d91dfd139e338829689c7))) (q (q (ReplayFast.packedGroup 6 0x10dc0618fa31212090423090191f2e1dbc44289151226244448084471fea06f4467907711be1f9c207847705fe33141f1878a9f472424120876f20b924261c28b2d084e1dbc7cb846104823e8c298846b122624442238ef7119e13c44844fa3884e2d542988fe884831dbc5968f97084e3e8c6e7824106f62d92120c43708d6030c2db82411229373e6e78b529f472cb480c83d7070a14c41b1802720ee13121b1c3850a620d8a596c76f1f462cb482f8467166a2cdc592907f888e13dc55a505f8ede3e8c596905d96862d4c5aa844709ee2b0282bc0eb200b0bac6364b6596ca13d427d8aca96cb2d9427c8ada9f471dbc7d18b2d08ce2cd427a8b249fc3098c70cc1bd1c313e8e3b78b53165a373e27a8b42965b14c47f047cb870a3ae23b7d07f024a42ec83f876f024a373c83f876f024a2cb23b7c7cb010a14b483f900506063e8c82e90ab1e66415c3b7505d810a14b480283031a5e415e10c81c504851f2e82e812520fe1f2c5968dcf88d6415a596cb1b08d223da3e5c7cb1b9e2ce23e5cfa320be166c8528fa30f96119c59284671e5a29c483d8a21050a423c84d84eb16591f2e4b38b43037a42b42dc80c30e1a10dc36d867106ce1f2a3a1cd350e8542ee4e084671399417683f905c985711ac4e647e7917a23dc22588df03361f9c23b81891856320483b80e6a1730c5c85bd02f1c3219bc12d8d351fce42d629b8576a16714bc72e50b188d6244a857c55b0af142b65aa84e71399090648088850482244a092d07f1f460492800c47320013e8e2ea852d0f3a0f7c0128023003e0d842258fa2913f11ac44f5069862e3742828c46b127d403642a8fd9819205fc7ec4fe9870a131483b8ff49f7303ac62d4125824a41fc7f4907f20d23ee48029051201a34ba828d0691f72021483f90052156414479950ab87c2105c854c43701b2113a7dcd069024a41fc8528fb8a147289453a8317167d3ee67968fb920ba41ac24990a308ce2a044b58b5d14620c5c0de82770b4e420c81787230cde173c22985eca14728944af8b1f14ea2cfc13b85a7037a0c5c841868f0e463bc424385ce9f733ee4847509b8b6612a42cb506b9652119c5a35069824a41fc829505988f611cc57e5053a0a62c7c23488faa0a7119c23588ee824b41fc0928fb9804a0f7a4c2cf7105e90d8e25184bc824b41fc2968125060640146979053010a1dbc83483f6824b049483f905320ba14b41829067213a41ac84d8f2d060a423c835859b09263ff4275898506c60f9c3b743639ffa0c142968d5507a20fdc21b80d102a6009c1b190590a6e14347dc8d6ca0b341648444985932a272c83d8984a13b271c23389d2a11f0c14296828520d64224098908f213734bc84cc081070e0fda847cffd004e0d541fb8153086d422610f82faa0d714b41f083df06c241a621b80d9201d419e4de84671391414e092907f2017402c44984691375402e233846b1121049679681249fdf09dc6c94e779452119c50e4e5588ce24ca120c59b037a139a092c12520fe39547f78e77010a4014805846704823b362cd8ecca0170214802900b04830904828c76f201b0864828500b8b36414a73bc4931aaa0f4473b900d08ce29dc2758a6f09f229341bd8417079e297423b900aa01b124c5418a6b09d629ec811837b2019408e27c8a4ea01b105c1e78a5f08f6402e833853709c607f42bc4e779cee402c85283d10b3614b4182900d086e084c8474e77860a408c23389611d9a39dc27c837b15753b362cf8af29cef06f429684f91576105c22483f710a201dc2dc84e703121c340618ecd0cbe10dc189822f0b2a39da811cd5507a225b40de9053204613e41bd8ac6a0a7167c57f5023892613ac5a885b909ce1c3406186e9086e14342c6859120453fbe83490530b3641ac2338fef06f613e44634fefa00a0f44844826d0a5a4014181823f038a34bc1ef84f9086e008c7f788c6a0d741ac1bd84f9119141ae80283d120d6422610982191a5e4032835c26d0a5a4014181823f038a34bc1ef84f9086e008c7f788c8a0d33554296906908ce13e485188c6a0d314b427c90a31191414e47e846711e1049672a907f02493f1606184e6824b049482e8a6d08ce29e22f7c8b508ce22da092c125200a0c0c7e2808520ba414c2338b2b0b3609043b7821905160e0c17a85b904b60c4c2f75053a0ba2d242cd900b048314b41e88f3304820f7c109836120193f161e88fc508ce239c478906b0b3641a44744fc587a223cc47e906b0b3641a447a412587a2427418281251f8a119c5368a7720d6166c8348a6e9f8b14b41e88a79150629ac1c2906b1f8a166c53d8497204e418483886eb08a6414a092c1252016119c29683d12112084c7e28b2b0b364294806c437018616e4806870ca113119c18290890b3642642ca82f5062616e438587151a6a1a4c2e78487065942662cd83050a5a10dc847d09b01b2403c1fb5089a0ba2caa092c12520170d541ef476f860a402a092c3d1024a084c8528437211e030c5a4900d0edd0496092908907be15fc2c28361212316e421b870d01863c3a092c3050a5a0f441fb80812122166c84d859505ea0bec189812520e216e4386870b0d8a34d42e7909920d62c6422c8af6a1370c1421b80c302a616e417d870d04ea3c3a848c52d1692423c2c890911a5d423e21b80c3211d) (ReplayFast.packedGroup 6 0x2d1488c8b17130a28a4236832f1ea22d0c5a4853b12c6098c57a8b2d08f616941898f150ba52616236832f1ea229e44b183050f762d141318b4316921ec618b853b208911b63d8832f08da0c143dd8b5309d2256c5a547b1865e11b418289670f62273453e91190f762d4c5ab8b1b037a2be42d2847b224e28b459683130b9e1ca434990c68127024c35e84808e870a144c28f948acf09dc790446d865e159c18287bb08da2bec274895b15ed11b619791190ace413418287bb0e86124c4fb846d0b4a107423d8c6f1bd2172c391907f145e13a44ad8a2a9bd3256c37b4c6f865e124c88c8567209a0c143a189f70f7611b423d84831302273c29d844b1caa1ffc075895b0aa631ba236c493027626ec4ab8ae714362c740de85a504ee14ec23691130d621bac391850d21e60a4423f866f07a60d442f649f7964237a44b64743860a1d0c2b3c32f0f6244641828567133b0c94596472584c63c522f8c3050042433a2b3c7bb092626742b3892512da255c4a68969125a14ec20e8fe720fe1c8a2b3c4931f9e098c4fb8e190a763f340de84851fce3e4c509448589261c8439286db0cbe1ba42f88e3b0462143424285669f9b26047e689ae9c33124c6f4ca3315fe37a44e949f79376286c82b8e18933b2a0c5358a5f132229fc4fb85a5083a11ec4ce505794360c5c5904fcf945e2c744e78afb1bd306f413b841d0b5a37a48174aed8b5a09dc6f448398102059a37fc98113a643cc4e746f79f9e1bdc5ad432f860a3d44197904d0dfe446489490010906112c72a84671cee2ba482b88468dff0cbc82683052256446424184670dfe2bb4510844b08ee395482b884a8dff3d441978839225644642418467060a1bfc3dd8aef09d2256c57546ff860a1eec233904d0dfe256c6f646ff88ee0c14826844b1caa119c37f81bd20ae1fca37fc4770926119c88987230dfe41544ad8b2ea22709dc83f910d8836420a836c1bd20d941fe13b85ad0c6120e6182907f22321eec23389c309ee20e283fc32f060a1d0e13f82e30e85267613b899c9cab05c407b8021051a42224cecedb21e5256e1758eec9073111c4ce46ffa1e61bfa2e8d1211b4217423a1c0e3054515fe2a98cbc865f0c143dd91191ea20cbc88a832f1ea2446418287bb2252443c2338f5120020c144ac8b2515d2098c29d85a5223e172c1428b2d0e5215fc189911c8e4f0d9c25b46ff8dfe2bb4508853b165a0c4c2e846ff8b4a37442e583130a762cb4510448580ee0d9c1e8910c865f112c18287bb223244ac1978e55222637fc23387f31296256c0c485a50a7641fc2e587270daa1594246432fa256446418287bb2246119c197912f109a2bbc0c487b1138606f48938a23165a0c4c3848dd0865f119c13184850dfe2bb441c853b20fe06242d38a11165a0c4c2e88f13065d1bfe242826308ce169437f907f1382212c0de8189224e0ccc510868b0e862cb283fc4670a76172c39287290be21a4c2b3840f09160cbc1898317165a111c50146ff88ce0c1483f827f04c614ec2bf85cb0ace1ca424586931ebd1216131846708ee1214576853b0ace1bfc349912ca25f11cc23b8aeea25b098c8749124a2470c143dd912308ce13dc2238a4ca257446418287bb08ce2cf422384f71575447e80084671cee447c593512988ce2caa6ffc4731bfd449e7d08d7b205d43960de90e4a24b11cc23b8838a247119c5394a5d88e629727ddcfbb2243124c287511f84c63c5a76bced7211144762b3869309160cba88dc3d721954466213905f82660c1482f8e78a22f0bac1a0511588ce2c9a889c46712b944466c48702a21f119c53647b1860a09fc07187b0a21b10341f84e699afe39a4149462f8ce218ba885c30521120bec2138ed8a21304cc7194d399a7216e2883c1890fe5441605f80f6a2070c4c1098f8e81af0b9406b51018dd61c8c76750ff85d639d287ec04b02c943ee20e84711ac543e617685bea1ef14ec7f350f58b462a92753c49720c218c41e8841b08c91be6130825d01251bde29c8b508aff1be437b86e91a6a172c2e8857f1d4d43ce29d85a70b9543c60f684e4a1df127426050ed88de3cda875c52b098943a60c483329d5b127475650e783ae1312872ce030521438e86582f4a1c30e7427150df8b3616842ce8a429ea30e147a850dd892e14e42874f51860a3d447cb813320bd26e686d89c708e226e286dc47708e626b286cc30505ee435e0b68160a1ab13ec4d14f51860a14c47a884bd098a164c2508d5b02a64322869d0cb05ed434618290cb004e433e0989088a19b119c4af50cb85160a3401350c987be0fd2863c96714fa4316131832aa187167c2d08a12a183166c6c950bf8a763cda85ec1f70b7d3b3e24b85431d4e3b3a82dc0d920b542b62d981ef093a13826c4c41b0b0e362252ec47714b9373613b8dcca1573c542e64f9388f63e4a7a8c5311ea1429e23d8f3683e307c4847c39d09c9417e0bd8d6ca0bb14c47ef503d8a621e727f4cfe7062e3c527d1c213214d36266c484369eef14c4662c38509892cb61428915860a244609782f6845b0c14330868f06560ccc189817d05ea059c10980770459242629888df870a3bda442c64d079d1f9e013828b1eed09065968f970ede24247d1824106f611ac488890109ee233a120cfa308d609021f1cc71063e40f2120cb2d084e)) (q (ReplayFast.packedGroup 6 0x4967a880d7065e446483540d7865e035c13f8285024a0a544e68b5512ce4104516429588fa0a5409280d7050a3d4425b85d3090a13d479689688ba7124c74585d3125a255c4b6893515da0c5c22a907120f9174e82085d288fb0a54249812501ae0a1413f82751302274c2d0847d1376213c2dc870d0e161c0c69a84531e5a1bfa427c9810b4226442dc83170e1a1c2c3818d3508a6365223ec12501ae09fc14a8285130216844e98595060a04cc73c846508de0f444274295865e049406b827f13a216544b58275092606f48418723050a28c4146828b16ba169c25b8b1f1ffa009c1ba843701860a54337847d0bda2a042298fa0909f16e4386870b0dd234d47278fa31b29049609280d7050a1654427905f129a119c538494d81ae09fc2ca884f20be049423389c0909f049406b828504fe12dc241884f08ce2884495893320f62582427c4b7024a035c142827f08ce263c84e45678aca366a092c0d70b2a0cbc82f90cd065e035c13a827f050a04942ca905f1fae0a3414585930b1e06f42338af1144a3cb47fe85ad1676009c1ba8437018603642278295109e19bc075867b056e13a40ed8f931661049619780d7024a11b48664125865e049406b828504fe0a3414585951ea20c140de8467096e2bc45128ffd03b2009c1ba843701b2213c72a82ef1f7112de06b846d8b2a417a120c43707ce0592092c0d704fe163c197846708da271206bc4b701ae04941978b551ea23cb46e740d7848212dc092911901ae2cd42498485129a255c6fe892c890b410427a8f2d145d11f60de8b1f092609dc2b38b2d08a63cb48798b588483035c25b832f12d606f488c8b1f15fa10741208a310b5a159a120cb35024b035c25b8125065e2d5488c828f1ea2120c6e7824109f217445604125890a12dc88c8dd90b3604944a6895708f616e43858d351b2a08b61898914824b121406b8dd92232120c14784b7024a3c7427a84f9045a2a8459b8afa845b035c25b8f511d1608b212ec429211d08b623d841d037a166c24985b909ce1c34385870f01861b6c3818d351ade08b471d827904f611f421f825d04c200ec02c8df49e3b13d427c8a7f166e293a2e9c48309260a3c27a84f90ba62cdc502412589060a3c27a8b1d09f204942e88aae9bfb10745764dd9890a446406b828f096e120c27a84f916b62cdc56349f7894e3dd22e8c52d06f637f2242c32f096e446458f80d715fa107424989f709062a0406b828f065e12dc4b581bd16ba416457e85a5083a12145ac8125060a3c746ec844905b62b143a183130b9e1c8439186db0d82174471d4dd98a5a0cbc182844f201e376278ec58d0b661b5c8808b4e890b14ec13184850b951b0e25490f08be316cc78a40d7896e17c406b86c31399372e2148fce81af372c25b904d01ae13d479689ce9b97413425b8dcb2232264406b859b13760c142dc870d0e161ba469a8ecf13963c744c08fa11ff711ec4d74f1d83de16cc4d78f159ade34d420e847b0882173c0748f1c9dcf04cc17b4ee388f62532757c32b082e411a6e5c4b7209a274a361c30501c6410c15340d7896e0cbc4e884b7065e0c1407182a305be2a0436180d710b51b0e18280e3054e356c099832f096e2c7c5ae8afd083a4164151851305a228c2289c5a501d63e843618440896f119c25b8513209a44644e08a71166b04bc8104ab585aa1612538ca7109ea3cb44ae4a71a08213d47968a22938313d479689c2922314b420b8ee28b0b176482445678926159a2a2cdd11ff61c8a25bc513060a372c2cd9119096e37fc2dc870b1a6a36541898910896f27040de8dcb2232120c289859b209a29c42dc84e70e1a1c2c389870f09f213d406186db0ce21ba469a8d6f0daa08b4148825d04c216142c384b706ce10dc2a28b35214a3c5455a45459cae151454f904515dd15162cd84771ba210fc79b832900b21514308848c94e329c427c84f5149a2cdc5394dcba232144c8268b39090613e427a8abb167a2cde20b852d024a37624e0cdcb0a2641341828b372232270486d89ad1dce3ff480a870b1a6a41544df8eaf2136434280acd3313593b9e2cd841b0b1a40543918dd106260bd47b882cd0b7203a4773870aa02b1c3c6994dcba02a144c6e5904d2232120c510893320f624aa510ca2109f2410450184f506f6288c822c1251e2940566e58513209a44644c7c98f20f625fa6e5cb37065e44644b08a27206219e438a9014944341146e58a20966f413488c89c68daf1b5c6b482970522030c2c287278e4e10da289c4670a252cb63908723221a1c0a289c12f0a2517461d5843e8a2741fc197904d060a0bdc17d91190626084c4e2895f166e2bc46e881bd092611dc39085d10db6197c374853b1c763e642898b3b06ce01dc1e88b2ca18f09dc872507f865e446459f504d860a038c153812f1ab541162cf85a11421410e0e381d31f9a40166978fcf86ea10da7e6c1c703a6009a7cac5b303de129c7c9c39b09c93c861748e749e2b14b46fe4e718a5a0fda70cc53b21e636842874de98bb226126ebcdd7082131be34a8604965b14b41fa4aed8b4239c24fbca3115da410a4c2c52d0f39174e7e7896888db04cc213910b08ca3ff488d432f88da0cbc7a885d308960c1488c8b17209a28a44298af5090639540758b4908f640122e9c32f1ea211b453c83050f76) (ReplayFast.packedGroup 6 0xc340e6823e818f09ec0638292a30b1694075831706560ad43475183846a19328c0c1332041109610d8c708033109400c517f833e09240f1517d8bf645ee3038f5a80130284004517989de218259bc3171ae12cb659b8b2d10b945de2d982cc88b70d8422d83dea2eb288401351738a6612fa13cc279052545c62e28162a2df009400e830521c537966f28de2a2db109c743516b89ea23fa8b4c4731e6d08561a683d5042a0daa8b3c53b0a1d355e0268d5701ce04e417b4f75894a3dd28b2c531098938b61688e2ca2c7154471f516184aa079a8afc3d706c935862c68d608deb133412a86f4a2bb146410f4f9f88123e7a8adc09500c1456616a81ef04110ad633f86c1056a161c22151579e263bc28aac02101cd454e51080e6a2a302bc094514f8616058a6f2cde504c9453612a86aa877b0ef4714514b8056017a8a4c07300e22fc232cc1a104461962307c69d0c1d451e47a87e5031222ea8a2c8cd09ee242a6a9c0411aa5393607b801b00d91bce1ad83a4802339341cb8011002e1bca8a1c477102b20540c481830fb9205640a8181116545068a08a83104a06044615141a28223f40bf885ca28306240c187eca2031494880513f80aa015c15b45e38c4e178c20f8edca27b02cc07b4f1f813e3c7c0304f2183320c2c790513987f2104a028c05103b144de18082a6a26b038c7544edb9db6173a891c5270f15447e45b911f0b8a44dc89c88fb226a448c47c513585d644d487f512391ea14c4891513b9a52083289cd13711ea447c29684ef11f144de88f852d116e447c47c895b226e14c4479513789ea23ea89ac16d0b0944ce0f785b3226312942704197832e0c8c19e511d860e447288fd11f116d44b61ee845ea2570b7c892c1cd0355448e27488f2a23f448c47a912511f21764138833f11f613cc88f433f84e20bfc19f5125a24623d4277902911f5448e4ad88fb1e8623e427d84f511923f7c479434385fe0be40b48342a23f36dc464433f85d6175c19f816d068d0b3e1678d8aa23b0b3c7164d9d814e0ff46ce511b8a5e3d0a88cd0d30176009a380c5a70e01444e22b8c729ae3169c6b88d808d531aa400c4df180a637c2886c02d015604f404e81291f26017a885c0ab0251326628c855698a3326464a843d18a13ebe294849f1f5d440624f851ea1e3030c74e4e5b894a396a872c4272149436e2d28d711ba14346099859505ed062e38a86930e261b540c5848d014e0cca691cc6d1a462ec2867c133219b0c1417b4ea58bb23a92852c37b086d3ca61bf8f28a123164c2c582c89d673acc0304e598606396272dc5291cb517a60cf85e91ef53eb61848faca10703ec76e4d1b88de346a7bac5231ee941fe0428e38a0fb14ac8734f698a663eca792c5d51b6d39fe2988e7e9df30c0c7b44dc38132370a6f7c5271df1072e29981ca9b730c0479242b980aa36e2004c3b70062017a002c0ff00120ec46a78def002a001415c5065808201b23d2c30d0f49417e25e909306e5416631a8e1ea0ab0c4469f504d8192364a824c55b0ae9411e2398d80a02b14ac80a8311010a07447f550458b8615f2821c2c703ee0b3207ac0f50591405629580d7093e1a02807c49d1faf16cc0f7908e9b6b12846da41278132049a7dcc52b1f4f0e2c8734fa3858607d425f85930b160b1a7c9c6350bf5136e26d85969e37046c08c820e9d1716cc2724dd5a1963a2c01341cb8946072c25f40b981720592578d05915e22c7a4c7c0270262434a2d4c5a9131d0cc66ea833085830b042cb4b8b9e362e445c58b849eeb154428f4d058b86059a67cccf91a0a17246834f5182ea05ec17b4f3b80a212f278ec0371f4d3c561aa80269dbb02a40774d1b8806346a76ac2c902ee0b12339c673052104b6096816102d60302748c5a71d213b3e21e8ed49d2f0f5c1f74701a05e1c047484e8b81a204c486c4e7d8b363b746c24e558b6625842cb4e3b805a017a6fec2c9017e165a6fac3af1e7537661408283004d25861438dd892ab25b44b0847112a9376614480269a73166c69c45f78b3617da578c47715e1373e09680cd0326057a6c6c41d08f636326cac08507e535862ca82c4966f4494422847b10752cb64288afd88e2210a560c5b50b2d29c633f8722944302dc05c859693c70a2416249c182de05824c7c59d161925de294821b062202140e88242890b12143ad497388361c0a4a6cd591f1d08ae0de86d70cc208aa496ca4b13e603ac409484f8b36167c58946ff8b36168452446c592e606f44f145f193da13dc4d445d3892614322c4c20f1d960822284c4ed16e112de2d28f1488b311ec22c44859d2e4482150cfcd054111f618b832a88db02740304459883a3582197c26320c90ab64bb81bd13d90a560de85a72062449c13b867908a61622120c3170e123f9a092c6ad0d69035e06b8f51024a0cbc5a382410b2a09d413f828513920a5451442419ea2035c1978125168e2d242cd9119162e0c1457a85b908f6166c386870b1a6a090473e85ce848334d45a186e91d9e2d046b786c50b36107423d84590882173c79b850906261c0c17a82ad1ee217c4514422d8b2a0c1409984650482038488d4125824a035c7a8822d08da11f2116c12501ae3d44233911916562ba42cd85b90e1634d41168dd088fb0a1413f82750b2a419c73b82959ffa168486583752121)))) (q (q (q (ReplayFast.packedGroup 6 0x2f340f484c7049e078c0f38bcf00260d145e282af17aa05ec5ef84031bc90d160b88179178e2f7c2018bdb06b6094e28c8e2107bd07a604680ef179a094c5ea81e917be05e40b78bc5057b36a45e4425382f62f7c20186f317b507a6201834517b503be07781e917921a9c0b4816f02da2df45e38bdf17aa048c0388be117a607ec0fb8bd11796027c125802f04a60af21a2c3c11d45094e1dd854e83d3366407780ff024602745e28be117a605dc0b8817903ee07ec5ea8bc717be2f2c5e8824b00e200bc0f48253057b2f7415e8bd90766101c6f842bd89ba09961e083a284a7014c1dd83fd082907a607780ff178a2f4c15e81f7179605c45e3807103f62f440bb8bd5049605e45ef812317c202742448bdd03d2391c3738bcf0aba34a469d8419098e2f641d384070bc907a6029866b0cce17f47698e43237503be6e080ef0146027c0d6cbc90d4e2df2077ce1717a607fc0fb8b7d1796014c70684d70c022f7c33680ef17aa092c7698bdb03d22f140b58bc90652391c3348629179e08845f081ad22b907a65e981ff01de2f541258b7d1c1a180433684d717be17f402981e903ee2f2c70b86330c46094c1a28be1179205a423c8eb504ca3d841118bd91a762f3a077ce170c4607a40bb81731c922f1475a8bd904a603bc5f083a51d8111e60b5816902da1c1c5e28bc71d6a2f5418a80ef00e204ac23c86149c9305dc0b9817b178a3ad47b08bde9c2f17e47068d988c5309343144e0d9b82027c721806517ae0ecc7258bd883d346a40f44de180ba018c05083b907662f745eb8d4917b107a65e581e91b811c1e0b58169178a38345e341e983d22df401782ab013e01742fc862305962f4c15e8bc50e0e0d148d88bc6859705b40bb817317920b2c5e24687877602842a7c3fd1be1135e0bc817b02de2f141a28bc88247101409144099c9638bc1ce412382462f3412b84cb08122f1407f8bc902d205bc0b68bc71d6a2f7c5ea80710b920abc0f386f10ca6195c0508d4f0dc62f7470b854f17b21574343440984ae05ac5e4809d09fe18e2091c05300b6094c09184d7178a2f540b8816b178e2f24038809d0d562f4c3338de0880b10241ff840517b22f746f2cbdb1bc70f0470544ff874e0ecc1dc8bd91c522f5a129c4ff02da2f2412980ff1b3307a45be44ff83d22df427f8071178e05a45e480ff068913fe5be8bd504b213fc07f8bd3179207ec0fb816f17a22f2c5ef809f0ac200bc20585c90c3237c436483b307720eec2a78bd917ae2f742638d4889ff2df45ea8259068a2f240b4816f178e2f7c2058d99005e2f2c0fa84ff013e2f426ccc16f17be102c12c80551b32027c6e0cecf17a1094e0f4817b17be102c0b98bc700e22df404e812304a50d16767834485970b2c5e343459bc62f845be809d17aa2f446f282ab068a37026f2cb7d17aa0ca4125809d23522f2c0178de50442088c5e781ad1a7634a410f8bd9098e14647248bda9bc72df404e8bd51d9e2f442b086e70cd646a42fe8de317953b3e0fd8bd29bc307ec5e883290c53158413444ff80e218a46f044d782da05dc0b9817b17922f145e38bdf013a03fc03882539d9e470c5ec412396fa022c1298259049a2f3c5ea8bd1035a05b40bb817302f62f245e28bc71d6a2f7c07f81f5179600bc02e87070bf2180415586230d8e07cc7b081fb098e2f6409184d71c962f5c2609199077220b427f83c10abe2f728e1c0711bc200c4827ce4b17ad0e961d284dd209d0e9601283a5209f413c5ec4629805e18a28e0c3f9069a0f528dfc1fd06791a9e0f281e983fe2f4a0f2c1e503d22f620f2c1e502d62f12352c565227107965e684cd1a9a2f5c1d5834b02de2f7c20383970d4e368c3528d4f03ca0abc0b68bd483cb07940098e16a37b16dc2274f19869a3dba0f4c3c51d62007c1ce400f80aa0abc00786151b92194400981e8801f00340078f188ac7158c7e3462997a607dc5e54015802a005c077862903c546ee6d28bda9a8b0d6c6a2504f82f6413a8dcc0a100c146de1038bd2a36b13340f151b3821e0f228d8c169179146be0908bd29b4b0f845eb46398996369431c51ad840a2f4a6d2c003001e36928d5c30502cd46a60fb8bd299171224645427b8a5e09b413d4d519ed6084262ccd3114792fae1818d5097cf2f9c113822317d52f9e5f3822518b13d067a08baa9c5f0d7421b463984ae37da094cd4f0c72191c0778e2f0251469e0b980c081e703cc06051a5826e3e1a8d1c5af2263154489851a1802a0e526a8cd5102e60bd28b6c48302ea45b28cfc17f048143d62d290f49f9303247e4519d83de083a8cdc1b51e8d3eb62998faca2af0c2c70e4dfba2ae3e8261bc26d0aed2f060158dfb22b5137e2c7859309bd2e6e07e8c36970713345e04b818a563d0a5bfcb8117362dfc1118b82973708941138b9aa17b12742d784e5217a3d1a67bc5311e8d332e66584cd19ed3e362c78f8ca3332f2c25a8bd69ca704fc0c74ba58612394a5ccc2ff05f12e065c08b9904522e92393c5c30b8a09b42be45838836160c39351978a5e3a827a7c3851e9e39fa8cac303046a464e0b982faa32323c42358b208bdf17bc235846914d5463e0cc80d90f914636181918b0432438a8c5c0270272434a8a7c37507ae38e219bc133045a453c19b82f6a313021418191879f2e04cc0b7816284f7) (ReplayFast.packedGroup 6 0x439a414d02f1af63f9a3c8c5511cb51c1e26084c50b26171415346f5870e10da169c3071d350a96293841707ed036e13e82d301b60a92373c30d039a38b2333c023003e039a31cc6670c711a9e6358c3d01fa2eba334c4711625199e373814f0cce19a4185834102ea348c16185d9016a3bac1e880e103de07ac01385591eda1a9c36e86f516662ce47798b3e8deb2bc427786f195d611dc58c46a78de22bc423d84730d4e13bc57b46f18de211c45ae8b5b16ae3bcc5a846f196222c345898ef316291b9e33486671dd60c9c0ba8169050a0bfc19e8d23058e0d042d985c10bb23e8c373911f08ce23b447384e911d11b9e23486dd23222bc423584ef16311b7658e912f16791a9e23d847315f519b617f83408ccf0c9c3368169050a0bfc19e8341058e17042ec85b31f46199c2338469223d19b61858639029e0d042ec85c105860cf477581ef1f46199c233885b10b213bc42a4669858605a48df46399dd6179431c4667908e213427488488c734294227462b9052119c415462986f60fda2f2c58d0b2a0b1a2a7c93f08ce24f2290c277209913fe142847889fb0c3c7314479860a11e226dc0a31b35135e6c283170e2a34e4349853720660caa26ac3d707360d9223ccf511cf11016294821b0a410f0e01384ad043a0e961ed8e268733401401343458a4e14d406b43398b820b3e04383f4859702041c383f4858314d46ca42bd8b26162c16242698a6607447a34141814605020f3c0411c55079618382ce83c339947638ad715c1077e1828081131d070e13f9136835b00c41db91b88283093430a412387f60ea46dd4121893e130a077c2af03c1023626a84da80231abc7b882fc801f0a2405f82c0800700445be8003074e003c5ec839d17a6007c090806c802313fc001c01117ba023400183fd17be03bc0f38b7c81df00445ee800307f22f6c0078bd900270f14705400380062df48d7800316fa003c5ec83c5073a007c036400d878a0e72001c123179200445ee808d01de2f340098071000600345e3817102e62f145ea80ff1f1238c2009c123179200445ee808d002603bc5e681e71bee2f7c12a8bd502ee05cc15e8bc5178e3ad403285ff028204a2091c01117ba023400980ef179a07940b4816d16fa2f1c5ea807104aa37da046c0a1014a06b2009c4c7001e2f640098b7d078a003c5ec8011073e3a8c75f4013898e003c5ec8123011a0e7c751835317b62f5c03a8012824703bc5e6825503be2f5415e834505950236263800f17b203bc5e683bf17ae02340188be11be201cc03a8bcf17b6005e28c855a802700c46f8400f80222f740078bc502d62f2405283fb02e22f1c03880ef179a015c0bb8bd504aa1aac359817917be12240098de716f9004e0778bcd00ae00445ee800f178a05ac5e480a507f605c45e3807102ee2f5412a86150ca2005c08780130556393201ec3a91c35005e0088bdd07f6003c5e28171178e01c40778bcd00ae05ac5e480a502ee2f5412a86151b8e00f2007c01117ba0fec0778bcd00ae005c5e480a5001e10f45ef817b02ea2f545e38eb504aa0abc03886150572371c32880f901fe2df4009803d874e0f2c6ee8bd6802703bc5e68ecb0025003e0088bdd002e2f2405283fb01de2f3402b800f17aa05cc5e38071024600f430a8dc7075e0e6201ec0ef179a09245e8801117ba005c5e483fb014a001401e412381de13345e6400f80222f7400b8bc907f602940778bcd04aa1334007401780222f741fd80ef179a07940b4816f02da2df45e38bdf17aa028421e86dc8023005c5e88011007b46dc5be401780222df41e6803d002d02461578f7a802f005c0778bcd049200445be83c900da3b2c8cc9165003a007c0148bcb033e02440f1864f0c9207041108223179e087c29383f50a322f84870856116bd024626384cd0385005e0088b7d0d4e2f2405180ef179a092402b855d235a2f2c00b819f007a0f24036919921d6007c3c8882d024619ac33386510d56078c04884c703870f0c5ec41239792028c0778bcd04921b9c1348bd502fe05cc0af88ca807b03bc0088b7d235a096c0908208802f157412d801116fa03bc104803d2332005a01ec1210791005e0778bcd1796067c12d820900222df43538bc9014609245eb803d07562f64090806d003e0f0c26381e30c9e195c32886490d9a19ac0e184fd0dce09a414785b717aa0c9c19282ee80273dec5e5401181de2f34008809d179205ac0b4816d178a2f1c5ea82af00261c1c19c862b1a9e001c6d185ff1bc2131c8b0401381de2f340098011013a2f240b58bc502de2f7c0b68bd5002e2f6404f8bd102462f841e081e98ade106200bc2af099a0ecc21e86f5002e3712008c01301de2f340f48bd9099a0ecc008825517aa0af472483459b4e01920f4c0ef179a004c6f18bdb00ea0f040f482bd17aa0d145e2839d004638145e9434584aa0abc37884c707450af60b68177179203fc5e241e99bc62f6c0f38bdf002607a46ef904e83d301d40778bcd0bf217f43198ed117aa05dc0b98bc5178e3ad4781408d84ae18e2009c08d03ce2f7c2018bdb00260ee46d24013880a2f8404681e717be101c5ec80130bf2100c5ed8061006236920f3c0ef179a05e40bd816f178a0af45ea4091812203bc5e684cd080e079c5ef817902f62f141578bd4802736c4319809101de)) (q (ReplayFast.packedGroup 6 0x44361ba83870785434609b8e869cf705ec73d509f8436427c2024e9f860a434474f510b8b2a3a7a744c4271d1143f6217912d004d0f0e74381390785439e68e859686c305fc41543578a4e3bfa05cc219010a02e41ab83611c7102e6182898f004e0bcc05c4a9d9a662a72626c0eb18993a3613f8e8ca1770d2c1b447c58bb21f1284dc1b52011417e06f844e854f417c1534f4b860a3d2a84bc3fb0729417e2ca8436a0a3073427e504f83121232825c311047d40d61369008a067030c7a7502b84b6402618880850a6a0912187c0e3061e10dc2ca82a2a00f0dfc71250059792164473d50038b2a10bc7ffc21d05f5013e02790fc8f27086c169c17b05f10a0e3c982d305063f343c985951f9d3ba656284f716b10b8606f82e11dd13fee0c28ddb013e04227a9c5311ea53fe67058e809fd714dc41441a58946069425f4f2f8b8a0fda700ce010c992d965b28b671ffe2dda4dcc9b91e5e26ea609cfeb182e029c6094feb8132026c6784fdb821e39325fbc06f00ea2fda7e0c30305e928662cf8a189f4734bc21b4f938b2e10be217842d004d3e2616b8f9300b92e6e5cd8ba88e330c0c10d87189dd30c347744f858dee2d4a7bdc139085e0302352c0a7076a1a927b9c0710d553cd60cf91b49e5f3fec4e94f2ba12e2d22789c47308e22ab2787c2ff05e934de6988d371fcd3c0e02091748ac70ffc2b14b7596ea2dec2748b6c96f30dbc74b405d805a0274080805c8a732de429c4ea985a23aa2779c595085210ac7e684fc8e131c247db4ed38b1e164c27043f387e63d941f74ed1810a14d48644d7d9afa0cb2767c46913853b1e23587fe9d8b23cc2348b169d8323d42348b188b030ccc6ed868d0b023c3a735c1c5039e009a633c3a700c12d76196868d0d1e19c43878e6a9237246c2358b5c98b7316c25a8c668be340242f84ebf939611ac44b4ebd939222540c1899284a309541288cc691ef1714723860d07ed215e40f8a7d11ee05fc42b4eb590b220840c187e89d571f6c753c8b10312232274dc1d121d539d680389029ccb107423d843e943316842cd8a189b472bc459f40cf819e037401349879b46261a077c25501dd398e2d2904a9c1b10047974d538a6a383201ec3fb0079079e08c81e68217042c6a94e53812a452a724c02b22b50b5e09e910a832f0b5c0cb45a98b6e16a26a8c52d1aa1391e1e68bc49c4b14947124e2f8a46458a715c06f229138862d18ea6931f0c144c74dfd851237f26f3c0991d5511662d284588e3f006c38f45a98b3616a26dfc2872135360e295902a9aa3175481a4aaf86a638ba54fca9f157611dc557462d8c5a3b726a1cd51041d34860268d829857025c7294be9849246d2092c40309123dcc09286ec822f045c83249eb8b820fba4f4c45d07bd01e604c8dbf00f1279e7958d0893bf162c2c98bce917b038406889f6903f207c0c081891179207e801881e93af1dbc73349cd8bb6397a4dac52f1a85261e82a80d6913326d44f589cd08ee261c85d846b1f2e22624d2c5af1e8e07dc78345e588363f042f24997884e13fa4c3c9b5090627ac4d289e713ae27a47108997139a14b45f488991c56261a4ebc9cd13d615142358e63113126966f389b51856113c2418427134a2734207855d090627ac0ba8557083211947058d2113be3f5427b89d69bcf26d424189cd13d6109c22389e90a8a11ac44c8de71c92279a6f3c9eb0bee14f46f389de985730ac22489a4985730ac4f384fb089627a2718c311232d30ae4da84831c62391c6158899139a27a44f585451cc7109c724ce21132e13fc7ed4e478baa43e2718c58f0b1a120c6158479113138ae0c18dfa9c4317644e6846b1c3a0c2c44c4e179e26173a706c37d1f6538160f78ff89bcf13d482e89d6930f40fc4c34de58852199c7e74da7870a1b2a5bccb7916e2150c5bb4b798a7614f45b7453996ea2dec29c8b7897d30c147504585861216140b68e7497cf156428e4bdd97ba2f9c5f4493d9b4e248449e892904ee030c6f38931052619bc338867b0d1a381417687f11bca09dc149866f0cf635cc49d4e0592920c5c6ae832b1bef076c12d82089bcf369c490893d125209dc2eb8efb05d6256c2c789491276112c3f880eb1bce0c4c86d893e9bcf0bfc1a082f5022644ea6f2c3171291378607582b69bbb03ac3174dc583b635726e0c21d036524f649e843320dd24f62c98591127e11ac233887b08f224f26ddcc8318ba03fc5cf4da988d224f26d3c0e31b4b414443d4d7d9afa0aca6d1c5270f39048629281209b330fec209460f806e0da4307807a9b2b0e942c88e869af7015402981069a770f447334d23857a1382630c4f709ea2b9262bc04d041900161fd8004986f040488644af8cce12bc6b3801d01cd30662ea8c3697c3127c1d28531024237bc0248237010d2f7e1be916497bb01dc5f38c57045231825edc23d07392f666028c1518322ffc32c8c1097af14ec890465981460ca432c4bd588063b125e9c163008e05825e8c04d00920592317c0c9020618bc6bb4bcf847a0e825e6c2df1b712f2e5788b5c83c307847c2850909f213cc5af45099f0a14245b4406b80d608425e4c5271e6914262588f850a112f1e01b8097027e3af25e2c11920c92df673684c0848714a410d830304852ce629781cf1fd52c462148fd686e7417c8498e6d06e6) (ReplayFast.packedGroup 6 0x27dc56642bd88d229ca085c10b09ea13ac15e8b4d08d6042c27584f5057a242c08584eb09ea0af45858b4d13c6219c7028a8f16e611dc16a859f1a66151438583131ade179423384ff165d381608584eb09ea34cc2338b2f0e2a1a4c80f8d7e93c73f5c15ec5b7057a278c2274c6188d639d24f1c10b09ea13e415e8ac30b6e07bc5548c6105b6348a15ec10b09ea112415e8e0515f616042cf84f510b213e453f8d3302fe1c4c38a8ddb0be61a4c19683130496278c16889cf0192139c08481bf037a3c7a702c46b05793586142831f1fba408215ec10b09ea07bc88e8fb105aa0af447c8d2311c12f4e2ca8961070239ba15ec30b05aa07bc7ca91210a6e34e41898e051ac20af40b88e55032a2f4a7d8d11d0b36042c27a844903de16cc7ce88f911c21fa445f84771a661c74691870b0626119c1688d6f059a3a2c7d8900311d93e760f785b3224214dc7ce512183de16cc7f284e10b2222f41df84369f3b3e7469c511d8892042c27a89190b02042c27a8f950b662d6c5898875153634cc38a869308ce35fc59e8313084e43947d880d11a41399623d859f1a6a35bc79b84c91cc9443e1b783ee96cb034c013466d863e19b2166c28516ca0b32745c5b3083616442ca8e8b059a0e34074844281eb0a2407a4f9d86260cc6142910f2199042e1988b4509de2d04085858114f1042e1988af502162d147ce8b48a21f05c41664f9d89de2d04699870b0b6607bc7ce8313050a3d2c25b8b16a13716cc13e82d1160707bc76a43318662042c5818285213643345b583130a89426e0999114a03f0c4c7a54d238b6611dc2fb871d0a6e0c4c6915003a0ee06a27ebc5b7089207827e0cd21086d3ec669987130be6167c7ca81ef0312376c12d820b00b601a408389611a5b03a48bb4c279a5a0caa4f1c1ef0b660b144f18f9512c201a48ce820d1cd609ca198c10b06620c7c7a584ef0b023ec2198c10b09de3f040858c2705b63f5c08583311fdb219462b83131e9644a262bc189065a1a3c3878d33160d0cc60f7810b050a0cc418990cd02e245da198c3310312315a7ebc50f06263d2c8874c27821613bc6138fc1950a2d8c2778f9d06263d2c7d8c46716453e766c287150d2634e4773c5610655393e02d8106866334e46c285610661315e43285451079309e192901e8a1f2a342a28a608217143c5a2894509de2d042c0823d0215160618f82d5203d042e4e484ef168229e408582db11e6214c064817f09de2d040f782850b022d74131831312c645dc5b2c1710d5d042e53c89c903de16cc479828505921124429819b02fe032461380b30216315c073450f8a1e1c7e2358902847b0b4411e450f89de11ac47f871f05a2225427d88cb09de23fc38f82d511720b6c3f181890b660a14233837b11ce236c213859f1a66165c21b8ddb0e1a123c25280c304c61584374890116ba2204287831304263f0238fd01f0626241c2a288da8be33614546423d8356074c3738301050a16cc0f782c90e3e0a844fb823d1d15079613e81e50be202cc1644acd9d1608f47eb40db83a6036a4a2cabd128313ec5a246db88ee17da2f8cfcd2239160e8968acd12823b9c2f884f50b0641044a24583a25a2b344a08ee70be213d456191cf04d6393c5b284931a622bb438686db0ce2160c061909b1fd9160e84d85829dcf13d416f8db9158611ac07188d086730f6419c4edb88d62afa566d1c9128231845668ee701ad2b368e48acd1b0a1c2c7278d35159614ec76d4ee7957a119c7448ab09db72af47318aa29c9f086c190812f17312f360718bcc928325048e48fb109ea472a6d4cda910f525068968c611282478c27a85f122423b6c55b8e4f1b093b6e18b827709ea3b6c5544e4f8e1634d438686e90ce204cc1828fa108de39e47cd8f9d0b2a084c1e88ee71c9e05b48ae8bd30186400c6bb8898a3c7478c4a08c61225a13d48908ab7062e1c7423d8aa8928331848968a51062e25045588f9708de1c724a0d12d18c229448f389a1159a07848f6894104c6479478b51ed862e168404291ed159614ec3ad88290e5206d4349900904b611f28f6ce5b048647ae29b91e9836a20a28f3cc61225a294418b91e315621c748f2c47b1545478e213827f08f1478677984369d27154474951df88d62b1a8eeca9f08e611ec5504d258622349276dc5a708f6107476d51db81d6436a8ecc0eb08f635c276dcedb0966449a896d12d140d31865688c6115c50046142817902ea004416651d782fe18ba8eac4671191474e23588b09bbb11ac4cf42838302377206fc0df0505474656191cf88d623428e6c17f1ebd472e2358ac2a393232c8e3c46b1579471645891c388d6293a8dfc8a108d62812060c0c123771bd401351b9848e331a8d6d1ad158546de2338a4ca05736442d081b52056376a8d8d02f1aee06d406187c8a0a309fc82851af88ce280a36bcf5f0dae1a3a8d6c467156d40ee7fe83988f931f2481d9008a3532afc2338ab29be707b46f9519988ce2ae28bac06d0419458e1069161808a01b2754c0e31d512c462c88b10a2bb05cc86b515b911a2284820887aa29711ac46947a584fe0b943d25149a07e280289dc0850f9205960b481649fef14d47fb513788ce2af2896ca0b09ea2832890ca5709ea296260cc52f1831447e24f83db1c4e0874868842f071238923c9c3030f25))) (q (q (ReplayFast.packedGroup 6 0x265c58b418b80ee042c5a480db09e622f453c87af0f5a23cc0c5885302fe2bd4699870b0e2a39943498b17065a0c4c13c91a5139109e60bf8d330e2a1a4c19683190e2617cc3858d6f0e1a19c42ce80c9209a031c0848ffb09ce09e42c3802f1d6637c41c9847f087d062e03b810b01b613cc2248abc821701dc45e810b151a062c2358fed120d062e03b810b01b613cc2248ad08217036c03b84210a1e042c2ce84f30b721c4c38a85f30daa1a4c0c581891afe376c6bd846706260c647a590010f46413c2b185f683170ae441e410b8a1e108406d807702161574155859d09e616e438987150be61b5434985e5031235fc6bd831908d6236c3a084770db6062c82785490c21179654b883c8a1f036c03b88bd0bca22f4530850f0be20c4c3858f4b1cca29b235fc26d1df1108654e8a6501f2036c2798077156a0ae623b859d055634cc2a286db0e16062c18983190a9213246b78e651e961afc22287a308420ae255ac44915452a7653280db00ee0aac07c8a69152f11dc2ce8d330a8a1b6c385818b063215242648d6f0d7e111423584210e820ae2534c46b11b5299606d84f300ee22f42248a50918711ac44a40db80ee036c5b18b4116021514233831316463d2c23588fe80ef036c275807716a211ac4878467132e2cca03bc4eb01b622f45348a651186042c03b89cb05a206ac6dc9135038e23d411e846916320f5c2e8407794f621542cd85b90e2617cc386865f152e23d44c285c1082e17441bd909907ee3ccc03b896501ae3e641ec82131baa0c948b74a9782fe032408484170ba20dec02d86f3079d29a653284f909d6036c534859b0e662a5c0c4846b1b0a1c4c2f986d51af6119c55a8b570e3a2a742fb4b5788de11dc7cb8aea956b06246c287130be635ec36a859b0e66237423b85450db62a7682783190ac6376a54bc83f0a8a0c4c23587e51e96119c4244a6989d622f406d8a6309d622f406d846b0a8a22ec1898f4b08ce29ba532c4491185297623588dc931b09b410d83829187036c27584f915b2036c27584f9157e2a942a2846b062623347a591a8917b042c45bc2ff063e2ad2459c30b20b5227e296857c911f3cac58b44af895e454a438c4270b2d20662e2904485b734bc72a410d823e043416442c594f245a4536423d81ca2d920f2c17508c9065e63580ff175d03a62b6820a81b7042c06d82d504e216148ac919d01d23b2c138819681d3010c16a81ef0b663e540f282c503b1036e2db823d089e08f407481ef05b6036c13e84b71a461f764cf84f9139112de4cd84f9136109f64d584f913b908f607484b704fa08f44c881ef0fba263225bc0e9103212dc11e89ae896f03a413e8449103212dc08585b303de44c411e87ff112636140bf87150d26402c19689d70626004225bcf950b6607bc84d8d8522422f4c3858537096e34e480f89ba903303a413e88191f3a08f4235888e9033230c13ec0e904fa08f44e9427d81d209f411e889e84fb3e542d9909b17a6119c4e3842721ca22f42cb40e983de03a413e8e05059a1f7453084f914950b368118a7884fb03a408585b303de44c4438827d14c2297c5328d8508d61c3445986e9224214dc2fb85d308de34ec52e427d90e2166c074827d051e042c2d981ef2262230c53c881914fa3614386870b0dd229a445b80c909ce17bc0de89d7126a05ec1664a699f2a07bc2d9912117a614dc25b85f70ba629ac471c46f1a75230e0f787dc90e303a42db810b0b6607bc8988a9714d22a0c5468a9d0e1a11ac3748e75118503a613e85b701d2113a3eecd850e1635bc69a859b0a8a398c23b831310e10cce8458b48866311ac46a410788d6241a074c27d0216041c6c287150d2603a41898eaf1a7103a66c287130be6166c0f7833111c603a446c883b019241340bf810304ea34b2074cd850e2a1a4c38985f3051e16cc0f788150666119c12d87dd08d6235c14282cd084e45dc80180e91c9e082a3eec46b0fb9238e6c2870b1ade166c08585b303de44c474582851e3d0cc60f785b3066121c629b8fe51da60e348bb80e90889041e13e8107062621c48a08b5d065a1a3c3878d331086032447148718626042c2d981ef2262315c4388aff16ae34cc890870d0a6e1ba46df85d290e321c4421818916ba030c23390e515e521c62d981ef226234cc38687150dd21a4c6bf88711ceb448424985370a1a36fe1e885d098af2d2462b8864820f3e5413e81ef1cea016c034896122ee03a46df91411f6234cc38985f3020e1fb642e846b0fd936fe0f78f951cea01a44b0917702e236fc0bc8aff1ef2119c5794e7584fa042c2d981ef226239d48a08f8d1f632bfc23588e29f1b07bc2d9859f1a66376c386870b04b619c46b7820b1d1606d414882751e3f45dc2cb81711ac939d67ca810b03de2f4c8908dbf15fe119c579837b082e109c26983ce9b7f16cc2cf8d330e1635bc7458597117a429213ec5b303de0b6c07a827d089239d427c8a4f162236fc73791d29ceb0b6c0f785b301ea2c446df89e31cdf036481d4e0594b613e45464c27884e400a597c46b1165278e53c85e588d622e2191c46b118909f6843831305b616cc0f7827d0232043c03382c91f1a2abc4b042c5850e0c8c16244ff882e15e206dc2db03de16cc07a80da84cf19ac133427d83de4674106825b036a309a06dc27d01b6) (ReplayFast.packedGroup 6 0x7341368d29048a082c10482e50c19036e27984f9020e019c06d827d8a5a0e147a990eb01a611fa13cc3110262435c4c7410789b60d8403b85b70b061b541b0806709b609f42b181070b4201dc2db85830a6209e4290843e89b7019c26d8361134613ac4d0901509b60d842f8cddd1119136e03384db0be216dc188826d223601dc042900907062ce40e28d29017237540118e6f05de16222f8c0d709b717c426d83610f4b019c8e484eb1db623322f8c7c90f4a16742f847c98f4a13ac1b091c88f4b01dc03383610f4a1d9c50447a5928628248208ac886c3019c27c84f306c2158c4ea901509e63afa1b0c4f309f613e403387a516be0d8436ac3850da91e9603383610f4a13cc27c8077202a28d42d085b90e1a19c427984f900ee28d4136901b20111e9606b836089b714bc1c28fb286c30d8403384db0ecf16842f8c3851ea6030c2f844db89e601dc25bc8a908d628aa1b0c06709f213cc06dc8ff08d6036a19bc1d1201109f646684ef11a1041e03b8a0909de282a033c067020e16dc3d2844e80cf019c03b85b7020e09f40e58583059b09b4188808520122ce40e288bd1ba9072e29981cb1f4e36d46ea427d820e09a4083806700ee16dc2c191bf22360b348e4826d0b42019c08380770b6e160c22785b90e1a09f413b8d91066e12cc4b9427d80ce01dc2db85830aba041c11088990ed21d9c26d827c866f0c0c2978d911e9206d4061823f1f9e1bd410c894c86670c4c78742e1a17e238c741410780ce01dc2db81071212160a083c90900ce01dc06b8f2d01e6041c16684211af2142c83d83611d550b368e982cc820f16842dc870d0ce247248ad846b127e40c44cf40f381ae46fa033c90901e613ec27c807714722514083806715120b844308189066627648288c60866711ac815890285c334c438a86930e1a19c43d289d9205e35dc0da80c308d61f24481406781e613ec27c8309044201dc51c85a100ce218489589d90a42240c4b78085066e4452033c4fb09f209ac03b8a390b420b844ec85b904ee1c3438586710cf6406c17482110412019c0ed82b306263ac419e410781e613e44a284fb08d6035c48140f3820e09a408380f3039a03cc2db905f038503ce19984f9020e01dc50c85b90e1634d444081b5096e139c06180f2858b34e479b82c5062e2a72079c1c5039e34bc2db844f1f9e03ca25bc0771306264c13e87dd20d212da45ec375229e299471c40f3838a073c6978e6b019e432c0794881820e01dc199830304da14bc2db823f048a086444088bd13c23d1454b4a9da00228a254bc37507de3a5c532c4830edd278606780831a5e253686580f3004d22f613683030a5e08fc10c82450af222f4214894d04220fb408d8436929b0fb408c8436917b033c04183ed1f45225e6fa8baf07663422440c2ef0c1a0842199d11b020d06de5958471160d041e484810681e704d4079410781ae041c7968d7909f201dc42781b71102404c285846b066506de45c88f320f6241a083cf2d00ee13e442784c7020e264c75e850b04f9041e27c81b7020e0cca0dbcd910b423fbc2dc87150d261c2c33d8d35036e11ac0a3850b14f122062358a78909f229c2358a288f8b166c2e647078aea0ef427145a98642253226dc3171a6e136c38e4547862e3eea0dbc27711021d0445c81b71a6e142c7d0847d1aba102c0518f0489b7151c69887150d2634dc205850b09b611f225ccfcd03850b260fc820505910e2e250838a863312e418c443f9efe20ca1c5c3771d710ae6024804d02cd07c624e843e80ef01dc15c81f10b520dfc712837907161c1c27789cb08d60dcc44b470780ee16a41bf8379057207c4383837311351c1e23589ce8b5307c415c80770b52158c308cb11202e403a2d4c2d103aa3a3c21a83788ac7158c27790d48ac7269c27989e086f307541bc41f1857201dc0f8837f1c4a0e2c2d485e483e301dc1c2856309f613bc03b8e250c2207c45528ad91f0634e42fb831308f63d2c55941f180ee158c27d8b1103e23ab421b81b504ea030c86084e70b3e2ab2308c0770e0e158c27d84ef05721f1446685a90c211c1e2b184ef057201dc383837f1c4a0e2c224884f06e61f92427c4ef08d62152383c077070a158c27d80770b6e1c1a3e2ce2507151c1e29882791d7212747bf456380ee158c36dc3851c49158e03b85630572213c2f2cbdf1ea606d47e245638ac60e1403b45638572158c2798adb15522b8c2a18d850bee1c34237847b0dd22adc73383d1204d158e15c884f0bca158c03b861112161b562988f5322ca034423f4611819217c627381b522c917962b182b90bca112443a886d10ce21042a186db10b10dce2988f5301a20dca2f2c5630572179403b83850572213c03b85f1036a075c0e484e701863e8a2f8c4c10b22128425180cf086d179643384f31065158e15c8077071707bc1c5442f885e117a287c1d70392009a1c5c49d0b66155c270437989821c1c25084a3047907c624e85b321de0e2c1bc81f105b511fe6da84bd0b22162c7e0443f86ee423a15cc2b900ee0df429584171f723ecc21f9015010d10fe29583f68843477c46a4393a28e05fc0c18854863310c42cb42b9a37a01dc29582799b6a0e147a984bd0946033a0c5c2710f89042e6b38a2081b713e47da407780ee036c0858b4903162bd4699870b1cca)) (q (ReplayFast.packedGroup 6 0x9f254ec1691f0d2a5e810831f14fb05c416142e38a4e0fd206fc2e301be113a171c2e3060e448a532ca65173d24d607e8c6885c7037c171844e8dbb1b7449a42a39bb20a8a534ca69099613346864a6999a2132466c4a35946a2e842648ba294cb33441d88cd48a3f347428f4a3589962e0a4f3c3a306c908ce1198d5892df477454f8f13158d25a6016802b00051b767c1896e8aaf155c27145a993ce25a479f8bae85030dd414042e3a2560b8c2d481aa8cd319a436e42a3847a0a8a4f0ca0909d2281a4b9c4f110bd25be56a8ae28dbb2bec5ad847b0db919a689786690db925a679183a91755258e68684cd19b125368588b54926b3e0456f490b836a08ba452c8a508d2286a44dc46b11351c16382896292033b3c44d441d883a2932140c2810545238e0da8bde91c3060449a48938f6a11ac3a3487182fe167a3f4cf4f1cfe1f8e07080d11cd91f3611690ce8f5b073481a47a181a239aa3adc24b1b39135e20b84d68e3f11ac5a44713a05e178c6bb4399838e074c1cc412d81ee02f409646a99b6a0e822f4c1471ebd178e0da90328b3f22fc0c488f8893312648098fab14f10a062ca828080230c9400845838b6e160a002c09d00091396181909e89b701c45fb44d58162178a24dc0570bd104a60578128856b16b415a439982620e6224cc8b90fc606244794475a06e3ea4449444386ca163427244418c1a0912216c31714f90dce5118467145d0b868c8846708d223f2162c467055311ac47342a7847a3f341544281850208f437a8dd885430b7c1838595085610a4150423f83a209ac108410583da1c7a062ca710eb5019e1b9807700ce041427a80c5047e0a9c4c18a150b3e39dc213837b086e030c6c9827508f108fe0338105018a0dec26d84f500ee213a062c23f06e6041427a806705c20dec06288531002119c7a490f1108d0316033810509ea13bc1b982e106f616842dc87130be61c2c6b78d35074e10b423382c501d603140618f490206226424390bf13b9031607584670b4210dc74e841b20ce2c943d187a108822bb42218d911e9211d424d8499072e00e406286a8858b26c41628ae8885b16842dc870b13921eb43d78b4315ea09dc6c88f490072031421642e180ce1fa408284f506e613542d08d310e1a1c2c3748d3505c223cc48089070bbf14ec73142e188d611a45a18b49162e1d6c88182e089ab29a457a44b388d61f8a216c67b01d635cc15b819f04aa078c32785e10932107c2f64379894e0e6c1b7842d22bd0dce033837906e60a9a11fc44900cd061e2e085c3047d041603384490209041e5b584eb16e50416083807709aa0414517846714460c147cb822d1ea10416033837b0b42041c2dc87130be61c2c6b7867b0e1a1ba433888710f9a04147a48d911b12030c5768e9d096644545a24105820e168403383a7113220144e789d9136e119c275849301d6270c74e80c3020604140c38487088a11042c38d73056e09547cf85df08021432438c06709aa1fa60718ef321491f3636a84d48a431f3472b87be89ab1354153837980ce0dfc1bc44d5820e135429088bf020e01dc45587e911f2062428589188fdb27dc4384521820e01dc47185a109aa041c033890b0b721c4c2f9846b14fe2bec0bf80eb020611a41bd80c31d3a2c7226ac10700ee148445587e90fda240c15382df00ce23e4233837b11da238474e842701d6039489e80d309aa316a4a2c469144524460bb816b06811486083891108d61482488c107054e0b7c033846b08d22c741bd84271d3a039406984d50355242e083846b10b113567e689f709a9238e517846b11551fb647184ef22d51c7e10c81b28213042469745e58a6a0fdc0418321231914865a284eb16990a9e153810700ce01dc38f84ef09ea14842f2905d1d7d179603b905d21be179238fc37b0e3e1fb44e78969036a06f45ef8b4491c7242c27589028fdb1fb438f8d91139d1fb638f8a2e854f019c6a9806700ee0a9c27a852186f61fb44e48a2911e6430c290844910a51fb6233846b11ce225416288a6854f041c033837b00ee1bfc153472791f211a458e42a7820e01dc2dc870d0ce20a9c38f8a2f16a6273c13b849322211c7e233846b11da22ac44d82c59d3a030c7a442a78e3e2d1213dc865101e0c5c40d4109843237ca083c067020e238c033837b020e25140e684170e4e0a9c21980c31dea09ec29783f7010609b42bc85370ba20f447998077143211244888fdf04fe08640468027041616e474b805b0e1a1c2c38986e91a6a17cc162914102121fb22fbc46b10b90b162fb82c5165a174c0848df9103e429c57c494580ce105c08385d10a5e0dec1fb80830e4e1dbc54b90cb1ea1238e20b826d215d2346800888e917b115c7c4407f862201fc59c488d826e221423185951ea1221609b8464887f105c21f48818606008c00d813521a51f761e083648de31bc42398fca8f9314b420b837b0ba20fdc37988848f4b0a347bd456384e2350a26dc0e323c1041e06b8106887f0dbc1cd83ce86c309fc18081ab06c205cc6ad436184fe0c040d58d5905e90c3610f827d86423e3a035c2e900d5041e03384170a5a0dec2e883f70c9a0f3c6aa80db9b2e3a72033c0db00ce16dc0f0810703ab07547bb40db820e019c18680d7020e09f43d2810700ce0c3406b80da861b01dc186852f04f6) (ReplayFast.packedGroup 6 0x19f40c18671206224fa3d2d1d5118d12de27586f100ce1e943f18823096e216c5a884671665216e83d84eb1d81208e20b852707b610141f947e38de21e9427584f915b2282483d8abe8f4b13ac27c806711761e94529472785421c9a3d6c46916791e962348a6f07b617421e1cdcb084e1bd41e14727851a39aa121c30304363be412182a10106432c8ca90e289ab090c26a80832195155e7f385571f411c9610e90e28687109c8868d5e84df1764137832104360d0a378c4f500ce3cb433480e48dcf0c848d2406b84d601aa272c5371cb510161ed840509ca164473d4545914a11ac2a2466987b6109c73381751d0d151e2a3846708d221fa2a3c95708d621f22a2c46711450d5e2ec83568a73086c17a451f809a13fe70980e689fb26c42a289c889ab39646c78ef889a7148c74944b992f2410452444a99e06011474e41058952041224bc311227503066e580c08887015426a41a9811a06a2082c28b02090e4e1938392885f112c854439984362faa1b8cf15085d046e08d8e9c86733a74067844e85cf07ac6e042e58b221f8c21b41cd850a0bfc18f8c711ee20732168c1791ef109e6013843504f10b1610e8dd4854f0f6c5f342a39f16019a14ece6d1f2509fe7128066838f0b1476240e58e4e11ac23388ec811b02347548301011a38b40e386e704fe0a7404683010dce38b40e382d101ca362a14fc88908d625aa105d1610415021e00e808685332b7c48b427d9e162e3a11ec3811d3907566cb90c883a716cc0f79130839b29f417b41c384e60842084c1890211045e4a288aa81cb0c04072823d0a4e0ce2084c17f10fd03a612d90b481c7415c53540d3854603a40c488fa811b038c13e81cd038608f4046827f03aa034c1738ac1022e1742071c10904fe13f4071839921b1045e2da857a82130234084855b03aa148c180810904fe0bd428c85c70ad60fca084c1d5021202343e4410981a60b9c084830104fe19a408b829f038e372c25c87a51539045e06981d5022e023413f83010386074c1058d97086a15c473841d39a520bd208bc205022e070a084c1d50a46034c180827f0cd2042414f81c703a608042bc8fa31a5e0f8428e84ab1a3a04d4060410983aa148c0e183011dea039428f8d1d043a14741ec823c81d3208c15188c0811b075404687ad011a0a6406b408d83aa0a6403380d305ce09fc1808ac101d20734136852f04fa070c122804709fe042411e8371011a134c22183d720a503a656081d5053209fc1808adb054e0bd46ac81c30a5a171c37880e8854f2b0413f829906022b6c271839b00ce034c33482e7054e0a7c7e687a520a50a9e56081d50386039404382a58a5a105c314429d843e0bd214cc1d501a63dd42a88791043a2b0414e81c30532034c0ea8551158221dc14ec20109fd0a660728371010e0a9213ec21910d107560ea829904fa2b5403380d305ce14e417282a710d2084c14e8b7716e22da454c8a4716f6168c2a3429d81a60b9c14c810704fa034c17382e505322b5415388690426019c29c8725092e21bc828829d062e22b42358a30853b168c7dd885b053a1c22437ca4116de169c2a3449796ce2d8451d849721ee36848b3486984fe2faa392c067152213a454542a780ce14e415388731532291c5bd824102fe035c48b42a7854e041c03385390e4a035c27488691482467c486472580ce1c9406b88c08e4b11ac540455788de14dc802429d82fe244a14cc29901a609f417389cc8533034c2ab8299053a2b546ac82f4894f0f2c25342a780ce0a9c4378b6912e228ec5b68a8b0e4a3f9a56fc46b16b1155e13e8ac115aa0c0413f8adb04e6082c1e2855695b73dc417a4ad581a60b9c13e85db0602367a17ad19305e90dc61b8823c90ef038c0e1486f951628ec18b8b6c854f0a9c5b4485b90de216c7dd886290b721bc439853b10ed1fae42d87ea9593011421b4ac181a60b9c172844e897308f425c4ab79b0e163421b4a9f953e2ed41d98d16953f0ee41d58bb6894f0f341fb40d38602034a187c41907ed0a0626584c919b5034e0698281061e034a221c4a70885034e6ba80d2887f0d6c5f3436183e60832083c10716e90a8e0c0817f150106ae274887281a70a8c54f81ab03a607340e3844704fe36e469780d3087e0f34101857906c234742a88ac0887f36e40d581c7047a0a8c54f81cd087d23464688b2b08ce2d2221fc43f0f912a7e13e82a3088e176c0d581cd1b3e0d8254ec06720a5216e42d81831045223e5a7846b12190a8e8928361224a06ac0e981c70546223c291833986ea0ce42e3488f8356071c0e982a3095634bc13f8597089e16bc2ac8f6c8cd305c40bb82f6860f0e4c40e42df88d22572153cb6d0a762d9a083c10709de13d45b141b7836e19a2150c4ab054109f616f8e8d04fa0c7c54f82df152e07d444742a187b2389a13ecbcd04f90a6e1ec836484fb0a9c06f84470b6a034c54f82a1053607340e990e704f90a9e0698307153e071c16f82a701be3bb454e837920a52a760698307153e071c16f82a701be0e6c150837103a627dc1b283d900cd223e54e833c8de317043268e4707960fda0dbc88f0de213a480081b68de31bc459984711619223e55b84e9111d2ade3788b50956b2bc45e58da308e22c52559cb9b18c92a7e16f81aa861b05dc8d3428181c60a0213ec30d1db2))))) (q (q (q (ReplayFast.packedGroup 6 0x5619181a3002a2804046824e802b043455481a3155a2a8c07a8537098e1e3c3c6801504bf02344cd40159fce1ca434987230cfe1c843388317105209dc6bb8e9106560cb40dc81bf1aba374c84180a904be189400a85e08647068c0868aa9154613d4555410d81ea15440868323154211ac71888c48647068c5568aa301ea14dc49d808d133606f41918a011052292c137895b15550c8e04681a300ee2aac127c2dd089601420d1c61104d224ec6d38aa903462aac4ad8a4b1402127473f8263011a266c0da90631559068e500808d19ee37344cd40f581ea093c5548e2f1c16068c6c183e10d95068e0d18aab154603341278aa903a603d2127c1a31556093c27a8aa2849f42b4046899b140209dc127870d0ce20a440da8cf6849f068c5558d85155908362528e2f1c163f420d1c0f50fee2a8c55685af094a02344cd895b1fa213845258e0b03de38fc7178a010a522aa4197893a81eb03d4086c067155503d6553808d1336131c4ad8a4b155a20e45518493104e2aa429d80f5036a06fc0868a0104ee169c18b90f7018a3eec390824f0ce21ba4381864f1aee174c1a880ad034504362d782dd03de014410684e1021e424207acaad12b6292c2d7808d133620a450086fb05ba07bc2e18cbd00a2138407a8aa1021a0c8a413caad12b616bc046899b1b0e40fc60c82ed10e2209a41ccaad12b6292c2d78aa7011a266c24e8269215a138449d8a0103b609dc18b8d5d018a19f45548671107240ba438ca0114963f6406b88c4907306d40de8f57154503162d380c505651fde7fc8fd48ddb25a402f466da1960bf208dc44f0236120a31cc05900ea100430a439381f2451c1c9818114f5167e2cf818110e229fa315ca891206060c5a2457b80ee03322b9c305202a04bc5e881a6892f17544c2428985120eac1dc8b94834f069c04681d8854f149c1534441876614021fbc3f90dd90e861d48d98866f188c34f843d080e46847b042bd902a20ea144cca907662e4a0b2c16502cd08fe6148b9701fa31520f5cea7030205fc52741b787360e82028c051089e16c42b9405180a240fc227405180a2113c2d881eb0a6a16fc2e1823f036e07f40fc8440847f113c2d8849701c2034421a857b004d06de0f781b7086a10cc20c8de5089e16c429a83f7008e039c7fa89611d0a08fa0dbc1ef1bca01a40f58289036e07bc1d08419112d06de0cd81b68513113c2d882bd084e08fc8dd41b7890606dc4b78bb1187e040431541c38b860594682405180a2183422785b10b7e1704187916100a106de0db8ca480a3113c2d885bf0b8201a40f581c31f4a0144187423f851235aa034c1cd00d208fc0fc8f76847f01a441c82d5047e0b543fb428784d60cda034c06905aa21bc0fe8a96839b0b5454b406990720b540e685b303de4674143826b041a01a40ec41cd90de0b54810831f05fe1c9c0b8858b05aa09ac0e6831f204209c40b4866d0b8204dc31c8be68dff163437f486f863e0b5419e8169204121a6010801b03b1216e668840719ad20e6775844e8af741fc142857a9047154c60f47f786fe38940e647e38a56424c7dc838b004d0d8e1b1838b019e3d4a113c22719c11eb624f8bc88f4b25cc41643538b6216fc2e08ef71e8e12740f78f071bfa0d4c28747a182fe2362393c2851fba0bda392c5b31da90e6e3338aae87330a141cc43478b8217141a3404f81c2013c21b429b8a4e0e6c14d423d81c208f237fc5951da90b460b882d08ae70a1476a43819ffa3752034c1ef0b6601a41c08ed5041a165483942b9929206f44d5410d8b66164c4fb810d057115ae0de8964885f382c71483f485c310a41704373841a043c16142e7850a0b9a170c37507b2279a143c28703d63b52162c573042103361b982c5082e16dc227811706e60b1406680d58ad62612066c11700ce0dcc1628417019a0f841708591085d033618285270a3a064c06680d51a390b860c982e08de3149c1ec910e85c30c1417042c5822e019c378852721320b12378c52706ea0f641f742c5860a432c16282f480cb37ac03244b981023efa21fc5db20a90dce13785b70bb610fa170c0d5019a1252137c08d00ce13e408b84b105c209bc2c180850a4e3f0c1bd907f092e0f643d042e185c217648ab811685c31bc403384f50dfe16e43858d6f0cd20b8440289cf131226dc87d89c285c31bfc2dc870b1ade12e4170904106e51bc608b8f2109f212c42248582819b04c40668160887f261c08b439b873610fa2bcc0e11071151e69790e6892b3db475b821d004d035606a883886870c2c25684ab03be263c69e84ad0956164c2938f0f03be146c1fa42e18fee24bc4ae845912a50b7e392898e857b10641a14117811a0b8427a80670dfe0af425b81170a8e14e427a82df0f5a246216fc4eb09ea125482082de892b0c5c13b874711da221c81881bd052a19bc8318829224e125433d826108163c141594547896e13d41708900822f12dc17084f5022d12de3348066857b0b8427a86f100ce26644fe88bf096e0af229cc3030436090c3938538896f1014820893885c3019c25b8551094a38bc3c88bc90f4a105c2bc825b0fc6151441182e120c606f42a3482393723c5c84e47e38de2019c25b8551094a2f242f747a58de2019c2528bc909f242140ed85ef0a8a168480587a505c209dc18b8d5d1afa) (q (ReplayFast.packedGroup 6 0x104c6178db304422e7c0d68ccf00620284029816f19ae0ff40b4816d18e6333403885891992092c2b34589846a105612886868827016c6418125824a2e7a0d6c05b190610d409fcc2f024b03f41ff40438086333c05f8c5d0c22010c667805b1a9a320a05fc05b02d6320a021c3b5180e010c5cf803700b6320c05f81ad0c7617ec303846b1e3901f634e87c08087301c03e8043008232c461784b5006e04fc02d8c830c123c740a1812487ff05ac62e407d80b6320c03e80bf180e080c65884b5006e04fc04d86090d6e0ffc78e413f8d360db203ecc07199201f4104412582d231ca03ec5650136016c641807d082602fe1fe809782de335a03ec03701361adc35a869b0c0e01f41108225198e069c258836c80b703e402d8b9f012e317407d8c2f03ce01140208e4719a2333c66a834b0752023405280bf18e604fc04b8c5d01f203ec617805b173e01040228ccf1c8e33540f38cd106960ea404680a5017e31cc057807107f601542c48125082a1c422c4c09718ba03e407d8c2f00b62e7c0228ccf1c8e33540f38cd106960ea405283fb040632c47b7869b0d6e122c2084415999208242b28fc7046e46e2092ccc90aca104c70a86b4817f02d4073813b02a6183a04bc17100b62e7c07c812500f701ec05f8045086d01ee0228ccf18e630bc055813d00e205e466b807b074e0f341e28cd519a2216c052848900b21e3c603803f01ee05dc37f8ccd082a352c6648cc70406460c6588b7d1cf212d4468407b82f2335c6178045199e00ec639813d02fa3b2c306806d180e057c00f809700f6334c6588179199e12d407b8e0b0dfe33447b183ab0242232a022c3cb008a45d41018588824b05e466b8f79016603e402d8b9f008201b407b844700ee2ad202dc17d01f2016c0808dbb185e02cc3428cd70f2620e407b81710e4a31cc70786f30746333c66983c108ae049466a4839820220e4617413f827e301a41cc05b086a333c77788388c1f183c603483999a200c404e88330bf60182419c6992175209e1a58bc107291f063018e488f27016c0be8101185e36ec07c828522791e3e6eb8f1c8f1b30dc6394611973e03f430843f987f2334a09fc13f0c1d0ffe2358410855b0ffc156474398e61b2e0b88c5c8d8b043c62e468582f236ea308c435185d17860da8f8a8b3f16ac18b853d21551506099821b0a810e9629d9009070606d41098bd71f7634ac3754389a0322f8424f83a5043a0e2487e4585836a0a8a2bfc1b50abf098c83143938b3e3ad2183c393060d14ce2998e5c823f047c0cd422d845a223a2a0c7931f3508b61168b4f08ce3a24598422d81ae2d3c182808508ce2cc40998427045a453c17d8219070114be33480d68a5315cc7ba407b869a2f54637807a8a2b273c27489c88a1314bc825446d88da268c27489a088db13dc27889d4884b24744938d5d123d0f564c889cf04c624921a1c01d22a90cee1c6833b03fa29a219dc4c917650c7e28383d48637416435042ad8abe104a0e6c4510905041e0838581116e023418f81cd0a4e01a40cc834317cd0736775807720a60b542c088b7054e162c6b0410785aa160445b8c71084a408418f8eeb064e326428a81750a522cd4437833b063607341568f8b197a32dc2e48106855b02340fe8f8b00ee246c2368ca7176600bc04e850900c218043638541055a14122a0d08d09d21b12236c40b0b92326c5d48509005e027403086010d8e11b46f887c10fa613a4399446d8a82152c281431b855633fc68a8cbb194a096418d86850bfa19447a68cd703fa3e2c5d880770a1200bc2364529a0420b5418f852902d20cf2294c2d503ea2a5a28acc710a2a3bfa1acc0e11a5d0ace0da8df680330acc57080770b06019c7c581b5141616842dc870d0ce240bc00c432f8396035a159cac3089620cc1ac8a57065e0acc571432f95c60cbc505831714ae0d662eb898723a10cbe18982dd050a16c416382d123590ace6bf868b1a6a374400a425f8b4e0acc5388d80821b09dc18b8e68803302344d3401584be0434525801915462e041978015021a292c2eb8019207a2a8a00acaa9155600542778aa4865f0cbc462410d821a2ab2197c46b15410c8e0bf8fc8821b0054552810d0a862a9c00c86db1545068e740902d07c23892086c01521ea0064551810d105228040d18aa900ee2aac19183132156098c49d8faf05ba07442bf4323821a20a45008077155616c4142801915460c8c24f906f1f16389482181d703920d6405f8026864704344148a01034601dc55585b100322a8c00a85530df60b742e1874303a232f20d1c10d105228040d1810d105245220d1c077155504360da80191eee2a8a07ac2eb0b0900660868aa7002a2a945568543003224ec0de806715560c8c500882909d2292c55482ff05d6158c13890ff1d62047400e81f30b11006608680191496019c55582eb002a2a942748585155100660868aa7002a2a94556854321ea12443c7878d01ea280418b827710523f9c83881b9037e1c8433887031aee11540568351003103d600a8aa50346005407a8aa4864700545528067155603d681f80f4821b0054552810d034713ac555410d955a043452581a30a4640fc2ea8a01062e0c8c49d81bd216d0c8e35f91eb1831068e00a80f51549043600a8aa506ae03d62748aa8802b0c8c00a895b1495) (ReplayFast.packedGroup 6 0x5ec0ba8ccd18e60c540c640958026334c01e8cd108020d3c03286b5010e0e5c02c807519aa029489c8daf0aba131c29f855919b1021e0098cd3007a33441a784010d420196356801319a607341e9405b80ca0e9c0218c2f078e0f2c66a80a5017e18dc02d4065808630bc6678065079a2e7c0ba817918e6317409e811480cb00f466783a719a20f3c032817518e501960098cd319aa02940218c2f00760d3c200805900ea00ac055813d0066301c04386a500ca3324658817b1e3212d46668697042a352c2ee8507198e067411a821e810f04f405286b90c8e122c0c740658026334c3528203199100f60218c2f0056392c667803d19aa00fc1e28b9f001217e4319805b82ea381c639405383ca120a01fc39d06ba010c7258436807b0f042044013808630bc01f8c830026301c0a280331bc6004c603803f1906010c61781450066016c667803b0056057404a8b9e80270f9466a803f190600f466b848907fa004c66880a500a6382c20883c500ca2e7a01ec01319a200fc6418043185e382c0ba83a7078a31cc5cf81cd186d004e01f8c8307ca33540218c2f005600f46398071027a029c092801302f6333412c8251049633646648519046a021c10f4125808600fc01e8e10814f0fec02c80a5091636aa01ec17500270f9466a805b199e0ea41fd803f190602940218c2f0056335c0098489031e104409e86b718e6371c0ad803c8027016c667802b0c8a17f40048b9f014e004c66840a78c82014c015805b199e19142fe8009173e371c66b803f1906010c01e815b02ae0cdc03dc07b18b9014e02d8ccf074e0ea47058cd0807f049460383e500b6333c0158cd5007e2e7c02980a1001217e431980a7028633441ad816f02d205b466b8c73199a0ff47b9825904a2094c66c415988a20f7a0a1c3ff014e00ac02d8ccf007e2e7c00485f90c463d8404b40a7808630bc05483fe807f0494603805b199e00fc08e806d074e0f14668834b07f605641b68397014e188c015816b02de31747b08cd6814f0d2c0218c2f00761a5c3598f6f06d632c427482030742029c66440959dde0252092c05b008630bc0b48c73028600cc04d8125074e382c77741258086016c617816918e6050c019809b173e333c01d82c2813704741e6812480b7010c617802b07ce301c1568cd107c23354019809b028a320c6a68b9f14ca1bb42fc816b00b631721fcc043185e05ac0b8878d19050fde08781e686d308a4126856100f100ce0218c2f06d200ca1dbc17118e500ce66a809b008630bc019802b1d750db60218c2f06d302a40558742858700ac04a42ad877e382a0f3c043185e0514019802b18ba02a438b81e68477175477241e7808630bc3048f5a835b010c617908322f618920aec3e107ca05746678c070c12182c313864703ce31cc6a281ac83cf010c617802b015630ac2338bc6835b05d46688043185e00ac66b815b1dba1b2a0d5c04300ba30ba0aec043185e0f947ad8c0682b710f43654157887a1b1209fc13b1c01048e0048deb07ed04661f383f90821025672980950df90456015809d1bbe17e431981751c3e31ca032c0a50056019205fcb9f00561c6a026ce0107e1010e0218cd5005610d42198ccf023211242238115173e079c668815702b2048c534813f1ce20134104815d0ad901360218cd5086610d46678119022a2e7c0f38cd108920564091802b088e055c09f852d098e00f405f8b79009905661a586a11b8e1a6435b8f6f1962080c66480a70aca0e8209fc13f22f2218a0abc5310daa3da4850413f89d606aa08ac1150056028401880090bf6180c34c86bb21760da41b68cd106920d3466986f3055a12d466c8cb11c6a136469041198086335421a8ccf022a00ac0ab8119027d055e0218cd5086a333c08a802b20ca04fe5cf8031027e002208ac3a9076e33440f38b9e809b013421982d118ba10f466b817b058616d46908881035102fe0158483165a335a021c0430056391c21a8b9f199e00c408a80bf02ae334477790bb0d3a180c729805f180e027c11d8cc882af0f0420c8e1d02b23cb40cd40bf999e391c5cf80bf1905010e0218115822a055a021c04302af320c7238435173e333c05fc3b9013a02fc018802b00be04fe2fd869921760da46688349073902fe018802b074e0f0402f8cd1106617ea021c02b00860e9c1bd8ccf02d631741e683c1173e334401890bb0d2e016e19b8096808741942e18f3d083100ae05f8c0702ae2e7c0218cd500b6320c0b7816b19ae317401583a707820f1c668885b199e10f4413402b80b6320c07c804319aa00ac0cd8f2d083100ae09d805b1906010c66a80bf180e055c5cf802b012a04fc0ac8f3d02b60e9c761415b8086106466a413f80b6320c0ab813f173d055e0218cd501f20f241e68e47024b113c55b841881fb175c4c340bf817e2e7c029804319aa0fb4667805b190603e40b4816f02da05ac6398cd7199a317403880fd185e08ec66483e5013e092c669834d0806184c5ea40bf8086335407c8f7c808702fc2098cd100b2010c02d8c8301f2066c0b4816f02da0c9c6398cd7199a01c40d6864d1c4608843ad8cc8817f010c02d8c8302ae30bc09280f908263344021805b1906055c05f8c5d008a333c0a88c7302b604ec4e08cd7087a0c6c01e4413808603e40d683c50c1906b6021805b1906))) (q (q (ReplayFast.packedGroup 6 0x460328011010f04dc6ca407b8a5a0fca008c065002201ec09b9039110901ee0bd8e66802301942968f0907ae1dbc22e8063002200740bd866c80c71dbc2c7806182f60bf2008c52d00ca3c243b7845d1e86171c3ce83d700be01ec0b7817b02f2004417e866d04ea164c030838700c6036c7384063882e0e740f484de80c314b426383d707a220646db857707ca0f841ce908f0a6e018487c833880c300a4878844f03b6019c2ae8d8703fe018403186eb0e46021c2e98704810f25d44b38e6312a1018e6b4867f05261092030cb7f17ba021c281892d0dc21b3434c86031c9201840318bd9030a098485d8c92810f2a7c1d983b9051233a465f865919e901ee80e852d1e121dbc22d845d07ae0f4402f879d1e86165c13a82852196412420b83e100f60e7c87c8179082e1034296816f08de156c37a84a90aee030c12d808708d6023c04a881f20c2450204ac48d05121b4c46a8e21119d023e46e87e5228e17ac62688a8810f021c149866f1a6a023c04a8a7b11ea403451540958b4641842e7842d1459023e5198a8311fa0c8c42e40879132274c83089ca80f714b482483e1082e0f5c19c406580be14bc03283db0a5a0f5c043845b043e008400e83d100f615f42ba90490a6e023c0bd91a51fe1023e12d81b1035e017c7b8821300be14bc2378f510602423c03385990b5e023c2e58721129a1ba4288408f92f627c41158b6c80f7017c297806507b614b41eb808708b6087c7b8841707c23b6403d85af21c215bc2278f1b1d3901ee10f81b1035e008400e8f7100f5021e784876e80f73d4422d817b0602165c74e80e70896046c1b985b480cb14b42e382f11c65017e03283030a5a171c136805f07ae14b47358303048a061c0418219004d017e02f83d70606008400d817b2315017e02f80658606223202fc405011a1dba02dc1330a762f5c2e9821307a2442c17d4059a27a441409640458b161f2a01fc137204100f601e803e80870e1413f403f9136273a01ec0770daa03344ec403b808e02d40a980e68067127425e8e4b134900b625281d3005a3d540668800805b01dc03387f91012134c3fd87910a5211d4285401f804a007c0ec402b862e42aa009d0310ce21a342d382770cde17b433d82951052418c38091271aba3bc412b82610872102c2438092801300fc1d38043185e00f45cf802d007600cc641801319a601d401583c1077e335466780a100120d3479385f90c0612d434a86bb196247043528507199208cc0b7816d19ae1054666403f807e00ea01ec03d007600cc6418013078a04746a6860d07e100f60198c830086353404d403b8066320c0b58cd10066320c62e803d0026334c66880450c4a1ab4706803b19ae115c639803302d2320a022cc5d008630bc0158edc807b10f404b403b806605bc641403380b2333c01d805b18ba00f4714803b008a00cc6038cd100be2994087860c80bf004c669834f0bfa371c0228cd5014a010c617802b212e01ec71d8b9e807b011401e8cd5091202940218c2f005619140c7813d076d016e022803d19aa12240528043185e00ac02d86270c8a391202dc043185e02a402c8ccf007600f40158f611c52334202cc0450066301c01e8cd50912004c66984030056048c5cf83b506ce029420886b90c8e04fc0c7403b807a011466a8489014a004c6698403008630bc1d38059199e00ec1a68e7280b30e9c0228033180e00f466a8489014a0f2c05f86b7023101160098cd3008630bc0158045199e00ec02c805b074e0f341e08b9f19a2027402f85fd0c71016e0218c2f008a333c01d803d0026334c015806518e602ac09e845700b6032a032c419008630bc015817118ba02a479c8c0700ca02740518b9f199215c413681550c9901960218c2f015201640098cd3007a100c03a802b1b7a10f4047405b8c3e0b5a02cc065173e0f3402c8c7302e63334125825900b6332202cc065173e00f402c83cd00f633441ce801f00da043c62e808b0026334c0228ccf069a010c617802b027a04a43588bd480f700f4021815b087a055c03d40658116010c6178045199e00ec01e802b00ca0e9c02f85f90782334419b808718b901960228ccf077201140218ccf007a0194047c40919a101960158043185e00ec045805f0bf2004c6698403071a38f419b84c718ba01946648a690ade1562043c01319a605c488983f880b3022c0228ccf00b22e7c04383b90029021e0218c2f008a333c01d801319a600f4201802b074e017c2fc869f1c360f046684059879a016202dc1e919b1016602c8c5d00ca33240f48cd904b2016a032c24b00b705dc6664059811e004c6698045199e0d340218c2f007600f42018075005602a484185e70c4a1ab402c8b9f035a301c0328cc9048e016c6638209046e15cc3264065833a004c6698203196206846638235063e087a02dc3cd083101666a785ff0355011602d91b3076e2e7c0218c2f0026334c45e803d99ae00f46688059008a0ebc66a404580b2335c01e8cd1008a0eac667404599ae016401e8cd107da301c03283f7008901961d98b9e80b3016466b4033808630bc0a2803280b70fb40f38c0680b3016c0098cd3007a33441a78401010e0e5c04a8059013a028c66481e9067501660098cd3007a3344200834f00ca190c3128043185e016403a802b1b5e05e462e80a901da) (ReplayFast.packedGroup 6 0x3d60ae8125031a06744ad80f5031e20ba0cec837034206743ed846b105506760ae872b0e5a02340168837024a124c409819d037e06e40d18019034e202c16e85b1031a0c440d583130e4d06ae046802d106e049440981a3003214ec0c690ab04b60e920d3c53b062e43dc13b85a70e421ca433886e90e061a4c6bb850d06a202b419681470c41068e0ce81b5106e204c046802d031a04940ae903f04da30644058537062e169c7f38fbb0e421ca410986710d2614246bb832d028e1f6a0cec813031a20dc046802d02ba067400c903f18323fac40541a18b4a00520cec15d1026023401688370a7620a4096880a831b04942498837011a00b40ae85070e5a1cac3f881bd031a204c009880b207e006408780d70fb50636092815d12b620bc0c6818f89d200620c6c33f02bb057441a41879d3214ba0a1c55102850616744806682bb141c03340bd895a0b9a032c0bd00c904160e28104807b00f44f6415ba3b6161c28941578cbe44041098d2682ab16148314149824a0e140a4414b8b6607bc5664149824a1b6c0a584a1029240547dc80dd1d3614c41674149824a04fc0a58531098a127436d85530dba162c0a4828503a205540ab8cf300ee07d411689df12c5055e10081f700ee08b45e78cca82ab00640ab82d502a9055e1f1815580ee2964131894682973ae40924149850a16c40a48f8b063238920a4cf77050a1bec2e185c121260a3c0e881d701ae356c1c28d2f1fe904fe09286d5237d04960928011226e2ac2092c125159e04fc03b8a06824b04fc503812514a2037c22582d900a104fe568813f0292471c465813f08de3e5a0a4d1e5156104fe0928a5102920aac2c18acf15a2006417f813f0cde34d48799123159504fe0928a5101be268446582ab0b062b3c770813e8293049452882ab0b0603f45674125957a04942c18acf140e02344d0827715a20c5c00a91db027f112c4164125957a119c2358ab1132e232a08dc13d139e046c4e5812504d204fc4e4413d827a04644e8413d8baa397c092411b824a046c4e8813d13921454276826d1e4a267a09ec11b13a2049409c89cf09e2354c4cf41398baa14ca092c13d022a273c09289cb09e2267a08ac14b132204540a48139133e04944e5811913a2274c2ea903f130205540ab825b135e0e448c2844b0ffd055e712852307c215f20aac14b132204644e8811513a640fc4c085230292127c28e85371fce1c8c360813922da267c09289cb135e363473389ba82970d5c08a4149824a272c09c899f09da272209cc11913a2175408a8523024a40fc09c827105d615f41e68562827304644e8844d207e26044e981150a4617544c8879d0232274423a82410a6e3542092c1150232274409c8125028716bc2ea91a30a464092092c1251322274c09c8115094a44cc4c083d51e2e2f244dc41398272272408a8551139e04fe09e84f7133d04f608c844713a104e608a8e2506fa045408c89d10272273c2a881a28273045408c89d11f1604944c889d3094a2494131813906a626042d387f70a6e00aa09cc5af03ee0b7427089810a6e3fa2092c11912b62742019c5250065048e2d781f10981045608a89cf113204644e881251302048c4ad899107aa1ec44e9412582322744223811913a20494127412d85ba0142092c11913a2048c092898102530b741a9412593a6226408a89cf02322744091895b07aa1ec44c84123939604544e7811913a213c4223899e822b035c08a411d82ee0bf208cc1191396046e08d84ef139d046e08a8077202a03344e44119921215ec4e441158022402a087c10f037a098c118811502960a5a08ac6710d1a05247af410f837a19843318d690d2217a414b406b86420ba4135833d0a6a3f0c03580831d620842076cdc30256053206dc0db228a23fa06dc4ed09e2240a00fc23d060a3e5c884813301ae0f7400f40a78892036c053857b014a218206dc0a500ee036c224810f1bd228642dc870b1a6a15ec41e880f01da206a087c0a500ee036c2248117096503b6834886481bb00441ef40db814e112442c806701b615ec42940db893e3ca2053c0670892029c80384f510a502fe046802c815711ac3ef40a78892019c27a80a50cd24042052c37f04fd025621384611d3a41dc7f9402d805a201404a87fd014a200c48484f71001029604a87fd005a13c44024095805a20142238095100d00b60168ec70fb102862a8820c805b125c4039015005a200204dcdef084e3a7401d8e86805b019c27a84eb100a00b44014097820e09ba04ac4fb09de13d43fe880320ba2002047c47f0989021e37d8f6a80cb0aec07b4063972a03ec5c6406198062ffc21e8be480bf02344d4401d9e7612fa008c08d00ca0a140088063084e434474e85c300be14b44eb8061003a011c844845d07e90196046801100c63a742ec85d500c2011c06e804120ee39c417782c480c3018c21390d100be14bc2968061059d018e00885c306ea109c8688387219602347a889d680c300442e1876f07b60f5c4f4801f82f6434a008c01100be007c043911f20ee069a00fc065011e004402f852d1e12018400f89e91ab2018c613408f80ca109c02940658a5a3c244eb406180c240643f1406180be00440e4821f071600440eb90cb0fc604e4030401180be004488f8f551f72164c2c584a3043e0a7409c80612031)) (q (ReplayFast.packedGroup 6 0x864024826f00d61ef43d7840508ce1e8a035c1850e1a0864046806b1f5e2262035c06b030a1c3410c870d0ce23ebc3be819d205d01ae0c2808d0e1a0864184870b1a6a164c24f849d0fa21ccc7db831305ee3eb40e8806b00763d3a10cc04904de1ba403a80731d061f0c3dc81cb04610616024826f0e1a1ba403a8073030a3a0c3e186e900e64374399853120ba037c8cd86710cbe085410c874e842b01bc039822e830b0124137870d0ce2197c0378073030a1df43de875d011a22646bb85e3045d0616024826f042a1d640c2875508ce1d5a10cd02f0e9906163858d3500921eb429b8185071243b43b142158432023410a4219809209bc386865f00de01cc11781b5043208d4386865f00e601bc11781b5009209bc3388f8b0ef635dc06183c2846b3e2c3d1421988ce3e2c3d74215809209bc386865f00de01cc3b6890b1f1505460248077046a1dd4024806700de01cc0a88751048a1e2424f818d0cc2067411741518092019c0a88faf0f1105460668048829b01dc024408380ce01260248215043211ac3c340498092020c10c846b0ead01260a8844b0432091c024846b0e6101260468049029a07d408d414d843205fc0a8807100de03240a6863f1ad23b8423587b5207e1de2123c21900de01cc73086630d2211ac8e68730848b01bc03990c6846f380c817421980921d2c10c873d042a1ce4041873502a201d40378073088e1cec00887471cc219743448e8309ee1d143a0849f12120a9a10cc04908ce1cfa041c219010608dc234879e846f012439f82198106012423584670e79020e02480830e96020c23587b881071014213821902a20c0c3dd8237010605ec8c6423787ae221210cc30302a21eec80c845f07ae08dc10c85990b461ccc04190cb0fd908de02488928433117c02482190e8a11ac3d9421987ae054418187bb00ea01cc7de8313231a020e0418535088e0e1c1874151809208643a4404980921edc0a8876108ce46243d44151844201243db80d708ce3a243d44049842a0124046824f048e112c11b879f0eee1dac3d581510f2a1cbc13b91da846f08dc122831708ce046c3cb873104ee4762122c4670f7108de233877882a31ddc18b87aa809733ec650832919dd012611b80d702a2087414285b10092375401185468093091411b80d70096012409082518896052a122c245060a0592122c24505ba01c403a812f18ed091611b80d702a2087428d835920dd054612782dd050a0c1417d806f00e630347a8815119ce01cc03a8ce300de30341f282450f721e7c23d8796849f08dc2974247846e035c1238e890f09091e2338786848b322c672423f89a22fd211ec7b908ce1eaa11bd189010a0c443dd823700e201bc039812f17e2086c1ef8355088e07ba11bc12f09b508d604687648457119c3d342158456085411a84670f5108d604684670f2a1dac225872f0bae3bac3bb8283130e1cf2115c2150f6e1e7c115830b08d21cfa115c79f0f1611a41a2873e842b08ac11a821508961cc211ac08d1dd60bfc2eb807500e6085408d87b90ef20b442e3879701d608d439f85271dc21ecc33a852d0dca3a0c3da423580e201bc099910907d22f8a10ac08d05fe175c2e3877308d63fdc1a28214846701d40378c1b181108c6235874a845708ac3e782190e920c2c3ea80d723021e042d3823122361f4a118c1330faa01c403a806f00e6157429d8fbd0626021474f82f919322fe2115c2191d121d2210cc46b0f6d085629885270cc9083613885d9113d082e83283c9086d08262ec85231a8107d6235873683df106479941e784fa08fa069c0d30fd5079619082f683af4414032859683a7015c8a641c986de0a6a0e2c2491bcd06fe075801283730e6c1ce41b1959201b20d7c4e909da00620d6c4f50459042608487d70fde060c3fa41098212238443c41ab80c231441128c8d192210f462741a78dee2d2a0d1c2a102e6438a0d0c08d05dd06366b48585205d052e16e808d018b111c0284013818a20c400986db0249004e0098813018a20c40a583570031004e046818d0af620d441b80c51062052c00c872d0e5600b40d187f1028620bc24880130341068e0a580190af620d42ea80c51062148c72e41a1a07e202a0c6c14b0032031441881b5011a00b40de86bf0fe1052e0a58835031a13d4092419d836a39fa0c6c14b008620d20a5c14b12b620bc062883109d2049429290288297204c0a58837011a00b40c68125033a13a4417419d90260234016814b106e0c5c0c681251fc21fc40ce825b018a20c472d91eb1df1067606288310b4e167c01584e5105d063606288311f5e1fc40aec57f1f15052e046802d10160a140628831029213a44178123894a052a062c0c5106d03d624e8122818b0234016818d102603d4258872d0e56052418b827702ba006429d90f70f620314414872104c6067c0da86710fe245cc6bb848f0072069a0aec19d01ea12c4046802d02920634409815d0baa14ac0d085370a8615dc7ac882e8343169c13b88291fce00ac0da872304b6459433f8dc50415067607a84b1011a00b40a4818d102605740ce80190476361c417858b0a8647a47aa419d84ee0c5c29d87b1018a0acc414418d82ba03d4046802d0a0e3bec175895b1dd6163c417880b106e09dc5c080190aa606341d18a68831b076c69483330189) (ReplayFast.packedGroup 6 0x864531808d1366074c0eb81d5161243dc585846b1c6223720ebc21914c6074c39087290ce21a4c8d8907911b9075610c8a63062e155c8238aea83a7075458581d3160213d411684f7088e00520eacb0d03a62c040ea808d1366253c0de903f142e07d458484930432298c81886710d1a19bc69a9127052a3bc424381d683eb175410c8a630a4642e458641d583a607d458041d3842a086c41f894f03a602344d9821914c640fc57b81d5142d086e225821484332bdc52e80fd03ea2c0410ac043045907d62bd822c83af1e6c5868fa1062e3bc47f3840b0656028c126809283ab09dc0ea8291052640c40da80c31e9e2c020eac1890ce21a347788b0c83a72c2c57b8447002a11ac27b88dd0daa2c020d9c5c30df5067618282de800b00140e9418b800a179a0c2c0051b5505060028140812700140494183800a110a0c0c005093505fe0028dac82a3001437c414d800a3cc208cc0050c3104460028dbc81db001430d40cf800a1aaa063c0050c2902f60028dc8817700146cd40b581a615ec24c4095870e34ba041c909070a3a6c1b186d50f92113a03ac47308f6284a039cee50b823d1a038c933220e255a037c06f030205fc535406f902e060c422405d88d6235a02cc05d167e01642238aba80bb016455d857b014a2caa02cc05d167e112c02c405d811a271c27d807700ce13cc27c8b3d144e148c5998b2b2336364202cc05d14ee016459f84fb00ce13cc59e84d31665017604689c700b22cfc4288ecd0b721c3438a863d0ce21a4c02e88f11dc205fc06480c71bb60cb4273824b063a1a0c31a860701d9017602c8b3f00ba2cac80a84fb1679017602c84f9167d016602c805d0baa2cf202ecb2115e6214404689c700b22cf481f8a27050626144784059811a271c02c814b025213c459940599642103c428855d15e60e9c51380eb050623c41828059130e16f420c8c6a809708941148cb2806300c472040498222075a01fd17d00b900f62eb87c70bae05b45d2400f870a14c42628e250daa0e2c04a81d4800b012403b800f000a1c340248d850f05003e002870d1a620122002c08d001e06d400282430105003e007814d000a19c404180491f5e045c0ce400f829a020c002867112ee00fa002c08d0096001432f8049001e00f43af84f50eb100f601e806f00e639843b881bd0f7d003e32f800e8097197c041849f1cfe06d4046800f842a19c4024874d205e01dc3a740058106001404680490af602ec24f8e7f036a19c432f804b205e01dc0074005a02a001402481850af6012201fc049019a0672002c08d007e001432f803d00de01cc3a68e610ee2012e02481190af607d480a876c807f0014041808d023607d42a08f90801f08543a74005809219c400281b5205e003c1c2804a801f19c400281b5052e030c6e5902f00d600fc3858d35086e3a74215800f0a1e01c2007c437085616442c68e9d1b961b5400783050106012403a849505be14dc18987c5047901d6182857902d60c9482140058106149c01f8005070e048403a83db00e21e740708081038501c632f806f00e601c203ac3870106149c32f806f00e60b2c17180471d3a01c60388f990eaa11a439a40718f4611a43a040058ce201ac0418527000a009401184291eda0f64255837506ca151c1f784d904c90016024803f000a09dc05e808300ea087401380d11b2e020c10e8027016a033c01e8327009216dc038806f09b62fcc28c851b03422fe416d8a210e660afc379823f17dd01d613b808302a201d40d98e2b016a347473f818a80eb020c038807500e631d471380b51a3906ce04183e70242062e0a6800f801e01220a8c277009202f67a7804b829a003e066877a800b1c2c69a867101060a4c0618f4f000a16442158d2f092a14dc05e803d009203343bd8fe70f850016338803d00920a4c0618f4f00d600fc04183270b6e10dc002821d004e003c1f3804b02a2030408880770341012e01e807100ea31dc78082f302623d9c025400f81060874013807100de003c09a8bf2801f020c10e80270ce200f40248293018601ac19385b702a2030426d81110a36003c0d04151810608740138049026201dc02480cd01771d0423587ae800b19c414980c3086e0dec01f870b000a020c03780730ce200f40358e2b181a02ec68e8027036605cc0b481fb181e2fec1948c0a817704d4715400581060124038807500e60f9c1f68c751c4e33b4780848f094a34746478733073e04c405d859d19d6193463185ed174e10ec002406b8b2a09d414980c31b961bd4865403f807a1c5434986710106086c15084d501060c0c10d81b5052209d417a403d82a23cb401e804902a200fc3df807704dd00fe01e803f011a1dc4024807705461dfc0da81d100d61d7a01fc1510092062c01f806700ee09fc26983e11a920fb43998f6b046500fe1518048807b01240a8803f00ee09bc01e8185009101ae0378073046d00f60a8855d009201dc13784fb09de1ccc046803d00ce01bc0398f8b036a09a410c814900d61d4a10cc04909de4174399403d807a1db20c2cd330f3100f602485b7007a13ec13f837d0ed101ae0c68661045d00fe0a8870d0dd201ac01f8f2d030906763bd902f0ed9061602487bf012e148201fc08d0e1a19c401f8b810ee21c4c3bf403f916e1ed401f822a80d705440a6870d030a)))) (q (q (q (ReplayFast.packedGroup 6 0x25fc08c802c8157045423b84830bae02ac07680c91146046607582ff05d6244463640ed888e11dc009808d12b60bac4248391036e342a055c0ab08ee1694223801308d6228c0758d770cde35bc222839101d904562eb808d0236239450d884504ee3b84075866f0c5e19ec0be8d7306260bfc88b40f395d2003c57740ed92b623a205dc2ab022e278c05d82ab022e1c7c48340bb817603cc23e40bb81760c5c03385071a6234dc38e850b0e161584126840b014619ec076854c81e71a3c3878d3081db1b8c36480ed0232015c15840bb8556045c279801309de142c26b862a812b119c514405f8486019a02dc66f0ce234d43468ee70b9900f605180ba803313c427d822c802b13a40d640138026017c00a8285003211ac8d488cd084e11e200cc05f157e005601e801511be049200ac01300b612c4128401380b604544ad8013149e474c00a86d50249005600989f3011a262c13b8a5b0b4e293c01e805b060a3a8400c809514aa124c29d801508ee177c77e872107a21c0c884841c812b004c5278e89236d004e04680f3158e0cc40098019092e016a009c0f31356283c563805b08d6235404a902f0ce2119c34680590896004c6bf83130f9902560798115158e11ac46a813f024a157415c81ef020a02541ba8380827f242408a40f380b603cc09f81491192023408d8fd9039d0526079813f062e023408d8277029235c42378f9712dd052602d844b037e005209fc0f302ea004c0c48dfb08ee0052079c0f3140a46fc2338311031e280a079c0f300322814494808d027e25f408788a101ae3a248d740f38292016c08a814301e50526502805b007a11ac45083111d41048e0c48dfa822b00f402d80150292048c06f844b00261e7408a412380be2b6400a8a09157e294c83487290d26016c18b81228293017c56c8abf002a016c50485d714a60c5c83487290d26048e6bf81ce822b017c4d18a09157e0a0c466405f80be0454091805908ce2b1a091cac708d6462446a411580be108456384670a5e016202fc05f022a016c046897d207e048a02fc05f03b204940a481ae83b3045402f808d00b6003c49081cb03b1045608a827700be00f402d81e1205205244988019062e220c29e87090e4220a40be8671036a0a4c49e814710f63c442a741e1822a017c0a481d9039606bc09241d9807a016c00c9029238a016c18b870903d6073e2258012822b017c0a48114831f02148c34149807a016c2ea90b31d420c140088da8822b06bc0a4405f831e045400c805f09d205220c7c08d022a048e0d781250daa17c208ac05f00b640fc2ea8985237d017e08a805f024a063c04682ab0b46016c2258f2d131640c413b866f1a6a19ec00a892d056e293c2658e62822b017c092808d0442016c27480190896004c0918fe704821c840c4867120620452091c05b00be049427480190896004c2ea8317007a14dc265857704b60cac347867f056203ac00a405f8442168c02d800f003214f402f82630055017e01e909300be048c8e188b1002a09dc06b805b001e006401e849f1c4a3e2c00e81b5052219bc69a8fd308de11ec10a8a4c82eb112c02d412380b600f477d858b0d01017e02d808d007a40a44c5403d80b600f400c85c50f7500f6046803d0b82048a01ec05f02ea017c4be803d00be262c4d587b104c614d449041758a4e226202fc05f0a6a05d44a4803d14b617040e78019021e261c46a41cf8b8a1eec02d4175807a17040ba81cf024627ca0e7c03d02ea14b400c852714aa14ec2498535126209dc2d390310cea19bc3728d350bda1434879841b08aa0f44237845f149905d602d85c502ea1eec00c41758a6a05d41a28da482eb17040de810f0abe048c4c388a082471bec02d403d8b8a3cb400c805b12b600f42988125224613a4569405f8a62049201ec50700be037c2e2805b12b60bac7968efb0032163c2cc8f83007a14c409289e108da06bc56c894320da084a02fceeb00b7017c092805b019a01dc02d405f8086016e02f81d911a60c140e78a5902ea0064572821b024a048c0f081330a823a646928add018605f402d86eb0dde35a43498d77065a407c50641e19572119c56241238436076446980d7128e073c52c8ae502ea006409281bd0abe2834142812303c1086e0ec86d511a5084e3758723090907662358ac4839f2b148a5817500322b140ec812515ca086c56e80d709260d140428ad704d63f0c1c181cf042602e411585811c322832115c46f08e639e455c421b84362b120eccac503b22b7410dce8923310766283832e82eb2b140089198817b10f405e413985163ffa098c1311a3a0c1429284c303460ddc10e82f3131d021e25c81d8808b11ac08d400f801e05ec0ba852b212604e48b6821f07163ee4336400f8a56003c0228201198901162ea80450b7d003e2ea800f0a5615f47238f52801f14ac2ea857d001e0f041c58909073d003e10d852b0baa42f404382ed0afa0f842959093011a04e47dc8d2f001e10da10dc52b070a41f425e813905ca0b3a043c5d5041e021c108421982ee446210ad01906e101d603a8a3283ab07545808f7703aa2c040e881d283ab075410a80770459085622581d503eb023425880c585ba03120eacb0d03aa2bda0ebcfe71f42102c18b82770d2619e42fa832b065a40bc6ae80a30299075650b80cd045a) (ReplayFast.packedGroup 6 0x4c0388f2d128101c6038826f2236004c23584fb120501c6042826b0e32019a037c26f01be004c03784fb13b101be06f826f2236046c037846b01ae2252037c209118501762338014805714940d281f2803b16c42df4015803a0054015806f00ba29ca037c015005601fc53640598b52004a00ac0150bae02aa015c08d00de00ac08d802b00e201644bf407180e200ac00a8097011a003c4de4097811a01c401589bd1386005409489bf014a038a038c08d005601c44bf8015207e01fc4e14071805601c404689c3012e005422680e4812f0234015811b00b300b402c8317005626b44dc815a80e3025c07c802b011a01c409e4097805601bc05f407180b200ac046802d1372048a015c02b00df112c00a402b80e200ac0378097014e062402c801504ee169c18b805f1afa476c0da81db15d2111c07a4071805601bc48480708057025c05381890056016400a81bd00be017405c8119144502e6258828f018a0052037c02b012e01bc053818900b206f402f84b1002a01740a580b880ff046400a406f812e029c0c4802b0442016400a806f04ee0c5c77891db0d1634d40e98fb701e501be03f801500de287c22380e389e2004a053c07f1436016401580a7002a2c5c0078b1d04c61ec42af85e1163502e62588dec814f00ac0de805900ba2c742af8a1b03ea005202ec015092e0172038c07f143900ae038802a814b111c00a405f84ee0c5c339402b80ba029402f831100b2025c0158a11021a030c89d402b802a0294223801300ba025c0c4805f062200ac02c84771bf628748cb84f71445029602f8097064e017457380711436038c13b8d730cfa19fc338868f236101c600a802b0295017e0158059064e255c0388dff1bf6017c495402b812e01fc02c802b1256255c13b831723b6252a04bc059012e0174052850701ad029642580a50db6211a052c0970fe606f400a805d060a1eec426855f09d2203442485b1050a0b745814097802a0174718884d03960464423407f803a0054225805f8296005200ec6d500b9005602c805d003a405404b8b1700ba007400a807f00be405404b8a6d20f6287204bc015019a017e03b80148057072c02e401d802a019c00a808d003a00ac59389c300be257403b90411445017e1cc802b003a2c9c06680148057005400e807f00ee13d45368a1d00b2168418b802b12b24314728868e8057005402f801d011a01fc00a81b509ea29b402c80150b3601dc27a8a1d137a0c5c02d902e803b01fc00a801d005629ca00ec015003a025c03b8a22812f0054015c4fb200e004a00ec059002a149424f801d00ba023418b802b138606343478723065a3f9c0be85371d020c146c881b5024204c41f3816280570c5c00a85a100ba072c04684ef012e055449189bf218a00ac67b868d0a6e06d40ab4097802a01740e5808d04c6248c0c687230ac23f9a03fc0a500fe005402e830b014e025c59184ef1d4a2c9a053c0670029029600a8067002a1604137807f09a62c9c04689bd143a01642cd84fb002616e4386870b0ce235bc00a80a706f62ba44688d891ac501fe00a805d011a029480a807f1385029605c80a5002902e600a805d202a02e408381148173017414380d680ff02342778909137d005602c805d002a2cec6f49015165201fc4c6895f011a27140de899d138a29d40928b1e80ff017402c80151676405459480d71bd229d458f810f002613b4116808d00fe041413689c520120e0c0da80b9022e405c092ca25214609dc89384870ce5045e13c8ed0821f035c20b8f3305820dbc06e4015802a2ca41c2805d002a2ca417280151d722ca2072c4f70025005608784f70026157400a805d060a035c2528117064204bc072813903ca077c2ca81c8822f02ac2ae85da821f0174042855d015603b62ed80e5860a06547f140ab930e0172037ca1d001e288a02ec08d20160394055903f021e03b402c805d11ca228c3ef8277062e476c46b405d822e043c02e806f00b203b47ec8b2d1bf5043e22580e481db01742f740e5a0a6010c03b80ec8157049408780ab00ba29ac046811b01ca01647ec844b1089049623580e4815702ac2a2410f953a017407280ab021e288c59d86db0175043e02e810f14ea27d405280ba821f016408b812500ba023405d846b023605547d7826312ad0396055805d011a224445a88a311da03944778067017606343478faf10fa431418b805881cb02ac451805d116a23b447280e511d6016418b810f21ed039605588ed00b2023444888a300ba22d418b80e511ce3f8429c887c81cb017445a808d11223ebc0ae887c81570a1403b80e511de16c419280ab058e05c40d982f6821f1ca43498d7f08961f7a072c05d0bde0394235810f162e01dc58f811989ee0462087c07701ca043c2358957163e01640a48313027e04a458c413f80ba04fc3844149850a1abc0b885b105ba0b1a087c08d008a017409285ef08d6043c58b84470a620e140098ef709e22c6209fc44b00dd04962358b1e8233111c00940ab85ba23ba02ec0ab20a601dc02e40ab9dd6017602e80ed0156029627d80a4822f11ac50d40ab81560174076c11705522c5a02ec05d20a502ae02e9053015603b408ac767144503b61ab8066814b029400940ab811a402a02ec44b00ba02ac02c405d80ba2b9a055c4830bae023408a84770156)) (q (ReplayFast.packedGroup 6 0xf2409281150232048441e886504f600b440d885304ee11dc12f91271e2e076c78641218242264c4ee811b13620c5c83480c701d60ad439141218b5609dc090804715ea2c1c18b81891afa132c120412181d6048454691d7130a241a090c12114f23f644c288f2824303ac13b828321b60c5c4c288b8823307545b18b4113aa217c542847704ee03ac59b41158136075408a886b13ca2d441418985121d045608a8a7b023621547ec80eb11ea1c044da856a822b11dc4c28307091a1b4436786711a6a3e8440e81151dc222ea074c119024604841c28a39008603a2091d03f024504961758562824717540078123130a213a091c0e9082e026a074c119024228ac51f8a430baa075423b840d0896204479689fb209e1b3c36c8d350d26398c87483eb01d104862258385029504662ae8117803e106208ac08d1329043e407809b1021016e6bb831700b500661c28018821b025403f410b817a1dba00ac0bd0029029e1d380a6814b0e9c0524107874e0e52009c3af002504161d6801281e70ec400940ed8776004a070c3b30025036e1da801281b30eac00940d18772004a066c40f0025031e1c88012802b118c00a40bf88ca005205ec3db002902ee09b801481730f7400a40b587ae0052054c1330029028e20380bc813312ac1704083801e020a03bc03506d1019e02a818a80c3133405a404b818e012c60882231829012e02582268033004c05c84ed0071004600f8013002202fc05d89090031004605480390022007c00980ab09ee11ac05140178baa112c1e48017040e16fc2c683cd01a1005e22583c9207e175400783cd178a004c1d1860d1d96393474e84370b1a16fc77d81ff0a5a0fd42bb8017130a120c08f80cd03563144030807701b202646408c890722019a06cc19b0906042403b8cae81a70a2400940d1978a10da066c49909da0c1a021c4ed0085031e6598c05044a32d2062c0c7011a0312063c011131a02a2062c2cd017f0044054406f9f2e005201cc03900dd02ee01c8298817300e411640b580721102055c0391dd102a601c9052814f00e428040a580721412051c039122d026e2768012812f118400a4095884e0052040ce9d002901c61ba807080ff117c00a407d9ef2005203bc01512aa11cc771406fa0d642345b68b0500de2a2c04689db168e01f403b8dd108ee28ec3908dfb0ce205f46bb80c31e2101be297918f00dd01de192807680fb0c4c18b8a3b00ef3d2c8354071870e09e2037c01f089d01a606d801280cf0e3c0a6404780ce011c00a406788ce297a023c0470022299a02ec52f0029011e00f8013008e13dc530404794be1b545974039803e01dc01c40438026007e223801e804b16b46f0401f803e010c012837b068a0c146e580471f46017404280d7033a05cc09c405d860a059c864816d0339011e182808102c900961bd8043003e0344070802506b2009c023808501ae0f643788d1d0fb9011e0218987054a03b2012c0e106f60d141828025008e432410e81a30271011e182808502a604e406b4043803e414c1bd801f008603340338e25038d007e008844906f63a74023905d003e01740349077011a13fa034c05d003e011c82e866906f6112402180690342176c05a819b193a31ec25a806700dd01a617f8321026e35b202ec01f008e0de41bd8e9d089214d402e83090dce179403e83211aae3f0a00fc01f010a01c403f9054808f011c03480850a5d01a602382a50a5e011c038843e808f010c2da8669011a0dec74e84491bca0d0c02380691ed214d408584a71cd63f0c0d0836080d304dc334808d008616d41bd8e9d08920d0c0238f7902f605bc10f8d6d173217140338068808f023474e8047095e3da46cb40698892010c0d080d300d101f6213837b1d3a11241f28465011a00ea038c0850612461a021c077008501762ed8e5c80872674021808d06f6112404d805c80d30dec64e83a70c522ff41e683c1006e2e4464f807d2175017622390528087010c223808d00ba3974224806900e2021403fc2a50bb501c6046804300ba112403484471cba379403885da80bb1124223805d01ae414a038c0dd0ba10176223808d00d2004406b80d32102111c1bd8e9d0186109c14f8299088e01c402e868d1ebe425202ec4470ce20a5c471908c8087023422385c10a6214d4293852d00860174224806f00fe046c2358987113901fe0468069084e035c05a8299053e01c60de86d7212901be5a3846b130e241202ec043088e17044c390528087149c033403980860334037808d007227e44c980bb0b4209dc53c8d930186061c02e406ba0ea06a201cc06f00d600e405d806700fe2d2201cc06b011a0c5c04a827700e2142c7a48edf0e161c5407d8d350cf600e204ac31709f901ae0468983147a2854699870b1a6a1c343388a291ba20c4c23588a700d6245203fce8900b900e67a48d91007209dc2d0913f0d26142c69b83170e3a39f40eb847d1aba102c12684cf03ba028c063818315d901be13784b71cee09bc03784b7002a01c43858d6f08ce214c5a4845915e901c66c28c5880df01bc038807f012a3d2406183c300cd0256137884e80ff09bc0e3807181f201c4037826f064e04ec185819901b205840b882e90a5e0054468848300fe31b46528d911e9200e405480cb0c3a190c233819080ff09bc04a407184de) (ReplayFast.packedGroup 6 0xac2fc8db10cb6312c007819f040e0b74176800d01ee05e40bb80211892310400282550806078c2dd80070092311c26385172039003600481fb18620804616802b0bf236c40cf8207184603bc620817b001a05b40f3400d98463124008800903f630c41008c2d033e00ac2fc8db101de310431982ed025e05cc0068c248057003c004820717120804616802f18ce00c405580299c52310a007c069002200240fd8c31040230b41038b8905ba0bb404e8c2902d6066c0b68169184605bc09d8c41184a31241578091015e193c32986351a9e4544078847100e9001e008800f001200a461a84b105ba2e2401b8c450156001c0538061098e13246188c4b0056154a003c09f00121b7c3668db10c06319c003802f17d230b40fb8c30806f00445c4800f001200a461a809f0b7600dc0688e0b1886311c6a381f104d2137401981f71ee2312c6168c330ac2085a01bc011001e00a461a84b117120efc7128c431c86180436380a7014a131c2b0807680530024014849d0a623d72014c4b1001200a401b8b8903f608046188c2d1f1600bc0cf85551896132c04580a680ef15546254037840e0022014c009040e2e2405580d11a8e310a004c011088e0022006c0af02550026008844b001a002401483a31a12458401c4029802201a400685af047600a42df83851c52342401c860d1a9a070c0138ca280530034004c081001204bc079400d8022003421a83a31c1616bc4f585be801b342406c84351a050026004801f00521a9c0068e0b086a0262006c069001a328c01480090d4e03e40cd816f00fd00a6006816b1945003600f8009175e04040cb8c3d086a01640bc8e0b02e2035403e40098022111c07c8009001a045c8328c3c801b004403480f902e200340048ca3088e1834726814b02be40fc094839301c60c1a006c011088e4192004c06901f2066c0b5813b02d205bc6358c791a2200243068d4d078a340c684834b087a101c18d8106801303e460b8009005200dc03683cb1a0500260348c1702d631ac02a80f902da33f40b78d1102d231e40cd813b001a00240fc81fd197233c460981190caa01dc125812700f218146898ce50aba033c2ac84dd1932346a006c16b18d603e40b68cfd055e09540b48c79015e05bc6888d4d1a06003465c82031d96304c1e280a31a110036157818106920d2c0068d08811f03240c48467012a11ac2ae80f91d2a0e1429880c500d214c41c2808f0daa3ddc3e580b70166066c457858b0592034a054c0a900de04940b7812281930044225801100d2032457f808d02362a0c42e903f146603ac8eb87bb060a23f2064c08d16b603240728b4881931b5403488fd15060524034819b00d200440229141029e17dc064846b15fe2d445ad81530cee19c42f9868d02063d7c075896d146609a4096415380223b8451981290259053e0349141008a131c0db814f018e11ac57f414f829e038c43a414f8022327c0718b1316b60b741418a488293112c00840fd85ba0042045c6df0d9a36c430181e30116319a06fc47b08e62362034c01105d600440a4806907d640a2034c149070a053c0088f2d088e037c4ad8149086a03f4225812100d20324022414f841a00440a483850896111c4ad814f10c2026c433414f81ca1e920a6c02110d20d820a4c01105d605340a48347205105260088efb0b1a111c225814920ca10da0a4c0111df6163421b8011029e0cd4775814905d6256c07e844701be112c2eb834306c2382428f414f802205340a48efb0b1616344ad82eb1dd603f422380df0896175c1a085c5086e12f41a1851f06c105360088efb0b1a0bac4ad84470746053413884190c2e01620a6c0111df616344ad82eb1dd6111c30b8d4282933fdc008414381a203645de413f81da036c0098bb881fb03f4008413d88320e8c02c413986060c140844137936e26644f78115131100760088b73151e075423b81150b4a28fc2d8801d0b861c9c1898e171afd04ce42a886b08ee0752097c12f15fa2172097c47b025d04c606c80d1175904be239883a81e7073468840bd812a02f402980bd021901fe219814f01aa01fa06bc0f3126a30ea062ce0b08320fba01cc0e100262eba008c0390021025e0548096817309dc2d38d7c81572e240708c448133340c5d781051a1100e636a80c501ae0c1401c812f027100e600f80c501ae00e404c8305015500e600f8039130e176c06280d7060a3dd4717821d07b202ae6ea844f032615e201cc0391bd202e400f8467015502e6062805c809f0c140548095017e04e402780b91ba9048e11c9170818b03140914125860a0b4a06ac0d51a1d031682a85d50189048e00f8085087e22cc2274121824230e46a38c3b01c245845c2412181b20e8c61d411d823a32b40708b96823b004c0768b9480c703b400980628233305c67882291971045e63580fb19450356688845718f1012e5bf80e10095006600f80188183112c1e4401980321062013c49901ca0e4a00cc3870182006406a85af077a1b0c1ba8135004d030606a80190b5e050c1de84350baa10c41c383750d86009c14690b30182087c08e40d5822e00441c383c7003203540f68375004e0fb46e7844e81d3164412e40d5877a006406a84e2803303a400f801881d3045c20b80e8822b11dc18b815a81d3045c2ea800f01d20aac206808d0896))) (q (q (ReplayFast.packedGroup 6 0x402b84cf03ba00dc74883170d1e1c8c196832b1f42098413b8487007a35dc33785ed0872114c049403d81f6051c0c24037862e09dc33e85f50cfe19c438187290d1e40bc6bb80ad1f420cb419581bb04c205440bf86bd083e108c2438480806b0c5c13b8d5d0172097c33f868f0656096c2438b450017029c76440018a8614f429b80010016027406a80368017020c0308faf0069000613b853d0a96168c18b803d00aa00040058089227e1c0433f81c10d1e192c133832a807b14f418b82770a92152c01e84cb1ab900f633f868f065a00f41954009823e0022019c033001101460328008809303bc004403983fe0022018c207001100be0fd800880570814004402983ee0022007c00f0011008e0558e3680230f3c0084021802603b45c3401d802603845e1401b81fa0022008c13f0249002600f8008801b011c08b80b70f4100260048149001a023408180508013052400d80830012007c011801f0012008400d8083005e00440158b730312031c1d18385193e00a40458ecb0fd1004600f80210036020c00880c700390046010800908ee007c00d8083002100be00f80090042006c041886710ea031c23b801187460e1468581cd01022f1409e4009803600bc00f801b010600342a9813701a217043548d0d01c2004c06c8bb30012004468340218036020c0ea802115f6007c0714021808e0084421808316260034155801f011d00860ea80470106007c0108189004600bc2a98b0f0a86119c653808b02de01ba017c00d015e3e2c71282850631008e06680e48043007c0ea808301c6210200dc00d011a007c028400d803e052400d8119010600340468fdb01ee05341368d428037052400680f70046006c010802f0b860862017c00d01ee01240558177005e350c4408090805f003400f8fda8053106402c400d803e003401481070b82237a014c149001a00bc0e8808300523b2c017c00d00e600bc0189093098a05240f99162806314c4006402f97be0032014c0911a8500360468149005e00b4014800d107a203c03f885308ee00c2006c08d029200bc016801f00520034087809b00b604cc018402f803e00a4006802f02da0e8c02f8039086a044c02c40398012007c1d1816f01ae00e42ac806d1a9a036c67c406d99be2acc2e48bb28073007c1d181490202163421b836722c200e4051405f8292022c00f8419014e2612017c149003e003401783a300da391c1e4805f0186052400f802f00da391c01483c901020734306807117da308463681452356037a038c149005e01b4723800d003e03ec090405f98d2017c64f406d801a007c1d1800900e2036c0364071803e004a036cc691a02327c21a805f81f630ea017c01f171610d47a0802f01b60022017c01f171610d47a0800d04ca04c2014c01f0052003402f806d005e026c51e406d803e00a404d8b0680bf007c014814901362192017c0c701d6017a014c01f005200340a4886a805300a40068a4303aa03240c4808d13ca03ac1418c53121e05bc636812900dd00a60238029029201da014c02f001a03ac014801f018e017e1d18c68801b007c006403184ee0c5c8938f170566097a006c0ab00921704006805f010a10bc093803100e23cca02fc1190832052405580490b82046484c806d012202ac02485c1011a083c10881ed010d003600680ab0092170408c805f01cb106400440c381b2327202fc0cd0292022c078801301da327c5c8860d085d00c608c8418801b052400f80c9011a046c018805f0186039400680988187007c061405f803e0324018805f01870394514405f803e0324018805f01ca214a02fc01f019200c4046811b00be073406180eb025231b2061c0e515e9017e2d3827701860204714812b01d603ec023805f062e06d46be81db22c504ae634801900260022018c08d02360464517803110b22bec09582771fb203ac6b891d911f211bc0374137819204b60d3853d1f0904ae0188317145d007600e8b4c814734048b08bac803b00744334045808a028a094c47108f60322093c0ab0d8504960a18bbb01c23462034c069027103060348136803b01a400e402780d2009a008c0c10021005e00b8010823f01a408f412380d20c1a039c073002100ce0198010823308ec00840f581ea0042084c069021102860508010822f01a415e41079dca0042081c129002104066c3801081f301a442b40f380d21262078c069072503be4d2801081ab306400840d18df60042067c069228503160349140816f01a440a40b39aa20042057c5b1002102ae2d78010814f175400840a580d22a1a023c069008d028e034888a813f01a445c409d80d22a2204cc06914f102460348272811701a40cd407f80d2206a03cc069104101de034882480eb01a44cc406180d22a5202dc069103901262df8010806f01a449b403580d224e2018c06914fd00be03489fe805701a454d402980d22a4a007c5bd002100362d3805a800b2c1c2398af480070014622800d078a000a006c005188a2e2400f80d1005100161c68005003e02aa002c005186a00240ff8205000630c46168249099a3cd432b86cd014e12d41e58c428007004400481ff18620814616819f000a30d412482ed0c1a000c003917f17d2131c1d18c44800f00d4114864f0ca2192433581c101ca1a8a002c011001207ec6188201185a) (ReplayFast.packedGroup 5 0x7c0a480010012000c008811d086a073400d812f0252002c006817700a205c48664003803e000c00789870292002400b843501a6048c07180f0802f001400c84368007052400f800f130a000c0468149036d000e00480170006006408e4003801e2614041801f0005005e00789850106007c00480d30007048c04d80f28003007c014810d011a00040858418800300a408686f3002e0024008811d029210d40068123018e0f9c0008003177a00fc60e4001829200a408686f30012047400b80c500fa05c400884350016006c06787e10246000400680c7011a00840a280bd02160f9c411402988de001405d80bf0de60f4400b8009003e02f405a80dd0832052408e80c50246418407c4017801e1e74054805c801300940044005801e00144c38008800b003c2c68433003e02340a4809508620734002802503723d4c06980f3004e003404d90b30252048c08480e9005200740de801588ea0112002c433003e052430691ab005a1634007801f029200e4074859517b61644218802b098202540e68419130e42cc00b800d03aa005404d8004805b003c0a4801f0c1a10a404a8431009a3cbc6cf8158804b003c4c3401d99822e740828cc28037007468f80ed177d005665780d91955002e005802103cd002e08e806304f9000600f801b000214f40058015013628e200ac001003614f400585430db62912005c083003600042a1800b013628da005c001003614dc04180a70292131c291916d0aee002c018802f146a33742e4828102ee05b426584c9021e317c07f8c848003023401280010a7a14dc03a80b3004a000429e80750a86226429180a7098e14dc8b68577001600bc66e85c9002a0a02012c001011a052401682ab0a7a0094060811a804b0004046801f0a86226418b84c70a6e029c291916d0aee0e8c017828119ba00560b9811b08e60052000c0430001002e751839f06be1472000c00b0002150c052814900fe0264023828308ce013c04f400b800214f42a1808300c2002c337867b04ee052403c804709960092005c5e1205d00062a1853d098e00040418149006a40bc00581b51f1621b408a812c806b09dc3378d690cf600f46ae400b810640bc0da8f8b161d000600082770a9214f42a585a30a6e00d402b84cf03ba00dc748803d1ad218c48178d770376002c78b8055087202c476e80670c4a108c30e80cb08d618b202acf17087211bc20d8fd911b6114c04b400b800214dc2d1854b0a7a152401a803d1ad240bc0dd8057099e077401b8e9104ee18c4058841b1aee096c13080551bf611bc21c84530222025c7ec800b120501566e98183028100f62d1854b0a92)) (q (ReplayFast.packedGroup 4 0x940dc8001000e000c01780228007001c0078001003e02840018025029202340028e5f1bca10dc29680dd005e01ec0f48706800f000c01280010156052400f808d000a001c0508de50dea10dc3f390cb026a165c1868d64800f003c72f800d0012007c20c811d002200940a48f65000e0424025800b004d00360018149003e00140d8400b8002007c07a80331ee1001e0028003086e0004055806b09760122001c0250002007c046814900063fcc0208435000e004401d8667083214b405080dd07e9001e00f808d004a0524333839c8007007c0a48435000623dc0008149003e023401281b9086a000c2e28ef70012034c0138001015600940a484350006171477b8009003e02340dc80d301e601a400381bd001a0014181806b0cce028406e80c500a6043423d801c800f00940a4808d0029000e007800101560014001828d1442129469f8ed68007007c0468149004a10d407380410372004420c800f0b8e00040558005216615a429184df1dad00060a4801f0002001c0188002800f00141054003803e009400380030245001e000801f005618341d18009001631fc64b8cad180200e4003400b8002007c015860d074600240098bff18fa32542b28039038a3212003cc870492067c00391b48007038c04d80f1010603ca000c01f0746) (ReplayFast.packedGroup 0 0xf808d0292))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27427 : (runProg 6 (evenMask 217) (s27427,get4 s27427 0) p27427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h79 h84 h93 h102 h106 h107 h108 h112 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s27427 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4793,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1007 84),(R Z5445 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1990 7),Z6941,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3357⟩,⟨⟨(R u102 Z291 102),Z4931,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u121 Z1270 121),(R Z5636 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2423 u15 15),Z7408,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3579⟩,⟨⟨Z557,Z5043,Z557,Z557⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5802 u107 107),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u52 (R Z2690 u20 20) 52),(R Z7741 u28 28),(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩,Z3833⟩,⟨⟨Z771,(R Z5320 u112 112),Z771,Z771⟩,⟨(R u106 Z1753 106),Z6719,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u57 Z2941 57),Z4363⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,Z5484,Z1076,Z1076⟩,⟨(R u57 Z2099 57),(R Z7043 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3417⟩,⟨⟨(R u7 Z341 7),Z4954,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1336 u122 122),(R (R Z5673 u107 107) u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2541 121),(R Z7447 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3644⟩,⟨⟨(R u108 Z592 108),Z5196,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R Z5822 u112 112) u127 127),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R Z2770 u125 125),Z7826,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3882⟩,⟨⟨(R u1 Z817 1),Z5357,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1815 u67 67) u107 107),Z6811,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u57 Z3022 57),Z4625⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4873 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1126,Z5501,Z1126,Z1126⟩,⟨(R Z2212 u44 44),Z7140,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3469⟩,⟨⟨Z436,Z4989,Z436,Z436⟩,⟨Z1377,(R Z5689 u112 112),Z1377,Z1377⟩,⟨(R (R Z2610 u116 116) u122 122),Z7543,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3719⟩,⟨⟨(R u46 Z656 46),Z5252,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1655,(R Z5838 u112 112),Z1655,Z1655⟩,Z2834,Z4099⟩,⟨⟨(R Z887 u20 20),Z5393,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u108 Z1849 108),Z6868,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u126 Z3201 126),Z4687⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4891,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1196,(R Z5619 u107 107),Z1196,Z1196⟩,⟨(R (R Z2344 u110 110) u125 125),Z7227,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3530⟩,⟨⟨(R u106 Z484 106),(R Z5026 u107 107),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1432,Z5705,Z1432,Z1432⟩,⟨(R Z2661 u116 116),Z7636,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3794⟩,⟨⟨(R Z701 u110 110),(R Z5291 u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1703 65),Z5855,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u52 Z2885 52),Z4247⟩,⟨⟨(R Z938 u20 20),Z5409,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1951 102),Z6900,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3319,(R Z4744 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4798 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5449,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1996 7),Z6965,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3375⟩,⟨⟨(R u7 Z303 7),Z4935,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u121 Z1277 121),Z5640,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2463,Z7420,Z2463,Z2463⟩,Z3613⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5047,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u126 Z1541 126),(R Z5807 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2731,(R Z7749 u28 28),Z2731,Z2731⟩,Z3854⟩,⟨⟨Z777,Z5324,Z777,Z777⟩,⟨(R u102 Z1757 102),Z6743,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4447⟩⟩,⟨⟨⟨Z35,Z4841,Z35,Z35⟩,⟨Z1088,(R Z5488 u112 112),Z1088,Z1088⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7077,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3427⟩,⟨⟨(R u1 Z389 1),Z4961,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1340 u122 122),(R Z5677 u107 107),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 Z2548 121),Z7461,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3651⟩,⟨⟨(R Z621 u15 15),Z5210,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1614,Z5826,Z1614,Z1614⟩,(R u126 Z2807 126),Z3886⟩,⟨⟨(R u65 Z845 65),Z5361,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,(R Z6839 u28 28),Z1819,Z1819⟩,(R u57 Z3032 57),Z4643⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),(R Z5507 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z7164,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3489⟩,⟨⟨Z452,(R Z4995 u112 112),Z452,Z452⟩,⟨Z1391,Z5693,Z1391,Z1391⟩,⟨(R u52 Z2619 52),(R Z7578 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3754⟩,⟨⟨(R u46 Z667 46),(R Z5257 u127 127),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1659,(R (R Z5842 u112 112) u127 127),Z1659,Z1659⟩,Z2842,Z4115⟩,⟨⟨(R u84 Z894 84),(R Z5397 u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1857,Z6886,Z1857,Z1857⟩,Z3231,Z4703⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4896,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1207 u20 20),(R (R Z5624 u107 107) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7250 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3546⟩,⟨⟨Z493,Z5031,Z493,Z493⟩,⟨(R u84 Z1437 84),(R Z5790 u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u52 Z2667 52),Z7660,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3803⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5295 u112 112),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5860,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z2907,Z4267⟩,⟨⟨Z943,Z5413,Z943,Z943⟩,⟨(R u102 Z1960 102),Z6905,(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3325,Z4748⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4808,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5473 u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z2052 u38 38),Z6975,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3382⟩,⟨⟨(R u7 Z316 7),Z4944,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5645,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2509 57),Z7431,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3617⟩,⟨⟨(R u108 Z582 108),Z5051,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u126 Z1546 126),(R (R Z5813 u107 107) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7760 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3861⟩,⟨⟨(R Z781 u15 15),(R Z5345 u112 112),(R Z781 u15 15),(R Z781 u15 15)⟩,⟨Z1773,(R Z6783 u28 28),Z1773,Z1773⟩,(R u121 Z2961 121),Z4491⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4845,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5492 u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z7102,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3437⟩,⟨⟨(R u1 Z402 1),Z4979,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1362 u28 28),Z5681,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2560,(R Z7491 u28 28),Z2560,Z2560⟩,Z3666⟩,⟨⟨(R u93 Z631 93),Z5235,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5830,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u126 (R u102 Z2815 102) 126),(R Z4023 u112 112)⟩,⟨⟨(R u65 Z856 65),(R Z5384 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1825,(R Z6845 u28 28),Z1825,Z1825⟩,(R u121 Z3048 121),(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4882 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),Z5592,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2295,Z7191,Z2295,Z2295⟩,Z3501⟩,⟨⟨(R u106 Z473 106),Z4999,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u84 Z1422 84),(R Z5697 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2632,(R Z7590 u28 28),Z2632,Z2632⟩,Z3759⟩,⟨⟨Z680,(R Z5281 u107 107),Z680,Z680⟩,⟨(R u1 Z1677 1),(R (R Z5846 u112 112) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2852,Z4203⟩,⟨⟨(R u84 Z903 84),(R Z5401 u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1871,Z6890,Z1871,Z1871⟩,(R (R Z3235 u61 61) u64 64),(R Z4719 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4900 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1226 84),Z5628,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2402,(R Z7297 u28 28),Z2402,Z2402⟩,Z3564⟩,⟨⟨(R Z519 u15 15),(R Z5035 u127 127),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u93 Z1481 93),(R Z5794 u107 107),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u52 Z2672 52),(R Z7692 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3823⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5301,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u106 Z1740 106),Z5866,(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z2920,Z4303⟩,⟨⟨Z958,(R Z5417 u127 127),Z958,Z958⟩,⟨(R (R u102 Z1972 102) u110 110),Z6920,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,Z3335,Z4772⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4831 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1054 93),(R (R Z5480 u107 107) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z7002,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,Z3388⟩,⟨⟨(R u7 Z337 7),Z4948,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1316,Z5650,Z1316,Z1316⟩,⟨(R u57 Z2524 57),Z7441,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3633⟩,⟨⟨(R u108 Z587 108),(R Z5055 u127 127),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1562,(R Z5818 u112 112),Z1562,Z1562⟩,⟨Z2761,Z7798,Z2761,Z2761⟩,Z3868⟩,⟨⟨Z796,Z5349,Z796,Z796⟩,⟨Z1790,Z6794,Z1790,Z1790⟩,Z3018,(R Z4599 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4868 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1112,Z5496,Z1112,Z1112⟩,⟨Z2202,(R Z7129 u28 28),Z2202,Z2202⟩,Z3446⟩,⟨⟨(R u65 Z422 65),Z4985,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1366 u28 28),Z5685,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2596,(R Z7526 u28 28),Z2596,Z2596⟩,Z3692⟩,⟨⟨(R u93 Z644 93),Z5244,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1646,(R Z5834 u127 127),Z1646,Z1646⟩,Z2826,Z4071⟩,⟨⟨Z873,(R (R Z5389 u107 107) u127 127),Z873,Z873⟩,⟨(R u52 Z1834 52),Z6856,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4671 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4886 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),Z5596,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2321 u61 61),Z7204,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3519⟩,⟨⟨(R u106 Z479 106),(R (R Z5022 u107 107) u112 112),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1427,(R Z5701 u127 127),Z1427,Z1427⟩,⟨Z2656,(R Z7596 u28 28),Z2656,Z2656⟩,Z3764⟩,⟨⟨Z690,Z5286,Z690,Z690⟩,⟨(R u65 Z1695 65),(R Z5850 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2876 u87 87) u103 103) u127 127),Z4231⟩,⟨⟨Z915,Z5405,Z915,Z915⟩,⟨(R u102 Z1903 102),Z6894,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u126 Z3305 126),Z4735⟩⟩,⟨⟨⟨Z268,Z4924,Z268,Z268⟩,⟨(R u57 Z1244 57),(R Z5632 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2412,(R Z7357 u28 28),Z2412,Z2412⟩,Z3570⟩,⟨⟨Z546,(R Z5039 u112 112),Z546,Z546⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5798 u107 107) u112 112),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u52 Z2680 52),(R Z7733 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3827⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5311 u127 127),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u106 Z1746 106),(R Z5871 u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R Z2927 u116 116),(R Z4343 u112 112)⟩,⟨⟨(R u84 Z999 84),Z5437,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1981 7),Z6931,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3351,Z4784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4794,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1008 84),Z5446,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1992 7),Z6943,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3359⟩,⟨⟨(R u102 Z292 102),Z4932,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u121 Z1271 121),(R (R Z5637 u112 112) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R Z7413 u28 28),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,Z3608⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5044,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5804 u107 107),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u52 (R Z2691 u20 20) 52),(R Z7743 u28 28),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,Z3835⟩,⟨⟨Z774,Z5321,Z774,Z774⟩,⟨Z1754,Z6720,Z1754,Z1754⟩,(R u57 Z2945 57),(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4836,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,Z5485,Z1077,Z1077⟩,⟨(R u57 Z2100 57),Z7048,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3422⟩,⟨⟨(R u7 Z342 7),Z4958,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1337 u122 122),(R Z5674 u107 107),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2542 121),(R Z7448 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3645⟩,⟨⟨Z593,Z5200,Z593,Z593⟩,⟨(R u79 Z1585 79),Z5823,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u126 Z2800 126),Z7831,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3883⟩,⟨⟨(R u1 Z823 1),Z5358,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z6817,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,(R u57 Z3029 57),Z4627⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4875 u107 107) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1127,(R Z5502 u127 127),Z1127,Z1127⟩,⟨(R Z2213 u44 44),Z7147,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3470⟩,⟨⟨Z440,(R Z4990 u127 127),Z440,Z440⟩,⟨Z1388,(R Z5690 u112 112),Z1388,Z1388⟩,⟨(R Z2611 u122 122),Z7549,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3722⟩,⟨⟨Z657,Z5253,Z657,Z657⟩,⟨Z1656,(R Z5839 u112 112),Z1656,Z1656⟩,Z2836,Z4103⟩,⟨⟨(R Z888 u20 20),Z5394,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1851,Z6875,Z1851,Z1851⟩,(R u126 Z3203 126),(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4892,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1197,(R Z5620 u107 107),Z1197,Z1197⟩,⟨(R (R Z2345 u110 110) u125 125),Z7232,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3531⟩,⟨⟨(R u106 Z485 106),(R (R Z5028 u107 107) u127 127),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1433,(R Z5706 u127 127),Z1433,Z1433⟩,⟨(R Z2662 u116 116),(R Z7646 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3799⟩,⟨⟨(R Z702 u110 110),(R Z5292 u112 112),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1704 65),(R Z5856 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2888,(R Z4251 u127 127)⟩,⟨⟨(R Z940 u20 20),Z5410,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1953 102),Z6901,(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z3321,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4801,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5451,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1997 7),Z6971,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3376⟩,⟨⟨(R u7 Z305 7),Z4939,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5641,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u46 Z2469 46),(R Z7424 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3614⟩,⟨⟨Z574,Z5048,Z574,Z574⟩,⟨(R u126 Z1542 126),(R Z5808 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2735,(R Z7751 u28 28),Z2735,Z2735⟩,Z3858⟩,⟨⟨Z778,Z5340,Z778,Z778⟩,⟨(R u106 Z1758 106),(R Z6754 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u121 Z2955 121),Z4451⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4842 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5489 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7079,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3428⟩,⟨⟨(R u1 Z392 1),Z4963,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R Z5678 u107 107),Z1341,Z1341⟩,⟨(R u121 Z2550 121),Z7465,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3661⟩,⟨⟨(R (R Z625 u15 15) u29 29),Z5214,(R (R Z625 u15 15) u29 29),(R (R Z625 u15 15) u29 29)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5827 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u126 Z2809 126),Z4001⟩,⟨⟨(R u65 Z847 65),(R Z5362 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 Z1821 52),(R Z6840 u28 28),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u57 Z3033 57),(R Z4647 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R Z5589 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z7166,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3491⟩,⟨⟨(R Z462 u42 42),Z4996,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1392,Z5694,Z1392,Z1392⟩,⟨(R u52 Z2620 52),Z7587,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3756⟩,⟨⟨(R u46 Z670 46),(R Z5277 u107 107),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u1 Z1663 1),(R Z5843 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2843,(R Z4119 u127 127)⟩,⟨⟨Z897,(R Z5398 u112 112),Z897,Z897⟩,⟨(R u108 Z1859 108),Z6887,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R Z3232 u61 61) u64 64),(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4897 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1219 84),(R Z5625 u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7252 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3547⟩,⟨⟨Z503,Z5032,Z503,Z503⟩,⟨(R u84 Z1438 84),(R Z5791 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u52 Z2668 52),Z7667,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3805⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5296 u112 112),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R Z1735 u38 38),(R Z5861 u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2912,Z4283⟩,⟨⟨(R u84 Z945 84),(R Z5414 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1962 102),Z6906,(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z3326,Z4749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4826,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R (R Z5474 u107 107) u112 112),Z1023,Z1023⟩,⟨(R Z2053 u38 38),(R Z6982 u28 28),(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3384⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4945 u112 112),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5646 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2512 57),Z7436,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3619⟩,⟨⟨Z583,Z5052,Z583,Z583⟩,⟨Z1553,(R (R Z5815 u107 107) u127 127),Z1553,Z1553⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7762 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3863⟩,⟨⟨(R u79 Z785 79),Z5346,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1779,Z6785,Z1779,Z1779⟩,(R u121 Z2962 121),Z4495⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4846,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,(R (R Z5493 u112 112) u127 127),Z1103,Z1103⟩,⟨(R u108 (R u106 Z2166 106) 108),Z7113,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3441⟩,⟨⟨(R u65 Z415 65),(R Z4982 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),Z5682,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u52 Z2564 52),Z7505,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3689⟩,⟨⟨(R u93 Z635 93),Z5239,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5831 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u126 Z2816 126),Z4031⟩,⟨⟨Z859,(R Z5385 u107 107),Z859,Z859⟩,⟨(R u52 Z1828 52),(R Z6847 u28 28),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u121 Z3059 121),(R Z4659 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4883 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),Z5593,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2296 46),(R Z7192 u28 28),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3503⟩,⟨⟨(R u106 Z476 106),Z5000,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1423,Z5698,Z1423,Z1423⟩,⟨Z2651,(R Z7591 u28 28),Z2651,Z2651⟩,Z3760⟩,⟨⟨Z683,(R Z5282 u107 107),Z683,Z683⟩,⟨(R u65 Z1689 65),(R Z5847 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2872 u103 103) u127 127),Z4207⟩,⟨⟨(R u84 Z904 84),(R (R Z5402 u112 112) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1893 u38 38),(R Z6891 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R Z3237 u61 61),Z4723⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4901,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5629,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2404,(R Z7322 u28 28),Z2404,Z2404⟩,Z3566⟩,⟨⟨(R u79 Z520 79),(R Z5036 u112 112),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R u93 Z1487 93),(R (R Z5795 u107 107) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u52 Z2674 52),(R Z7696 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3824⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5305,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1741,(R Z5867 u127 127),Z1741,Z1741⟩,Z2924,Z4307⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5431,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6922 u28 28),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,Z3337,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4832,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1058 93),(R Z5481 u112 112),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2083,Z7016,Z2083,Z2083⟩,Z3390⟩,⟨⟨(R u7 Z338 7),Z4949,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1322,(R Z5651 u127 127),Z1322,Z1322⟩,⟨(R u57 Z2525 57),(R Z7444 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3635⟩,⟨⟨(R u108 Z588 108),(R Z5056 u127 127),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R Z1574 u15 15) u29 29),(R Z5819 u112 112),(R (R Z1574 u15 15) u29 29),(R (R Z1574 u15 15) u29 29)⟩,⟨Z2764,Z7818,Z2764,Z2764⟩,Z3875⟩,⟨⟨(R (R Z810 u72 72) u112 112),(R Z5354 u107 107),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨Z1794,Z6795,Z1794,Z1794⟩,(R u57 Z3019 57),(R Z4601 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4869 u107 107) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1116,Z5497,Z1116,Z1116⟩,⟨Z2204,(R Z7130 u28 28),Z2204,Z2204⟩,Z3447⟩,⟨⟨(R u65 Z424 65),Z4986,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,(R Z5686 u127 127),Z1370,Z1370⟩,⟨Z2605,(R Z7528 u28 28),Z2605,Z2605⟩,Z3696⟩,⟨⟨Z652,(R Z5249 u107 107),Z652,Z652⟩,⟨Z1652,Z5835,Z1652,Z1652⟩,Z2827,Z4075⟩,⟨⟨Z881,(R Z5390 u112 112),Z881,Z881⟩,⟨(R u52 Z1837 52),Z6858,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u108 Z3107 108),Z4675⟩⟩,⟨⟨⟨Z141,(R Z4887 u112 112),Z141,Z141⟩,⟨Z1182,(R Z5597 u127 127),Z1182,Z1182⟩,⟨Z2332,(R Z7205 u28 28),Z2332,Z2332⟩,Z3524⟩,⟨⟨Z480,(R Z5023 u107 107),Z480,Z480⟩,⟨(R u84 Z1428 84),Z5702,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2657,Z7598,Z2657,Z2657⟩,Z3776⟩,⟨⟨Z692,Z5288,Z692,Z692⟩,⟨(R u65 Z1698 65),(R (R Z5851 u112 112) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2877 u87 87) u103 103) u127 127),Z4235⟩,⟨⟨Z917,Z5406,Z917,Z917⟩,⟨(R u102 Z1905 102),Z6895,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R (R Z3315 u112 112) u127 127),Z4739⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4925,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u57 Z1245 57),(R Z5633 u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2413,(R Z7401 u28 28),Z2413,Z2413⟩,Z3572⟩,⟨⟨Z547,(R Z5040 u112 112),Z547,Z547⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5799 u107 107) u112 112),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u52 Z2683 52),(R Z7735 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3829⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5312 u127 127),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5872 u127 127),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R Z2929 u116 116),Z4347⟩,⟨⟨(R u84 Z1001 84),Z5438,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1984 7),Z6934,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3352,Z4786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4796,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1010 84),(R Z5447 u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1993 7),Z6952,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3372⟩,⟨⟨(R u102 Z293 102),Z4933,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5638,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u46 Z2456 46),Z7416,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3609⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5045,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5805 u107 107),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u52 (R Z2692 u20 20) 52),(R Z7745 u28 28),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,Z3837⟩,⟨⟨Z775,Z5322,Z775,Z775⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z6738 u28 28),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R u57 Z2946 57),Z4439⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4837 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,Z5486,Z1079,Z1079⟩,⟨(R Z2105 u42 42),Z7063,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3424⟩,⟨⟨(R u7 Z343 7),(R Z4959 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1338 u122 122),(R Z5675 u107 107),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2544 121),(R Z7450 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3647⟩,⟨⟨Z599,(R Z5201 u112 112),Z599,Z599⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5824,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u126 Z2803 126),Z7834,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3884⟩,⟨⟨(R u65 Z840 65),Z5359,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6818,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u57 Z3030 57),Z4631⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4876 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,Z5503,Z1128,Z1128⟩,⟨(R Z2214 u44 44),Z7153,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3471⟩,⟨⟨Z443,(R Z4993 u107 107),Z443,Z443⟩,⟨Z1389,(R Z5691 u112 112),Z1389,Z1389⟩,⟨(R (R Z2612 u116 116) u122 122),Z7558,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3735⟩,⟨⟨Z663,Z5255,Z663,Z663⟩,⟨Z1657,(R Z5840 u112 112),Z1657,Z1657⟩,Z2839,Z4107⟩,⟨⟨(R u84 Z891 84),Z5395,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u108 Z1853 108),Z6884,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u126 Z3208 126),Z4695⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4893 u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1203 u20 20),(R Z5621 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7248 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3534⟩,⟨⟨(R u106 Z486 106),(R Z5029 u112 112),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u84 Z1434 84),(R Z5707 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2663 u116 116),(R Z7647 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3800⟩,⟨⟨(R Z703 u110 110),(R Z5293 u112 112),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1706,Z5857,Z1706,Z1706⟩,(R u52 Z2897 52),Z4263⟩,⟨⟨(R Z941 u20 20),(R Z5411 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1954 102),Z6902,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3322,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4805,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5452,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2030,(R Z6972 u28 28),Z2030,Z2030⟩,Z3378⟩,⟨⟨(R u7 Z306 7),Z4940,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5642 u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7427,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3615⟩,⟨⟨(R u108 Z579 108),Z5049,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u126 Z1544 126),(R (R Z5810 u107 107) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7753 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3859⟩,⟨⟨(R Z779 u15 15),(R Z5343 u107 107),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1765,Z6757,Z1765,Z1765⟩,(R u121 Z2956 121),(R Z4477 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4843,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5490 u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),Z7090,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3430⟩,⟨⟨(R u1 Z396 1),Z4964,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1353,(R (R Z5679 u107 107) u127 127),Z1353,Z1353⟩,⟨(R u121 Z2551 121),Z7469,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3663⟩,⟨⟨(R u79 Z626 79),(R Z5215 u112 112),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5828,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u126 (R u102 Z2812 102) 126),Z4003⟩,⟨⟨(R u65 Z849 65),(R Z5382 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R Z6841 u28 28),Z1822,Z1822⟩,(R u57 Z3034 57),(R Z4649 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),Z5590,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2288 108),Z7188,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3498⟩,⟨⟨Z467,Z4997,Z467,Z467⟩,⟨Z1393,Z5695,Z1393,Z1393⟩,⟨(R u52 Z2623 52),(R Z7588 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3757⟩,⟨⟨(R Z673 u30 30),(R (R Z5278 u107 107) u112 112),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u1 Z1666 1),(R Z5844 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2848,Z4191⟩,⟨⟨(R u84 Z901 84),(R Z5399 u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u108 Z1862 108),Z6888,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R Z3233 u61 61) u64 64),Z4711⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4898,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u84 Z1221 84),Z5626,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z7254 u28 28),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3550⟩,⟨⟨(R Z514 u15 15),Z5033,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u84 Z1440 84),(R Z5792 u107 107),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u52 Z2669 52),Z7673,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3806⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5297 u112 112) u127 127),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5862 u127 127),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,Z2913,Z4291⟩,⟨⟨(R u84 Z947 84),Z5415,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u102 Z1963 102),(R Z6907 u28 28),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3327,(R Z4750 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4829 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1044 u29 29),(R Z5475 u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2055,Z6985,Z2055,Z2055⟩,Z3385⟩,⟨⟨(R u7 Z335 7),Z4946,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5647,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2516 57),Z7437,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3620⟩,⟨⟨(R u108 Z585 108),(R Z5053 u127 127),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1558,(R (R Z5816 u107 107) u127 127),Z1558,Z1558⟩,⟨Z2755,(R Z7767 u28 28),Z2755,Z2755⟩,Z3864⟩,⟨⟨(R u79 Z787 79),Z5347,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1787,Z6786,Z1787,Z1787⟩,(R u121 Z2963 121),(R Z4591 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4847,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,Z5494,Z1105,Z1105⟩,⟨(R u108 (R u106 Z2177 106) 108),Z7123,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3443⟩,⟨⟨(R u65 Z418 65),Z4983,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),Z5683,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u52 Z2576 52),Z7515,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3690⟩,⟨⟨(R u93 (R u79 Z637 79) 93),(R Z5240 u112 112),(R u93 (R u79 Z637 79) 93),(R u93 (R u79 Z637 79) 93)⟩,⟨Z1634,Z5832,Z1634,Z1634⟩,(R u126 (R u102 Z2818 102) 126),Z4055⟩,⟨⟨Z864,(R Z5386 u107 107),Z864,Z864⟩,⟨(R u52 Z1830 52),Z6848,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R (R Z3069 u107 107) u127 127),(R Z4663 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4884 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),Z5594,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2300 46),Z7197,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3505⟩,⟨⟨Z477,(R Z5001 u127 127),Z477,Z477⟩,⟨(R u84 Z1425 84),Z5699,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2652,(R Z7592 u28 28),Z2652,Z2652⟩,Z3762⟩,⟨⟨Z686,(R (R Z5284 u107 107) u127 127),Z686,Z686⟩,⟨(R u65 Z1692 65),(R Z5848 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2874 u87 87) u103 103),Z4223⟩,⟨⟨(R u84 Z905 84),Z5403,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1894 u38 38),Z6892,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u126 Z3301 126),(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4902 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,Z5630,Z1235,Z1235⟩,⟨Z2406,Z7337,Z2406,Z2406⟩,Z3568⟩,⟨⟨Z522,(R Z5037 u112 112),Z522,Z522⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5796 u107 107) u112 112),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u52 Z2677 52),Z7705,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3825⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5309 u127 127),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5868 u127 127),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,(R Z2925 u116 116),Z4319⟩,⟨⟨(R u84 Z997 84),Z5435,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6925,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z3339,(R Z4777 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1067 93),Z5482,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u57 Z2095 57),Z7017,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3413⟩,⟨⟨(R u7 Z339 7),Z4950,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1325,(R Z5652 u127 127),Z1325,Z1325⟩,⟨(R u121 Z2535 121),(R Z7445 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3641⟩,⟨⟨(R u108 Z590 108),Z5193,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R Z1579 u15 15) u29 29),(R Z5820 u112 112),(R (R Z1579 u15 15) u29 29),(R (R Z1579 u15 15) u29 29)⟩,⟨(R Z2766 u125 125),Z7820,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3880⟩,⟨⟨Z811,Z5355,Z811,Z811⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z6803,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,(R u57 Z3020 57),(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4870 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1118,(R Z5498 u127 127),Z1118,Z1118⟩,⟨Z2207,(R Z7132 u28 28),Z2207,Z2207⟩,Z3452⟩,⟨⟨(R u65 Z427 65),Z4987,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,(R Z5687 u112 112),Z1375,Z1375⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7530 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3706⟩,⟨⟨Z653,Z5250,Z653,Z653⟩,⟨Z1653,(R Z5836 u127 127),Z1653,Z1653⟩,Z2830,Z4091⟩,⟨⟨Z882,Z5391,Z882,Z882⟩,⟨Z1845,Z6864,Z1845,Z1845⟩,(R u108 Z3116 108),Z4679⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4888 u112 112) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1184,(R Z5617 u107 107),Z1184,Z1184⟩,⟨Z2336,(R Z7217 u28 28),Z2336,Z2336⟩,Z3527⟩,⟨⟨(R u106 Z481 106),(R Z5024 u107 107),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u84 Z1429 84),Z5703,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2658,Z7615,Z2658,Z2658⟩,Z3778⟩,⟨⟨Z695,Z5289,Z695,Z695⟩,⟨(R u65 Z1700 65),(R (R Z5852 u112 112) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2878,Z4239⟩,⟨⟨Z932,(R Z5407 u127 127),Z932,Z932⟩,⟨Z1914,Z6896,Z1914,Z1914⟩,Z3317,(R Z4742 u107 107)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4929,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u121 Z1265 121),(R Z5634 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2415,Z7404,Z2415,Z2415⟩,Z3574⟩,⟨⟨Z548,(R (R Z5041 u112 112) u127 127),Z548,Z548⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5800 u107 107) u112 112),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u52 (R Z2688 u20 20) 52),(R Z7736 u28 28),(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩,Z3830⟩,⟨⟨Z758,Z5315,Z758,Z758⟩,⟨(R u102 Z1750 102),Z6713,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R Z2930 u116 116),Z4355⟩,⟨⟨(R u84 Z1002 84),Z5440,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1986 7),(R Z6936 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3353,Z4787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4797,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1013 84),Z5448,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1995 7),(R Z6961 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3373⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4934,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1276 121),Z5639,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2458 46),Z7418,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3611⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5046 u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u126 Z1539 126),(R (R Z5806 u107 107) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2719,(R Z7747 u28 28),Z2719,Z2719⟩,Z3841⟩,⟨⟨Z776,Z5323,Z776,Z776⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6741,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u57 Z2947 57),(R Z4443 u112 112)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4840 u107 107),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1082,(R Z5487 u127 127),Z1082,Z1082⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7072 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3425⟩,⟨⟨(R u7 Z344 7),Z4960,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1339 u122 122),(R Z5676 u107 107),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2547 121),(R Z7452 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3649⟩,⟨⟨(R (R Z620 u15 15) u29 29),(R Z5207 u127 127),(R (R Z620 u15 15) u29 29),(R (R Z620 u15 15) u29 29)⟩,⟨Z1606,Z5825,Z1606,Z1606⟩,(R u126 (R u102 Z2806 102) 126),Z3885⟩,⟨⟨(R u65 Z843 65),Z5360,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z6823,Z1818,Z1818⟩,(R u57 Z3031 57),Z4639⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4877,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),Z5506,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z7158,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3472⟩,⟨⟨Z446,Z4994,Z446,Z446⟩,⟨Z1390,(R (R Z5692 u112 112) u127 127),Z1390,Z1390⟩,⟨Z2613,(R Z7568 u28 28),Z2613,Z2613⟩,Z3746⟩,⟨⟨(R u46 Z665 46),Z5256,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1658,(R Z5841 u112 112),Z1658,Z1658⟩,Z2840,Z4111⟩,⟨⟨(R u84 Z892 84),(R Z5396 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u108 Z1855 108),Z6885,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z4699⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4895,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1205 u20 20),(R Z5622 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7249 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3545⟩,⟨⟨Z487,Z5030,Z487,Z487⟩,⟨(R u84 Z1435 84),(R (R Z5789 u107 107) u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2664 u116 116),(R Z7649 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3801⟩,⟨⟨(R Z704 u110 110),(R Z5294 u112 112),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1712,Z5858,Z1712,Z1712⟩,(R (R Z2902 u54 54) u64 64),Z4265⟩,⟨⟨(R Z942 u20 20),Z5412,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1957 102),Z6903,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3323,Z4747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4807,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5453 u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2047,Z6973,Z2047,Z2047⟩,Z3380⟩,⟨⟨(R u7 Z312 7),(R Z4943 u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1288,Z5644,Z1288,Z1288⟩,⟨Z2507,Z7428,Z2507,Z2507⟩,Z3616⟩,⟨⟨(R u108 Z581 108),(R Z5050 u127 127),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u126 Z1545 126),(R Z5811 u107 107),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7754 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3860⟩,⟨⟨(R Z780 u15 15),Z5344,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1770,Z6759,Z1770,Z1770⟩,(R u121 Z2957 121),(R Z4479 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4844,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5491 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),(R Z7097 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3433⟩,⟨⟨(R u1 Z398 1),(R Z4965 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R Z5680 u112 112),Z1358,Z1358⟩,⟨Z2556,Z7471,Z2556,Z2556⟩,Z3665⟩,⟨⟨(R u93 (R u79 Z628 79) 93),Z5219,(R u93 (R u79 Z628 79) 93),(R u93 (R u79 Z628 79) 93)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5829,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u126 Z2813 126),Z4019⟩,⟨⟨(R u65 Z854 65),(R (R Z5383 u107 107) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1824 52),(R Z6843 u28 28),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u121 Z3046 121),(R Z4651 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R Z5591 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u108 (R Z2293 u107 107) 108) u112 112),Z7190,(R (R u108 (R Z2293 u107 107) 108) u112 112),(R (R u108 (R Z2293 u107 107) 108) u112 112)⟩,Z3500⟩,⟨⟨(R u106 Z470 106),Z4998,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1421,Z5696,Z1421,Z1421⟩,⟨Z2626,(R Z7589 u28 28),Z2626,Z2626⟩,Z3758⟩,⟨⟨Z679,(R Z5280 u107 107),Z679,Z679⟩,⟨(R u1 Z1672 1),(R Z5845 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2850,Z4195⟩,⟨⟨(R u84 Z902 84),(R Z5400 u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1867 u116 116),Z6889,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R (R Z3234 u61 61) u64 64),Z4715⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4899,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1223,Z5627,Z1223,Z1223⟩,⟨Z2401,Z7291,Z2401,Z2401⟩,Z3563⟩,⟨⟨(R Z515 u15 15),Z5034,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1443,(R Z5793 u107 107),Z1443,Z1443⟩,⟨(R u52 Z2671 52),(R Z7691 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3809⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5300,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u102 Z1739 102),Z5864,(R u102 Z1739 102),(R u102 Z1739 102)⟩,Z2914,Z4295⟩,⟨⟨(R u84 Z952 84),(R Z5416 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6919,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,Z3333,Z4771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4830,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1046,(R Z5476 u107 107),Z1046,Z1046⟩,⟨(R u102 Z2068 102),(R Z6996 u28 28),(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3386⟩,⟨⟨(R u7 Z336 7),Z4947,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5649 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2518 57),Z7439,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3632⟩,⟨⟨Z586,Z5054,Z586,Z586⟩,⟨Z1560,(R Z5817 u112 112),Z1560,Z1560⟩,⟨Z2757,Z7769,Z2757,Z2757⟩,Z3866⟩,⟨⟨(R u79 Z790 79),Z5348,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1788,Z6788,Z1788,Z1788⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4595 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4848 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,Z5495,Z1108,Z1108⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7128 u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3445⟩,⟨⟨(R u65 Z421 65),(R Z4984 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),Z5684,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7522 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3691⟩,⟨⟨(R u93 (R u79 Z641 79) 93),Z5241,(R u93 (R u79 Z641 79) 93),(R u93 (R u79 Z641 79) 93)⟩,⟨Z1642,Z5833,Z1642,Z1642⟩,Z2825,Z4059⟩,⟨⟨Z869,(R Z5387 u107 107),Z869,Z869⟩,⟨Z1831,Z6849,Z1831,Z1831⟩,Z3071,(R Z4667 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4885 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),Z5595,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2310,Z7203,Z2310,Z2310⟩,Z3506⟩,⟨⟨Z478,(R Z5021 u107 107),Z478,Z478⟩,⟨Z1426,Z5700,Z1426,Z1426⟩,⟨Z2655,(R Z7594 u28 28),Z2655,Z2655⟩,Z3763⟩,⟨⟨Z689,(R Z5285 u112 112),Z689,Z689⟩,⟨(R u65 Z1694 65),(R (R Z5849 u112 112) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2875 u87 87) u103 103) u127 127),(R Z4227 u112 112)⟩,⟨⟨(R u84 Z906 84),Z5404,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1902 102),Z6893,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u126 Z3303 126),Z4734⟩⟩,⟨⟨⟨Z247,(R Z4903 u127 127),Z247,Z247⟩,⟨(R u57 Z1239 57),(R Z5631 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2407,(R Z7356 u28 28),Z2407,Z2407⟩,Z3569⟩,⟨⟨(R (R Z543 u67 67) u107 107),(R Z5038 u112 112),(R (R Z543 u67 67) u107 107),(R (R Z543 u67 67) u107 107)⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R Z5797 u107 107) u112 112),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u52 Z2678 52),Z7717,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3826⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5310,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u102 Z1744 102),Z5869,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R Z2926 u116 116),Z4339⟩,⟨⟨(R u84 Z998 84),(R Z5436 u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6926,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,Z3341,Z4781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4834,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5483,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u57 Z2097 57),Z7021,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3415⟩,⟨⟨(R u7 Z340 7),(R Z4951 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1328,(R Z5672 u107 107),Z1328,Z1328⟩,⟨(R u121 Z2538 121),(R Z7446 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3642⟩,⟨⟨(R u108 Z591 108),Z5195,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u93 Z1580 93),(R Z5821 u112 112),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2767 u125 125),Z7824,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3881⟩,⟨⟨(R u1 Z814 1),(R Z5356 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6808 u28 28),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u57 Z3021 57),(R Z4623 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4871 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1124,Z5500,Z1124,Z1124⟩,⟨(R Z2210 u44 44),(R Z7134 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3454⟩,⟨⟨(R u65 Z428 65),Z4988,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1376,(R Z5688 u112 112),Z1376,Z1376⟩,⟨(R (R Z2608 u116 116) u122 122),Z7539,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3716⟩,⟨⟨Z654,(R Z5251 u112 112),Z654,Z654⟩,⟨Z1654,(R Z5837 u127 127),Z1654,Z1654⟩,Z2832,(R Z4095 u112 112)⟩,⟨⟨Z884,Z5392,Z884,Z884⟩,⟨(R u108 Z1846 108),Z6866,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R (R Z3119 u116 116) u122 122),Z4683⟩⟩,⟨⟨⟨Z163,Z4889,Z163,Z163⟩,⟨Z1191,(R (R Z5618 u107 107) u112 112),Z1191,Z1191⟩,⟨(R (R Z2342 u110 110) u125 125),Z7220,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3528⟩,⟨⟨(R u106 Z482 106),(R Z5025 u107 107),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u84 Z1431 84),(R Z5704 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2660 u116 116),Z7631,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3793⟩,⟨⟨(R Z700 u110 110),Z5290,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1701 65),Z5854,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u52 Z2884 52),Z4243⟩,⟨⟨Z935,Z5408,Z935,Z935⟩,⟨(R (R Z1923 u69 69) u103 103),Z6898,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,Z3318,Z4743⟩⟩,⟨⟨⟨Z290,(R Z4930 u112 112),Z290,Z290⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5635 u112 112),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2418,Z7406,Z2418,Z2418⟩,Z3575⟩,⟨⟨Z551,Z5042,Z551,Z551⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R (R Z5801 u107 107) u112 112) u127 127),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z7738 u28 28),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3832⟩,⟨⟨Z770,Z5319,Z770,Z770⟩,⟨(R u106 Z1752 106),Z6717,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u57 Z2939 57),Z4359⟩,⟨⟨(R u84 Z1004 84),(R Z5442 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1987 7),Z6939,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3355,(R Z4792 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27427 ok27427)
