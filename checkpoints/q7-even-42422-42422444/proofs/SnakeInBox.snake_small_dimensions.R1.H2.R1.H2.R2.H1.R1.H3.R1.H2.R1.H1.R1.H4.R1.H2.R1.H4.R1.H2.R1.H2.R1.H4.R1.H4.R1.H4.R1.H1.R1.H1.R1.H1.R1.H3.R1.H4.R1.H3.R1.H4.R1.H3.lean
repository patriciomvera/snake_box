import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s37165 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 8191246163922941165590) (lf 90117)) (node (lf 15100813457) (lf 1144050653250650123) (lf 15100813457) (lf 15100813457)) (node (lf 125908377182341) (lf 8486466138791496826924) (lf 125908377182341) (lf 125908377182341)) (node (lf 16644964580) (lf 8855401042256591503444) (lf 16644964580) (lf 16644964580))) (node (node (lf 79174032212100) (lf 1026906486007955484) (lf 79174032212100) (lf 79174032212100)) (node (lf 129204361732267) (lf 954848888547246108) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714439) (lf 1035944469373550644) (lf 16040714439) (lf 16040714439)) (node (lf 202317723713584) (lf 9150621013826612281444) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1204243) (lf 116553870114827) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 105557411659816) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120967253) (lf 8486457137089800208438) (lf 8120967253) (lf 8120967253)) (node (lf 1720444884563509310) (lf 1103486374122078256) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10537361555) (lf 963886877550231636) (lf 10537361555) (lf 10537361555)) (node (lf 434221) (lf 1080990361923141672) (lf 434221) (lf 434221)) (node (lf 9371954918370892693662) (lf 8412697187890150195264) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3309863) (lf 6051198665889813790732) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597573) (lf 3506539) (lf 828755800930730020) (lf 1597573)) (node (lf 12013887651) (lf 7084324429206577840156) (lf 12013887651) (lf 12013887651)) (node (lf 4899528773) (lf 9371954890327439704108) (lf 4899528773) (lf 4899528773)) (node (lf 1071986469458690218) (lf 9150639019429028773972) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 95118293082253) (lf 9060122664) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068262641749675245580) (lf 9150539909450900865052) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107586579) (lf 1053962166686400564) (lf 6107586579) (lf 6107586579)) (node (lf 2023669) (lf 1103492968507588616) (lf 2023669) (lf 2023669))) (node (node (lf 10182836931262867980292) (lf 136348502523956) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282388627) (lf 1035927976698888232) (lf 12282388627) (lf 12282388627)) (node (lf 121510733373595) (lf 8634058111277509328950) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260675) (lf 6493884492663606050824) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230797) (lf 981902375839809622) (lf 121506572230797) (lf 121506572230797)) (node (lf 140200686117023) (lf 1080958476085526572) (lf 140200686117023) (lf 140200686117023)) (node (lf 15772475619) (lf 9371981922920320254016) (lf 15772475619) (lf 15772475619)) (node (lf 3244337) (lf 7305604284502109274124) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630585349) (lf 3375481) (lf 891813892429758502) (lf 4630585349)) (node (lf 125905692565637) (lf 963856087936040988) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663173) (lf 981884780365135924) (lf 1663173) (lf 1663173)) (node (lf 69826572574827) (lf 8634112172065223917654) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187979) (lf 94561490010123) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 8412724189696705167388) (lf 4228259887) (lf 4228259887)) (node (lf 121510330671253) (lf 1080990361923141684) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147495) (lf 134702523645972) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777044239291965446) (lf 1053942375476805643) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717107859607) (lf 117653516124200) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810645) (lf 9371981917422762115126) (lf 1810645) (lf 1810645)) (node (lf 3260685) (lf 7305604282303086018568) (lf 3260685) (lf 3260685))) (node (node (lf 4228112407) (lf 1026940568519524363) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 7822284272944942678060) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369543845) (lf 1035945568885194824) (lf 15369543845) (lf 15369543845)) (node (lf 3178821) (lf 7305586274501646270484) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 126452897726475) (lf 882809992917844030) (lf 13221798021)) (node (lf 1035923583015338118) (lf 8486322014807327686684) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062970471896088716) (lf 1116998268757737524) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 140203773485287) (lf 8855491117547673960538) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1140957193) (lf 1035922479140667403) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 9372062967922403770396) (lf 16040452263) (lf 16040452263)) (node (lf 122609976533143) (lf 8633941017687197483062) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781975) (lf 1103472079396962336) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805747849) (lf 1053947873035026443) (lf 10805747849) (lf 10805747849)) (node (lf 136902151184567) (lf 1035945568885194792) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025162959) (lf 8265096213702441074752) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293463) (lf 828759097586614280) (lf 3293463) (lf 3293463))) (node (node (lf 53330676293661) (lf 1144037459715145824) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 1053936877918814252) (lf 15235342531) (lf 15235342531)) (node (lf 15503777959) (lf 1080989262411497544) (lf 15503777959) (lf 15503777959)) (node (lf 3375445) (lf 1071957876316946452) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155655) (lf 3457381) (lf 7305649328194964455450) (lf 155655)) (node (lf 1335331) (lf 864776894657396764) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 9371909854331165917228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630363545429098538) (lf 9371927890719907987540) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 352267) (lf 1053928081825431563) (lf 352267) (lf 352267)) (node (lf 11745452195) (lf 1026906483658915868) (lf 11745452195) (lf 11745452195)) (node (lf 16175079631) (lf 1144030862041055284) (lf 16175079631) (lf 16175079631)) (node (lf 16175194289) (lf 9372063008604333998182) (lf 16175194289) (lf 16175194289))) (node (node (lf 10134659219) (lf 119852807651339) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833297) (lf 119852807651368) (lf 132503030833297) (lf 132503030833297)) (node (lf 1549304248956272712) (lf 9371900852629469298742) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 140204310257855) (lf 134702926594110) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14698111123) (lf 1026937272333533268) (lf 14698111123) (lf 14698111123)) (node (lf 69823350956087) (lf 1117024657037197352) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321437) (lf 9150566950839874437184) (lf 15101321437) (lf 15101321437)) (node (lf 3457321) (lf 828743704692031500) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597575) (lf 3375473) (lf 7453277329477995986980) (lf 1597575)) (node (lf 29139809902627) (lf 8043555121041219354652) (lf 29139809902627) (lf 29139809902627)) (node (lf 1663051) (lf 8855473077860397006892) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 8412697199984778100822) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537246853) (lf 105557411561483) (lf 10537246853) (lf 10537246853)) (node (lf 95119232770189) (lf 8412679153700431380508) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 1026943867054456884) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 1103464381473275916) (lf 2023651) (lf 2023651))) (node (node (lf 10537312403) (lf 139646432870411) (lf 10537312403) (lf 10537312403)) (node (lf 3557072917) (lf 105557948629032) (lf 3557072917) (lf 3557072917)) (node (lf 999920078253867210) (lf 8486511180285328752694) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3449251) (lf 5903624711100845686792) (lf 3449251) (lf 3449251))) (node (node (lf 990879889489084564) (lf 1026938369496236043) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 17114325167) (lf 819749695013699628) (lf 17114325167) (lf 17114325167)) (node (lf 15772442787) (lf 9372062987713613070400) (lf 15772442787) (lf 15772442787)) (node (lf 3473717) (lf 7305631306099873546252) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483200005) (lf 3473785) (lf 7305793449980110340134) (lf 2483200005)) (node (lf 125355399856260) (lf 1035913683047710748) (lf 125355399856260) (lf 125355399856260)) (node (lf 14832722117) (lf 1080963973643681844) (lf 14832722117) (lf 14832722117)) (node (lf 61030076833839) (lf 9372026971011221946454) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695889) (lf 94562832187399) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 9150593952646429409308) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 1117021358502264884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800663) (lf 1103503964429336596) (lf 8523800663) (lf 8523800663))) (node (node (lf 12282224791) (lf 105562176553024) (lf 12282224791) (lf 12282224791)) (node (lf 100617327796375) (lf 131948912115752) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034775) (lf 9372026953419035902006) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 6125057697579801018376) (lf 3260687) (lf 3260687))) (node (node (lf 10805829783) (lf 1117012562409111563) (lf 10805829783) (lf 10805829783)) (node (lf 106115624206496) (lf 8412580083304722071596) (lf 106115624206496) (lf 106115624206496)) (node (lf 13208400242012121219142) (lf 1144031961552699464) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342661) (lf 828750302298767380) (lf 3342661) (lf 3342661)))) (node (node (node (lf 319495) (lf 85771235524636) (lf 999906881764573252) (lf 319495)) (node (lf 26940786663461) (lf 9371765730346996776988) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 119852807815220) (lf 7449731147) (lf 7449731147)) (node (lf 140203773485231) (lf 8486529217773582450784) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3288473609) (lf 1116987273641295883) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622121) (lf 94562832187432) (lf 35737416622121) (lf 35737416622121)) (node (lf 999917328870719638) (lf 963870381587365942) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2039929) (lf 1103489671583268896) (lf 2039929) (lf 2039929))) (node (node (lf 828750302433935496) (lf 116557292929096) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12819259563) (lf 1035947767908483112) (lf 12819259563) (lf 12819259563)) (node (lf 140202833862815) (lf 8855392024062220468288) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244315) (lf 882806691161735176) (lf 3244315) (lf 3244315))) (node (node (lf 10805829789) (lf 1117018059967332363) (lf 10805829789) (lf 10805829789)) (node (lf 1613893) (lf 7896161321232462676012) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 1080990361923141704) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178841) (lf 6493992586751244533782) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286739) (lf 3408231) (lf 7305658338692754096160) (lf 286739)) (node (lf 3422904355) (lf 981870486713860124) (lf 3422904355) (lf 3422904355)) (node (lf 98531217821735768159698950) (lf 8855419034664868462636) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407546245347) (lf 8855446078252865290324) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1400971) (lf 1116978478555529244) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 1116978477548503068) (lf 1417261) (lf 1417261)) (node (lf 16175079569) (lf 1035945568885194804) (lf 16175079569) (lf 16175079569)) (node (lf 16175177905) (lf 1103469878763061256) (lf 16175177905) (lf 16175177905))) (node (node (lf 10403111059) (lf 125351036878859) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026328720) (lf 131948911951912) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 50033349713947) (lf 8486466144289054965814) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204243140798) (lf 1103490773510832196) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 18143888236557) (lf 1053958868151468043) (lf 18143888236557) (lf 18143888236557)) (node (lf 96114251527134608588390430) (lf 94562832252972) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1859683) (lf 9150593972437638709312) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 7453151215494289850380) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335443) (lf 3482023) (lf 1071957877390688292) (lf 1335443)) (node (lf 29140078370853) (lf 8633850931400998748188) (lf 29140078370853) (lf 29140078370853)) (node (lf 14698537163) (lf 9371999926323713490988) (lf 14698537163) (lf 14698537163)) (node (lf 16175177957) (lf 8412724221582542372950) (lf 16175177957) (lf 16175177957))) (node (node (lf 139275) (lf 116557292929064) (lf 139275) (lf 139275)) (node (lf 792728653582860428) (lf 9150548916650155622428) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 1117015860944044084) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 1103473177566429196) (lf 1859763) (lf 1859763))) (node (node (lf 14295474325) (lf 954863185621057590) (lf 14295474325) (lf 14295474325)) (node (lf 34638307581975) (lf 1008911876090232872) (lf 34638307581975) (lf 34638307581975)) (node (lf 999919527894007962) (lf 9371954895824997842998) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211529) (lf 8191020976244990836744) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 1080981567373705302) (lf 1302559) (lf 1302559)) (node (lf 9371810785588483047582) (lf 8264961094718503436332) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 195719848542244) (lf 1035944469373550664) (lf 195719848542244) (lf 195719848542244)) (node (lf 3473719) (lf 7305658327697637818380) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 7305793452179133595690) (lf 10000343173)) (node (lf 56628540153895) (lf 1144000075715215388) (lf 56628540153895) (lf 56628540153895)) (node (lf 15906463885) (lf 954868679756480564) (lf 15906463885) (lf 15906463885)) (node (lf 110621361574202983892762670) (lf 9371954915616207143002) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1302663) (lf 954857688062918700) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 8855464061865049227292) (lf 11879702699) (lf 11879702699)) (node (lf 6376054807) (lf 1144050653250650164) (lf 6376054807) (lf 6376054807)) (node (lf 7986667575) (lf 1103489670912180246) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 963875879145439243) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 1008922871206674472) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364451415) (lf 1008911876090298432) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195157) (lf 7231862342004387381256) (lf 3195157) (lf 3195157))) (node (node (lf 12819095707) (lf 1026943867054456843) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 9150449846254446313516) (lf 5033730115) (lf 5033730115)) (node (lf 16040911075) (lf 1117012562409111624) (lf 16040911075) (lf 16040911075)) (node (lf 3260743) (lf 8191093040436098662420) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 85770967253020) (lf 7305793463174249873470) (lf 1368199)) (node (lf 1333091880732508196) (lf 8043645193033766928412) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1695947) (lf 128649974579252) (lf 1695947) (lf 1695947)) (node (lf 9372026984762366017710) (lf 8634112177562782056544) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11879456909) (lf 100059182432267) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 1008900880973791272) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798001593970114710) (lf 1053942375476953142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007277) (lf 1103478676735262756) (lf 2007277) (lf 2007277))) (node (node (lf 101165808402568) (lf 125353386082376) (lf 101165808402568) (lf 101165808402568)) (node (lf 12752142506) (lf 1035951066443415592) (lf 12752142506) (lf 12752142506)) (node (lf 140202699612367) (lf 8265105220901695832128) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211553) (lf 7305766411889671651336) (lf 3211553) (lf 3211553))) (node (node (lf 15100813471) (lf 1117019159478976523) (lf 15100813471) (lf 15100813471)) (node (lf 11953940559313576148996) (lf 8486457131592242069548) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16711999717) (lf 1144042956669141064) (lf 16711999717) (lf 16711999717)) (node (lf 3391835) (lf 7305658333195195957270) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3359083) (lf 828753601907441700) (lf 1106053)) (node (lf 15235063971) (lf 1116978477548240924) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177349128326) (lf 8486511174787770613804) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411962027) (lf 9150611997831264501844) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 9887580933094851559428) (lf 1144000075715018763) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3020251173) (lf 8265096193911231774748) (lf 3020251173) (lf 3020251173)) (node (lf 6107603027) (lf 1144031961552699444) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 134702523547656) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 128649974415371) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 954863182198259752) (lf 1466419) (lf 1466419)) (node (lf 1558295504352788506) (lf 9371909859828724056118) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3187075) (lf 1103512765488545886) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397517) (lf 1117009265149542484) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114341567) (lf 1008900880973856812) (lf 17114341567) (lf 17114341567)) (node (lf 15504023779) (lf 9150611986836148224064) (lf 15504023779) (lf 15504023779)) (node (lf 3391789) (lf 6125012663782550487052) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1089541) (lf 3473779) (lf 828759099599880230) (lf 1089541)) (node (lf 55528894275589) (lf 819740897712701468) (lf 55528894275589) (lf 55528894275589)) (node (lf 15772377291) (lf 864791188308672564) (lf 15772377291) (lf 15772377291)) (node (lf 15906676909) (lf 9150593984532266614870) (lf 15906676909) (lf 15906676909))) (node (node (lf 385031) (lf 128649974317067) (lf 385031) (lf 385031)) (node (lf 1062946280693858444) (lf 8634058096983858167836) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5704933397) (lf 1080989262411497524) (lf 5704933397) (lf 5704933397)) (node (lf 2007269) (lf 1103489670241091596) (lf 2007269) (lf 2007269))) (node (node (lf 1237015) (lf 981884780365135883) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 1080969471201902632) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 9150611981338590085174) (lf 14832853149) (lf 14832853149)) (node (lf 3326217) (lf 6493929528659879837704) (lf 3326217) (lf 3326217))) (node (node (lf 6375612447) (lf 1117010364661170262) (lf 6375612447) (lf 6375612447)) (node (lf 4362477601) (lf 8855256905078282829868) (lf 4362477601) (lf 4362477601)) (node (lf 15369789637) (lf 1144030862041055304) (lf 15369789637) (lf 15369789637)) (node (lf 3277119) (lf 7305703363693911605260) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 7305766433879904206896) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 7896026204447548293148) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1810573) (lf 1026926274868150324) (lf 1810573) (lf 1810573)) (node (lf 132507192090799) (lf 9150612001129799385178) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695903) (lf 963864887586111532) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 9150638988642703196188) (lf 11745452199) (lf 11745452199)) (node (lf 122609976631495) (lf 8043645207327418089526) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130743) (lf 1103475377529241626) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416376981) (lf 1026926274868150283) (lf 12416376981) (lf 12416376981)) (node (lf 9076626847213796245654) (lf 1117009263874179112) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 105785658223678075989245982) (lf 1116998268757803072) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162391) (lf 7305658325498614562824) (lf 3162391) (lf 3162391))) (node (node (lf 14966841503) (lf 1053965465221333003) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 981879282807144492) (lf 14161584323) (lf 14161584323)) (node (lf 16040911047) (lf 1053965465221333064) (lf 16040911047) (lf 16040911047)) (node (lf 3195211) (lf 8781397857995132813332) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740061023700435124228) (lf 963856091224653852) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10994466657705893576714) (lf 8633941003393546321948) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198023) (lf 963886874261880884) (lf 13893198023) (lf 13893198023)) (node (lf 9372022478413690945710) (lf 9150639026026098540640) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1187977) (lf 105562444922932) (lf 1187977) (lf 1187977)) (node (lf 91882494582086001678942224) (lf 1080958476085461032) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6510272585) (lf 7896161326730020814902) (lf 6510272585) (lf 6510272585)) (node (lf 2089087) (lf 1103489671985922086) (lf 2089087) (lf 2089087))) (node (node (lf 85232590831888008332066826) (lf 136348502523976) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104465551409306) (lf 1080989262411497512) (lf 104465551409306) (lf 104465551409306)) (node (lf 9371954918371161194702) (lf 8855401031261475225664) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3162407) (lf 8191246156226359771144) (lf 3162407) (lf 3162407))) (node (node (lf 106113677893777) (lf 1117021359509012586) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182403) (lf 9371900847131911159852) (lf 125908377182403) (lf 125908377182403)) (node (lf 136355549855972) (lf 8265105231896812109908) (lf 136355549855972) (lf 136355549855972)) (node (lf 3162463) (lf 891813891356016662) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 155653) (lf 3375461) (lf 828750302701420570) (lf 155653)) (node (lf 15101075617) (lf 774704900767809564) (lf 15101075617) (lf 15101075617)) (node (lf 1026937276495052932) (lf 8634040091381441675308) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 9150548947436481200212) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 1026906483658555403) (lf 1138699) (lf 1138699)) (node (lf 11611234467) (lf 963856087936204828) (lf 11611234467) (lf 11611234467)) (node (lf 16040845519) (lf 1053958868151468084) (lf 16040845519) (lf 16040845519)) (node (lf 24696987696) (lf 9150639029324633423974) (lf 24696987696) (lf 24696987696))) (node (node (lf 1543675923) (lf 117656804573236) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607919) (lf 4832264232) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120868937) (lf 8634031089679745056822) (lf 8120868937) (lf 8120868937)) (node (lf 1720444884026638398) (lf 1103489672657010736) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14698127515) (lf 963886877818667092) (lf 14698127515) (lf 14698127515)) (node (lf 434205) (lf 1117019159478976552) (lf 434205) (lf 434205)) (node (lf 9371950412022486253726) (lf 8486484164185122619456) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326247) (lf 6124985642184786214924) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1138823) (lf 3539307) (lf 7305676355290286866468) (lf 1138823)) (node (lf 15235113123) (lf 774704902646890524) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 9150611975841031946284) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458493610) (lf 9150666041026793046100) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10537279629) (lf 3489988619) (lf 10537279629) (lf 10537279629)) (node (lf 97318390292645) (lf 9371900838335818137628) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 1080983764853276724) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 1103503963624030216) (lf 2007267) (lf 2007267))) (node (node (lf 10182981046450943836164) (lf 136347495333899) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466531) (lf 1053942375476805672) (lf 1466531) (lf 1466531)) (node (lf 122610245066907) (lf 9150566945342316298294) (lf 122610245066907) (lf 122610245066907)) (node (lf 3285391) (lf 7231754255613330292744) (lf 3285391) (lf 3285391))) (node (node (lf 88521223348365) (lf 1008923973335646294) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819292335) (lf 1116987273641361452) (lf 12819292335) (lf 12819292335)) (node (lf 15504007363) (lf 8855491103254022799424) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 8781343810401557757964) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409392645) (lf 3408249) (lf 909828290939273254) (lf 1409392645)) (node (lf 94569074278532) (lf 981870486713958428) (lf 94569074278532) (lf 94569074278532)) (node (lf 1810635) (lf 1008906378532012084) (lf 1810635) (lf 1810635)) (node (lf 69826572574823) (lf 8855473100950141190230) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1187975) (lf 94567328546860) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 8486511165991677591580) (lf 7449485359) (lf 7449485359)) (node (lf 1098999269653364932) (lf 1117019159478976564) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147479) (lf 1103486372243030036) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279781031942) (lf 1080963975456096310) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669479) (lf 123151745351720) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803997) (lf 8855491097756464660534) (lf 14832803997) (lf 14832803997)) (node (lf 3162383) (lf 6125039683181291503624) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 1026940571136852058) (lf 6375596055) (lf 6375596055)) (node (lf 869299194036617376) (lf 7896071249239915102252) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9003074083391570215076) (lf 1053959967663112264) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195205) (lf 828747003763834900) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 774704900767711243) (lf 891817192172601406) (lf 1105927)) (node (lf 1035927981061849222) (lf 8633895967397272535068) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 1144019866924613684) (lf 1695823) (lf 1695823)) (node (lf 131407411994831) (lf 9150666044325327929434) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 2214731789) (lf 1053936877918584843) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 94561490010152) (lf 16040583343) (lf 16040583343)) (node (lf 135804653068439) (lf 8855301946572114755638) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781943) (lf 1103473178908606496) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416458901) (lf 1080969471201902603) (lf 12416458901) (lf 12416458901)) (node (lf 16711622839) (lf 1053959967663112232) (lf 16711622839) (lf 16711622839)) (node (lf 140202833862871) (lf 8412670166292385923136) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326231) (lf 7231916385199915925512) (lf 3326231) (lf 3326231))) (node (node (lf 10625612834976808796176) (lf 1035953265466703883) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161633475) (lf 1080958476085690412) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 1117018059967332424) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391829) (lf 8191246162823429537812) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 155659) (lf 3506533) (lf 828753601236353050) (lf 155659)) (node (lf 2617548835) (lf 85766739132444) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 8265123224305089069100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545428901930) (lf 8412724220483030745172) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 614411) (lf 1080949681536499740) (lf 614411) (lf 614411)) (node (lf 15772016811) (lf 1035913683047874588) (lf 15772016811) (lf 15772016811)) (node (lf 1974497) (lf 981902372551442484) (lf 1974497) (lf 1974497)) (node (lf 16175194289) (lf 9150666053121420951658) (lf 16175194289) (lf 16175194289))) (node (node (lf 10403094675) (lf 119856096297012) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607889) (lf 123151745187880) (lf 132504104607889) (lf 132504104607889)) (node (lf 1794139) (lf 8043744286519220420662) (lf 1794139) (lf 1794139)) (node (lf 140203773386943) (lf 134703329247300) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8043492070650799079562) (lf 1026937269984591883) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216672799) (lf 1144046255204073512) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101321377) (lf 9371927879724791709760) (lf 15101321377) (lf 15101321377)) (node (lf 3522857) (lf 7010429357724455305228) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1204363) (lf 3408241) (lf 855785095276511268) (lf 1204363)) (node (lf 55528088969251) (lf 8264916049926136627228) (lf 55528088969251) (lf 55528088969251)) (node (lf 12175256455500754599946) (lf 9150620983040286703660) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726117) (lf 8486484176279750525014) (lf 15906726117) (lf 15906726117))) (node (node (lf 11610988677) (lf 105562444922920) (lf 11610988677) (lf 11610988677)) (node (lf 97318390243469) (lf 8486466129995403804700) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 1035951066443415604) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 1103466580496564236) (lf 2023635) (lf 2023635))) (node (node (lf 14295408787) (lf 864791193073483830) (lf 14295408787) (lf 14295408787)) (node (lf 1387137825643986964) (lf 954868679756480552) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999920078253867162) (lf 8634085132875273601078) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3482023) (lf 6124985639985762959368) (lf 3482023) (lf 3482023))) (node (node (lf 990879889489084556) (lf 1035945571099918422) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114325151) (lf 7822239236948668891180) (lf 17114325151) (lf 17114325151)) (node (lf 8634112179769926238370) (lf 963886874261880904) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522869) (lf 828752500785184780) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 8191246172719034187814) (lf 4630683653)) (node (lf 1026915284114751620) (lf 1053928081825628188) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15906463941) (lf 1116992771199516724) (lf 15906463941) (lf 15906463941)) (node (lf 69826438324303) (lf 8412724223781565628506) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302667) (lf 94567060275244) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 9371954881531346681884) (lf 4228243495) (lf 4228243495)) (node (lf 1098999269653250196) (lf 1144042956669141044) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8523800631) (lf 1103472078725873686) (lf 8523800631) (lf 8523800631))) (node (node (lf 14429708439) (lf 954868683179196480) (lf 14429708439) (lf 14429708439)) (node (lf 105015642742935) (lf 136347495497768) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701915) (lf 9372062982216054931510) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293455) (lf 6272631650169745866760) (lf 3293455) (lf 3293455))) (node (node (lf 12819112095) (lf 1144034161180262490) (lf 12819112095) (lf 12819112095)) (node (lf 106115221553312) (lf 8486367059599694495788) (lf 106115221553312) (lf 106115221553312)) (node (lf 13208400242012121219110) (lf 1008926169741606984) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162439) (lf 7231844334202947633172) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 819740903148535836) (lf 1071964475802632260) (lf 581639)) (node (lf 22542605918217) (lf 864776895194464284) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 123151745351732) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452495) (lf 8855464099248444571744) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3288604689) (lf 1116987274916986924) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688745) (lf 954857684640038952) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553951382) (lf 981884780365283382) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 25233924214) (lf 1103503965234642976) (lf 25233924214) (lf 25233924214))) (node (node (lf 87970997764232) (lf 117656804573256) (lf 87970997764232) (lf 87970997764232)) (node (lf 12819259547) (lf 1080983764853276712) (lf 12819259547) (lf 12819259547)) (node (lf 122610245099727) (lf 9150539929242110165056) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277083) (lf 891813890416492552) (lf 3277083) (lf 3277083))) (node (node (lf 106113677910173) (lf 1144039658134208523) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042021443) (lf 8043735273822407524396) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805189808295) (lf 1144040757645852744) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277145) (lf 7305649325995941199894) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548883) (lf 3424615) (lf 8781397864592202580000) (lf 548883)) (node (lf 11208532131) (lf 1008892084880736284) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 9150566939844758159404) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407546245323) (lf 9150593983432754987092) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1663115) (lf 1116978477548142603) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 1144000075715379228) (lf 26941055131685) (lf 26941055131685)) (node (lf 131956429406352) (lf 1053959967663112244) (lf 131956429406352) (lf 131956429406352)) (node (lf 1974449) (lf 1103472077786349576) (lf 1974449) (lf 1974449))) (node (node (lf 12013723795) (lf 126452897726516) (lf 12013723795) (lf 12013723795)) (node (lf 8855301943827497320592) (lf 136347495333928) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1558297154224275530) (lf 8634040096878999814198) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140203706269886) (lf 1103492972534120516) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 15944730714125) (lf 1080980467862077524) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575607) (lf 954857684640104492) (lf 12953575607) (lf 12953575607)) (node (lf 6913040483) (lf 9371954901322555981888) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 8191020978444014092300) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597587) (lf 3359091) (lf 7305766427282834440228) (lf 1597587)) (node (lf 55528357437477) (lf 8855211860285916020764) (lf 55528357437477) (lf 55528357437477)) (node (lf 15772278987) (lf 9150666019036560490540) (lf 15772278987) (lf 15772278987)) (node (lf 1974509) (lf 8486511197877514797142) (lf 1974509) (lf 1974509))) (node (node (lf 253969) (lf 116553870016523) (lf 253969) (lf 253969)) (node (lf 1062946280693907620) (lf 8265123215508996046876) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569875) (lf 1144037459110920244) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 1103478675124649996) (lf 1728691) (lf 1728691))) (node (node (lf 14295408773) (lf 963870384875814966) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503578662) (lf 1026926274868150312) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305051) (lf 8486529194683838267446) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 8781316786604770230280) (lf 3227913) (lf 3227913))) (node (node (lf 2214846491) (lf 1080981567642140758) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 8412535047308448284716) (lf 1581121) (lf 1581121)) (node (lf 1603336999258325028) (lf 1053958868151468104) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522871) (lf 7453232280287582666764) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 882806693846089776) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 7084369465202851627036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1810629) (lf 963875879145439284) (lf 1810629) (lf 1810629)) (node (lf 132507192090855) (lf 8486529214475047567450) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1433735) (lf 954857684640038923) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 9150611967044938924060) (lf 11879702695) (lf 11879702695)) (node (lf 5839052823) (lf 864791188845625398) (lf 5839052823) (lf 5839052823)) (node (lf 17114800375) (lf 1103490770423824406) (lf 17114800375) (lf 17114800375))) (node (node (lf 7896026205551422750854) (lf 981890277923356683) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 1026937269984591912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105784551419033653416149022) (lf 1026926274868215872) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227925) (lf 7305649318299359805448) (lf 3227925) (lf 3227925))) (node (node (lf 14966579355) (lf 1035951068658057312) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 9371810775139363586092) (lf 5033746499) (lf 5033746499)) (node (lf 15504007367) (lf 1144034160575987784) (lf 15504007367) (lf 15504007367)) (node (lf 3293511) (lf 828753600833699860) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1630343) (lf 85771235688476) (lf 7453376426261984362564) (lf 1630343)) (node (lf 1333088032240467976) (lf 8265006121918684200988) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1695943) (lf 131948912115764) (lf 1695943) (lf 1695943)) (node (lf 8855513644349823500462) (lf 8855473106447699329120) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187981) (lf 105557411659783) (lf 1187981) (lf 1187981)) (node (lf 62126769446953) (lf 1026915279751708712) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510272597) (lf 1080963973643829302) (lf 6510272597) (lf 6510272597)) (node (lf 2007261) (lf 134702523777060) (lf 2007261) (lf 2007261))) (node (node (lf 101165808386184) (lf 126452897726536) (lf 101165808386184) (lf 101165808386184)) (node (lf 12752142490) (lf 1053965465221333032) (lf 12752142490) (lf 12752142490)) (node (lf 140202699612319) (lf 8412679173491640680512) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244321) (lf 7305793433487435923464) (lf 3244321) (lf 3244321))) (node (node (lf 10805813393) (lf 1117019160754192486) (lf 10805813393) (lf 10805813393)) (node (lf 11953940565910645915652) (lf 8634031084182186917932) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712081639) (lf 1117024657037197384) (lf 16712081639) (lf 16712081639)) (node (lf 3440987) (lf 8191102048734865047574) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 7231871364596804927524) (lf 1138821)) (node (lf 11476983971) (lf 1144000075715117084) (lf 11476983971) (lf 11476983971)) (node (lf 1035945575395639430) (lf 8634085127377715462188) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407411765419) (lf 8634112170965712289876) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 9887652990688889487364) (lf 94567060045864) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 24741897609229) (lf 8486457122796149047324) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933395) (lf 1008926169741606964) (lf 5704933395) (lf 5704933395)) (node (lf 811091) (lf 1103486371437723656) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 128652189450292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 963870381587218472) (lf 3691421747) (lf 3691421747)) (node (lf 12765570287405265141786) (lf 8265123229802647207990) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195139) (lf 5460866824533992112136) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682651) (lf 1144030862645379156) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691372703) (lf 1026915279751774252) (lf 106115691372703) (lf 106115691372703)) (node (lf 15772459235) (lf 9371972915721065496640) (lf 15772459235) (lf 15772459235)) (node (lf 3522861) (lf 6272586616372495335436) (lf 3522861) (lf 3522861)))) (node (node (node (lf 872488965) (lf 3506547) (lf 7305703377987562766374) (lf 872488965)) (node (lf 88253503491431971867082756) (lf 864776894657495068) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 129207314800843) (lf 100060390408244) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941677) (lf 9371954913417183887446) (lf 1941677) (lf 1941677))) (node (node (lf 647199) (lf 136347495235595) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 8855419025868775440412) (lf 1433647) (lf 1433647)) (node (lf 5704818709) (lf 1117018059967332404) (lf 5704818709) (lf 5704818709)) (node (lf 2007253) (lf 1103472078591655956) (lf 2007253) (lf 2007253))) (node (node (lf 10256632915856606773254) (lf 981884783653765174) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107957911) (lf 1116998268757737512) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305045) (lf 8634112154473037873206) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 7231799291609604079624) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 1144031962157006934) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389105) (lf 9150404810258172526636) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789605) (lf 981902372551442504) (lf 15369789605) (lf 15369789605)) (node (lf 3309887) (lf 7305793435686459179020) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221601413) (lf 3473791) (lf 7305793455477668479024) (lf 13221601413)) (node (lf 127005338427555) (lf 8043600157037493141532) (lf 127005338427555) (lf 127005338427555)) (node (lf 1941645) (lf 1035933474257109044) (lf 1941645) (lf 1941645)) (node (lf 140203907735783) (lf 9371972930014716657754) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1695919) (lf 981879282806915083) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 9371999917527620468764) (lf 12819226795) (lf 12819226795)) (node (lf 122609976631447) (lf 8265006136212335362102) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783975) (lf 134702523695130) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805764233) (lf 1026926277485690944) (lf 10805764233) (lf 10805764233)) (node (lf 9076653869361651826838) (lf 1144030862041055272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025195735) (lf 1144019866924679232) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211543) (lf 6494019600652427411464) (lf 3211543) (lf 3211543))) (node (node (lf 1318945) (lf 1117015861950873696) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 1008900880974020652) (lf 15235326147) (lf 15235326147)) (node (lf 16040911015) (lf 1080987063388209224) (lf 16040911015) (lf 16040911015)) (node (lf 3244363) (lf 7305703368091958116372) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740205138888510980100) (lf 981870486713761803) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 8855301932278463594524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 981901273039798324) (lf 14966972619) (lf 14966972619)) (node (lf 1974385) (lf 9150666047623862812768) (lf 1974385) (lf 1974385))) (node (node (lf 11879587985) (lf 9060286516) (lf 11879587985) (lf 11879587985)) (node (lf 91882494649641645491191824) (lf 1116987273641295912) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8120967255) (lf 8043735279319965663286) (lf 8120967255) (lf 8120967255)) (node (lf 69826438225983) (lf 1103512761730449446) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10404368998033136959498) (lf 136348770959432) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 532533) (lf 1117018059967332392) (lf 532533) (lf 532533)) (node (lf 8265145767599913156766) (lf 9150548936441364922432) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211559) (lf 5534689831825006821388) (lf 3211559) (lf 3211559))) (node (node (lf 123705863938193) (lf 1117021358502264843) (lf 123705863938193) (lf 123705863938193)) (node (lf 15369674949) (lf 8043744281021662281772) (lf 15369674949) (lf 15369674949)) (node (lf 16108011748) (lf 8412679184486756958292) (lf 16108011748) (lf 16108011748)) (node (lf 3211615) (lf 999900282413105174) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 7231844337501482516506) (lf 286725)) (node (lf 123708011454609) (lf 85765396955164) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630279) (lf 8855401020266358947884) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 9371909876321398472788) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 106507) (lf 1035913683047514123) (lf 106507) (lf 106507)) (node (lf 129204227498147) (lf 981870486714122268) (lf 129204227498147) (lf 129204227498147)) (node (lf 1843407) (lf 1080980466318344244) (lf 1843407) (lf 1843407)) (node (lf 132507192107185) (lf 9371999958209550696550) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1812111379) (lf 117653515960331) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 116553870114856) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120967241) (lf 8855392018564662329398) (lf 8120967241) (lf 8120967241)) (node (lf 140204310388959) (lf 1103490772168654896) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10671579283) (lf 1008922873824018516) (lf 10671579283) (lf 10671579283)) (node (lf 368669) (lf 1080992560946429992) (lf 368669) (lf 368669)) (node (lf 1843297) (lf 8634058116775067467840) (lf 1843297) (lf 1843297)) (node (lf 3408169) (lf 6272559594774731063308) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1204359) (lf 3285391) (lf 828759099465662500) (lf 1204359)) (node (lf 8338730055520019054755) (lf 7822194192156302082076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528713) (lf 9371972904725949218860) (lf 4899528713) (lf 4899528713)) (node (lf 1062978719843958954) (lf 9372062998708729348180) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 11611021453) (lf 9328558120) (lf 11611021453) (lf 11611021453)) (node (lf 97318390292621) (lf 8043744272225569259548) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 1117012562409111604) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 1103512759717183496) (lf 2007251) (lf 2007251))) (node (node (lf 10182981059645083369476) (lf 136348770959412) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466515) (lf 1116992771199516712) (lf 1466515) (lf 1466515)) (node (lf 122610245001371) (lf 9371927874227233570870) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293443) (lf 7305541231908302716936) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682637) (lf 1008923973604081750) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819292319) (lf 1144008871808237612) (lf 12819292319) (lf 12819292319)) (node (lf 15504007331) (lf 9150639008433912496192) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 828750301761896460) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 999900283486847014) (lf 2483134469)) (node (lf 125355869642914) (lf 1008892084880834588) (lf 125355869642914) (lf 125355869642914)) (node (lf 1941707) (lf 1026920777309929524) (lf 1941707) (lf 1941707)) (node (lf 62129856897071) (lf 9150621006130030886998) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1302673) (lf 819749693805658123) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 8634085118581622439964) (lf 3154468903) (lf 3154468903)) (node (lf 1098999269653364884) (lf 1144040757645852724) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147447) (lf 1103489670777962516) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 1116992771199516683) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669463) (lf 126450682888232) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810589) (lf 9150639002936354357302) (lf 1810589) (lf 1810589)) (node (lf 3211535) (lf 7231844327605877866504) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 1035947767908483083) (lf 6375858207) (lf 6375858207)) (node (lf 106115624272048) (lf 8043645201829859950636) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892455) (lf 1080981565829988424) (lf 1892455) (lf 1892455)) (node (lf 3260741) (lf 7231817312605183361044) (lf 3260741) (lf 3260741)))) (node (node (node (lf 73735) (lf 85770967089180) (lf 1071961177267748926) (lf 73735)) (node (lf 1035927981531652230) (lf 8855256896282189807644) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5302214727) (lf 116553870278708) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994799) (lf 9372026973210245202010) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288473613) (lf 1080958476085461003) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 819749693805658152) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804116066455) (lf 9371810780636921724982) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 1103478676466827296) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416360585) (lf 1116998268757737483) (lf 12416360585) (lf 12416360585)) (node (lf 16711688377) (lf 1080981565829988392) (lf 16711688377) (lf 16711688377)) (node (lf 123710025162911) (lf 8486457142587358347328) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162395) (lf 7305703361494888349704) (lf 3162395) (lf 3162395))) (node (node (lf 10625756950164884652048) (lf 1053967664244621323) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235375299) (lf 1116987273641525292) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 1144039658134208584) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424597) (lf 7305631311597431685142) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286731) (lf 3539301) (lf 7305703371390492999706) (lf 286731)) (node (lf 2885984291) (lf 954848888546983964) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821732469624815622) (lf 8412697176895033917484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1630361895557480490) (lf 8486511196778003169364) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1155211) (lf 1080949679992307723) (lf 1155211) (lf 1155211)) (node (lf 15771984035) (lf 1053928081825792028) (lf 15771984035) (lf 15771984035)) (node (lf 1843345) (lf 1008923970718318644) (lf 1843345) (lf 1843345)) (node (lf 1974509) (lf 1103463281693196296) (lf 1974509) (lf 1974509))) (node (node (lf 12013707411) (lf 123154362794036) (lf 12013707411) (lf 12013707411)) (node (lf 864788446912544912) (lf 125351036878888) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909905995) (lf 8265105215404137693238) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204243271902) (lf 134703463465030) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1286173) (lf 1035944471588290644) (lf 1286173) (lf 1286173)) (node (lf 11732417495893667069982) (lf 819749693805723692) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101304993) (lf 8412724209487914467392) (lf 15101304993) (lf 15101304993)) (node (lf 3162411) (lf 7231790286609372577804) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335435) (lf 3441009) (lf 891813892295540772) (lf 1335435)) (node (lf 29140078338083) (lf 8412490002516081475612) (lf 29140078338083) (lf 29140078338083)) (node (lf 12175328513094792527882) (lf 9371981911925203976236) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1941739) (lf 8634058128869695373398) (lf 1941739) (lf 1941739))) (node (node (lf 11611119757) (lf 9060286504) (lf 11611119757) (lf 11611119757)) (node (lf 130304007577765) (lf 8634040082585348653084) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134467) (lf 1053965465221333044) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 1103469879031496716) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670547) (lf 864791188308672523) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 963875879145439272) (lf 1499191) (lf 1499191)) (node (lf 999920078253801626) (lf 8855446061760190873654) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3547567) (lf 7231790284410349322248) (lf 3547567) (lf 3547567))) (node (node (lf 990878240020267148) (lf 1035945568885194763) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140200551833775) (lf 7896026213243641315372) (lf 140200551833775) (lf 140200551833775)) (node (lf 1876069) (lf 1008922871206674504) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 6272640659568023879692) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 828759099868315690) (lf 4630814725)) (node (lf 125355869642884) (lf 1080949679992504348) (lf 125355869642884) (lf 125355869642884)) (node (lf 13624713357) (lf 1144014369366392884) (lf 13624713357) (lf 13624713357)) (node (lf 69826438291535) (lf 8486511200076538052698) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433739) (lf 94562832187403) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 8486529180390187106332) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 1117024657037197364) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 1103478675795738646) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429905047) (lf 954868679756480523) (lf 14429905047) (lf 14429905047)) (node (lf 135802505322663) (lf 139646433034280) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825498701911) (lf 954868679756546112) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326223) (lf 6493992579054663139336) (lf 3326223) (lf 3326223))) (node (node (lf 14966595743) (lf 1144034160575987723) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 8633941012189639344172) (lf 1597507) (lf 1597507)) (node (lf 13208400238163494748198) (lf 1026940568519524424) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3211591) (lf 7305631310497920057364) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122439) (lf 864776899422322716) (lf 999907981276201030) (lf 1122439)) (node (lf 26940786663433) (lf 7822284264148849655836) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 125351037042740) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452463) (lf 9150612004428334268512) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9731940489) (lf 1144008871808172043) (lf 9731940489) (lf 9731940489)) (node (lf 35737416605737) (lf 963864884028997672) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108003719927611542) (lf 1008906378532159542) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712130745) (lf 1103512761327796256) (lf 16712130745) (lf 16712130745))) (node (node (lf 101165808402580) (lf 117657073008712) (lf 101165808402580) (lf 101165808402580)) (node (lf 12819194011) (lf 1144034160575987752) (lf 12819194011) (lf 12819194011)) (node (lf 140202699612375) (lf 9371900858127027437632) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293467) (lf 999900281473581064) (lf 3293467) (lf 3293467))) (node (node (lf 123705863954589) (lf 1053968763756265483) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042054213) (lf 8265096202707324796972) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 1080992560946430024) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342681) (lf 6494001593950499291158) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548899) (lf 3457383) (lf 7305793446681575456800) (lf 548899)) (node (lf 11476967587) (lf 1026906483658653724) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 9371927868729675431980) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307900137643) (lf 9371954912317672259668) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1155085) (lf 1116978478823964700) (lf 1155085) (lf 1155085)) (node (lf 3288703019) (lf 7896161312436369653788) (lf 3288703019) (lf 3288703019)) (node (lf 1728595) (lf 1080981565829988404) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 1103473177297993736) (lf 974947) (lf 974947))) (node (node (lf 14161207443) (lf 126450682724363) (lf 14161207443) (lf 14161207443)) (node (lf 1080969475564880016) (lf 139646432870440) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1558297154224275482) (lf 8855401025763917086774) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1148553160883421374) (lf 1103512763743715396) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 18143888187405) (lf 1117009264881107028) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575599) (lf 963864884029063212) (lf 12953575599) (lf 12953575599)) (node (lf 7181475939) (lf 8634103152771341254720) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 8781316788803793485836) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597603) (lf 3391859) (lf 7305793448880598712356) (lf 1597603)) (node (lf 55528894308389) (lf 9150359765465805717532) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698504387) (lf 9372026947921477763116) (lf 14698504387) (lf 14698504387)) (node (lf 16175177901) (lf 8634085150467459645526) (lf 16175177901) (lf 16175177901))) (node (node (lf 385041) (lf 117656804573224) (lf 385041) (lf 385041)) (node (lf 1062946280693907596) (lf 8412697168098940895260) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8043744303020015894674) (lf 1035953265466703924) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1108019663920054450) (lf 134702523580428) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 117108525670533) (lf 963870381587218443) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512784544503578646) (lf 1035933474257109032) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853205) (lf 8634103147273783115830) (lf 14832853205) (lf 14832853205)) (node (lf 3260681) (lf 6051207670890045292552) (lf 3260681) (lf 3260681))) (node (node (lf 2214846487) (lf 1117010364392734806) (lf 2214846487) (lf 2214846487)) (node (lf 4362592305) (lf 8486322023603420708908) (lf 4362592305) (lf 4362592305)) (node (lf 1603336999258325028) (lf 1080980466318344264) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162431) (lf 828755799320117260) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 891813893100847152) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 819740898920677404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1941701) (lf 981890277923356724) (lf 1941701) (lf 1941701)) (node (lf 140203907735787) (lf 8634103167064992415834) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1695879) (lf 963864887317676076) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 9371972895929856196636) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470487) (lf 7822284278442500816950) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130791) (lf 1103469879971020826) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805764245) (lf 1008911878707740736) (lf 10805764245) (lf 10805764245)) (node (lf 9076653869361651925158) (lf 1035944469373550632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105785658228184424664186910) (lf 1053947873035092032) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3277077) (lf 828753600028393480) (lf 3277077) (lf 3277077))) (node (node (lf 12819095703) (lf 1035951066443415563) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 954857684640268332) (lf 13356277955) (lf 13356277955)) (node (lf 15504007335) (lf 1026943867054456904) (lf 15504007335) (lf 15504007335)) (node (lf 3342663) (lf 7305658332095684329492) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 954848891969896476) (lf 8191246189211708604484) (lf 1122313)) (node (lf 1333091880732508168) (lf 8412580074508629049372) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1827023) (lf 136347495497780) (lf 1827023) (lf 1827023)) (node (lf 9372026984762365821102) (lf 9150621011627589025888) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10805715081) (lf 105562176487476) (lf 10805715081) (lf 10805715081)) (node (lf 62125695639569) (lf 1035922479140667432) (lf 62125695639569) (lf 62125695639569)) (node (lf 5839167561) (lf 1116992771199664182) (lf 5839167561) (lf 5839167561)) (node (lf 1941725) (lf 1103489671851704356) (lf 1941725) (lf 1941725))) (node (node (lf 1269787) (lf 126450682888203) (lf 1269787) (lf 1269787)) (node (lf 12752076954) (lf 1117015860944044072) (lf 12752076954) (lf 12752076954)) (node (lf 140202699579599) (lf 8486466149786613104704) (lf 140202699579599) (lf 140202699579599)) (node (lf 3277089) (lf 7453367386077380771848) (lf 3277089) (lf 3277089))) (node (node (lf 12953329821) (lf 1144040757645852683) (lf 12953329821) (lf 12953329821)) (node (lf 14295802051) (lf 8855392013067104190508) (lf 14295802051) (lf 14295802051)) (node (lf 16712081637) (lf 1144046255204073544) (lf 16712081637) (lf 16712081637)) (node (lf 3473755) (lf 8781397859094644441110) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 7305658340891777351716) (lf 1204357)) (node (lf 12013854883) (lf 774704901304713244) (lf 12013854883) (lf 12013854883)) (node (lf 1035945575865442438) (lf 8855446056262632734764) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 129207851638955) (lf 9150621005030519259220) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 9887652997285959254020) (lf 94560953106443) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3288703013) (lf 8634031075386093895708) (lf 3288703013) (lf 3288703013)) (node (lf 6107619411) (lf 1026940568519524404) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 1103489669972656136) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 131948911951883) (lf 1220629) (lf 1220629)) (node (lf 1499315) (lf 1008906378532012072) (lf 1499315) (lf 1499315)) (node (lf 122610379350171) (lf 8412697182392592056374) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227907) (lf 6051162634893771505672) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 1144030862041055243) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200686117047) (lf 1035922479140732972) (lf 140200686117047) (lf 140200686117047)) (node (lf 15369789635) (lf 8855473088855513284672) (lf 15369789635) (lf 15369789635)) (node (lf 3178801) (lf 828747003226963980) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409359877) (lf 3539315) (lf 855785095410728998) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 85766739230748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314768067) (lf 954863182198259764) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 8486529212276024311894) (lf 1957999) (lf 1957999))) (node (node (lf 647215) (lf 139646432772107) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 9150566931048665137180) (lf 3288719403) (lf 3288719403)) (node (lf 1531270608053633044) (lf 1144039658134208564) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023543) (lf 1103473178103300116) (lf 2023543) (lf 2023543))) (node (node (lf 10256777031044682629126) (lf 1026920777309929483) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015777091751) (lf 1144019866924613672) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843421) (lf 8855473083357955145782) (lf 1843421) (lf 1843421)) (node (lf 3195149) (lf 7305586267904576503816) (lf 3195149) (lf 3195149))) (node (node (lf 4228112411) (lf 1144031961552699403) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389089) (lf 9371765739143089799212) (lf 106115691389089) (lf 106115691389089)) (node (lf 15906676933) (lf 1008923970718318664) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 7453376395475658784780) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 8191246178216592326704) (lf 11074183301)) (node (lf 127005875298467) (lf 8264961085922410414108) (lf 127005875298467) (lf 127005875298467)) (node (lf 14832672909) (lf 1053947873035026484) (lf 14832672909) (lf 14832672909)) (node (lf 140203907735759) (lf 9150621008329054142554) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7600842271574581133446) (lf 1008900880973791243) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 9150666010240467468316) (lf 16040452267) (lf 16040452267)) (node (lf 118211661586583) (lf 8412580088802280210486) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783959) (lf 1103486372645683226) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416458903) (lf 1035933476472012864) (lf 12416458903) (lf 12416458903)) (node (lf 9076653868811560468630) (lf 1008923970718318632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195727) (lf 7896161332227578953792) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227927) (lf 7231889363602151653384) (lf 3227927) (lf 3227927))) (node (node (lf 35736342749213) (lf 1117015860944044043) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624729795) (lf 1026915279751938092) (lf 13624729795) (lf 13624729795)) (node (lf 16577781959) (lf 1117015860944044104) (lf 16577781959) (lf 16577781959)) (node (lf 3293515) (lf 891813891221798932) (lf 3293515) (lf 3293515)))) (node (node (node (lf 79791760605864921497911300) (lf 981870490002604060) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994736874783047434250) (lf 9150449837458353291292) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040714443) (lf 1008922871206674484) (lf 16040714443) (lf 16040714443)) (node (lf 24696987758) (lf 9372026976508780085344) (lf 24696987758) (lf 24696987758))) (node (node (lf 1319057) (lf 9328721972) (lf 1319057) (lf 1319057)) (node (lf 91882494649641645491159056) (lf 1144008871808172072) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8120885321) (lf 8265096208204882935862) (lf 8120885321) (lf 8120885321)) (node (lf 1720444884563640414) (lf 134702523826218) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10671595675) (lf 139647037456456) (lf 10671595675) (lf 10671595675)) (node (lf 532525) (lf 1144039658134208552) (lf 532525) (lf 532525)) (node (lf 9371954918371161194654) (lf 9371909865326282195008) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3227943) (lf 5682263784414951669772) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454621) (lf 1144042956669141003) (lf 123708011454621) (lf 123708011454621)) (node (lf 14295801989) (lf 8265105209906579554348) (lf 14295801989) (lf 14295801989)) (node (lf 16644882660) (lf 8486466160781729382484) (lf 16644882660) (lf 16644882660)) (node (lf 3277151) (lf 7305793441184017317910) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 548869) (lf 3424613) (lf 7305631313796454940698) (lf 548869)) (node (lf 8265006124671624773776) (lf 819740897712603164) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 56630687899719) (lf 9150548925446248644652) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545429098570) (lf 9150566961834990714964) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 221195) (lf 1053928083772227612) (lf 221195) (lf 221195)) (node (lf 15772000427) (lf 1008892084880998428) (lf 15772000427) (lf 15772000427)) (node (lf 1974479) (lf 1117009263874179124) (lf 1974479) (lf 1974479)) (node (lf 1974511) (lf 9150666050922397696102) (lf 1974511) (lf 1974511))) (node (node (lf 1812127763) (lf 117657073008692) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607917) (lf 117653515960360) (lf 132504104607917) (lf 132504104607917)) (node (lf 1549291054145634376) (lf 9150539923744552026166) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 140204310388927) (lf 1103512762401538096) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14698143899) (lf 1008922874092453972) (lf 14698143899) (lf 14698143899)) (node (lf 1564735) (lf 1144042956669141032) (lf 1564735) (lf 1564735)) (node (lf 6510338081) (lf 8855419045659984740416) (lf 6510338081) (lf 6510338081)) (node (lf 3424553) (lf 6493920523659648335884) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1335431) (lf 3309935) (lf 7305703376888051138596) (lf 1335431)) (node (lf 1351717) (lf 7895981168451274506268) (lf 1351717) (lf 1351717)) (node (lf 4899512329) (lf 8634112148975479734316) (lf 4899512329) (lf 4899512329)) (node (lf 1071985919098699946) (lf 8265123247394833252438) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 95118293049477) (lf 105562176487464) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577771) (lf 8265105201110486532124) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916739) (lf 1144034160575987764) (lf 14295916739) (lf 14295916739)) (node (lf 2007219) (lf 1103463281961631756) (lf 2007219) (lf 2007219))) (node (node (lf 10182981059645553156100) (lf 139647037456436) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3557187621) (lf 1144014369366392872) (lf 3557187621) (lf 3557187621)) (node (lf 120410684874907) (lf 8412724203990356328502) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 5534689829625983565832) (lf 3318163) (lf 3318163))) (node (node (lf 720662262378037388) (lf 1026938371845161046) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17114325175) (lf 7084369473998944649260) (lf 17114325175) (lf 17114325175)) (node (lf 15772442819) (lf 9372026958916594040896) (lf 15772442819) (lf 15772442819)) (node (lf 3391797) (lf 7231844329804901122060) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 1071957877524906022) (lf 4630618117)) (node (lf 1026915284114751620) (lf 1026906483658752028) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663117) (lf 1053942375476805684) (lf 1663117) (lf 1663117)) (node (lf 69826438324327) (lf 9371981935014948159574) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433745) (lf 864785690750451723) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 8855446047466539712540) (lf 4228243499) (lf 4228243499)) (node (lf 1098995421161226388) (lf 1080992560946430004) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800679) (lf 1103490770289606676) (lf 8523800679) (lf 8523800679))) (node (node (lf 14429642899) (lf 1144014369366392843) (lf 14429642899) (lf 14429642899)) (node (lf 105015642841239) (lf 128649974579240) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826911) (lf 9371999931821271629878) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 7305631303900850290696) (lf 3244303) (lf 3244303))) (node (node (lf 10805829787) (lf 1053962166686400523) (lf 10805829787) (lf 10805829787)) (node (lf 106115624272032) (lf 8265006130714777223212) (lf 106115624272032) (lf 106115624272032)) (node (lf 61029808136231) (lf 1117010363385823304) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293509) (lf 7305604288900155785236) (lf 3293509) (lf 3293509)))) (node (node (node (lf 188423) (lf 85765396856843) (lf 891820490707484740) (lf 188423)) (node (lf 8486322024707295297670) (lf 9150404801462079504412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 117653516124212) (lf 6375989323) (lf 6375989323)) (node (lf 140203773485263) (lf 9372063002007264231514) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2214731785) (lf 1116987274648551468) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 864785690750451752) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951430) (lf 954863182198407222) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372063017957162926262) (lf 134702523744288) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12416458889) (lf 1144019866924613643) (lf 12416458889) (lf 12416458889)) (node (lf 136352328261814) (lf 1144031961552699432) (lf 136352328261814) (lf 136352328261814)) (node (lf 140202833862863) (lf 8634031095177303195712) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195163) (lf 855785093397463048) (lf 3195163) (lf 3195163))) (node (node (lf 10625756967207516225552) (lf 1080989262411497483) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8338874188302428700867) (lf 1144008871808401452) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941383) (lf 1053968763756265544) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490133) (lf 6125057705276382412822) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548875) (lf 3359079) (lf 828753601639006240) (lf 548875)) (node (lf 2886000675) (lf 963856087935942684) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 8634058105779951190060) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13355938164155175485482) (lf 8634085149367948017748) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1269899) (lf 1080949681804935196) (lf 1269899) (lf 1269899)) (node (lf 8633859947400709554314) (lf 1080949679992668188) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1974417) (lf 1026938369496236084) (lf 1974417) (lf 1974417)) (node (lf 16175177905) (lf 1103464381204840456) (lf 16175177905) (lf 16175177905))) (node (node (lf 14161191059) (lf 123154631229492) (lf 14161191059) (lf 14161191059)) (node (lf 1080969475564880044) (lf 128649974415400) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232909840411) (lf 8412679167994082541622) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204243271870) (lf 134706147819630) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 18143888236565) (lf 1035944469373550603) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732696719620923834398) (lf 864785690750517292) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123709958095008) (lf 8634085138372831739968) (lf 123709958095008) (lf 123709958095008)) (node (lf 3195179) (lf 7305577262904345001996) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597579) (lf 3457393) (lf 999900283352629284) (lf 1597579)) (node (lf 55528894275619) (lf 8486276978811053899804) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291233317385788735498) (lf 9150638997438796218412) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726061) (lf 9371927891819419615318) (lf 15906726061) (lf 15906726061))) (node (node (lf 6346382602072256233604) (lf 9328721960) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 8855401011470265925660) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 1080987063388209204) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 1103472078054785036) (lf 1859795) (lf 1859795))) (node (node (lf 10537312389) (lf 100064618414134) (lf 10537312389) (lf 10537312389)) (node (lf 34638307680279) (lf 981890277923356712) (lf 34638307680279) (lf 34638307680279)) (node (lf 990912328639266970) (lf 9150593966940080570422) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178761) (lf 7305577260705321746440) (lf 3178761) (lf 3178761))) (node (node (lf 990879889489035404) (lf 1053959967663112203) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 140200551833759) (lf 8043600165833586163756) (lf 140200551833759) (lf 140200551833759)) (node (lf 195719848542276) (lf 1026937269984591944) (lf 195719848542276) (lf 195719848542276)) (node (lf 3424567) (lf 828753600296828940) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 7305703380186586021930) (lf 9463472261)) (node (lf 1368103) (lf 1116978477548339228) (lf 1368103) (lf 1368103)) (node (lf 14832722061) (lf 105557948629044) (lf 14832722061) (lf 14832722061)) (node (lf 110621361578709332299202606) (lf 8855446081551400173658) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1695883) (lf 954857684640038919) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 8634103132980131954716) (lf 7449600047) (lf 7449600047)) (node (lf 6376054855) (lf 1144046255204073524) (lf 6376054855) (lf 6376054855)) (node (lf 7986798647) (lf 134702523662358) (lf 7986798647) (lf 7986798647))) (node (node (lf 100615985488019) (lf 963875882433953856) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322647) (lf 963886874261880872) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701855) (lf 963875879145504832) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178773) (lf 828752500516749320) (lf 3178773) (lf 3178773))) (node (node (lf 10671579287) (lf 1026943869403299936) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 8855301941074556616748) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012120989734) (lf 1053962166686400584) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3227975) (lf 828752501322055700) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 864776894657298443) (lf 1071965575314260038) (lf 1237127)) (node (lf 26940786647049) (lf 7896071240443822080028) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 126450682888244) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762366017742) (lf 9371972933313251541088) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10805715085) (lf 100064618266676) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672361) (lf 981879282806915112) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108007568553853078) (lf 1035927976699035702) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905708437688) (lf 1103473179177041956) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 101165137297544) (lf 123154362794056) (lf 101165137297544) (lf 101165137297544)) (node (lf 12013887643) (lf 1026943867054456872) (lf 12013887643) (lf 12013887643)) (node (lf 122610245099679) (lf 8043744292016778559552) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178785) (lf 1071957875511640072) (lf 3178785) (lf 3178785))) (node (node (lf 12953329823) (lf 1080990361923141643) (lf 12953329823) (lf 12953329823)) (node (lf 11953868501719538221060) (lf 8412670155297269645356) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16175128805) (lf 1117021358502264904) (lf 16175128805) (lf 16175128805)) (node (lf 3359067) (lf 828753600967917590) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539303) (lf 6494001601647080685604) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 1080949679992406044) (lf 12013838499) (lf 12013838499)) (node (lf 963883583311200390) (lf 8412724198492798189612) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407411962059) (lf 8486529211176512684116) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 80999653353768227677749252) (lf 1144000076319801372) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 8043735265026314502172) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 1117010363385823284) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 1103478674856214536) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 128651921014836) (lf 12013756563) (lf 12013756563)) (node (lf 1080969475564863632) (lf 864791188308672552) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1558297154224209946) (lf 9150548930943806783542) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162371) (lf 1103503967784779846) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397525) (lf 1117009263874179083) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575583) (lf 981879282806980652) (lf 12953575583) (lf 12953575583)) (node (lf 7181492323) (lf 8855464081656258527296) (lf 7181492323) (lf 7181492323)) (node (lf 3326251) (lf 7305586270103599759372) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 828755801064947750) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 9371720694350722990108) (lf 55528894341157) (lf 55528894341157)) (node (lf 15772246211) (lf 9372062976718496792620) (lf 15772246211) (lf 15772246211)) (node (lf 1941733) (lf 8855446079352376918102) (lf 1941733) (lf 1941733))) (node (node (lf 647185) (lf 123154362794024) (lf 647185) (lf 647185)) (node (lf 1062944631225090188) (lf 8486484144393913319452) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 1053967664244621364) (lf 1744981) (lf 1744981)) (node (lf 2040053) (lf 1103486371706159116) (lf 2040053) (lf 2040053))) (node (node (lf 954848892909928580) (lf 981884783385329718) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512780695877238806) (lf 1053947873035026472) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810651) (lf 8855464076158700388406) (lf 1810651) (lf 1810651)) (node (lf 3293449) (lf 6124994647185017716744) (lf 3293449) (lf 3293449))) (node (node (lf 4228128799) (lf 1117010363385823243) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 8633895976193365557292) (lf 35738356162593) (lf 35738356162593)) (node (lf 195719848296484) (lf 1117009263874179144) (lf 195719848296484) (lf 195719848296484)) (node (lf 3244351) (lf 828759097855049740) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 1071957878195994672) (lf 10000375941)) (node (lf 88859811120685952419553286) (lf 7822239228152575868956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1613965) (lf 1008911876090232884) (lf 1613965) (lf 1613965)) (node (lf 132507192090831) (lf 8855464095949909688410) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433759) (lf 963864884028997643) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 9150620974244193681436) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 7896071254737473241142) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130775) (lf 1103472078994309146) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659209) (lf 1008911876090232843) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651925142) (lf 1080980466318344232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105785658228184424395685918) (lf 1080969471201968192) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293461) (lf 7231871349203642138632) (lf 3293461) (lf 3293461))) (node (node (lf 14966579351) (lf 1035951068926492768) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 963864884029227052) (lf 13624713411) (lf 13624713411)) (node (lf 16577847527) (lf 1035951066443415624) (lf 16577847527) (lf 16577847527)) (node (lf 3162443) (lf 8191102047635353419796) (lf 3162443) (lf 3162443)))) (node (node (node (lf 40134926016521) (lf 954848888546885643) (lf 8781541999571487998020) (lf 40134926016521)) (node (lf 1400875) (lf 8486367050803601473564) (lf 1400875) (lf 1400875)) (node (lf 1958095) (lf 139646433034292) (lf 1958095) (lf 1958095)) (node (lf 9372026984762097385646) (lf 9371981940512506298464) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 11879456905) (lf 105557411659787) (lf 11879456905) (lf 11879456905)) (node (lf 91880723694654925561987088) (lf 1053936877918584872) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8120885333) (lf 1144014369366540342) (lf 8120885333) (lf 8120885333)) (node (lf 16376496348) (lf 134702523793446) (lf 16376496348) (lf 16376496348))) (node (node (lf 10404098780955983101962) (lf 128651921014856) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11946770586) (lf 1053967664244621352) (lf 11946770586) (lf 11946770586)) (node (lf 140202699579551) (lf 8634040102376557953088) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195173) (lf 8191237149027105013768) (lf 3195173) (lf 3195173))) (node (node (lf 15100813469) (lf 1080992560946429963) (lf 15100813469) (lf 15100813469)) (node (lf 15369543875) (lf 9150539918246993887276) (lf 15369543875) (lf 15369543875)) (node (lf 136355549855972) (lf 1144050653250650184) (lf 136355549855972) (lf 136355549855972)) (node (lf 3490139) (lf 7305703369191469744150) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 6494019616045590200356) (lf 1335429)) (node (lf 15235080355) (lf 6715389547731715719196) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489704943750) (lf 9150593961442522431532) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071986469458690250) (lf 9371981933915436531796) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 95117487743109) (lf 94567328481320) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055082509) (lf 8855392004271011168284) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586627) (lf 1035947767908483124) (lf 6107586627) (lf 6107586627)) (node (lf 1666396739890462770) (lf 1103490769484300296) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46732801187861) (lf 131950724382772) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388643) (lf 1026920777309929512) (lf 12282388643) (lf 12282388643)) (node (lf 121510733439131) (lf 8486484158687564480566) (lf 121510733439131) (lf 121510733439131)) (node (lf 3252619) (lf 6272523563778688778248) (lf 3252619) (lf 3252619))) (node (node (lf 121506572230805) (lf 981902375571374166) (lf 121506572230805) (lf 121506572230805)) (node (lf 140200686117039) (lf 1053936877918650412) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789603) (lf 9150620994035402981440) (lf 15369789603) (lf 15369789603)) (node (lf 3211569) (lf 7231817308207136849932) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 882806693175001126) (lf 2483101701)) (node (lf 125905692565667) (lf 954848888547082268) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634058124478159274122) (lf 963870381587218484) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929895) (lf 9371972927815693402198) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81605370723245044590002182) (lf 94567060111404) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 9371927859933582409756) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 1053968763756265524) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523817079) (lf 1103478675661520916) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256777044238822162438) (lf 1035927979182309430) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015777091735) (lf 116553870278696) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101304989) (lf 9150620988537844842550) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 8191029983444245594120) (lf 3244301) (lf 3244301))) (node (node (lf 6375596059) (lf 1008926172627337306) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 864785691287486508) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906676901) (lf 1026938369496236104) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 8191246158425383026700) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 85771235328007) (lf 8781650074967428808752) (lf 13221666949)) (node (lf 819750800901554310) (lf 8412535038512355262492) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15906414733) (lf 1080969471201902644) (lf 15906414733) (lf 15906414733)) (node (lf 140203907735727) (lf 9371981937213971415130) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1187857) (lf 1026915279751708683) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 9372026939125384740892) (lf 12819226791) (lf 12819226791)) (node (lf 135804653068487) (lf 8486367065097252634678) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783927) (lf 1103492969715548186) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416376969) (lf 1035933474257109003) (lf 12416376969) (lf 12416376969)) (node (lf 12953526455) (lf 1026938369496236072) (lf 12953526455) (lf 12953526455)) (node (lf 140202833862875) (lf 8043735284817523802176) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277079) (lf 7305676339897124077576) (lf 3277079) (lf 3277079))) (node (node (lf 53328528777233) (lf 1117015862219309152) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161600707) (lf 1035922479140896812) (lf 14161600707) (lf 14161600707)) (node (lf 16577781927) (lf 1144037459110920264) (lf 16577781927) (lf 16577781927)) (node (lf 3342667) (lf 999900282278887444) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740205152083120300038) (lf 1008892087498440732) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11745468587) (lf 9371810766343270563868) (lf 11745468587) (lf 11745468587)) (node (lf 14966972615) (lf 1026937269984591924) (lf 14966972615) (lf 14966972615)) (node (lf 202317723713584) (lf 9372063005305799114848) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1450129) (lf 116557292929076) (lf 1450129) (lf 1450129)) (node (lf 106114751783085) (lf 100059182432296) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510256201) (lf 8412670160794827784246) (lf 6510256201) (lf 6510256201)) (node (lf 1720444884563640382) (lf 134702523875376) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 120407194837147) (lf 139646433034251) (lf 120407194837147) (lf 120407194837147)) (node (lf 532509) (lf 1053968763756265512) (lf 532509) (lf 532509)) (node (lf 9371954918371161129118) (lf 8265123235300205346880) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260711) (lf 5903624713299868942348) (lf 3260711) (lf 3260711))) (node (node (lf 12953329809) (lf 1117024657037197323) (lf 12953329809) (lf 12953329809)) (node (lf 15369543813) (lf 8412679162496524402732) (lf 15369543813) (lf 15369543813)) (node (lf 16644964582) (lf 8634040113371674230868) (lf 16644964582) (lf 16644964582)) (node (lf 3318163) (lf 7453376400973216923670) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p37165 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x107e039841ea3d315fc2c091e7895614ba8f2c62f0569478e32a87128f771ffc3dd51e18a9a2fea8efc64121111f7e3de87de8ecb21343b251dd810a039414f8045012d476e04781d3234d47663448310a3af08d484a51cd80e247323a4c1c901b902fe3a480be8103009c00f8080a3ab03fc23980dca34f03fc8c8c47501b945368a6809a8ebb0b5c8c84755904a1d523a3c065017e01943a3883f0eba469c09d51d3876e078a8e8c1c10f01473e07981aea39b176c13051cb81121e3a8e4c0dd01e203ec0d751c78f961cba8e2c7670f9946ae03891aaa38717248e0c835102145468a880bea25f0b1489751bf81fe46ea8dec7cd0fb3213c3ec51bb81220b4406e51b9861203725c2c0651709454e05f915302792e1603d8007081110fe049843e97032e045c28647171546de03882d301b908ee11d837b05ed46d623a85828f030cc43c051b381920c528d8c03b013546b68d680bea35f123c06e51ad8e8e1ccc03e51ab8bc210723a6c74d017d46a6032813ca34f0cb412f471f80ca1c7a3a1c743017d46963498492849b093412a483590a220d434f51a38d260c528d0c06504d600fc03c519f8e661e828cec0e704da0afc3c0519b876e0bf289fc1b1018a035c37d864f072219ec1d983148f0301948af87ff0f02094c0088005227d457e03287370ec2457a8a8d15104ad466637d83908f7320943dc51978d260c428cad1550ed11e563ff8794a327085415a47d58f7a1f528c8c689062945368a680bea31f0164154918d842a090a3a2c745017d462e109876aa3130194070809700f6461e399873ea30b041c09d5183893a152428a51818a9239ba894c071225109e60448278a2ff07d40d4517d85a6097a3c4c8310f1145ee0aa83c6a2530b4c894517990ae1fc642887f0908b211c422474b8e9602fa3f1c8510fc545de0fe83c8a2eb1b242a6870090a7215442991168ea31d444278730a2e711dc06e472781da1c9a326c0690e921dfc05f864d04b11e36426878ca2e3083c2e382588efb20fc3be4733907e1cca3cfc06904da45c23c7c067017e454c0a142f98f1e1e7c17c5171807a01e239ec84f0e7945be8438802a26b1a7c89a8802a2c70224034820f22c609ec3bd916d909e1e3a8a8d1510ef945ae0349162a2d306cc0c880bf013245363a1884d0e751de6072829f05f11c9e046804f015d1c663bc87810e321c9c39787d322991f3e3a380be8e3f02fc3a187470e321c7c39787cf229b453403e5167907e1f3a8b2c7810ffe1f4a8b1c20f04a945861e984d70821457e03c80030275457602990b0a29f453c05f479f909e1e7a8adc09322b311c406e5157a2a602fa391c723017d455641f875ca2a71d748a8c83f0e8d1c8e3918748a29f1d2c17d87a38e4e1e8a8a6c00708151d664268758a297019c01f80e7229301e4896c0bf225a1cba3b5c2df00e20cf412f475f904a1daa391c7230ebe04ea89dd13b0ef1451e0dd813aa28b21343bc4767909e1d9a3e5c84d0f95450e3b781e4a2831d7c412877ea27f04ec03c913d8eb244ee426872ea2731dc489bc84f0ea144d642a8832a19b024c86651338e4e1e02898c8571037214440d424d8f0202fc393874a848b091400f824ca25f083c129512d909a1d0a895c07105be44a6109825e905f216c33f872b8e5620ba893c021006a090a892c0552145422635f9088a2471afc37551218cb61c3a3d9c6e506be053418f83568e5b1cb43d9511f8d761bba88ec21d043e1ad2879c54521e5446e0a68358a23304740b551178d7e1c0288ac8430f4f21443d351138db21adc1b086eea2230bcc33f510fa1a200da886c6cb0e011eb642a87aca21704c40d45109893a1452883c6bb0946150c09884c4a20b0dec5cd51038a6e1bda41bc8370d3d1f9642387e4a2031b4c38747e18fc21fbe42a87eea1ff1fbc42a88408e531ca43d78334a1fb145434f87f3108e20da87dc37306ea0c8c14750f987920c0e185830301b943de2a280a303f606aa87ac22305ba0a3a879c1f9014606aa878c6a3212d43be16c828e8943126425083ef002e1f044268716a1db1bf4875c67d10a6215441450e98d960e2419950e7842e08541bb50e586e60ddc048821505b60a3a871c39906e5438627084d90235437e049847907ba10fa3dac84d0f69437603984190dc2105a86dc7d121b320943af50d7883243562e985dd0d69434e06780d5006d434610b82190d69433e0398479082d433623d843ea1971b4c36b8578a193120c06e50c7821e12d2862c6a90d5e13aa861c475218307342bd47f9909a1fe285fc0c301a2081a85ec63b0ded42ee35b86d30ddd42e62c590b788ea124a85ac6010bf61b5437750b380da03dc04050b180da0202857c0fb07820c52277c2d70ced13a627786ab09d142b62c686f6a157162437b50a989d613a437090a788e615f603983d5083115e62be80d90af142962398492a14701b407c8080a14307342c584750afd427e0368473083142762398416a13718ec84cc6a5212f151437b50958dd616c4849c843100b214440250918d4a423e31d908d8a7a1bda845c6bf0bda18f4844c6eb0dfe2104843c85510a5421608c818aa107129c2548036a103086c16c8266a0ff152424e8512a0fb41f427d84fd1aa141f66a785051ae141ee83d8ce90a0a343283dc4fb09fa33b283cc25104e1) (ReplayFast.packedGroup 6 0x27542af86ab0e221c3417192c508ee19ca962c6a523614b0e22286f68c2719cc30986f6935b4a8c4ea92c1010e022c94b85170a32263c2a38495093a26b436e84e7214e130a960c087011614cc29d92bb938a4a5c4c752b9860e0f22958c2870c414a8e956808701164ae44f692a30dee1aec35386b9122a263c4f1838306f64abc442895f1042438c3fb8183252e2712951d2a3010e022c95d88210fee14dc4e28517252e151c4c787110a8622141bf92b0a5774ae44f692a301160224305863d25761c3a95cd2b9255a4afe95d86f70d4e24541c088e1257b0a1c1b852bb922a0dec95852b98a8a4ade442838312294ad610a828ea5674abc4f152b18732257a955d2af13da18bc95552af8116022494c52ad8c764aae47092a987022452953c84510394a963848372a5471b744d686d309f627c2950c3990e1d4a7e23a929d8922037294dc08b011218c431489e313da4a662ca860ca52f126428c529580d21f4c8b391330f9e003412a40ef811a03bc06e5293803a090a948c5370a5d47068e085caa51f0174124523f81fa48fa946c40b238e01f2945c1cd01fa4642944c06709ae20f486d8142a50f065404b438d85820edc1c652858d720922941c5a10c3d49960729264a50314fc0d7527f8082108c205927da38e01ea82dc425084e416a93dc63b08c149e62919084a4ef032406392070b4219d293ac6dd0e1d49ce16a9271a41e0c42937c0f724db0154858413b83820cc409d526b895614cc2ad8528a4d30f54933c4e124394996023809aa44718ac91142f98526083417c51f1832202622f3c5a923e1178e2f185e70d69498e37c8582a4c3150492fc6bb0ded497604681aca4b7150c37b525987c20f7c35a52578ffa155a92ac2d50776468a929c4730831494632e870ca49f0ca4090524d85ae1c3a925c20b234244ec12951a381fe468a8ffc2c523fd492636e85630e21491e8c38098a48b18b431252438c52490632a8622a3b30b5c8ec474980de1d22348c6910ded48fe2c58206a47b0ec491dc31d06ed48e61cb80dca46f0b540ec91a6a46b18cc84b523383b24322918c6770cea1684312522f8cae0372916c62f056d48ae0848152a3eb075403791f4a453171420c5227a2c6100a90dc4832435432617190c8a44b11fc270841ca447166c31252218ea61cfa90fc6290c49487623f8416a4371c2c90351718e661d4c8aa917100f5486633d85faa42f15042625215807601e2909c13d2423450412c514ba41e03bc8a5520f8d1a1bda906c6b70ded482e09e87590e9d013e02780ed2161482626b8142a2871d0c8a1520785c619da902c4bb0245480e3ca827ca3ff083c8ff42af855e1bda900c4810af947fe3c6827ca3df1b7438651d58c5e0aca17cc2bd05f209ea8d8c62d0ded46a638582e3076146768a8873ea3371ccc03f469f86661cb434f518987aa100a8b8c12309ea04f28b4c3db006d06960d286f6a2cb14f4103516387b60f6435a513d80f244f48a351618dba158c38651518e6601e28a6c5430355452e8f7849286b71dec8b6827c86a70d4c356835aa27f459420547938f261ee41c6474780e21d1a86bc46f227d2156042914c849b01a4126485180d24542326c2cd0c9912860719168893f127c250484f80e6435a38cc06b0e3121360da914a908f0b048cd483f80d645c241ec46722c120ee0429188906f01cc8ea4831836a46a2413c1b52339209604291b0903f0b148b1481380ba090a03ec06500f901e6032807880f7019403d407f80ca01fa0bbc08702ed094e03482528137021404d409d810a027213dc08904f505e6043817882f7021c0bd440d80d61032205c06b0815025e0428096885b022c216440980d61022208c06b0821103e035840e84b301a412c425580d2095212bc06904ad050e0338142827b019c09e413f80ce04fa0a0c067028104ee033813a8857022c2154099810a026213ec08904f910be045842e900f211c41b4801908e204a3d7c8470f5d1e1e42387868faf211c403479990a21e6238ec83f0e391d4e41f87528e8721343a14717909a1c5a3dfc84d0fad1eae3df87aa8f371efc3cd478b8f7e1e2a3fbc8010fed1f9e40087e6903320c440f481590622052404c83110111c9642a8724901f215440c47ed90aa203a3dec7bd0fd91f263de87c88fff1ffc41347fd904a1ff23f5c8250fd51dd641287748e37213c38d47c3909e1f0a3bbc84f0eed1a7e41e869e907320ec34f483390721a7a392c8330d3d005e39280168e431c8400b471d8e3a005a38dc71b002d1c5e38b8016a3fb06f4163838ca25f01a48975147820e019c8a351f3836647ca8d5c473235545f6038917ca23f1b5c88f50f5812243d2877c09121dd47ee03090b0a13b01cc84e50a581f2429285cc0fd2171097e038825e84cf01c4133426380e2098a130c07104c109960388264851f024414744c58d76131220cc0730831054e0378152815f023405745c38d72170a265c6bb0995131e35d84c689871aec26144c98d761322377c6b70ddd421604790848317023c0c5441b80e6106a20ec0730839105e0398416a19f0f7486751f980a642ca8fbc0f922b942060389080a3eb0b8c8b951f3810e04140c78176a3e3169c01b479f81d21e7a8f7c45b215947b631b86f6a3d70b0407583b705ed46160de806906624612861c58b2185)) (q (ReplayFast.packedGroup 6 0x143c0bd53e18376041c0a153df87ca1ad29eec2c504b14f6e200805d0b8526ce4d986c524920e641d38ce327af0dec6245399a70a4dc40aa939893671b0c3628d15074e1b0c35e86c11c861c4438785690ace19b44d989b127ad4f6640c87f4a7af123406e53d586be0f1a9e9c06f00da080c0b553d180e2098401680dca79f210c40285aea79b196c9e5c6db0e194f2625193c78dca1ad29e2c69d06554f0e1f693c18b2a16ba88ac6df073a1c4234cc699101216c434a869d0dd6445419546998f52212419586990dd54efe0e5932aa77b152c9de869b0d2e181c89886fca77b152c18b93b6a77710e423042818b360a0431053b98dca139a9dbc54b0a254ed62ca8803101e181a9d9c63f0b2e181a9d8c63b015a0ad29d7c3c5275b0b9c33f53ab9eaa40fc2119040a75340dc8218605208d4e9e11385b0a74b1f5c41653a38f4e0caa9d0c08d011e07d40d3539f84060f1a9c9c0cf019a024c04886a90daa1b4c9c951218db644827dac29f1f694e76049808f0a7214b29cdc68709254e6625185630dba13aa9cbc20307954e5684386fea723024c0489223011a00bc00d862d272149063149240a727189431386290ced3f2631e86fe9f873f247e181911f114dfe299937ea723100c230538f8c7a1c3a9c6c08d003602440168249056d4e2e3629094a6ef0234048830726ed4e2637a82b4a6fb0234047937ca70f1b1437553858a764b7a9c1c23721294e062ca85b0a6ff024c047855f0a594df629f81fd03554dee049808f0a6a12942975379803600b412145d18ba21ad29bbc63505694dd61b29364a6e7006c01682489097212c37552418126024492047298e522162425c72d10954dc62b1858ea6df152c28a51e78126023c8f3532580764c9403d536d83ea0f1a9b5c08d011e14fc9b4c1f703554d9e4038858a6cb1b5c377536385b2086c130536185a64d6a110c22104461ad29afc6b504460dda9aec089057a1d2a9adc21304c10c3607d83c106194d6623483d30b8e10429abc5c7081d4d560839152a55310fc29b92a8a6a7022c2338742a6a31b1c37f534f81f64d360e580dca6971a4c1e0830ea69303ec9a3c1cd01b94d16240841ca6870b441478311268318a430f485390a6210299fc59521294cf624c8514a67716dc849d0930dd54cce0379332a5a712ac96945b58b2a16d299cd32b01ba023c1bb52a7a54e182299bc67f0e56212299ad1790a294cce03984e8a663143c215532f8c0a10b2996c45f0ded48160259204a657024416d80dca65318b43104751884e12ec3a8807aa64f040c0838f7c8ea31d4409153258e621cf4412515380ce454a0bbc1bb02ee465409e532380c21704124532180c200da98fc20d053609e298ec5a326371b8c35a5319860a18ec05282b4a62f0af4106829304f54c5606d80c9262702041305311839e04440a948e188f223828abc1b522ae0502987c609261b0e1c985c27706e10c5e3fb885d0fea206432086070d2a1bf2187c317018e0c3a984c393260f0c741b853058a8a02b40d75303a46e0f2a980c6430cfd27b6101853b13d94bfe2c985b0a5df172c96dc7ed10054b3e2c988050b614b0629f858ea57714ec37b52b78a76130a954c4ab0a554a6e32086fe9db30e1c8ba49f58a7e48324f8c2db0761263e25284c292eb18a437b491586ca1bba470c3dd083121864ba8861122a15044c7486190c227c435b92a911c21bdc31c86350bf527b62c783cb246e0f1a4f1c6390ded275635b90bc938b1f5c40e49ad8c5e1bda4afc72b0d05245627f92ce910b14d425284c490c3218442192b690c3257c4f1881b10c24abc4f6486190364bbc94d87f1010e022c44289d525821bdc35286bb10c24aea442c81b25de4a6c96d87f1135a27d4043808b25b2271495488e10dee021c04489150706221414381831db14b6e3f889ad13ea021c045853725b54bbe4af86e90bed4b8e2a8851a93df1294264495fa56e210c40d895f135a27d404580890c6218ac97789ee92bf4adc42187f112be275496092c98d721bda4afd2b710861fc44af92e3135a27d4043808b25924b644e2853507f6132297ec6e509e14bee3728356a5f3151c37e52e99032183296fc4a309894ade4d6912313e94ab61fd85c29dbb1b940a6835692bf4adc95692df13aa14fc37b86bb131e140c4ba48618a6621840418087010a24541bd83830702257c44288e125d2060c76e852b1d560e5c1ca855d0142037297bc28706ed4bd632092ed25e7206c978c82b0cf94bbe4f692ed8c82182a975c59b0c3d4ba61c3853303060dcc973c6a70ded4b960fe83c6a5bf4b7c971c501131d4b8629b84390a514b7e09892b6a5bb1b940a684eaa5b7271496cc54b0a2d4b26043808b092a129496452d78a6e47b635c91eca5ab14e4969c1830a554afe09a84c8a567167c2ce8036a557129429452a38d5614a24d6c9ad0fea206495192ab257e1bdc4f686b925654aae4d687f5103218dc95589e2a5474a8c967d2cf13a94b4635485c2a59f14fc95b52cd8116022430551b9860246e2965c6a10ded4b2628c89c4935b26b4951848b13a94a7632f865d25394b1e32f80dc83f707ec0f680dca58b04c426249ada546275496089ad138a4a8c4ea855f258a14a496492c70e194b2695189d50abe4b142948439086219cc1718711258f1a8496152c5a546) (q (ReplayFast.packedGroup 6 0x4d4c39748b59e223cb403988b520b63c1479948b59e5a09b444d8547266622d245bc547266622da001c0e904da0afc3a191530e5e000c03c49cf8e5e01e245bc425139e1094039807100de134427c8ff7116e3fc24e7c07300e2268c4e785871faa058c8084f439e5a3c44039889b0a8e4ccc038806f084a3fe48209405116b134445a4f2d80e601bc0368f2d1ed63a642108f6908aa4054a0c4f2d9e5a226c2a3933300e201b483b816320e6133c4d189cf0b0e3d0a839c07300de01b4839507791363cb42a381630b1d3cbe7ed8f329e5b01cc0368f2c939f03540618493134619ec28289b506c6273a788c07300da3c4483b8f2d9e5e3a342108f331e5941de788842501a601cc037806d1fba05ac83ac3c1234541ce79e8f4709a2161c4d14f1181aa030c039806f00da3c4483a8f6b1d3210843488f6920e6124a83ac0d5018601cc037806d0d26124c2128f0d084e419c839c455202b42b40b84f119e22226a795c38310f13c462a380d50186058c2c791a49327109c788489b913610944c94f17841e09324e9c2c522d5264e44d842713a63c5c2c4899300e63cac788920e9e573f6c90749939136109c4e98f170b161624a0a80d3018601cc4c990151e223cac82d901da17a0c42795c07300de3ff40da80e71e2201c4824882704da0cb419890711e560ecc0f386f70ee6116c39992151f753cae039807120920afc78880d301a2018c01391a920ee1bdc222863b0c5a116c839828f1f7611a4828803b1e55264e4e9889b27363c5a4a5c94b05e2264a7d8c4fd09ea26527bbcf7501d201cc038901d1f6200fc14f919d10493dd6173826d11dd3c5e0398f17084e41d42298f3290a7214c8914f4588423d924d8c6350ded226e4e98f772856226c039806d1d3e108474e489ba50a122c2c585891e8a42ac03680731ea601c47ac80d30186009c31d862d08b60c441478f251eca26c4134889a9e8b034c061807100de01b42108f571e763d147a8820b036a1bdc22286370c76116c7ba85fb06223c8c04584650b8a3d8c07193fb84d24fea942c019004e504494290aaa857274c7bb939b88aa3f6c85549b1852e0a7c7a548d59362253c17888d49fc719843874fdb8052006435d86b908053dde039806d1ef210847bb845300da01cc7bc84211eee3a8c799c4550ded3cae14b88549e53060c9fc4f27a82a1a7c79389da93a7505434f89db13a63c9e281898493a750544e9813110ff21fc1c1890c93a701b403989d31fc601bc794941513a601b40398f2f00e23f5406a80c309261a4c7ed88b784da22da4e9c425282a01b47988f2713a601bc0368f298b1605aa4e9c06d00e23cac039806f27363ccc2e389d30dc217b435784ec9e4f01b4798806f1e4e5054a158f2909a6162c4d1542b80da01bca14c1db02d5509e3e8916721b21f3c005813ca82b1614a0a54258f521e241395423804a00642a08545026d508635786a909d9507e30085ff0b32170a250c087094150761658780a51f17049475415a82a1a7c28284ff132a04c4490941b87062242a0cd4130ded505634f850509fe13e44ca89b52807150496f50078886483a7fdc5c128053ea60ca8ffa9f433e8480381931f513e860ca818f1f4150262de86f6a80f1afc37e53558872187a93fc3310596455a910c3d30855440e0dd9354a037425c0c550018a6a1bda7fdc0992442048a7f9c015000a4a327f3c5930b5d3cfe18383ca939f26c42f98932935700a400c85bd0805263636c898986c61bba4aec31b281125562698fe692630f3c93f4913846a3d22477c07300e201b47ac88a1a03a09bc81d469f93563cfca0d8363114223bc7fd891312aa4004a0a8ff3092a4e6c880838712ba412c498898d11fe2624367859306361a7a4aec0d501a215ec252898112d213e44c24955a0021adc06a80d100e601bc27691030af524ae49584f309fe25aa495c96f09ea268a489c8a111de3fec00c80270492244c25b807100520064201940709fe24344e7823507da406a489c95509fe2522458c4f909fe22d482588b091df3fcc477891306f62572489c25106f624aa477c8ef04a2244aa0bc5412179505606a80d100e601bc2c094190afd3fee06a80c31ff550262c992ff0d9e44d2825c07300de128c276500181aa034436b94149ff717d42494ff381aa030c2f984929e7f505c79f89ab00e601c4037904b1fe6400421283631ff622b449785f32811506e1b289aaa09726ac1b2941709a63cfc82588b709f222b282ec5412361412e03880732096034c13691a320b93cfe039806f00da3cfc2698f78a82f26ac1b2806f00e613a44a7837b120526aea0b89aa9ff703540618492935701bc03984e900e241b47fd904509a61bbc36a86d9126726ac49982511169506625584eca82f035406886ef26ca50563698580a207440ca09c0d5018618cc24954118032009c31b863b0495229e29c818303512286453837b1141503e1cc83c8a81b14e437b540b84da09ac812540984a225caa03c37b11f55016039806d1ed609b482a5403803250060138248a7370354061939aa7ff18ec881438d836e0e329fec6e524b14fee15f824c8e331c6412a53f9863a0dca9fbc3cf084210229fac20b27e70b3412a53f1a1a610629f7c48108314fb62d08626a7d717849ad53e98dbe1c3a9f3d11d04bd4f9684b80aea7c7) (ReplayFast.packedGroup 6 0x185604280890c2a247431a86290c62230448c8911255e208c3cd82a10466228a30ad24b2052208c3cd901f0c2a21828cac6410cfd407e814881b105618fc33f46158c2a18ec46046158c2a248c451808501120a84119901ea053185481489228c2b228c30a91eb232a18f494288f10d8a1bac421879924162464320863f12522184915c6db2541482e04280892455465604580850112465433f860b118220ac48c87990c56482a942d1eb011602248ce892925da492e3168918a45718bc31588c12417244411982a0a3d7207442291eb0dd61b144784615810e022c47b86151232482c40e8821103621143fb882b0dd6448c33f86970d7a1b0c494863d120a1c342b685470a362422905d2af122218e41be88c0a3d7207440d88451056448c33f892923a318f48cec39d27d140a604593b3255e218480fc5f112211856451808b011218a4317862b061e230448882450466407c30a9028a32b18e431a862f1222247448c92af103645c6415867ea2d708cc97f516585a609928a5c23304e64bfc4028784a23300c400e8248a1df0ce413150c98426098a85fc0e90e3141de89d8078a0e70f3c2065071a45605ca82cc29323d53fce23e82dd0c3619ca38ccff30e31413e10793dca077017409b503387060e145d150158a761312808c7f30fee1f5c42e85b10d2a1c02806cde71bd618fc6f84de78c8619046f35009a74a19fa7ffc06d01da43227fed14102813fee10582cb04a53fde252852a9fe31ad48b18feb8b4a00da7f2c3d521393f6e2ec93ee9f7f186c9544f41843643ba450c8a104da3d027dec47b0a4a15fa7dcc62d0b4e10dc30f4fb39f663ee450e823514593ee61188233148d3ece5018a15046e28127cbc53f136119c60ea83b08cdf19bc06d86709eef0a1c1594f758c861bfc42c87af10020ccc34e85ca9ee3164c97f864325dd3d1e16982609e7746540bd49a38eee1dea4c2c6c10b264f3c37548b5916a261427d8980916b140427b89a2848f171c9f9413b8276091c212806f00da108445a8f3a9e8715140d74f278332062a788c6371d3f1ae484649ab84164fea4d3c50b0af5264e0d7818a929714940c54933836a03ac8a949138486170a477c443258523463b087bb071922c686d8410913702140458fb2848f04ec212889b0276134c123811d135622c42c593d303ee4ccc4a7837f10f122c606a80c300e201b400c80270926234449589a3130214142a084c5136a132c35583630be60fec4818249116224cc48989a691a301cc03784e92806151c793444988921bda123c06d11360474037816e834b070c26b813c8277226c037813b00da04740b7413b9d3e069444d8f7511a204ec039894b1f720384038903b048e1cc48d08ffb204d091e070807300de3fdc038903b007a1cf404c809b1ff6064c4779027201a0a6c7a3904f24960db41989058827723447ed8e9f1136069478882471eea04ec7fd88ee8277114c22080e91fb600f403c872f0e621d6439e8ffb1eee0afc09d8993241e42e209dc0730132026c0c98f2d052e04ec804836d2045264e03980631f7e3ef40e19352848f03a401e807300e201bc00c80271fe209b403c87310e7a252c7cb809b05220a7c1238fea92973f6c06a88d588b2452a09dc07300de3fac81981030275234674f81a511363dd4039811d20b6264c2c6858b09964ccc7a1868d0c76080c46a894b09ea23424a5c4f512953d0e4c9858d00e63d0a4c9cf752826264c1de807300e201bc82d80e9084e3ff4824907104da0afc8e8499380e6264c7b84f7581a641d2189c6330c760c4a7b8c6f701a2030c2a291649e8f01cc15f82cb058a41641b6904e9e87264c37b48ef9eea01cc4778f4184d6409a79ec10322e13a7e4d5889a834b01cc036889b1ed63d0c0d24753832a038c04c430d8dca0d720d2c06d00e6034406181a5096e13fc25d85031ee61d4c4d5830d0a7a081c1b289da935701b403791188ea7069425b807300da12ec7b98545061b26ac039806d1d3e1bda0d2c06d00e601bc08e80d1004a3ffc1868f25034a3d040c5819902d506960368073023a3ffc1868f251d3e030c00c81a5015e18ec22c86f6834b01b4039806f1e7a040c0dd813d0eb644dc1868f25023a0634091804b1ee605ac22f806d00e63a7c0d2430d80da01cc0378f3d02060c347a081bb24163f92186c04300da01cc0378f3d020601c47ac80d301a200940c5818d02461d3c3a987590e7e04ec09e8f71016606d41b680971e8e3d7c1488297061a3d927ffc07300de22144c084e90a8e156c34f89850a0a26527f2c0430326048a7eac7530ed13ea629e920e9ef3010c0718fa89e87226c7a1811d1ef201b47e0c06f02d53de6036807300de3cf42c584d11ef13d0e036807300de3d0c79e4fb18d5e13227a1c4d109f213f434f89da9e67116490748278662209a797c6e109e13cb614f809a9e23117499642478b82091a769c6430b9122d62298f2e913722d444d845300e601b445bc8b71ed6109c83348b7884a10847b4489b916a14f445a889b0a8e4ccc037806d0a82151476988b702d60d9485f4ed3a84622d245bc92b1f62260245acf2d084a3cb40398071116a109c7979048916b226c7888f2d1e8622dc039806f00c6009c45a8ed31f823fdc21380e904da0afc7fe8455251e42b47f58fe5088200fc0dc8fff00f2)))) (q (q (ReplayFast.packedGroup 6 0x13dc2738c8aa9873294668849925da20843fb85130aa2139c64b549b9946333c65c84990b2a183441087f70a2615442738c94a8973324641943389ee139c6494ac7a89650cc56383832913526c54c4ac7a9120e0c5658ac9297e2b1aa44d48907061404a47cabd277a2b82a44c38315be523c5685433a89a5224a1954c190861baaa44c38315722b6c87f8ad8a8975224a258c7b296352c4644544ba89632cc6588caf297f4bb435f920aa897512c28094bd994a4ef4668544b9946333c65c92e9a5d25232305c60b0a7a1bdca1a86a107561c3423e848d2975182ea1a839914da182ca5e9435074e0e64214944b0e1a1af436e838306f6294c5378a7114ea0c6c24b859510721fdc83f9450a897182ca5e943507560e6413b842908fa52ec05280ff0572089c1c1837b289629d2305d4bd286a0e64a278a6d0c161c3436e94188c1750d41cc8277085218f430592f3286152f6a1a839910d952ee21f80292655222e53f888aa9730e1c0ba83728fc31f8425e54b786f6359a9ecd3d9291952d61c18acaa9671b1c32186fca96332149de8c7ca95f165441154ad846a4bfaa47c5950c1a0e0c410948f157552ae65e8c8928ce31daa54c6d51229529e07f8314a94b0e941ab4a798d6e110c37b486d94f221b2a50c3832941528e1c18a7b86f629eaa50c37b14e129fe1c1837b14fd527e32086471bd152761b281ef078d526e54b8aa3277a2a7a739c6410c8e39caa4cc6410c8e3302a3fc6b70da61c3423e843f07c60f94a3f5007890e401aa4bc4fb0a0a36aaa49d49318fa525663284f918f1524e47a8c8d292313d4635548f8fee523624c93b6a91731546288c5718c243fc6315489990632846568cc9199643fe24c93b70d7e43faa43c037064a521625786b4a8cf1654a3393c2a90732b42808cc8a9034b2c9284e338aa238ca97ec4af02a24bf2a3fc6d30d6a0da4388547d87563adaa3dc38314a551e62a58852a8ef0dfc52250078d26401aa3ac7d72785401e0318283088e0ae4a3a86b9200d51d621f947380420922a38d29721ff43fc37552e98b2a4ba43fa509b84fe024c1838487087e00a4019909b088651be37b86a7091e48e41b9509b86da062c0e383c880c7426c0314699846a1a62a36d07102e151ae18282b8a8d3017415c5467938a1832a32d1b90571426e29b8183213614aaa31c4070b91518610a85c280c7018ca304ded882e17b26f3cde71bd9518629b945f8a56517635286f6a8a713fc2798dc2a86329341bf8c5ea85f4bb4320881910b61bfa445ca5106fe318a443c3ff10d709042e1406390d6018a440c845224521ae1b685370dee1a84388836f28a6149c2188277012610a4246943100de01c4039835d09e2122c35c86b7285e0e0c4438881112e222c448887910d6165497686bf092e0c6ca2dc807103951663219350a8af071c06e5455a4161832a29c5270a6e10c404986f728a61234a1854538d421adc0378073124223fc27884f7120551461c1837b14e5513e522837f18ad3ade965871080c714dc03186f690ff0e0c54c40638d721adc0318431012621fc75b515780ce455aa26c3831539512e2ca860d203f407c40e544989fe1404548544789fe14046f1544586f63562a21c4ff0a0237baa20c6bf212921c609d8870a87f0dfc523543d827625a2536d43d07060dec536543d947e0dfc628486d94960dfc62e486590da2192a1dc4f91bfd50e627f84f31a9d50de27f84f318cd50d638987110db63fca764c6d30e213b0e27f850109e6371a031c4470a4e14dc2188093052206241b7836d0dee1adc35c80631d6f50c4247860080c71a8435b801900de01c4039813706ba13c4220943700c621d61c1887480c701cc038806d00c63adc761811f027650d2761cec91d863b1475e8ec71d1a071402382cb08d6038442a4eb780e201bc75b8ea71d523ac408f833110d550dea0c88fea86b01c4037806d107621ac74d8e9506623a3aa19c383158950c613f818701b950be43a838311fd21b61c1837b10d929e61bd838314f150b616e8674a8570e0c43854238d7e1b1462654198a0213cc64b48fb827623ea47ac4ff0a0231d2432c86506fe23d27dfc47d1f7d3b4e3638ed2a82b039c0f2528983864a227ffc08d1ffd3dde3178f769e5b011479653bd8c824ef29f1c1bf27c54eee29b93baa7931aec9e452c183ee4b029abc46d26ad4d3e16a934e82ef041c0bb541381fe465a943c043250d4b8e24e92e2a8230b1c13c484781d6211a41fc2c9107d20f6035883c907700ec41d53dd8a724f727fbc5351fed43be10e90ee9f7b074c7de494b83a6252a3a9c0430ea50a063178280a72314f49c85405871244328d4c1d923514b4e29c92d2a47f073491f482581c22092975c62b25d549e60e99278a1eb186487a53fb8b2e18329f9c5c70e314f760c1852ca7a7060c9e7c52b0d660dda9cdc48305ba037244ec89d0c294cb61bd8381118d4bbe04589af20fe271a961c6ad06e14a3e17383c8a50b080c2c7488987062222925d24b11be18ac471524b8c7218bc4f2520b903a47ae42286ea9fef060c7fb50a98426097a44ec637113a18ec1c088de91cb0e04472489d870218ec31688e3255e165440e87d710462272814c31d06a9208e11a85b08c2b18cc48e86150c76208a80fc7d70b61208e46082ef11451e6e2c781552151) (q (ReplayFast.packedGroup 6 0x14dc96493ce8d23111c34882b4a79f024c03184310a6e4f3ca00818710ca46e422382b4a86b02ac15a54018a6e10c404986f7060e4c6435286a705660ad429583710156061c1ca940101b92466444891890f74a5c43d4e23818a388aa19c541088211c426184a7094a10fa97ac6d50bd94afe064843ea00f1b842f64f198aa2144a563cf19158d39ae238843e9c5303641d84e2383160324019843e9c0f15347144db58a820ff495f49f9827625f24bcc13b12f1252609d894892ef04ec4bb47e58a02363a305c1f50791018e305806304ee10a43f2900713f2381c6da8e2325ea39ac1bd94bf1ad94bd67118db51c0e27e43f28277085250d440594d906f6358ca2a8cd49cd70dec6b44e239b6a381c4fc87e504fe09dca2694d9015a53742148e6b28664a6471192ed2999388e21492991c4607dca734e6b9cd60dec97a8d8aa89b36d470389f90fca0a0c13f90df04ee10a4a1a880b289a5364a3794332532388c9d9860d0b221404734825f14f151c61bd8d809cd70dec6c34db59c0e27e413f80ad29ba09dc2148a7b291239ac6da94bf288738542828db89b6b38442828db49cd702b4a6e9489085239aca1994cf25da39ee28085031bbd39ae2148e6b297e14047284e6b8a02393a711c5011cd5381e4fc87e504fe02b42a294dd1cf6381c1bd920d1ad5381e2a2842914f64834a448e251c46381c9de8e129cf7536473d89f90fca09fc13b8429288651fca19947125da0dec94c8d96a99b0dec6cd547f86f6361c6c08d8b0b2a4bb440e87d710462cbaa21c27f04ee10a4a3f8d89286618342ca8d9986f6366273dc9f904fe02b42a294dd04ee10a453d920d2912510ca1994eb25da533473d54eb9cfe13fc6fb54439cc64bd473353f986360caa4fcc7e513f253aca5b87e513f253ac13f80ad0a8a53740498501288607dc9fc54eb84fe02b4a6e948929d653b670785051b6553ae05694dd29125342a73c54501264fe2a6ec02929b927e63f2854513f2483471049f984fe15144fc920d29cd510e1bd8d8e93f302b42a2920d13f25224a218e78a9d312b401b54e786f63692a72c37b1ac5538e24585031ba951c61bd860d0b2a366a6d4c37b1b5151be1bd85011afd3adea378487005210fa6c4c37b1b111f96a6c827f04ee10a475b87e528e2538ca72881b286620ac642948f191153963068595197a4bb465c54e399464bd465354e1901e20a2a19c0ad0a8a024c21488210fee4a5c0ba8471087e00a4a19548f8c8219f2a41c6cb07121bfaa38c0ad0a8a10a46508c831996483466494830d7e4da40ba9470a913151404981fd27f312340d5817d22b11f9675b8277085251fc9fc943510165224a2687e518fe321ca2a8c3c8fcb1f94a4794bb8a0232a2a47c5950c1a20744228501270e310a3f2c499015a151465d85950c1a207441087e50fee4a5c0ba81ad023a12f41f68c74a91332746528c4128ab16543629454a86b09fc0568545012611f421f802928660db4a1a5433835603f40f480dca7f33adca3f8c8319924fe42809488a7f3437c23e8ff3087e1b6c1f194329d6f09fc056854521be09dc214920d1d6e523ca5d8c7f18f6322447f8c870b2a51bc3068c51104220643fb885b27f2122c63e53f98a964b6488b940502ea0e1c9fc8c3ca977122c2a2920d015a10a4a5d849925d2532c35f8501195224342ca946f0c1a207441088070fee0c6494b851302ea15440d58373191a072ca6983b0a5d332ec66892e9196152ee2a2920d29ae3292a47d48f19053ade75b948128fa0db4a5e94baa9bb035421f5483a906320a405c3a7101553662a292c8a97b03f40d554b5a91a152ca58c7f710ba1bf2a47c545241a122ca41546f8a8a024c243848f28de05f406e5489995a513684686a10e19512e29e920c90171b7c38a47e78fce202a53cc6db0bd9182e0318429200e29e430586b928965134846948f0706522454e548f98f652c4641544d8d725134a4794bd29b242341c194b529ba4ef4a6fc503150d53762808ab2a9b30e0c56d8ab921fe423456254bd8d72523ca5e908d29b1536e524837f18b55366a6594d7277a140c63554d78a02326aa65c501196552f635c908d2955523ea5e838315b2523c8468ac8a97b3324a5e908d1961513635c944d29960e0c2818a8ea9974234a65544da89a3332a6ad4b31103220442c54b58a0252d2a69c14d09d1534628085031bb1533e28085031bb5533627f8df2a997333c65790ff194553261ab94c7839e04440c554c58712311aa55ccad0a0a31c2a25c6b914f64234a25838306f65144536850114f9512e53d8ac714da1ae48468a7b2896528e2808a44a8970dfc2808c5694f70e64a1a460b94f2401c13f806321be10a430594ab14f53c661c1837b14f92b1e527837f18c12ab6a51943094f709dc563853d21221bdc35386a128962ab453d8f1907062a84a5f8aa29e331a8478c838309ee140c2738a829e331a841c18abd15c2190478c855109ce2ac253dd44d14f60e0c54f4a7b84ee0e0c56f8a7b15a22aec35f85950932183440e8821100e1fdc18d929714ca05d4a61c39327f152ae23e8674a89b0e0c56e4aada89a4244a4d838309ee139c556549b87062b62a25cac72122512ca4d8c89190a52fc643549ba122526c84894c3298a52ac97686410d7e208440c87f710b64a5ca5c86fea98b) (ReplayFast.packedGroup 6 0x181c63c863d23dd018e45f85b518f631f4644854b00c610a42f794f91901018e2da8c89190e1afc6288c7f0b2a018c1be8b9280c718d43488063015a0adc1139094a9f3541c8989098a9e7545c5cf54819b125202711c8bf1b12388aa40c6312aa528765108a1ca8fb08dc11a8ae6943b53cc50e4a2186f60e0c5104a2d870628b2711c3990e264b0c23e865f2ab210fa2dac8bf0b6a3624a6e8093090e10fc01a8e230cbe0a3c96183ab235d388e45f843f006a16d46c4863329ba024c389870d07520eac35686a101ba0a3c84b8e2306ed362631988bf29ba024caa58d8928fa52048dc53df87024f661c18a308b6b18cc2da4a3583ea06ba2dac5b5146a1adc9ef93d9212e53e29ecd563146b122c2da88bf27b228d2a30c59f28c128d62148c312aae547c51a9556aa3f547cab3c3811835555e6078381194130c666583811861547e87f94d9870230ba9ecc8bf29ba024caa58d8900c61a4437b86a706ee05f424391b8946b332487f8cac8b6b16d49ef88bf2ace17d4a2586b7212e10a4ab48a3529b216547d9951f0b62200caab955c946b29145288a4327b228d2ab4ca2d148d559e2da95638d6e1bdcaa5c5450d212f461bd8bd0a9b30e0451b45b5891616d241cc061080516d69ef88bf085216d435c88390dee1514a6c954b2a12557487f8381145555761c08a28aa97290c52790ff1489536651b838114a1535e4219122a99709dc1bb548b90ba426299fd33f18ad426632386c70df920e62da94d90d2116d69ef88bf085216d4a4594cb2132535caae9563093220e41c0954a907316543fa87f710324a641c0827726122eec18d86cb1071558e1c08c12aabb0e0461154d788521afca6b955d2ac61654ab2c38123ae2bc2aaec5012aab0e0460554d7a5d243fc1c08c16a5d30e046065099a99610a484c8cbb194a32c49748595093252342a582770fe61fdc984885d1896443436583872aaa201a84cd0df08525574a6b9563148a42642a286f70d4213dc2738c8caac712642ca86bf291a152c3f987f50fee201c40c885d06324a649869116aabb10a4aae556184664252aaecc9d21fe32a2a65d4cb2aba557e1c08c36aabb1404aadc3811841522e2da88bf29152f461c08bd0a91710a46cc948b2ab60dec1c08bc721fe2f42aadc37b2a0b0e045e2548b9d6e522c99f90ff29c70df45d1533f86fa2e6275bcc5506fa2e5a6cccd991b530dec1c08bd29b332e941be8c628b6b16d41838d889b274ec413f8eb69b131a4403193b08b6b364c6d4933f2a0a22fc214869100c602b415b82271b323624a4687f30fae16d41bd83ed1ab14cfe28086bf0d22018c05682b7044e4cfca71555586320dc2a82c37b1b2135fe1bd8d7e9b53364c6d488f5196136a635f869100c602b415b82270a024cfc6544d93a99636a4280837b1b25532ea658cd0a7bf5554a8293deaab300d414755578fde5232aaac18d0d21554e4899551890e10faa82c3832a09553e0ba8374aa9b00c4147554b9826523460f55478dae1ad2a82c18d117e10a4aa58691070a40cc5d295472a0e5412aa5c18d0d220e142818b90aa8f0e1441087f70916551aaa4c31906ed551e5cb948d17314f3e0c593cf06e922fe31988beaa8b3e3c26b8f9296a708c45a9554397260e1451f554187324b0aa9fc6f5250954f613b9308aa770c7498483930db20d847a08354aa7308d457e5537803e45f2a9ac385147154ce2a686fcaa630e14524552f870a291aa96c5cf04a22c3aa94c7ed108154362c994558d824252a27c31b0d9e1c9245fd529117e14dca2794552a1954ae2cb864728c554a61c1944f117e53eaa93c5030a022a1aa8ac6e306b122fe29b92c9117d149e29386b4946b541c2f98a48917f545445f944f0a6e515451a552597a2548e1c08c60946b14dca918381241a28d2a91d20d149d548661783811991547e2ca85f30b622b0c401880f2a0d54761bd8a46aa2b122ca8a88bf0a6e513ca2a83812a371404515551987022f22a8bc37d18b9545645f848b0a6e5154a515513814652f2a81cf41205122fea27838329ee22fca81546785ba0dc245fc53708620e14a7986f70d4a1a9c2958187012622fc214848f17220374a338395261553bea778c62aa231b4c3864a218702288250eca1d06fa28eaa87c6c10dd554365128a3eaa172fcc1c08c82aa130e0451a53d38a724f4a9efc38329ed0f8e1f193de922700d40108912aa0f165c3238606aa0b17cc5ce5503870a2e6aa79c37f29e554061c08bf2944b0e0451254ff86f653f61c08bc0a9f70e145c954f994960e045184a2d870228b2a7bc385173d53d61c08bcca9e70e145c7491387ca0f5c48954f18a022972a77c64718b553ae1bd8a44a9cf0e0c62b4a9b87062a6a53bc37b14ed533e29986f6a99b1ab487154c5874e522636f87109cd339a42798e3ca8ff0c7498e546fa98a332aa2fc6b306e551560c1945ea89f14dc03193d30d23110c34853cf831648f2961d2c30e211a462458690a5fb13dc5534a7d863a0e941b8469194fa018c97e81d10d220dda97ec3710d231a9c3484a7d80c629f4973837694fb483403193cf289a437c0c58033064a10fc1b880db29020ec497e8a6d289e5144214944f06f60e0c53f8a7d21fe29c2a27d419289d513618382b3056a121c22782af087e1a9c019837728030dc40e8818aa79f))) (q (ReplayFast.packedGroup 6 0xe045ee5519ab024412a83d6192a0d4416882951918b1541ea838c4eac770df4b1cc37b172d5416a828c54ac330decb0c562bab62060cb155637a9ea53ca607cd8506fa303ab1ad4fd18a144161be9104ac63554c1bb80312c6158ce92c841eac6300d425a8220ac5f30341be8d80ac5b13cc603562ba6ea56cab14c7f30fea211440c86eb0d2a1822b13c0db05ba589693a857b0e25588e17882ef165d5886177867eac3f12b435a561d8c824cdab0dd1370f9958661be8b90ac2f2fe4aec8baa95df0bcc57749f186ee27c41b9548b8fee522a9d1d3a310ad58563f68828ac2718fc73b530f905620a440d90870dfa1c0c34a930eac23190436586fcab630e64ad85559829a5562b07c20d0e3a1e4413c560d842a56d2b05c35f1db9552613b9548a7ab0e4c9ea56098dba569ab03c35f2c0d0c360a6830cac0f0e4c9b65605a6123d0436f9592a6371ae42cc931aa6df12649b756038ada4b4a953d2a70dd555be5e8956eabf353fcafc5383a706321ab00c38117c957fe1c08becabfb0c8c1b84f758d963dd2afdcd2f09fe33d2afbd5f71ac157e65c9837d18a15206a408c75196213fc6435481abf223d4a4055f998d6140c63e55f78a0a3532af8ccfd0a0633b268bd175221a345aaf5c0cb2b15525e23d85809d8757c447d4023811e008cae44df99bf23b0ca4b95eaabe756ec1b84e39804e089414480dc9bf337e4af98e3881a7034cae14df99bf2384c27e8dacabeb0e04ade55f389ee140c6de55f186f62522af7c08f019603341d895c8abdb023c01695529c73377427a8e38abd7380c27c8db6abd31afc36286c11a81579eaf3850509f2325aaf3cc752bcb13ec63355b38da60e64ad39101090615ec06595b2abc711ec23e9510abc30df45c655df8b2e18fc30455dd8d8a1b0c61f55db972a0df462955d98c82575e36590ecabab574c65385491931574e2a6854b19155746580837d15c5034e069828eab9f32548ba8cceab9b2e841be8c5eab970dc41e482d101e20c42a04c6b9281157261b98375012256eaae3c08f01220dd2ae2c4832181570eadd80372b830604aa955bf819215eaadecc132306301aaddc323064a00da92ec08f24b903b60f981af01da05aa66bc6c50d86335aad8c37506e6024435695b0ab73036c0648310a99b5334ad355b787320f1a735ce6b08c156d6168828eab67074cac555b1873243ec1ba95af85ba1c3aad6c6c30d8a3432aacc31d074e1b7caac835cab5715ecad4c4830e1d43d61b890f50d6944e6091913903c9569e1cc8710ab4b1904a0355a38702307aad0c54329ed567e8838c08ab3b165c323930f26a1553e34b83870c12145413b954eab3707e41e45599a6121b8c7a09592946b04c451a559787023042acac54d1add564e1c9835f2051564624a84c2a3d747ac4165337a66e448aac7c4a309855636321867ca59318c4964558b81ae076487d51ed8a8647b2a5bc277296d090e8688242978f0e041bd8bc69e33127478c55738db20c741b88f412ae5544ea8980dcab130c741d38372ab0f09dcac2c31d074e0dc2ac1c6d50a8a060c96993d3086a10c42958f41285a1abc6f655818d7255fe31b9096aafb00dc1918ff0aa074c241c99502aaf7101c76955418702303a53dca7b2a8155e631b9260aaef015c05754f586f653d2a7bc13109954f7e9ef94f6aaeb18cc90654f7a9ee292a566c3831599381e2a58e06aae70d8c8144af1846e08d457855718a964262ab7d4e318c155b637185a50d6955ae11b823515f52b5e1c18ad6aa6354c45ce5569974a558e1c28a50aab33d041b8555386ee0dcc16d828eaa1308d457a550787022efaa7dc23715dd53e603194dd8c664982a5cc31d279152de1c38374a8c3154471853cfa2324f3a819c6b106e1293e8198a4ea89b0e0ca84509b84662c5274fc6e10d69388e1188b6e9b270c74489c3a306e122fe29a84a500c2017426445b5a972445a031c5b500c6320ca8085b500c6320c45f8d93296d1a46318891280c7018c2fa909b00c616d4348944d1c4617cc74f544d8c66018c35b90970b6a29b284dc6332ac6018a348c63300c61adc84b85b5147e1a44a7d4e9f88523a7ca269507103a1f5c84d544d87022fc280dc6472a0e44c49a84e9f87022fe21f2c6b7063a1b6435a4063917e018c1f286311b26554a6c4d461051d0f9603185b5117e53e46c99383117e18cc6c985b507ca11f421f80350066362406b839505ba0dc41ba86a72035362614793091d3d0f9645f86331b26388c2da94dd21be024c2148471091e110c21f86f7006a0f9435386a1289a0e541b88f411b11513606e828f072e0dc274fce9f0d8a1bac421880521370e045f794af15d536262f68d889b2718cc6c9909b2899364e18386331b2553e62da8c87091631f4a40c50518c94e0e1c08bf6a41712745f44b53846e2d4a74fc381175536261c08bf924162fc2031c5b5117e018c74f95591ad652042da94c519aa4f346b285970d8a358c6c4938317813a7e2da88bf1d3e31ecaac8d5f1ada35842a584290bde53e46b24e9f8b6a018c74f95591ada35ac35f859523ae2caaaacc37b00c5482e35f920b2a0d552e1f49092aa3f0c741bc5517864a0dc2849d09327813a7e2da94e500c531ee3188e9e80c7122c2da8c87117e31ec2148c7d00c64f3464085972a1e210c3f8881b20fe) (q (ReplayFast.packedGroup 6 0x53ce60b838119514e569ca88288adf018c2b794e1983649ce1c08cac9cfb02fc3fe85528adf15bc9ba8e7ca0130e046574e7385e640249c04c1d97fa0e04646456f8ade39f4ad9953b00c61514aba94f30b2a53ec60e8b99191a32bcaaa85510c820a64a708e72983b0e045fe8bb124e63072aaacc8d195e59842a89538a9f7555464d54f398420e04659545b8d9212742a893350e0150e601895c0a4e71b2424e855124e54cfe392880327012f360548f42978f2f1c99f456f8ade2f32739cc4319665844657456fa5a6151c34f81830ad6580c29c856f23d21adc25581830dae4d7c29c91e70a72060c21a9438979b060c2ca80631cfa54ecad894992cae125435786b321e657b41b983772aa60e1c1cb839504ee3d0401380dd08624f742a3848308fe4bd47398bcd2cb234c471d8cb30e06207273ec063178e516a739ce732c2639f2a70d1312cb1516e031933ea5d308d4a7d470386361b44403406380c64dd438152738636560a885cb090d9608cca9c4c2784664e049d282948e07018ca9d962b2b021c0c46195cf184e381c618836503ea0f2c1e382d5070e1c0442b87f122160e045ff918302ea1514aba90f30621442e647918302ea15140d4813109e631fa618d2e91939309e031962b2cae1aac48a48c3984a0e0465e4703984e58ac031953b0d6e15143818c310a960d940fa83c707960e1ca7988570fe2230c1c08c03230605d487992729187324c8c181752216516a381c5452aea309c031953b0b2a230c2a5836503ea0f1c1e5838705ce1c0cae996610e02216c39591952aad1c0e1b281f5078e0e1c2a585952a7659341c08703180a2ee4a7086c9093a0c6c9b347038c8253d4381564d86ca07d41e383870a9654ecb3094f50e01574e1c08235064e2be45768ae50d92598aac1d3672c21555e5d08233162154e632086fd29eb45bc9c048c39186309cb15857900c65604a7a909b06ca0914817509baa720e0484d5539aa722e92a7ac5492baa0e0460454f3a2ea443468954e1a2ea443468a4c27ac56230c0319557184e4eb4a4cc5452ae9309e61391e1870e407e1b2936c984f309c320901f0e06216c39591e0a75b565c65151e186ca07d49d683caa03f47841c095d2984f30541c08ca69187018cb1581832cae125435786b3094a57b41bb83732aa6009c1cb83871e8209dc0c185392a7643ccaba932b08624f742a3923308fe4bd4461901f28b60e046018bb72b06309c364831b10ae164c41a545b992613cc641501f979a19043239499070230a25e6d65922621c0a461cbcd118630c25e6cccf070230d2461c59511860e046168bbd0d9e18fc18d945b2cb1230e5d28cc50c7e0a54a709658853b1a5c28a4063ab0244142a2957500c652c42a2957506fa0dec5d04063a9e6018ca7a8b9e80c753ccb2e80630a961a7c14e8bcd0b2a19041bd88c3203e1264b2987f110364dbc304817504ee59341bb8b8d06321b2c41a56539056215c33f83b50e05407e320854506f62e4cac792df026a407ab26c6d7063a0d8c88d8f4106ed553e2a585950c821c0caa786fcab2b05d428a4063853a018cb1c94f386fa0a76b2e8bcd00c6441ca82829d2c994c3e2ca836328fa2e9c9c086cb063644d214ec29d0a9619041c0829510524c3c843831d2c2230e280fc3f50cfa56ec987429d8702317214ac5950cfe0a5414e901f2cb1417e1c08c62979b417c0ba85452aea018cb2e8bcd29e654661bd95cca9e70df48f096392a320dec5ca4bcd979a52c6b298c5e979b5654a798bc3178a52c45e654f3ab2a592c1c095db29e652c636491830c8252c2b25c38118a955ce6d48c62aa331b248c187f710ba50148ba86fd070e1904ab98bb6a0bf417ca8c55cf8d921b2c6874d9b9b3655261bd8cbca0bf58ac03185792cba592c82f51e18a96478282fc5452aea1adcaea905f063a1b64ab99631070e5684a7983e92782200c84395cf0c821c0a82fd5d50a8a55d4b2f838706e60dd418c8323051e0b4416e966528de55241c4905eaccb598462a8c5d1872317c62985952cc7584424e9366acbf57542a2957529e6597c1be9548acc31b243658c3eaa9316545cb8b8d17422e5436595492809597e2ca8c551872317c62986cb221a5526320849d10ae206c41a95492cb156562a59594a0bf312432082f120bd5976b158d98acb70e045f0564b87020decb2556598b2a1822b25cbc309f22efaac1d175180a516460040638a72060c35b80630dae479c96984ab0a8e4a4434f843526be50e6b2595baa6bf4d7caa94063830658ac03195eb203711d42c04063830658acb2b86b3094a14e41b983870a5a018cac18539030614b4214901b09e6576c1bd9438a03753fc80d564b825e02a40d6501b9912320c80d8c80ab1714e40c195ed13e207a4ac5964aacaf060c94892d5086257ac2c0564b8a5a11440d5562bac56592ab2acdb507ea56eab27c37b1b2d592eb25837b07022efcb26910709f22f0ab25d64b06fa2e44b278b93220e13e45ca564b989e592c88384f918a5594e1c08bceac9b59345e05651a74a1a0ab27c4ff1721593627f8bbeac97313c27f8c50ac93165c367863f2c8f09442e55645a202120c764564382b205740d455138a8a590caf6955306ee0dcc01382db0756544ab21c571086214b2b20c47b0af558fe01a84b48fcf12f43f393c0ac7b) (ReplayFast.packedGroup 6 0x18c11195810a024022031d5810446018c24f42238e06538411186b30e12304c3fa82990e06088c18e8319177616541c08bed1762302c61086c5093220d4a6b4bbb98260e0429c82230d66060c297842905324b542a387f50e0630845dd912298271fd43818223063a2e6462186c527151c0e11186b30e061c262a192c48e071c0c3fa85012a151c0e384910718261c0c2ca82990a020e045fc86bf23ae2baa609c709220e1c0c14c85011726322435f90f29777210c420881b210e4a64a5b91168e131c0c38480632bcd1c261c090fc8e071c2438148f58c8243b2384d1070fe91c0e3fa85430b2a088c18e83190d66018c8bc870311ea2eec6038c130da2127440387f30e1256f247ac06304460c6418e85950fea45e435987030702150c6258c970da2329424e88070fe6460c384c175026245fa381c1832b62595a111c70311ea559c7f585950e121aec61b88f50e06088c2518ff715e2522ca208c2084473fac2ca87030e1230dc11188f528b64c24b0282771e82564c35e86e329162ff46058c21183215443238c1b0df9522e1c088f4a8b71654ad695649fd723d438180632b45168e2d18fea8e1323d438195670b2a1fd447a87030e121afcab24709853223d4381955a8447088c38448f58e0623d4656490d83060dca47ac703173223d448686bf2717345c5854ff18aa216d2601c3e92b21243647a8703287257b460186bb0a862434659938b0dba128c96f84c3026a0fa47f8898519554e2e64684fd18d530de3818bc698071c0c14c8cb291eb1c0c0318cb08e071c0c61b84fb0a0223d41c08c03220e2fca99ed107180523d63818501186e165447a86bf23ae0e0487e910715d543f628284fb17ad23d6381850509f630dc47a8381220e2f5a872c37b07022b9a61bc70309f6140461b8c93220e320a61bd0e50e061afc27d8501186e018caf3910721e7345c58242958c820a52872c06311ea441caf34e39893216d642188410fe2421c2da85149a2f1654ab04c37972a441c5c948cfa63a55b4ae147038fea441c467850b00c645e438196052612530c7a081752b261b8c61b854b1a2e38e43fb95f49c7321741c08c2f213230aa68bc54b1992325c661948b23051c0e46787f500c638e468b81750e06152c64b945b070e0dc413b90e49a2f152c1b98377070e09dc68b885921ca0e046178bbb180e165424e938aa1cb3324625859521fa53746664e39a2f2233c3fa80631c7243940ba8703ab9e142c24e8702a1cb150c6688399026207d40d794dd2b9538e68718c37aabe3342467c063119e38e41118c369fef0e6436e90f524e9088eaf6818321ca554c1bb8f41044538e63fa80630e1230deb268c12919f1fd48838063186e060c467470983061c2261bc7f500c6233c384c3730d7612947fb96570e124d7a47ac7f50a020a6447a4bd18852144a47acbf9070232223facbd100c6584c0319525053245e447a8c37174630bc2ca87f50d661a9c18e8bbb1c72304c24c938b0fe6207442c954f21e538e60318c2f0b2a30dc0c1965725aa151caf5856b1c720dd413b90fd21e748d46194e3991d6239c1ca90f301b91fd60318c2f186e38e460984990a964cf40ba936f0fe61fd43fb881910ba5674615938b2b322eea9c5c31b0d96201a99ed4c306e62eec1c3831b0d964d9c8864e3980c623ac0c1837721ca554c7a0962d0447060c1bb822306e60e5c969856b21e638e247ad5250702018c47a517980c6548cae94c278c82309a898c54b26de45e488650fd8c82584460dd1310c110a66ac0829929e6306c28090fca4e70e0464750fdab020a64804cbef070231fa60ec37b1889306e14c8bd180c6560424fcc23070232ea14ccc1d0dba580c14c849f17a24cf4ad883992b4e49d4047817502fa151c2ba95592012306c5cc8c0b1762165424c86c521f940268049272a1fb0c6c87e50098c7a0a5480495570702243299ec299178d2f4624f8c1d0532383c5f6859518fa556411b938b19f9127eb158299893e140460e849f00c60a645d18bd1185e1654b018c130dba56c4ad381750a8e4cf43f987d710462bea14cc2992a470df4a914299893e3074ac196530932018c36e95b12b4e49d40ba85470a2a1fcc3fa87d7103218f41c082991991548e0319522aca7018cb01964d87023292ac1c0630732560cae9cbd11745560e031837d0732548a467cbd11949127e60e96030dba5494afc95b10732569c047817502fa1c3c2ba95592ba62eac5f988d3119e2e4c5f586c50b2a14143759093212a210c026822f093e560aae9c63d0702574c6418295852a20ac402881b05334e0414c9658aba723fcaab8c84a9ff53fc5c9541986fa0e046284c1da8323074a0c95d309ee58ae0319613983e0e0465855d3a8322fb4a80c38118f95066a8085012831560e3f8881b106a145418c854706e21c4ca71c2770c7a1822a0cd50129c65814ad8818302ea018ca0c95832b9f0e046035583892e1c0e381859529b11c0e1c095bd0e062eeaa80d4e32c0a56c40c181752a4a573cac195010b2a0e045f58bab093a460c381c7030fe5573e27d8c78aa4b018c9c154e3978e57e4280952500c62f44a715525abf214040319524ab8319742bd55b38d864252ac1c38117d1544e0c19512aaaf197c1819555ab360372a9dc80d0f1641e22b7c4750af5018eac080630ade))))) (q (q (q (ReplayFast.packedGroup 6 0xa560be837481a718bc054c53f0ded00a605083050569009e014954f0052566401380a901a6556c281950a81a7018c29f81fd0b1e158c2a3848b2b32034c281910b296d034e031853f03fa163c2b193352416151c242848d091656649be80d308a20c64353909708b606ac9408175023a0a541c083b488a30f241b882d12aae46ea069c387072a214c4be87f48153018c29f81fd0b1e482c242848d091602a403181fd073255641e486ad0e1e0b5c18840278052034c01393752a41009e031853f005207f42c780d30ac64cd4245920b0a8e1214246959926ea009c3539383212e398c22d849903564a046138175023a0fb43f08514804f018c99a8027270605d47318499184e1454a3a87f2876b2ea45f3929d2bae2f8a14ac595188252dc24c85150fce1fcc1f6880718761b2c63b40d380c614fc0fe858f2416121424680d30153160c0c1855d03561a9c054845b27c9034e031853f03fa163c905848d26fa0e641e480d32ab225e4356924d0fe9034e8ec91008053018c245963700520ed4467806301a614fc2288295125e1afc47548cf8d760c74af680630a7e4e1425186e5279204d4261935f2096233c1fa8912852b0a541c08c9509fa31ca14ac381052a239a1dad6370052034c2ca897716ae0ed45d08c350d7e475c57c43b581a616545ec83b51b312f665e98b8f0d7e475c57343b58c824cdc1da908896af034c5ab837d0702317a5abc37d20bd25de01489772ade2626372898892ef58dc01480d308a2112c4bb84f70702326414a8c9492ef25dcac88d1716ad25de2ca82951912381411b95b2896b58e45e24451aade263401440d3863a57b40319585074e4fa47fb82dd2acd00a6031848b00c600a422884b501a624bc4bb8be109fa4cf24bbc6bf0a7e23aa497cbe709fa567a475c1312a96132a473cc7709fa441c64c44b5805211440699637096a366447385032b25239e5c78ba1171a0e248ef44b597f22fd45e084b51755034e01480d32c6d12d61c4908881a7034c228c0630a7e114435d86f70a7e04c4aaf445180c614fc939844b08a2140c27b90f288a30df40f6444b8896140c27b8bd688972fa427e8bd485330a6428184f71b850a666d984fd1bfd07b66a684fd1ab900a6ab7802911ce1144031853f2b0607b43598db509860fd4af7829883db018c29f920d220e112c35b81ed02fa43f2228c02911ce58dc0318451266a4d94afc88eb125e126425a8bd9063225da5eccd9906f64c3a4bbc595171a2e445d293c30d9644d2497c7f30fee1f5c42e93c3177e4a745d4948317cd23ae6088bc5182a2f645d7445180c61144960920b22fd1146031853f241a1144ac5444b80c614fc25291790896130a473c0292c6e034e1c080d2896b018c35b853f03da05d428a854703ee163a069cd99052a5732014c0630a7e00a425a88e711d624bc06982990d66130a497d48b17ee301c27a8be4896b00a4ac184b500c500a6014956e804f0dccaa9802706ed00a6031802912ee12d6960936b24161fd42fd83a90cda4402014c063291614fc9068595096a506449780290d660c64a2d838128c612640fb858f0a8e116c0d581af02ea047428a87e70fe60fb44038c3b0da2319a497c38111f512d6031853f258a034e49780d280531b4c35b9513005212d4b184bf597f219045fa4029aa2650e4af680630d5600a4b18559980c614fc35d86f703fa163c22a845b2416130c0d586b3094a128c87e839901a5564e1bd8bbe922716ac0be822112261fd2ac8c6bf0d863922ac1c13b119555b609d83811195535e13b94d6a2f3060c29750fda2f243f2013c02726554b1635992c4a9af10a430649f1818e03141d848cfabda233a0f6c0630a7e27c40f694d685131aec91a40d380c614fcaf68ff706e2559c14482dd0e1e1aac2618db507ea034aab3d5570fe943f629f955f032e163a497c3ab07520e9c031853f0d761bdcaf687f527321154261849511f604ec4bb892f12d643f4465556587aa106a244c48909224ce2ab0c5950c0d557e22a84caaab7596c638555980c607f41cc83c92b6205f41b882d1051e009c9be87f4aaaf009c147554f80c654960fe93d4aa470b541d8551986f6311a82fc29520bd52c6a8c94b0a9c3126424b8d6ea9af06ac29f845b0ded49ce0fb9370a2170e049394c41994e328c5cb910b188152de6428c3d2bb232225eccbd90c824f0c8b79482a917158c96054638b2a322c6208c69092e1b4489a93c2a8b7157c96a53698c7e518a228c6b3030614bc2289368a7bb35b41bd8c88a7170e6492453358ab64b4a613cdf717ca37cc6138b4a9cc7399c73186411ba24f0c978c80525e14a765f1864117cd49ceb0b8bf4a1fb1b4487e520b82fa57aa619cc33070233328bfd2c122f312142c150fd8b2a08dc18d933ea1ef2f5c879c38118cd40263648551093a4cd437e4da58192160a2aec18306e60e541cb95ed00c6060caa990f7004e0374218855d27b912d635b86d3096a0ea46d24ff7875605f41b94feb8752197c3874da582fa57b43fa8062986f159c3894c1b86fa3692609d29d0e192ffe24c920a896b43d4387402982fa1aac25a80290fea2eee1d495af06e11fd6246848501b91c0e38191071c611c0e27e8dd485331accb2a42238a861312031c22300c65604a7940638532441cac08063044613ec9398bfe8533) (ReplayFast.packedGroup 6 0x4d9c38041798aa605e43b387faabaf18b490653af8c864bfc8b78805070e20ac9d7558da1124cdc1c395d6a8bf07bc1cd83c2a85b205442d542b895e13b28b7d45922de4bfaa0cc35f03ea0f0a3c9d12310921cacac6421184221e4c13c48198b2a202440c95d90b614bce320941907920b9c99b4607a5e6181aa0dc06107ad42fe287900a8fc70afc85f44bd900a1f8c2db832909791ca6365872922194cce1b986a706ea024484b862d0c7643ea952d28b08e6139a904c28b04fe018a8acc1c7011e03f48ac404d87a2013439051ad80ca46b244fc091011a0ac444f510b8bc215f2795c03d020a063c07381792a9601ea676d0ef083e58cc01a834304c529ee0e184d1274527e623593f6937703e403681d9232126d604882d901b9266e23283d30811265608281b302f126162c381b9282925ce088894a8ea300f43a8494f83864822495c3cf084212ec1f749278c3650b2490c59b0c41240e32a8620912f09442e7489181d201f243cc5a1256121d643a896f112201bc03684fb120605ac1bd8383129e07d443c487592de27e443a854d0d3e25e243ac875120626d448a89ba9123224449388971122442c4b748ff8306517a448c96f112223fc2a6869f132923fe448892b1301224644889851205224644889731242266c34f88fe933713ec4b749218d3e24844b7489192de0354068858114f61a7c4cd8891124313ec49048918d3e12944b784fb07061c24448499b894a266a53dc4a501aa03442c0896f0a9a266e4cd890292931ab43558183254a4b5243acced10ea25224ddc37b129d25c6236820b227d22d6214861e90eb23ec43a897112de13ec35588b50e123caa44bc1310706225a4cdd2d51e5526160988f2a92fb18cc53d497392de26ec2a6854b133d25c643a896f027625e434f86d312d615344be48ff8262506a43ad5f10dc204ec4b9887511f61aac47f84c30276150ca1548ff87d204ec1fd898512e121d636b896f10ea248428088fe90eb035436e80d1266615fc4b795f110ea4ccc2a386dd0d5a01bc0368025003205ac09b85011336214c1c3890c90eb14040fa8874abe31b5c4bc55ef8a9638e2af6c22725fd13c6255856d09e147ae8f5867eabd74b6c2e655e7863a4af2af0c80510364bfcaecd659044e09dc15955d785ce0f12ae9c6391f62170aae7d2b1050e40ca958c62f256125be09d896e93b716b42fc4995899a22d44ca84f313b557362f4911a9ee31b1c7b854638c52518a4bbc0ad12ed45e629c9178910f18ec44352ad8c6e4ab27ffc1d91ffd3cb60728f2ca77718b49dd528781c64a1a4c7c535131d4e6629d9398a1af0b3c86b527f80d249fa391c0670e45509e0339426a27f171c89f8246ab9706d49d155c38efe1cd403c800504a956f60548062ab670c1417f80dcab5f0e641e483052b61568e369870d05c63b22a8cc6db0cda1c3a6a2cd4519c354646704d459a8a4e2c6894d45ab460d946a284fd19e1568e85d8d4519e2568c27e85031a26340c29d9370ab5b03f48b955a3840633841bf81f714c5567e13f8374ab331c3c16e8bbb06ea045c0c552c78cba4b1aac9c3c526930b5c9a4559187420e7c06e54ed840a0f2214cc2990ab65346a6894ecab17152c8865583814251aaab3c0c7019219d2aafc0d701b219d2aadc08d01261182aacc08f012614ba0a8c1512aaf13b4aa7d30f09d548e68ef9238a47b1aac356811a8047023c04880cb019a48f4011554b8ece1cc268bc6471901339e6738d16aa2738743238e20aa17151496454ef806e0604ae454b7895a0f9aa4ac6e52c3d50f6a1e813b0a0225ba0f6c1ed09ee140c6a75485a16205aaa3ac13111090fe61fc84a70991518e3298620a0571bec815504d8dc25212810c08f01220dda7dad04d1f6a40821ebc09307ad516e0ec8372a78f12ac9e351e9a3d214b2a21c2d105ae1882a1cc37b2bc150661c39088a8171a4421f48cf8636233a949c03125250f5e1eb8036a7cb2d441288e0ca747040c09e5383860e0ae213dc60504f54dae03781d5022a53a40a94ce7abe214146734d599ab20dec63a4da5818a36929afc2df04c14cf6a4b852ea66b06640ce81728cf30b8c33c530f88fe1062881c4d7220533b61bd88fa82ff05fc2954ce799ce33b42808cf4a58b1b8c8ef86b4a53b2ca41bd8b02a4e731dc6adc37b1ab53d3e08181b522a5272e4e58f4f281640621acc359022a1ad2926d593172148e63729484a4172f6c2808bd4a3bf0c7c8ef4c1f97ca307c27f8bf6982b075c0b849cb939630528efc321006d45fe1bd8c98915b04ec456511b85c20982001c0690005337e670864719bd2786a778c5c939709bc1348f54937727844e585491375442e4cd84f3137543f637284af06421ad2874d4372929417e2a19083006e04b4262504b86f6325273fc547100d309e6138e7b9cf6510a731cc951bff0deca404db58dca446a6c8c14d06a5354635983549a2f57ec6834c95988235646b584ff1b213106afb85030a023542613cdf71c4a13fc73f4c15a072502c7b04bf98f5e21625fac10d021e1ad25ecc62f24192d5e0e6858092ef151493d492f84a243a2489c6b9015123ae05081aa91cf0dec59c48cfa7461bfa440cc61199a0bcc58948079102501a3f9c37b1ab91f9e38386b48fc3362c1bd8ca68abb1ae4a0644518dd217fa1dac3952471)) (q (ReplayFast.packedGroup 6 0x2fbc575454f8d721aec5a9424f865a05cc0b586f30d421aec35283830702093c27393112c862a52127c6b702e60cb41b383c9049e05acb4c806f03ae153c3cf86bb25722bac1288bf08f3f1ae435b85f88a9f0b9c35186a10d7617b431e848305ae1a2433f91c9153d078617d811d032605ac037813902e61ae435b86bb080a07846d5814b029a0d9cb4c854f1c26382c63e8cfd0d8a0c6c3cf841510960cd41c383c92b6657fa3cfce0d27ca164c2e683370e5a205a2a7c6b90d6e1aec2398eb31d223bac03286010bfa1a1c18193cd0bc23bb47728c271dc611bc16680e90f3e153c136872f11661d0a759c4730d721adc35d858719ce520430085fd06360c0c9e683c9184e3ac61c387289b571adc35d8df883c304740c9816b02e61bcc35c86bb03ae13840f08dab2622054cb219119152a3b840c78ed69b571aec63c87f386be1fca17dc11d032605ac37986b90d76163c17d81e11b563ac484e9269006a00841248e93084e3bd2758c11d032605cc0b586f30b1e0bec35d89831d5b075c03786b90d461a8435b86010bfa4a7c34986870bda0d0416f83c906cd0bee08e819302d61bcc2c781d700de05cc35c86a30d6e053427083672d3218042fe86930d0e0f2480382df253d077e073807a8327064c25d82fb0976047437986b90d6e1bc402796cd0c0206bc89286931dea077c75c4ea98d6e1aeca40811f28922b24281907685f7449477441938d721a8435b86a52d9e07840c98ee702be13b402786010bfa178477186931d5a089c35d86f11dca0ae414f826915d5078635c86bb169e37ec11a8c7883275b2cb678227023a1bcc35c86b70de2013c30081af0326057c0f08eb483bf06540ef4193823a1bcc02781af0d721adc2fe86010d7637e411386a10de21a9427684eb0bc210542ec81931d5207860ca869303bf0ae47d941938cf6013cb62804900da1adc35d81032b961d6c3b091370f46048c0c981df03c2065404781d3192a3ac418183c901f23c1c759932b05f55b3eb6796cd1de6057c76581032b961d6c89b804f1d5e010c0ca8122ad9b1ae4b6656d18f961fa2b67c6b91dc25b3612280530492085437890b3009e0ad2b65c6b90d6e5b26245860097df08d45f756c784662e4ab62c6b90d76382c5a8823518f95b0e0c194c2ad831ae435d8f0b1de655560308249006a100aa60d5b32aa912f635f84bd29815afe8e3899aad7b07f42c756bb850e4c2289ad1350b5d5ae6924916126e20e7c1d095ac9e0f0b3415f8f06ad6f0afc12a56b58e7a1d4a83bcdad023e2a1a787c5c52d3a17642f0805b00c23c3c77b8eb51de64fd40709076ad67029415c56b18b26513a0d6c6f3035a1a843538bbb1f795abe0e093a29ae30dec6b856ad8d6e5ab2b4ac6b92d2a323ab56cc970d6e1aec701811f15615aae2ba9250a54b5a6cb4b86a10d4a4a9406e56a98d6e1aeca4086b9183e08dcb53ce19288e39b2b50c5032d415a9635c86b70d765a8e6ea94471b5d479e37986b90d461aec3788091003600bc046809323ce18942018e6aad431414705569f80aa4622b4ec6b90d764622b4dc6a10d4a07340e484eaad331a9c81056978d421a94037807309d95a5608f8aa8a3931bcc8e456938b261b048eb492b809624aab48c41509d15a3e371835ca9eb53d494d568d8c5e5a2e2d08620ad131504aeb56478d9e591a953c5970c7e4a9ab43c1cd038e5332ac9c3992c8a3b2488095932b6d20661738818a4b71aec92d568585be4f9ab41c28306ed5a0616f833d27cd59fe330919cacfb15041fd84c2a47348e401b534989064d22b3dc6612a215946b2885b6acf31b742bb8710a8b7074ca2d545fac7209bcb2b43c3a8be0e749f483c303fe4b1ab3bc4a32ceb1b940a684ecace7544491b9100a80f152ca035139820606d489c56718a6614fc0c552df82b24b7a96ec4a325b959be9c2853b2a27017c26154638c821822293c52706ed400e317828706ea0dc43588117129618927cec5a128c51ddea8990031f3908ee3bd877d0eee1e8411d566d8a861322876c6430d8e43b2b35c653250559a604882dd2b59599e37981a8aa2706547ce4f99832a063c7cc4d518d5635429f9c46d27e54016337867309061c427d3c63d2a261c3c71247ef88e6107214ec54b210e1fbc14e86fc9dab56443884eab8a82132a0c9c1931daa065475541938326063c7564f9f9f3e064c0c78fa69f3f3e7c0ca90049f8f3f1c7c74fcda13a00848584fcb89c2054c019909c9f8b3f140c88fca9f8f3f340c88fc69f4b11b41e78421227d3e767d2818f1f393eb621083cf041e11b489f42fb85f60bf414982691f59400e0c9900295f72dec589823715f55996118823319752eceb328c4504622ecab32c23504662e32b1cc03f2c71598e132826106864472b30c03b012d597e083813ca4bf14ec92f565d84364732b2dc50b0315092e2e0824aacaf467c17b56558dd21802b29c5d50d6959361988140ac7309bc03c563189a6141ab16c3d308ca102ab15c03b00f5587e9c2853b02e6163c0b584c506be075cb0bc11502a53e6e04480871f35584e10d82d904bd584607b82d3062911e623c83dd083d581694a840b2c07003c00a824cabf7190ca2c82f3105d46ce16b91b309dd24863158920abef019c0348336abeb18d415955f188724a42aecc2e104c9092e030824aa6cf) (q (ReplayFast.packedGroup 6 0x12f635c86b7097a5b1427b8e6d046a2dd225ec6b90d6e1aec27984fb09793a761bd8c6c9d3713dc6584e95a2a6509c712c0130811388e1bb81d106e107c60f8858e9c33089c7bb4d2f8afe34bc06e4e0d960251f45994e0389463a7a6d5c635271935ee06680c1011a024418a82b49ae3024c048921e9307260c27b85011349260e4c184fb130d34e631b8d389a970234047914c9a7315041fd955a9a5f033c0658093011e47a2691c2c70e45345e049809127d9341e918862299ff3e847e34b53811a02445a98cff1e3a0a4c7904cff852e0a6c7a64cfd8b0214cc2974ce78122023c1d3951e97df0244047923a975706440f2483d907a47149f14b539e3e3d2c14f8f5a96a350941954b3f8c6a4832592c54107f63ec49564b19854a0b541bb81d101b92bc631d909695d707d4098930493c722cc14195f2916700dc0c495c890d702440499222909718e4200886a904b167c11f92ac8fe71ae44f1479f86de1ad2394c6b90d763c0c8c48f048a9f0a94393441588fa481a0f9d187104906b6219861e832703a403d413fa6c60dc2093c1272d96064c35d86b7290204fc7548383150104fe35d86b7290207d482541278326049c09d86b72d961aeca408df92d361a8435284eb09da11fc0f986b90de217f430085e1035a04fc77c86932312115c03082b91dde158427f854e827f049c0c9813b0d6e5b2c35d94811bf25a6c35086a509d613b423f81f3035a04fc35c86010e520d7c0fa83bd0782339c754841504da2d642828b50882b3c0419884148e531adcb6586bb1cc510563498ecc827f1a9435086bb2d961adc6fc84ed0d7217f42ec85e10b8a064c0b38e8f1d2a3a9474e8103059a1ca48c4836700c20cb4749813f041648420d6c6a50d421aec35b8df909da1ae42fe85e10c02059c275811d07d212ec2138e8f1d2a479c94586931d2e105474982450e5248fc4bb80ad03591ca60b386b70d760d7c1de8ce706623a6a20ac6b70d765b14134850516b107ce08e86b90d6e1bc40b780f5009e5b3485886011de6006c02a8f0b097651942a74127ad96064c35b86bb02ba056c74c803d024e10546fc41278326049c0fa96cb1d52064c09381ff03ea05740ad8e99007a1ae435d81f32d324a9439482451de6153c58296c718fd1ca615d83b305220bfc1e28eff05be03a477b807b04da595a0f9c6bb18f20e0c54a4127ad961adc35d8df92d321ca40c9815d02b63a6401e84150fe607ccb6592a501b61e7c09380e9234a3bfa093c18d032605740ad8e99007a1d4403d81050e623b6c89b9335024e3ad41c0883a8f3f1ae435b86bb290236bc3cf8b3e882b3a6435c86b70d76109421385fd0c023c347858f0f0d2610548c4910b00c2272a3f9c19302ba5b2c35c86b70d7612ec3f9884b0a065204736879f16e9229e35c86b70c01212e35b86bb29022d0c3cf96a48fe7057435c86b70d7613fc2809481288e2d2c3cfc2352d811ca60c981c92d9603f410344bd9c3208d45ac42fb95aa08d450d424f99762c4c1198ba283c32c2c65482331731064e12781e1023a064c0b582fb0d6e053464b850318cd0bee08e819302d605cc379969905f6163c0eb8fcb0de63ab42c742fb8d6e093c35d9480849f078425d811d032605ac0b986f3097a093c0d7966705f61ca498286b9048a115c77a4729acce1bcc0d786b702e60d9c3cf83c90e521a9c15283708f3f089c35b83670de20eec394836d05651ca635c85610a025aa22b0caf11c46305a17dd3112d321adc1b3806f0de6163c17d80f30ac20ed2127c4bd049e064c0f087290d6e047ca24811f023a05ac0b9879f06365a6435b836700de04e43798ac90b1e5ae417d85471d622b823cfc11d02d60c6c0b981390d8a212c19a838705f63aa2394c4bd049e078408f84bb141e5ab4b4a86c5046a4cea25ec11d032605cc1af816b029a078435b84bd0a020dec6bd44bd823a064c0b9835f02d6053435c86b72d9235c2127c1e1023e04740c9816b02e61bcc12793112c862962127c6b7023a05cc0b586bb049e339c17dc6b706ce0f240a5969900de1bcc35c858f0ac20c0c300424f823a1adc0b98367023e1ae41c3839905f61614280824f1a962c9469c9667046a05d44538d230a9640449b742fb823a05cc35b836702d60e64b4c86f305f6163c2708eac85f712e425d86b90d6e349c69784bd1a61093ea788a6683c304740c9816b00de05cc35086b70d761a940f0824f05f61ca41b3969919f2341c0a584e70a8e1e7c1c38853073234223cfc6bb16321ae467f82350d6e341c35086a707921e7c3878d0922460e044218bab06e2201414393811a051ca635d814d0fe50bee35d8c79029a30f2127c11d032605cc0b582fb03c201bc35186a10d4e1adc35d86f10d4a0cb41b39699049e31e4643814b09ce151c39488b31912201c31e837306e23ef4b09861f200e345c64148b387921a843cf870e8e531aec35b8c87070e214c1cc8c88849f04740c9816b0d6e05cc17d81e10d76093c70186a50d42139c2a386b70d76052c18d832d2d320d9c037813911660e1c39483991c4922ce35286a109ce1adc35d8b59065a1a8c35386f107921e7c387837306e23ef4b09861f200e3e9c70e82511df51e7e16b91a6849f0c6c08e819302d6078409c86c50dd62124420872b0f5a0cdc19a8387049d153e2a786b90d76) (ReplayFast.packedGroup 6 0xde203bc0d704be0314040401380ee3dec77a801280ef33b403b801299db035c12f801f018a42c4009407780ee176c2f08f951f1e22c6236832d1e3a3dfc06b88b11f164dbc0758f891f0e0d7c8d14077818a035c989401381ae3c6c009935b04ca3e0413791871f0e3dec67691a280273c6c03281b1018a035c2e285db0bc2177c7ca8f8f08da004c7bd81d5039e075c0e48f8b1efa3e4c7bf82cf0df6021c07389310e8a1d2c7c6916d0ffe193c33d807704be584c1048f8528220a4417783111f0d01de06880cb1d4e09748c38349029e44fc7c040138bb63e542f08f8f08da3c6c77380131f2607640e680769dcf3c6c06280d704be084c7c0826f1f0e3e2467683150be60d9a676cf1b1f1209bc7c383c1077601de6768f7e80273e3c26b8f950b8a06c419681410ec61f54773841100ee003c0098723059e0b247908f8aa45b035c8e650d7a0e63e32848d0d71f0d3b9e26b840e909b0cb4b098f850592022406b825f04263e0400f8265018a42c478d884d08da4c92676cf1b01b2031406b8ea719da0cb4854825f04ca3e0410f821d0bbe09bc35a8f870d260c44848849299db3c6c0738f8b01b2035c75393571f0209bc7c38f89245a3e54167936f1f1e1784130936319da3e142668ee701123e4c2379156a45b036406280d70d12176c8ec867326c648b29b7c1b1059e11b49ae84d71f26074c7be9327010e1c8a9aed42722ae02249acc00f1f0a10442e29362a6af3c6c07380d704264fac9ad8f8f0b8a176c7ca846d12624c8c7c6533bac723e0299ac2a306211d1e08380870362035c3a349cf865a097a126c24d000b1d0c00289cea64b17847c7532189a63dea240c481083d484e0ea81529e433c847c24f0385820b3c7c38f9501fe11dc8db49bb85c2120433948b185be03e478e8f7f036a471489290b113763e3400f8f93079e098426b85c51162050273cc2e31fb6120401780dc9c43171416c8f8501120b4c7c382e11f2a019c15d935d22761d0c3ff91670ede388432886051f2217847c78411079e3c0a710c0db01ae1be437d8f930b0216142c58f7f00230edc0f3400d8382019c198800d0f9e1e3c3be801104b10036005800d2425192e15d82d305aa3e0c7c5820f066209648a093e085333e54063846d08de11a47c78f931f220a642d093288533437ca01855b0ada42dc2f98c270c960a646f78e7909fe3882952c2b1052609bc574529f8e961eec196838ca4ef06d40db8fc39ef60d2c7c545d7857a175a775c4cd09ae3f0a67eccfd0b051f4e26682cd01f21f4c7c784731dd649dc2e2927d9df2427a775c06d0ef61dfc8b690d9028204f419893271f16023c8ae81d126563e0406e8f8505aa3bac7c35277a7ea48ee8ae8f808fa7133416685c70fa648c69ac8eed243f3c0c7c847d38fa21f4c86c9133027a004412a5211899a3dec0da91e9a24a3e3407c90b122ba479c7c08f8f04d23bb47c48f870fa2495486c964d1f15479e0298f8104d23e1c77a8f7b1f12059c7bf81b5041600847ed8f95059a4954929909d1f16171426683311ffa09628e4c5e1262a10628e2c01b018242c28dfc1b705821d0a89dc089058e1f3a59dcb3b227605747c44f05857e0b147c391bf1f092cee0a68ea702b62cec7c58347069e46947c7846d1e0a0b8c7ca513b82e60cfc7c58b3b9efe053489d80ff01f23e1c78d8173076e0d041af83631f0609b459d8b2d09fa2ca289dc14d029201bc1968ea71dea3c6c0b98341068a0cec7c1913b1f1e469692c909ca27702dc05e8463084a11942368f911f2a024c06e82dd05ae3e147c3820f04da094c89d807ea30f09ac8a6cf8906823e0a89fd163264141de0388ea72c7201e47c080390426010401b91631f19412e0e08f8920230d047bd4fcb85760af415f82c31f0a3e0cb2e8f949f8f086c109863b056d3f0e0a98f7a9e0b11ac7828f929f634fdc8928f8c9f4f42bc7c44fa186823e227add53721613d368548f809e9758cc7c74f21ac263c7e19e8f889e2f0db48a38f7c90a3022478b400184ae21448a28001139d3c760b38f889e1f09a41368f8123ee3c6a783c5c708da459c3be840b002a091a782c4651f22024c4dd4f0388823e323c0c7811ef53bee75386f6970b3e2441fc15f0f43109478d40079df606cc0dc81b71efa3e4c7c5931102be13342708f1b1f1e109400391670e662e12003d31109b6138c75387a1000e5a147c14007a62213841b68f851f1e057c78d8425099a136c271808f00de3a9c0038f9524661c2c8d483b307760dac7c386b504da0bf433d9276800f20fc9ab800724f920fe23685c7041e0224166806f00d23a9c89f840b04d61f4c8b387d51f0244cc39c883f065a3c043e7815d126201ec7bf8f8d007206cc0dc81b71efa3e4c7c5808f02224c4427184db21a20dac8b180369e03039c77dc15d1efd3be601090a29deb057c7c44eed8b8e0f3c23684109dd708342ebc29304f117462eb85d08eef1ddc7e14ee789b2137c88e4ee589ca1ad20a5c14b02dd3b8e37284ea82ff14e40bf4edb890257342f48035083d3b5e0da84d302813b362668df89d73008420c4eb380a242c2691c0891a453ac62b392509d5b11bc3a14b3396660dec5864ea981c24c9274fc057026d3a6e02f813696eb01d40b844bd824e1adc35d84bd16ea13cc27d8c8696eb12f435b8e9b2d89)))) (q (q (ReplayFast.packedGroup 6 0x2fc3af8ed71f2a1f3c8b381011f224f8c7c9847f1f1e171c1e98b8508153b5e080848308fa3c0c7c9448189023b5c7724f2189c21202782c0250056000c06f917288f3044c088846f08da11a47c98f8f1f22438423c4ced82220e1c08983728bd73e8467645e58bca17ac35a4ced8062097a166c2cd057600c4676825e9e074f8c7c84ced859a3c0c7ca82cf19d93c0e16682bb00624732773cea70ba10b367c18025059a3e5400184771e093b6e38386190d693b5e23e861725513ab68588f1a92e311b42348f8f1f22024c41b43918df23dfc0da832d01be03047c382e100063e2419e8f8b1e060edc1c887b70bb61ccc9ad933a86f30b441bc489184da2242458c36d1f0921367d38f7e8eff3c747bf80ff027a3e4c0dc800300da47144238f9508de42c4010926f1f1a47dc7c086930b8a21347c1820b059a22c47c7883708e6429420b91e705aa161426682551f161dfc37d925691633c747bf813d1f2606e47d28ef51ef6135c8f4484d81fe1a4cb088f5b06be3e22423c2d722e520c68fb8f8083270f3c23684210b8a102c3ea87390082077c7bf81931f061e747878f86832701041e7846d0842171420587d50e7220c40c98f869063108402081df1efe0b4c83a479d9e3a3c6c07f8ea71f061a4c3ce826b1f123e04857934b055a036c3e9d0ad09251e763498f830b8a3e24857934b05a20a447c2881f1f5a181490f477188823e42162cf85041209ee164827a84b34d8c7c1413d81f211d409e8f8f1e3a3dfc036800323ee3e0412c8f8724de47147c680dd236e48dc1e7842105ae3e0c7c58f95036e25c477a8f7b09a647a212cd12523ee03e423a813d1f1e01b40018f8d079e10841628f91012603747c48fcb1e3a3dfc07582e71f02057c7bd81b509a61d1c2368f9505c20b747c18f85056209a412c4747a84e1022162c13d1f1e3e342108fcb1e3a3dfc075808b08ca3e240af8f7b036a134c74a425985262ba209ecef9261e04f42f08f82827b11fc20b84e100263f6c7ca40d1a266413a009cf1d1efe3dec0da92110fa5002e77a8f1a8007000c78d8f1d1efe004c7c18ea701a23e1c15f80eb0015034606c80c501ae1a4c040c311211e124a005c0131f0609647c981b101a2021c0058f7d039e07447bd8f8b01020cc409e425984b2075c7bd425983a63df40ec8f8b00263e0c1989185027b450409e41b188d60b147c7413d9f16004c7c180031e3647dc7c0820b01ae3fec12c82690b8a3e1c34991a3293a17fa068c0031e36004c7c18069036202fc86c8ef51ef603447c981d903a63e2c8c28f7c81a3000c78d8f1d1efe004c7c18081264e07447c584d124fd02060d884d10279000e0098f8300d206c40408f8b039607540e881d91efe3dec7be93271f26039c04380031f1e0b1406890d910623e2426692551fca3e1c7c682bf04da1936020914881a302047c581d91f2607440e58f7f01ce000c7c782c51efa021c0098f8300d206c439a91a11f02034405f42c588de119c7ca87711f2103460098f8301ae0b1415f8746800702047c581d11efa021c0e58f7f01ce07647c981d51ef64c9c0098f830362035c23584d7034a000c88190d91f0e0b1439a8f8523420de47c0408180263e0c0d880d9018a035c165864d1ef6073c0eb81c91efa3e4c7bf808701ce02047c3869301a21e743b781e70b0a124a3cec0131f0601a40d893530e863e44237846b1f2a3e3c3b8c3dd1fb503461d991a2810319347bd81c91efe039c0e78f7d010e075c7c980131f0606c406c80c504da0edc04081e70b0a124c0098f83059601a40d8867b0d0e211c7ca8ead0f3902063268f7b03923dfc07381cf1efa021c0eb8f9300263e0c165806903621dc43b7877522da1d0cae180d108d617147ca80811f1d19360098f83066206c4326918502823df40e984d11f2519360098f8306620b2c0d880d901ae1d8486c87bb22662134135826d1f023e1c7c494130d26468c85782a307663dfc7c2839101ce0224107904f0df219342e284ef1f2921360098f83066206c406b941d1ff644bc0748f810e8f3e147c383798546504a1a4c68b0925053e397807e81a302dc05e80131f0606c42378f9303ae07643c08f8a810302dc05e80131f0606c406c854708ce3e441ee84790f02073c9548fbf0c063e14107827c80ef03ac0748f7f1e3a3c6a009c08100263c6c7d080768027034404081c91efe039c03281d71f2607547c580130362031406b80790e5e1cdc399878d0f46053c12f96130412084c7c28f8120b244eca088f8708de0a44188868b1f29053e7d0808081a3020406b80d101963a9c01f80411f023e34109826104be1b8c1a4814f227d02060098f7b06f23e540408f1b116221343a34ced9e3e3e2a458cf7b002606c406b8f1b0e8e039c458814121b21cd403f8079084a00fc7c793eb1f010de6916808128520de23a3cf7f03963e2c0e68f93038e3df406b837904c2097c91685c5065a3e548a3846f059e1d843a387bb0ffe03a484843799efe072c0e3821d04360de2458cf1b099a004c06b84d109a63e4c7c781d3039a3b6c7be8f7f1f2a039c9f5884d227a00fc7c0408180ee3c74753816d06720d0c04092592391020678e816d1ef601dc1968f7f1f1e134c76b87630faa02047c9846b1f6102067c7807706720cf4040821b245a22c47ca408183a6) (q (ReplayFast.packedGroup 6 0x147ca80250056000c16b855901fe03722acc00508ee3e52240d5bb06ed091e005807707823e0c2d580071ef60094015800308c6037407c80fd1e36209c7bf400b80ee00147ca83c11f06001c0ba923d1ef606ec23c8f8f059a0404019800301b60b8c16e8f8b1f0a0cc400585ab02f611ac232850b1f263e4421f86692856160a002c3c11f06001c7bd81bb010e11e47c782cd0b8e11b400282471f0e01dc2ac85bb1e360cc42408f8a848f001423c8f8f07823e0c2e380071ef60b447c284d30c95001623c8f8f07823e0c2e380071ef60404012802b0006001406f80dd08ea11c47c9883d1f21001623c8f8f08da0f047c180071ef606ec0438067059a1d2c89985d11f0e3c3c2ac8247000a3c6a2e8c0071ef60f047c185bb1f120cc47c584791f1e11b40dd82cd010e019c3a587ff0ba2171c00183bb07621be4327867b294d16ee23c85bb1f1d174623c8f8f08da0f047c185c7000e3dec0dd8087059a040419687230a6311e47c780071ef60404012802b0006037c06e847508e23e4c9448f90878300c41e0853100ee3d1c7c3453182ea0f04298803100d216aa298c4791f1e001c7bd8025005600c4001846308da11ac7ca8f9305c256b48d3826701ba0c8407c811b1e3612cc25783911b490f0601883c105be3c7c12f43c1800e05d491e80310a6201dc7c3917d05a61dfc8d1832106ae3c6c1e080e71efd14c62e285d50bb614c423c8f8f1f2a16ee23685ab800e3dec04381bb02020b34391453188f23e3c7ca846d000e3dec0dd808700ce0b3408080330062000c19681bd1f0e01dc12f96130e8a1d2c3a680db1f0a1d9c3ff87d502f6142c994843f1f220f4c30293e3082219447c984cd24c511e623c85dd0ba600cc00e8025005600c475394872139120616a82db1f0e3e1403b826d10a10a3e0038f7b004a00ac001828e88f300cc929428fa46e03fc7c591b706623e0a13ed141209d06f61698031139d04563c78069865a098a005c76d0f761e543b4877d041e0cc4a08825305da47f2003c2cd020200cc7538111022604547be8087000e06f41478f9505ae0b847c38f8300ee01a423c800b1f1e3c847c984810b55002e003828f1f2a0b5c7c382e11f06002c03481111efa0b8c7c582dd1f0a083c03b81bd010e0b340808f8902be3c6c41f815d00fe3dfc39787350e6e0edc3c687b50eca1d0c3ba87a305fa0e3c0f3827d02f611949de400b84da002a23cc28f1f2a04540898ee6851f06f400381111efa021c08a8113059a3a9c1478f8705a614c423c8ef51e3616ec86a8f8e8b773e0c034846d0e8a039c3ce8f7e88f314c4003828f1f0e0b4c7c1806902223df40de8087059a11e43a28ef51f123c0478d453182223df4003828f1f0e0b447c282d31f06083c0de80db059a0404019916d0ece09f40bd86030c0a142c21f8f90851f0a3c7c18031022604547538f890682098c2ef9652851f001c063801d051e09b4756428f80ee06f400380db02223df40438033051e3e4c23785311e3615647c7922900ee031c4d5923a8ab301dc2e389ab106114c60de806902223df404382cd0e9644cc2988f8f000a091a298c00701b600cc0a38416851f00cc147846d24ce3e3a147c077037a01a40888f7d010e0b343e7800701b600cc1478f8f170a3c1a147c4e1082d06f600380db018e04447be811502260b340198025005602cc0df81b3037a3e4c7bf8f8b24663c749a782df1f2a3c6c7c38f8304da0a3c7c7841f884a4fca147cea709c2435420f400780560094001800701ba1c1c2dd8f8f051e3e54019853108de499c7c9453182223df40d980070b763e3c01992290bd63e0c03481111efa021c166802b004a000c00380dd01be02fc3af85bb1f1e15647c88531022a044c08080331d4e21447c2817b0a1610fc30e86b509ca177420f45bb851e3e54298802b004a000c00380dd01be17ac7c181111efa0b342e3846d0ba115661478f950a6200ac0128003000e037406f85eb1f0604447be82cd08d215647c785c70ba115662dd8007022a044c0198ea70ab2107c36d85d30d6915662dd86f9051e3e54234802b004a000c00380dd01be17ac7c1806902223df40438113059a13348708f93037e143c05f87fd0ab116ee1478f9508d200ac0128003000e037406f85eb1f0601a40888f7d010e044c166810116d23e3c2dd90e11dca3e4a2ddc28f1f2a11a4214802b004a000c00380dd01be17ac7c181111efa045416681010b7633f47c94b69851e3e542f58f830b8e14c401580250006001c06e80df0bd63e0c0888f7d059a11942e8c5d103661c1e07e8f7e8ba32e14b0245bb80d2021c77245ab9f22119c5b4453180560094001800701ba17ac7c18f0f01fe3e1a147c02b000e009400180dd19da3e2c08a81131d4e17442988f85051e1a1c33b428f822604542e8803300621c1c76d86b5051e19cc2d583090c6a16ec15c45318222044ca6540078a62001a772c1bf16d302fc3af93e28a6333b47c585eb1f0604447be81151e0a3e54239847508e23e3c7c985311f22171c2878ee516d23c6c07480e71f0e3dfc267879d028e38aa5b4cf7d08e23e4423a8f930a1e3e5478e8f7f01d63e1c3bf8f8308e63e3c2e38b689dcb3c3c7c38ed7a4aa3e22003c46319da3e2c1668ed71f120cfc0034ed788e204447be8087059a118c2f58f8300d2) (ReplayFast.packedGroup 6 0x3e1c161807702f63c6c78e90a301f249b47bf802102be3e3484f8f7b1f1e06d4269846d08420f3c3a3417b8d263e1c03b8f9505861a3433d860304de0be47c280bb1f1e05ec470861e82f7169c20c86a90d5e11cc23a8f8f1f26139c21284cf16810206040847125d617ea040cf8102f6020478d926d0bf6096631682578b36170a040c0811f1e095c7bf842502f609643018f95037a3e1c857934b050217ea0dec03f058601dc9f9807d1f061cbc038878d0379095e0bd82590c063e540408f8f084a095a12cc00304de09ac7c38f8305a64f4212bc46d007e077c397878d0e66039c0ed806500ea000c7e081bd1f0e49548dd8f8b1f0a06dc89d41bd80060b0c98b93f31f0a26d47c1417b8c063e5406480df01fe03e47c38f1b058609bcb1c872f0f1a4c5c7c280811f1e02ee21293f304b102067dc841880230a3c2ec8f8f0b8a004407c8f1b01023e1c23b86871f1205ec0de8f8304da0afc7bf807704fa01fcae187e30e5e1cdc3ba80bb036245143d182cd1f26095c1d983b7065a46a47c5428f802203e478d80811f0e11dc3438f8902f606f47c1826d1efe09f42ff836507722ca20dec0c70bb6099433b834107223dea008cf8901023e1c0de828f1e3605ec7bf80770d0e11dc13e807f0e6a1dd400842cd85ee0e140f1401180ee11dc0018493115e22b42c280dd05c63e2c0db8010851f428c936802102be3e347ed8f7b027a3e3c274842109a62d020dec477000606f4123cf0f1f0505ee23b80031e3a03f478d817b04da3e0c0dec2e10bb64f420bdc0fd00ee1a1c23b81bd051e3e14397878d048e3e0c170817a851f3c7478d847700fe09f621384251f1a3e3c2ec857c848f45144e9912f0b8a05747bd83311f160b8c339860323fd06f678e8f1b01fa1a1c23b800301220b74b34874900e604ec7bd8f8f09a601fc8e3899b1f223fcc2e2844121ad05ee00180710bb626d49ad86731f0a3e04301931682870f547ed40818d0e11dc75380ff05ae020208dc0ff2039045e29e8492822b0cb4349834b294e3e2c1d9919881a31e3400182df022a3e1430280d11f1e17849f58f81262e3e1c130802d106d04563ac9613065a0d2c78b8f7a81a311a43df83d3265d02c60dc9352801f03fc423400b800a00b400d802f01263e442328f8f0bb24fc2003c13902d500160018ea70056009401980071ef611e47c780051efa045c08c800b08c611b423584651f2a3e4c7c88525087e185c35a870521423ef47bf87f505c20b5c1718f831f0e3e2c09e88271e35002e0028f7d000e3dec1668101004a00ac001800f1f26046c068800b1f2a05ec24180dd01fa476c7bf89331f0d002e0078f9301a200147be80250016476c7c3400b88f23e3c08a8f830b8e003c7c980d10162046c0038f7b059a00940158f0f001606d49458f7e81a3046c08a8f8308f23e3c0038f7b059a03440de8f950b8e00347c582d505b63e1c7c28f0f13a61e0c3ea923081a3036c08d81151f06003c7c984791f1e001c7bd8101016601dc7c3828f05ae0b440a18f951f0a1d842e380d0837b046c08a8f83000e3dec166810105c60b747c58f8503820cc48e5411b88f23e3c0039320822b11e47c780071ef6134c08a80071ef6046c1698f8700ee0b7c7c581c1000a3df408c81171d4e38843709652822b001c7bd84791f1e134c08d82d31f0e01dc0038f7b05be3e2c0e082d91f0a022416681010062045208dc0051efa0464019801d004a00ac0188ea704be09842ea92c481630094015800301be4642007c03101623e0c00782df139e02c47c1800f05be001c7bd81c308f23e3c26b80051efa0b34080811b0f1e0224458411b806206f2007c0b11f0600c47c5811b001e01dc7c382d3037b14c42e28260801f3e2c0de84791f1e04040038f7b0236253c3b187d522aa02c47c181c309ae00147be811700ce0b34018878f2276003c7c2841105b217140bd82671f2a0d5c97d86df0df626f20dec4791f1e04040038f7b0236253c3b187d522aa02c47c181c309ae019c16681bd0f1e44ec9ac41bd800a3df408c8ea700ee3e1c16996630b8a14c208dc0b11f0606f47c38077065a001c7bd81c308f23e3c26b8547000a3df408c803104c6097c7978e20816311e47c783c11f2a171c0038f7b09ae00147be82cd023602240588f85001a0db47c5411b848e3e1c23c8f8f07823e542e3811b08f23e3c0038f7b02020b4416a8f851f160cc413e894e8237001c7bd811b0a620cc476b8f8a8783091c7c380071ef6070c23c8f8f09ae0b3408082d71e0a454c0bdc0051efa00cc0bd4247800e3dec0e184791f1e135c166810100ee091c78d8f1d1efe454c0448f85000a3df423c8f8f000e3dec080836d1f160cc4468894e848f01dc0038f7b038611e47c784d7000a3df4166803304da002c2e38f95023605ee044808b1f0a3e4423e861b031210fa08dc0071ef60b340e184791f1e135c080915280174a54b018410800b11e47c780071ef60b3404385ab1f0e01dc0028f9308d6440a002c2471f1600ac0128559000a3e540ba84791f1e00cc00e870b001611947c88687124e1202005c0051f2a091c7c5870b005616ac7c3800b004a000c03b855901ba001c7bd81bb010e05d403382cd020200cc00e87450ece56ec0bd811b0a1612bc6d242478b563e1c1e08f83000e3dec19882468b57))) (q (ReplayFast.packedGroup 6 0xfc7c182bf099a00347bd84e11f261bec0e280131e3609b403288bd2291046e0688f8f08e601cc0098f1b01aa00fc7c1826d00064cac7c288e10b8a11044e98f8d228a010439784271121002e0688f8f0016046c7ca846904f9046e00180d11f1e01cc0058f9508d23e448ad846301aa00fc7c182bf00ee004c78d826d0236091c7c5932b0532433a005c1411f26035401f8f83057e01dc0098f1b04da046c1238f8b01a23e3c039800b2465050606a803f1f060afc03b80131e3609b408d82471f1603447c78073000611bc2338f951f220b8c8ad411b81a23e3c00280031676054c27081b11f25045e2e3811681a3034408bc0111f2903460098f1b01aa00fc7c182bf04da01dc20f40bb8a3a062a01fc03f05b23e141708f9501aa3a9c05d8f8f0bc246ac92988e107c23e44313860501a24324a4a90ef1f1103467c282e700263c6c7c082b104de045a05dc0bb0ee200fc16c8f8505c23e5430280bb01b603540098f1b023603447c0813d0379046e0098f1b04de3e04068c213264502ee0098f1b1f1a108c068803f05b23e1406a82e7017643249528f808177004c78d8f8d08460104068803f05c23e5423682d91f0a022416f8f8b0576035408d826f1f0202ec7c4411b80ee004c78d904b2359034601f82e11f2a11b416c80d500ee004c78d85c50baa096c08d8f9108823e3402083cf08460344946411b9f2a3e1417380131e3610a4302862701a22d1c2118f8d26463e04158811785262bda068c0131e3609bc7c08f892646064c7c6403f80e2035403b80131e360194001915b1f22022c0688f8f007e11941e9826f00223e047c48f9526b6462c8548341058617147c58f7b03821f3c8b3842508150346038800308e6037401785e124a500fe0388003007e3e4c23a80dd00263c6c21288ae807f004c78d842508ca022c06a807700263c6c0088f950586034438f91ad0b8a00fc9ad8f8081a3004c78d81c51f1603440a740d59f0e000c06a84730236045c7c1411b85a617849e841178d26035423980111f2a000c03991bb1f0a0b2408b820f1df6111422a8f911f1a11a430283d1085a480c3ee40d585f23a9c7c780d500221a4c7ca81170282046c23680131e360b447c28efb088a11547c88f8d0c0a108c21691bd081505061e983cf243d04f600987a0822b0b4499a40d59f1e036c06a91a3022a0c1c17c846301b621340098f1b01ce24c42298f8c822b036c8cb40d581b63a9c06a927101b6004c78d8efb0d1e0c4c15382ad1f0a3e041358f831f1242bc1dd8f7f1f160a3c7e3917c81ab3e3c17c846301b6035406780131e36000c0088693234e11c47ca83111f263e4408a8041007e3e347c085c1055a4834300411585221a4c08a8f83027a3e041bc8f850c0a207a09ed3f5134608f208ac3d3027a10443e687d122da43643dc827b065a0b3408a81411ef509ee8be961305890456166811506960b3c7c5413d800a000c09e423d85224fd4105877b047a45b42d6860104f648341538f8485f30be47c185c506721d747ca85c71f1e238434990a708e60c3c08b927a86731a4c17c8f830b8a0ce48ec83111f2a036c2e38f8f0afa17ec47081170c6e118219cc2f91f060bfc2e2800300223e542e38f8f08e620dc017841885f31714169936126c61a4c18882b70c7217ea09ecf8909ae4044775407da23a0982034d0b1262a3ae2009cef51ef63c7403691f700223e5409e8f9300263e1c937877f0d260be48e28f8d0bfe3e3cb3984d709d205b4210807d201a3712009c06900223e5477a80f92162008484e91c9002501a67e5807700223e5477a8f7b1e3a3dfc09e8f9308de06d47c790a309ae007c02a94271f1a3bb41e78f8308221714034935c85f311cc3bf8eb921650b360e181c51f850a3e7c4828f1f0e0b4c163808924ee039c196807100060d047bd82cd22ae348c993808f23b620dcaa242cd81fe0b4c001846312e246dc0058f94851f0b1c13b808924ee039c196807100ca0014173828f04de3e0494f821308c60b3419c807b084e3e3403082f88673118c0388005007201047c682f987ae442c7c884651f1d0b3639787b507190a3e7c38f1f1f160a3c047951e851f49dc1968077000a0c741c687b70f761ccc8af907706a23dea104c0c726b63e0439b87a30e5e1e341048f8b059a3dec1a0828e859b1cbc3c682091f16031c9ad8f810e6e1e8c3ac80c91d4e0704147832d06860ce40a084cd09a63d2a147d0811f0a03f482c8f7e8413031c9ad8f81067a099c84082090bae3e12140c26d00ee466a13ec8e11f21091e7bd81c10f0102ee23682c300ee109405d8f850112091c7c18f0f27e5091e212918b21923e2c1a08f7b09a6070474a40bb858601dc05d9363048d05ee470925325d60f849a085fa810310942138f8f214e3e3203ec6031f2a3e0404085c51a2e05ec78d803f04fa3e3c236842505023e1c03b826f0fc601f47c1872f0f1a1f2c98b840f1f0a134c8089612850316847538693050203fc2d080db08e20c4494182a70c4d0a0607f8693022e18b4a21811a84fb05ec78d85a10b8a000c2f08f8304d64fd48a2872f04fa3e1c41b862d288509f603b963882f73c7485180f90efe49b47bf80211f0e057c7c682c300ee3dec09e81b51f2611bc268942727ee3e3c23985e1082e004e0098f8281033e047ca80810d26) (q (ReplayFast.packedGroup 6 0x130c110916884af095c57445558c865164a1685ca84af2e442ac8ba90636047446488cd0b561ea43d28789102a1eb412b867b0bea17cc5ee8bdf046a164c12886cf16a209c4b2385cd066e0ccc16080e90c7a11b40e08387229e44044978be684af16ac3d4880917221adc12b8555046a4e045f083830a62288a2abc28d0449103e1cc86612201095e5f185ab0f5220542ac8ba917be17ecb248be10c56095c35b86f70982155c51189f5081d16ae5c8855917520c6c08e832b070608d45118bdd0bea16ac5f187b10aaa20545ef964917c218ac4fa925b081f103c5ed45ab972215645d4811d063658645df832b046a0e0c511855517be094436791e106651566889924c8aaf0e0c5c844798da62452211c2272a19103e2078479084613cc5eb9375249915562f88bdc8aa72e341c495fa8a6318b484b447988f2140421144e586be0d6e1c9835a86f30de4ad3448184a240e223cc585183d118e2b695a684e71e141394445905a10fe40096468847103c5ea441f880a13b2207c4ff0b0a141460f84f917d24dd4a7f440d8b221a547e48620881701fc35795f087af150c0d743c1848a092431a9192877306d40f243918d0a1bda1c6c5db2bb10de61e383c526921c3a1adc31d1db9004e234801286a3025414b8fb48697496420b43458c8259621a1c35f26d90d062358587099e1024b688506867f1b6c38840b78f9a1cc420480b700f50cf623385870aa50cee08287508673119c9984313821e53a217cc10b03150b9608581c703150b861c18c7685b30e0c65342d38caa49d2166c625089a0ada162c62d26a90ab635090bc853318bc14382b6851f59c437b4281900a1e9c9e285b084fb1954387427b82920c74a5242538ca621e2126c659245d08f61fe84c6840b08f410286c30d8a1af48b082530e1d08f636286bf1ca23494653837b0706362ca928abe840b1afc1028e510d7e329c3608e5f0d8a34943618e2f16da08f47049385023a091c34c8e5a848f1664a5c423d8d7e140c6e94209809e4a02102c247047a196c1048205049a1b141d38d1a849b08f433682470cb60824102866b193609346bf425b8c760ae2126c6c31c4e59e4a7d89bf12de5304559838319350816362820519d6083c10286c31b75081636186c5040a38b41078d20840b1b141268205041e4e2c66c4205849a19ac33686c30d8a342c4cf89a11ade44542b480dd040a0d7cadb42559e825a3a126c66b0cda18f436186c50d2a09349248d0b063a19f4415881b26161822126c6c30d8a0934129c3a71a15093631e86c50d2a19f4415881b0c1209dc1be863d0cfa20ac4029399074e0eac49d8937175e33ec06e800f278603cc15a86391a3908f636186c10d8a08f2123c6c30d821b14330823d9a3e3934715820f8ac65312104c9b31c9d06f6049847b268d06c6715854d1c99064e0e99640829f1aac35983568283446c310413d860e0f12001c0710005046e251967c822f18fc33e40d58c72170a068c49d1fe1030e1f4842912ed02c696a917928b6525a040c62f050e189203fc439248901de316863b00c501ce07980ae807f1ac43548354802b0b8c9a6401387a24cba008c66f0cee11f4312400b8c5a4a0a003c689061d00060008f7b0016004c07e8006800b0cc41294003842644fa000c00b01fe00040098f1b1f0e000c7c1826d00223e3c26e84e5002a1cbc00580df018603040098f1b000a3a9c03f963900f202047c080390826443a00acf8700063e0c15f80131e3609b400580df007e005404087750b8a570a01fc0131e363e1c0018f8305021dcc00ac7f9000200447c784e11f263e1c0018f83057e004c78d84cd0016037c03280fd1efe06e42c380b103ce3e447c483b3076e3e2c19f89f10df2155c2aa846f0a163e54470866121bd00467c380031f060afc0098f1b04da000426680110e5e1f2c8a2813d022e095400a840c8023004c78d8f8700063e0c136800b01be2e1403f40038002002c0638ea7029a000c7c784dd09ca4f9a001c001029a3e1c00580df018e004c78d80030e5e58e47a64003800205347c384cd0016037c06380131e361f2c7c4883f21523e04137963904121714207846d0bb63e52000c0050006054c8a680011f1e045c0088f87057e004c78d826d00023e3c002800302a62cec00580df170a1c62008c0ff001500361b190ba80030014001815316760cb400580df0192004c78d8ea701fa03fc7bf81731f0e0d0419f834506763e0c7c5963304da0afc0db85c50001002e00880d11f1e004c78d80d5007e3e0c1368077029e17148538f8d0082002c8a887da801703447c78473029e171420c83cd001a3e447ca800300e6050408d932b1f0a1814005842c829f00347c88f9501a23e3c239800300e6050408d932b1f0a181401f8f83041e035415f80131e3609b41ad89d2828300347c8808b0282035401f8f83057e01dc0068f910116004c78d8065001603447c7826d0b8a429c3268f8c8283002c06a803f1f060afc0098f1b04da01dc032824c82373e2c2398003038207140db8f7b1f263dfc91284e12172162c8908580801b03447c788e10b8a00fc00180d11f1e01cc8ad80d505ce3e5408d82e51f160f74049847300163e0c15f8077000a3a9c86790dd099a00347bd84dd09c2088438a80370072046c7c580d11f1e433c00580d500ee) (ReplayFast.packedGroup 6 0x19c67bb8433237111365248a1d050e18bc43488650cf61134358859b06e2388c5238671158e31c431e86430c46222c1d4950d044e3ddc14c80f108660372638cac7143a1b048f5950d132b0b9c70c467194762874143867b149211343588371070e166c2c88a0505e619c433f882d10522004843964726a228e4ac2888a8ce328741438e2306e24bdc31788650c7a190c311888b2bc60ea4a889339129644640528298889b28ec50e8081256211f431e8a49050e18bca18886910ca113452386710cfe20ac4168805108a4bfc1138f770532510c27780f101ba0eac711950f06ea2b1c0c38c928ce32874040886505ce311c7bb8059044e54345638c710ce210f4add47b19476287443c8661111618f43d8831d1472520c42d872b1476265433f47b1943a21e4330888b0c7a1684143837118e20e1c293d089158d113650e8a3b050e50c435c859b139e18f450282f30cfe20a422690870cc2222ca418a39063a29f437192f72636149c842444d947650c450e844d140a0bcc4e7847d0c7a166c049886514921ec421e8671158e1b048f5444d8532113412c47b1939e166c35c8287048208fcadd95f3006e4bdc90381190fcd19c650e8c710d5a0c64359837f06f60f9451c92b10c7a0204143862f19260dd41c391a905c619c4b3d87e3149250c43678a0504a20bcc199867f0e561ec2338c37f06f6290c51c8429111619c4a4188570fe2512c522907f1905324e1bf837b14860c9435686b302ea0dac4a594c71d92222c8048c8389d62902638c3e50d6e4ac404082870c5e4bdc1b88e2305c61bdc1d885210da6421435a43e58d6e020414383e50db20c7453e8527210a4bda62ec7f92a9627e2142c62f0b520a143104c47850e4792034d1c90bc200d403480c704c10cc604682b111b100160e083311ffa00125efc09127352f56268877e977f031406c8492975f164c11a85b2975732cc2a88c8c973f51847374b858a9615246e44b6d87320dc24afc95f21892da6281850117b52cee25584ea9653433c2f64b0f8e1e4d243884a4ba1b61dfa4fcc03d01ce01e24e9c0ff0925273e1438920937f1b7c2af8710801710e400549bd869617b24ddd67d0d5e4ab2112c2850b5208924dac6c70a961c024d9c0e522a5189e36b84a32b1e189c88f92df07ea553a4d5c6612505268e07a915c9343477c01b85a92791267e04682b0932b0bcc5024971960a3214afd8c8092df00cc010813692bf4c3ca10494f8cca4a0a49bc9370ee524ee03085c1231124de8aa877e924f038490a491b89464ada48bc3150561240e843935091a335943238d668c4f1b5c313911e85970b2c16390369193044c90948b18d8a1afc68c48af86f61562456c37b18cd225e1f484c6912304ac099803690a3571c87d478183661e02342c0fd0d09172e36385ca8edb14c43b6484d83663caa002c2cb0009211e3649532907f1aec701483d8406587a013c5ad004d1e5606b879490631194910434981fe0d22156c53d055908162c282048bd317a44dd482781c258aa40fc3072be91ffe23e89268ffb133c4fc47f9831e26523f1c629120501c603889b4804700bc01147dd8c6a4e0a3dcc53525550b960cb82e48f6f1b74b5547b58c5259aa3d0c0851f351e761d4959886b30c841ac479b8daa37b23cac39f2c4d008e00d80228f1f36ec6e9854d1b951e261228249042a4e220c9c52503251e0e02e910e8f03038c5d5477f8376597a0cfc2972cc102ee0e9810b033e02ea3bec2dd0c364ad23a3c2df04c915663a38cc90ab252aa1e0c3c105711dee17386828e8f156435b87470eda21b23b8c63524b51db657880628ed31ebc19947678d661aacad3852321c51d761cc91008e9318ec1b794352b751d1e3a4874719251d462b892508e931d24638474d83fe4ae23a5c635060e0f049c147498ab232b428293751991160685b8475018a16023a3c559195a13e463847238a6e483238fc31d06e24d8c1864699aa1617f2328c25d0449156632886990ab2332448a886c8e331b4420388968ca3156466486510a8e122c66386bd0db21b4c36b86d5188e332c6498cbf2966190c42c880118e2101ca9646998d3258dc2ac8cc90d6e14fc85e46998d32156423c8cc88d332c3c2ac8cc90e3232fc36a848b198e19442a38ccb0d32311c38f891518b91c7ea0282f312be216a38cc48b198e19442a390ed19951c564c681528d3315644c68cc88c4b4c0c97245b5a98e0dca2acc6510ab2332c2b18c930b6a1aec27b8c828b6b14f437b86990c6e18ec0138cb68ab319442a38853070e448c37c871518ba51bc312831d0ca2151c48b891b0a7e0dcc1b881830302328406885b5192612642ac47158916331c3288547224621243958853070e1c540fe928f0d051c5638a8c830a0631c238ac6bb0a761a62383c59925591c163219088888b164c222867c8df714fcb5e46518ca214f4942469994960e1437b863b173d1a562c996468d0b11dc00a465b8f364ada328d2c110d9193ea2e85288c9b14ec942464b84a2411a313d2df09d918961bf8a4a8ab31564641461da24a05aa2f5c5eb1d0e191c74545eb8c82190c741434988ee0d2211dc26904160a7c07280450475177e37084ec8b97165c32385ca8baf190497893c08ba3189430f82dd0ced16ee9ca867c8b57150426145598d761b9425194b92cde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26f635786b3137930de2b48c3729da3c1a3dbc7b707323df4ae383651e993e0e1c18a549f030e0c5054be387022f8a7bfd63d18d92a06540838318c93df63db8f7d0c0130de1858c369efb0e6489085fc9ef70e64ae383c92b363dec0f589491e0e1c3a7bdc3992b8e0f24acd81eb1e0e58947b9c4750e2530de1818f07186d3d6e1cc95ab2b4d2a261c18a889c9b1c3c3568b6c989f313c5c8c383070a2e42627ca3d0702288a535d27903160c9487a428f8abe0a3a3dbcf5b1c9a1edc6278e4f14d53d6e3db8e4d192932fe119916b05da54ea3dbc7b70d6e39343b68dca8033006465f4a478032291a5efc01917bd329e00c8ca68c2f006430b494f8032253a434c01910d1268600c89a08f0700643c14b0f80322c3a448c01911213d3600c95928d0b00643424625803218921bcc01906f11d2600c8748837b00640de431380320c4a2d1c0190b453d2e00c90f8849b00641264e79803239e27a3c019227d3d1600c941a801f006400740158032005258cc01916313cbe00c94c093c700644f14f2b80324b12790c019256534be00c8d2e9e3f0064a4343c380320f0a76ac0191da93c7600c95f29e370064ad94f1780325642787c01922b13c1e00c92c69e0b00649a44f03803253ba1dac01907693c0600c905e8feb00643fa44898032122277dc01923bd3bd600c95ba9ddb0064ae44eeb803255f2773c019277d3b9600c91ba9dbb00649954edb80324ce24f6c01913d93b5e00c91b881df006407741fb803207ea761c01925153ae600c92329d5b006491b430380320c0a06ec01901b900de00c80369c57006484147b79c563ab47268dcb00321b747f587b70eda1a9c8108ff7235d3ab67268df89d4f2a441c18c749d2b1b7c1d394c51e5257043874e8b9022591a728c81b102139362458e2b9c56386472686011c9f1adc3b64e4d9c56354c3008c4f1c9a29ae1c18a6a9c9b1adc29f85309c5738ac6e54d8b80321b4c2b18d8a9c57180435b8e2b0ed938b60c195889c57180435b853f0a623a72713c5e7256138866e58e1994d60e0c6274dcb86f60dfc51e4531a17a14c40134c1380321b7c38883af1825257611a895c888700649bb86330caa1f8c37b848f090e110cac88dcb0c3d1f8e00c92410caa1a84351827d0e1a1f8c24381d905b646ba701c5452bad37b631d80ad056d206639588190cfd372e354827c9b4b00c4b1f4d8b8c2e45826bfc6db1fc5349600c95f125c210e4314836d0c46123c9194d23850e40cc04044c988024f6c26448ff91fe45e268ecd1d06da57c268ec62d087201fc31185a1243525f697086af12f92bae0c1837492fb14dc21c807f06da14b24bcc5330caa18a496588ca8bcf00642f3496b8032157c9bf8617119525a61c18a8291f7198443c48cb8abe1c320c9c1930c3d21d629b91b0851f569c35086ab299a06240c385330a5225f414748718abe163a259c01927a64b5414184b28d3f19849e5413b87ea16aa00ccec300320d9409d43cf9eae171c7b9413b9d86006468e93750d3e151c43a83991d9101be2cb936880db0f3c1f7401992f23b0c037806d040604ecb4b80190a7e23ec37b863b2ad904ee036896880df50f4036c13b1d8623ec1c088cb07062bac4384025a592091200cc06f00da009400c896a9a4309447ba4d1f92ea018a68ecec300de01b410181709a37147496149ef8a6a27ba68bc26b1fd92606056825a816702cc03d496b826e05aa4b4c9690a0613f44c0496992d613dc4b44d0b8daa1bba67ecf451ec523ae0fc88ea99f70a341bb4ced8c5e4b9c97b4ceb945a54bc5cd4ccb894a4212519ca3307062e82664d6492c2a19fa663c543099532fe35d8bf5097e1e0a65bc3af2cf132b61d3827c97272e642b0c501172507862b081e0994f023ca2b4bababaa2eac64d4ca195120e0c6364c9385263eaa641cd57186b0dec6394b87986a0bb46d348b18d8622c253ec53b0995291e84184c8929f525491c492f8c7e2e1a459d35f027d21a644884c690cb12746af44b3896612c401b47b18e1e160a313c5f30c4d1ebe4a785d08ce312fc86346178e221a142c7444da0763a6c2e143e58db21bba1c8c3a72b0a538c38743018d824a9a04fc869143a2194143809f06021ac4354859b0b424bdc711844d2862490c32a8a470e1a578c4a591b922323dda180c09f143a0a1c95887e30cc2185a04fca1d14760a1c44583e514720e243658301256218f437f88590f5e027c71183190722094c524892f14090e4650e828706024ac4338862f28621ec4008409f9476287418092b10ce2222c1f28a390d960e2431e86ff10b21ebc2938081050e21a443283b101ba0dc41ba83190d4e0c94191818b087a22cc2908a05013e311c497839129b61ec4a1846718cca196430bc44d28610c061f28a1d050e18bc35885a106e2388c22683b128620b8c1808623088e311a1f2ca1d050e18bc4348865063a29f41b883a307ca3ddc14c80f101ba149c2d0844d2862093433886228a4f020423e92b087cb2874143831d06e20e1c445861725620f9431e85268c2f28741438a7d0c5e21a443285a90b36168422694310c2e188c32b91b9188e31c602c82488c2f16842cd8a1d050e0c741b883a325ee29f43178617148e483429093ce948f2924563844d28622874143862f10d2219431189212562291c3588e230846) (ReplayFast.packedGroup 6 0x122c620515b8b2e191cb2350a1a6d613a283bc8490e56523a647c6e90bf931e6957956125320b24b074c6598ca140c27e8c7898cb319c27b8c648e4b456c64787251efa45b48b38f7d0d72428427b90772bb545b6076837f1c4213f45204f7d9efa141427e8c8ca2d318e4489514f809e49bc15c4c8f8e4a453c1bd9169191e13dc63f51698d8a1bac421881b0b2a424c84a83e9044e428427b916712ee576a850cc7909fa31927f6d0a11fd9459e1bf8a6d09ee29028a8c13122a1457e098902122b34564448514fa29e59528adc37b0e49453e8ad915f1fe33e1c50e4c039a7220947f8967c90cb5384432472583da41f48a791668b5f16542d78c030e49459e50e863b24bd27be1fd89eea2bf288c8adc5410d7626c28acc3230506455e1bb8e2305f145460fb9304880318dca0f40ed8a7e07dc09881a9198e4c4420080ed2909453e83e8f8703d945364578d76a2930dfca754a73a9ce29ca8a3c37b18f945161c08558974f50e45d38c38a28351ec61c513f86f62bfa89ec599107d30161768c04a2770bbc5e1513386f628161bf8a04825b04d40968f20a25f094462d504fa8fa38341198b8e8ef71dec4c04fc786fe0dec51c4f8fab3a36726f2c5771f1d2b3e11383e912ed29be1c18a6e9553323c1c18aa8932b26545674a2380c628720c2c02b030916762cc859c874b0e9451148c98dba3f1a259d39d096514c62a2853086630244198419f81c2067a338c3d90ce10d1e3db8de4857f0d1c464423b857e08ea58cc06522911e760468b18837f035c3ce4179837e05e279ec03d1e790d461738350867b06e419e4f1d81d646fa163c0e928bd0136045804c84230b1c1084c1f96d2307a4f1d5c713c53b6eae38f1c80df1b340374ba787022e9a4bbcded29ae25da5b4d20b16d214145f64e05a09e140427d8a948df7448c37d88489b7338146e484f71b71381627e85031c0935761d583a91db50cfe1d5945b067d21964328d5ca1cb4394ae84f17a4ea15d478b511f87323e9288ecc1d19b935ce647837b1ae5446ea728c7ea21f04c4892883c9ccb27dc95789e69c0f05c470392129c93392424e8e64a2071b6c4b550fd87320cfa5c9cb93070a528c51f50fb87062832512c383144943e61018172a1ab0e0c86a8a1ea1eb0e0c52f4fbf995e14046424a77a9b60e0c53b4e0782e604240b84a759f7e547453a4b9f9c0e2e7a876c18721be14b4870c6b328b5437e0c3852e9daf3b5c1518e22830b00cc00e8f1d1dda09fc0c280dca18b53e42964c378e1630da719c6c1218906c60d8854b1c65280e1c183811405435e86b8a030702281286bc383070a2b8a86ac3812a69431636186c51a213dee1838f7a9493417c52450c180c6313a85bc63b24c141fe36d83992b620a3cad38a6b8e1e29360e98a6a946728cc83f8385149942be3748e62a1530e0c50450a189fa140c6fd509f83fa018a574cae91605285658683831429424678d94ec835f016402e81ae82a312bc0a85083875a197c9f4507f870228ca83bc639015141d618e959c94932e741c280631491417e1c0838300c628ba574c38115d141660fb8a1c91cf239c5884a178706285a1cdc6b90b3643f20a0d363028105261af839b02920d4a827d2fd15310546372815092bf1004790459d8b3a257a7c5c48f090e03721d7c6df075e3e2a825c63d27d1392e14393b0973f2e7c725503382da05c402890a296134ba45844255863a0e4c0318254a03b0c741c98255a9864c24a638254a0231aec25286b49ffb0b9c63843a387460e9406e4ffb962a0dec59e4ff38a823fc426284c307ea22427f8c541094e38ac44883fd099531c61598c7105693fb66df84f71b5d3f8ea8984c49fb74454241919c9f970c741c994c929850f5e09883d6802b080400a4fc78ac6185a4b5c53312d516d62da835c9f87120c7974fc18cda19ac06e4379873a0de27dfc37f07063162669ccd306f630ea7deca8d132b0e0c2ac4663932a19fa14ac8790cc619941da829501b93ec63db92728cb7128c29d865b27092cee2ad8b3a9b7b1e3c2a585511b793eb6056854503551bee32088188c4b07f49be86250df53eae331866501b92ca659492829f430e6413e95a71eb643040e992b92b613e467c88a0a9f370ad48688c709f230e0c5814a23863a074c1b941938caa18a4169827d23c61ab4354819306e51ede51194dd0f6d0f0e36f911506be1d442b983030785347e3b886bb0a86347a0f8c56903e1386636e856d0e212e465f28a8b870231d251ec38117ad288e70c84791f3638647c88ea71f56288c1c18b9111fa0e641bc8c3b0d8a1bac4248815160628f463786db11f61c3c2ac863d0c76206251ec5932c92591c2ac863d20061c4a1bcc6df06be0de2511c873147a0e041cc8a231f422a2c36d88fb06f22a341af85951416295436291d69f572a3c7d3c38318e53e96802870e901f200c40796589f43164c36091d714153e6e7c88ca09f2b1274b584f938dea0ae230bc6170e1938667c88e191f22372a575c17d1e3507ae0fc81eb21822f7c5754f918f6e150c35d8af10a623dfa1c8c6df07213e3e2ba80dc961f0efc5874f8d8ad219cc3894f8b8ad21c427c4c7112b8a1c3a0fdd25d01ba07ec8e74f878262150c0fb81af08ae331a7c2c6d30c2e54427bed5e518d53d3615982b701e20c522f1c5e327dd)) (q (ReplayFast.packedGroup 6 0x48bcab4505da1664e5a5cac5932af529065ca8385148135fe1cc8d7e9c6757a49cc8e32952f164c54b49df8d6e277a2abc5a90aad054601981508ca316943284d258d7641722d3c5a7234d04ee253813a83f714fc0fd41eb890607aa68ec7091bf125f60318a328f3b349468e897c8e93023c3a440f181e21e7291dcf1b05651a7e2b1869ea123424406e5239850e400c96140ef903e1f741cc827f25725a1c7b280eea46f18bc7bb82992b0602340538aeb076a149c35885e703024bda919c6c51a110a9e92d8393054e4c22918c6bb24612bae1438d2306ea573c23e8aea9c770e4c71d52318c5e4aea917c381070628da916c3812ac548a689281650995489610f862095ab2b541c18cbca447099416f83c4a44300c40c5521f887653e290ac303076a0f12296c08f012614b2908d107143926f6064956713793e3e2b191610bb2534a6d3cda31f1e369a905d1af17bd32b636f8cac8f7310ec3dc52038dd24806a8585fe916b18f445a51ff8dbe0c748f5c3a727d2519c7d24869894621a28f4c3a70e3d41d642188411036421c436888b20ea29da8f3c8a11eb23d4a096c6af025a59b28f1d30929864d8c8f14e3b86be04f26efcddf09f614146e44ddf9c76377a51ac543146900fe1af803ea3bf2fd422650b3840605348ef90b302e1478ea6383528ca30c7c32842c785820b1a8f0c56d2229477e101814d02d938ee27e8e3aa3b7441c7be51cf8c56496a8e6c3811771244e3158912a3973bd4b414a578706295a8e4cc4f0a0628928e3cb97070a290a8e2c38314b946fe1c18a12a37b195449051bb8732064a522d1bb148929361cc86dd2c1249d42b68a4c944b2894aa151bb870a0e0c5cc44638dba118a493c1ef03fe46da166c287059907ce0f989269e3f1b8478f4e8b82e605bc0e481528ba310e416284770ba12ef67458bbc877756d41dd8370a3730284a5e49178122023406080cd122d46de4358666a35f0314adf50a1a10a531c2754f73a142139a7b2c4771ee50a9e15391769eb322847ac82691ec946b632a86db1653168459451ab88660372150c2ef0541203e4079380a3530fdc20046678cd2199c06e4a978d9e0944af5916a952b0e7ca8c457b8db618bc33089ab0d3e1c3c23d83a10af527be4f78a95093a2a5a6f3cde70c0139469d98e512c913a2e9c395292c912a962ca95e11d1527be24c849715490fe64f783f8a3432b2455084f31561455e17791ea9f1b035c06c83a11f193f16143915687c70f8c2304619880e1862722ce451c3a13cc73a4f9f9f3e3f14000417f8ae605fa8c0c24d0c41434e01784032ab5396e6b886af2ab1376684c86472bc2215a60ac3711c460ec2308c8e12402187a133c0db04cd12c62d484b08a5f3054a3644b18bce18440488dd8887b060c29c84b1087a14ba714c0db1c51277e25695468c33164c2e492db0b61184633785e70c32184406690d28ed31b2c37f876910b126e6b5196a12d4d06c60d891a09333460472d4983930626644ef84f31371434e2d38dd921a619da8d3c4372489397e99e852a836306c472f85491c8d46860d88e76a33f18c42e150b380a242ca8cdc4372445466606080cf092546462e085fc93a756e44e9516791c24fbc97551418066100a894c4c30dea170a88ed0cf268a4baa609d613071a2482592cc13164940362a084609c6b3d642108f56802300443104de7a19e17649754dd98c42188c04985e69b97017c2014dbd96e213fc5aa4db3a0323ebc14d903685fb109c212906680f303a413682fd233e01e21dfc3bf1c0d363e70383c69aef44a489583c4970b0a8cb06478f9b7a1e3c5c28dde99c34ed49c04c13a01a304a66bc0e703cd334e213842520b609bc81a45bb8c8216ea609d49f1be92cee59d8dc31b6613cc6ec4b3b9676514c27a8e34967750ec7074b259bce37c2523c6e5029a2cea412c56318250fe65928d3907f6150431b83f91cd60164523882500e526fe1d389be98834c742d18f2a97e71edc63b47258e4a33846208cd30e4a2fcc8b48ba681db441c0764c418e4a334c88e8bf3174e310435f8cd722ce33941bd8c4c99af335c1bd95dc99b7372cae94cd38e4a336c2828cd299b7336c1bd8c4297e73f1c8a047e59462047c5f947258fca1c94b1b48718a6621c2539c04f05711f963f2872510d91f963f28725115d1f9639286c514e6368c3f281f7260a156408e86eb0636210c42487a70e560cac113877a8fcb1c943f287251aee13ec6c781f7260a04c427b8d66a30f2c941fd88251b9709045234a7389161c9453987e5a20e1f946b34a738e4a35dc245872509f6363a392ca730e4a372c08d8f1106f6461637494809b97372cb2a51678a7a18ec84696991191372e3928dcb2a16459c53951738122023415b5167a2ce1ae47d485012291459e08d8a6c9b97372c50e848b00c5372e3928a7322ce45cc53691670a06372a8b9c6c522da0fa41bd9093287d459e362837b1882122c88394bb18fd31063758843103620145674a7394e628745398c410e4a459c2a281f726e21b1437594b120ee55ca8b3ca2314e71c948b3811b22e63c44539517d8a8a1fca8b9c5450fe6459a8b6c4a30b55459e6209654959f16548498acf270129ce539850114d929c61c18a709883459c3928c4114da140c71051678e4a3104319925f14e614147104c41a20e) (q (ReplayFast.packedGroup 6 0x9bc13689548397072c0e68ec896cb3e7c2698fe91a2e3ce2596cc0515da2cb41788b64980b301489d8d78965319845944b6799a63e7c2108f6296b72d9c5ad5015ac2645941584fcb803a45027e1c2d522013e7e7ac9026980b0bcc6024f8d86fa2bb277dc4770ced397e29c8e5e9c570a0c3284cdb8b3e150c0988cda99ff3e7c2108cfe87ef1ae41fb83ff0b723bec4a74225847e08922cfc6390b3e08fc2e1484b8d5e212c7154f038a6e2752780c54d0d91155636385549c671adc5784ccb99960be480a4d9f8b2e470a6c8c0632165257e2cd80108d931b2484c942d2a55084e252821284870fec20042138d7622fc121406180c200da096c95f0259050610981409a8b0d1c2a58dcc9a4b45ec1a94b59a3c61b8c7e54607823e2d62061c5d70186181a63cc641101d2d9e27a8b66972f54245ce4b098ab208d463c423396124ba41198b9698f3156411b8af69207191c481930d101d10de97f864325e10fd62d08413086e0fd230cc2370c310fd61fa83e689971b349e192db2a5504d609d8f0107fa04d42654c3783ea04ba5c9c31d169e47aa08bcb93022d2f366cf837b19852e4eb0a806e8c131b7c3044b4f863a0e9c95e4aeb80e640323d9c6332302093414591ab0c3d053e0a6919d073a1ecc6c8814f2b9a59d256dd5ef1d6d2b2e2d6904e958b18a48c04aa3850657f218fd11920750896328831f0436089254ec6a70151267e00d90d2855315042d383f5086e0aa4230427d8caa09f438681d91f1518261d3902883d302444cf4193815a1a4c6234129817a06ac392924d0916121c2478193004604a20c9c193246904a6247848b0a8a1a1c90786a3025207a4304419383261a9c6ae41298a8a04a2526c2f3169d20660c083768f2310dc01b41a98c5a1514a2e8790825304bc40c8181025206a2520c6a714530e647fb8bbb2b4e3f0c3874a278ae219ac9e541ab817a07d40d541ad88b21e0a0d5c0bd035a06ac9264a258b5a18024f7caeb188d06ae056854503560c1c95c836d276106b692880bd035a018a44bc2350ab106b62d681ad2ca920667dc9329051a00da097c12f17991e4621c91788c1318b4994861f241246aa0d6c0bd03ea18b48788d71035a0e5424dc3971f1506b62a289750d4e182c1b9830b02fa18b48788d71049a06b47a54459806a51ca225c0290769108e33395ce847308e47814279844e4fe205ec0bd0e4a09e450e88fb0886108c53b44438c5a0a1c14c80ab014a169c0468ef51db6388c6ae86670866188a13cc0bd0e4a09e4225844281e30a1c7bb82990b4e02340558ef51db638a4078444b91161b1437588490e56287455682870b4e112c844867f070e0b9c95e874906e9112e50e863d0c8621e453b444388860e0c05e837b14a5110e05e83eb98720dfc51c4279817a1c9437485ad04f2094c2fe42c5850e305213cc0bd143908e61468eda817b08e485b80bc847302f435d84430c060b1411c90b32b6229341c082790d861b145d642798472110c05e8381058a42cc35d86032b6229342ca86eb2126425442183e907060c9c41a898f144e12745144239847202f435d84430c060b1485995b102ea2934aee86eb2126210c1f487f1131e29145209183238d08e605e85410d7642f411c80bd0d76110c30194dd20fe0a3cad88e331f1a0be46658897212508e616290b2817b110c2258459103202f42ca8a570d8a475c87d40bd852216544f786c506361bac84a90931086210411c822f07d6206c41a87ad255e126424d95f70e3a31e43c887db085602f423482790c1127be1c194f09033112c8c2445988962b145c9844b90320e6414795c7153a20641cc95c708b20e04225481988b2110c162838314d2165436285ad05f6425222cc443058a491422c8c89073227bc64286eb1092289431d82ad271e206222cc2c508b12a7615695a7037e15a42b3909093df0e64ae38fa90d42569c61b870e88b316b42818bf288872a7431d9261153a110c55194d10c760b1429e82ad0dee116435386c50dd60e0c4218adb0fe2569c147938b21c6151c55c89ef2b292a8e6a282c51a4a0e0c5518acb09fe2a4a6a3c38314d1110e54e84430ab135161cc92388887110c9264d258c7614f49c886f70d4e1a8c73f4443858a110c559cc890a0631da54eca9d1a4a4f7a54eca9d15662b161c083832a362892559cb93153b0b145598ac521660e64ae38a9d27b12b161c08ab3858a15649c890b3153b14f48d886a10d4e438c5dd95a703a61fd2225c53d1192112a22ccd451a8d0b168918843058a2acc4029381044e49349bb881f0fba09fc052848708b2483c1da86a72572329c1b942c5858a15641c1924d058a122c56294dd0a022a72559d1c9224621243958ab3291e28ca559d3df058b495c16292510c5a49848918841210e1afc8c2838315664964a03854b0c7a48f43805259a9be2a62559cab30a0a2a1292bd1c9249922d6a0388b5276d4726a6e91c88f3b10e40408d230d5e1e728e3d1c7070655748e35251891649362d696549cff0a1c95e852726320ed2162c8750d4a1a8c16292e10c7a39fa332c28710f2199460a4903a5fe240c401409f86fe027a922d5dd2716508a921c63d10f1155e1918556a483094465a51ad8caa4582795c5a11e553e763148f9d2c2646b291ec3872b9d48be6f29608a34f2b041c18ca8a167) (ReplayFast.packedGroup 6 0xd3c7a391630432434400c85231b4901867f280c907aa437407f9039058603e47aa80f31f5e00ec04280fd201e3bdc0c892691fde01842348441208501860da84cd07aa037c0608b191266272c08084df00c1064607c8f5501fa403c26680ff20720b0c03280f31f5e021406f80c5208a161c23781b9228639f40c681910a16428480540c38b2a030a3a4c18319d91a660d480628cef075c80d45a796260e0c50c45919dba2f7c3d8456b8cee46dc33944ef836e1d0a20ad5810829108e252853502763f8c4f141af979a330c56b8699035d06160c280dd0316567a0d7ccc3035e2b5a130d2bd050e573c69190030b4e1ab41ba931908fa3b542778748835f07d42c88a8f035e0bfc1e441af8b2206bc5428bbe835f16445478423035e3a0c008c62f257a0a1c3588010835f108c1308a8f035e3a242c88e87151e27cc73a93bd1cba14e448681830d6623ac72f92d50ad60372211c591151e27cc79780c908463e943508af084c316447438a8f04c234fc4f984291a4623fc7418e5d0fea39d42f58e891eca3cba2f5c6cb0a9623d22c8ce87151e098469f8387072a0e6474486cb0b223a044118e830bd643ac94d48238c720a1c4af459187323a241ca8387151e098469f89f30b5a276c317828700221abc35886a30d5216a41bb81750b2218f43118ad3015248dc0c181811cea3d140d68e5d2cda44c470e45918b220e6474482611a7e1b2c1c38cc30dfe215c40288231705276e74383991d12098469f86cb070e330c741929b10ae20144ed4ad395ae330a4edd4af170509861af82608337018c95c819b13610986984839326c634949ea8393273e098437281f516b222147224261a6122a3c141827f063a0e4c1af826106a906be05681af24023a020d7c5ad13b607f429f87dd035e1d2a547ca8f19852a166619177150a0c1c5474a85950a2a3e1c08c2a950b14fc3f985f89167039c8a1465787062a12284c38315a510ee26784210ffa1f443f5850886171d041c092868607142c2bc424d807e018a0fcc50f02f100fea61930905160e4c5a4803f03f209341858ca727a9093678783c883f307e401f839308762a3a0fcd309007e2d24145831d2042530c1c9817d08663d2c0fc80dc807f0e4c1a19309051a0c745a487b511660e4c01f9309063a2d24314828b2042530c1c9861f0cae2d040c3830301ba03f41e441bd86be2d24964859b26120a2c146831d20425aeca618393078a0f1c18581c70336093490a9343037a487c5ac4a8395062bea5a4d30905165aec1af839316912a0e54196652ad62e8a5a4c3c5062207fc9ea4b4187262a3e1af8b5895072decb328c22849f02f4ab5824e949f51345274a3d8dd246a24b6c6e923b65202332c96d1be6595435c8fa72afe2a3a20ac59b110e1ae43ce8287256202048cd8edb1dea105497b8e7f1c4619948428f2a93031bbc36a85fa92db1adc3258de118e60e0c2988a8e8c97192c61a91131aad192e679864b05ce320c639831b130225b46fa9375078a4e5c2f88241070e376c6f4854d147a2d02325cc7317c626046798c830be237a44b6864b1aee2d24541825117ae40e433784ef0b36149a5ebccf3130217c45eb90468c9733cc4c0896d0be237a454182cd0cde415c8b2864b16910b3631c859b059a09625ebc2511bd12d06365833317f24432541c63d139e2c9251ec251169126061b28c8292db31cc1bd84791aad25a64568fa484830904633474d8e9a04f2456d5812471090651e82411b7e45f44b4450d8e4a561c18044b3969e1f9a120c2410b5a1edc6e48dc10b2612cc6e18b41046a16c440187ed22b633a418e8902896712cc2868dc50b5a25b451e881f8c520a1c183881f18e208641918e7e8a1b16b490c82418a1a36fc12086b718ce0e0c2988a82848314341208c111b89090628687b71b9236fc120863d0ca6370c2f98dc70d7e38fc84486eb070e210c40d965904ee4c1a286d0f70c721ae46338383212e2a0a120c24121e621e45eb42419682370c6338241115a36fc3db8595046a3724a20850c915b17bc120450d8be6371a259c37b1a9d09064568d4f1b8a370c6338f5905ce0bbc5eb8f6319d20c6c1208dbf0f6e165411a94af1b920e0c40188090c821b2c541908710661bf467084950a1a151c96a8dba848317c46e3824124563722120cc670df219048448807070e09044c089688483151c1208383150645dc259878e9ec7353c633919d1b9219047b18dbf0be2371c8918f9f90921cac33e4f63846a54f44074f59915a353c6e18dc518ce48ac6e486412c3a19fc6e3882b100a52bc2f88dbe9823371c33d965496d730441768b6a9e7303d49364f3787062a423a6c74d06cd3cd6120823f006d381670291a0867f0cfcaaf423b841608ec13496b69c1b2b2c7068c5904622f2271fc1ab0e492e7e1bd907c84df09bc5cf8e3e9c4b0e644f792388ba318b42e84583a8b6160a6bcd2f70d620202154c23f0c6e15041548891230d25ae951896a9a2f1a9c1bb4c0584d609a47b5926f20a91f9e35c879d0b36273c14388870b4e3b6c77a82e325ee388c16290850fcd2d9609881f72501137e26f84d921a1266642188410fe2421c45a49558bb24d1226bc4e1262111ae3ac87cb09ae11ac71281a484df2e7c4cc426d96ca09b413782691eb2134c79b426f9ea6134c79a426d9142)))) (q (q (ReplayFast.packedGroup 6 0x41144b9819680bf01142c28019020e410403584571f5e021402f904308ca04242368f55104e03840da872f0e6a133426784d30eea41147f784750b16075c807852f0f02402c04780dd07460aec277903c8213041c8208425063d017e0839041224a3d5421291251eaa00ec22b8faf020e410402f88270e5e1cd43ac87750fd605e425b81370212042c7f7900b09a61dfa0bcc03b008a1614b1885071fde133c0848155208a252c8058781201d041e083803b008a3f949b28e9b097e122cb3e8600820f0f54087810d1dee011e239884e8077011c81f803b1f5e068c807819d201606cc022818d0b0a041c7aa804101ce07943b98733084e01ea083c03b1f5e0674805818d008a055c7f781070b0a3bdc223845b208642ac822850f09a2119c0bc431fa24a3d52023c03b1f5e011477b845f015100ee1a0900f063e3d54023903f008a063401d80e11dee115404c90ab0e8241143ba8984868307dc022431f808e11b481f4219a08e0b0c81c4047808e038407182191ea9011e1ad8fef008e0d3c0cbd00b008a161421388270e6a1dd43c08340808f0d6c7f7818d032e41042108047063e0d3a0cbc197201e023c1ad8fef008e06340228585003202643a0877503ca06e40db9045207a11fc1d184d686b70114023818d0b0a02643a08775077207dc807431f904e038492343138cf61a4c3439039208e0b0c3bc42ab82123a7a0eec2bb01b903a624180dc81b305847aa404581b203a4300804501b2398c0ee903f076e3d5421380e9008a03644dc8df929020d6c77b81ab169608d491a831f203103a60ee903f076e3d54213804501b252041bd8381070603a464a8c1f1e7e07d45409527152103a602281dd01b20edc81f8f55084e01046fc84cd1dee0e041c18c1f1076167c31c8faf283e023402b82ab062640e4074807b0e5e1f2c2ff85c50dc20f7483987830826410206cc0d926ca136a06cd04526ca03621e6ceb31ea9036685d86e903ba40fc00c84d9201e161c1e6843b0be6410420d841d0dde008406c86d9216251b226cc16102aa3d547f7842709a209021e6c1dd207e161c21d9041219e410c1e88467214a3d54020842701ce01ec3c7872f0a161efc21541dd8032017c1e6904109b2137c82284cf03b9137e02284d91bf2136e85d847520362d5c0eb903289b313341e6904108da3d5422b84411f5e06d4821446d80be0064858444d88ae3eba204cb250cde411a0eec241084a07721eec10d008a3bdc22643cd80be011477b918907ba402c1e68e9b020204340848fef081211362cc904d17ea1b546fc440983760f54470841b261e410c26690450efe143c79d43dd808a017c8c48637011e042c790844d079b011402f91890c6e3bdc84b43b780323aca1a7c1571ea90d060aa900e83bb42c47aa4045808a41041e681dc85bb40647aa8693207207ce4e5829f03e5077609d85ab09464272022c13b008a40fc2d5898f09460b72022c34f201e12dc22b844107f63ebc82183d3008a055c7aa8425036a1edc1a084cd0cee41120dac425076d0116220904308ca115c44d8faf069e01ac7f784d3201e3fbc0da80e3003205c48fd926f203240e40228f2d053e1cfc39d885522aa3c7415e877f207a077481b434f869e0f3622a9260876f5afc413434fa07e16ac4c784a321860b940aa904520163fbc2688a4b0ff90b7684e90410842090426984cf1fde41140eb856e8433058480741ad85ba40da06fd37303590186426900a8033037c07980f91f5e3d5401d8019208e018404d807a80c3006482380f900c23d5404dc427084a40fc0a1904080c31cc439e80f91eaa03cc7d7803b01fa403c07f903901be01840db81b3207a026c80540618e6a1dd4398873d0e5e1d9407c8f5501fa403c0798faf01fe40e406f80611fa606540f1819f076e40dc81e836d23e6402a030c0ff207203cc7d780f91eaa006482387310e7a086403042f79296402a10ccea91e5a0a4414b90190efa40da030d0430432410400c90471dee0184019810d021e178a10cc72f0f96006482380f91eaa01940798faf010a03f480780ff20720314232899b2c5a3c7426684cf0b8a40f4822921b0e16124480d40618e6a1dd4398873d0032411c07c8f5501fa403c0798faf01fe40e40628061043216142488781282a335c332900b031a0bc40c5926524d63f9481f406182861a1c81f80610cc9086600c904701f203f44aa900f02e22d0c2708587208907761b6900a80c30bbc9324019803240fc07f9039058603e47aa806501e63ebc01d808501fa403c06f842703be1cbc030904508de06e43a1406181be03e40798faf01fa403c00c903f1eaa00ec21381df0e621cf403091f120150186398873d0e5e03fc81c80f91eaa01940798faf0076021407e900f01be018478e903d0137026c14b819186da40da030c0ff01e63ebc07e900f00c21cc439e80c9018a031c0608ef708da11a4820904307ba14943fa8753235e238486e8fd309b2174c5fa878280c31cc439e90391e5a406200cc0ff20720b0c07c8f5500ca03cc7d7803b010a03f480780df1dee0184820846d084a077c39787310e6e1f2c78e87430e7a1e8c81e81b9036606d4822900b1fde006480c91dd053e07744e582f6803303e407e81730222030400c84cd09c6136c20483cd0f05006608880f901fa03140609071057e) (q (ReplayFast.packedGroup 6 0x13342679311208211cc84e841d07be51fa023c105031e143c9028fd50ff1003e00c800f099a011c7aa80d9099e0022023c075001e133402f8ef7008e4eac239841d0bb21774823834b059e0b2481e8369206d011e02f8075001e133415d803b207e00240ed8019009a4104239909d005e03740238168809b00ec7e9804b016a01ec39782bb021a410c2338019126211ac2e28fef012a40e4023804d08ee1a2c77d856b0f6d0136823864500ca1992023c10d2086073c85f8060801f003c0ed803b02e5003e0368fef00763f4c0078105017e402a007c06d1fde025481c91f9203202e405a805f207e00240dc810d208600ec7e98019001e40dc16582c9041a40f4823804d23ea0d243ba808f011a16147cc81e4801f01b47f7809520720aec02f903f001200ec7e98091001e411c167903d03aa20dc820804700763f4c0c681950a9e3eba007c10d20860024233803b1fa6003c1a481cf0b0a402c0c781f8812b006416082bd058640f481b9047012247d2036c03b1fa6572c04a8f5500da055204ad0d90e6a45543b980b5057600ec7e9805f207e012c00481b9003201d403d89f9275611cc03284930b0a02540f340658d261a1c10c405f83b600ec02f912502d1017e02f91251eaa025c805808f039e039c032810d2086002423381b9011600642c3810b03ba22ca05fc1cf0137023c00c82bb01ba11dc82382cf0592064481e40979eaa039c01d8fd300ca017c08690430012119c0dc808b0a1e31743fc875f0eca02fc3b782bb03c602561d982e9234640e202fc03b1fa606542264009a08a0434821800908ca41042349047002613844aa40138076076c0b64009812a411c004809b1eaa004c892903e80270254823800901363d5482284212082013c4aa8faf099a13840368fee801302548238013207a06dc822810d2086022c01d8fd3003200247aa803d01ce077c0ce87310e6a0b2c39e877517be017c0e98faf2016063c19d8178801302548238013207a41140ed803b0032038c00480970596065c5ef4009a08a076c01d8fd300ce00240358fef208205c481f84bb0245038e82281db0076038c0758faf20720234007819783ae05b204bc095208e004c81e81b7021a410c04587450e7a1d0c3b7815500bf06dc01d8fd3032a4a1c02f81e3052240e41d98006812b004c81e81b7021a410c045803b1fa60b3c04b903f032e3ebc02180e3012a0c7c0cec0650339025601d8fd3032e3ebc0ca80e3012e40fc009903d059e06dc822810d2086022c04a8f5500ca10943e790411e7a49a47f74095832e3ebc01d8fd301c6025c81f8013207a0b3c0db904503b60434821808b02da49a4820806b0e8a1cf48fb8095250d067689681de832f025c0bcc457207d025e009903d059e06dc0869043011600ec7e984bb00823d5404b80091ef20552091c10d20860f4401d8fd300960fbc3e087c50f7e1d5421581230a1606340c794c72015025e08690430116004c81e81b7059e01047aa803b1fa6013c7d780e32d6a1d12020c065084e039c89680408027076c01d817300763f4c04b903f0976411400c8013208e3ffc75c8faf011e3de4082900a802700ec7e98097207e012c82281d9003211d476e903703b60b240098ead011e023480581a70eee3ebc42f84a08027043482190370c0a40fc81c91f720324c5c3cb87df0025025e18f904503b2006423a8edd206e0434821808b00763f4c0738097084a026c82090471fca49a416484cd1e9e3fba04bc0e700763f4c01e904503b2006423a8edd206e077c398873d08ae3ebc0ca8097033e0a4481c82d5282505c6934816c82ab013c7d7410f94f6436c3fe406180763f4c0e481cf00c2403a086cef711dd042e01d8fd3007a11c423990432082109426796bf00f504264c08600812b02546d99019053e40e416882910032465a083c15b1fdd03867a194c681b33f34820406d80763f4c08181950086572c3ad90d9226e0c2c090405f81d6474a023c7fd2c36481201dc06d208211cc01d80471fde01140369041082e138429e80d8807701b4820805f007601141ef92b712dd03660aa858e808f01b48208ef701b200cc086810f008d036602f903f0032036421383cc81b304e4036904100be00ec0228ef701b22dd47aa8051026e14ec48d84c30d561acc8d240d9808a03642c5904481b3038480580450b0a13445ea876321b21ef439a8507096e036401d88271d3e3eba070c067020e411426881c3021200ec02f82e5131e05847aa850b00da410400c8473194e04dc15d80450b0a015c02e8faf2032021441380e10e5e39f43c6846f263e06b482341098272006408441078272006408381099d6605c2083c58b0089010602081de80db017c81f803b008a16142108107096e14ec261810f00da3fbc26996310fd21f2c3ac846b13361dfc82282f7208501b6083805f096e40fc2108155201e055c7aa804101ce01ec39887c300d9041e01d81071f5e04241558fee8213017c81f842109a6090409c80190076041c7d795770c7610140228ef7215613a2083c05f207e1084202803b008a16140838fef09a60904274855b0aca162c17c900f0212402a083c04500be0254245853d207e10840ab81071eaa410c23080e108ca18dc31689310f6e17142044109926e1e02083c05f207e108401d81571eaa209c39787cb0ffa) (ReplayFast.packedGroup 6 0x49c75d407995061c941d9807881871adc35d80ea80e71a94948836d031214dc294917921be1a8435386b70d760244052867b0e4e3a7c2458487091e01cc7c580711dca2f7c01c82bb1776406c06182070766582c07180e700f203ae778824f1371039e75e84bd1ddd038e74684bd1d25030e35186b70bfa401c270816a814b030c31985370dee1a948bc92c91b561e748769575014a09fc7c540a58d261a9c6d58633056a0dc4052848707460ed4070c725158d01f61a6807c8187030c31985370a4a10c437b86a728b60dcc1bb80d9891e3b72061c5370a5a1e74a7c85370c66193a05fc1830a7226c44a486a70ea224348dc8d5c8173190406140b790f21562037d459285a01ba05ac399115901b605a806d1f7d02d67889654816709fc1ca8374815f18dc2ae409d89564c6a04dc35f20b9026601f8558812f16541c84095807e06aa036c095197201b435d8530812b47b4036407b9cd602bc95f8aea80db150435d90bd146501ae128800880cf3f447eb826b1e610196347920c80bf29943218a60801f003c5c0404da6ca42c400e8051242605b2025c0a705690126a6e8838808331f402086b72a022fb41c18af11531011e1b28008808301247058e13008206ac0234049aa022fb463e917d10fd01060208047a28e3582020ce132a022fb4b5d950117da383c0208393298631f41c18a9903361ae4b628e0b1ef61654a208e148083383c70880411c2a010e83b9122808354045f68987233a0e747ed86df18fa0e0c54c831d1776447c19f8f2e807b14e43a4403b8c7e0bcc664401984ca1b6c9f340178c720ada009cf1723dd003e321864116fd00260098f55002e40fc21380190076005c7e9903f0976004c0b7814702960434821800f208a119c1e88f55007a002480783ef0f821f243df873908560ce4413850b20163c9c7d7400f8032004c007803b00810066009800f0012403c01d80190086105c017803307be012c0249045039a162c85c90c32036011c10383c31d15012e00b903f0026109c7aa40498086004c7aa8009201e3bdc024882711aa3eba024c10d2086119c0078043082e00cc00b903f07a200ec7e980131eaa00f4004900f0e5e1cc43df87c307e210ac19c85ad0a16402c3db81c7031607dc3c7404388e6003a020c4e102dd005e77b8019001e115c7d78fe508e60024807803b08aa500c49d87d305ba004e8928009201e041c81f801922ba40640aa803b1fa6040c03384bb021a410c1e8804b0012403c045804107e6010c00b871b0e421e8c3ad875514f6049482282350025010e086904307a200ec7e984bb009601041f981030012403c117822b024a1d3c3ab87590f4629ec18990b92089010601d8fd30206019c25d810d20860f440258009201e022c3e387c10f8a1e8c3ac87170eaa29ec09290450452004e18990b8801f004c004900f001e0434821904107a600ec7e9815b1eaa00f40da84251f5e02dc22b87c3125640fa009c009201e003c0e49041007600642668013099e411402082072186406c44290bb13060de4004900f03920434b0b93112521010682084cf208a00242c5900e80274104267904500263d542668009201e07dc82084250012403c00781c9008e585c0078009201e07246a880411f5e0234021404789b63472021d01b075a3b0a020c009201e003c0e4810d208641041e984650032209c23a90c320361cbc773850b0e161efc9d4842e80270024807815b001f41047f784d3001e3fbc08690432082004c3ad87d910620104822850f2016002480781c7038600ec7e98103021a410c232808b021e40fc9378457013640e44d98fae80834104086904307a611947f780410822004c3ad87d9085a165c30188310a161d843dd873d0b8a00248078019039a011c5ef903700860134024903d00be402c030d5170315017e1d9863d021a410c28891fd0d9e0cbc8e0404989061c2c33c4043831a010c0bb900a80870634004900f00763f4c04781991e0a3ebc81c804301ca0262023d041021a410c1e984651fde010420880130eb61f6421687610f7644dc007803b1fa6040c00c904727521924323915d20320124023900b0376017c026818d249d017e004900f0032017c23a8ee680bf0ecc1c7903c809b002491f900e808f01ac0869043011600ec7e9810307a6012438d8009201e0db481e81c1008e48fc01d8fd3009244dc39e8009201e06340cc81211f5e08b404e404787660e3a009c10d208641047f783d308ca003c01d8fd3020601ac0458019034a1dfcb579045201640f48ae90190092004c21687db0e3a08340c840138032023c75c810d0025010601d8fd30206043482183d308ca00643e687d10fb2436421681a50efe5abc822900b207a023c75c801386da4ea2007cfef20820434821803b1fa63d5401e80130082003c4cd40419eaa109482040139fde134c820400f8fa21f5486c873901664e8a004c00f021a410c02f903f0012119c0dc81db011600ec7e98ef7097601047aa8047201601342858013039e0444a638cc700c210848208065214a3ccc070406580be40fc086904300763f4c00480472016022c23381b9001e01047aa8013009a142ca6381db0411018600485870a8e076c6d696710b1d013601d8fd3021a410c004805f207e011c805846707a2004c026833d0ff61f64215404d9dee))) (q (ReplayFast.packedGroup 6 0x2ce2106c1d702d649b487084c684131b148ab420781223bd20fcd0c9202907de25183f4826b150c09a41eb9ae22b120f2c03f2a05078e0368ccc83c3379c2ff41df83fa07aa0eec5a10961076e01f901c83ab00fc12a41cfa6ca054a0ddc8e703762c420e4c53f221e53da0a9c98d0b1e14bc8519033003a075c0a941c1840614ec3268fe3214614ba0ddca17037607045c441c786ca18920e0c6b707022bc457c41bb942e07f429f838115f21fcc5bc93d5035506e60d986b71f2206de29881b5ab02063a0d9cb4b253a2c0c57481b30f6e063c5a681ab0d7e448c421880510360e0c5058acf007e2d1a0d9cb0315d245f47c04197831e56047c1418f9efe31b40c78de303662a220c7c1b51d3a354c1838635068e448c650925b1b5e065c35381b7031e37548bb8395072e12220dbc841210e0d1c88b8e39070e24346e6418f831e0d1a0dacc6d151259546f181b38d6e065e636838115e22f720c7c54d0482151c9698d448283050485b80132901011e09e87470011004e0cf9375036900460cf818f0ab2004465581b3081e32cc0cb8c430d96067c0a0818f0ab2004465581b317b21684009885b10f20a1c040863d0dfe1bf41c383750a424dd45d54011808e32a40db819f0282063c2ac8bd9121e004436982872b4e0e64712900303420dd2008c0470b8a004c42d8141031e1564317867b033e32cc3219351070e0a1c95e801106460bfc63841b7833e32c40cb81aa808f067c0db8cb12226063c2ac81b719622c2c0cf8c431826011a0dbc0131092543a009c013196206cc655819f032e06ac6548c430d8a20540c785590cf6050448789cf2b0218f458582512a1e591c420869d0f5a0ccc1c382608367063c2ac819f1962065c0d58ca9028219ec48788fb0829065e0c78559033e5aec0a040138e56004c0c785591c06065c655818f0ab216840a08bd910f2020431e844f0cfe0b9c62341978cf632cc0c78559033e050448785c50c86098420a83871952198c8b74013833e063c2ac8141002602d465440138282063c2ac968900823c0c5ec880900260fb46354013828218bc0cf890f0b6e3f9c1138cab0af619844d58013089e51aa0c7c19f031e06cc0cb8ca9031e05040cf890f0c761bec1bc8cb2832f063c0cf86b9032e166437185f119624c24a6181b7031a44540218cb2836f45f40a04197831e067c0cb81b3a22632c20cbccab031e067ca9e8300831f063c65881b3032e32a20c7c1b70082067c0d98ca9188605047818c9b161612642f8818f195620442cb86cf04a2206c41a95df063209dc5b6837119660e1c2aa41b7828206cc6018ca8831f06cc6548c430be2063a0d9c19f035632c40d981b5836a1adca0b8140836b3234a488040831f063c58541b3833e06ac9ba8cb0835b0e8caf3419f8282315c0cf8c5712da45220d2c82f2905068e32190ea833f32c47199476833745f425941998da62e4a0a0c1a3033e06640a0859b0bf505065e38b0b18d6066c6588365033205040d281e1033632c40d69113182506b60048199028206940f0862b033e0964308819b196232ac1288c051886101c0d641418346067c0cc82450c5605044e9819b19620d940cf8b99034632bc1778cab033632c48898481188506960d18caf033e2e641778199033632c40da81b30bf6069460941b58346274a0d9cb99034632bc177819f1956066c658901704a2310c0d2c3612049068e0cc862903460694343861e835b262464641a5833632c43548915178d068e5e3819f033632c447085f5048a07846358cab06ca4dd481684071919011e1288046833f2f1c0cd94a919610676b248801105a58820cdca452b0232a45e3824d035506660318a44832f1ba4abc948083230e9c880418fac9232aa0c6d2790f3d0626818905720ca0b1c7b741798b3601fc10a824b231e4eea0bbcb87171505ce17782f11679003e5c0800f125d05c608f804082df08d4967416984a2056e0048155a2ca488a0a5c643266d00568818871137e052c0aa815b02964dfc32e801482ab25e42af853302aa232a0adc14b12f2157c299871102ab1aaca7c85288297052c2af81551d9217e20aad37f0d0a052c2af95110bed052e2af853312d631ec2af814b2a2217fa0a5cc7b0d7214cc23e86130a661fcc2af95a30cd20a3c392956e828f199c7134125804a5542091c643172a585433e41218cba3c1c2b98ed48223244c087c1fd25e61562086d61322560aca085c711057e1ad2083c2312059041618e85b481d703ac893925281d7494c85383e10b85039e815902e814b0b845494071872e0f22012c0a50a6e009403840e39b7a2d12038c537259201c2061d099285a172a03ccbb315fe2b9411b8b1e80e7426c5be8c25046232f2038c0710c6614dc03c40718a6e18cc9738071091e121c03983b506e101ce03880c30c6602940398a1c81b31bdc3538370818718cc29b84391cb6102c31181870cb23e2a03cc01b26f6434a039c1831a2e56f2038c5370c6601c421c80730dee53e421886a728b603641b940738a4a53e2038c6330a6e1bdc04880a50c6619ec29b86a50d761adc35386a10d46437c94891790a5206241b6807308c2122c243848f1f163a6c0388ee50f662f7c15d8bbb203617f403c90070072462203cc4cd0d461a8435386b70bfa4494803926906ba038c07380c300f2) (q (ReplayFast.packedGroup 6 0xe0406a8c1881f74d9468580e30bea03ec0fd84f91c8503ee88993652176342c02f813b02da011407185f503821bbc35486ad0d5633bc12080fb22ea13cc42b8db10f4e09e489441fba6ca42ec685813b02da011407185f503821bbc35e86a90d5a13e407d85bb1c8208a412c88b7009e47e41c08c47180103ee1c38371078a0f1c16880fb0622045406a41c19c8e39dc27c8dea81c704ec1c080e31a1605b45b8936516c206c627c81b881c705b409d86ef0d7a1aa43568d0b21764d9488980e3127e34446a08d331a522ed42a6823501ce34ec9c09539100634f48438ed90279038e0b6813b00be1bbc35486ad1a1642ec0e0823527f21ea4404938101c6275c60c8e7101cf207c29392b1240e4af2071c13b038208d402f93f90f5220249c0828110ae011437786ad0d56342c85d81b109e6038c6168e851c3e1c24263898f1f89038e09d81c1046a017c140885727f21ea44049381036213cc022816d1a161bbc8ba8847070e07ec1228bf101c6039a0fdc13b046a4e043778d0b03f642dc70d41fb8d5a4af20d8c16d02761bbc3568d0b21764d947238c011c822f64111910d036214e40fd4223870e4af20e0c13b02da1bbc3558d0b26ca39a470b87091599038e4c790ca808b01140b6813b1a160e0c1c0905f1c0628ba033c45313a901160b68d0b21764d9488986b702aa072485b806701c63c0c578857903623a6c88c804516e22d542798b6081c705b402f8d0b21764d9478181c080cf42dc0e491131a1605540b6805f21764d942e080e304463c0c2bc81b100cd088e781857903620116022902f04d63db20e0c57903623f7a0b6c13b0dde342c312838307020ab4517413b82da04ec6858c8102e31bbc355911326ca07020b6c01302da42ec6858cc50a9a04ec64086ef0d7a15044ea95311c0652642ac88f5198105b66859365192104ee6859365192204ec026d11326ca080c08f852f2226013208fc2030dde1aa46859365222654fc1e58d8f0d2607248fb82c080bf017c68582d702da320408f84f518dd05b616b805f023a342c9b2816d044605c429e820302a505c60b88ac28447047c2798d0b00be0b5c08e8a9b02db52640b6411f80be1bbc08e86ab1a164d94648811f1bfa088c0fdc3831555047e9b28d0b00be324408f81ed155507269378f390795048e6448c85024631fa02fc11d059607ec0e4805f2226342c0aa800904a20e0c58241fb9a16444c0aa81ed0392017c377811d0d5600241289217141907260fd811f0392017c85d815b03da286a0fdc1c92176017c58a815b84a2342c889815a8393072408e9113040643e4026c04d078d07260e49365286e004a0e4c11f03924d9412084ff154e07b69b2911303d907260e4813b00be125c27a8665037217d44ae818e83db07d480f8d8f009b0f2c07b804c839304ec33d805f023a342c889811f02da13cc50982511eea00241c391650789017e9b29113059e0724170811f14b2017c2798a5c80bf07b40fd911303920b3c170811f26ca2964685805f05ba1bbc17284f5032d0b9635e82ad14aa186450f42e183920b5c167911314ad07260fd81c885bb0b5c16781fb023a342c8898d01023e05b453042d78dde1aac08e9216859f1bbc08e86ab242e444c61e911326ca30fc27a8c3a83f704749b2911303f630fc61d82cb09ea30f20fdc11d03f60b2e37786ab242d07ee88981fb2932295a0fdd3652226047ca4c8a5909ea29520f6c6ef023a1aac85d9113189a07b490b8d09023e526453441eda176444c6268d47039304740b6d3652226407c0fa8e07079605b416a80f726223eb4188413b89e6004a065c1ed027604c4326853b0d761bdc06580d703a60e5c31d8850819704ec0f6813103921934065853b245220f40fd86bb0dee46d417c863b2b6107ee35d853b0dee11544c740cb83da04ec098864d040656dc4f680cb26f646d2098c1ed02761c9416580150dbe0ebc18e94c52b122eec2b38ccb026207ea165c2cb03da04ec7c384fd1c410b2e0f6813b0a760b3c35f912310862104402914d059635cc84985af27020fa4193898f256e568453e89072bb6129c8ac42cfa2fe35f20f6c2cf03da13dc27e8d4d06f63192167c2cb1fda04ec10193d51c7d07b61678c6506f607b2167c13b059e0b2c312835f1c7e3fb2167c2cb02760b3c10193d51c7e2aa2167ca6d0a060902165cf1102750b261c1806c827704ec152c6e91bf104ee1528e3f059613ec09d8703054a38fc16584fb234e04ee16584fb02820a9483d831b09fa1b0c39289bb044e0e0c37588430f4e0cac08e8a8700c61c249d082c880f7150409d83f907f618dc099898f00f50b2e1528e3f0596050471889a507020e0c5fe8aa705921c22165c50504810b2625484a71e6a26ea152c2c905964c241c982cf00c628d41529418859f22145a042cb85920d7c984839305963d0469242cb859204ec1c9831d0846457a164cb9f1ef90b1e36f9589074e5614a6281d324161c3a160c5c30bf50afe69e84071a290af616b8fc2857709a47a842ab9c9e4712147c235275d09fe1c0814084ab4e042ac424fa0b633f2125c03100563fcc7e5422f8a7e2322116d16b274a58820d1c1a328b1066e20a80b5033508ae179961c8453166c88e89df22cd08662a0862683772c4450b8b1103761db4ac086b716f22e241bd81292c0e) (ReplayFast.packedGroup 6 0x3a6016886b01d103ee8e5803680cf40840338036805700ac07d831d020e59dc20986e509461aec868937322323d1c4344107a5ba59dc23f86bb27fa1062015c14d094618ec8b6921707fa45cc18e86e5094613b477183d5261e128c35d802b188103ee18e93c9029a1672074c6f5049245ca073c0930f2100ae018802b0066224425783211f964c6c0a840e3a106339c65b8f8a81632a8c031406f839a03a2033c217042a50048734065ac264594159405f85060dc202dc6cd0da22c82007c365001d0136201805b04b501262559084808f0c6c36787ad0fda513c19b85cd092a04e420f4045870e3482009c2b900a61e22007d11326ca342c022800f0026019c61f4013809217d400780450dde1aa43568d0b2176011c58a804d03da004c02f90d6808f011c02485f5001e011437786a90d5a342c85d804d03da004c02f84f9189d017e2a683070c6a36ac07385591e0237640c74047809217d400780451a1642ec8898c77189a32f42038251152e011c5d2404980be003c02290bb26ca444c0248c3f189a190c61d8aff09f2004403294b30d92216c2ac872b09ea588461e9231171901960079365222630fc85d8c4d001e151c2a6811f00210126007805f008a1bbc35e86ad26ca01243218065120e068c1c3837106e64e7c1e3949d078a09dc1688175002607fc17380dd0d0243a441588291036421c14e95df0dfa322c2ac85470f71019602f8049008a1bbc3568d0b2226019402f80450c86003c27c8011023e05c42a394b310b2200427a871916090126007805f21764d9464c8c7700de13e4024801080df003c85d9365193231dc03784f9002501be00790bb26ca3264022817109ea048a033c169160d01960dc8d2100d60e1c840837080bf003c0228d0b22260194624404980de03ea007c0451a16444c007805f00ca003c02f91131286012408f939f1d5a4e5a024c049001e444c02f8d0526ca34542798d2c8093012437786ab0b55017e2fa804521764d94026805f031e038c0338b7d16be02c45b740e38bea017c37781ed0d521ab468590bb2726039c67540678bea017c026804526ca444c0ad818f1a1e13e4693405f8dde012402681ed0bea011402f86a90d5a342c85d93652226019c9c980e7048a041c086838101c62ea427c8bac81c708d407182571f9d0436086916b1762038c5ed410d846a20343d593f90555041e08691be80cf1bbc3558049008a017c3568d0b21764d948898067020e04ec2d58b5a8277041c88990bb1a161bbc356805f008a0134355804900ce07b49b2810d16ba2dcc26585ab008104360d88383141d041e88990bb1a161bbc356805f008a0134355804900ce07b49b280e3020e04ec68c410785560e0408684ff020d0436780838314b1041e5db90b71a05038e11a831b04a200245a880e305f9019e0dc806719e209441c0804717c1019e11a9381101a1eac9fc890319ed0126024868d00cd02c67808b7680cf01249b29113039217d41258e8b03da3a6c260920c809302c403380488163003c0228d0b222601960b481ba809301240078d0b26ca444c69b8bb90b82192cab281bb057e041a024c00f2226019402491cd001e01948898049128642ec6a485ad008a1bbc35486ad1a1606ec11a80e71206350a024c0650b5a4d9488981c90162122c09e83070c6a04340aa89cb08b201220aacb1b03622c72058d3651a16444c85d81c900ca01142c985ad07d21adc12280790b66200c84381550d26272c1e583c516362c9c1c391750d1a42b458e406580be0fa41c0831b008a164c2d6800f0dde1af435686ab21764d941c191351fce200c40690870f5a1eac9fc8227046a01941c3833502da02c484d82fb0a8a2cfa058cadf1c921894058416d870e011437786bd0d521ab468590bb26ca1bfc380864709aa05b41988aed01ce2d8a0b6d365222649bc1df4065801e06ec1e2813d00ca1514501400f801e4d94889816d00de07ec0c485ad032e0e0c52c84f914b9062600781fb02da070402291130706281c1478a5e82db01140e08643001e342c88983b302da17040e4822304a20e046908009070e0e348b281888447003c0fd806721ad07ee9b2911303ea07246c741c18382072400741c1838207d400790bb00ce42ca0e0d3652226363a037d3652226047c10181c90a5d003e37786ab21764d94889800f00de34640e08d3109e6342426185431a8d07063128d46827713e427a8d31256e3422037c00f222605b42d68197038201bc27c813a838305b400786ef0d564d9488981c10b5633e20e0c5ad032e0e045d682ad09fe34320b6c67b130104ee1c090d50c4a2ec2037d1130dde003c27c813b02da1aa406a804509f219ec37786ad1a1642ec889838303820e1c1ca806f104634ac3128a6283830f14151837082db349c31290f4827719ec35b85ad216903ee37786a926ca444c08f8203039e0f2c29786f523f2170a007d1131a16011433d8169001e17ea07bce35084e109482440e38836107401a8266801f011402f86ef0d52342c85d936501f6038c8fc80f701aa096485891d9001e01447f040e3a6ca42ec685804501f606e402f80e313460f2a07dc1fb0371038e12c83cb001e19bc8358fe1084e05847b740458dde1aa46859365027605b402280e301f6088c0e080f501ee0f2a111cdd703f71fbc45b41c1a2ba))))) (q (q (q (ReplayFast.packedGroup 6 0x271c94b94dd132105e6043808b13824a5ca6e898a824b01644f380951cc902d605a950b004a537442187f1010e022c04c838310f621da06cc691024902d648e88e5070645f444640af8b2e183a04cc08701160632042c84302a2016404c81ab010a02bc0bc80d90fe602d40d0c7f1034214dc4e341a1810e022c94b90b713210366148924b010627941cc8e25050e48e41ba81a101b105e64218085015e01640d58841210e020c0bc893d13ca27ac3628287039a07241c380ad13dd072637f94590391073644183831221072631e968d10c105e60428843015e19ec0418179033615620bcc085108602bc8be88890cf6020c0cd415b833619ba057c0590356206c045808925da1834aef92cd0d36218431e922b13d624a431c86b90fe2021c0458519139a0e0ca068898810b01640d588431036022c044808525da577c96688610c7a02bc91589ea815f02bc460958102b502be1c283812b02219a042c085228a238a042c08700b206ac42187f10116021446f859b02f24ab446088d307064a5c43180af11b505e642187f1010e022c0bc88db252e55e44694085870201640d58843122223c4451859b0c2a1fc43cc8059010e022c10480850c7a089c30f92ad08720636480929712110266421881b02a2063495781c9070202620e4c843103605440c692af0fe2021c04581c9039a00fcb6189c7252e2644153910725de27620e6c1511086063440d92af007e24620e4c059012a238a0c6c8430392073404c884303921ae43f8818d007e0e0492581df13b2533c0ee41df807e1fc4043808b25b24b5c4e3418d90921cac35c867b01060c7498494c3072600fc4fe919d0dbe44545dd863d200a22e4b10859911c628a40c641cd90361fc402c8083010e022c044830103464b34430863d233a24a41c088ed063a4c241c982832636212c4ce8383252e226479489cc8393206c01f89e503464b348e889ea810b021404482a082a323dc99681510399068e02c808b011252fa0a8c1c902a2258c02c808b0112077c42188411036421c0f6896725da2584af38387211251640d141ed83be210c40d87f1039205444b180590106021c045831d169e561471689610a1a0a0c4a992af10c24a5c4ac894d10964c6a0efc0590392020c89186eb12ce1b0c4a8822f0056255c280894c839323dc99681c912b256041c1886e8393016449686c50e4a021c04580bd0dd6210c3f8803d12a64a5c28c894d093a441c4a8415180b2077c63d8959025223dc0ef81c910de020c0a886290702231c54e8693090e311c95e80a10745054647b81df18f625642c281c910de0164043808b12c20e0495788c7103a20843b888450fee2534891929702a1077e0f681fd12b2077c47b41fd839221bc47b917d115208c446341ed83da25840fd8959039221bc8be806283f74e044e292ae83db255c0e4886f00b207b44ac8129027a231c18e8cad007a4af44b38953070e51e20f6c1c92b0221ba0efc23511510776043808b138e4a5c9718517132226bc2a3865a8383562428e94c482ab0a1c31792f7257a14841c38fc90c4501660aa80590382073643781c9870623da0e0c15506f6033a0d1d24310c105560aa81a3124506c63f18af0834701640aa837b12c905560aa8e4e832f23141c088f083134bdc143832506ea0eac0a3418386f624420bfc1dd010105b61bd891c82d30dec4944059801e01620adc38310c5055644e89f480b301640aa889280b30164041815b02da05a44fd80d30d46149c0b8c62f050e112a0b4c16d02b60e1c02c853f011602241cc839707260e5450089450d9650bc4ff89b10d4e12220adc92300b214fc0fe808902b628040b492b90fe627fc45d89e9046a05c463c89fa82e3034c35392bc82b7016429f80830702227447492cb148202a202cc08302b6003c0b8899700b2248c1c1889303ea503c1c088e9060a0bfc279922f136d016600789230116021c02c815b001e27240b88997252e1fdc42e8a0102fe060c4db84e5128a1b2c37e863d2b160e1c1c1889303ea05a4ae792b913f60c5c4ff418382b6003c0b884f3132d05fe02c815b001e27242a385490a9626dcb048a0082e3003c491889d24b60e0c449415b801e277202cc059113a1c8a02cc05913f60554449853902b62804043808b00c6060cb6180b311d62514365817113fe26c486286a71dbe516c23d8d2e82e3060c500808701160214044867b0c8250bc1c380ad11fe0dd43ff8fa280b3248c0aa8893010610f40c1838111d20a1c91b92f70f42016477a416d924605a61c088e882b711e41cc876708c60554449818322f2252496a817f06ea1c3c5ef81df0c3656ba0aac383124505464a98967002a255a0a7c2890c0104f61488129027a09340a7413d82a204f4916415182a2053c1c280952246210c4028381052216b40ad4151829e06ac148824c829f053c0a8910705220e040a084fb2bb505460a88129027a0e1414885ad02aa0e0452891231086201401f815b9f6609520aac129052209340a8c12906fa04f41c08141070a0a4451d8c6318a2448c51181a9063a2b6a0a7c291143904f613f85ad0a0a1eda074c35f029d033e1bf88668127024404980cd019e341a00dc01b01d104ee7cd82b282471b74b0483990ada15dc2ba95c7037e3c6c6f281ff281d047e8c982b8821b2b1c083c0bd14e9) (ReplayFast.packedGroup 6 0x1542fa85b90bde464495640558c621ae4800863118f6036c02a8d8902e619740308b6d0d5a3e820b9c0db0c6231ec02a8d890732393206dc0db07f6036c8de859b10d6467c8c6805d047a0a2c355827c81b7036c0b9418b98f646ea0b9c5f518f637e206dc86b237a1b7416982db04f9015606b80db073e197cb1240038dd2000c02a4119847e38aa088c5c119b503be31b92611e220a92074cc7b00da3adc08891c68137046437586c30136032c07486c1192259fc077411981d2026c06586eb0d860e040b9967f06f604620b9c38101d2026c06586eb0d821b0c5a78c0082332d3c5e140ef969e576a074d123013636e404d91230dd61b0c64c83811812032c9188dde8137026c07493990056448c88390b281d3026c015912301d205cc08c824701dd0466074809b0056448c282811902e6091c04d417381d21bac36091231cee14146f540e981d2026c0159210813705cc04d90ae82e7062c7c78172831747a40b941778a0a01020b9c09b22462acc9ee85031ab5026e04d91230dd203a46134131995a04c208cc18f027a2f9a077ce6f027a3082030c6dd2c1256c41cc846300c606fc2bb818b2a9a018200cc6b923bd005e23c801701de17fa00bc63922e60de431c8a9522e61ab435386b30032046400b83692b4e05cc1e481ff00dd05ce358863901aa0c9435695a70d661a9c54a8019023219ac8a791730dee2c3c1828f1b03ae15140b984c1041905ce74d816a802f18e435880d50d4e1bdc22e8016823345cc35886ad0e1e17b43868369074211fc91d405980b224ca060c05922a501560fd86e303ca0c741aa83870b321ae41ac9515263604642008055018213747f240c1861e422c0b99055084a3d8202ac055018249b208cc1fb0dc60794187831d06aa0e1ca8a931b0b32170408c908b02e64154210905282e705dc0b98bd305e62bf208cc4dd03c2032a001c1fb00062fbc30081fd08020ffc2ea8a3d063a1b8c45386b50bb6097401b811904ba0c74aa9863708924baa001c5e1114e1b8c18e929326f247dc00188b683fb1b8c0f2956e80ab182418e86e322c649b402a80371b6a194414689bc83f71b8c0f2950683db17f463d85fe83bf19bc77d847708821eba0eec5670b21070663d92c903820b1a032d0c900c90746b4581ae839b2a942ac41c983a2074c76441a18df20682009c04f002506f6a388c9c8347327c1c18ab6834306841bd81a10d6e0dfc2988a428343068435b8c550a6229c20d0c479030506765b58d86832f31ec511418d830631a43db86b9036e195a045c399011623ec1304185ac462bbc5e241838306374a0b7c25102de08d41394183830a399c28184fd1c1238bc8838182830b003c3f0418385b22afa0b6c297053e408a0b4cfb506a20a6c8124151824e3b020a6c14d0d424ffa0a6c14d01961a8443a41179866548408b8c4b033a2e8a08bc381180e045c5f2414d8da6252452741258c0e2c4a067ca95144e037205ad5a728b63d6a057c0d7072e05f4999409dab8e061204ccadd15b21904570408b8732389414392c32b9e02841ba81d30ccd02261438294810b4d8c91282628107456c40888151036216cace4059810a0df402c808310861bac36088610d86448c044808b11da235c34f88dd0a0a2332045c09901122d3c02c80831086022c0424099813201640418843270e448c4a3409980b2020c421950f10c2022447d9387032d022e8918168810705340a88083010a0ecc02c808b033e033c88384fb1209022e9188088810f18b421984770c3d020e04387f1010a026404480830f39021e042809d010a0df4460808b010e1fc494b88db01120e0c0d48862813b0df446940898112016404283b30e4a021c04580af255e207441088450fae1fdc89186eb2782032c1f4916d016a02744ce9297148e081205ac059010a0dec48085010281022604480af915e0212044c0af00b2022440e8845224627ac0658059023625fc281899c811302bc0428089034605a2044c0850112218405a85ef030502d60b680848113022c04493fa815f016404283b30e4a0e9c0c686b9024a218405a8843103601640428089015e0df418088e32496068437b40af815e022c04493fb13ed02be02c808507661c9463d948927d2038c1d2863d1d2a21b40458089015d06360928861016a210c40d8059010a0ecc392808b011227942cb83a72096183a0bcc283109505461bd8084829b02141be837b1181049609280cb00b1049605a884300b202141d987250dbe053418e83a7061a448409281510ada13c42f4880a82a31fc4042809986f60262092c6bb2cee128c2f240b580b202141d987250dd21bac36080cb10c2027418e80b5227a37fa05ac08500b23a7428289d0813b016404283b30e4a083c065408580b2021437580590d82218435f86c30d8a1a5c04e8151010e022c04480b5127224d44a390fd0732151c93a851b0c7a1984b148940816b05442728059007e032a04ec15100b2027405a86c50d861afc49a8463128d027602c808502a205e4092950f037a0c74430809d019505e602c8151012a0164042912302a206340bc8928831b47840654179917a27f411a81fa816b021405a412580b202148918151016a27ac36191e1135102d63758058810b0544421881b010a02d409280251086206c3f88059010e022c0bc92af012a)) (q (ReplayFast.packedGroup 6 0x56043db8df7031e038c3328c7512f6580414392370c5e00a41138089086e06ba057d52519ea02bc1cc8df70d960e1c63a80e30cca25ec5458be522d206e40c78d21046a53d40d78def02e2168429340afa2ee02bc63a897b07022f942428f1a81c7038c6ac839306863a9a071cc75172218d40718db724b63cda071c12f0f6e37dc0718dd1028e37742a581b9172251141838cf506361b2c0c7849912ba06bc1298def0b2a4d9c1c183870c162a420a3c12f031e06e411a8cf506362e4431a87b71bee1b2c0718dd124be36dc24c895d035e094c6f78595267d04be070950b189d038e63a9601004a31d4300917d1e6d033e11a81b2812f04a40c7406b810e033c03585ad029a026c421881b016a025a035c18b00d602d40678a230196033c071814d028e0e9c18e8bbb12d1038e071814c819f021c05a86e9025e1ba406781470bfd062605a8a1c828f021c05a818d028e19844e78a1c828f063403580b5029a0464511412f825e043204bc86d012e29d2097cb4f143904161918cfa810f01ac04386e90c021ae43b640bf829a1ba4ac088fb0bf1028e04680a1014e06240c0817d028d021e043814d036202d4094814d019e4412043c087195a02fa043c6e90c0202fcac2806b241218ac2cd86b9063a3fdc67383a70196151404380dd014603f4104812f047102fe05f818d020a04648ff418d80d61edc0bbc50302ed062e03586e9137104c6b27806c817f041403580bf074e0b1c890871e820b02d4511806b80d604c408286e90a7e1fcc3004131826204a40358131029a244c05a91048263041400a809b10861fc410783a7298a56242a381750262062c0c6851522121264700418d841e0e9cac494c50a8e005404d88430fe205d4098818b020a4eb20c5c0cb0e1e18f40ba809b10921cac42187f1002a02d41be867f10ca1454b1141318df204c40c68beb09ea2fea098cbff0a29041609886e9020a0532098cce7016a2094098406b816a01ac50e4105a35a3e740f6406b80d62d3c0c5806b002a032c1d381bf0e1e40142ed8104831731ec6d5806b2106032c75883af09220372035c06b017a05a605a8a7480d702d40a688fb182601ac05a814d11f6304c37483670012027c0fd406b86f61ba41b3947b070629dc0358a088197032c36d86d30bf9053605a872481973c440654117880e367a06dc06f2b6d033e07080da81971b743698df880df11e406580b507325a1cae381f503fe0de40378e19019e06bc0a695a70e1e18f45ef8f0706ea2db42d385f903fa1fcc08b414d873201bc70c814c80df0e64ae381ff03ea080cb43806f0d5a2db43ca8f6501b901be1cc95c72b4e1c3c0df806e819735fc06541219f6a05a46498fb6819711e42fe80cb124e1d72065c18b0bfd02d606582050fe614f405a41158dba158c7b99248816b08140658197016a1b6c22840b583860814065819707320484ad38f891eb602d48d783c903a61ac41ba8887040e045451e41c38732571c06586dd2cf2085478d860b0245032e0e182052b02032c35c81210732569c53595b08387081406d8d7f08a1032e10280cb0c56036c36f86dd0dd2070a065c6dd01950856ad48710841b0b24568404d90720132104d16307c50816647965507324482090d2d70732571c1bc81ab0242005434c8cea8243118c96b83992b8e0534ad385730ae21c3c78d83c903fe048406785fa8387304c2ff86db165103060e180c083fb0dac1b78d1a81c3038435c868711de4baa070c0e103fa026c8be85ef032e038c83a41fd832e17d48be8ac683f7018458040e1a2fa065c070886b0fcd03862fa819722fa03820ebc3092d65065e71d950b0bea4b5c0cb92b90e9a07bc243809c832f065c16d93770935070679987dc832f18e418382b50d723cca0c8c1911aea0dec6484191801e32440c88e3d070230041c1917d155506460d78c910252026c421880516c208d49c0803f1c8105ce1bd8154823304642cc831d17de1ae40778887129d0556b1a815503ae358a0aaca6d02aa35a40cb81991ad6026c424872b10862014b1a81911aca1dec113867d270205ca0ccc98d032d06460e0819702aa35a40c88d6b01362124395867d03f635b462881551ad2065c1c08bc10c7e2d3c6b3419183f635b40cb81990c7a06420ccc1fb1ada065c0aa8d690b8a2cac1168199178107ee0aa8d690c8619f4415880518a252b459541d7a2fa29b20e0c1e11ac5065e0cb8d6b03c204a46b14197abf21adc5788a6c82e718f443c8d6682ab2cac0aa8d630bea065c66a8b2b02aa358c0b98d651ad60d9c3928c1300d5065e0cb8b2b02aa358c071c0e30381065eb1a8197008235b40eb854b004a357a0ebc1d71ad635b40b9880710a618f491e88d083af2cac2fa8d6302ab075c0aa41e1ab0229b20aac19702aa04a46b58e4f14d905560b98d650b260554a2a8d6a82ab05546b381731aca0c7400689031ad90556afc81731aca07846b586b70b26065c02085b11006421c18e8cad2bce26c46b683870d8e26d40aa8d5e83c305cca868d64832f065c59541d7846a31420cbc1971ad631ec6b181731aca5a4c6284197abf218d435b80a914d905ce0b99121074e17bc6b181290be635aa0b9cc5102e6359c12994fc82e735b462885ef1ac616542f98173288235aa0b9c235165501868978c3880ab015406d819680ab) (q (ReplayFast.packedGroup 6 0x4a407280e301c203a405480cf0136210c40d88050d7e2b3c02c40a9820e0364607800100b2041c06780e501b218a4054950b021e04f4b17410f81b212d2083c0e501b2016408381931b09041e02c80e5032622ba081c0e101c903a606c81bc81cb036451280e90379038e06c84b506fa592c06cc0d9019e025400080e301ca033c06c81ab0136210c40d8805016a060c35f8059159e48d473040e38002039406780d903560164071854512ea4eb2072c67b144a0362071c09b1086201411993812a82095206cc05901c6036448980e5019e010c08185051815040e071805901b2244c1c080cf12da016206cc0e301ca016406c810300c6033c05a8183021e0162081c0d901c6040c63d8ca282070394031805881b3038c072805901b2018c63d959681b3039406c4101800202a2074d58100b103968be805881c730c406780b503061afc0728e570dd6212439580e3291e3952071c0cf016a060c4e180590c5e0a1c01480891ca6038c7fe814a81cb000491a805881c7000401a801f019e02d40c18059012a08e472983870e0a48d472b40d9819e02d40c1805900c6427c07492f32a81034631e864303a1033e00080590a62560472c40bd80023ea2053c3ed0085029607080d90c620fec1fc813315d50286000908e812f21ac1cd859b0946150426489a080ff0a140734069830a067202cc05907060dfc62a890b238e01a464e8197001e329405a807f082a156203fc0590706471c1bf8c5500d232740078ca5016a060c35f819719461bac42090870c821e4c97995a52b1a327c1de854703de05740ff8203013a5a445d5406980b20e0c0348ca507060dfc0078c5480d316b403480bc80b3290ca508059001e2af202cc0591486528443e91c7016a02f455a80e100fe105455c407fa38e016405e8ab501c22aec52194a1016a060c52d86c50c823e7c37540599486528401f911315722af403480b500b2060a034c06914862ad4a5080b5012a060c55c86bf0b2a475c50840698002471c04d884310362014374838306fe327462a80b5012a4c240c1855904aa09dc11383450382078a02cd1c701362104843884310360c74ace81190345015e2d48031051a0c8c082807f2801013619681068073000431d8af10dee14f48d3400580020c7436f958502f21ad2000c8a7000a00040b2805900860294851815f009e00e40b3804d1de23abc0818ecb1d763b840728585028e065489c404d80020294378804f00b20ae424580a0800b010c00080051e1a10848928f0a800b000407c804300ae11cc78591f7000a3be420b4005814a3bfc779800100d20024134820b009a1ae435186a10d4e1adc35d86f10d4a13346da809702a23b3c2758161000a0f2c78481d91dba18841598efd0e4a0a4c61183ed17ed0166b66800080af000435c86bb2d3d013634388a680035b2c02180cf0d421aec35b8df90d4a013421280d109da11d40978427014a015c7628ebf08ae15f449d910b0b8a000408140578086033c026842501a2109c45386870d421aec35b8df90d4a13b42669481014a0e0460f80570e525a747688f151e160b0c0b180a71dd2111c05680591e25034609786bb0d6e37e42708ec702b23c32067c8a701a23a3c245812f019e3a32068c8a70d6e1aec07188a7099a122c0938e8d014a3a5c45386871d4a0b0c74c86b70d7652040b18e910702307c02b80a7088e02b47508059826e11a40808058814f029435c86f10781015e05286f100ae51a2026c8a70d421adc35d86a5009a139c071404d914e122c05380d1009a010c35086b70d761a942138df9025e13ac0ac8ec4809b029435c86bb07aa372c41c804d0142040e0978eba8183040c06040a781a2029477f86bb0086109c2128f0b1e1a11cc49d80a7221607cc779414789ea049a071c48b1bf1034637986a10d6e1aec3528ea301c63a3c27584d1024e3a346fc80d10b1d038e74c86f30d6e1aec0ae81590b1e038c746412f8d6e1aec071cecd024d03460b18e98819f056474c40019d7a08ec00040a18142010a057c4250085029e78584571d69029634988a681431ae435b86bb02ee2a0a04bc4cd02ae0542021c043012d024e049819a8087003c021409780861adc0db8e20808702bc02180970c5218acb2a4097815e033c04b809b1082421c421880501c6034437c80a50086008c1439581031e025caf380a1070e0a6420693a6812f0294ac08097015d028605080a72bce0c741d192f70a4e06042f340e381c60e0405280432a0e02bc04a818f12262f6c27d8b69220e0902071c0a52a0e010c0578095031e244c4b640d1814a033cac08fb0819f029402180af012a06d2052c0cf015e010c7108c4f11fa0292067c0af00860e0c7108c4f10e6029604a818f01c2066a021c0cf014a3ef405780cf014a313c0218e3f1c424c2413b809b1086206c1a28e3b0cc9033e05780431c7e026c42188050b5a1edc5f98df1019e4e02052c0af008638fc04d884310362014052859527824e041f4822712ee009a052c0af008638fc04d855906f63554b61831d1b9e034427282408087063c07190c1008615641c1917d1519010e057812f1c4202d4052818f015e038c860812f1c42065c0218664825f038c860917d031d038e788818e815f31d4a228c751e6e038c33280af2b021edc0c78df7025e37bc05c8062825f) (ReplayFast.packedGroup 6 0x4a45e38a2301360c74af781a900b1021e50e85ad0dd2053a033d169038e021c300405d82f2180202dc39906e9008665d80210a1100ce31980e28043127c05080211cd900be0c0828702fe0204311804b0b4246ca010c585022100760518298802b03b402c400d974a2c546268c63197e3312003c6d3003a003402d8007006a00bc019802107b20f6c08a9125002a017429f853b0b123a6c085816a80bb005400e805d001a4494003803500b600bc01081150066003c0f8871502d63fc474d845513e90056003802f0b1616347c24007802a0234006801d071a016c03390bb001e0174369868708ee02440e5820102ba162c2c695a30c2e115400381b1133d0246046801d001a1b4c0da856901221c54b0b8113049616e408e4091802a06d42b4801d00ba0034892808d071a003c02d80670da605ac04880078d0e4494021800707f612342fd8fc101be479c136842516a62362048cdcb0b7216f4ac08018811b0174007948b1439005600e80150a7a502424585fa802b458400e85f1049601740078015011a19c46e587091439023600e91612a2215a438a805d001e416430e405b803a050c1ea81a32a2100764c6801d00ce003c02e8043011a492476491010ad2001c343838d12aa03dc127805b0bf619b43fa80910336227a02dc01500b20234924800f00ba4404343801d000e010c4aa824f165a1274033898d071a03dc31e96450be2096402d8673019a05b45718ae515ee2bd418d8116811b059402e808d02e21a1c38585d90b1e17ec37a80ea82e34584a88909d0ad200bc1d487f4811b0234007805d25822872046c04321764954033801d011a2634007805d002a1b4c2b485670ac60ea40cc819d01ee097c0b88da516ca28720cec00f21c905b600e824f00ce1b4c0b680f30a7a3e146c5819d0337066c0d081b30526109481a41b3884a41420d0c427033706840cd829308423d7a0d0cf5105263d720b6c24f02da06847a8829f1e4506860cd829f08423c920cdc4211ea505b62138425206a0a7c7dd408d849e00b4048808d0ed603dc44f8b53084a109c0b68fba82cb010c4c6801d00ce42ec02e86d3039603f49a5858b0b1a1c44a888f85071a39e407b80df913e0e04452401da176059c85d90a302ca013c00e80df034e01740cac00f1439037e00a81c92ce2264a033c05d1e22091202ec19b00ba14f4093405d80ba54442c4819500ba54440cd806708b20054866805d2a22066c85d806708b2068c2c49101231618ec24584610bf64c8c2d28a7880cf0174a8885890fe501760db85890fe606dc2b1819b223211640d980150da6068402e80df0d66431c1eb80668343066c0db85630ad2446438a81b3034205aa0dbc1b3036b14f42c741b38d0e11dc0cd81cb0b16163407e95a31f0a4dcc0d8c5f10ad5068e2b1921c834347dc0cdc19b01fe066c15e800f09160c520cdc6d303d2066c1588f931b16123430b819d802a15a40ee419b8a7a07a46c580150da63e142b485670332031c2c88ded03d200543698f850ad2159c0df819981e6037207bc0f723ce2d9c6698421057504ee6298a6f0a8a314c1c0818317850006000813a82170004085407d800201f206fc00101bd065600089ac81a70004069418f80023c7a0c6c0012361062e0008530830b00048464183800242f20bcc00112e905c6000968082c3000457841578002489a0a8c001278d052e00089b0828f0004775412f80020882093c001055d047600086b4822300043b640ed80024ffa03dc0ed015a01341fd807b1d5634e41548057102501ee076804d180601ea04ec1ff03de0ed404e40ed809a473c02680ad01da1c940fa8d4b022103b602680ed00c5043e08e93f8820f151407140e580d6448c91986ea81c7000437b40ad809a038c38380ac81c7010c02680bf9e2205da056c45100ab013402a804318f605da02ac04d00aa02b42cd92ad0b823aac2cd863127b64634343892080ab013405680550bde1ba4a858631091e0fec1fc9577201a121ca0589bb042645b437340ad81c20136094803d815a00f4021804d0a0a3632026c0ad220a038c056803d19ba4544026403d983a0df407280ad007a038c021804d1a3e02fc2828c168207195438640e5800202b4026872501a6441201ec0ad220a02b453a8c1d01c6441c45880ad0e4a00f41c49548807b1bac420908706f635cc01e8cbd00b2154488640e3815a010c281911a815b06ac0568ceb000248d4b2a40ad815a033e2828042815b028405681ab234d02b637480ad186e1d2c300408780023e5a034c0012469016607280cf00b201a48be950480d303940678d8100d2361c02180cf01ca2cbc04380e319b2041c0cc83ed02061b5c2f98d8318aa164c1288baf008e200a083c0e3019e039466c808700b21c2462a85f3092a25746c1410381ca033c6b780e989ea010a034c0e5019e360407483e900d103a607280cf010e010c02c95a103320fb4034cc55019e039459780870342060c2eb8d850cf6016411a965105ce392c03440e5810e01640e380010eda0162071c98d010d036627f8042819f0004b1d8af100b102a638486b3220e4b042428582810f016407280a90306033c144808681530364054805901ca038c148950b2c5d038e05480d901d251c408180e281d302a402c95811939038e05480e500b2542c60640a9819e)))) (q (q (ReplayFast.packedGroup 6 0x25206dd581000623ec00e95ed017d02f6402867b013602f402e88fb011602fc05192ff2b02000a05ec7f101361e7402c8f19012a02cc033d10700ce4a5ca468175028214fc67640b38fe2026c3ce8059050e028c050814125b205d497b837501661ac41cb85272632037203ad125214601447558075008613e427a848b008101d64c680bd0be617d4037848b001e428c028804f008649f489280db00ea064409d80e109fe38c46868cbf17f903866fd8be9197e33e203ac00f008601d436b936502be059c27684e9095611d42bf81d3034e33fc07084ff14d903860cf8ac314ba05bc56040db801e428c028804f0086449406d86d726ca057c0b384ed09d212ac23a857f03a6069c67f8a0d09fe284a06dcf8d027502f631a869323ee29ca037c06901c2287407080bd23760e64ad880db00de503c344868f01c61c3c389851d0d5a074c91083ba81c3038407286df0da6008408640e59fd60394343870f07563e2a072c0e11b55037e192881881a3058406840878c6a075c221808701e1034601080a2813b18d41e0402182c218d40718537090e123c9bb83b5013a4ae2001c0030041033e00180d08133000c04c40cd8006049205fc003035d02d60018a4e815b000c44040a5800655ba051c003158d026e0018924812f000c44a40958006325a046c003143101fe0018ac880f7000c56e406d80063182035c0031895019e0018c8680bb000c668405580062b82026c003162500f60018ab08073000c533403780062a82013c003004e5604010402580061564a4d8111006e45a40124037800630bc60d80030222156403394d8804b000c0c580208023129402c4005ac26098c3a395fc8007000c37485fd000a000c9014005800a004400180b4800b017401e800500ba00fc53a4011943a0014008803f00a900465198189004a42cc33d8003000a0174a988ceb1e2253542cd80110ba2033a012d0b30cf6000c002805d145a0e041c18f110b3628bc51585d1019e5352005c00b18520bcc5e5400b85da0bbc6ce40038006017401e831d000a168401286e3023a026c42187f100061ba4036800b202200dc3008059092a2f443da400b80da009400285a10dc6047424a809b10861fc4001805d00d6013432987b5001610a401c805880db000c37496c8809b000cb2a403984de144a01bc003000a0174374854704de040c3004025800a00942d08151107e1b8c08e8495000a1684316805900d6026c420908710861fc4001805d02c22b5445a8038804b001431685a1000620fc02e81510dc6047424a8025006e0404675403780ba53ca012c0050c5a168402c806b0136000c02e89991185000e002802501de0e6c2d08003110e01342ec8225073621ac01b83f701ce52da026c07f25d5000e002802501de013403585ef000600941af95811439013631581f7012d0096021807b017d001604a804d000a01b40668024800b0134002808d0a8602543f98062811b0094002806d009a1ba40469309015a029405140ad917e46340cb85fe811b00945a0806c804b01ec002c095000a01042818042800b001404a94d11cf6448c424872b291e0014026809500da009404680df01ca39ec1c180ad047e16644438197008645f454f888f09ea2abc0c784ad082617041f38429086a43fc02c40e5812a05042808095009a037c374806d032e078c002802529a2322483b80e481bf025406f806327bd037e04a80df01d6448c424872b291e25f2075c005012a3642046c04d011a02d60708450811b009404a8005011a018c06f95e914924f7c51980b50f262ef206fc055004b0254036804d004a1144066c31d0b3203bc08c815103a9009606f838101be0134a85804d000a01b40cb809b1082421c04a80250bde01641c180cc81bf01b402680950282065c06f850100c628fa06fc141032e0e142b040cd946228dc5159571145d01b60368095009a0384511406d800a0134066806d22fa1c9408c888b0f2629da036c04d019a0014392809b1082421c421881b00da0dec08c831d1b4d033e2a58058819b025451140b58c7e455a04acf11009b0254026805d19d5025604a8005009a017456a4095809a025402e8994812b017401e804d012a017471d8a74812b448c424872b291e013402e820c809b0254b03804c812b001402e8d9b011a01a404a805d026208ac457409580d21c9404d88490e5601746ca948f1b2d001605a805d000a01ac04a80cd0ee24412066c0052ca9025604a800580d642dc002818881471ba41214005829a01ac18e83a719ce0dcc0c0812d000a3e1c031409580ba05a2048d4dd0c010236067805d011a2c347888140811b023402e838101222dbc50a806715e502461c195811e22284a046c08d01222c041c1958114110246046958122650236599805d8086017492680bd02ed017685b805c810f2fbc24381ac80af18ec143805718e101ce9b9891680bb01cc043805d027a0e042ac853d02f10176039805d010e06ac04d8843011a1564584828129ba062c3f2408d812a0172039c05d0356026c4218805016a16b49c08073010e18cc046818502790236046805d0356026c421880527022104843881b063a56740c581db172d0236012808780ba06ac1af85ad00ba06ac37485f90dc6079202eca1d004e021c50e853f0b5a1ba402e4087810e01ac6cc8a1d2bf2) (q (ReplayFast.packedGroup 6 0x6442fd85b903be187c59d863f20de02bc7b7406b80860fec2fd40678062380406c8e3680b733141bd808a8093151c2a880670b1d010e0248f6b0086419a024c09b015e3da2020c0f5014a3ce48ae92d0806b03e4017402d806a00b400f806a806303a40498040805f00bc01a81750d1a03cc07e849101fe0314018801f01c602740248edb1dda0a34031965b00b601f40974049805e01bc0a48142805f00bc2fd802f006200b400f8f21009201dc03a85c280ef01242cf85bf020e005202dc0c501ee03ec081946c80931234229805a805f031c088802d0062007c2d1802101e2032406280351dea3bb41b8811d0436123403b804924f204ac08b802e8223031c31d811f0222050a017c01b006a00b400f802f048a060a063c0c7023f0204084c01b00420422063c0fd030200d406480c7082e13740398031003e05ac0838136818f03fc079811f03020444359801b005a00c400f85a30042031c12281830252584c0aa41838192031c2ed85570ce9044600381110029060601a801f005a00c42d180f11dea04720bfc07f140a032a03ac6330c6e17ea001c0750005003e0078f4c810f003c0434007800e000a006c00f0019002e007800a808b003c0224179801e0782030c00f00c105de00781fa82eb17d40014173801e2cb20b8c1cf0005054e0a9800282df003ca91402b8056000a0b6c00f14e905a61f2800282cf003c5654165801e0b120afc00f1af505660078e2882ab003c60a4151801e2e9a0a7c00f2209053600794b0829326340014147801e38320a2d0bb0005008e00780228287003c4f8413d801e278209dc00f19bd04ce0078da88263003c510412d801e2f1a095c79b000504a697a8002824b003c53b4123801e514208dc00f14d904660078a7e822f3b240014115801e21b2089c00f1559043600788f88217003c47941038dda000a07dc6d9000503de36b800281e31b5400140ef801e2c5a076c00f14a503ae0078d9481cf003c45540e5801e04ea070c00f02a90376007895a81b7003c6cb40d1801e0ec2067c00f18b503360078c5e8197003c58040bf801e316205ec00f18c502ee0078da2816b003c59b40b3801e30e2058c00f19c502b6007830e8157003c59840a9801e2cd2052c6ef0005028e0078b8e8133003c5e44097801e2b9a048c00f179d02360078ce48117003c6d04089a4823112040c363000501fe007837b215101ee2e0955480e3003c0b9406b847202c202fc00f12e2055202dc00f031a060c5114055801e0faa012c025147d00fe5838b5f046e2bb201ec00f21c900e69b28002806f003c445402f9dea017a013c00f1ff50096007837f02a900862f98002801f003c001401d80de17ea00dc5f10005005e7b380af0086418cab29060802b0654001c0030a82060c054400381520074054807b01220e0c00180210c5e009c02a8287019e00fc01e80390d96022403f8097006e01ac01785a1010210a4a5a808a800702241948027007e02a404880cb00364a841cc8123002a569c012863d0132074cb43945b00b601c413b80170005022601f80a9004e0e0c048808902463812044c03f015200f401383830072024403f809700f6008402a82870c5e033c0518305011a00bc43c8fab072e02ac1ba82b702ea0224113829d0f4a4fe2051c0a900f60244010862f004e015414380cf007e00f401c86cb23ca3ddc0558227070e233a048c0a1015101ee01f809103c60e0c013807a807f0294051401b8c5e00fc00d80e28133269c10a8302807b00f43719113004e00541c994c3063a0d7c13d8357028a596a01ec35f22260e4c984802729864d8c0a48353028a596c00a4021815a00840b08055013202d405984e5007902d60b0807f004a058402a80b50071000e4078002816b17ac00a40b3815a530c0ba9009002902ae143837106460c9469180ab01cd02b60b080a281230084054407382360244a018219094602d403980b30bbd01ce007811b015a02d4039812b0266128c36b8413016613ac05e80bb028e563a05ec00f023602b405a8073082604ac09980fa816b046c2fd40b382b24d92056c00f242102a605a8027822204043168161004d02960b080a480e30e5c0e98071170a0dd2035c0cd01190046008806b0989027e05788a08087109c021409b8842010a04ac4070085024e27c804280b314ac02c408b88720162044c18700b101f628f805880db14e402c406b8a6a0162033c53300b101763158092809b51d4054404586f6027a01fc06f011500a601487468057001c727402985be01f200ec029003a058409180a2805342dc0509492803b007406881e2803b03b402c805d0c7600740c28140803b007401280290b0a5202014c04309f2025401585eb00d5007600e81e30042064c051401d8c5e0a1c04d867b003a028c01f808b00d60174067804d005e16840148081044e10a48ea80b305ce45c2017c67b017e011413040298c5e0a1c33d809b003a028c045805d019e00fc03586cb0f3a01642d08081085202f442b86fd0a9602840a0401d813619ec31782872b02000c00e8029011648dc044805d044e10dc05f401d8cf618bc00e880500ce036c214802f1af10076036867b0f0a037402e88fb169e007405f806b044e02b483c804c81bb20ac3178287019e4444026406781361e7402c88050fe2036c02e8f1900ce) (ReplayFast.packedGroup 6 0xbbc05e9301105a1e1c01482271002000436380ad04d6172c2e781490ab21014609809e8053005405180cb003a02fc0ba80cd05de006c138801f8292018200ec023003a032c07080a7002a028c0b385b7100a20ac01080cd05de1a0a00ec5ad019e007c00e80bc803f008c2c980cb01c2029c00a81670b6e200c3f68001005100560118015000e050406c80e0802b032c14880bd003e00540ba80cd0036033c3638001008215642cb867f105620b4414872b1036200484394632c8e3b4ca2c86fd0166101404a81c50a8e039410893b9092a20ca020c01502ea017200ac0bd0082005401080cf029202cc3438042802b00542fd4041804602fc00f80bd01c2156405393c1100a20ac0209195019901062ac8021019e04f401180bf0196038405393c110061fb42ca8029ac8e00a200fc0bd003e010400a80ce808302fc17380cb000201040668635029202cc34a881100d2015caf08558803f032c0ba80cd0036007c0674041829202cc2d682ef01460b9c222863d0c7e156414282870c5e31c200fc02301c2007c01fc007006703640a0401f8cf61714179801f00530524059401f804600fc17980cf00020bbc05180e105ea0bac173832d04a20014023801f00ba01043378559005200cc72880c31fb23fd407484670181011e12880a300023dc41138f770c760732020c023065a033c690838b000a0944000810b01c217ec02e866f0ab2404c72880c301b2079c9a9876e807f333c17980bc807b00f40b0817e8073002c08a8125010605fa01ad5fb1a4202ca017c63d0c8202da00fcb0d05e602fa008cb0d196a57ec05f40098202044a001c021000201a4092400182920044321801f0c8e00440a485c5001200440a48001227e03ba000c1490b8a17ec37c863d000218f42e28149000600bc2fd8629010a1a4c04f4001848a4dcc000402f8b8a18f43238011029200ba001c63d0b8a191c0088149000600be0bd8009915e04ea001c643001200e40048003044e052400886470df218f40178b228013000c11381490022191c321800902ea350c6248231059a2ee2004c003029200443238009008100be01f80788013000c113814900221be403c863d007d000e00185c50c86191c0088149005e432437c800902ea091401a8d35008e42dc03d4047879e029c68185412866049c93d403582ea4dcc122863d000100be01a801f82ea00269eb80b08007052400886470c8600c42e280030bf6350c6098259224a011a001c00302ea17140238f532102098c1328009012a026c00f821f005e035c7a8815703d601cc68940479e92171c7a94041912e34d2008c0410022190c06686470ab218f4021c175017e043419685c50df2032c0bb80430002028a021d14b015e2a5a020c0110c8e190c31e832d0df215640228041008618bc022891f2b9e0a1c95880df0d62179c0b282d50095010e0ba8dab00010106034814c80230dec02085ad0b8a17ec020801112ba0e042d6832d0c8e1be431e80b5012e039c0004011870201042d6832d0c8e190c37c863d092a011c07080730a82039426183e91fce004411380430296051a023c0310082164c323863d092e039402685c7008e200c0248fe6809b125c07284950062164c18d86c70b8a013402385cd1006205c396833702720124aab8baf1f7202d2026c5ad04a2029c7f3880d0f5612e406c93f9028e02d403f80d30155012603980a701c1010e05d803f01210046401880d1f2a1eac087801080830e0432386430c7a0dec37c804102ea02ec02e809080830cb437c80db01ba03ac04c80018c52573c9588287007e056435786b10d523b5c000403f9eee573c958828702de1ac4711403982ea06ea004d0ef001100ce0ae80088063040c004402982c6002200ac0290046005408d802d81b2013a00ac0a1002900a60b0801b0051008e85b802280570054014c18b029d008e0118007009a0052011c12d002a1614015802900c6008c0828ff28053002404785850e1200ac357808100c605f4014802d026900a6068836d05c64ca200bc06d0295002e1c1837b01d900260058039001200c2005c04100b50026029804100b6042401c87ef001200cc00b80950016000c014400b80162bd405482f10375005e020803902e600e4020805b014a1aac08487ef02d205d400182450086115c00b803c8013010402d80a50d56042401c87ef02d20144004905502e605d40018245002e00fc8164009821200e43f7906d014a1aac0b4800909a201242a88ff90b1a4c4402c405b8d2602b2029c58b0b1205c2027c12302810106084803900b6013c0018053006217ec31c804102a647dc7c94053a3f249bc05286a901aa17ea01ad15d00a600d4124405b821200e43f7804300b6114c0a5405b821200e4050806a80a3013c22b8042801304240044033813602bc82991251ec100260a2805b028a009c004803305be05a4131821d027d00ce0198145004e0026004825102d231341bd808c806705a4132403180ea00cc0a29125214a00c42c0804f013641a482980f923ee133c249817308e23e4c93d403180ea00cc892919920ce4154851801f00a23fcc7ee803100ce12ec52680e480eb000c019c07500421fbc014c04308a600ca00bc0e5028a272c9b1802903f2048400b8bad0712302203ac10900d705143f7804308aa1104035803100ce))) (q (ReplayFast.packedGroup 4 0xc65a808929061da442c869d087d004600a8389000a0bcc0088015005e0692004c01502ea006c0048ccf198a0524626803b00ba1562004c149004618e400a8009187a03640a081011f8d0026011801b0c7205d400a838900be03640a08009002a0e2400d8639006a0404092400f800a005400e8ba5173605d400d8ba1173a05242a9400d81b231fa002c01f000a00340c58112801b00541bf800d000a0bcc0098641034a4444739882b044e206c1a282770c7602e40078d931471004e00a855902c20112006c00d02c2008c01f8024801b058401b40058292008c019800d0c6a01bc0148c89014e008466285ad189a0944020880d0f1609d4173814b000a004c2298f568083008c014806f001a008466285931912029c0204033804600340378021005233142c98c89014e00cc020d3c10b6615641138086806701bc0108029198a052462686cf04a2164c40187ed015e1732006c06f005200840a4800c80530524011801f0006005401080292906215c42c880510021a5464080a727821564019814101a60112019c02301b23202014c0230c6a30f402a81010065007e2d6802a803b0df400ac02301c200fc00a80a3003a02fc0ba80cd01960bbc00d80cf017a4c0441687870052007c13a4029802a028c00e80bf02ea0334065801b019e) (q (ReplayFast.packedGroup 3 0x2431c800d04a21b3c001831b065a002c07085c5000e003c000815f00ca01740ad81150072165c35891c1003212e47ec400f806e001e011800b01c2000c00380d902450016002816c801b000c1c1800b029203b2005c37b000500260018131000a56040a740058046000c03880050292000c005816102a1001600180e9014e17142d685fb0012001400086cf0636164c40888570b92520c20280e5226a00c424a92f909cd0026037802712ba12640998017023100164028fe6800700f40118003000e0504002800900de17ec06c81788013008c00d800c8007003c0028009197a052400a8005188a0e240088cb90042) (ReplayFast.packedGroup 1 0xc00d80010c6e041c092400380060dec0158161004600ac07080a1005900060048161004600140ba803d0062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37165 : (runProg 6 (evenMask 217) (s37165,get4 s37165 0) p37165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h64 h76 h84 h90 h93 h100 h102 h104 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37165 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,Z7275,(R u1 Z4 1)⟩,⟨(R u76 Z802 76),Z4731,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1758,Z5280,Z1758,Z1758⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z5758,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4098,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1053,(R Z4992 u100 100),Z1053,Z1053⟩,⟨(R u71 Z2022 71),(R Z5377 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),Z5855,(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩⟩,⟨⟨Z387,(R Z4275 u90 90),Z387,Z387⟩,⟨Z1212,(R (R Z5075 u84 84) u90 90),Z1212,Z1212⟩,⟨(R u44 Z2254 44),Z5468,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6498,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z631 93),Z4554,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5184 u84 84),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2452,Z5626,Z2452,Z2452⟩,⟨Z3505,Z6887,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3808,(R Z7502 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z4924,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u44 Z1820 44),Z5297,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2767 u125 125),Z5784,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z287,(R (R Z4126 u84 84) u90 90),Z287,Z287⟩,⟨(R Z1099 u54 54),Z5019,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u57 Z2102 57),(R Z5393 u90 90),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2949 121),Z6006,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4306 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5097 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2330,Z5484,Z2330,Z2330⟩,⟨Z3323,Z6720,Z3323,Z3323⟩⟩,⟨⟨Z687,Z4592,Z687,Z687⟩,⟨Z1589,(R Z5205 u90 90),Z1589,Z1589⟩,⟨(R u121 Z2544 121),Z5646,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3547,Z6925,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R Z7590 u28 28),(R u1 Z39 1)⟩,⟨Z909,(R Z4943 u90 90),Z909,Z909⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5319 u90 90),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2827,Z5807,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z318 71),(R Z4191 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),Z5036,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2180,(R Z5409 u90 90),Z2180,Z2180⟩,⟨(R u57 Z3020 57),(R Z6130 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4355,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1375,(R (R Z5129 u84 84) u100 100),Z1375,Z1375⟩,⟨(R u126 (R u102 Z2391 102) 126),Z5502,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3376,Z6772,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z722 7),Z4627,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,Z5237,Z1649,Z1649⟩,⟨(R u116 Z2602 116),(R Z5675 u100 100),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3632,Z7046,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3955,(R Z7733 u28 28),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),Z4961,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1975 102),(R Z5350 u90 90),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2862,Z5832,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z335 7),Z4235,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),Z5056,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2233,Z5439,Z2233,Z2233⟩,⟨(R u121 Z3058 121),Z6294,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z583 76),Z4455,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1427,(R Z5160 u84 84),Z1427,Z1427⟩,⟨Z2432,Z5610,Z2432,Z2432⟩,⟨Z3428,(R Z6829 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z774,Z4670,Z774,Z774⟩,⟨(R u65 Z1701 65),(R Z5254 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2649 116),(R Z5695 u100 100),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3707,(R Z7136 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3780,Z7313,(R u1 Z9 1)⟩,⟨Z811,(R Z4908 u84 84),Z811,Z811⟩,⟨Z1787,Z5284,Z1787,Z1787⟩,⟨(R (R Z2741 u54 54) u61 61),Z5767,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4107,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1060 93),(R Z4996 u100 100),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u104 Z2064 104),(R Z5381 u90 90),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u116 Z2911 116),Z5868,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4283 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1224,(R (R Z5080 u84 84) u90 90),Z1224,Z1224⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5472,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3256,(R Z6534 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u93 Z644 93),Z4566,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1560,(R Z5190 u84 84),Z1560,Z1560⟩,⟨(R u104 Z2482 104),Z5630,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3512,(R Z6891 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3826,Z7516,(R u65 Z27 65)⟩,⟨Z866,Z4929,Z866,Z866⟩,⟨Z1871,Z5304,Z1871,Z1871⟩,⟨(R u126 Z2800 126),Z5790,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4139 u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1108,Z5023,Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R Z5397 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2955 121),Z6034,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4311 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u30 Z1305 30),(R (R Z5115 u84 84) u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2342 u125 125),Z5489,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3333,Z6733,Z3333,Z3333⟩⟩,⟨⟨(R Z701 u94 94),Z4599,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u93 Z1594 93),(R Z5210 u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2551 121),Z5652,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3568,Z6939,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,Z7605,(R u1 Z43 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4947 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1955 102),(R Z5324 u90 90),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2838,Z5815,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z322 71),(R Z4205 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),Z5040,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2187,(R Z5413 u90 90),Z2187,Z2187⟩,⟨(R u57 Z3030 57),Z6158,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4422 u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1381,(R (R Z5135 u84 84) u100 100),Z1381,Z1381⟩,⟨Z2402,Z5507,Z2402,Z2402⟩,⟨Z3386,Z6793,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z736 71),Z4643,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5241,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2634 u52 52),(R Z5679 u100 100),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3641,(R Z7072 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4060 u90 90),(R Z7745 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,Z4965,Z971,Z971⟩,⟨(R u7 Z1993 7),(R (R Z5355 u90 90) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2866,Z5838,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z340 7),Z4247,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1187,(R (R Z5061 u84 84) u100 100),Z1187,Z1187⟩,⟨(R Z2237 u108 108),(R Z5445 u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3071,Z6318,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z593 76),(R Z4474 u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1484 93),(R Z5167 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2437,Z5614,Z2437,Z2437⟩,⟨Z3445,(R Z6840 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z785 76),Z4687,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1712,Z5268,Z1712,Z1712⟩,⟨Z2658,(R Z5699 u100 100),Z2658,Z2658⟩,⟨Z3725,Z7204,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,Z7416,(R u1 Z15 1)⟩,⟨(R u1 Z828 1),(R Z4913 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1791,Z5289,Z1791,Z1791⟩,⟨Z2746,Z5771,Z2746,Z2746⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4114,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z5000 u100 100),Z1076,Z1076⟩,⟨(R u104 Z2076 104),(R Z5385 u90 90),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2920 104),Z5970,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4291 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1231 u84 84),(R (R Z5085 u84 84) u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2313,Z5476,Z2313,Z2313⟩,⟨(R (R Z3260 u125 125) u128 128),Z6602,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z654,Z4575,Z654,Z654⟩,⟨Z1578,(R (R Z5196 u90 90) u100 100),Z1578,Z1578⟩,⟨Z2507,Z5636,Z2507,Z2507⟩,⟨Z3521,Z6895,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R Z7530 u28 28),(R u65 Z31 65)⟩,⟨Z875,Z4933,Z875,Z875⟩,⟨(R u102 Z1899 102),Z5309,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u126 Z2809 126),Z5796,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4150 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1123 u94 94),Z5027,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2126 121),(R Z5401 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),Z6050,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4330,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1358,(R Z5120 u84 84),Z1358,Z1358⟩,⟨(R Z2347 u125 125),Z5493,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3352,Z6745,Z3352,Z3352⟩⟩,⟨⟨Z705,Z4610,Z705,Z705⟩,⟨Z1604,Z5215,Z1604,Z1604⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5667 u100 100),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3577,Z6964,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,Z7660,(R u65 Z63 65)⟩,⟨Z926,(R Z4951 u90 90),Z926,Z926⟩,⟨(R u102 Z1960 102),(R Z5342 u90 90),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2851,Z5822,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z327 71),Z4214,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),Z5044,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2196 44),(R Z5417 u90 90),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u57 Z3034 57),Z6202,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z535,Z4435,Z535,Z535⟩,⟨Z1387,(R Z5150 u84 84),Z1387,Z1387⟩,⟨Z2413,(R Z5591 u100 100),Z2413,Z2413⟩,⟨Z3413,Z6798,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z745 71),Z4651,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z5245,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2640 116),(R Z5685 u100 100),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3647,Z7092,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4074 u100 100),Z7769,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),Z4983,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5359 u90 90) u100 100),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2873,Z5843,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z363 71),(R Z4255 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,(R Z5066 u84 84),Z1197,Z1197⟩,⟨Z2241,(R Z5450 u100 100),Z2241,Z2241⟩,⟨(R u126 Z3204 126),Z6358,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z4490 u100 100),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5173 u84 84),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2441,Z5618,Z2441,Z2441⟩,⟨Z3470,Z6849,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z791 76),Z4703,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1735 u38 38),Z5272,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2694 116),(R Z5704 u100 100),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3735,Z7220,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3801,(R Z7491 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R Z4919 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1814 u100 100),Z5293,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2758,Z5777,Z2758,Z2758⟩⟩,⟨⟨(R Z269 u38 38),Z4119,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u30 Z1081 30),Z5014,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u57 Z2089 57),(R Z5389 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2941 57),(R Z5990 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4299 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R Z5092 u84 84),Z1235,Z1235⟩,⟨(R (R Z2320 u46 46) u61 61),Z5480,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3318,Z6706,Z3318,Z3318⟩⟩,⟨⟨Z680,Z4584,Z680,Z680⟩,⟨(R u93 Z1583 93),(R Z5201 u90 90),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u121 Z2535 121),Z5641,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3528,Z6919,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z35,Z3839,(R Z7578 u28 28),Z35⟩,⟨Z884,(R Z4937 u90 90),Z884,Z884⟩,⟨(R u102 Z1905 102),(R Z5314 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 Z2816 126),Z5800,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4175 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1128 u94 94),Z5032,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u44 Z2140 44),(R Z5405 u90 90),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6070,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z493,Z4339,Z493,Z493⟩,⟨Z1369,(R Z5124 u84 84),Z1369,Z1369⟩,⟨(R u126 Z2384 126),Z5497,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3359,Z6753,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z714 7),Z4616,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u30 Z1620 30),Z5219,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u116 Z2589 116),(R Z5671 u100 100),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3610,Z6985,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,Z7698,(R u65 Z67 65)⟩,⟨Z943,Z4957,Z943,Z943⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5346 u90 90),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2855,Z5826,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z331 71),Z4220,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),Z5052,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2226,Z5435,Z2226,Z2226⟩,⟨(R u121 Z3048 121),Z6246,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4447,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1391,(R Z5155 u84 84),Z1391,Z1391⟩,⟨Z2427,(R Z5596 u100 100),Z2427,Z2427⟩,⟨Z3422,Z6811,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z751 71),Z4659,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),(R Z5250 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2645 116),(R Z5689 u100 100),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3663,Z7106,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4086,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1044 u29 29),Z4987,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2016 71),(R Z5373 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2877,Z5848,Z2877,Z2877⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4264 u90 90),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1205,(R Z5070 u84 84),Z1205,Z1205⟩,⟨(R u44 Z2247 44),Z5464,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3211,Z6418,Z3211,Z3211⟩⟩,⟨⟨Z621,(R Z4506 u100 100),Z621,Z621⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5180 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2448,Z5622,Z2448,Z2448⟩,⟨Z3498,Z6866,Z3498,Z3498⟩⟩,⟨⟨Z798,Z4714,Z798,Z798⟩,⟨Z1746,Z5276,Z1746,Z1746⟩,⟨(R u116 (R Z2714 u84 84) 116),Z5754,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3750,(R Z7250 u28 28),Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,(R Z7297 u28 28),(R u1 Z5 1)⟩,⟨(R u76 Z803 76),(R Z4904 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1762 u100 100),Z5281,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2719,Z5759,Z2719,Z2719⟩⟩,⟨⟨Z194,Z4099,Z194,Z194⟩,⟨(R u93 Z1054 93),(R Z4993 u100 100),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2023 71),(R Z5378 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z5864,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4278 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1217,(R (R (R Z5076 u84 84) u90 90) u100 100),Z1217,Z1217⟩,⟨(R u44 Z2256 44),Z5469,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6502,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z635 93),Z4556,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5185 u84 84),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2453,Z5627,Z2453,Z2453⟩,⟨Z3506,Z6888,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3809,Z7505,(R u65 Z24 65)⟩,⟨(R u65 Z856 65),(R Z4925 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,Z5301,Z1822,Z1822⟩,⟨(R Z2769 u125 125),Z5786,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4127 u84 84) u90 90),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1103,Z5020,Z1103,Z1103⟩,⟨(R u121 Z2112 121),(R Z5394 u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2951 121),Z6018,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4307 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5098 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2334,Z5486,Z2334,Z2334⟩,⟨Z3324,Z6723,Z3324,Z3324⟩⟩,⟨⟨Z689,Z4594,Z689,Z689⟩,⟨(R u93 Z1590 93),(R Z5206 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2547 121),Z5647,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,Z6931,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R Z7591 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4944 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5320 u90 90),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2830,Z5808,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z319 71),(R Z4192 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z5037,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2183 u108 108),(R Z5410 u90 90),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u57 Z3021 57),Z6134,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z519,Z4360,Z519,Z519⟩,⟨Z1376,(R (R Z5131 u84 84) u100 100),Z1376,Z1376⟩,⟨(R u126 Z2393 126),Z5503,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3382,Z6780,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),Z4628,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1653 u94 94),Z5238,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2611,(R Z5676 u100 100),Z2611,Z2611⟩,⟨Z3633,(R Z7058 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z4055,(R Z7734 u28 28),Z88⟩,⟨(R Z967 u84 84),Z4962,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,(R Z5351 u90 90),Z1977,Z1977⟩,⟨Z2863,Z5835,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z336 7),Z4239,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R (R Z5057 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2234,Z5440,Z2234,Z2234⟩,⟨(R u121 Z3059 121),Z6298,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z584 76),Z4459,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u76 Z1430 76),(R Z5161 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2433,Z5611,Z2433,Z2433⟩,⟨Z3430,Z6831,Z3430,Z3430⟩⟩,⟨⟨(R Z779 u12 12),Z4675,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1703 65),(R Z5255 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,(R Z5696 u100 100),Z2651,Z2651⟩,⟨Z3708,Z7155,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3782,(R Z7322 u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R (R Z4909 u84 84) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z5285,Z1788,Z1788⟩,⟨(R (R Z2743 u54 54) u61 61),Z5768,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4110,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1064 93),(R Z4997 u100 100),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5382 u90 90),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u104 Z2914 104),Z5869,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4284 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1228,(R (R Z5081 u84 84) u90 90),Z1228,Z1228⟩,⟨Z2295,Z5473,Z2295,Z2295⟩,⟨Z3257,(R Z6538 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z647,Z4567,Z647,Z647⟩,⟨Z1572,(R Z5191 u84 84),Z1572,Z1572⟩,⟨(R u104 Z2489 104),Z5631,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3515,Z6892,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3827,(R Z7522 u28 28),(R u65 Z28 65)⟩,⟨Z868,Z4930,Z868,Z868⟩,⟨(R Z1893 u38 38),Z5305,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 Z2803 126),Z5791,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4140 u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1114,Z5024,Z1114,Z1114⟩,⟨(R u121 Z2121 121),(R Z5398 u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2956 121),Z6038,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4318,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5117 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2344 u125 125),Z5490,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3335,Z6735,Z3335,Z3335⟩⟩,⟨⟨(R Z702 u94 94),Z4602,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u93 Z1595 93),Z5212,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2556,(R Z5663 u100 100),Z2556,Z2556⟩,⟨Z3570,(R Z6949 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,Z7615,(R u1 Z44 1)⟩,⟨(R Z915 u90 90),(R Z4948 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1956 102),(R Z5325 u90 90),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2839,Z5817,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z324 71),(R Z4206 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),Z5041,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2188 u108 108),(R Z5414 u90 90),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u57 Z3031 57),Z6178,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z526 76),Z4430,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1384,(R (R Z5136 u84 84) u100 100),Z1384,Z1384⟩,⟨Z2404,Z5508,Z2404,Z2404⟩,⟨Z3388,Z6794,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z739 71),Z4646,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5242,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2635 u52 52),(R Z5680 u100 100),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3642,Z7074,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4062,(R Z7747 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,(R Z4979 u100 100),Z973,Z973⟩,⟨(R u7 Z1995 7),(R (R Z5356 u90 90) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2868,Z5840,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z342 7),Z4248,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1189,(R Z5063 u84 84),Z1189,Z1189⟩,⟨(R Z2238 u108 108),(R Z5446 u100 100),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6338,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z4478 u100 100),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u93 Z1485 93),(R Z5169 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2438,Z5615,Z2438,Z2438⟩,⟨Z3446,(R Z6841 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z787,Z4691,Z787,Z787⟩,⟨Z1720,Z5269,Z1720,Z1720⟩,⟨Z2659,(R Z5701 u100 100),Z2659,Z2659⟩,⟨Z3729,Z7208,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3787,Z7422,(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z4914 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,Z5290,Z1805,Z1805⟩,⟨Z2748,Z5772,Z2748,Z2748⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4115,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R Z5001 u100 100),Z1077,Z1077⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5386 u90 90),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u116 (R u104 Z2923 104) 116),Z5974,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4294 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1232,(R (R Z5086 u84 84) u90 90),Z1232,Z1232⟩,⟨(R (R Z2316 u46 46) u61 61),Z5477,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6606,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z657,Z4578,Z657,Z657⟩,⟨(R u93 Z1580 93),(R Z5198 u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u57 Z2509 57),Z5637,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,Z6898,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,Z7532,(R u65 Z32 65)⟩,⟨Z877,Z4934,Z877,Z877⟩,⟨(R u102 Z1900 102),Z5310,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z5797,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4151 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1124 u94 94),Z5029,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2128 121),(R Z5402 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),Z6058,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4334,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1363 u28 28),(R Z5121 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2377 126),Z5494,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,Z6747,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z707 7),Z4612,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,Z5216,Z1606,Z1606⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5668 u100 100),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3579,Z6965,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R Z7689 u28 28),(R u65 Z64 65)⟩,⟨Z938,Z4953,Z938,Z938⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5343 u90 90),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2852,Z5823,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z328 71),Z4215,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),Z5045,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2198 44),(R Z5431 u100 100),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u121 Z3045 121),Z6206,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z545,Z4439,Z545,Z545⟩,⟨Z1388,(R Z5151 u84 84),Z1388,Z1388⟩,⟨Z2423,(R Z5592 u100 100),Z2423,Z2423⟩,⟨Z3415,Z6799,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z746 71),Z4654,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z5246,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2642 116),(R Z5686 u100 100),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3649,(R Z7097 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4076 u100 100),Z7797,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),Z4984,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5360 u90 90) u100 100),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2874,Z5844,Z2874,Z2874⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4261 u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1200,(R Z5067 u84 84),Z1200,Z1200⟩,⟨(R u44 Z2243 44),(R Z5451 u100 100),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u126 Z3205 126),(R Z6362 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z4494 u100 100),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5174 u84 84),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2443,Z5619,Z2443,Z2443⟩,⟨Z3471,Z6856,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z795 76),Z4704,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1737 u38 38),Z5273,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2697 116),(R Z5705 u100 100),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3737,Z7224,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,Z7493,(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z4920 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1815 u100 100),Z5294,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2761,Z5779,Z2761,Z2761⟩⟩,⟨⟨(R Z270 u38 38),(R Z4122 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1082,Z5016,Z1082,Z1082⟩,⟨(R u57 Z2093 57),(R Z5390 u90 90),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2945 57),Z5994,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z436,(R Z4300 u90 90),Z436,Z436⟩,⟨(R u57 Z1239 57),(R Z5093 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2321 u61 61),Z5481,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3319,Z6713,Z3319,Z3319⟩⟩,⟨⟨Z682,Z4586,Z682,Z682⟩,⟨Z1585,(R Z5202 u90 90),Z1585,Z1585⟩,⟨(R u121 Z2538 121),Z5642,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3534,Z6920,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3840,Z7581,(R u1 Z36 1)⟩,⟨Z885,(R Z4939 u90 90),Z885,Z885⟩,⟨Z1911,(R (R Z5315 u90 90) u100 100),Z1911,Z1911⟩,⟨(R u126 (R u102 Z2818 102) 126),Z5801,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4183 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,Z5033,Z1129,Z1129⟩,⟨(R u44 Z2151 44),(R Z5406 u90 90),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6114,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4340,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1370,(R Z5125 u84 84),Z1370,Z1370⟩,⟨(R u126 Z2386 126),Z5499,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3372,Z6756,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),Z4618,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1637,Z5220,Z1637,Z1637⟩,⟨(R u116 Z2590 116),(R Z5672 u100 100),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3611,Z7009,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,Z7705,(R u65 Z68 65)⟩,⟨Z956,Z4958,Z956,Z956⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5347 u90 90),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2856,Z5827,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z332 71),Z4223,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),Z5053,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2228,Z5436,Z2228,Z2228⟩,⟨(R u121 Z3055 121),(R Z6254 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4448,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1392,(R Z5156 u84 84),Z1392,Z1392⟩,⟨Z2428,(R Z5597 u100 100),Z2428,Z2428⟩,⟨Z3424,Z6818,Z3424,Z3424⟩⟩,⟨⟨Z758,Z4666,Z758,Z758⟩,⟨(R u65 Z1695 65),(R Z5251 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2646 116),(R Z5690 u100 100),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3665,Z7121,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4091,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1046,Z4988,Z1046,Z1046⟩,⟨(R u71 Z2018 71),(R Z5374 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2878,Z5850,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4266 u90 90) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1206,(R Z5071 u84 84),Z1206,Z1206⟩,⟨(R u44 Z2248 44),Z5465,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3231,Z6446,Z3231,Z3231⟩⟩,⟨⟨(R Z625 u29 29),(R Z4508 u100 100),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5181 u84 84),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2449,Z5623,Z2449,Z2449⟩,⟨Z3500,Z6884,Z3500,Z3500⟩⟩,⟨⟨Z799,Z4715,Z799,Z799⟩,⟨(R u102 Z1755 102),Z5277,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z5755,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,⟨Z3752,(R Z7254 u28 28),Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,Z7299,(R u1 Z6 1)⟩,⟨Z804,(R (R Z4905 u84 84) u90 90),Z804,Z804⟩,⟨Z1765,Z5282,Z1765,Z1765⟩,⟨Z2735,Z5760,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4103,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,(R Z4994 u100 100),Z1056,Z1056⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5379 u90 90),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2908,Z5865,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z392 1),(R Z4279 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,(R (R Z5078 u84 84) u90 90),Z1222,Z1222⟩,⟨(R u44 Z2259 44),Z5470,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3254,Z6506,Z3254,Z3254⟩⟩,⟨⟨(R u93 Z637 93),Z4562,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5187 u84 84),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2454,Z5628,Z2454,Z2454⟩,⟨Z3509,Z6889,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3823,(R Z7512 u28 28),(R u65 Z25 65)⟩,⟨Z859,Z4927,Z859,Z859⟩,⟨(R u44 Z1827 44),Z5302,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2770 u125 125),Z5788,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4128 u84 84) u90 90),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1105,Z5021,Z1105,Z1105⟩,⟨(R u121 Z2115 121),(R Z5395 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2952 121),Z6026,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4308 u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5100 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2336,Z5487,Z2336,Z2336⟩,⟨Z3325,Z6724,Z3325,Z3325⟩⟩,⟨⟨Z693,Z4596,Z693,Z693⟩,⟨(R u93 Z1591 93),(R Z5207 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2548 121),Z5648,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3563,(R Z6936 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R Z7594 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4945 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5321 u90 90),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2832,Z5809,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z320 71),Z4195,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),Z5038,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2185 u108 108),(R Z5411 u90 90),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u57 Z3022 57),Z6138,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4363,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1377,(R (R Z5133 u84 84) u100 100),Z1377,Z1377⟩,⟨(R u126 (R u102 Z2394 102) 126),Z5504,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3384,Z6785,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),Z4631,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5239,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2613,(R Z5677 u100 100),Z2613,Z2613⟩,⟨Z3637,Z7060,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4058 u90 90),(R Z7740 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),Z4963,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1990 7),(R (R Z5353 u90 90) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2864,Z5836,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z337 7),Z4243,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1177,(R Z5058 u84 84),Z1177,Z1177⟩,⟨Z2235,Z5442,Z2235,Z2235⟩,⟨(R u121 Z3060 121),Z6306,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4463,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1439 76),(R Z5162 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2434,Z5612,Z2434,Z2434⟩,⟨Z3441,Z6832,Z3441,Z3441⟩⟩,⟨⟨(R Z780 u12 12),Z4679,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1704 65),(R Z5256 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,(R Z5697 u100 100),Z2655,Z2655⟩,⟨Z3710,Z7195,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3783,Z7346,(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z4911 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1789,Z5286,Z1789,Z1789⟩,⟨(R (R Z2744 u54 54) u61 61),Z5769,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4111,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1067 93),(R Z4998 u100 100),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5383 u90 90),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u116 (R u104 Z2916 104) 116),Z5958,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4286 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1229 u84 84),(R (R Z5082 u84 84) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2306,Z5474,Z2306,Z2306⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6542 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z652,Z4570,Z652,Z652⟩,⟨(R Z1574 u29 29),(R Z5193 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u104 Z2495 104),Z5632,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3517,Z6893,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3828,(R Z7524 u28 28),(R u65 Z29 65)⟩,⟨Z869,Z4931,Z869,Z869⟩,⟨(R Z1894 u38 38),Z5306,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z5792,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4142 u84 84) u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1115,Z5025,Z1115,Z1115⟩,⟨(R u121 Z2123 121),(R Z5399 u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2957 121),Z6042,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z473,Z4319,Z473,Z473⟩,⟨Z1341,(R Z5118 u84 84),Z1341,Z1341⟩,⟨(R Z2345 u125 125),Z5491,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3339,Z6740,Z3339,Z3339⟩⟩,⟨⟨(R Z703 u94 94),Z4603,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1597,Z5213,Z1597,Z1597⟩,⟨Z2560,(R Z5665 u100 100),Z2560,Z2560⟩,⟨Z3572,Z6959,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R Z7633 u28 28),(R u1 Z45 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4949 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1957 102),(R Z5326 u90 90),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2842,Z5818,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z325 71),(R Z4207 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),Z5042,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,(R Z5415 u90 90),Z2189,Z2189⟩,⟨(R u57 Z3032 57),Z6190,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4431,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1385,(R (R Z5137 u84 84) u100 100),Z1385,Z1385⟩,⟨Z2407,(R Z5588 u100 100),Z2407,Z2407⟩,⟨Z3390,Z6795,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z740 71),Z4647,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,Z5243,Z1659,Z1659⟩,⟨(R Z2637 u52 52),(R Z5681 u100 100),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3644,Z7075,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4070,(R Z7751 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z4981,Z976,Z976⟩,⟨(R u7 Z1996 7),(R (R Z5357 u90 90) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2869,Z5841,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z361 71),Z4251,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1193,(R Z5064 u84 84),Z1193,Z1193⟩,⟨(R Z2239 u108 108),(R Z5447 u100 100),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u116 Z3106 116),Z6346,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4480 u100 100),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u93 Z1487 93),(R Z5171 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2439,Z5616,Z2439,Z2439⟩,⟨Z3447,(R Z6845 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z788,Z4695,Z788,Z788⟩,⟨Z1726,Z5270,Z1726,Z1726⟩,⟨Z2665,(R Z5702 u100 100),Z2665,Z2665⟩,⟨Z3732,Z7216,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,Z7461,(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z4915 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,Z5291,Z1808,Z1808⟩,⟨Z2755,Z5773,Z2755,Z2755⟩⟩,⟨⟨Z247,Z4116,Z247,Z247⟩,⟨(R u30 Z1078 30),Z5012,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2083,(R Z5387 u90 90),Z2083,Z2083⟩,⟨(R u57 Z2939 57),Z5978,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4295 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1233 u84 84),(R (R Z5087 u84 84) u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5478,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R Z3263 u125 125),Z6626,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z663,Z4582,Z663,Z663⟩,⟨(R u93 Z1581 93),(R Z5199 u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2512 57),Z5639,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,Z6900,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,Z7539,(R u65 Z33 65)⟩,⟨Z879,Z4935,Z879,Z879⟩,⟨(R u102 Z1902 102),Z5311,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 Z2813 126),Z5798,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4154 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1126 u94 94),Z5030,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2131,(R Z5403 u90 90),Z2131,Z2131⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6062 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z484,Z4335,Z484,Z484⟩,⟨(R Z1364 u28 28),(R Z5122 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2380 126),Z5495,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3355,Z6750,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z710 7),Z4614,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u30 Z1608 30),Z5217,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5669 u100 100),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3606,(R Z6972 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R Z7690 u28 28),(R u65 Z65 65)⟩,⟨Z940,(R Z4954 u100 100),Z940,Z940⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5344 u90 90),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2853,Z5824,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z329 71),Z4218,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),Z5046,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2202,Z5433,Z2202,Z2202⟩,⟨(R u121 Z3046 121),Z6234,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4442,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1389,(R Z5152 u84 84),Z1389,Z1389⟩,⟨Z2424,(R Z5594 u100 100),Z2424,Z2424⟩,⟨Z3417,(R Z6808 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z748 71),Z4655,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),(R Z5248 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2643 116),(R Z5687 u100 100),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3651,Z7100,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,Z4082,Z7800,Z141⟩,⟨(R (R Z995 u28 28) u52 52),Z4985,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5361 u90 90) u100 100),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2875,Z5845,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z365 71),(R Z4262 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1201,(R Z5068 u84 84),Z1201,Z1201⟩,⟨(R u44 Z2244 44),(R Z5452 u100 100),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u126 Z3207 126),Z6370,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z599,(R Z4495 u100 100),Z599,Z599⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5176 u84 84),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2444,Z5620,Z2444,Z2444⟩,⟨Z3472,Z6857,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z796 76),Z4707,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u102 Z1743 102),Z5274,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u116 Z2703 116),(R Z5706 u100 100),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3738,Z7226,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,Z7494,(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z4921 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1816 u100 100),Z5295,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2764,Z5781,Z2764,Z2764⟩⟩,⟨⟨(R Z272 u38 38),(R Z4123 u84 84),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u30 Z1087 30),Z5017,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u57 Z2095 57),(R Z5391 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2946 57),Z5998,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z440,(R Z4303 u90 90),Z440,Z440⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5095 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2325,Z5482,Z2325,Z2325⟩,⟨Z3321,Z6717,Z3321,Z3321⟩⟩,⟨⟨Z683,Z4587,Z683,Z683⟩,⟨Z1586,(R Z5203 u90 90),Z1586,Z1586⟩,⟨(R u121 Z2541 121),Z5644,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3545,(R Z6922 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3841,(R Z7588 u28 28),(R u1 Z37 1)⟩,⟨Z887,(R (R Z4940 u90 90) u100 100),Z887,Z887⟩,⟨Z1914,(R Z5317 u90 90),Z1914,Z1914⟩,⟨Z2825,Z5802,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z316 7),(R Z4187 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),Z5034,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5407 u90 90),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3018,Z6118,Z3018,Z3018⟩⟩,⟨⟨(R Z515 u12 12),Z4347,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1372,(R Z5126 u84 84),Z1372,Z1372⟩,⟨(R u126 (R u102 Z2388 102) 126),Z5500,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3373,Z6757,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z719 7),Z4619,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1638,Z5221,Z1638,Z1638⟩,⟨(R u116 Z2598 116),(R Z5673 u100 100),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3613,Z7016,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,Z7715,(R u65 Z69 65)⟩,⟨Z958,Z4959,Z958,Z958⟩,⟨(R u102 Z1968 102),(R Z5348 u90 90),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2859,Z5830,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z333 71),Z4227,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),Z5054,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2230,Z5437,Z2230,Z2230⟩,⟨(R u121 Z3056 121),Z6258,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u76 Z578 76),Z4450,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1393,(R Z5158 u84 84),Z1393,Z1393⟩,⟨Z2429,Z5608,Z2429,Z2429⟩,⟨Z3425,Z6821,Z3425,Z3425⟩⟩,⟨⟨Z761,Z4667,Z761,Z761⟩,⟨(R u65 Z1698 65),(R Z5252 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2647 116),(R Z5691 u100 100),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3668,(R Z7130 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z164,Z4092,Z164,Z164⟩,⟨(R Z1049 u29 29),Z4989,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2019 71),(R Z5375 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z5851,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4268 u90 90) u100 100),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1207,(R Z5072 u84 84),Z1207,Z1207⟩,⟨(R u44 Z2250 44),Z5466,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6454 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4510 u100 100),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5182 u84 84),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2450,Z5624,Z2450,Z2450⟩,⟨Z3501,Z6885,Z3501,Z3501⟩⟩,⟨⟨Z800,Z4719,Z800,Z800⟩,⟨(R u102 Z1756 102),Z5278,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z5756,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3754,Z7265,Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3778,Z7300,(R u1 Z7 1)⟩,⟨Z808,(R Z4906 u84 84),Z808,Z808⟩,⟨Z1773,Z5283,Z1773,Z1773⟩,⟨(R (R Z2740 u54 54) u61 61),Z5766,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4106,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1058 93),(R Z4995 u100 100),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5380 u90 90),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u116 (R u104 Z2910 104) 116),Z5866,(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4280 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1223,(R (R Z5079 u84 84) u90 90),Z1223,Z1223⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5471,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3255,Z6530,Z3255,Z3255⟩⟩,⟨⟨(R u93 Z641 93),Z4564,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1553,(R Z5189 u84 84),Z1553,Z1553⟩,⟨(R u44 Z2461 44),Z5629,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3510,Z6890,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3824,Z7515,(R u65 Z26 65)⟩,⟨Z864,Z4928,Z864,Z864⟩,⟨(R u44 Z1833 44),Z5303,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2771 u125 125),Z5789,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z290,(R Z4138 u84 84),Z290,Z290⟩,⟨Z1106,Z5022,Z1106,Z1106⟩,⟨(R u121 Z2117 121),(R Z5396 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2953 121),Z6030,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z466 u12 12),(R Z4310 u90 90),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u30 Z1293 30),(R Z5101 u84 84),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2339,Z5488,Z2339,Z2339⟩,⟨Z3326,Z6731,Z3326,Z3326⟩⟩,⟨⟨(R Z699 u94 94),Z4598,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u93 Z1592 93),Z5209,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 Z2550 121),Z5651,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3564,Z6938,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R Z7596 u28 28),(R u1 Z42 1)⟩,⟨(R Z913 u84 84),(R Z4946 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5323 u90 90),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2836,Z5810,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z321 71),Z4203,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),Z5039,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2186 u108 108),(R Z5412 u90 90),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u57 Z3029 57),Z6142,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z523 76),Z4367,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1379,(R (R Z5134 u84 84) u100 100),Z1379,Z1379⟩,⟨Z2401,Z5505,Z2401,Z2401⟩,⟨Z3385,Z6786,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z733 71),Z4635,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5240,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2632,(R Z5678 u100 100),Z2632,Z2632⟩,⟨Z3639,Z7061,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4059 u90 90),(R Z7741 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z4964,Z969,Z969⟩,⟨(R u7 Z1992 7),(R (R Z5354 u90 90) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2865,Z5837,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z339 7),Z4246,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,(R Z5060 u84 84),Z1182,Z1182⟩,⟨(R Z2236 u108 108),(R Z5444 u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3069,(R Z6310 u28 28),Z3069,Z3069⟩⟩,⟨⟨(R u76 Z589 76),Z4467,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5164 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2435,Z5613,Z2435,Z2435⟩,⟨Z3443,(R Z6839 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z783 u12 12),Z4683,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1706,(R Z5257 u100 100),Z1706,Z1706⟩,⟨Z2656,(R Z5698 u100 100),Z2656,Z2656⟩,⟨Z3713,Z7202,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3784,(R Z7413 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z4912 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,Z5288,Z1790,Z1790⟩,⟨(R Z2745 u61 61),Z5770,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4112,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,(R Z4999 u100 100),Z1072,Z1072⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5384 u90 90),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u116 Z2917 116),Z5962,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4288 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1230 u84 84),(R (R Z5084 u84 84) u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2310,Z5475,Z2310,Z2310⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6566 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z653,Z4571,Z653,Z653⟩,⟨(R Z1577 u29 29),(R Z5195 u90 90),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R Z2503 u108 108) u128 128),Z5634,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3519,Z6894,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R Z7528 u28 28),(R u65 Z30 65)⟩,⟨Z873,Z4932,Z873,Z873⟩,⟨Z1897,Z5308,Z1897,Z1897⟩,⟨(R u126 Z2807 126),Z5795,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z294,(R (R Z4144 u84 84) u100 100),Z294,Z294⟩,⟨Z1121,Z5026,Z1121,Z1121⟩,⟨(R u121 Z2125 121),(R Z5400 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2961 121),Z6046,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4322 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1353,(R Z5119 u84 84),Z1353,Z1353⟩,⟨(R Z2346 u125 125),Z5492,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3351,Z6741,Z3351,Z3351⟩⟩,⟨⟨(R Z704 u94 94),Z4607,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1598,Z5214,Z1598,Z1598⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5666 u100 100),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3575,(R Z6961 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,Z7636,(R u65 Z62 65)⟩,⟨Z917,(R Z4950 u90 90),Z917,Z917⟩,⟨(R u102 Z1959 102),(R (R Z5340 u90 90) u100 100),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2850,Z5820,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z326 71),Z4213,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),Z5043,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2194 44),(R Z5416 u90 90),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u57 Z3033 57),(R Z6194 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z531,Z4434,Z531,Z531⟩,⟨Z1386,(R Z5148 u84 84),Z1386,Z1386⟩,⟨Z2411,(R Z5589 u100 100),Z2411,Z2411⟩,⟨Z3412,(R Z6796 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z742 71),Z4650,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),Z5244,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2638 u52 52),(R Z5683 u100 100),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3645,(R Z7085 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4071,(R Z7753 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,Z4982,Z982,Z982⟩,⟨(R u7 Z1997 7),(R (R Z5358 u90 90) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2872,Z5842,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z362 71),(R Z4254 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1195,(R Z5065 u84 84),Z1195,Z1195⟩,⟨(R Z2240 u108 108),(R Z5449 u100 100),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6350,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4486 u100 100),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u93 Z1490 93),(R Z5172 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2440,Z5617,Z2440,Z2440⟩,⟨Z3469,(R Z6847 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z790 76),Z4699,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1734 u38 38),Z5271,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2693 116),(R Z5703 u100 100),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3733,(R Z7217 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3792,Z7490,(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z4918 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1813 u100 100),Z5292,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2757,Z5774,Z2757,Z2757⟩⟩,⟨⟨Z268,Z4118,Z268,Z268⟩,⟨Z1079,Z5013,Z1079,Z1079⟩,⟨(R u57 Z2086 57),(R Z5388 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2940 57),Z5986,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4298 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1234 u84 84),(R Z5089 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5479,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3317,Z6642,Z3317,Z3317⟩⟩,⟨⟨Z679,Z4583,Z679,Z679⟩,⟨(R u93 Z1582 93),(R Z5200 u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2518 57),Z5640,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3525,Z6910,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R Z7568 u28 28),(R u65 Z34 65)⟩,⟨Z882,Z4936,Z882,Z882⟩,⟨(R u102 Z1903 102),Z5312,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z5799,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4162 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1127 u94 94),Z5031,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2136,(R Z5404 u90 90),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6066,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z491 u90 90),Z4338,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1365 u28 28),(R Z5123 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5496,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3357,Z6751,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z713 7),Z4615,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,Z5218,Z1614,Z1614⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5670 u100 100),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3609,(R Z6982 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R Z7696 u28 28),(R u65 Z66 65)⟩,⟨Z942,Z4956,Z942,Z942⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5345 u90 90),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2854,Z5825,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z330 71),Z4219,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),Z5049,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,Z5434,Z2207,Z2207⟩,⟨(R u121 Z3047 121),Z6238,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4443,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1390,(R Z5154 u84 84),Z1390,Z1390⟩,⟨Z2426,(R Z5595 u100 100),Z2426,Z2426⟩,⟨Z3418,Z6810,Z3418,Z3418⟩⟩,⟨⟨(R u71 Z749 71),Z4656,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R Z5249 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2644 116),(R Z5688 u100 100),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3661,Z7104,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z160,Z4083,Z7802,Z160⟩,⟨Z1023,Z4986,Z1023,Z1023⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5362 u90 90) u100 100),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2876,Z5846,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z366 71),(R Z4263 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1203,(R Z5069 u84 84),Z1203,Z1203⟩,⟨(R u44 Z2245 44),(R Z5453 u100 100),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z6410 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4498 u100 100),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5179 u84 84),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2446,Z5621,Z2446,Z2446⟩,⟨Z3489,Z6860,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z797 76),Z4711,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u102 Z1744 102),Z5275,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z5707 u100 100),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3739,Z7241,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,Z7501,(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z4922,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1817,Z5296,Z1817,Z1817⟩,⟨(R Z2766 u125 125),Z5782,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z285,(R Z4124 u84 84),Z285,Z285⟩,⟨Z1088,Z5018,Z1088,Z1088⟩,⟨(R u57 Z2100 57),(R Z5392 u90 90),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6002,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z459,(R Z4304 u90 90),Z459,Z459⟩,⟨(R u121 Z1276 121),(R Z5096 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2328,Z5483,Z2328,Z2328⟩,⟨Z3322,Z6719,Z3322,Z3322⟩⟩,⟨⟨Z685,Z4590,Z685,Z685⟩,⟨Z1588,(R Z5204 u90 90),Z1588,Z1588⟩,⟨(R u121 Z2542 121),Z5645,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3546,Z6924,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R Z7589 u28 28),(R u1 Z38 1)⟩,⟨Z897,(R Z4942 u90 90),Z897,Z897⟩,⟨Z1923,(R Z5318 u90 90),Z1923,Z1923⟩,⟨Z2826,Z5806,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z317 7),(R Z4190 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),Z5035,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,(R Z5408 u90 90),Z2171,Z2171⟩,⟨(R u57 Z3019 57),Z6126,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4352,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1373,(R (R Z5128 u84 84) u100 100),Z1373,Z1373⟩,⟨(R u126 Z2390 126),Z5501,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3375,Z6761,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z720 7),Z4624,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,(R Z5235 u100 100),Z1640,Z1640⟩,⟨(R u116 Z2599 116),(R Z5674 u100 100),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3620,Z7019,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3898,Z7731,(R u65 Z70 65)⟩,⟨(R Z964 u84 84),Z4960,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1969 102),(R Z5349 u90 90),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2860,Z5831,Z2860,Z2860⟩⟩,⟨⟨Z334,Z4231,Z334,Z334⟩,⟨(R u71 Z1172 71),Z5055,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2232,Z5438,Z2232,Z2232⟩,⟨(R u121 Z3057 121),Z6270,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z580 76),Z4451,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1426 76),(R Z5159 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2430,Z5609,Z2430,Z2430⟩,⟨Z3427,Z6822,Z3427,Z3427⟩⟩,⟨⟨Z773,Z4668,Z773,Z773⟩,⟨(R u65 Z1700 65),(R Z5253 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2648 116),(R Z5692 u100 100),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3670,(R Z7134 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4094,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1051 93),Z4990,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2021 71),(R Z5376 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z5852,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4274 u90 90),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1210,(R (R Z5073 u84 84) u90 90),Z1210,Z1210⟩,⟨(R u44 Z2253 44),Z5467,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6494 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z629,(R Z4511 u100 100),Z629,Z629⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5183 u84 84),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2451,Z5625,Z2451,Z2451⟩,⟨Z3503,Z6886,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z801 76),Z4723,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u102 Z1757 102),Z5279,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z5757,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,⟨Z3756,Z7272,Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37165 ok37165)
